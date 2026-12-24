import Refine.MoulinMajorityFull.Proof.CheckCut
import Refine.MoulinMajorityFull.Proof.KeyOpenRunRows
import Refine.MoulinMajorityFull.Proof.PortBytes
open Common Refine.MoulinMajorityFull.Coordinator MoulinMajority
open moulin_majority_full.link.received
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup}

theorem ps_one {l : Link G} {f : MoulinMajority.Field G} {common private' : Bytes} {x : Cut G} (hf : l.fields = [f])
    (h : cutAt false l common private' = some x) (pe : ∀ j, f.pieceAt l.task j = f.piece l.task := by exact fun _ => rfl) :
    let P := pieces (sizes ((f.sources l.task l.party).map fun _ => f.piece l.task)) private'
    x.ps = ((f.sources l.task l.party).map (f, ·)).zip P ∧
      formsSize ((f.sources l.task l.party).map fun _ => f.piece l.task) = private'.length ∧
      List.Forall₂ (fun (a : Form × ℕ) y => y.length = a.1.size + a.2 ∧ MoulinMajority.pack a.1 (MoulinMajority.unpack a.1 y) = y.take a.1.size)
        ((f.sources l.task l.party).map fun _ => f.piece l.task) P := by
  intro P
  simp only [cutAt, hf, Bool.false_eq_true, if_false, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨p, hp, q, hq, rfl⟩ := h
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map, Function.comp_def, pe] at hq
  obtain ⟨hqp, hsz⟩ := Check.cutBy_pieces hq
  refine ⟨by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; rw [hqp], hsz, ?_⟩
  unfold cutBy at hq
  dsimp only at hq
  split_ifs at hq with c
  exact c.2

theorem find_zip_at {α : Type} (f : MoulinMajority.Field G) (s : List (Party G)) (P : List α) (hl : P.length = s.length)
    (q : (MoulinMajority.Field G × Party G) × α → Bool) (k : ℕ) (hk : k < s.length)
    (hq : ∀ i (hi : i < s.length), q ((f, s[i]), P[i]'(hl ▸ hi)) = true ↔ i = k) :
    ((s.map (f, ·)).zip P).find? q = some ((f, s[k]), P[k]'(hl ▸ hk)) := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨(hq k hk).2 rfl, k, by simp [hl, hk], by simp, fun i hi => ?_⟩
  have hi' : i < s.length := by omega
  have := hq i hi'
  simp only [List.getElem_zip, List.getElem_map]
  cases e : q ((f, s[i]), P[i]) <;> simp_all

theorem received_source {l l' : Link G} {x : Cut G} {common private' : Bytes} {w : String} {xf : Bool × ℕ}
    (hf : l.fields = [.batched w xf]) (h : cutAt false l common private' = some x) (ht : l'.task = l.task) (hs : l'.party = l.party)
    (z : l'.task.slots = 0)
    (hn : ((Field.batched w xf : MoulinMajority.Field G).sources l.task l.party).Nodup) (k : ℕ)
    (hk : k < ((Field.batched w xf : MoulinMajority.Field G).sources l.task l.party).length) :
    l'.received x false ((Field.batched w xf : MoulinMajority.Field G).sources l.task l.party)[k] =
      MoulinMajority.unpack [(xf.1, l.task.groups xf.2)]
        (pieceAt (((Field.batched w xf : MoulinMajority.Field G).sources l.task l.party).map fun _ => (Field.batched w xf : MoulinMajority.Field G).piece l.task) k
          private') := by
  obtain ⟨hps, hsz, -⟩ := ps_one hf h
  have hne : ((Field.batched w xf : MoulinMajority.Field G).sources l.task l.party)[k] ≠ l'.party := by
    have hm := List.getElem_mem hk
    generalize ((Field.batched w xf : MoulinMajority.Field G).sources l.task l.party)[k] = j at hm ⊢
    unfold Field.sources at hm
    rw [if_neg (by simp), List.mem_filter] at hm
    have hm2 := of_decide_eq_true hm.2
    simp only [Field.targets] at hm2
    rw [hs]; rintro rfl
    exact (olds_nodup l.task).not_mem_erase hm2
  have hpl : (pieces (sizes (((Field.batched w xf : MoulinMajority.Field G).sources l.task l.party).map fun _ => (Field.batched w xf : MoulinMajority.Field G).piece l.task)) private').length =
      ((Field.batched w xf : MoulinMajority.Field G).sources l.task l.party).length := by
    simp [pieces_length, sizes]
  unfold Link.received
  rw [if_neg (not_not.2 z), if_neg hne, hps, find_zip_at _ _ _ hpl _ k hk (fun i hi => by
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨e, -⟩; exact (hn.getElem_inj_iff).1 e
    · rintro rfl; exact ⟨rfl, by simp⟩)]
  simp only [Option.elim, ht, Field.piece]
  rw [pieceAt_pieces _ _ (by simpa using hk)]

theorem spread_sources (t : MoulinMajority.Task G) {j : Party G} (hj : j ∈ t.partyList) (w : String) (xf : Bool × ℕ) :
    (Field.batched w xf : MoulinMajority.Field G).sources t j = t.partyList.erase j := by
  unfold Field.sources
  simp only [Field.senders, Field.targets, Bool.false_eq_true, if_false]
  rw [(olds_nodup t).erase_eq_filter]
  refine List.filter_congr fun i hi => ?_
  by_cases e : i = j
  · subst e; simp [(olds_nodup t).not_mem_erase]
  · have : j ∈ t.partyList.erase i ↔ j ∈ t.partyList := List.mem_erase_of_ne (Ne.symm e)
    simp [this, hj, e]

theorem olds_erase_getElem (t : MoulinMajority.Task G) {p : ℕ} (hp : p < t.partyList.length) {k : ℕ} (hk : k < (t.partyList.erase t.partyList[p]).length) :
    (t.partyList.erase t.partyList[p])[k] = if h : k < p then t.partyList[k] else t.partyList[k + 1]'(by
      have := List.length_erase_of_mem (List.getElem_mem hp); omega) := by
  have e : t.partyList.erase t.partyList[p] = t.partyList.eraseIdx p := by
    have hq : List.idxOf t.partyList[p] t.partyList < t.partyList.length := List.idxOf_lt_length_of_mem (List.getElem_mem hp)
    have hg := List.idxOf_get (a := t.partyList[p]) hq
    rw [List.get_eq_getElem] at hg
    have hi : List.idxOf t.partyList[p] t.partyList = p := (olds_nodup t).getElem_inj_iff.1 hg
    rw [← List.eraseIdx_idxOf_eq_erase, hi]
  simp only [e, List.getElem_eraseIdx]

theorem spread_zero {ld t n kept w xf c p} (h : LandedIs (G := G) ld t n kept [.batched w xf] c p) : t.slots = 0 := by
  have := h.fields
  generalize ld.fields.val = l at this
  cases this with | cons a _ => exact a.2.2.2.2.2.2.2.2

variable [X : MoulinMajority.Rust.Ext] {F : Type} {m : ℕ} [Fact m.Prime] {OpI : open.Opens F} {L : Laws OpI.fieldScalarInst m} {h : Half m} {q' : Bool}

theorem party_spread_rows (S : Sided OpI L h q') (hw : System.Platform.numBits = 64) (ok : G.Ok) {H H' : Here G}
    {y : Landing G} {fs : alloc.vec.Vec wire.Field} {ld : Received} {w : String} {xf : Bool × ℕ} {x' : link.Link}
    (hO : SendOut fs ld H' y) (hfr : HeadFrame H H' true y) (hbare : H'.bare = false)
    (hf : ({ H'.l with n := y.n } : Link G).fields = [.batched w xf]) (hq : xf.1 = q')
    (hcr : QuorumIs x'.quorum.val H'.l.task) (hpl : partyOfPlace H'.l.task x'.place.val = some H'.l.party)
    (hnp : NewPoints H'.l.task) (hnew : H'.l.task.receiverList = []) (hsz : H'.l.task.partyList.length ≤ 128) (hf1 : H'.l.task.f + 1 < 2 ^ 32)
    (few : H'.l.task.groups xf.2 < 2 ^ 22) (own : Slice F) (gown : Goods L own.val) (hown : own.val.length ≤ 2 ^ 22)
    (hrow : symbolsL (own.val.map L.val) (numL [G.point H'.l.party]) H'.l.task.f =
      halfRow h (H'.l.last.entry H'.l.party) (H'.l.task.groups xf.2)) :
    link.Link.Insts.Moulin_majority_fullOpenOpener.spread_rows OpI.fieldScalarInst x' ld 0#usize own ⦃ rows => Goods L rows.val ∧
      rows.val.map L.val = (List.range H'.l.task.partyList.length).flatMap fun k => rowAt h H'.l.task y k (H'.l.task.groups xf.2) ⦄ := by
  obtain ⟨kept, common, private', hL, -, hseat, hcut⟩ := hO
  rw [hf] at hL
  have z := spread_zero hL
  rw [hbare] at hcut
  set t := H'.l.task with ht
  set j := H'.l.party with hjdef
  have hj : (allParties t)[x'.place.val]? = some j := by rw [← partyOfPlace_eq]; exact hpl
  have hjl : t.partyList[x'.place.val]? = some j := by simpa [allParties, hnew] using hj
  obtain ⟨hpo, hpj⟩ := List.getElem?_eq_some_iff.1 hjl
  have hjo : j ∈ t.partyList := hpj ▸ List.getElem_mem hpo
  have hplace : ld.place = x'.place := by
    have h2 : t.partyList[ld.place.val]? = some j := by simpa [partyOfPlace, hnew] using hseat
    obtain ⟨h2o, h2j⟩ := List.getElem?_eq_some_iff.1 h2
    have := (olds_nodup t).getElem_inj_iff.1 (h2j.trans hpj.symm)
    scalar_tac
  have hsrc : (Field.batched w xf : MoulinMajority.Field G).sources t j = t.partyList.erase j := spread_sources t hjo w xf
  obtain ⟨hps, hpsz, -⟩ := ps_one hf hcut
  have hp : PrivateFits t j [.batched w xf] private' := by
    simpa [PrivateFits, formsOf, privateForms, Field.pieceAt] using hpsz
  have hform : ((([.batched w xf] : List (MoulinMajority.Field G))[(0#usize).val]'(by simp)).piece t).1 = [(q', t.groups xf.2)] := by
    simp [Field.piece, hq]
  have hsl : ((Field.batched w xf : MoulinMajority.Field G).sources t j).length + 1 = t.partyList.length := by
    rw [hsrc, List.length_erase_of_mem hjo]
    have := List.length_pos_of_mem hjo; omega
  refine spec_mono (link_spread_rows_spec (w := w) (xf := xf) S hw ok hL hcr hnp hplace hj hnew hp 0#usize (by simp) (by simp)
    (by simpa using hsl) hform few hsz hf1
    own gown hown) ?_
  rintro rows ⟨gr, er⟩
  refine ⟨gr, ?_⟩
  rw [er]
  have hlst : y.lst = H'.l.received y.x false := hfr.spreadList rfl
  have hnd : ((Field.batched w xf : MoulinMajority.Field G).sources t j).Nodup := by rw [hsrc]; exact (olds_nodup t).erase j
  have hpiece : ∀ k (hk : k < ((Field.batched w xf : MoulinMajority.Field G).sources t j).length),
      MoulinMajority.unpack [(q', t.groups xf.2)] (spreadReceived t j [.batched w xf] (0#usize).val k private') =
        H'.l.received y.x false ((Field.batched w xf : MoulinMajority.Field G).sources t j)[k] := by
    intro k hk
    rw [received_source (l := { H'.l with n := y.n }) (l' := H'.l) hf hcut rfl rfl z hnd k hk, ← hq]
    unfold spreadReceived
    have hpsz' : formsSize (List.replicate ((Field.batched w xf : MoulinMajority.Field G).sources t j).length
        ((Field.batched w xf : MoulinMajority.Field G).piece t)) = private'.length := by rw [← List.map_const']; exact hpsz
    have hb : bytesOf (privateForms t j) [.batched w xf] 0 private' = private' := by
      simp only [formsSize, List.map_replicate, List.sum_replicate, smul_eq_mul] at hpsz'
      simp [bytesOf, formsOf, fieldForms, privateForms, List.map_const', formsSize, Field.pieceAt, hpsz']
    simp only [show ((0#usize : Usize).val) = 0 from rfl, List.getD_cons_zero, hb, fieldForms, List.getElem?_cons_zero,
      Option.map_some, Option.getD_some, privateForms, receivedOf, Field.pieceAt, Field.piece]
    exact Exec.unpack_take _ _
  refine List.flatMap_congr fun k hk => ?_
  have hkn := List.mem_range.1 hk
  simp only [rowAt, List.getElem?_eq_getElem hkn, hlst]
  have hel := List.length_erase_of_mem hjo
  split_ifs with h1 h2
  · have hsrc' : (Field.batched w xf : MoulinMajority.Field G).sources t j = t.partyList.erase t.partyList[x'.place.val] := by rw [hsrc, hpj]
    have hk' : k < ((Field.batched w xf : MoulinMajority.Field G).sources t j).length := by rw [hsrc, hel]; omega
    have e := olds_erase_getElem t hpo (k := k) (by rw [← hsrc']; exact hk')
    rw [dif_pos h1] at e
    rw [← (List.getElem_of_eq hsrc' hk').trans e, ← hpiece k hk']
  · subst h2
    rw [hpj]
    unfold Link.received
    rw [if_neg (not_not.2 z), if_pos rfl]
    exact hrow
  · have hsrc' : (Field.batched w xf : MoulinMajority.Field G).sources t j = t.partyList.erase t.partyList[x'.place.val] := by rw [hsrc, hpj]
    have hk' : k - 1 < ((Field.batched w xf : MoulinMajority.Field G).sources t j).length := by rw [hsrc, hel]; omega
    have e := olds_erase_getElem t hpo (k := k - 1) (by rw [← hsrc']; exact hk')
    rw [dif_neg (by omega)] at e
    have e2 : t.partyList[k - 1 + 1]'(by omega) = t.partyList[k] := by congr 1; omega
    rw [← e2, ← (List.getElem_of_eq hsrc' hk').trans e, ← hpiece (k - 1) hk']

omit X [Fact m.Prime] in
theorem unpack_one_zero (x : Bool × ℕ) (y : Bytes) {n} (u : x.2 ≤ n) : MoulinMajority.unpack [x] y n = 0 := by
  obtain ⟨_ | _, c⟩ := x <;> refine Prod.ext ?_ ?_ <;> simp [MoulinMajority.unpack, cat, span, not_lt.2 u]

omit X in
theorem party_spread_lst (S : Sided OpI L h q') {H H' : Here G} {y : Landing G} {fs : alloc.vec.Vec wire.Field}
    {ld : Received} {w : String} {xf : Bool × ℕ} (hO : SendOut fs ld H' y) (hfr : HeadFrame H H' true y)
    (hbare : H'.bare = false) (hf : ({ H'.l with n := y.n } : Link G).fields = [.batched w xf]) (hq : xf.1 = q')
    (hoo : ∀ k, h.other (H'.l.last.entry H'.l.party k))
    (hoz : ∀ k, H'.l.task.groups xf.2 ≤ k → H'.l.last.entry H'.l.party k = 0) :
    (∀ j k, h.other (y.lst j k)) ∧ ∀ j k, H'.l.task.groups xf.2 ≤ k → y.lst j k = 0 := by
  obtain ⟨kept, common, private', hL, -, -, hcut⟩ := hO
  have z := spread_zero (hf ▸ hL)
  rw [hbare] at hcut
  obtain ⟨hps, -, -⟩ := ps_one hf hcut
  have h0 : h.other 0 := by rw [S.half]; split_ifs <;> rfl
  have hpiece : ∀ j, j ≠ H'.l.party → (y.lst j = 0 ∨ ∃ b, y.lst j = MoulinMajority.unpack [(q', H'.l.task.groups xf.2)] b) := by
    intro j hj
    rw [hfr.spreadList rfl]
    unfold Link.received
    rw [if_neg (not_not.2 z), if_neg hj]
    cases e : List.find? _ y.x.ps with
    | none => exact .inl rfl
    | some z =>
      refine .inr ⟨z.2, ?_⟩
      have hz := List.mem_of_find?_eq_some e
      rw [hps] at hz
      obtain ⟨i, hi, hzi⟩ := List.getElem_of_mem hz
      have : z.1.1 = .batched w xf := by rw [← hzi]; simp
      simp only [Option.elim, this, Field.piece, hq]
  refine ⟨fun j k => ?_, fun j k hk => ?_⟩
  · by_cases hj : j = H'.l.party
    · rw [hfr.spreadList rfl]; unfold Link.received; rw [if_neg (not_not.2 z), if_pos hj, hj]; exact hoo k
    · rcases hpiece j hj with e | ⟨b, e⟩
      · rw [e]; exact h0
      · rw [e]; exact S.other _ _ _
  · by_cases hj : j = H'.l.party
    · rw [hfr.spreadList rfl]; unfold Link.received; rw [if_neg (not_not.2 z), if_pos hj, hj]; exact hoz k hk
    · rcases hpiece j hj with e | ⟨b, e⟩
      · rw [e]; rfl
      · rw [e]; exact unpack_one_zero _ _ hk
end Refine.MoulinMajorityFull
