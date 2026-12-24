import Refine.MoulinMajorityFull.Proof.Game.Run.CopyFitEq
import Refine.MoulinMajorityFull.Proof.KeyOpenPure
import Refine.MoulinMajorityFull.Proof.KeyOpenRunTReads
import Refine.MoulinMajorityFull.Proof.MovedSpec
import Refine.MoulinMajorityFull.Proof.OpenSpreadList
open Common Moulin MoulinMajority MoulinMajority.Check
open moulin_majority_full.field.Fp.Insts moulin_majority_full.link.Link.Insts moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical Shared.Games Moulin.Proof moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem cols_congr {ls : List (Party G)} {f n : ℕ} {K : Type} [_root_.Field K] {col col' : Party G → ℕ → K}
    (h : ∀ j ∈ ls, ∀ k < n, col j k = col' j k) : Check.Cols G.point ls f n col ↔ Check.Cols G.point ls f n col' := by
  unfold Check.Cols
  constructor
  · intro H k hk
    obtain ⟨c, hc⟩ := H k hk
    exact ⟨c, fun j hj => by rw [← h j hj k hk]; exact hc j hj⟩
  · intro H k hk
    obtain ⟨c, hc⟩ := H k hk
    exact ⟨c, fun j hj => by rw [h j hj k hk]; exact hc j hj⟩

omit X in
theorem tab_of_goods {F : Type} {I : field.Scalar F} {m : ℕ} {L : Laws I m} {l : List F} {n : ℕ} {f : ℕ → ZMod m}
    (hg : Goods L l) (h : l.map L.val = (List.range n).map f) : Check.Tab (fun a v => L.good a ∧ L.val a = v) l n f := by
  have hl : l.length = n := by simpa using congrArg List.length h
  refine ⟨hl, fun k hk => ⟨hg _ (List.getElem_mem hk), ?_⟩⟩
  have := congrArg (·[k]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_range (hl ▸ hk), Option.map_some,
    Option.some.injEq] at this
  exact this

theorem t_list_reads (hok : G.Ok) (hw : System.Platform.numBits = 64) {ρ : ℕ} {H4 H5 H5' : Here G} {y : Landing G}
    {fs : alloc.vec.Vec wire.Field} {ld : link.received.Received} {x5 : link.Link} (hK4 : KeygenAt H4 ρ 26)
    (hx5 : LinkRel .committed x5 H5) (hte5 : H5.l.task = H4.l.task) (hO : SendOut fs ld H5' y) (hf : HeadFrame H4 H5' false y)
    (hfr : ∀ c ∈ fs.val, c.from = Side.Old) (sy : open.Symbols field.Fp) (hcnt : sy.count = 1536#usize) :
    ∃ tz x6 bits bf y2 yf yq qf,
      «open».Symbols.open_at Moulin_majority_fullOpenOpens Moulin_majority_fullOpenOpener sy x5 ld 0#usize 0#usize =
        ok (tz, x6) ∧
      key.at_zero Moulin_majority_fullFieldScalar ld 0#usize Side.Old 1#usize = ok (bits, bf) ∧
      key.at_zero Moulin_majority_fullFieldScalar ld 0#usize Side.Old 2#usize = ok (y2, yf) ∧
      key.at_zero field.Fq.Insts.Moulin_majority_fullFieldScalar ld 0#usize Side.Old 3#usize = ok (yq, qf) ∧
      LinkRel .committed x6 H5 ∧ x6.line = x5.line ∧ x6.passed = x5.passed ∧ x6.keys = x5.keys ∧
      match fit G.point H4.l.task.parties H4.l.task.f y.lst with
      | none => key.listed tz (bf && yf && qf) = ok (.Err (.Failed .OpenedDegree))
      | some c =>
        (∃ v, tz = .Ok v ∧ Check.Tab Check.IsP v.val 1536 fun k => (c (k % (H4.l.task.f + 1)) (k / (H4.l.task.f + 1))).1) ∧
        bf = true ∧ yf = true ∧ qf = true ∧
        Check.Tab Check.IsP bits.val 2 (fun k => (c 0 (ceilDiv 1536 (H4.l.task.f + 1) + k)).1) ∧
        Check.Tab Check.IsP y2.val 21 (fun k => (c 0 (ceilDiv 1536 (H4.l.task.f + 1) + 2 + k)).1) ∧
        Check.Tab Check.IsQ yq.val 21 (fun k => (c 0 k).2) := by
  set t := H4.l.task with ht
  set g := ceilDiv 1536 (t.f + 1) with hg
  have hfl : t.rounds.getD H4.l.n [] = [.echo "T" t.partyList t.partyList (tForm t) []] := by
    rw [ht, hK4.task, hK4.count]; simp [Task.rounds, checkRounds]
  obtain ⟨kept, common, priv, hL, hc, hld, hlst⟩ := landed_one_listed hO hf hK4.attempts hfl
    (by simpa [Field.senders] using olds_nodup t) (Or.inr ⟨_, _, _, _, _, rfl⟩)
  have hfrom : ∀ h0, (ld.fields.val[0]'h0).from = Side.Old := fun h0 => by
    subst hld; exact hfr _ (List.getElem_mem h0)
  have hnd := numL_olds_nodup halfP hok hK4.ok (t := H4.l.task)
  have hrdP : ∀ n : ℕ, ∀ bs : Bytes, bs.length = Form.size [(false, n)] → ∀ k (hk : k < n),
      (fun (v : Vals) k => (v k).1) (MoulinMajority.unpack [(false, n)] bs) k =
        (((Bits.taken (width false) n bs)[k]'(by simpa using hk)) : ZMod Moulin.P) := fun n bs hl k hk => by
    show (MoulinMajority.unpack [(false, n)] bs k).1 = _
    rw [Bits.taken_unpack false hl (by simpa using hk)]; simp
  have hrdQ : ∀ n : ℕ, ∀ bs : Bytes, bs.length = Form.size [(true, n)] → ∀ k (hk : k < n),
      (fun (v : Vals) k => (v k).2) (MoulinMajority.unpack [(true, n)] bs) k =
        (((Bits.taken (width true) n bs)[k]'(by simpa using hk)) : ZMod q) := fun n bs hl k hk => by
    show (MoulinMajority.unpack [(true, n)] bs k).2 = _
    rw [Bits.taken_unpack true hl (by simpa using hk)]; simp
  have hB := t_read_vec hok hK4 hO hf hfr fpLaws (fun _ => rfl) fp_bits (by decide) 1#usize [(false, g)]
    [(false, 21), (true, 21)] (false, 2) (by simp [tForm, Task.groups, hg, ht]) rfl (by simp [width]) (by norm_num)
    (fun v k => (v k).1) (hrdP 2) hnd
  have hY := t_read_vec hok hK4 hO hf hfr fpLaws (fun _ => rfl) fp_bits (by decide) 2#usize [(false, g), (false, 2)]
    [(true, 21)] (false, 21) (by simp [tForm, Task.groups, hg, ht]) rfl (by simp [width]) (by norm_num)
    (fun v k => (v k).1) (hrdP 21) hnd
  have hQ := t_read_vec hok hK4 hO hf hfr fqLaws (fun _ => rfl) fq_bits' (by decide) 3#usize
    [(false, g), (false, 2), (false, 21)] [] (true, 21) (by simp [tForm, Task.groups, hg, ht]) rfl (by simp [width])
    (by norm_num) (fun v k => (v k).2) (hrdQ 21) (numL_olds_nodup halfQ hok hK4.ok (t := H4.l.task))
  have hte5' : H5.l.task = H4.l.task := hte5
  have hcr : QuorumIs x5.quorum.val H4.l.task := by rw [← hte5']; exact hx5.1.group
  have hPI : PartyIs Moulin_majority_fullOpenOpener x5.quorum.val H4.l.task
      (fun p => LinkRel .committed p H5 ∧ p.line = x5.line ∧ p.passed = x5.passed ∧ p.keys = x5.keys) :=
    { group := fun p hp => (spec_ok _).2 (by rw [← hte5']; exact hp.1.1.group)
      link := fun p => (spec_ok _).2 trivial
      is := hcr, ok := hok, points := hK4.np, small := hK4.small, task := hK4.ok }
  have hmeet : ∀ p (a b : Slice field.Fp), (LinkRel .committed p H5 ∧ p.line = x5.line ∧ p.passed = x5.passed ∧
      p.keys = x5.keys) → Moulin_majority_fullOpenOpener.meet Moulin_majority_fullFieldScalar p a b ⦃ r =>
        r.1 = .Ok () ∧ (LinkRel .committed r.2 H5 ∧ r.2.line = x5.line ∧ r.2.passed = x5.passed ∧ r.2.keys = x5.keys) ⦄ := fun p a b hp => (spec_ok _).2 ⟨rfl, hp⟩
  let R : ℕ → List (ZMod Moulin.P) := fun p => match t.partyList[p]? with
    | some j => halfRow halfP (cut (g, 0) (y.lst j)) g | none => []
  have hRl : ∀ p, p < t.partyList.length → (R p).length = g := fun p hp => by
    simp only [R, List.getElem?_eq_getElem hp, halfRow_length]
  have hsz : 8 * Form.size ([] ++ (false, g) :: [(false, 2), (false, 21), (true, 21)]) + 64 ≤ Usize.max := by
    have : g ≤ 1536 := by rw [hg]; unfold ceilDiv; exact Nat.div_le_of_le_mul (by omega)
    simp [Form.size, width]; scalar_tac
  have hE : ∀ p : Usize, p.val < t.partyList.length → ∀ out : alloc.vec.Vec field.Fp, Goods fpLaws out.val →
      out.val.length + (R p.val).length ≤ Usize.max →
      «open».append_entry Moulin_majority_fullFieldScalar out ld x5.quorum.val 0#usize 0#usize p ⦃ r =>
        ∃ l, r.val = out.val ++ l ∧ Goods fpLaws l ∧ l.map fpLaws.val = R p.val ⦄ := by
    intro p hp out hgo hroom
    have hpk : p.val < (Field.senders t (.echo "T" t.partyList t.partyList (tForm t) [])).length := by simpa [Field.senders] using hp
    have := append_entry_listed fpLaws (fun _ => rfl) fp_bits (by decide) hL hc x5.quorum.val hcr 0#usize (by simp)
      (Or.inr ⟨_, _, _, _, _, rfl⟩) p.val hpk p (by simp [hfrom, placesOf]) 0#usize (pre := [])
      (post := [(false, 2), (false, 21), (true, 21)]) (y := (false, g))
      (by simp [Field.entry, tForm, Task.groups, hg, ht]) rfl (by simp [width]) hsz (fun v k => (v k).1) (hrdP g) out
      (by rw [hRl _ hp] at hroom; exact hroom)
    refine spec_mono this fun r ⟨l, h1, h2, h3⟩ => ⟨l, h1, h2, ?_⟩
    rw [h3]
    have e := hlst p.val hpk
    have hsd : (Field.senders t (.echo "T" t.partyList t.partyList (tForm t) []))[p.val]'hpk = t.partyList[p.val]'hp := by
      simp [Field.senders]
    rw [hsd] at e
    have hent : (Field.echo "T" t.partyList t.partyList (tForm t) [] : MoulinMajority.Field G).entry H4.l.task t.partyList[p.val] =
        [(false, g), (false, 2), (false, 21), (true, 21)] := by simp [Field.entry, tForm, Task.groups, hg, ht]
    have e' := e.trans (congrArg (fun φ => MoulinMajority.unpack φ _) hent)
    have h0 : ((0#usize : Usize).val) = 0 := rfl
    simp only [h0, List.nil_append]
    rw [← e']
    simp only [R, List.getElem?_eq_getElem hp, halfRow]
    refine List.map_congr_left fun n hn => ?_
    have hn' : n < g := by simpa using hn
    simp [cut, span, skip, Form.span, halfP, hn']
  have hol : t.partyList.length ≤ 128 := olds_le hok hK4.ok
  have hgl : g ≤ 1536 := by rw [hg]; unfold ceilDiv; exact Nat.div_le_of_le_mul (by omega)
  have hfl' : ((List.range t.partyList.length).flatMap R).length = g * t.partyList.length := by
    rw [List.length_flatMap]
    rw [List.sum_eq_card_nsmul _ g (by
      intro a ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      exact hRl p (List.mem_range.1 hp))]
    simp [Nat.mul_comm]
  have hOA := open_open_at_spec Moulin_majority_fullOpenOpens Moulin_majority_fullOpenOpener fpLaws
    (fun p => LinkRel .committed p H5 ∧ p.line = x5.line ∧ p.passed = x5.passed ∧ p.keys = x5.keys) hPI hmeet sy x5 ⟨hx5, rfl, rfl, rfl⟩ ld 0#usize 0#usize R hE
    ⟨g, hRl⟩ (by rw [hfl']; have := Nat.mul_le_mul hgl hol; omega)
    (by rw [hfl']; have := Nat.mul_le_mul (Nat.mul_le_mul hgl hol) hol; scalar_tac)
  obtain ⟨⟨tz, x6⟩, htz, hpost, hinv⟩ := spec_imp_exists hOA
  unfold AtZero at hB hY hQ
  obtain ⟨⟨bits, bf⟩, hb1, hbT, hbF⟩ := spec_imp_exists hB
  obtain ⟨⟨y2, yf⟩, hy1, hyT, hyF⟩ := spec_imp_exists hY
  obtain ⟨⟨yq, qf⟩, hq1, hqT, hqF⟩ := spec_imp_exists hQ
  have hsp1 : Form.span [(false, g)] = (g, 0) := by simp [Form.span, span]
  have hsp2 : Form.span [(false, g), (false, 2)] = (g + 2, 0) := by simp [Form.span, span]
  have hsp3 : Form.span [(false, g), (false, 2), (false, 21)] = (g + 2 + 21, 0) := by simp [Form.span, span]
  simp only [hsp1, hsp2, hsp3] at hbT hbF hyT hyF hqT hqF
  set lst := y.lst with hlstd
  rw [cols_congr (col' := fun j k => (lst j (g + k)).1) fun j _ k hk => rd_fst 2 (g, 0) (lst j) hk] at hbF
  rw [cols_congr (col' := fun j k => (lst j (g + 2 + k)).1) fun j _ k hk => rd_fst 21 (g + 2, 0) (lst j) hk] at hyF
  rw [cols_congr (col' := fun j k => (lst j k).2) fun j _ k hk => by simpa using rd_snd 21 (g + 2 + 21, 0) (lst j) hk]
    at hqF
  have hsend : (Field.echo "T" t.partyList t.partyList (tForm t) [] : MoulinMajority.Field G).senders H4.l.task = H4.l.task.partyList := by
    simp [Field.senders]; rfl
  have hcut := olds_cut (x := tForm t) hsend (fun j _ => by simp [Field.entry]) hlst
  have hspT : Form.span (tForm t) = (g + 2 + 21, 21) := by simp [tForm, Form.span, span, Task.groups, hg, ht]
  rw [hspT] at hcut
  obtain ⟨hiff, hval⟩ := olds_fit hok hK4.ok (s := (g + 2 + 21, 21)) (lst := lst) hcut
  rw [Check.cols_add, Check.cols_add] at hiff
  let ys : Party G → Vals := fun j => cut (g, 0) (lst j)
  have hys1 : ∀ j k, k < g → (ys j k).1 = (lst j k).1 := fun j k hk => by simp [ys, cut, hk]
  have hysz : ∀ j n, halfP.other (ys j n) := fun j n => by simp [ys, cut, halfP]
  have hysc : ∀ j n, g ≤ n → ys j n = 0 := fun j n hn => by
    simp only [ys, cut]; ext <;> simp [show ¬ n < g by omega]
  have hrows : (List.range t.partyList.length).flatMap R = rowsOf halfP t ys g := by
    unfold rowsOf List.flatMap
    congr 1
    apply List.ext_getElem
    · simp
    · intro k h1 h2
      simp only [List.getElem_map, List.getElem_range, R]
      rw [List.getElem?_eq_getElem (by simpa using h1)]
  obtain ⟨hiffS, -⟩ := olds_fit hok hK4.ok (s := (g, 0)) (lst := ys) (fun j _ => by
    funext k; simp only [ys, cut]; by_cases hk : k < g <;> simp [hk])
  have hsym : (openedL t ((List.range t.partyList.length).flatMap R)).2 = none ↔
      Check.Cols G.point H4.l.task.partyList H4.l.task.f g (fun j k => (lst j k).1) := by
    rw [hrows, land_coef_none halfP hok hK4.ok hysz hysc, hiffS, cols_congr (col' := fun j k => (lst j k).1)
      fun j _ k hk => hys1 j k hk]
    exact ⟨fun h => h.1, fun h => ⟨h, fun k hk => absurd hk (Nat.not_lt_zero _)⟩⟩
  obtain ⟨r7, hr7, hr7v⟩ := spec_imp_exists (listed_spec tz (bf && yf && qf))
  refine ⟨tz, x6, bits, bf, y2, yf, yq, qf, htz, hb1, hy1, hq1, hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2, ?_⟩
  cases hfit : fit G.point t.parties t.f lst with
  | none =>
    have hno : ¬ (((Check.Cols G.point H4.l.task.partyList H4.l.task.f g (fun j k => (lst j k).1) ∧
        Check.Cols G.point H4.l.task.partyList H4.l.task.f 2 (fun j k => (lst j (g + k)).1)) ∧
        Check.Cols G.point H4.l.task.partyList H4.l.task.f 21 (fun j k => (lst j (g + 2 + k)).1)) ∧
        Check.Cols G.point H4.l.task.partyList H4.l.task.f 21 (fun j k => (lst j k).2)) := by
      intro h; have := hiff.2 h; rw [hfit] at this; exact absurd this (by simp)
    rw [hr7, hr7v]
    cases tz with
    | Ok v =>
      obtain ⟨hs0, -, -⟩ := hpost
      have hS := hsym.1 hs0
      by_cases hb : (bf && yf && qf) = true
      · simp only [Bool.and_eq_true] at hb
        exact absurd ⟨⟨⟨hS, hbF.1 hb.1.1⟩, hyF.1 hb.1.2⟩, hqF.1 hb.2⟩ hno
      · simp [hb]
    | Err e =>
      obtain ⟨-, rfl⟩ := hpost
      rfl
  | some c =>
    obtain ⟨⟨⟨hS, h2⟩, h21⟩, hq21⟩ := hiff.1 (by rw [hfit]; rfl)
    have hbf := hbF.2 h2
    have hyf := hyF.2 h21
    have hqf := hqF.2 hq21
    have hA := Check.apart_olds hok hK4.ok (t := H4.l.task)
    have hmem : ∀ a, a ∈ H4.l.task.partyList ↔ a ∈ t.parties := fun a => Finset.mem_sort _
    have hinj : Set.InjOn G.point (t.parties : Set (Party G)) := fun a ha b hb e =>
      hA.2.1 ((hmem a).2 ha) ((hmem b).2 hb) e
    have h128 : ∀ a ∈ t.parties, G.point a ≤ 128 := fun a ha => hA.2.2.1 a ((hmem a).2 ha)
    have hfo : t.f + 1 ≤ t.parties.card := by
      have := hA.2.2.2; rwa [show H4.l.task.partyList.length = t.parties.card from Finset.length_sort _] at this
    have hval0 := hval c hfit
    have tabP : ∀ {l : List field.Fp} {n : ℕ} {z z' : ℕ → Fp},
        Check.Tab (fun a v => fpLaws.good a ∧ fpLaws.val a = v) l n z → (∀ k < n, z k = z' k) → Check.Tab Check.IsP l n z' :=
      fun h e => (h.congr e).mono fun _ _ h => h
    have tabQ : ∀ {l : List field.Fq} {n : ℕ} {z z' : ℕ → Fq},
        Check.Tab (fun a v => fqLaws.good a ∧ fqLaws.val a = v) l n z → (∀ k < n, z k = z' k) → Check.Tab Check.IsQ l n z' :=
      fun h e => (h.congr e).mono fun _ _ h => h
    cases tz with
    | Err e => exact absurd (hsym.2 hS) hpost.1
    | Ok v =>
      obtain ⟨hs0, hgv, hvv⟩ := hpost
      have hfys : (fit G.point t.parties t.f ys).isSome := (land_coef_none halfP hok hK4.ok hysz hysc).1 (by rw [← hrows]; exact hs0)
      obtain ⟨c2, hc2⟩ := Option.isSome_iff_exists.1 hfys
      have hco := land_coef_values halfP hok hK4.ok (count := g) hysz hc2
      have hcc : ∀ r ≤ t.f, c2 r = cut (g, 0) (c r) := fit_unique hinj h128 hfo hc2 fun j hj => by
        show cut (g, 0) (lst j) = _
        rw [fit_spec hfit j hj, cut_curve]
      have hgf : 1536 ≤ g * (t.f + 1) := by
        have h1 := Nat.div_add_mod (1536 + (t.f + 1) - 1) (t.f + 1)
        have h2 := Nat.mod_lt (1536 + (t.f + 1) - 1) (show 0 < t.f + 1 by omega)
        rw [hg]; unfold ceilDiv; rw [Nat.mul_comm]; omega
      rw [hrows, hco, hcnt, take_flatMap_range _ g (t.f + 1) _ (by omega) (by simpa using hgf)] at hvv
      refine ⟨⟨v, rfl, ?_⟩, hbf, hyf, hqf, ?_, ?_, ?_⟩
      · refine ((tab_of_goods hgv hvv).congr fun k hk => ?_).mono fun _ _ h => h
        have hkg : k / (t.f + 1) < g := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]; simp at hk; omega
        rw [hcc _ (Nat.le_of_lt_succ (Nat.mod_lt _ (by omega)))]
        simp [halfP, cut, hkg]
      · exact tabP hbT fun k hk => by rw [(hval0 (g + k)).1]; congr 1; funext j; exact rd_fst 2 (g, 0) (lst j) hk
      · exact tabP hyT fun k hk => by rw [(hval0 (g + 2 + k)).1]; congr 1; funext j; exact rd_fst 21 (g + 2, 0) (lst j) hk
      · exact tabQ hqT fun k hk => by
          rw [(hval0 k).2]; congr 1; funext j; simpa using rd_snd 21 (g + 2 + 21, 0) (lst j) hk

end Refine.MoulinMajorityFull
