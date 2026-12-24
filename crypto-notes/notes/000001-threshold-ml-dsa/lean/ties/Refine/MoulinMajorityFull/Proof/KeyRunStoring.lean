import Refine.MoulinMajorityFull.Proof.KeyRunMade
import Refine.MoulinMajorityFull.Proof.KeyRunOwes
import Refine.MoulinMajorityFull.Proof.KeyRunStored
import Refine.MoulinMajorityFull.Proof.ReshareJoinLemmas
import Refine.MoulinMajorityFull.Proof.ReshareJoinLine
import Refine.MoulinMajorityFull.Proof.StartSeam
open Common _root_.Rust MoulinMajority
open moulin_majority_full.key_share
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical Shared.Games Moulin.Proof moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem saved_fits_at_make (hok : G.Ok) (close : Gapless G) {sv : Saved} {ρ : ℕ} {i : Party G} {keys : Party G → Bytes}
    {row : Bytes} (hi : i ∈ G.members ρ) (hcalled : sv.called.length = 64) (hroster : CommitteeFits sv.committee)
    (hN : committeeSize sv.committee = (G.members ρ).card) (hseat : sv.party = G.point i) (horigin : sv.origin = [])
    (hkeys : sv.keys = row) (hrow : row.length = 64 * (allParties (Task.keygen ρ : MoulinMajority.Task G)).length)
    (hblk : ∀ p j, partyOfPlace (Task.keygen ρ : MoulinMajority.Task G) p = some j → j ≠ i → blockAt 64 p row = keys j) :
    sv.Fits ∧ sv.At i keys := by
  have hhome : G.committee i = ρ := by simpa [Setup.members] using hi
  have holds : (Task.keygen ρ : MoulinMajority.Task G).partyList = (G.members ρ).sort (· ≤ ·) := rfl
  have hall : allParties (Task.keygen ρ : MoulinMajority.Task G) = (G.members ρ).sort (· ≤ ·) := by
    simp [allParties, holds, Task.receiverList, show (Task.keygen ρ : MoulinMajority.Task G).receivers = ∅ from rfl]
  have hpts := partyPoints_on (ρ := ρ) hok close
  have hlen : (allParties (Task.keygen ρ : MoulinMajority.Task G)).length = (G.members ρ).card := by rw [hall, Finset.length_sort]
  refine ⟨⟨hcalled, hroster, ⟨by rw [hseat]; exact (hok.1 i).1, by rw [hseat, hN, ← hhome]; exact close i⟩,
    Or.inl horigin, by rw [hkeys, hrow, hlen, hN]⟩, ⟨by rw [hN, hhome], hseat, ?_⟩⟩
  intro j hj hne
  rw [hhome] at hj
  have hjs : j ∈ (G.members ρ).sort (· ≤ ·) := (Finset.mem_sort _).2 hj
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hjs
  have hpm : G.point ((G.members ρ).sort (· ≤ ·))[m] = m + 1 := by
    have e := congrArg (·[m]?) hpts
    have hm' : m < (G.members ρ).card := by simpa [Finset.length_sort] using hm
    simp only [partyPoints, List.getElem?_map, List.getElem?_eq_getElem hm, Option.map_some] at e
    rw [List.getElem?_range' hm'] at e
    have e' := Option.some.inj e
    omega
  have hs : partyOfPlace (Task.keygen ρ : MoulinMajority.Task G) m = some ((G.members ρ).sort (· ≤ ·))[m] := by
    show (allParties (Task.keygen ρ : MoulinMajority.Task G))[m]? = _
    rw [hall, List.getElem?_eq_getElem hm]
  rw [hpm, ← hblk m _ hs hne, Saved.pair, hkeys, blockAt]
  congr 2

omit X in
theorem tabP_of_valAt {l : List field.Fp} {n : ℕ} {f : ℕ → Moulin.Fp} (hl : l.length = n) (hg : ∀ a ∈ l, FpOk a)
    (hv : ∀ i < n, valAt fpOf l i = f i) : Check.Tab Check.IsP l n f := by
  refine ⟨hl, fun i hi => ⟨hg _ (List.getElem_mem hi), ?_⟩⟩
  have e := hv i (hl ▸ hi)
  simp only [valAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
    Option.getD_some] at e
  exact e
omit X in
theorem tabQ_of_valAt {l : List field.Fq} {n : ℕ} {f : ℕ → Fq} (hl : l.length = n) (hg : ∀ a ∈ l, FqOk a)
    (hv : ∀ i < n, valAt fqOf l i = f i) : Check.Tab Check.IsQ l n f := by
  refine ⟨hl, fun i hi => ⟨hg _ (List.getElem_mem hi), ?_⟩⟩
  have e := hv i (hl ▸ hi)
  simp only [valAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
    Option.getD_some] at e
  exact e
omit X in
theorem valAt_append_left {l m : List field.Fp} {i : ℕ} (h : i < l.length) : valAt fpOf (l ++ m) i = valAt fpOf l i := by
  simp only [valAt, List.map_append, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simpa using h), List.getElem?_map]
omit X in
theorem valAt_append_right {l m : List field.Fp} {i : ℕ} (h : l.length ≤ i) :
    valAt fpOf (l ++ m) i = valAt fpOf m (i - l.length) := by
  simp only [valAt, List.map_append, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simpa using h), List.length_map, List.getElem?_map]
omit X in
theorem valAt_take {l : List field.Fp} {n i : ℕ} (h : i < n) : valAt fpOf (l.take n) i = valAt fpOf l i := by
  simp [valAt, List.getD_eq_getElem?_getD, h]

structure StoreFacts (d : Duty G) (roster : Committee) (x : link.Link) (H : Here G) : Prop where
  (committee : bytes roster.val = d.committee)
  (fits : CommitteeFits d.committee)
  (point : d.point = G.point H.l.party)
  (origin : d.origin = [])
  (gap : Gapless G)
  (count : committeeSize d.committee = (G.members (G.committee H.l.party)).card)

def keyReport (q : Last Unit × Here G) : Prg (Last Bytes × Here G) :=
  (match q.1 with
    | .done _ => (fun H' : Here G => (Last.done H'.report : Last Bytes)) <$> get
    | .last m => (pure (Last.last m) : Run G (Last Bytes))).run q.2

theorem keyed_store_meets (hok : G.Ok) (hw : System.Platform.numBits = 64) {ρ : ℕ} (d : Duty G) (keep : OutputShares)
    {x : link.Link} {H : Here G} (hx : LinkRel .committed x H) (hK : KeygenAt H ρ 27)
    (hpassed : x.passed.bv = LinkMath.bitOf true key.CHECKED.val ||| LinkMath.bitOf true key.COINS.val |||
      LinkMath.bitOf true key.LISTS.val ||| LinkMath.bitOf true key.RANGE.val ||| LinkMath.bitOf true key.TIES.val)
    (hbare : link.line.Line.bare x.line = false) (made : key.Made) (hm : MadeIs made keep) {pk : fips.PublicKey}
    {mv : moved.Moved} {rec : KeyInfo} {share : OutputShares → Vals} (hop : OpenedKey pk mv rec share keep)
    (roster : Committee) (hs : StoreFacts d roster x H)
    (hrow : (bytes x.keys.val.val).length = 64 * (allParties H.l.task).length) :
    Meets X.toTables (·.line) endKind (key.keyed_store x made pk mv roster)
      ((lateP (partyRole X.K) keep (serve d keep) (storing H.l.task.parties rec share)).run H >>= keyReport) x.line
      (fun r _ v => ∃ b, r = .Ok b ∧ v.1 = .done (bytes b.val)) := by
  unfold key.keyed_store
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine Check.meets_step key_s_spec fun S hS => ?_
  refine Check.meets_step (vec_index_to made.tied S (by rw [hm.tiedLen, hS]; norm_num)) fun s3 hs3 => ?_
  have hgmd : (alloc.vec.Vec.deref made.gm).val = made.gm.val := by simp [alloc.vec.Vec.deref]
  have hmqd : (alloc.vec.Vec.deref made.mq).val = made.mq.val := by simp [alloc.vec.Vec.deref]
  refine Check.meets_step (joined_spec field.Fp.Insts.Moulin_majority_fullFieldScalar (fun _ => rfl) s3 (alloc.vec.Vec.deref made.gm)
    (by rw [hs3, hgmd, List.length_take, hm.tiedLen, hm.gmLen, hS]; scalar_tac)) fun shp hsh => ?_
  refine Check.meets_step (link_party_spec hok hx.1 hK.np) fun seat hseat => ?_
  refine Check.meets_step (Moved.share_spec mv (alloc.vec.Vec.deref made.mq) (by rw [hmqd]; exact hm.mqOk)
    hop.2.2.2.1 hop.2.2.2.2.1) fun shq hshq => ?_
  simp only [show alloc.sync.Arc.Insts.CoreCloneClone.clone alloc.alloc.Global.Insts.CoreAllocAllocatorClone x.keys =
    ok x.keys from rfl, bind_tc_ok, core.mem.drop, Std.lift]
  rw [owes_five x hpassed, bind_tc_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  have hseatO : H.l.party ∈ G.members ρ := by have := hK.party; rw [hK.task] at this; exact this
  have hhome : G.committee H.l.party = ρ := by simpa [Setup.members] using hseatO
  have hshl : shp.val.length = 2944 := by
    rw [hsh, hs3, hgmd, List.length_append, List.length_take, hm.tiedLen, hm.gmLen, hS]; rfl
  have hshp : HoldsP shp.val 2944 (share keep) := by
    rw [Check.holdsP_tab]
    refine tabP_of_valAt hshl (fun a ha => ?_) (fun k hk => ?_)
    · rw [hsh] at ha
      rcases List.mem_append.1 ha with h | h
      · rw [hs3] at h; exact hm.tiedOk a (List.mem_of_mem_take h)
      · rw [hgmd] at h; exact hm.gmOk a h
    · rw [hop.2.2.2.2.2.2 k hk, hsh]
      have hs3l : s3.val.length = 2816 := by rw [hs3, List.length_take, hm.tiedLen, hS]; rfl
      by_cases h1 : k < 2816
      · rw [valAt_append_left (by rw [hs3l]; exact h1), hs3, valAt_take (by rw [hS]; exact h1)]
        have e := hm.tied k (by omega); rw [if_pos h1] at e; exact e
      · rw [valAt_append_right (by rw [hs3l]; omega), hs3l, hgmd, hm.gm (k - 2816) (by omega),
          show 2816 + (k - 2816) = k by omega]
  have hshq : HoldsQ shq.val 1280 (share keep) := by
    rw [Check.holdsQ_tab]
    obtain ⟨hql, hqg, hqv⟩ := hshq
    have hql' : shq.val.length = 1280 := by rw [hql, hmqd, hm.mqLen, hop.2.1]; have := hop.2.2.1; omega
    refine tabQ_of_valAt hql' hqg (fun k hk => ?_)
    rw [hqv k (by rw [hql']; exact hk), hmqd, hm.mq k (by omega), (hop.2.2.2.2.2.1 k hk)]
  let r : Saved := ⟨H.l.digest, d.committee, G.point H.l.party, rec.rho, rec.t, [], share keep, bytes x.keys.val.val⟩
  let rc : KeyShare :=
    { «name» := x.digest, committee := roster, party := seat, key := pk, origin := alloc.vec.Vec.new U8, share := shp,
      share_q := shq, keys := x.keys }
  have hRI : KeyShareIs X.toTables rc r :=
    ⟨hx.1.digest hx.2.1, hs.committee, hseat, hop.1, rfl, hshp, hshq, rfl⟩
  have hFA : r.Fits ∧ r.At H.l.party H.keys := by
    refine saved_fits_at_make hok hs.gap hseatO (by show H.l.digest.length = 64; rw [← hx.1.digest hx.2.1]; simp [bytes])
      hs.fits (by show committeeSize d.committee = _; rw [hs.count, hhome]) rfl rfl rfl (by rw [hrow, hK.task])
      (fun p j hpj hne => hx.1.keys (by rw [hK.bare]; simp) p j (by rw [hK.task]; exact hpj) hne ?_)
    have hm' : j ∈ H.l.task.partyList := by
      rw [hK.task]; simp only [partyOfPlace] at hpj
      have := List.mem_of_getElem? hpj
      simpa [Task.receiverList, show (Task.keygen ρ : MoulinMajority.Task G).receivers = ∅ from rfl] using this
    have := hK.keys j hm' hne
    intro e; rw [e] at this; simp at this
  have hFit := hFA.1
  have hAt := hFA.2
  have hst := store_meets hok hs.gap hRI hFit hAt rfl rfl (by rw [hs.point]) rfl rfl (by rw [hs.origin]) x.line hbare
  have hst2 := meets_line (P := ShortLine) (meets_learns hst (learns_store X.toTables d rec (share keep) H x.line))
    (store_short X.toTables d rec (share keep) H hx.2.2.2)
  show Meets _ _ _ _ ((lateP (partyRole X.K) keep (serve d keep) (.ask (.store rec share) _)).run H >>= keyReport) _ _
  simp only [lateP, StateT.run_bind]
  rw [LawfulMonad.bind_assoc]
  refine meets_bind_line_pair hst2 ?_ ?_
  · rintro t l' ⟨u, H1⟩ ⟨⟨rfl, hH1⟩, hsl⟩
    simp only at hH1
    subst hH1
    obtain ⟨fs, hfs, -⟩ := spec_imp_exists (rounds_empty_spec (G := G) wire.Name.Stored)
    show Meets _ _ _ (Bind.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _) _ _ _
    rw [bind_tc_ok]
    show Meets _ _ _ (Bind.bind (rounds.empty wire.Name.Stored) _) _ _ _
    rw [hfs, bind_tc_ok]
    set H1 : Here G := { H with report := (storedAt X.toTables d rec (share keep) H).report } with hH1d
    have hx1 : LinkRel .committed { x with line := l' } H1 :=
      ⟨⟨hx.1.group, hx.1.place, hx.1.keys, hx.1.sid, hx.1.digest, hx.1.round, hx.1.runs, hx.1.erased, hx.1.early, hx.1.seeds,
        hx.1.mode, hx.1.showing⟩, hx.2.1, hx.2.2.1, hsl⟩
    have hK1 : KeygenAt H1 ρ 27 := ⟨hK.task, hK.count, hK.attempts, hK.bare, hK.party, hK.keys, hK.ok, hK.np, hK.small, hK.shows⟩
    have hLs := landsLate_party (keep := keep) hok hx1 hK1 (by norm_num) (by norm_num) { echo := H.l.task.parties }
      (stored_ok hok hK1 hfs)
    unfold vecOne at hLs
    have hfly : Meets X.toTables (fun y : link.Link => y.line) endKind
        ({ x with line := l' }.exchange fs (alloc.slice.Slice.into_vec
          (Array.make 1#usize [alloc.vec.Vec.new U8] (by simp)).to_slice))
        ((lateP (partyRole X.K) keep (serve d keep)
          (exchange ({ echo := H.l.task.parties } : Outgoing G OutputShares) >>= fun _ => PartySteps.done ())).run H1) l'
        fun t y w => ∃ dl, t = .Ok dl ∧ LinkRel .committed y w.2 ∧ w.2.report = H1.report ∧ w.1 = .done () := by
      have hm := meets_round_late_pair (k := fun _ _ => PartySteps.done ()) (serve := serve d keep)
        (R := fun t y w => ∃ dl, t = .Ok dl ∧ LinkRel .committed y w.2 ∧ w.2.report = H1.report ∧ w.1 = .done ()) hLs
        (K := fun r L => Result.ok (r, L))
        (fun dl L' r' l'' σ' h => meets_pure rfl rfl ⟨dl, rfl, h.1, h.2.2.2.2.2.2.2.2.1, rfl⟩) (fun e L' => rfl)
      rw [bind_pair_ok] at hm
      exact hm
    show Meets _ _ _ _ ((lateP (partyRole X.K) keep (serve d keep)
      ((exchange ({ echo := H.l.task.parties } : Outgoing G OutputShares) >>= fun _ => PartySteps.done ()) >>= fun _ => ask (.report rec))).run H1
        >>= keyReport) _ _
    rw [lateP_bind, StateT.run_bind, LawfulMonad.bind_assoc]
    refine meets_bind_pair hfly ?_ ?_
    · rintro t8 x8 ⟨w8, H2⟩ ⟨dl, rfl, hR2, hrep2, rfl⟩
      simp only [bind_tc_ok]
      obtain ⟨v4, e4, hv4⟩ := spec_imp_exists (keyShare_reported_spec (X := X) hRI hFit)
      rw [e4, bind_tc_ok]
      have hrep : H2.report = (r.report X.toTables).write := by
        rw [hrep2, hH1d]
        show (storedAt X.toTables d rec r.share H).report = _
        rw [storedAt_saved (X := X.toTables) hok hs.gap hFit hAt rfl rfl (by rw [hs.point]) rfl rfl (by rw [hs.origin])]
      exact meets_pure rfl rfl ⟨v4, rfl, by show Last.done H2.report = _; rw [hrep, hv4]⟩
    · intro t' L1 h hk
      obtain ⟨e, rfl⟩ := endKind_err hk
      refine ⟨.Err e, by simp [Check.branch_err, Check.residual_err], ?_⟩
      cases e with
      | Failed x => cases x <;> exact hk
      | _ => exact hk
  · intro t L h hk
    obtain ⟨e, rfl⟩ := endKind_err hk
    refine ⟨.Err e, { x with line := L }, by simp [Check.branch_err, Check.residual_err], rfl, ?_⟩
    cases e with
    | Failed x => cases x <;> exact hk
    | _ => exact hk

end Refine.MoulinMajorityFull
