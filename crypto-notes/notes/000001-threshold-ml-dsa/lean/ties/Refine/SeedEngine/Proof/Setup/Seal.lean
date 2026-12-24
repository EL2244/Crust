import Refine.SeedEngine.Proof.Setup.Base
/-! # The set-up: what a sealed run adds to the steps -/
noncomputable section
namespace Refine.SeedEngine.Proof.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Common (Bytes)
open Refine.Mldsa (Gives Took read)
variable {s : setup.Setup} {h : Holder}

theorem held_eq (x y : Array U8 64#usize × Usize) : Pair.Insts.CoreCmpPartialEqPair.eq
    (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8) core.cmp.PartialEqUsize x y = ok (decide (x = y)) := by
  obtain ⟨a, i⟩ := x
  obtain ⟨b, j⟩ := y
  simp only [Pair.Insts.CoreCmpPartialEqPair.eq, array_eq, bind_tc_ok]
  by_cases c : a = b <;> simp [c]
theorem held_inj : Function.Injective fun a : Array U8 64#usize × Usize => (bytes a.1.val, a.2.val) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ e
  exact Prod.ext (Std.Array.ext _ _ (bytes_injective (Prod.mk.inj e).1)) (UScalar.eq_of_val_eq (Prod.mk.inj e).2)
theorem _root_.Refine.SeedEngine.Is.renamed (H : Is s h) (a : Array U8 64#usize) :
    Is { s with keys := { s.keys with «name» := a } } { h with sid := bytes a.val } :=
  have F := H.keys.fit
  have nf := F.named
  ⟨⟨⟨F.kin, F.serves, F.me, F.pairs, F.own, F.sets, F.seeds, F.crews, F.covers, F.tag, by simpa only [NameFits, H.keys.run] using nf, rfl⟩,
    H.keys.terms, H.keys.me, rfl, H.keys.pairs, H.keys.keys, H.keys.run, H.keys.marks⟩,
    H.round, H.kems, H.count, H.sized, H.own, H.fresh, H.salt, H.held, H.without, H.sealing⟩
theorem _root_.Refine.SeedEngine.Is.paired (H : Is s h) (l : Usize) (ne : l.val ≠ h.me) (a : Array U8 32#usize) :
    Is { s with keys := { s.keys with pairs := s.keys.pairs.set l a } } { h with pair := Function.update h.pair l.val (bytes a.val) } := by
  have F := H.keys.fit
  refine ⟨⟨⟨F.kin, F.serves, F.me, by simpa using F.pairs, ?_, F.sets, F.seeds, F.crews, F.covers, F.tag, F.named, rfl⟩,
    H.keys.terms, H.keys.me, H.keys.sid, keyList_set H.keys.pairs l a, H.keys.keys, H.keys.run,
      fun y hy => by simpa using H.keys.marks.1 y hy, H.keys.marks.2⟩,
    H.round, H.kems, H.count, H.sized, H.own, H.fresh, H.salt, H.held, H.without, H.sealing⟩
  have := F.own
  rw [H.keys.pairs, H.keys.me] at this
  dsimp only
  rw [keyList_set H.keys.pairs, H.keys.me, ← this]
  simp [H.keys.me_lt, ne.symm]

theorem rename_spec (H : Is s h) : setup.sealed.Setup.rename s ⦃ r s' =>
    if ∃ z ∈ h.sealing, ((if h.sealing.isSome then sealedName else id) h.sid, h.me) ∈ z.names then r = .Err .Used
    else r = .Ok () ∧ Is s' { h with sid := (if h.sealing.isSome then sealedName else id) h.sid } ⦄ := by
  unfold setup.sealed.Setup.rename
  rcases H.sealing with ⟨a, b, -⟩ | ⟨x, hx, z, hz, S⟩
  · simp only [a, spec_ok, uncurry'_pair]
    rw [if_neg (by simp [b]), if_neg (by simp [b])]
    exact ⟨trivial, H⟩
  have hx : s.sealing = some x := hx
  have hz : h.sealing = some z := hz
  simp only [hx, lift, bind_tc_ok]
  step with digest_spec "seed-engine/sealed-name" _ (by unfold Label; decide) as ⟨a, ha⟩
  have ha : bytes a.val = (if h.sealing.isSome then sealedName else id) h.sid := by
    rw [ha, Deal.joined_one, to_slice_val, H.keys.sid, hz]; rfl
  have c : (a, s.keys.me) ∈ x.names.val ↔ ∃ z ∈ h.sealing, (bytes a.val, h.me) ∈ z.names := by
    rw [← List.mem_map_of_injective held_inj, S.names, H.keys.me]; simp [hz]
  rw [contains_eq _ held_eq, bind_tc_ok, deref_val, ← ha, ← hx]
  split <;> rename_i d
  · exact (spec_ok _).2 ((if_pos (c.1 (by simpa using d))).mpr rfl)
  · exact (spec_ok _).2 ((if_neg fun e => d (by simpa using c.2 e)).mpr ⟨rfl, H.renamed a⟩)

theorem echoes_spec {g : Holder} {p p' : ℕ → Prop} {f : ℕ → Bytes} (H : Is s h) (e : h.sealing = keptAt g p f) (l : Usize) (hl : l.val < h.n)
    (ne : l.val ≠ h.me) (a : Array U8 64#usize) (ha : bytes a.val = f l.val) (c : ∀ m < h.n, p' m ↔ p m ∨ m = l.val) :
    setup.sealed.Setup.echoes s l a ⦃ s' => Is s' { h with sealing := keptAt g p' f } ⦄ := by
  unfold setup.sealed.Setup.echoes
  rcases H.sealing with ⟨a, b, -⟩ | ⟨x, hx, z, hz, S⟩
  · simp only [a, spec_ok]
    refine H.resealed (fun _ _ => rfl) (.inl ⟨b, ?_⟩)
    rw [b, keptAt, eq_comm, Option.map_eq_none_iff] at e
    rw [keptAt, e]; rfl
  have hx : s.sealing = some x := hx
  have hz : h.sealing = some z := hz
  have len : x.held.val.val.length = h.n := by simpa using congrArg List.length S.kept
  simp only [hx, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair]
  step as ⟨y, back, _, hb⟩
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 (e.symm.trans hz)
  refine ⟨H.keys, H.round, H.kems, H.count, H.sized, H.own, H.fresh, H.salt, H.held, H.without,
    .inr ⟨_, rfl, { w with kept := fun l => if p' l then f l else w.kept l }, by rw [keptAt, hw]; rfl, S.on, S.lasting, S.build, S.number, S.names, ?_, ?_, S.blank⟩⟩
  · dsimp only
    rw [hb, list_set S.kept]
    refine List.map_congr_left fun m hm => ?_
    have := c m (List.mem_range.1 hm)
    by_cases d : m = l.val
    · rw [d, Function.update_self, if_pos ((c _ hl).2 (.inr rfl)), ha]
    · rw [Function.update_of_ne d]
      exact if_congr (by simp [this, d]) rfl rfl
  · rw [← S.own]
    exact if_congr (by simp [c _ H.keys.me_lt, ne.symm]) rfl rfl
theorem sentOf_spec (b : Slice U8) : setup.sealed.digest_of b ⦃ r => bytes r.val = sentOf (bytes b.val) ⦄ := by
  unfold setup.sealed.digest_of
  simp only [lift, bind_tc_ok]
  refine spec_mono (digest_spec "seed-engine/ciphertext" _ (by unfold Label; decide)) fun r hr => ?_
  rw [hr, Deal.joined_one, sentOf]
theorem sends_spec {g : Holder} {p p' : ℕ → Prop} {f : ℕ → Bytes} (H : Is s h) (e : h.sealing = keptAt g p f) (l : Usize) (hl : l.val < h.n)
    (ne : l.val ≠ h.me) (b : Slice U8) (hb : sentOf (bytes b.val) = f l.val) (c : ∀ m < h.n, p' m ↔ p m ∨ m = l.val) :
    setup.sealed.Setup.sends s l b ⦃ s' => Is s' { h with sealing := keptAt g p' f } ⦄ := by
  obtain ⟨a, ea, ha⟩ := spec_imp_exists (sentOf_spec b)
  have : setup.sealed.Setup.sends s l b = setup.sealed.Setup.echoes s l a := by
    unfold setup.sealed.Setup.sends setup.sealed.Setup.echoes
    cases s.sealing <;> simp only [ea, bind_tc_ok]
  rw [this]
  exact echoes_spec H e l hl ne a (ha.trans hb) c

/-- The digests of both ciphertexts, and the pair key with another holder l, from the ciphertext c and the secret e that l sent. -/
def bothOf (h : Holder) (l : ℕ) (c : Bytes) : Option Bytes :=
  h.sealing.map fun z => if h.me < l then z.kept l ++ sentOf c else sentOf c ++ z.kept l
def pairWith (h : Holder) (l : ℕ) (o : Option Bytes) (e : Bytes) : Bytes :=
  if h.me < l then pairOf h.sid h.me l o (h.held l) e else pairOf h.sid l h.me o e (h.held l)
theorem two_flat (a b : Array U8 64#usize) : core.slice.SliceArray.as_flattened (Array.make 2#usize [a, b]).to_slice
    ⦃ r => bytes r.val = bytes a.val ++ bytes b.val ⦄ := by
  have := @usize_big
  unfold core.slice.SliceArray.as_flattened
  rw [dif_pos (by simp; omega), spec_ok, Slice.from_val]
  simp
theorem binds_spec (H : Is s h) (l : Usize) (hl : l.val < h.n) (ne : l.val ≠ h.me) (b : Slice U8) (e : Array U8 32#usize)
    (hp : h.pair l.val = pairWith h l.val none (bytes e.val)) : setup.sealed.Setup.binds s l b e ⦃ s' => Is s' { h with
      pair := Function.update h.pair l.val (pairWith h l.val (bothOf h l.val (bytes b.val)) (bytes e.val))
      mark := Function.update h.mark l.val ((bothOf h l.val (bytes b.val)).elim (h.mark l.val) (digest "seed-engine/ciphertexts")) } ⦄ := by
  unfold setup.sealed.Setup.binds
  rcases H.sealing with ⟨a, c, -⟩ | ⟨x, hx, z, hz, S⟩
  · simp only [a, spec_ok, bothOf, c, Option.map_none, ← hp, Option.elim_none, Function.update_eq_self]
    rw [← c]
    exact H
  have hx : s.sealing = some x := hx
  have hz : h.sealing = some z := hz
  obtain ⟨y, hy, blank⟩ := S.blank
  have hy : s.keys.«seal» = some y := hy
  have len : x.held.val.val.length = h.n := by simpa using congrArg List.length S.kept
  have lp : s.keys.pairs.val.length = h.n := H.keys.fit.pairs.trans H.keys.n
  have lm : y.marks.val.length = h.n := (H.keys.marks.1 y hy).trans lp
  have lh := H.held_length
  simp only [hx, hy, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, lift, Array.to_slice_mut]
  step with sentOf_spec as ⟨got, hg⟩
  step as ⟨sent, hs⟩
  have hs : bytes sent.val = z.kept l.val := by
    have := congrArg (·[l.val]?) S.kept
    simpa [hs, len, hl] using this
  step as ⟨mine, hm⟩
  have hm : bytes mine.val = h.held l.val := by rw [hm]; exact H.held_at _
  refine spec_bind (Pₘ := fun r : Array U8 2#usize × Array U8 64#usize × Array U8 64#usize × Array U8 32#usize × Array U8 32#usize =>
    bothOf h l.val (bytes b.val) = some (bytes r.2.1.val ++ bytes r.2.2.1.val) ∧ ∀ o, pairWith h l.val (some o) (bytes e.val) =
      read (oracle "seed-engine/sealed-pair" (h.sid ++ bytes r.1.val ++ o ++ bytes r.2.2.2.1.val ++ bytes r.2.2.2.2.val)) 0 32) ?_ ?_
  · rw [bothOf, hz, Option.map_some, ← hs, ← hg]
    simp only [pairWith, pairOf, ← hm, ← H.keys.me]
    by_cases d : s.keys.me.val < l.val
    · rw [if_pos (show s.keys.me < l from d), spec_ok]; simp [d, ← byte_cast, Array.make]
    · rw [if_neg (show ¬ s.keys.me < l from d), spec_ok]; simp [d, ← byte_cast, Array.make]
  rintro ⟨ends, u, v, low, high⟩ ⟨e1, e2⟩
  dsimp only at e1 e2
  simp only [uncurry_apply_pair]
  step with two_flat u v as ⟨w, hw⟩
  step with digest_spec "seed-engine/ciphertexts" _ (by unfold Label; decide) as ⟨m, em⟩
  rw [Deal.joined_one, hw] at em
  step as ⟨_, back, _, hb⟩
  step with two_flat u v as ⟨w', hw'⟩
  step with oracle_spec "seed-engine/sealed-pair" _ (by unfold Label; decide) as ⟨st, G⟩
  step as ⟨old, back', _, hb'⟩
  step with squeeze_array st old G as ⟨_, r, er, _⟩
  have er : bytes (old.from_slice r).val = pairWith h l.val (some (bytes u.val ++ bytes v.val)) (bytes e.val) := by
    rw [er, e2, ← H.keys.sid, ← hw']; simp [joined, parts, Array.make]
  have I := H.paired l ne (old.from_slice r)
  rw [e1, ← er, Option.elim_some, ← em, hb, hb']
  have K := I.keys
  refine ⟨⟨K.bare, K.terms, K.me, K.sid, K.pairs, K.keys, K.run, fun y' hy' => ?_, fun j hj => ?_⟩, I.round, I.kems, I.count, I.sized,
    I.own, I.fresh, I.salt, I.held, I.without, .inr ⟨x, rfl, z, hz, S.on, S.lasting, S.build, S.number, S.names, S.kept, S.own, _, rfl, blank⟩⟩
  · cases hy'
    simp [lm, lp]
  · have old := H.keys.marks.2 j hj
    have hj : j < y.marks.val.length := lm ▸ hj
    by_cases d : j = l.val
    · subst d; simp [markOf, hj]
    · rw [markOf, hy] at old
      dsimp only
      rw [Function.update_of_ne d, ← old]
      simp [markOf, hj, List.getElem_set_ne (Ne.symm d)]

end Refine.SeedEngine.Proof.Setup
