import Refine.RimeEarned.Proof.Coordinator.Base
import Refine.RimeEarned.Proof.Pick
/-! # The picks and the tags of Revealed -/
noncomputable section
namespace Refine.RimeEarned.Co
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq vi IsMatrix)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group} {T : Type}
variable {y : coordinator.Coordinator} {s : Group} {F : File} {u : coordinator.Session} {t : Desk}

theorem pick_one (C : Laws φ) (h : IsGroup gx g) (u : coordinator.Session) {S vw high}
    (hS : nats u.sums.val = S ∧ Coarse g.ρ (g.ρ.nP * g.ρ.K) S) (hv : bytes u.vw.val = vw) (hh : Same u.high_seeds high ∧ high.length ≤ 2 ^ 20)
    (mu) {hi pads} (hp : IsHighs g.ρ hi pads) (j : Usize)
    (hj : j.val < g.ρ.K) (la : j.val < u.attempts.val.length) {a} (r : Option.Rel (IsAttempt φ g.ρ) u.attempts.val[j.val]! a) :
    coordinator.Session.pick u gx mu hi j
      ⦃ (Option.Rel (IsPick φ g.ρ) · (a.bind fun x => g.picks φ (bytes mu.val) vw high S pads j.val x.o x.I x.S')) ⦄ := by
  have big := usize_big; have sz := h.row.sizes; have ⟨_, _⟩ := sz.K; have ⟨_, _⟩ := sz.nR; have ⟨_, _, _⟩ := sz.nP
  have lS : u.sums.val.length = g.ρ.nP * g.ρ.K := by rw [← nats_length, hS.1, hS.2.1]
  obtain ⟨⟨t1, t2⟩, f1, f2⟩ := hp
  have t1 : hi.top.val.length = g.ρ.nP * g.ρ.K := t1
  have f1 : hi.fine.val.length = g.ρ.nR * g.ρ.K := f1
  have fj : g.ρ.nR * (j.val + 1) ≤ g.ρ.nR * g.ρ.K := Nat.mul_le_mul_left _ hj
  have fK : g.ρ.nR * g.ρ.K ≤ 287 * 129 := Nat.mul_le_mul ‹_› ‹_›
  have pj : g.ρ.nP * (j.val + 1) ≤ g.ρ.nP * g.ρ.K := Nat.mul_le_mul_left _ hj
  have pK : g.ρ.nP * g.ρ.K ≤ 2048 * 129 := Nat.mul_le_mul ‹_› ‹_›
  rw [Nat.mul_succ] at fj pj
  have cut (n : Usize) {N : ℕ} (hn : n.val = N) (hN : N * j.val + N ≤ 2 ^ 20) {β : Type} {k : Usize → Usize → Result β} {Q : β → Prop}
      (hk : ∀ a b : Usize, a.val = N * j.val → b.val = a.val + N → k a b ⦃ Q ⦄) :
      (do let a ← n * j; let i ← j + 1#usize; let b ← n * i; k a b) ⦃ Q ⦄ := by
    subst hn
    refine spec_bind (Usize.mul_spec (x := n) (y := j) (by omega)) fun a ea => ?_
    step as ⟨i, ei⟩
    refine spec_bind (Usize.mul_spec (x := n) (y := i) (by rw [ei, Nat.mul_succ]; omega)) fun b eb => hk a b ea ?_
    rw [eb, ei, Nat.mul_succ, ea]
  unfold coordinator.Session.pick
  refine spec_bind (vec_index u.attempts j la) fun o ho => ?_
  rw [← ho] at r
  simp only [core.option.Option.as_ref, bind_tc_ok]
  cases r with
  | none => exact try_none rfl ((spec_ok _).2 .none)
  | @some p a r =>
  refine try_some ?_
  refine spec_bind (row_refined_spec h.row) fun n hn => spec_bind (row_places_spec h.row) fun m hm => ?_
  refine cut m hm (by omega) fun a1 a4 e1 e4 => spec_bind (vec_part u.sums a1 a4 g.ρ.nP e4 (by omega)) fun s es => ?_
  refine cut m hm (by omega) fun a6 a9 e6 e9 => spec_bind (vec_part hi.top a6 a9 g.ρ.nP e9 (by omega)) fun s1 es1 => ?_
  refine cut n hn (by omega) fun a10 a12 e10 e12 => spec_bind (vec_part hi.fine a10 a12 g.ρ.nR e12 (by omega)) fun s3 es3 => ?_
  have ⟨r0, r1, r2⟩ := r.sum
  refine spec_bind (point_spec (g := g) (B := S) (pads := pads) (j := j.val) h.row s s1 p.sum.deref s3 p.offset.o.deref
    ⟨by show s.val.length = _; rw [es, part_length _ _ _ (by omega)], fun q hq => ?_⟩
    ⟨by show s1.val.length = _; rw [es1, part_length _ _ _ (by omega)], fun q hq => ?_⟩
    ⟨by rw [← r1, ← r0]; simp, by rw [deref_val, r0]; exact r2⟩
    ⟨by show s3.val.length = _; rw [es3, part_length _ _ _ (by omega)], fun q hq => ?_⟩ r.places (by rw [deref_val]; exact r.offset.o))
    fun pt hpt => ?_
  · rw [es, part_get _ _ _ _ hq, e1, ← nats_get _ (by omega), hS.1]
    have := hS.2.2 (g.ρ.nP * j.val + q) (by omega)
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hq] at this
    exact ⟨rfl, this⟩
  · rw [es1, part_get _ _ _ _ hq, e6]; exact t2 _ (by omega)
  · rw [es3, part_get _ _ _ _ hq, e10]; exact f2 _ (by omega)
  rw [deref_val, r0] at hpt
  refine spec_bind (label_spec C u.vw u.high_seeds.deref j (by rw [← hh.1, bytes_length] at hh; simpa using hh.2) (by omega)) fun lb hlb => ?_
  rw [deref_val, hv, hh.1] at hlb
  refine spec_bind (pick_spec C h mu lb pt.deref (by simpa using hpt) r.places) fun z hz => ?_
  rw [hlb] at hz
  cases z with
  | none => exact try_none rfl ((spec_ok _).2 hz)
  | some z => exact try_some ((spec_ok _).2 hz)

theorem picks_loop (C : Laws φ) (h : IsGroup gx g) {a st i sg w i1 v1 v2 v3 vw sums v5 high ctx msg i2 i3 v9 v10 v11 S H}
    (hS : nats sums.val = S ∧ Coarse g.ρ (g.ρ.nP * g.ρ.K) S) (hh : Same high H ∧ H.length ≤ 2 ^ 20)
    {mu hi pads} (hp : IsHighs g.ρ hi pads) {v f} (pl : Plays φ g.ρ v.val f) :
    coordinator.Session.revealed_loop0 ⟨0#usize, v.len⟩ a st i sg w i1 v1 v2 v3 vw sums v5 high v ctx msg i2 i3 v9 v10 v11 gx.row gx.did gx.gid
      gx.a gx.a1 gx.pk gx.tr gx.low gx.images gx.public gx.wide gx.coarse gx.fine gx.first gx.tables gx.admit gx.moves gx.seal hi mu ⦃ r => Plays φ g.ρ r.val
      fun j => (f j).map fun x => { x with pick := g.picks φ (bytes mu.val) (bytes vw.val) H S pads j x.o x.I x.S' } ⦄ := by
  unfold coordinator.Session.revealed_loop0
  refine spec_mono (fill_list (·.val) _ (fun j o => Option.Rel (IsAttempt φ g.ρ) o
    ((f j).map fun x => { x with pick := g.picks φ (bytes mu.val) (bytes vw.val) H S pads j x.o x.I x.S' })) _ v (by simp) ?_ ?_)
    fun r ⟨a, b⟩ => ⟨a.trans pl.1, fun j hj => b j (by simpa [pl.1] using hj)⟩
  · intro j it it' z hj e lz hz
    have hj : j.val < g.ρ.K := by simpa [pl.1] using hj
    have r := hz ▸ pl.2 j.val hj
    have lj : j.val < z.val.length := by rw [lz, pl.1]; exact hj
    unfold coordinator.Session.revealed_loop0.body
    simp only [e, bind_tc_ok]
    refine spec_bind (pick_one C h _ (by exact hS) rfl (by exact hh) mu hp j hj (by exact lj) (by exact r))
      fun p hp => spec_bind (vec_index_mut z j lj) ?_
    rintro ⟨o, back⟩ ⟨ho, hb⟩
    rw [← ho] at r
    generalize f j.val = b at r hp
    cases r with
    | none => exact (spec_ok _).2 ⟨_, _, .none, hb _, rfl⟩
    | @some z b r => exact (spec_ok _).2 ⟨_, some { z with pick := p }, .some ⟨r.index, r.offset, r.places, r.sum, hp⟩, hb _, rfl⟩
  · intro it it' z e
    simp [coordinator.Session.revealed_loop0.body, e]

theorem idxOf_rising {l : List ℕ} (h : l.Pairwise (· < ·)) {a : ℕ} (ha : a ∈ l) : l.idxOf a = (l.filter (· < a)).length := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    have ⟨h1, h2⟩ := List.pairwise_cons.1 h
    rcases List.mem_cons.1 ha with rfl | c
    · rw [List.idxOf_cons_self, List.filter_eq_nil_iff.2]; · rfl
      intro z hz
      rcases List.mem_cons.1 hz with rfl | c
      · simp
      · simpa using (h1 z c).le
    · have := h1 a c
      rw [List.idxOf_cons_ne _ this.ne, List.filter_cons_of_pos (by simpa using this), ih h2 c]; rfl
theorem idxOf_erase {n a b : ℕ} (ha : a < n) (h : b ≠ a) : ((List.range n).erase b).idxOf a = a - if b < a then 1 else 0 := by
  have r : ((List.range n).erase b).Pairwise (· < ·) := List.pairwise_lt_range.sublist List.erase_sublist
  have m : a ∈ (List.range n).erase b := (List.mem_erase_of_ne h.symm).2 (List.mem_range.2 ha)
  have e : ((List.range n).erase b).filter (· < a) = (List.range a).erase b := by
    refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun _ _ _ _ u w => absurd u (Nat.lt_asymm w)) (r.filter _)
      (List.pairwise_lt_range.sublist List.erase_sublist) ((List.perm_ext_iff_of_nodup ((List.nodup_range.erase _).filter _)
        (List.nodup_range.erase _)).2 fun i => ?_)
    simp only [List.mem_filter, List.nodup_range.mem_erase_iff, List.mem_range, decide_eq_true_eq]
    omega
  rw [idxOf_rising r m, e, List.length_erase]
  simp only [List.mem_range, List.length_range]
  split <;> rfl
theorem tags_for_spec (v : Slice (alloc.vec.Vec U8)) (tag a : Usize) {n τ : ℕ} (tv : tag.val = τ) (hτ : τ ≤ 32) (hn : v.val.length = n) (h17 : n ≤ 17) (ha : a.val < n)
    (fits : ∀ b ∈ owned v.val, b.length = 48 + τ * (n - 1)) : coordinator.tags_for v tag a ⦃ r => r.val.length ≤ 32 * 17 ∧ bytes r.val =
      ((List.range n).erase a.val).flatMap fun b => part (owned v.val)[b]! (48 + τ * ((List.range n).erase b).idxOf a.val) τ ⦄ := by
  have big := usize_big; have sv := seed_val
  unfold coordinator.tags_for coordinator.tags_for_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => r.val.length ≤ 32 * k ∧ bytes r.val = ((List.range k).erase a.val).flatMap
    fun b => part (owned v.val)[b]! (48 + τ * ((List.range n).erase b).idxOf a.val) τ) _ _ _ _ (by simp) ⟨by simp, rfl⟩ ?_ ?_
  · rintro b it it' r hb e ⟨i1, i2⟩
    have hb : b.val < n := by simpa [hn] using hb
    unfold coordinator.tags_for_loop.body
    simp only [e, bind_tc_ok, lift, uncurry_apply_pair]
    split <;> rename_i c
    · have c : b.val ≠ a.val := bne_val.1 c
      have ei : (core.convert.num.FromUsizeBool.from (decide (a > b))).val = if b.val < a.val then 1 else 0 := by
        by_cases d : a > b
        · rw [if_pos (by scalar_tac), decide_eq_true d]; rfl
        · rw [if_neg (by scalar_tac), decide_eq_false d]; rfl
      refine spec_bind (Usize.sub_spec (by rw [ei]; split <;> omega)) fun i1' h1 => ?_
      have h1 : i1'.val = a.val - if b.val < a.val then 1 else 0 := by rw [← ei]; exact h1.1
      have : i1'.val < n - 1 := by rw [h1]; split <;> omega
      have : τ * (i1'.val + 1) ≤ τ * (n - 1) := Nat.mul_le_mul_left _ this
      have : τ * (n - 1) ≤ 32 * 16 := Nat.mul_le_mul hτ (by omega)
      rw [Nat.mul_succ] at *
      refine spec_bind (Usize.mul_spec (x := tag) (y := i1') (by rw [tv]; omega)) fun i2' h2 => ?_
      rw [tv] at h2
      step as ⟨at', h3⟩
      refine spec_bind (slice_index v b (by omega)) fun y hy => ?_
      have ey : (owned v.val)[b.val]! = bytes y.val := by rw [owned_get _ (by omega), hy]
      have ly : y.val.length = 48 + τ * (n - 1) := by
        rw [← bytes_length, ← ey, getElem!_pos (owned v.val) _ (by rw [owned_length]; omega)]; exact fits _ (List.getElem_mem _)
      step as ⟨i3, h4⟩
      rw [tv] at h4; rw [sv] at h3
      refine spec_bind (vec_part y at' i3 τ h4 (by omega)) fun s hs => ?_
      have ls : s.val.length = τ := by rw [hs, part_length _ _ _ (by omega)]
      refine spec_bind (extend_spec r s (by omega)) fun z hz => (spec_ok _).2 ⟨_, rfl, by rw [hz, List.length_append]; omega, ?_⟩
      have er : (List.range (b.val + 1)).erase a.val = (List.range b.val).erase a.val ++ [b.val] := by
        rw [List.range_succ, List.erase_append]
        split
        · rfl
        · rw [List.erase_of_not_mem (l := [b.val]) (by simpa using c.symm), List.erase_of_not_mem ‹_›]
      rw [hz, bytes_append, i2, er, List.flatMap_append, List.flatMap_singleton, idxOf_erase ha c, ← h1, ey, hs, bytes_part, h3, h2]
    · have c : b.val = a.val := not_not.1 (mt bne_val.2 c)
      refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
      rw [i2, List.range_succ, c, List.erase_append_right _ (by simp), List.erase_of_not_mem (by simp)]; simp
  · rintro it it' r e ⟨i1, i2⟩
    unfold coordinator.tags_for_loop.body
    simp only [e, bind_tc_ok, spec_ok]
    rw [slen, hn] at i1 i2
    exact ⟨_, rfl, by omega, i2⟩


theorem tags_loop (v rq : alloc.vec.Vec (alloc.vec.Vec U8)) (tag : Usize) {n τ : ℕ} (tv : tag.val = τ) (hτ : τ ≤ 32) (hn : v.val.length = n) (h17 : n ≤ 17)
    (fits : ∀ b ∈ owned v.val, b.length = 48 + τ * (n - 1)) {f : ℕ → Bytes} (hr : owned rq.val = (List.range n).map f)
    (hl : ∀ b ∈ owned rq.val, b.length ≤ 2 ^ 20) : coordinator.Session.revealed_loop1 ⟨0#usize, rq.len⟩ v tag rq ⦃ r =>
      (owned r.val = (List.range n).map fun a => f a ++ ((List.range n).erase a).flatMap
        fun b => part (owned v.val)[b]! (48 + τ * ((List.range n).erase b).idxOf a) τ) ∧ ∀ b ∈ owned r.val, b.length ≤ 2 ^ 21 ⦄ := by
  have big := usize_big
  have lr : rq.val.length = n := by simpa [owned_length] using congrArg List.length hr
  unfold coordinator.Session.revealed_loop1
  refine spec_mono (fill_list (·.val) _ (fun a (z : alloc.vec.Vec U8) => (bytes z.val = f a ++ ((List.range n).erase a).flatMap
    fun b => part (owned v.val)[b]! (48 + τ * ((List.range n).erase b).idxOf a) τ) ∧ z.val.length ≤ 2 ^ 21) _ rq (by simp) ?_ ?_)
    fun r ⟨r1, r2⟩ => ⟨?_, all_of_places ((owned_length _).trans (r1.trans lr)) fun a ha => ?_⟩
  · intro a it it' z ha e lz hz
    have ha : a.val < n := by simpa [lr] using ha
    unfold coordinator.Session.revealed_loop1.body
    simp only [e, bind_tc_ok]
    refine spec_bind (vec_index_mut z a (by omega)) ?_
    rintro ⟨o, back⟩ ⟨ho, hb⟩
    refine spec_bind (tags_for_spec v.deref tag a tv hτ (by rwa [deref_val]) h17 ha (by rwa [deref_val])) fun tg ⟨t1, t2⟩ => ?_
    have eo : bytes o.val = (owned rq.val)[a.val]! := by rw [ho, hz, owned_get _ (by omega)]
    have lo : o.val.length ≤ 2 ^ 20 := by rw [← bytes_length, eo]; exact hl _ (Basics.get_mem (by rw [owned_length]; omega))
    refine spec_bind (extend_spec o tg.deref (by simp; omega)) fun w hw => (spec_ok _).2 ⟨_, w, ⟨?_, by simp [hw]; omega⟩, hb _, rfl⟩
    rw [hw, bytes_append, deref_val, t2, deref_val, eo, hr, getElem!_pos (List.map _ _) _ (by simpa using ha), List.getElem_map, List.getElem_range]
  · intro it it' z e
    simp [coordinator.Session.revealed_loop1.body, e]
  · refine List.ext_getElem (by simp [owned_length, r1, lr]) fun a h1 h2 => ?_
    have ha : a < n := by simpa using h2
    rw [← getElem!_pos (owned r.val) a h1, owned_get _ (by omega), (r2 a (by simpa [lr] using ha)).1, List.getElem_map, List.getElem_range]
  · rw [owned_get _ (by omega), bytes_length]; exact (r2 a (by simpa [lr] using ha)).2
end Refine.RimeEarned.Co
