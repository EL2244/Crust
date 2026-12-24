import Refine.Ogive.Proof.Session.Passed
import Refine.Ogive.Proof.Session.Test
/-! # The replies to Flags -/
noncomputable section
namespace Refine.Ogive.Sess
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
variable [X : ogive.Ext] {φ : Fns} {y : coordinator.Coordinator} {c : Coordinator} {x : session.Session} {s : Session}

omit X in
theorem walk_cons (r : List Bytes) (a m : ℕ) (rest : List ℕ) (u : ℕ → ℕ) : Session.walk φ c r a (m :: rest) s u =
    let keys := a + (s.stage.length + 7) / 8
    let flag := flagOf φ c s r a m
    let key := keyOf φ c s r keys m
    let ch (g : ℕ) := chainNext φ c.g.τ.form s.digests[g]! (flag (2 * g)).toNat (if flag (2 * g) then Session.far key g else zeros 64)
    let u' (g : ℕ) := u g + (flag (2 * g)).toNat
    if flag 0 ≠ flag 1 ∨ flag 2 ≠ flag 3 then .error .nobody
    else if flag 0 ∧ flag 2 then { s with called := m }.passed φ c r key fun g => keys + 32 * s.stage.length + 1600 * u g
    else if 0 < s.plan.slots ∧ (u' 0 = s.plan.slots ∨ u' 1 = s.plan.slots) then .ok (c, .spent s.id)
    else Session.walk φ c r a rest { s with digests := (s.digests.set 0 (ch 0)).set 1 (ch 1) } u' := by
  rw [Session.walk]; rfl
/-- Where the walk W stands after m places, by the way in which the last place ended. -/
def Stands (φ : Fns) (c : Coordinator) (r : List Bytes) (a n w : ℕ) (W : Step (Coordinator × Next)) (x : session.Session)
    (used : Array Usize 2#usize) (m : ℕ) (e : session.End) (shown : List U8) : Prop :=
  e = .Differ ∧ W = .error .nobody ∨ ∃ s u, IsSession c.g.τ x s ∧ s.stage.length = n ∧ s.plan.slots = w ∧
    nats used.val = [u 0, u 1] ∧ match e with
    | .Miss => u 0 ≤ m ∧ u 1 ≤ m ∧ (0 < w → u 0 < w ∧ u 1 < w) ∧ W = Session.walk φ c r a (List.range' m (n - m)) s u
    | .Full => W = .ok (c, .spent s.id)
    | .Pass => 1 ≤ m ∧ u 0 ≤ m ∧ u 1 ≤ m ∧ (0 < w → u 0 < w ∧ u 1 < w) ∧ ∃ key, Blocks shown 4 key ∧
        W = { s with called := m - 1 }.passed φ c r key fun g => a + (n + 7) / 8 + 32 * n + 1600 * u g
    | .Differ => False
theorem flagged_loop_spec (hX : Computes φ) (h : IsDesk y c) (h2 : c.g.τ.form ≠ .three) {replies : Slice (alloc.vec.Vec U8)} {L w : ℕ}
    (hr : Shaped replies 4 L) (n a keys : Usize) (hn : n.val ≤ 64) (hk : keys.val = a.val + (n.val + 7) / 8) (hL : keys.val + 32 * n.val ≤ L)
    {W} (used : Array Usize 2#usize) (shown : alloc.vec.Vec U8)
    (h0 : Stands φ c (owned replies.val) a.val n.val w W x used 0 .Miss shown.val) :
    session.Session.flagged_loop x y replies n a keys used 0#usize .Miss shown ⦃ z => z.2.1 = y ∧ z.2.2.2.1.val ≤ n.val ∧
      (z.2.2.2.2.1 = .Miss → z.2.2.2.1.val = n.val) ∧
      Stands φ c (owned replies.val) a.val n.val w W z.1 z.2.2.1 z.2.2.2.1.val z.2.2.2.2.1 z.2.2.2.2.2.val ⦄ := by
  have := usize_big
  unfold session.Session.flagged_loop
  refine loop.spec_decr_nat (fun z => n.val - z.2.2.1.val) (fun z => z.2.2.1.val ≤ n.val ∧
    Stands φ c (owned replies.val) a.val n.val w W z.1 z.2.1 z.2.2.1.val z.2.2.2.1 z.2.2.2.2.val) _ _ _ ?_ ⟨by simp, h0⟩
  rintro ⟨x, used, m, e, shown⟩ ⟨h1, h3⟩
  dsimp only at h1 h3 ⊢
  unfold session.Session.flagged_loop.body
  split
  swap
  · rename_i c1
    exact (spec_ok _).2 ⟨rfl, h1, fun _ => by scalar_tac, h3⟩
  rename_i c1
  have c1 : m.val < n.val := c1
  rw [end_eq, bind_tc_ok]
  split
  swap
  · rename_i c2
    exact (spec_ok _).2 ⟨rfl, h1, fun k => absurd (by simpa using k) c2, h3⟩
  rename_i c2
  obtain rfl : e = .Miss := by simpa using c2
  rcases h3 with ⟨k, -⟩ | ⟨s, u, hs, ln, lw, hu, u0, u1, uw, hW⟩
  · cases k
  refine spec_bind (bodies_spec hX h hs h2 hr a keys m (by omega) (by omega) (by omega)) ?_
  rintro ⟨bits, opened⟩ ⟨hb, ho⟩
  simp only [group.Group.form, bind_tc_ok]
  refine spec_bind (follow_spec hX hs y.g.terms.form bits _ used hb (by rw [deref_val]; exact ho) hu (by omega)) ?_
  rintro ⟨e1, x1, used1⟩ hf
  rw [show n.val - m.val = n.val - (m.val + 1) + 1 by omega, List.range'_succ, walk_cons, ln, ← hk] at hW
  rw [h.g.terms.form] at hf
  dsimp only [uncurry'] at hf hW
  step as ⟨m1, hm1⟩
  refine ⟨by omega, ?_, by omega⟩
  rw [hm1]
  generalize flagOf φ c s (owned replies.val) a.val m.val = flag at hf hW
  by_cases d1 : flag 0 ≠ flag 1 ∨ flag 2 ≠ flag 3
  · rw [if_pos d1] at hf hW
    exact .inl ⟨hf, hW⟩
  rw [if_neg d1] at hf hW
  by_cases d2 : flag 0 ∧ flag 2
  · rw [if_pos d2] at hf hW
    obtain ⟨rfl, rfl, rfl⟩ := hf
    exact .inr ⟨s, u, hs, ln, lw, hu, by omega, by omega, by omega, uw, _, ho, by rw [hW, hk]; rfl⟩
  rw [if_neg d2] at hf hW
  obtain ⟨k0, k1, k2⟩ := hf
  refine .inr ⟨_, fun g => u g + (flag (2 * g)).toNat, k1, ln, lw, k2, ?_⟩
  by_cases d3 : 0 < s.plan.slots ∧ (u 0 + (flag (2 * 0)).toNat = s.plan.slots ∨ u 1 + (flag (2 * 1)).toNat = s.plan.slots)
  · rw [if_pos d3] at k0 hW
    subst k0
    exact hW
  · rw [if_neg d3] at k0 hW
    subst k0
    have b0 := Bool.toNat_le (flag (2 * 0))
    have b1 := Bool.toNat_le (flag (2 * 1))
    refine ⟨by dsimp only; omega, by dsimp only; omega, fun k => ?_, hW⟩
    have := uw k
    dsimp only
    omega
theorem flagged_spec (hX : Computes φ) (h : IsDesk y c) (hs : IsSession c.g.τ x s) (h2 : c.g.τ.form ≠ .three) (hf : c.free.length ≤ cap)
    (replies : Slice (alloc.vec.Vec U8)) : session.Session.flagged x y replies ⦃ Goes c (s.flagged φ c (owned replies.val)) ⦄ := by
  have := usize_big
  have w4 : c.g.τ.width = 4 := if_neg h2
  have ls : x.stage.len.val = s.stage.length := by simp [hs.stage.1.length_eq]
  have l64 := hs.stage.2.1
  have ew : x.plan.slots.val = s.plan.slots := by rw [← hs.plan.1]; rfl
  have w8 := hs.plan.2
  unfold session.Session.flagged Session.flagged
  dsimp only
  refine spec_bind (digest_at hs 0#usize (by decide)) fun d0 hd0 => ?_
  rw [name_eq, bind_tc_ok, hd0, hs.names.2.2.2]
  refine spec_bind (Pₘ := fun a : Usize => a.val = if s.digests[0]! = s.d1 then 64 else 0) (by split_ifs <;> simp_all) fun a ha => ?_
  have a64 : a.val = 0 ∨ a.val = 64 := by split_ifs at ha <;> omega
  rw [← ha, ← ls]
  generalize x.stage.len = n at ls ⊢
  have n64 : n.val ≤ 64 := by omega
  have a65 : a.val ≤ 64 := by omega
  step as ⟨i, hi⟩
  step as ⟨keys, hkeys⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨slots, hslots⟩
  step as ⟨i4, hi4⟩
  refine spec_bind (umul _ _ (1600 * s.plan.slots) (by rw [hi4, ew]) (by omega)) fun i5 hi5 => ?_
  step as ⟨i6, hi6⟩
  refine lengths_bind h replies i6 (by omega) (post := Goes c) (fun e => ?_) fun sh => ?_
  · simp only [branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 ⟨rfl, h⟩
  rw [w4] at sh
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (flags_spec sh a n (by omega)) fun r hr => ?_
  rcases hr.cases with ⟨_, _, rfl, e, -⟩ | ⟨_, rfl, e⟩
  swap
  · simp only [e, branch_err, bind_tc_ok, residual_err, step_err]
    exact (spec_ok _).2 ⟨rfl, h⟩
  simp only [e, branch_ok, bind_tc_ok, step_ok]
  refine spec_bind (Pₘ := fun z : session.Session × coordinator.Coordinator => z.2 = y ∧
    IsSession c.g.τ z.1 (if a.val = 0 then s else s.began φ c (owned replies.val))) ?_ ?_
  · split
    · rename_i c1
      rw [if_neg (by scalar_tac)]
      refine spec_bind (opened_spec hX h.g x.d1 _) fun d hd => ?_
      rw [deref_val, hs.names.2.2.2, hs.text.2.2] at hd
      exact spec_bind (begin_spec hX h hs h2 sh (by scalar_tac) d hd) fun x1 h1 => (spec_ok _).2 ⟨rfl, h1⟩
    · rename_i c1
      rw [if_pos (by scalar_tac)]
      exact (spec_ok _).2 ⟨rfl, hs⟩
  rintro ⟨x1, _⟩ ⟨rfl, h1⟩
  have l1 : (if a.val = 0 then s else s.began φ c (owned replies.val)).stage.length = n.val ∧
      (if a.val = 0 then s else s.began φ c (owned replies.val)).plan.slots = s.plan.slots := by split_ifs <;> exact ⟨ls.symm, rfl⟩
  generalize (if a.val = 0 then s else s.began φ c (owned replies.val)) = s1 at h1 l1 ⊢
  refine spec_bind (flagged_loop_spec hX h h2 sh n a keys n64 (by omega) (by omega) (w := s.plan.slots)
    (W := Session.walk φ c (owned replies.val) a.val (List.range n.val) s1 fun _ => 0) _ _
    (.inr ⟨s1, fun _ => 0, h1, l1.1, l1.2, by simp [nats], le_rfl, le_rfl, fun k => ⟨k, k⟩, by rw [List.range_eq_range']; rfl⟩)) ?_
  rintro ⟨x2, _, used, m, e, shown⟩ ⟨rfl, k1, k2, k3⟩
  dsimp only at k1 k2 k3
  generalize Session.walk φ c (owned replies.val) a.val (List.range n.val) s1 (fun _ => 0) = W at k3 ⊢
  rcases k3 with ⟨rfl, rfl⟩ | ⟨s2, u, h3, ln, lw, hu, k3⟩
  · exact (spec_ok _).2 ⟨rfl, h⟩
  cases e with
  | Differ => exact k3.elim
  | Full =>
    subst k3
    exact spec_bind (id_spec h3) fun b hb => (spec_ok _).2 ⟨hb, h⟩
  | Miss =>
    obtain ⟨-, -, -, rfl⟩ := k3
    rw [k2 rfl, Nat.sub_self, List.range'_zero, Session.walk]
    refine spec_bind (alloc.vec.from_elem_spec _ _ _ (vec_clone _)) fun v ⟨hv, _⟩ => ?_
    rw [show List.replicate 4 [] = owned v.val by rw [hv]; rfl]
    exact test_spec hX h h3 v (fun k => absurd k h2) fun t ht => by rw [hv] at ht; rw [List.eq_of_mem_replicate ht]; simp
  | Pass =>
    obtain ⟨m1, u0, u1, uw, key, hk, rfl⟩ := k3
    have g (t : Usize) (ht : t.val < 2) : used.index_usize t ⦃ r => r.val = (nats used.val)[t.val]! ⦄ :=
      spec_mono (Rime.Tie.array_index used t (by simpa using ht)) fun r hr => by rw [hr, nats_get _ (by simpa using ht)]
    rw [hu] at g
    step as ⟨i7, hi7⟩
    refine spec_bind (g 0#usize (by decide)) fun i8 hi8 => ?_
    have hi8 : i8.val = u 0 := hi8
    step as ⟨i9, hi9⟩
    refine spec_bind (umul _ _ (1600 * u 0) (by rw [hi9, hi8]) (by omega)) fun i10 hi10 => ?_
    step as ⟨i11, hi11⟩
    refine spec_bind (g 1#usize (by decide)) fun i12 hi12 => ?_
    have hi12 : i12.val = u 1 := hi12
    step as ⟨i13, hi13⟩
    refine spec_bind (umul _ _ (1600 * u 1) (by rw [hi13, hi12]) (by omega)) fun i14 hi14 => ?_
    step as ⟨i15, hi15⟩
    refine passed_spec (x := { x2 with called := i7 }) (s := { s2 with called := m.val - 1 }) hX h ⟨h3.names, h3.text, h3.plan, h3.awaits,
      h3.attempts, h3.done, h3.stage, ⟨hi7, fun _ => by dsimp only; omega⟩, h3.digests, h3.taken⟩ h2 (by dsimp only; omega) hf sh _
      (by rw [deref_val]; exact hk) _ (by show [i11.val, i15.val] = _; simp only [List.cons.injEq, and_true]; omega)
      fun k => ?_
    have := uw (lw ▸ k)
    omega
end Refine.Ogive.Sess
