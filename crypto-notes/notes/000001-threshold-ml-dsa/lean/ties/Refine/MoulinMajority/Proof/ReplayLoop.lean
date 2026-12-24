import Rust.MoulinMajority.Funs.Identify
import Rust.Std.Spec
/-! # The replay, one party at a time, for any program and any test of messages -/
noncomputable section
namespace Refine.OneByOne
open Classical Rust Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_majority
variable [X : moulin_majority.Ext] {P J : Type} {I : prepare.Program P} {s : coordinator.Preparing P} {N : ℕ} {calm : Prop}

/-- The replay of one party runs until a message fails the test, the replies end, or it has passed round first. -/
theorem party_spec {St : ℕ → prepare.Prepare P → Prop} {M : ℕ → Prop} {i first : Usize} (lr : s.replies.val.length = N - 1)
    (rep : ∀ n : Usize, n.val + 1 < N → ∀ x, St n.val x →
      identify.Preparing.repeats I s x i n ⦃ r => St (n.val + 1) r.2 ∧ (calm → (r.1 = true ↔ M (n.val + 1))) ⦄) {x} (hx : St 0 x) :
    identify.Preparing.replay_loop0_loop0 I s.task s.on s.follower s.strings s.nonces s.seeds s.commitments s.digests s.replies s.rounded
      s.desk s.due s.ended first x i 0#usize ⦃ n => n.val ≤ N - 1 ∧ n.val ≤ first.val + 1 ∧ (calm → (∀ q < n.val, M (q + 1)) ∧
        (n.val < N - 1 → n.val ≤ first.val → ¬ M (n.val + 1))) ⦄ := by
  unfold identify.Preparing.replay_loop0_loop0
  refine loop.spec_decr_nat (fun y => N - 1 - y.2.val) (fun y => y.2.val ≤ N - 1 ∧ y.2.val ≤ first.val + 1 ∧ St y.2.val y.1 ∧
    (calm → ∀ q < y.2.val, M (q + 1))) _ _ _ ?_ ⟨by simp, by simp, hx, by simp⟩
  rintro ⟨y, n⟩ ⟨J1, J2, J3, J4⟩
  dsimp only at J1 J2 J3 J4
  simp only [identify.Preparing.replay_loop0_loop0.body]
  split
  swap
  · exact (spec_ok _).2 ⟨J1, J2, fun c => ⟨J4 c, fun _ _ => by scalar_tac⟩⟩
  split
  swap
  · exact (spec_ok _).2 ⟨J1, J2, fun c => ⟨J4 c, fun _ _ => by scalar_tac⟩⟩
  have lt : n.val + 1 < N := by scalar_tac
  have le : n.val ≤ first.val := by scalar_tac
  refine spec_bind (rep n lt y J3) ?_
  rintro ⟨b, y'⟩ ⟨st, hb⟩
  rw [uncurry_apply_pair]
  split
  · step as ⟨n', en⟩
    refine ⟨by omega, by omega, en ▸ st, fun c q hq => ?_, by omega⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 (en ▸ hq) with a | rfl
    exacts [J4 c q a, (hb c).1 ‹_›]
  · exact (spec_ok _).2 ⟨J1, J2, fun c => ⟨J4 c, fun _ _ => mt (hb c).2 ‹_›⟩⟩

/-- The replay names the parties whose messages fail the test in the first round in which one fails. -/
theorem replay_spec {L : List J} {pt : J → ℕ} {St : J → ℕ → prepare.Prepare P → Prop} {M : J → ℕ → Prop}
    (lr : s.replies.val.length = N - 1) (short : L.length ≤ 128)
    (rep : ∀ (p : Usize) (hp : p.val < L.length) (n : Usize), n.val + 1 < N → ∀ x, St L[p.val] n.val x →
      identify.Preparing.repeats I s x p n ⦃ r => St L[p.val] (n.val + 1) r.2 ∧ (calm → (r.1 = true ↔ M L[p.val] (n.val + 1))) ⦄)
    (pnt : ∀ (p : Usize) (hp : p.val < L.length), group.Group.point s.task.group p ⦃ o => o.val = pt L[p.val] ⦄)
    (xs : alloc.vec.Vec (prepare.Prepare P)) (hx : List.Forall₂ (fun x j => St j 0 x) xs.val L) :
    identify.Preparing.replay I s xs ⦃ r => r.val.length ≤ 128 ∧ (calm → ∃ n, (∀ j ∈ L, ∀ q < n, M j (q + 1)) ∧
      (n = N - 1 ∨ n < N - 1 ∧ ∃ j ∈ L, ¬ M j (n + 1)) ∧ nats r.val = (L.filter fun j => n < N - 1 ∧ ¬ M j (n + 1)).map pt) ⦄ := by
  unfold identify.Preparing.replay
  let Post (D : List J) (nm : List U8) (n : ℕ) := nm.length ≤ D.length ∧ (calm → (∀ j ∈ D, ∀ q < n, M j (q + 1)) ∧
    (n = N - 1 ∨ n < N - 1 ∧ ∃ j ∈ D, ¬ M j (n + 1)) ∧ nats nm.reverse = (D.filter fun j => n < N - 1 ∧ ¬ M j (n + 1)).map pt)
  refine spec_bind (Pₘ := fun r => ∃ n, Post L r.val n) ?_ fun r ⟨n, h1, h2⟩ => ?_
  swap
  · have e : (alloc.vec.Vec.mk (core.slice.Slice.reverse r.slice)).val = r.val.reverse := by simp [core.slice.Slice.reverse]; rfl
    simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ?_
    rw [e]
    exact ⟨by rw [List.length_reverse]; omega, fun c => ⟨n, h2 c⟩⟩
  unfold identify.Preparing.replay_loop0
  refine loop.spec_decr_nat (fun y => y.1.val.length) (fun y => ∃ A D, L = A ++ D ∧ List.Forall₂ (fun x j => St j 0 x) y.1.val A ∧
    y.2.2.val ≤ N - 1 ∧ Post D y.2.1.val y.2.2.val) _ _ _ ?_ ⟨L, [], by simp, hx, by simp [lr], by simp [Post, lr, nats]⟩
  rintro ⟨ys, nm, first⟩ ⟨A, D, eL, hA, J1, J2, J3⟩
  dsimp only at hA J1 J2 J3
  simp only [identify.Preparing.replay_loop0.body]
  step as ⟨o, ys', eo, ey⟩
  rcases List.eq_nil_or_concat ys.val with e | ⟨zs, x, e⟩
  · rw [e] at hA eo
    cases hA
    subst eo
    exact (spec_ok _).2 ⟨first.val, eL ▸ J2, eL ▸ J3⟩
  rw [List.concat_eq_append] at e
  rw [e] at hA eo ey
  rw [List.getLast?_concat] at eo
  rw [List.dropLast_concat] at ey
  subst eo
  obtain ⟨A', j, rfl, hA', hj⟩ : ∃ A' j, A = A' ++ [j] ∧ List.Forall₂ (fun x j => St j 0 x) zs A' ∧ St j 0 x := by
    have r := List.rel_reverse hA
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.forall₂_cons_left_iff] at r
    obtain ⟨j, u, hj, hu, eu⟩ := r
    exact ⟨u.reverse, j, by simpa using congrArg List.reverse eu, by simpa using List.rel_reverse hu, hj⟩
  have lp : ys'.len.val = A'.length := by rw [← hA'.length_eq, ← ey]; simp
  have lL : L.length = A'.length + 1 + D.length := by rw [eL]; simp; omega
  have hp : ys'.len.val < L.length := by omega
  have ej : L[ys'.len.val] = j := by simp [eL, lp]
  have fall : ys'.val.length < ys.val.length := by rw [ey, e]; simp
  have eL' : L = A' ++ j :: D := by simp [eL]
  refine spec_bind (party_spec (St := St j) (M := M j) lr (fun n hn y hy => ej ▸ rep _ hp n hn y (ej ▸ hy)) hj) fun n ⟨n1, n2, n3⟩ => ?_
  refine spec_bind (Pₘ := fun r => r.2.val ≤ n.val ∧ r.2.val ≤ first.val ∧ (r.2.val = n.val ∨ r.2.val = first.val) ∧ r.1.val.length ≤ D.length ∧
    (calm → (∀ k ∈ D, ∀ q < r.2.val, M k (q + 1)) ∧ (r.2.val < first.val ∨ r.2.val = N - 1 ∨ r.2.val < N - 1 ∧ ∃ k ∈ D, ¬ M k (r.2.val + 1)) ∧
      nats r.1.val.reverse = (D.filter fun k => r.2.val < N - 1 ∧ ¬ M k (r.2.val + 1)).map pt)) ?_ ?_
  · split
    · have lt : n.val < first.val := ‹_›
      refine (spec_ok _).2 ⟨le_rfl, lt.le, .inl rfl, by simp, fun c => ⟨fun k hk q hq => (J3 c).1 k hk q (hq.trans lt), .inl lt, ?_⟩⟩
      rw [List.filter_eq_nil_iff.2 fun k hk => by simp [(J3 c).1 k hk _ lt]]; rfl
    · have lt : ¬ n.val < first.val := ‹_›
      exact (spec_ok _).2 ⟨by dsimp only; omega, le_rfl, .inr rfl, J2, fun c => ⟨(J3 c).1, .inr (J3 c).2.1, (J3 c).2.2⟩⟩
  rintro ⟨nm', f⟩ ⟨K1, K2, K3, K4, K5⟩
  dsimp only at K1 K2 K3 K4 K5
  have all (c : calm) : ∀ k ∈ j :: D, ∀ q < f.val, M k (q + 1) :=
    List.forall_mem_cons.2 ⟨fun q hq => (n3 c).1 q (by omega), (K5 c).1⟩
  have keep (no : ¬ (n.val = f.val ∧ n.val < N - 1)) : Post (j :: D) nm'.val f.val := ⟨K4.trans (by simp), fun c => by
    obtain ⟨-, b, r⟩ := K5 c
    have out : ¬ (f.val < N - 1 ∧ ¬ M j (f.val + 1)) := fun p => p.2 ((n3 c).1 _ (by omega))
    refine ⟨all c, ?_, by rw [List.filter_cons_of_neg (by simpa using out), r]⟩
    rcases b with b | b | ⟨b, k, hk, m⟩
    exacts [by omega, .inl b, .inr ⟨b, k, .tail _ hk, m⟩]⟩
  have lt : n < s.replies.len ↔ n.val < N - 1 := by rw [← lr]; simp
  rw [uncurry_apply_pair]
  split
  swap
  · exact (spec_ok _).2 ⟨⟨A', _, eL', ey ▸ hA', K2.trans J1, keep fun p => ‹¬ n = _› (UScalar.eq_of_val_eq p.1)⟩, fall⟩
  split
  swap
  · exact (spec_ok _).2 ⟨⟨A', _, eL', ey ▸ hA', K2.trans J1, keep fun p => mt lt.2 ‹_› p.2⟩, fall⟩
  have en : n.val = f.val := congrArg _ ‹n = f›
  have nl := lt.1 ‹_›
  refine spec_bind (pnt _ hp) fun o ho => ?_
  step as ⟨v, ev⟩
  refine ⟨⟨A', _, eL', ey ▸ hA', K2.trans J1, by simp [ev, K4], fun c => ?_⟩, fall⟩
  have bad : ¬ M j (f.val + 1) := en ▸ (n3 c).2 nl (by omega)
  refine ⟨all c, .inr ⟨by omega, j, .head _, bad⟩, ?_⟩
  rw [List.filter_cons_of_pos (by simpa using ⟨by omega, bad⟩), List.map_cons, ← (K5 c).2.2, ← ej, ← ho]
  simp [ev, nats]
end Refine.OneByOne
