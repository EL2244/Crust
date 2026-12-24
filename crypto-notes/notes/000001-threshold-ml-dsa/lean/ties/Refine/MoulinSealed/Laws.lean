import Refine.MoulinMajority.Proof.Task.Greet
/-! # Premises of the claims, proved of the translated code -/
namespace Refine.MoulinSealed.Laws
open Rust hiding le span_loop slice_eq array_eq
open Refine.Moulin Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
variable {g : group.Group} (h : g.old.val.length + g.new.val ≤ 256)
include h

theorem size : g.size ⦃ n => n.val = g.old.val.length + g.new.val ⦄ := by
  have := usize_big
  unfold group.Group.size
  step as ⟨n, e⟩
  simpa using e

theorem field (route called a b form) : wire.Field.new g route called a b form ⦃ _ => True ⦄ := by
  have := usize_big
  unfold wire.Field.new wire.Field.new_loop
  refine spec_bind (size h) fun n hn => spec_bind (index_loop _ (fun k (s : alloc.vec.Vec (alloc.vec.Vec pack.Vector) × alloc.vec.Vec (alloc.vec.Vec Usize) ×
      alloc.vec.Vec (alloc.vec.Vec pack.Vector)) => s.1.val.length = k ∧ s.2.1.val.length = k ∧ s.2.2.val.length = k) (fun _ => True)
    0#usize n _ (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' ⟨x, y, z⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [wire.Field.new_loop.body, e, bind_tc_ok]
    refine spec_bind (to_vec' _ vector_clone form) fun v hv => ?_
    step as ⟨x', hx⟩; step as ⟨w, hw⟩; step as ⟨y', hy⟩; step as ⟨z', hz⟩
    exact ⟨_, rfl, by simp [hx, h1], by simp [hy, h2], by simp [hz, h3]⟩
  · rintro it it' ⟨x, y, z⟩ e -
    simp only [wire.Field.new_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, trivial⟩
  · rintro ⟨x, y, z⟩ -
    step as ⟨v, hv⟩
    exact spec_bind (to_vec' _ (fun _ => rfl) a) fun w hw => (spec_ok _).2 trivial

/-- On each group of at most 256 places, Greeting::fields returns on all nonces and ciphertexts. -/
theorem fields_return (nonce sent) : ∃ q, pairs.Greeting.fields g nonce sent = ok q := by
  have olds : g.olds ⦃ _ => True ⦄ := spec_mono (span_spec _ _ (by simp)) fun _ _ => trivial
  have all {α} {k : Usize → alloc.vec.Vec Usize → Result α} {P} (a : Usize) (ha : a.val ≤ g.old.val.length) (u : ∀ n v, k n v ⦃ P ⦄) :
      (do let n ← g.size; let v ← group.span a n; k n v) ⦃ P ⦄ :=
    spec_bind (size h) fun n hn => spec_bind (span_spec _ _ (by omega)) fun v _ => u n v
  have news : g.news ⦃ _ => True ⦄ := spec_bind (size h) fun n hn => spec_mono (span_spec _ _ (by simp; omega)) fun _ _ => trivial
  have nonces : prepare.nonces g ⦃ _ => True ⦄ := all 0#usize (by simp) fun _ _ => spec_bind (octets_spec _) fun _ _ => by
    simpa only [wire.Field.plain, Std.lift, bind_tc_ok] using field h ..
  refine (spec_imp_exists (P := fun _ => True) ?_).imp fun _ e => e.1
  unfold pairs.Greeting.fields
  refine spec_bind nonces fun f _ => spec_bind (single_spec _ _) fun ⟨fs, es⟩ ⟨e1, e2⟩ => spec_bind (octets_spec _) fun v _ => ?_
  dsimp only at e1 e2
  simp only [uncurry_apply_pair, Std.lift, bind_tc_ok, to_vec_eq, secret_new]
  refine spec_bind (Pₘ := fun _ => True) (by split; exacts [news, olds]) fun _ _ => spec_bind olds fun _ _ => spec_bind (field h ..) fun _ _ =>
    spec_bind (push' _ _ (by simp [*])) fun fs1 a1 => spec_bind (push' _ _ (by simp [*])) fun es1 a2 => ?_
  split
  · exact spec_bind news fun _ _ => all 0#usize (by simp) fun _ _ => spec_bind (field h ..) fun _ _ =>
      spec_bind (push' _ _ (by simp [*])) fun _ _ => spec_bind (push' _ _ (by simp [*])) fun _ _ => (spec_ok _).2 trivial
  · exact (spec_ok _).2 trivial
end Refine.MoulinSealed.Laws
