import Refine.SeedEngine.Proof.Lam.Levels
/-! # Eight products side by side -/
noncomputable section
namespace Refine.SeedEngine.Polys
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Refine.SeedEngine.Proof
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}

/-- The scratch memory has its size. -/
def Roomy (r : lam.eight.Room W) : Prop := r.out.val.length = 512 ∧ r.room.val.length = 1024

section
variable (L : Laws I φ)
include L
theorem room_new : lam.eight.Room.new I ⦃ Roomy ⦄ := by
  unfold lam.eight.Room.new
  refine spec_bind (lanes_default L) fun z _ => spec_bind (alloc.vec.from_elem_spec _ z _ (lanes_clone L z)) fun v hv =>
    spec_bind (lanes_default L) fun z' _ => spec_bind (alloc.vec.from_elem_spec _ z' _ (lanes_clone L z')) fun v' hv' => ?_
  exact (spec_ok _).2 ⟨hv.2, hv'.2⟩
theorem room_lane (x : R) (room : lam.eight.Room W) (h : Roomy room) (t : Array (lam.eight.Lanes W) 512#usize)
    (a b : Array (lam.eight.Lanes W) 256#usize) {l : ℕ} (hl : l < 8) : lam.eight.Room.add I room t a b ⦃ room' r => Roomy room' ∧
      ev (cell φ l) x r = ev (cell φ l) x t + ev (cell φ l) x a * ev (cell φ l) x b ⦄ := by
  have M := L.lane hl
  unfold lam.eight.Room.add lam.eight.Room.add_loop
  step as ⟨s, e0⟩
  step as ⟨s1, e1⟩
  step with lend_vec as ⟨s2, back, e2, hb⟩
  step with lend_vec as ⟨s3, back1, e3, hb1⟩
  refine spec_bind (whole_spec M x s s1 s2 s3 (by simp [e0]) (by simp [e1]) (by rw [e2, h.1]) (by rw [e3, h.2])) ?_
  rintro ⟨o, m⟩ ⟨lo, lm, ho⟩
  have lo' : (back o).val.length = 512 := by rw [hb, lo]
  refine spec_bind (alloc.vec.Vec.index_RangeTo_spec (back o) ⟨512#usize⟩ lo'.ge) fun u ⟨eu, lu⟩ => ?_
  have lu' : u.val.length = 512 := lu
  refine spec_bind (put_loop (cell φ l) (·.val) _ 0 (fun i => rd (cell φ l) t.val i + rd (cell φ l) u.val i) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr => (spec_ok _).2 ⟨⟨lo', by rw [← h.2, ← e3, ← lm]; exact congrArg _ (hb1 m)⟩, ?_⟩
  · intro i it it' v _ hi e _ h
    simp only [lam.eight.Room.add_loop.body, e, bind_tc_ok]
    step with get_array (cell φ l) as ⟨p, hp⟩
    step with get_slice (cell φ l) as ⟨q, hq⟩
    step with ladd M as ⟨w, hw⟩
    step as ⟨y, hy⟩
    exact ⟨_, w, rfl, by simp [hy], by rw [hw, hp, hq, h _ (by omega)]⟩
  · intro it it' v e
    simp [lam.eight.Room.add_loop.body, e]
  · rw [e0, e1, Array.val_to_slice, Array.val_to_slice] at ho
    rw [ev_congr (f := fun i => rd (cell φ l) t.val i + rd (cell φ l) o.val i) fun i hi => by
      rw [hr.2, if_pos (by simpa using hi), Nat.sub_zero, eu, rd_slice, if_pos (by simpa using hi), Nat.zero_add, hb], sm_add]
    exact congrArg _ ho
theorem room_add (x : R) (room : lam.eight.Room W) (h : Roomy room) (t : Array (lam.eight.Lanes W) 512#usize)
    (a b : Array (lam.eight.Lanes W) 256#usize) : lam.eight.Room.add I room t a b ⦃ room' r => Roomy room' ∧
      ∀ l < 8, ev (cell φ l) x r = ev (cell φ l) x t + ev (cell φ l) x a * ev (cell φ l) x b ⦄ :=
  spec_mono (spec_all (n := 8) (by norm_num) fun _ hl => room_lane L x room h t a b hl) fun ⟨_, _⟩ h =>
    ⟨(h 0 (by norm_num)).1, fun l hl => (h l hl).2⟩
end

end Refine.SeedEngine.Polys
