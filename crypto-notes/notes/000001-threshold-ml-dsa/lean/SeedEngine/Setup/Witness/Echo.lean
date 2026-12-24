import SeedEngine.Setup.Witness.Small
/-! # Controls: the echo, and both ends in order

Nobody is corrupt. The coordinator adds 1 to the padded key on its way to holder 2. With no test of the MACs, maker and receiver
store different bytes under one name. The same holds if an echo does not name sender and receiver in order, since the
coordinator then returns to each holder its own MACs. -/
noncomputable section
namespace SeedEngine.Setup.Witness.Echo
open Finset Classical Common Common.Hop Setting Proof
open Function hiding eval

/-- The setting. -/
abbrev G := small ∅ (ZMod 16)

/-- The call hands MACs to a run. -/
def ends : G.Call (G.Link Unit) → Bool
  | .inl (.finish ..) => true
  | _ => false

/-- All three start. -/
def pre : Play ∅ (ZMod 16) (Fin 3 → ZMod 16 × Fin 64) :=
  .ask (.inl (.start 0 0 ())) fun a => .ask (.inl (.start 1 1 ())) fun b => .ask (.inl (.start 2 2 ())) fun c =>
    pure (three (a.getD 0) (b.getD 0) (c.getD 0))

/-- All three take each step. The padded key is shifted, and the MACs are relayed or turned back to their senders. -/
def rest (back : Bool) (a : Fin 3 → ZMod 16 × Fin 64) : Play ∅ (ZMod 16) Unit :=
  .ask (.inl (.name 0 a)) fun _ => .ask (.inl (.name 1 a)) fun _ => .ask (.inl (.name 2 a)) fun _ =>
  .ask (.inl (.deal 0 fun _ => link 0)) fun s => .ask (.inl (.deal 1 fun _ => link 0)) fun _ =>
  .ask (.inl (.deal 2 fun _ => link 0)) fun _ =>
  .ask (.inl (.echo 0 0)) fun x => .ask (.inl (.echo 1 0)) fun y => .ask (.inl (.echo 2 fun U => s.getD 0 2 U + 1)) fun z =>
  let m : Fin 3 → Fin 3 → ZMod 16 := three (x.getD 0) (y.getD 0) (z.getD 0)
  .ask (.inl (.finish 0 fun l => if back then m 0 l else m l 0)) fun _ =>
  .ask (.inl (.finish 1 fun l => if back then m 1 l else m l 1)) fun _ =>
  .ask (.inl (.finish 2 fun l => if back then m 2 l else m l 2)) fun _ => pure ()

/-- The event: holders 0 and 2 have stored different bytes under one name. -/
def attack (back : Bool) : Play ∅ (ZMod 16) Prop := pre >>= fun a => compare (rest back a) 0 2

theorem real_side (back : Bool) (g : Fn G (G.Link Unit)) {h : (c : G.Call (G.Link Unit)) → G.State _ → PMF (c.Ans × G.State _)}
    (hh : ∀ c s, ends c = false → h c s = answers honest g c s)
    (hf : Takes h g back) :
    Runs h (attack back) (fun _ => .unused) fun a _ => a := by
  refine runs_start (hh _ _ rfl) rfl (by simp) (by simp) fun a => ?_
  refine runs_start (hh _ _ rfl) (by simp) (by simp) (by simp) fun b => ?_
  refine runs_start (hh _ _ rfl) (by simp) (by simp) (by simp) fun c => ?_
  refine runs_sure ((hh _ _ rfl).trans (on_name (G := G) (i := 0) (τ := ()) (by simp [three]))) ?_
  refine runs_sure ((hh _ _ rfl).trans (on_name (G := G) (i := 1) (τ := ()) (by simp [three]))) ?_
  refine runs_sure ((hh _ _ rfl).trans (on_name (G := G) (i := 2) (τ := ()) (by simp [three]))) ?_
  generalize naming (G := G) () _ = x
  refine runs_sure ((hh _ _ rfl).trans (on_deal (G := G) (i := 0) (x := x) (by simp))) ?_
  refine runs_sure ((hh _ _ rfl).trans (on_deal (G := G) (i := 1) (x := x) (by simp))) ?_
  refine runs_sure ((hh _ _ rfl).trans (on_deal (G := G) (i := 2) (x := x) (by simp))) ?_
  refine runs_sure ((hh _ _ rfl).trans (on_echo (G := G) (u := derived g ⟨0, x, _, 0⟩) (by simp; rfl))) ?_
  refine runs_sure ((hh _ _ rfl).trans (on_echo (G := G) (u := derived g ⟨1, x, _, 0⟩) (by simp; rfl))) ?_
  refine runs_sure ((hh _ _ rfl).trans (on_echo (G := G) (u := derived g ⟨2, x, _, 0⟩) (by simp; rfl))) ?_
  refine runs_sure (hf _ _ _ _ (by simp; rfl) fun k => by simp [k, three]) ?_
  refine runs_sure (hf _ _ _ _ (by simp; rfl) fun k => by simp [k, three]) ?_
  refine runs_sure (hf _ _ _ _ (by simp; rfl) fun k => by simp [k, three]) ?_
  refine runs_sure ((hh _ _ rfl).trans (on_result (by simp; rfl))) ?_
  refine runs_sure ((hh _ _ rfl).trans (on_result (by simp; rfl))) ?_
  refine runs_pure ⟨_, rfl, _, rfl, rfl, (), _, mem_result_keys _ _ (mem_univ _), _, mem_result_keys _ _ (mem_univ _), ?_⟩
  have k (a b b' : ZMod 16) (e : b = b') : a ≠ a + b + 1 - b' := by rw [e, add_right_comm, add_sub_cancel_right]; simpa using (by decide : (1 : ZMod 16) ≠ 0)
  simp only [taken, padded, derived, Gets, Derives]
  rw [if_neg (by simp), if_pos (by simp), if_pos (by simp), if_pos (by simp)]
  exact k _ _ _ (get_swap rfl rfl rfl rfl)

theorem small_bound (back : Bool) : bound (attack back) < 1 / 2 :=
  bound_lt (fun _ => by simp [pre, Prog.Calls, pure]) fun _ => by simp [compare, rest, Prog.Calls, bind, Prog.bind, pure]

theorem ideal_side (back : Bool) (S) : (idealWith Step.opens S).law (attack back) True = 0 := by
  rw [attack, compare_bind]; exact never_differ ..

/-- **Without the test of the MACs,** a shifted key makes two honest holders store different bytes under one name. -/
theorem control : Wins (noEcho G _) (attack false) := ⟨small_ok, small_bound _, sure fun g _ => real_side false g
  (fun c s n => by rcases c with (_ | _ | _ | _ | _) | _ <;> first | rfl | cases n)
  (fun s m r x e _ => by simp only [answers, noEcho, e]; rfl), ideal_side _⟩

/-- The theorem fails for this variant. -/
theorem fails : ¬ RealizesWith noEcho := control.not_realizes

theorem noDraw_unordered {G : Setting} {L : Type} (y : L × G.Plain) : NoDraw (unordered y) := by
  obtain ⟨_, _, _, (_ | _ | _) | _⟩ := y <;> exact fun _ => trivial

/-- **Without both ends in order in the label of an echo,** each holder passes on its own MACs, and two honest holders store
different bytes under one name. -/
theorem control_order : Wins (noOrder G _) (attack true) := ⟨small_ok, small_bound _, sure fun g _ => by
  have e : answers (noOrder G _) g = answers honest fun y => eval g (unordered y) := by
    funext c s; exact fixed_via g noDraw_unordered _
  rw [e]
  refine real_side true _ (fun _ _ _ => rfl) fun s m r x k b => on_finish k fun l hl => ?_
  rw [b rfl, tags, if_pos hl]
  simp only [Proof.get, Live.input, unordered]
  rw [min_comm, max_comm]; rfl, ideal_side _⟩

/-- The theorem fails for this variant. -/
theorem fails_order : ¬ RealizesWith noOrder := control_order.not_realizes

end SeedEngine.Setup.Witness.Echo
