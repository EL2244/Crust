import Block.Engine.Proof.Witness.Plan
import Block.Engine.Proof.Witness.SmallSupp
import MoulinUnaided.Proof.EngineWitness.SmallNull
open MoulinBlock.Engine
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (In_all co_intCast co_zero q)
export MoulinUnaided.Engine (Witness.Small.Can.below Witness.Small.Can.bind Witness.Small.Can.elt Witness.Small.Can.elt_zero
  Witness.Small.Can.family Witness.Small.Can.of_eq Witness.Small.Can.unif Witness.Small.moved_zero
  Witness.Small.stride_dvd_line Witness.Small.stride_dvd_part)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Witness.Small
open Classical Finset
variable {G : Setup}
attribute [local irreducible] poly co In elt family

theorem can_if {d : ℕ} (hd : d ∣ 16384) (l : Moulin.Engine.Dist) (p : Prop) :
    Can (portLaw false) (if p then elt d (draw (G := G) l) else pure 0) 0 := by
  split_ifs
  · exact Can.elt_zero hd (can_draw_zero l)
  · exact Can.pure 0
theorem can_pos {p : Prop} (hp : p) {q : PartyProg G O} {x : O} (h : Can (portLaw false) q x) :
    Can (portLaw false) (if p then q else pure 0) x := by rwa [if_pos hp]
theorem can_secrets (j : Party G) (l : Moulin.Engine.Dist) {b : ℤ} (hb : Can (portLaw false) (draw (G := G) l) b) :
    Can (portLaw false) (secrets j l) (fun | .sk => (b : O) | _ => 0, 0) := by
  refine Can.bind _ (Can.family fun x => ?_) (Can.bind _ (Can.family fun x => can_if (stride_dvd_line x) l _) (Can.pure _))
  cases x with
  | sk =>
    refine can_pos trivial (Can.elt one_pos (In_all _) fun i _ => ?_)
    change Can _ _ (co (b : O) i)
    rw [co_intCast]
    split_ifs
    · exact hb
    · exact can_draw_zero l
  | _ => exact can_if (stride_dvd_part _) l _
theorem can_ones {ι : Type} [Fintype ι] {p : PartyProg G ℤ} (h : Can (portLaw false) p 0) :
    Can (portLaw false) (family fun _ : ι => elt 1 p) 0 := Can.family fun _ => Can.elt_zero (one_dvd _) h
theorem can_loose {lo : Inputs} (h : lo.2.2 = 0) : Can (portLaw false) (drawLoose (G := G)) lo :=
  Can.bind (lo.1, lo.2.1) (Can.unif _) (Can.bind 0 (Can.family fun _ => can_draw_zero _) (Can.of_eq (by rw [← h])))
theorem can_drawn (j : Party G) {blk : Bool} {lo : Inputs} (hl : lo.2.2 = 0) {b : ℤ} (hb : Can (portLaw false) (draw (G := G) .small) b) :
    Can (portLaw false) (drawn j blk) (plainTape b lo).x := by
  refine Can.bind _ (can_secrets j _ hb) (Can.bind _ (can_ones (can_draw_zero _)) (Can.bind _ (can_ones (can_draw_zero _))
    (Can.bind _ (can_ones (can_draw_zero _)) (Can.bind 0 (Can.family fun _ => Can.family fun _ => can_draw_zero _)
    (Can.bind 0 (Can.family fun _ => Can.family fun _ => can_cube_zero (by norm_num))
    (Can.bind 0 (Can.family fun _ => Can.family fun _ => can_draw_zero _)
    (Can.bind 0 (Can.family fun _ => Can.elt_zero (by norm_num) (Can.below ⟨le_rfl, by norm_num⟩))
    (Can.bind lo (can_loose hl) (Can.of_eq ?_)))))))))
  have h (c : ℕ) : nth (nth (fun _ : Fin 3 => (moved 0 0 : Fin 8 → ℤ)) ((c - 12) / 8)) ((c - 12) % 8) = 0 := by
    rw [funext moved_zero]
    unfold nth
    split_ifs <;> rfl
  simp only [plainTape, FirstDraws.mk.injEq, true_and, and_true]
  refine ⟨funext fun x => by cases x <;> rfl, funext fun c => ?_⟩
  simp [h, co_zero]
theorem _root_.MoulinBlock.Engine.Witness.nulls : Nulls := fun G j blk lo hl b hb => by
  have hb' : Can (portLaw false) (draw (G := G) .small) b := by
    rcases hb with rfl | rfl
    · exact can_draw_zero _
    · exact can_draw_one
  refine ⟨?_, (lawD_eq false _).symm ▸ can_drawn j hl hb'⟩
  rw [lawD_eq]
  have six {p : PartyProg G ℤ} (h : Can (portLaw false) p 0) :
      Can (portLaw false) (family fun _ : Fin 2 => family fun _ : Fin 1 => elt 1 p) 0 := Can.family fun _ => can_ones h
  refine Can.bind _ (can_drawn j hl hb') (Can.bind _ (six (can_draw_zero _)) (Can.bind 0 (Can.unif _)
    (Can.bind _ (can_ones (can_draw_zero _)) (Can.bind _ (can_secrets j _ (can_draw_zero _))
    (Can.bind _ (six (can_cube_zero (by norm_num))) (Can.bind _ (six (can_draw_zero _)) (Can.of_eq ?_)))))))
  simp only [plainTape, Tape.mk.injEq, true_and, and_true]
  funext x
  cases x <;> simp
end MoulinBlock.Engine.Witness.Small
