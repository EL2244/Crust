import MoulinMajority.Sealed.Adaptive.Moves.Same.Proof.Base
/-! # Formats, labels and values at points, at a table -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same
open Classical Function Common Common.Threshold Common.Hop Moulin.Proof
open MoulinMajority.Adaptive.Sessions
open Moulin.Engine (nth)
variable {G : Setup} {C : Finset (Party G)} {ν : MoulinMajority.Sealed.OnBytes.Moves.Made → Dig} {o : (z : Making.Octet G) → Making.Octet.Ans G z} {pk : Party G → Bytes} {cx : ℕ → Bytes}

theorem up_shape (parts ρ ρ') : Making.shape (G := G) parts ρ ρ' = (MoulinMajority.Sealed.OnBytes.Moves.Making.shape (G := G.static C) parts ρ ρ').map fun x => (x.1.up, x.2) := by
  unfold Making.shape MoulinMajority.Sealed.OnBytes.Moves.Making.shape
  split
  swap
  · split
    · rename_i n; exact (n _ _ _ _ _ _ _ rfl).elim
    · rfl
  simp only [apply_ite (Option.map _)]
  refine ite_congr rfl (fun _ => ?_) fun _ => rfl
  split
  iterate 4 rename_i e; simp only [e, apply_ite (Option.map _)]; rfl
  split <;> first | rfl | (exfalso; solve_by_elim)
theorem gears_match (K : MoulinMajority.Kem) : GearsMatch (MoulinMajority.Sealed.OnBytes.Moves.Making.wire (G.static C)) (Making.gear K G) where
  wire := wires_match (⟨.ret ((), fun _ => false), fun _ _ => 0, 0, [], fun _ => []⟩ : Setting G Unit) (.ret ((), fun _ => false))
  shape := up_shape
  cts t := by
    funext i y
    show (ownCut (linkAt t.up 0 i) y).map _ = (MoulinMajority.Sealed.OnBytes.ownCut (MoulinMajority.Sealed.OnBytes.linkAt t 0 i) y).map _
    rw [up_linkAt, up_ownCut, Option.map_map]
    refine congrArg (Option.map · _) (funext₂ fun x j => ?_)
    simp only [comp_def, upCut, List.find?_map]
    cases x.ps.find? _ <;> rfl

/-! ## Labels -/
variable (h : Option (MoulinMajority.Sealed.OnBytes.Moves.Handle (G.static C))) (R : Finset (Party G)) (a b : Party G)
theorem up_proper : Proper (h.map (upHandle ν)) R a b ↔ MoulinMajority.Sealed.OnBytes.Moves.Proper h R a b := by
  refine or_congr .rfl (and_congr .rfl (and_congr .rfl (and_congr .rfl ?_)))
  cases h
  · exact iff_of_false nofun nofun
  · simp only [Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left']; rfl
theorem up_nums : nums (h.map (upHandle ν)) R a b = MoulinMajority.Sealed.OnBytes.Moves.nums h R a b := ite_congr (propext (up_proper ..)) (fun _ => rfl) fun _ => rfl
theorem up_marks : marks (h.map (upHandle ν)) R a b = MoulinMajority.Sealed.OnBytes.Moves.marks h R a b := ite_congr (propext (up_proper ..)) (fun _ => rfl) fun _ => rfl
theorem up_rising (p) : rising (h.map (upHandle ν)) R p = MoulinMajority.Sealed.OnBytes.Moves.rising h R p :=
  ite_congr (propext (and_congr (up_proper ..) .rfl)) (fun _ => up_marks ..) fun _ => up_marks ..

/-! ## Values -/
variable (T : Making.Site) (index : ℕ → Fin 256)
theorem up_inTwo (n : Labels G) : Making.inTwo n = MoulinMajority.Sealed.OnBytes.Moves.Making.inTwo (G := G.static C) n := by rcases n with ⟨_ | _, _ | _⟩ <;> rfl
theorem up_inParts (n : Labels G) : Making.inParts n = MoulinMajority.Sealed.OnBytes.Moves.Making.inParts (G := G.static C) n := by rcases n with ⟨_ | _, _ | _⟩ <;> rfl
theorem up_input (x : MoulinMajority.Sealed.OnBytes.Moves.Spot (G.static C)) : T.input pk x.up = (T.static index).input pk x := by
  rcases x with (_ | _ | _ | _ | _) | ⟨_, _ | ⟨_, _, _ | _⟩ | ⟨_ | _, _⟩⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | _, _⟩ | _ <;>
    first | rfl | (simp only [MoulinMajority.Sealed.OnBytes.Moves.Spot.up, MoulinMajority.Sealed.OnBytes.Moves.Keying.up, Making.Site.input, MoulinMajority.Sealed.OnBytes.Moves.Making.Site.input, up_inTwo (C := C), up_inParts (C := C)]; rfl)
theorem up_streamIn (rk) (n : Labels G) (u : MoulinMajority.Use) (h) : Making.streamIn rk n u.up h = MoulinMajority.Sealed.OnBytes.Moves.Making.streamIn (G := G.static C) rk n u h := by
  rcases n with ⟨_ | _, _ | _⟩ <;> cases u <;> cases h <;> rfl
theorem drawn_same (f h) : eval (downTable ν o) (MoulinMajority.Sealed.OnBytes.Moves.Making.drawnAt (G := G.static C) f h) = eval o (Making.drawnAt f h) := by cases f <;> rfl
theorem value_same (x : MoulinMajority.Sealed.OnBytes.Moves.Spot (G.static C)) : eval (downTable ν o) ((T.static index).value pk x) = downSpot x (eval o (T.value pk x.up)) := by
  have other (cut : ∀ u, downSpot x (Making.cutSpot x.up u) = MoulinMajority.Sealed.OnBytes.Moves.Making.cutSpot x u) : eval (downTable ν o)
      (((T.static index).input pk x).elim (.ask (.inr (.inr (.inl x))) .ret) fun f => (fun y => MoulinMajority.Sealed.OnBytes.Moves.Making.cutSpot x (MoulinMajority.Sealed.OnBytes.bytesOf f y)) <$> MoulinMajority.Sealed.OnBytes.Moves.Making.fn f : MoulinMajority.Sealed.OnBytes.Moves.Making.Octets _ _) =
      downSpot x (eval o ((T.input pk x.up).elim (.ask (.inr (.inr (.inl x.up))) .ret) fun f => (fun y => Making.cutSpot x.up (bytesOf f y)) <$> Making.fn f : Making.Octets G _)) := by
    rw [up_input T index]
    cases (T.static index).input pk x
    · rfl
    · exact (cut _).symm
  rcases x with _ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | ⟨rk, n⟩ | _ | _ | _ | _ | _ | _
  case streams =>
    simp only [MoulinMajority.Sealed.OnBytes.Moves.Making.Site.value, MoulinMajority.Sealed.OnBytes.Moves.Spot.up, Making.Site.value, eval_ask, eval_bind, eval_list, eval_map, eval_pure, seq_eq_bind_map, drawn_same]
    funext u k
    dsimp only [downSpot]
    rw [getD_idxOf (l := uses) (Finset.mem_toList.2 (Finset.mem_univ _)), getD_idxOf (l := MoulinMajority.uses) (Finset.mem_toList.2 (Finset.mem_univ _)), up_streamIn, up_streamIn]
    rfl
  case dither =>
    simp only [MoulinMajority.Sealed.OnBytes.Moves.Making.Site.value, MoulinMajority.Sealed.OnBytes.Moves.Spot.up, Making.Site.value]
    split_ifs
    · exact (eval_each (α := Stream) ..).trans (eval_each (α := Stream) o fun j => Making.fn (Making.ditherIn _ _ _ _ _ j)).symm
    · rfl
  all_goals exact other fun _ => rfl
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same
