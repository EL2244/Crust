import MoulinTables.Proof.Engine.Digest.Three.Defs

/-! # Digests in three rounds: the game is the program over the real host -/
set_option linter.unusedSectionVars false
noncomputable section
namespace MoulinTables.Run.Hashing
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Wire Opened Common.Prog Forest
open _root_.MoulinTables.Run.Frame Digests Digest Layer
open MoulinCores.Run.Swap (lift)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} {L : Layers V} (G : Digests L) {α β : Type}

abbrev Floor := V.Call ⊕ ((scheme G).A ⊕ (scheme G).Raw)
abbrev Floor.Ans : Floor G → Type := Two (Outer.Ans V.O.Ans) (scheme G).Below
def down (z : (scheme G).A ⊕ (scheme G).Raw) : Prog (Floor G) (Floor.Ans G) ((scheme G).Below z) := call (R := Floor.Ans G) (.inr z)
/-- The calls of the game, in the order of the scheme. -/
def sorted : (c : ((L.Call ⊕ Digests.Ask L) ⊕ Bytes) ⊕ Table F.R) → Prog (Floor G) (Floor.Ans G) (Two (Two (Two L.Ans G.Ans) fun _ => Out) Table.Val c)
  | .inl (.inl (.inl (.inl c))) => call (R := Floor.Ans G) (.inl c)
  | .inl (.inl (.inl (.inr z))) => down G (.inl (.inl (.inl (.inl z))))
  | .inl (.inl (.inr z)) => back G z <$> down G (.inr z)
  | .inl (.inr z) => down G (.inl (.inl (.inl (.inr z))))
  | .inr z => down G (.inl (.inl (.inr z)))
theorem law_sorted (W : Env V.Call (Outer.Ans V.O.Ans)) (y : G.Code α) :
    W.law (aside L.law (aside G.law (aside (fun _ => unif Out) (aside Table.law y)))) = W.law (aside (scheme G).laws (y.via (sorted G))) := by
  let e : ((L.Ask ⊕ Digests.Ask L) ⊕ Bytes) ⊕ Table F.R → (scheme G).A ⊕ (scheme G).Raw
    | .inl (.inl (.inl z)) => .inl (.inl (.inl (.inl z))) | .inl (.inl (.inr z)) => .inr z | .inl (.inr z) => .inl (.inl (.inl (.inr z))) | .inr z => .inl (.inl (.inr z))
  let k : ∀ z, (scheme G).Below (e z) → Two (Two (Two Layers.Ask.Ans G.Ans) fun _ => Out) Table.Val z
    | .inl (.inl (.inl _)), a | .inl (.inr _), a | .inr _, a => a | .inl (.inl (.inr z)), a => back G z a
  refine (law_four W _ _ _ _ y).trans (regroup W _ _ e ?_ k ?_ _ _ ?_ y)
  · rintro (((_ | _) | _) | _) (((_ | _) | _) | _) h <;> cases h <;> rfl
  · rintro (((_ | ⟨_ | u, _⟩) | _) | _) <;> first | exact (PMF.map_id _).symm | (cases u <;> exact (PMF.map_id _).symm)
  · rintro ((((c | z) | z) | z) | z) s <;>
      simp only [lift, drawing, sorted, down, via_map, via_call, via_sample, serve_call, serve_map, Functor.map_map, e, k] <;> rfl
theorem cell_real (z : Cells L) : (cell G z).via (scheme G).realUp = down G (.inl (.inl z)) := by
  simp only [cell, via_call, Scheme.realUp, Digest.Scheme.real, down]
theorem asked_real (z) : (asked G z).via (scheme G).realUp = (G.ask z).via (sorted G) := by
  simp only [asked, Digests.ask, port, via_map, via_call, Scheme.realUp, Digest.Scheme.real, sorted, down]
theorem want_real (u z) : (want G u z).via (scheme G).realUp = (G.upon u (wood u z)).via (sorted G) := by
  simp only [want, upon, Digests.ask, port, via_bind, via_digests, via_call, Scheme.realUp, Digest.Scheme.real, Digest.Scheme.raw, sorted, down]
  congr 1
theorem route_real (c : Low L) : (routeD G c).via (scheme G).realUp = (G.route c).via (sorted G) := by
  rcases c with ((z | (⟨k, _ | _ | _, a⟩ | _ | _)) | z) | ((_ | _) | _ | _ | _) <;>
    first | rfl | exact want_real G _ _ | exact (via_map ..).trans ((congrArg _ (want_real G _ _)).trans (via_map ..).symm)
theorem routed_real (x : Frame.Code F L.Call L.Ans α) : (x.via (routeD G)).via (scheme G).realUp = (x.via G.route).via (sorted G) := by
  rw [via_via, via_via]; exact congrArg (Prog.via · x) (funext (route_real G))
variable (N : ℕ) (key : Key)
theorem turn_real (x s) : (turnD G N key x s).via (scheme G).realUp = (G.turn N key x s).via (sorted G) := by
  cases x <;> try exact routed_real G _
  obtain ⟨s, k⟩ := s
  simp only [turnD, Digests.turn, via_ite, via_bind, via_via, via_pure]
  refine if_congr Iff.rfl (congrArg₂ _ (congrArg (Prog.via · _) (funext ?_)) (funext fun r => ?_)) rfl
  · rintro (z | z)
    · rfl
    · cases z <;> first | rfl | exact want_real G _ _
  · generalize s.desk.note _ r.2 _ r.1 = o
    obtain ⟨D, _ | ⟨j, l, c⟩⟩ := o
    · rfl
    · exact (via_map ..).trans ((congrArg _ (routed_real G _)).trans (via_map ..).symm)
end MoulinTables.Run.Hashing
namespace MoulinTables.Run
open Hashing Common Common.Prog

theorem realSide : RealSide := by
  intro p F C C' V L G N P W
  rw [Frame.Digests.play, law_sorted, Hashing.whole]
  simp only [via_bind, via_sample, via_serve, last, via_pure, via_accepts']
  congr 4; funext key; congr 1; funext w
  refine congrArg₂ _ (congrArg (fun h => (P w).serve h _) (funext fun x => funext fun s => ?_)) (funext fun ⟨⟨_, _⟩, _, _⟩ => ?_)
  · rcases x with z | x | ⟨t | (_ | _ | _ | _), ds⟩
    · rfl
    · exact (turn_real G N key x.1 s).symm
    all_goals simp only [hostD, via_map, via_ite, via_pure]; rfl
  · simp only [via_bind, via_pure, via_accepts']; rfl

end MoulinTables.Run
