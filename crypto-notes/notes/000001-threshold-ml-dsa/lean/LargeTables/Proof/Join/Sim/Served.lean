import LargeTables.Proof.Join.Sim.Defs
import LargeTables.Proof.Join.Runs.Natural
import Common.Tools.Calls

/-! # Turns under the two engines -/
noncomputable section
namespace LargeTables.Run.Sim
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open LargeTables.Wire (Mine Desk Stock Named Move With)
open MoulinTables (Name Item Shares)

theorem Paired.served {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {Rel : α → β → Prop} {x : Prog Q R α} {y : Prog Q R β}
    (c : Paired Rel (fun _ => False) x y) (k : (z : Q) → σ → Prog Q' R' (R z × σ)) (s : σ) :
    Paired (fun r r' => Rel r.1 r'.1 ∧ r.2 = r'.2) (fun _ => False) (x.serve k s) (y.serve k s) := fun τ g t => by
  rw [lawWith_serve, lawWith_serve]
  refine Coupled.map ((c _ (under g k) (s, t)).mono (fun r r' e => ?_) le_rfl le_rfl)
  rcases e with ⟨e, e'⟩ | e
  · exact .inl ⟨⟨e, congrArg Prod.fst e'⟩, congrArg Prod.snd e'⟩
  · exact e.elim

variable {p : Profile} {F : Frame p} (C C' : Finset p.Party) (N : ℕ) (X : F.Rules) (ν : Shares → PMF Pair) (key : KeyOnly.Key) {α β σ : Type}
/-- Results and calls of the oracles of messages. -/
def loud : ((F.setting.Both ⊕ Bytes) ⊕ F.Table) ⊕ Wire.Table F.rings → Bool
  | .inl (.inl (.inl (.inl (.result ..)))) | .inr _ => true | _ => false
theorem served_pure (a : α) (e : (z : F.setting.Both) → σ → O F (Both.Ans _ z × σ)) (wire) (s : σ) : served (pure a) e wire s = pure (a, s) := rfl
theorem served_bind (c : F.Code F.setting.Both (Both.Ans _) α) (k : α → F.Code F.setting.Both (Both.Ans _) β)
    (e : (z : F.setting.Both) → σ → O F (Both.Ans _ z × σ)) (wire) (s : σ) :
    served (c >>= k) e wire s = served c e wire s >>= fun r => served (k r.1) e wire r.2 := Common.serve_seq ..
theorem served_map (c : F.Code F.setting.Both (Both.Ans _) α) (k : α → β) (e : (z : F.setting.Both) → σ → O F (Both.Ans _ z × σ)) (wire) (s : σ) :
    served (k <$> c) e wire s = (fun r => (k r.1, r.2)) <$> served c e wire s := Common.serve_map ..
theorem served_port (z : F.setting.Both) (e : (z : F.setting.Both) → σ → O F (Both.Ans _ z × σ)) (wire) (s : σ) :
    served (port (call z)) e wire s = e z s := by
  rw [port, Common.via_call]; exact Common.serve_call ..
theorem served_quiet (c : F.Code F.setting.Both (Both.Ans _) α) (h : c.Calls loud 0) (f : F.setting.Func) (d) :
    served c (engineM C C' X key) onWire (f, d) = (fun r => (r.1, r.2, d)) <$> served c (copyBy C C' X (setKey C' key)) onSpare f := by
  induction c generalizing f with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b) f)
  | ask z k ih =>
    have ih' (r f) := ih r (by simpa using h.2 r) f
    rw [Prog.ask_eq, served_bind, served_bind, map_bind]
    rcases z with ((z | z) | z) | z
    · have e : engineM C C' X key z (f, d) = (fun r => (r.1, r.2, d)) <$> copyBy C C' X (setKey C' key) z f := by
        rcases z with z | z
        · cases z with | result => exact absurd h.1 (by simp [loud]) | _ => rfl
        · cases z <;> rfl
      have a (s) : served (call (R := Two (Two (Two (Both.Ans _) fun _ => Out) Table.Val) Wire.Table.Val) (.inl (.inl (.inl z)))) (engineM C C' X key) onWire s =
        engineM C C' X key z s := Common.serve_call ..
      have b (s) : served (call (R := Two (Two (Two (Both.Ans _) fun _ => Out) Table.Val) Wire.Table.Val) (.inl (.inl (.inl z))))
        (copyBy C C' X (setKey C' key)) onSpare s = copyBy C C' X (setKey C' key) z s := Common.serve_call ..
      rw [a, b, e, bind_map_left]; exact congrArg _ (funext fun r => ih' r.1 r.2)
    · simp only [served, Common.serve_call, bind_map_left] at ih' ⊢; exact congrArg _ (funext fun r => ih' r f)
    · simp only [served, Common.serve_call, bind_map_left] at ih' ⊢; exact congrArg _ (funext fun r => ih' r f)
    · exact absurd h.1 (by simp [loud])
/-- A move of the desk, on the oracles of the family. -/
def moveO (W : Desk F.rings) (x : Move F.rings) : O F (x.Reply × Desk F.rings) :=
  (W.move C N Wire.hashed ν x).via fun | .inl z => onHash z | .inr z => onWire z
theorem served_move (W : Desk F.rings) (x : Move F.rings) (e : (z : F.setting.Both) → σ → O F (Both.Ans _ z × σ)) (s : σ) :
    served (W.move C N hashed ν x) e onWire s = (·, s) <$> moveO C N ν W x := by
  have a : W.move C N (hashed (Q := F.setting.Both) (A := Both.Ans _)) ν x = (W.move C N Wire.hashed ν x).via
      (fun | .inl z => hashed z | .inr z => Wire.look z) := by
    rw [Wire.via_move]
    · congr 1
    · intro z; rfl
  rw [a, served, Common.serve_via, moveO, ← Common.serve_still]
  congr 1; funext z t; rcases z with z | z <;> exact Common.serve_call ..
theorem wired_move (w : Stock F.rings) (x : Move F.rings) :
    wiredO C C' N ν key (.move x) w = (fun r => (r.1, { w with desk := r.2 })) <$> moveO C N ν w.desk x := by
  rw [wiredO, Wire.turn, Common.via_map]; rfl

end LargeTables.Run.Sim
