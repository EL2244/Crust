import LargeTables.Proof.Join.Keeps.Turn.Engine
import LargeTables.Proof.Join.Runs.Natural

/-! # Code that is served by an engine -/
noncomputable section
namespace LargeTables.Run.Over
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open LargeTables.Wire (keyPoints still)
open MoulinTables (Shares KeyTest)
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {M : Mode F} {k₀ : Option Public}
variable {σ α β : Type} (e : (z : F.setting.Both) → σ → O F (Both.Ans _ z × σ)) (wire : (z : Wire.Table F.rings) → O F z.Val)
theorem sv_bind (c : F.Code F.setting.Both (Both.Ans _) α) (k : α → F.Code F.setting.Both (Both.Ans _) β) (s : σ) :
    served (c >>= k) e wire s = served c e wire s >>= fun r => served (k r.1) e wire r.2 := Common.serve_seq ..
theorem sv_map (c : F.Code F.setting.Both (Both.Ans _) α) (k : α → β) (s : σ) :
    served (k <$> c) e wire s = (fun r => (k r.1, r.2)) <$> served c e wire s := Common.serve_map ..
theorem sv_port (z : F.setting.Both) (s : σ) : served (port (call z)) e wire s = e z s := by
  rw [port, Common.via_call]; exact Common.serve_call ..
theorem sv_ite (t : Prop) {_ : Decidable t} (c c' : F.Code F.setting.Both (Both.Ans _) α) (s : σ) :
    served (if t then c else c') e wire s = if t then served c e wire s else served c' e wire s := by split_ifs <;> rfl
/-- The code leaves the state of the engine. -/
def Calm (c : F.Code F.setting.Both (Both.Ans _) α) : Prop := ∀ s, Lands (fun r => r.2 = s) (served c e wire s)
variable {e wire}
namespace Calm
theorem pure (a : α) : Calm e wire (Pure.pure a) := fun _ => rfl
theorem bind {c : F.Code F.setting.Both (Both.Ans _) α} {k : α → F.Code F.setting.Both (Both.Ans _) β} (h : Calm e wire c) (hk : ∀ a, Calm e wire (k a)) :
    Calm e wire (c >>= k) := fun s => by rw [sv_bind]; exact (h s).bind fun r hr => hr ▸ hk r.1 r.2
theorem look (z : F.Table) : Calm e wire (look z) := fun s => by
  rw [Frame.look, served, Common.serve_call]; exact .map (.all _ fun _ => rfl)
theorem hashed (z : Bytes) : Calm e wire (hashed z) := fun s => by
  rw [Frame.hashed, served, Common.serve_call]; exact .map (.all _ fun _ => rfl)
theorem wired (z : Wire.Table F.rings) : Calm e wire (Wire.look z) := fun s => by
  rw [Wire.look, served, Common.serve_call]; exact .map (.all _ fun _ => rfl)
theorem via {Q : Type} {R : Q → Type} (c : Prog Q R α) {g : (z : Q) → F.Code F.setting.Both (Both.Ans _) (R z)} (hg : ∀ z, Calm e wire (g z)) :
    Calm e wire (c.via g) := by
  induction c with
  | ret a => exact pure a
  | draw l k ih => exact fun s b _ => ih b s
  | ask z k ih => exact (hg z).bind ih
theorem each : ∀ {n : ℕ} {g : Fin n → F.Code F.setting.Both (Both.Ans _) α}, (∀ i, Calm e wire (g i)) → Calm e wire (Common.each n g)
  | 0, _, _ => pure _
  | _ + 1, _, h => (h 0).bind fun _ => (each fun i => h i.succ).bind fun _ => pure _
theorem move (W : Wire.Desk F.rings) (ν : Shares → PMF Pair) (x : Wire.Move F.rings) : Calm e wire (W.move C N Frame.hashed ν x) := by
  have a : W.move C N (Frame.hashed (Q := F.setting.Both) (A := Both.Ans _)) ν x = (W.move C N Wire.hashed ν x).via
      (fun | .inl z => Frame.hashed z | .inr z => Wire.look z) := by
    rw [Wire.via_move]
    · congr 1
    · intro z; rfl
  rw [a]
  exact via _ fun | .inl z => hashed z | .inr z => wired z
/-- What the code gives, with the state unchanged. -/
theorem lands {P : α → Prop} {c : F.Code F.setting.Both (Both.Ans _) α} (h : Calm e wire c) (hP : Lands P c) (s : σ) :
    Lands (fun r => P r.1 ∧ r.2 = s) (served c e wire s) := (hP.serve _ s).and (h s)
end Calm
theorem list_lands (s : F.Home) (j l o₁ o₂ y) (t : σ) :
    Lands (fun r => r.1.2 = s.at j (.listed l o₁ o₂ y) ∧ r.2 = t) (served (s.list C j l o₁ o₂ y) e wire t) := by
  refine Calm.lands (P := fun r : Option F.Sent × F.Home => r.2 = s.at j (.listed l o₁ o₂ y)) ?_ (by unfold Home.list; exact .after _ fun _ => rfl) t
  unfold Home.list
  refine Calm.bind (.each fun i => ?_) fun _ => .pure _
  split_ifs; exacts [.look _, .pure _]
variable (π : σ → F.setting.Func)
theorem stores_land (he : ∀ ρ l y u, Lands (fun r => π r.2 = { π u with store := (π u).store.put ρ l y }) (e (.inl (.store ρ l y)) u))
    (y : Entry → p.Party → F.short.P) (l : List Entry) (t : σ) :
    Lands (fun r => π r.2 = { π t with store := l.foldl (fun t a => t.put .short a (y a)) (π t).store })
      (served (l.forM fun a => port (F.runPorts.store a (y a))) e wire t) := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih =>
    rw [List.forM_eq_forM, List.forM_cons, sv_bind]
    erw [sv_port]
    refine (he _ _ _ t).bind fun r hr => (ih r.2).mono fun r' h => ?_
    rw [h, hr]; rfl

end LargeTables.Run.Over
