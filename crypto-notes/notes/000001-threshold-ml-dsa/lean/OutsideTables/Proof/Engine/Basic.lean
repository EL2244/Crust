import OutsideTables.Statement.Engine.Translator
import Common.Tools.Prog

/-! # Small facts on ports, and code that calls `H` and the tables alone -/
noncomputable section
namespace OutsideTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Common.Prog
variable {p : Profile} {F : Frame p} {α β : Type} {Q : Type} {A : Q → Type}

@[simp] theorem port_pure (a : α) : port (F := F) (pure a : Prog Q A α) = pure a := rfl
@[simp] theorem port_bind (c : Prog Q A α) (k : α → Prog Q A β) : port (F := F) (c >>= k) = port c >>= fun a => port (k a) := via_bind ..
@[simp] theorem port_map (g : α → β) (c : Prog Q A α) : port (F := F) (g <$> c) = g <$> port c := via_map ..
@[simp] theorem port_sample (μ : PMF α) : port (F := F) (sample μ : Prog Q A α) = sample μ := rfl
/-- Code that calls `H` and the tables, beside the engine. -/
def outer (c : With F.R Bytes (fun _ => Out) α) : F.Code Q A α := c.via fun | .inl z => hashed z | .inr z => look z
@[simp] theorem outer_pure (a : α) : (outer (pure a) : F.Code Q A α) = pure a := rfl
@[simp] theorem outer_bind (c : With F.R Bytes (fun _ => Out) α) (k : α → With F.R Bytes (fun _ => Out) β) :
    (outer (c >>= k) : F.Code Q A β) = outer c >>= fun a => outer (k a) := via_bind ..
@[simp] theorem outer_map (g : α → β) (c : With F.R Bytes (fun _ => Out) α) : (outer (g <$> c) : F.Code Q A β) = g <$> outer c := via_map ..
@[simp] theorem outer_sample (μ : PMF α) : (outer (sample μ) : F.Code Q A α) = sample μ := rfl
@[simp] theorem outer_look (z : Wire.Table F.R) : (outer (look z) : F.Code Q A _) = look z := via_call ..
theorem outer_ite (P : Prop) [Decidable P] (c c' : With F.R Bytes (fun _ => Out) α) :
    (outer (if P then c else c') : F.Code Q A α) = if P then outer c else outer c' := by split <;> rfl
theorem outer_each {n : ℕ} (g : Fin n → With F.R Bytes (fun _ => Out) α) : (outer (each n g) : F.Code Q A _) = each n fun i => outer (g i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, outer_bind, ih, outer_pure]
variable {C : Finset p.Helper} {C' : Sets p.Helper p.h} {Cs : Finset p.Holder} {cap : ℕ}
theorem wired_eq (key : Key) (x : Move F.R) (s : F.Home) : (wired C C' Cs cap key x s : F.Code Q A _) =
    (fun r => (r.1, { s with desk := r.2.1, shifts := r.2.2.shifts })) <$> outer (move C C'.1 Cs cap key x (s.desk, { shifts := s.shifts })) := rfl
/-- The hand-off calls the tables alone. -/
theorem outer_hand (m : Mine F.R) (ν : Named F.R) (M : Mat) (a : p.Helper) (noise b x) :
    (outer (hand C Cs m ν M a noise b x) : F.Code Q A _) = hand C Cs m ν M a noise b x := by
  simp only [hand, gift, sealing, outer_bind, outer_each, outer_ite, outer_pure, outer_map, outer_sample]
  rfl

end OutsideTables.Run
