import MoulinTables.Proof.Two.Engine.Relation

/-! # Small facts on the two sides -/
noncomputable section
namespace MoulinTables.Two.Run
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire _root_.MoulinTables.Two.Run.Frame
namespace Over
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : ℕ} {X : F.Rules C C'} {α β γ : Type} {key : Key}

section Ports
variable {Q : Type} {A : Q → Type}
@[simp] theorem port_pure (a : α) : port (F := F) (pure a : Prog Q A α) = pure a := rfl
@[simp] theorem port_bind (c : Prog Q A α) (k : α → Prog Q A β) : port (F := F) (c >>= k) = port c >>= fun a => port (k a) := via_bind ..
@[simp] theorem port_map (g : α → β) (c : Prog Q A α) : port (F := F) (g <$> c) = g <$> port c := via_map ..
@[simp] theorem port_sample (μ : PMF α) : port (F := F) (sample μ : Prog Q A α) = sample μ := rfl
end Ports
/-- Code that calls `H` and the oracles after a pass. -/
def outer {Q : Type} {A : Q → Type} (c : With F.R Bytes (fun _ => Out) α) : F.Code Q A α :=
  c.via fun | .inl z => hashed z | .inr z => look z

section Left
variable (f : (F.setting C C').Func)
@[simp] theorem serveRuns_pure (a : α) : serveRuns X (pure a) f = pure (a, f) := rfl
@[simp] theorem serveRuns_bind (c) (k : α → F.Code _ _ β) : serveRuns X (c >>= k) f = serveRuns X c f >>= fun r => serveRuns X (k r.1) r.2 :=
  serve_seq ..
@[simp] theorem serveRuns_map (g : α → β) (c) : serveRuns X (g <$> c) f = (fun r => (g r.1, r.2)) <$> serveRuns X c f := serve_map ..
@[simp] theorem serveRuns_sample (μ : PMF α) : serveRuns X (sample μ) f = (·, f) <$> sample μ := rfl
theorem serveRuns_ite (P : Prop) [Decidable P] (c c' : F.Code _ _ α) :
    serveRuns X (if P then c else c') f = if P then serveRuns X c f else serveRuns X c' f := by split_ifs <;> rfl
@[simp] theorem serveRuns_hashed (z : Bytes) : serveRuns X (hashed z) f = (·, f) <$> hashed z := serve_call ..
@[simp] theorem serveRuns_look (z : Wire.Table F.R) : serveRuns X (look z) f = (·, f) <$> look z := serve_call ..
theorem serveRuns_user (u : (F.setting C C').User) :
    serveRuns X (port (call (R := Both.Ans _) (Sum.inl u))) f = port (user X.profile u f) := by
  rw [port, via_call]; exact serve_call ..
theorem serveRuns_adversary (z : (F.setting C C').Adv) :
    serveRuns X (port (call (R := Both.Ans _) (Sum.inr z))) f = port (adversary matching z f) := by
  rw [port, via_call]; exact serve_call ..
end Left

section Right
variable (w : Desk F.R × Vault p)
@[simp] theorem serveWire_pure (a : α) : serveWire (C := C) (C' := C') N key (pure a) w = pure (a, w) := rfl
@[simp] theorem serveWire_bind (c : F.Relay C C' α) (k : α → F.Relay C C' β) :
    serveWire N key (c >>= k) w = serveWire N key c w >>= fun r => serveWire N key (k r.1) r.2 := serve_seq ..
@[simp] theorem serveWire_map (g : α → β) (c : F.Relay C C' α) :
    serveWire N key (g <$> c) w = (fun r => (g r.1, r.2)) <$> serveWire N key c w := serve_map ..
@[simp] theorem serveWire_sample (μ : PMF α) : serveWire (C := C) (C' := C') N key (sample μ) w = (·, w) <$> sample μ := rfl
theorem serveWire_move (x : Move F.R) :
    serveWire (C := C) (C' := C') N key (relay (.inr x)) w = outer (moveBy C C'.1 N key x w) := serve_call ..
theorem serveWire_inner (c : Prog (F.setting C C').Hash (Setting.Hash.Ans _) α) : serveWire N key (Frame.inner c) w = (·, w) <$> port c := by
  induction c using Prog.induction_do with
  | hp a => rfl
  | hs β l k ih =>
    simp only [Frame.inner, via_bind, via_sample, serveWire_bind, serveWire_sample, port_bind, port_sample, _root_.map_bind, bind_map_left] at ih ⊢
    simp only [ih]
  | hc x k ih =>
    have e : serveWire N key (call (R := Two (Two (fun _ => Out) Move.Reply) (Setting.Hash.Ans _)) (.inr x) : F.Relay C C' _) w = (·, w) <$> port (call x) := serve_call ..
    simp only [Frame.inner, via_bind, via_call, serveWire_bind, e, port_bind, _root_.map_bind, bind_map_left] at ih ⊢
    simp only [ih]
end Right
end Over

end MoulinTables.Two.Run
