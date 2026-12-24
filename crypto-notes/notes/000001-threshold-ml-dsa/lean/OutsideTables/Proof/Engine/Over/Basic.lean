import OutsideTables.Proof.Engine.Over.Relation

/-! # Small facts on the two sides -/
noncomputable section
namespace OutsideTables.Run
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame
open MoulinTables (Name Item Row Short Dial Fp Nonce Kit prime scaled scaledSum product up widened cross KeyTest gram)
namespace Over
variable {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h} {Cs : Finset p.Holder} {cap : ℕ} {X : F.Rules C C'} {α β γ : Type} {key : Key}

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
theorem serveRuns_outer (c : With F.R Bytes (fun _ => Out) α) : serveRuns X (outer c) f = (·, f) <$> outer c := by
  induction c using Prog.induction_do with
  | hp a => rfl
  | hs β l k ih => simp only [outer_bind, outer_sample, serveRuns_bind, serveRuns_sample, ih, _root_.map_bind, bind_map_left]
  | hc x k ih =>
    have e : serveRuns X (outer (call x)) f = (·, f) <$> outer (call x) := by
      rcases x with z | z
      · exact (congrArg (serveRuns X · f) (via_call ..)).trans ((serveRuns_hashed f z).trans (congrArg _ (via_call ..).symm))
      · exact (congrArg (serveRuns X · f) (via_call ..)).trans ((serveRuns_look f z).trans (congrArg _ (via_call ..).symm))
    simp only [outer_bind, serveRuns_bind, e, ih, _root_.map_bind, bind_map_left]
end Left

section Right
variable (w : Desk F.R × Vault p)
@[simp] theorem serveWire_pure (a : α) : serveWire (C := C) (C' := C') Cs cap key (pure a) w = pure (a, w) := rfl
@[simp] theorem serveWire_bind (c : F.Relay C C' α) (k : α → F.Relay C C' β) :
    serveWire Cs cap key (c >>= k) w = serveWire Cs cap key c w >>= fun r => serveWire Cs cap key (k r.1) r.2 := serve_seq ..
@[simp] theorem serveWire_map (g : α → β) (c : F.Relay C C' α) :
    serveWire Cs cap key (g <$> c) w = (fun r => (g r.1, r.2)) <$> serveWire Cs cap key c w := serve_map ..
@[simp] theorem serveWire_sample (μ : PMF α) : serveWire (C := C) (C' := C') Cs cap key (sample μ) w = (·, w) <$> sample μ := rfl
theorem serveWire_move (x : Move F.R) :
    serveWire (C := C) (C' := C') Cs cap key (relay (.inr x)) w = outer (moveBy C C'.1 Cs cap key x w) := serve_call ..
theorem serveWire_inner (c : Prog (F.setting C C').Hash (Hash.Ans _) α) : serveWire Cs cap key (Frame.inner c) w = (·, w) <$> port c := by
  induction c using Prog.induction_do with
  | hp a => rfl
  | hs β l k ih =>
    simp only [Frame.inner, via_bind, via_sample, serveWire_bind, serveWire_sample, port_bind, port_sample, _root_.map_bind, bind_map_left] at ih ⊢
    simp only [ih]
  | hc x k ih =>
    have e : serveWire Cs cap key (call (R := Two (Two (fun _ => Out) Move.Reply) (Hash.Ans _)) (.inr x) : F.Relay C C' _) w = (·, w) <$> port (call x) := serve_call ..
    simp only [Frame.inner, via_bind, via_call, serveWire_bind, e, port_bind, _root_.map_bind, bind_map_left] at ih ⊢
    simp only [ih]
end Right
end Over

end OutsideTables.Run
