import MoulinCores.Statement.Engine.Early

/-! # Serac on the engine: the count of rounds against the views of the engine's parties -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame
/-- The honest parties of the engine answer the ports of the signers. All oracles stay open. -/
def Frame.engined {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (X : F.Rules C C') :
    (c : ((F.setting C C').Call ⊕ Bytes) ⊕ Wire.Table F.rings) → (F.setting C C').Real →
      F.Code (F.setting C C').Hash (Hash.Ans _) (Two (Two (Call.Ans _) fun _ => Out) Table.Val c × (F.setting C C').Real)
  | .inl (.inl c), R => port (engine X.profile c R)
  | .inl (.inr z), R => (·, R) <$> hashed z
  | .inr z, R => (·, R) <$> look z
/-- **`Ready` follows the engine.** On each run and for all answers of the oracles: if the run of an honest signer on a batch of attempts is under way and has taken the reply
to the round of the terms, then `Ready` holds for each attempt of the batch. No run is played. -/
def ReadyInTime : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (ν : Vec 5 Short → PMF Pair) (N : Counts)
  (always : Prop) (key : Key) (α : Type) (P : F.MailEager C C' α) (hid : (F.setting C C').Table),
  Leaves (fun r => let s := r.1.2.1; ∀ (a : Name) o, s.orders[a.1]? = some o → o.program = .attempts → a.2 < o.size →
      ∀ l ∈ p.signers o.crew \ C, ∀ m L, s.runs l m = some a.1 → r.2.runs l m = .live L → o.sends ≤ L.view.len → s.Ready C r.1.2.2 a)
    ((P.serve (early ν N (F.mailPorts C C') always Mail.sent key) ({}, 0)).serve (engined X)
      ⟨hid, none, fun _ _ => none, 0, fun _ => none, fun _ _ => .unused, fun _ _ => none, fun _ _ _ _ => none, fun _ _ _ => none⟩)

end MoulinCores.Run
