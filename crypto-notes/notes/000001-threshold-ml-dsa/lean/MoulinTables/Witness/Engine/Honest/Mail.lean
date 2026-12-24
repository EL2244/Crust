import MoulinTables.Witness.Engine.Honest.OnEngine
import MoulinCores.Witness.Engine.Runs.Post

/-! # An honest coordinator on the messages of the engine

The coordinator draws salts, sends the request, adds the MACs of Join, the messages of each round and those of Verdict, and keeps the chain of digests
by calls of the engine's hash. After the batch it runs Commit and one list. No party is corrupt. -/
noncomputable section
namespace MoulinTables.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Wire.Witness Frame Over
open MoulinCores.Run (Post.post)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} (X : F.Rules ∅ C') (write : ℕ → (F.setting ∅ C').Msg → F.Str) (lead : p.Party)
  (back : (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V)

def mail (x : Bytes ⊕ F.Turn ∅ C' (F.Mail ∅ C')) := askOn (p.Party → F.Mac) (fun z : F.Mail ∅ C' => Call.Ans _ z.call) x
/-- The calls of a batch, as moves of the game. -/
def toMail : (z : (F.setting ∅ C').Call) → F.MailPlayer ∅ C' (Call.Ans _ z)
  | .hash z => mail (.inr (.engine (.hash z))) | .join j n y _ => mail (.inr (.engine (.join j n y)))
  | .reply j n e _ => mail (.inr (.engine (.reply j n e))) | .verdict j n y => mail (.inr (.engine (.verdict j n y)))
  | .fix _ | .store .. | .aside .. => pure () | .draw _ | .start .. | .result .. | .peek .. => pure none
/-- The key, the known streams and one batch. It gives the key and the name of the items. -/
def prepareMail (d : F.Dg) : F.MailPlayer ∅ C' (Option (Public × Name)) := do
  let k ← mail (.inr (.key (fun _ => {}) fun _ => 0))
  mail (.inr (.fix (zero F C')))
  let M := p.preparers.toList
  let salt ← M.foldlM (fun t j => (fun a : Option F.Dg => update t j (a.getD d)) <$> mail (.inr (.draw j))) fun _ => d
  let b ← M.foldlM (fun t j => (fun a : Option (F.Dg × (p.Party → F.Mac)) => a.elim t fun y => (y.1, update t.2 j y.2)) <$>
    mail (.inr (.start j (.inl (order salt))))) (d, 0)
  let u := plan X (order fun _ => d) 0 0 (zero F C') write lead back
  let _ ← (Post.post u.prog u.gather write 1 () b.1 b.2).via toMail
  M.forM fun j => do let _ ← mail (.inr (.collect j 1))
  pure (k.map (·, firstName b.1))
/-- The honest coordinator on messages. -/
def mailCoordinator (N r : ℕ) (S : Finset p.Party) (d : F.Dg) (msg : Bytes) : F.MailPlayer ∅ C' (Option Sig) := do
  let some (k, n) ← prepareMail X write lead back d | pure none
  (closing n F.R C'.1 N r S k msg (filled n p k)).via (lateOn _ _)
/-- **An honest run on the messages of the engine can sign,** beside random oracles and from key generation on. The layouts do not read the salts, packed values
and strings for messages that are zero at the coins of the link read as they were written, and each check ring has 16 or more residues. -/
def SignsOnEngine : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (X : F.Rules ∅ C') (k N r : ℕ) (ε : ℝ) (S : Finset p.Party) (d : F.Dg)
  (msg : Bytes) write lead back, Joined X k ε → 16 ≤ k → 0 < F.most → F.nonceSlot 0 = default → F.kitSlot 0 = default → S ⊆ p.preparers → #S = p.T →
  1 ≤ N → p.rank = Moulin.ranked → 11 ≤ r → p.T₂ ≤ 25 → (∀ ν, X.layout (order ν) = X.layout (order fun _ => d)) →
  (∀ P r y, (∀ b, y (.coin b) = 0) → X.read P r (write r y) = some y) → (let P := (order fun _ => d).program (X.layout (order fun _ => d))
    ∀ x b, P.bundle x = some b → ∀ τ : F.Values, back x b (P.joined b (fun x' => (F.kind _).up (τ x')) (P.maskSlot x)) = τ x) →
  0 < (real X.profile).Pr (signingOn N (F.mailPorts ∅ C') (mailCoordinator X write lead back N r S d msg) msg)

/-- The points `m` are those of `m₀` but for the nonce, and for sharings of zero on the mask and the verdict bits. -/
def Moved {R : Rings p} (C' : Finset p.Party) (Y : Named R) (j : p.Party) (m m₀ : Mine R) : Prop := m = { m₀ with
  x₁ := m.x₁, x₂ := m.x₂, mask := update m₀.mask 0 (m₀.mask 0 + R.ptsL.fill 0 C' 0 Y.mask j)
  bit := update m₀.bit 0 fun b => m₀.bit 0 b + R.ptsK.fill (R.slotK default) C' 0 (Y.bit b) j }
/-- **On such points the messages are those of `Wire/Game` under other pads.** -/
def MirrorsMoved : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (N : ℕ) (ε : ℝ) H g (Q Z β τ α : Type) (A : Q → Type) (B : Z → Type)
  (E : Ports F ∅ C' Q A Z β B) (h : (z : Q) → τ → PMF (A z × τ)) (key : Key) υ (s : F.Home) (u : τ) (V : Vault p) (P : Wire.Player F.R α) (Y : Named F.R),
  p.Ok → F.R.Ok ε → s.desk = { book := filled 0 p key.pub } → s.shifts = V.shifts →
  (∀ j ∈ p.preparers, ∃ m₀, Holds C'.1 key V g j m₀ ∧ Moved C'.1 Y j (s.mine j) m₀) → Only After P →
  ∃ g', ∀ e ∈ (lawWith (wire H g key ∅ C'.1 N) P (s.desk, V)).support,
    ∃ e' ∈ (lawWith (stepOn N H g' E h key υ) (P.via (lateOn β B)) (s, u)).support, e'.1 = e.1 ∧ e'.2.1.desk.book = e.2.1.book

end MoulinTables.Run.Honest
