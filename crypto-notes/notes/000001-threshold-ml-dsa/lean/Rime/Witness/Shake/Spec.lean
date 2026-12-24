import Rime.Proof.Shake.Spec
import Rime.Witness.Statement
open Rime.Encoding Rime.Model Rime.Shake
noncomputable section
namespace Rime.Witness.Shake
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
variable {ρ : Row} {W : World ρ.n} {σ : Type} {L : ℕ}

abbrev Tag := Key × Bytes × Bytes × Fin 256
def toyKey (L : ℕ) (xi : Key) : Code L Key := .ask (.inl xi.bytes) fun o => .ret fun i => xi i + o (i.castLE (by decide))
def toyTag (L : ℕ) (vk : Key) (c m : Bytes) : Code L Tag := .ask (.inr (vk.bytes ++ c ++ m)) fun o => .ret (vk, c, m, Whole.stream o 0)
def toy (L : ℕ) : Coded L Key Tag :=
  ⟨toyKey L, fun xi c m _ => toyKey L xi >>= fun vk => some <$> toyTag L vk c m, fun vk c m s => (decide <| s = ·) <$> toyTag L vk c m⟩
def Binds : Prop := ∀ L (g : (z : Hash) → Ans L z) vk c m s, fixed g ((toy L).verify vk c m s) =
  .pure (decide (s = (vk, c, m, Whole.stream (g (.inr (vk.bytes ++ c ++ m))) 0)))

abbrev Moves (ρ : Row) (W : World ρ.n) (σ : Type) := Live.Play (Shake.Move.Reply (ρ := ρ) (W := W) (σ := σ))
def sent (L : ℕ) (l : Moves ρ W σ) : Live.Play (Shake.Replies ρ W σ L) := l.map fun c => ⟨.inr c.1, c.2⟩
def player (L : ℕ) (l : Moves ρ W σ) (f : Shake.Output ρ W σ) : Shake.Player ρ W σ L := fun _ =>
  (fun r => if r = sent L l then f else { f with ctx := .replicate 256 0 }) <$> Live.script (sent L l)
def Keyed (l : Moves ρ W σ) (r : Rec ρ W σ) : Prop := ∀ i ∉ W.C, ∃ m e₁ e₂ e₃ parcels rp,
  (l.filterMap fun c => match c with | ⟨.start j, some _⟩ => some j | _ => none)[m]? = some i ∧ ⟨.start i, some (.one e₁)⟩ ∈ l ∧
  ⟨.deliver m (.two e₂), some (.three e₃ parcels)⟩ ∈ l ∧ ⟨.deliver m rp, some (.sealed r.V r.pub (r.seals i))⟩ ∈ l ∧
  ⟨.recover i r, true⟩ ∈ l

def Each (P : ∀ (ρ : Row) (W₀ : World ρ.n) (lab : Key ↪ Key) (_ : Wire (setting ρ (marked W₀ lab Tag))), Tests → Prop → Bool → Prop) : Prop :=
  ∀ ρ ∈ liveRows, ∀ (C : Finset (Fin ρ.n)) (h : Fin ρ.n), #C < ρ.t → h ∉ C → ∃ (W₀ : World ρ.n) (lab : Key ↪ Key),
    W₀.C = C ∧ W₀.h = h ∧ (∃ C' ld, Bound.Fit (G := setting ρ (marked W₀ lab Tag)) C' ld) ∧ (counts ρ).Under (marked W₀ lab Tag) ∧
    (∃ w : Wire (setting ρ (marked W₀ lab Tag)), Wired w ∧ Shows w.vk lab) ∧
    ∀ w, Wired w → (toy (code w).L).Ok 2 ∧ ∀ x least weak, P ρ W₀ lab w x least weak
def Lives : Prop := Each fun ρ _ _ w x least weak => ∃ l f, Keyed l f.record ∧
  0 < (Shake.game x (code w) (toy _) (counts ρ) least weak).chance (player _ l f)
def Met : Prop := (∃ y : Choice, y.Ok) ∧ (∀ ρ ∈ liveRows, ∃ x : Tests, x.Ok ρ) ∧ Each fun ρ W₀ lab w x least weak =>
  ∃ (F : _root_.Quantum.Attacker (Keys ρ (marked W₀ lab Tag)) _ (Shake.Replies ρ (marked W₀ lab Tag) Tag (code w).L)
    (Shake.Output ρ (marked W₀ lab Tag) Tag)) (N : ℕ), F.Caps Sum.isLeft 1 1 1 0 ∧ Sends Sum.isLeft F.shadow N ∧
    (∀ i, Law.Calls Sum.isLeft (F.shadow i) 1) ∧ (Pos (Gains.counted 1) ∧ (Gains.counted 1).Bounds Sum.isLeft F.shadow) ∧
    0 < (Shake.game x (code w) (toy _) (counts ρ) least weak).chance F.shadow
def Open : Prop := ∀ (L : ℕ) (VK σ : Type) (S : Coded L VK σ), (∀ vk c m s, Leaves (· = true) (S.verify vk c m s)) →
  ∀ y s, (Shake.forging S).chance (fun _ => pure (some (y, s))) = 1
def Shut : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (σ : Type) (C : Whole.Coding (signer ρ W)) (S : Coded C.L W.identity.VK σ),
  (∀ vk c m s, Leaves (· = false) (S.verify vk c m s)) → ∀ x k least weak A, (Shake.game x C S k least weak).chance A = 0
def Claims : Prop := Binds ∧ Lives ∧ Met ∧ Open ∧ Shut
end Rime.Witness.Shake
