import MoulinUnaided.Proof.Whole.Channels.KeyBridge
import MoulinUnaided.Proof.Whole.Committees.VaultPlan
open Common Common.Hop
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical Finset Function
open scoped ENNReal
open Common (ofCoins Tab lazyT avg laws beside)
open Common.Hop (val)
open Common (Game)
open Shared.Gauss.Tool.Hyb (tab val_ret val_pure val_draw val_ask val_bind val_bind' val_map val_sample val_project val_aside avg_bind' avg_map)
variable {G : Moulin.Engine.Setup} {T : Kinds} {α β ω σ τ ι Q Q' Z Z' : Type} {R' : Q' → Type}

variable {I Q₀ : Type} {R₀ : Q₀ → Type} {N : Hosts G} (K : Kem) (nb : ℕ) (f : Public N → Prf G T)
  (Λ : Layer I R₀ α (Public N) Nothing Bool) {B : Net G T I R₀}
  (S : Sight B Λ.σ)
variable (level : ℕ) (ora : Drawn N → (y : Ora N T) → Above Λ T R' y.Reply) (h' : (x : Q') → τ → PMF (R' x × τ))
abbrev sides : (z : Λ.Z ⊕ Ora N T) → PMF (Two Λ.V Ora.Reply z) := laws Λ.ν fun _ => unif _
abbrev Sides (T : Kinds) := Tab (Two Λ.V (Ora.Reply (N := N) (T := T)))
def left (F : Sides Λ T) : Tab Λ.V := fun z => F (.inl z)
def right (F : Sides Λ T) : Table N T := fun y => F (.inr y)
theorem beside_eta (F : Sides Λ T) : F = beside (left Λ F) (right Λ F) := funext fun z => by cases z <;> rfl
theorem val_inside (p : Prog (Empty ⊕ Λ.Z) (Two Nothing Λ.V) β) (g : β → τ × Sides Λ T → ℝ≥0∞) (t F) :
    Hop.val (Shared.Gauss.Tool.Hyb.both h' (sides Λ)) g (inside Λ p) (t, F) =
      avg (lazyT Λ.ν (raise p) (left Λ F)) fun r => g r.1 (t, beside r.2 (right Λ F)) :=
  (congrArg (Hop.val _ g _ ⟨t, ·⟩) (beside_eta Λ F)).trans (val_left ..)
def inner (k : Drawn N) : (y : Low B N) → B.μ × Λ.σ × Vault N T → Above Λ T R' (y.Reply × B.μ × Λ.σ × Vault N T)
  | .aim x, (m, z, v) => (fun r => (r.1, m, r.2, v)) <$> inside Λ ((ofCoins (B.aim x m)).serve Λ.host z)
  | .go x w, (m, z, v) => (fun r => (r.1.1, r.1.2, r.2, v)) <$> inside Λ ((ofCoins (B.go x w m)).serve Λ.host z)
  | .ora x, (m, z, v) => (fun r => (r.1, m, r.2, v)) <$> inside Λ (Λ.host x z)
  | .logged i n d x, (m, z, v) => pure (decide (S.logged (m, z) i n d x), m, z, v)
  | .sealed d i j, (m, z, v) => pure (S.sealed z d i j, m, z, v)
  | .refit x t n π r, (m, z, v) => let y := S.refit x t n π (r, z); pure (y.1, m, y.2, v)
  | .svc y, (m, z, v) => (fun r => (r.1, m, z, r.2)) <$> (ofCoins (vault (f k.pk) level (k.table · |>.1) y v)).via (ora k)
def atopHost (x : Up B N) (s : Drawn N × Notes N T × B.μ × Λ.σ × Vault N T) :
    Above Λ T R' (x.Reply × Drawn N × Notes N T × B.μ × Λ.σ × Vault N T) :=
  (fun r : (x.Reply × Notes N T) × B.μ × Λ.σ × Vault N T => (r.1.1, s.1, r.1.2, r.2)) <$>
    (ofCoins (layer K nb true s.1.pk (s.1.table · |>.1) x s.2.1)).serve (inner f Λ S level ora s.1) s.2.2
theorem atop_host (start : ι → Above Λ T R' (Drawn N)) :
    (atop K nb f Λ S level start ora).host = atopHost K nb f Λ S level ora := funext₂ fun x s => by
  unfold atop atopHost; dsimp only; congr 2; funext y ⟨_, _, _⟩; cases y <;> rfl

def idle (k : Drawn N) : (y : Low B N) → B.μ × Vault N T →
    Prog (Q₀ ⊕ Ora N T) (Two R₀ Ora.Reply) (y.Reply × B.μ × Vault N T)
  | .aim x, w => (·, w) <$> (ofCoins (B.aim x w.1)).via fun y => call (Sum.inl y)
  | .go x v, w => (fun r => (r.1, r.2, w.2)) <$> (ofCoins (B.go x v w.1)).via fun y => call (Sum.inl y)
  | .ora x, w => (·, w) <$> call (Sum.inl x)
  | .logged .., w => pure (true, w) | .sealed .., w => pure (0, w) | .refit _ _ _ _ r, w => pure (r, w)
  | .svc y, w => (fun r => (r.1, w.1, r.2)) <$> (ofCoins (vault (f k.pk) 3 (k.table · |>.1) y w.2)).via fun
    | .dec a y => pure (K.dec (k.sk a) y) | y => call (Sum.inr y)
def plainHost (x : Up B N) (s : Drawn N × Notes N T × B.μ × Vault N T) :
    Prog (Q₀ ⊕ Ora N T) (Two R₀ Ora.Reply) (x.Reply × Drawn N × Notes N T × B.μ × Vault N T) :=
  (fun r : (x.Reply × Notes N T) × B.μ × Vault N T => (r.1.1, s.1, r.1.2, r.2)) <$>
    (ofCoins (layer K nb false s.1.pk (s.1.table · |>.1) x s.2.1)).serve (idle K f s.1) s.2.2
theorem plain_host : (plain (α := α) N K nb f B).host = plainHost K nb f := funext₂ fun _ _ => by
  unfold plain plainHost; dsimp only; congr 2
end MoulinUnaided.Whole.Pairwise.OnHosts
