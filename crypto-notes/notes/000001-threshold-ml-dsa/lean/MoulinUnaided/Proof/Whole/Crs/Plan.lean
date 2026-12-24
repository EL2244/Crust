import MoulinUnaided.Whole.Crs
open _root_.Common Moulin.Engine MoulinUnaided.Engine.Shared MoulinUnaided.Whole.KeyStore
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer
open Classical Finset
open _root_.Common (Near)
open _root_.Common (Gains Sends)
open MoulinUnaided.Whole.LatticeCommit (Reply comKeys challenged p)
open MoulinUnaided.Whole.SeedLayer (Taking pulled Narrow)
open MoulinUnaided.Whole.KeyStore (numbers Store store upTo)
variable {G : Setup} {F : Face G} {α : Type} (D : Finset (Fin 256)) (name : Digest G → Piece) (gate : ℕ → ℕ) (K : Taking F α)
  (ρ : Rules G) (A : F.I → Prog (Act (upper F)) Reply α)
def stage (n : ℕ) (k : M (Store D G)) : ℝ := Game.chance (text D name gate K ρ n fun _ : Unit => some <$> supply D k) A
def Each (p : ∀ (G : Setup) (F : Face G) (α : Type) (_ : Finset (Fin 256)) (_ : Digest G → Piece) (_ : ℕ → ℕ) (_ : Taking F α)
    (_ : Rules G) (_ : F.I → Prog (Act (upper F)) Reply α) (_ : Gains) (_ : ℕ), Prop) : Prop :=
  ∀ G F α D name gate K ρ (o : F.Q → Bool) A (v : Gains) M, G.Ok → ρ.Ok → Narrow K →
    (∀ k : Store D G, (pulled K Store.ring (pure k)).IdealRules ρ.lay) →
    K.ideal.Profile (o ·.1) (fun _ => false) (fun _ => 1) → v.Bounds (marks o) A → Sends (marks o) A M →
    p G F α D name gate K ρ A v M
def Starts : Prop := Each fun _ _ _ D name gate K ρ A _ _ =>
  (entire D name gate K ρ).chance A = stage D name gate K ρ A 0 (store D (comKeys 0) fun _ => comKeys 0)
def Fixes : Prop := Each fun _ _ _ D name gate K ρ A _ _ =>
  stage D name gate K ρ A 0 (store D (comKeys 0) fun _ => comKeys 0) ≤ (∑ c ∈ D, learning 64 p 6 142
    ((text D name gate K ρ 0 fun x => some <$> supply D (store D (challenged (G := numbers D) c x) fun _ => comKeys 0)).run A) +
    256 / 2 ^ 431) + stage D name gate K ρ A 0 (upTo D 0 (comKeys 0))
def Moves : Prop := Each fun G _ _ D name gate K ρ A v M => ∀ n < G.R,
  Near (stage D name gate K ρ A n (upTo D n (comKeys 0))) (stage D name gate K ρ A (n + 1) (upTo D n (comKeys 0)))
    (max 0 (v.freshX 1 (2 * M + 4) 1 (1 / 2 ^ 512)))
    (max 0 (v.freshE 1 (2 * M + 4) 1 (1 / 2 ^ 512)) + 2 * (G.R * (G.R + 2)) * 256 / 2 ^ 257 + G.R / 2 ^ 512)
def Fills : Prop := Each fun G _ _ D name gate K ρ A _ _ => ∀ n < G.R,
  stage D name gate K ρ A (n + 1) (upTo D n (comKeys 0)) ≤ (∑ c : Fin 256, learning 64 p 6 142
    ((text D name gate K ρ (n + 1) fun x => some <$> supply D (upTo D n (challenged (G := numbers univ) c x))).run A) + 256 / 2 ^ 431) +
    stage D name gate K ρ A (n + 1) (upTo D (n + 1) (comKeys 0))
def Lands : Prop := Each fun G _ _ D name gate K ρ A v M =>
  Near (stage D name gate K ρ A G.R (withTrapdoors D))
    ((game (naming D G) ρ (Relaxed.coordinated (pulled K Store.ring (withTrapdoors D)))).chance ((plain D name gate ρ.nb).run A))
    (max 0 (v.freshX 1 (M + 2) (3 * ρ.nb) (1 / 2 ^ 512)))
    (max 0 (v.freshE 1 (M + 2) (3 * ρ.nb) (1 / 2 ^ 512)) + 9 * ρ.nb ^ 2 / 2 ^ 512 + 6 * (ρ.nb * (G.R + 2)) * 256 / 2 ^ 257)
def Reads : Prop := ∀ (G : Setup) (F : Face G) (ρ : Rules G) (s : Crs G) W (j : Party G) (t : Moulin.Engine.Task G) w, (∀ i ∈ t.old, W i = s.W i) →
  Moulin.Engine.answer ρ { s with W := W } (Engine.Shared.real (F := F) ρ) (.start j t) w = Moulin.Engine.answer ρ s (Engine.Shared.real ρ) (.start j t) w
end MoulinUnaided.Whole.CrsLayer
