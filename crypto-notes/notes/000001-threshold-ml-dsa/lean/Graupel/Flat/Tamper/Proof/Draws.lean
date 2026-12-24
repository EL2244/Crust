import Graupel.Flat.Proof.Plan.All
import Graupel.Flat.Tamper.Statement.Claim
import Graupel.Proof.IdealKeygen.Twice
import Graupel.Statement.IdealKeygen.Game
/-! # Flat Graupel after a choice: the dealer's draws, written out, and the dealt drawing keeps their law -/
noncomputable section
namespace Graupel.Flat.Tamper
open Classical Finset Common

theorem keys_law : keyGenDist = (unif Key).bind fun ρ => (unif Key).bind fun seed => (unif Mat).bind fun A =>
    (unif rowsSk.R).bind fun a => (unif rowsOk.R).bind fun a' => testedKey.bind fun s => (roundedGamma (gammaCentre s)).bind fun Γ =>
    (each 5 fun _ => lockSecret).bind fun g => rowsSk.secret.bind fun sk => rowsOk.secret.bind fun ok =>
    (rowsSk.body a sk (payloadSk sk s Γ)).bind fun b => (rowsOk.body a' ok (payloadOk sk s.1 g ok)).bind fun b' =>
    .pure ⟨⟨⟨ρ, Common.image A s, seed, b, b'⟩, A, a, a'⟩, s, Γ, g, sk, ok⟩ := by
  unfold keyGenDist Graupel.keyGen
  rw [lazy_sample]
  refine congrArg _ (funext fun ρ => ?_)
  rw [lazy_sample]
  refine congrArg _ (funext fun seed => ?_)
  refine (lazy_three Graupel.Oracle.dist (x := .expandA ρ) (y := .halvesSk seed) (z := .halvesOk seed) _ nofun nofun nofun).trans ?_
  refine congrArg _ (funext fun A => congrArg _ (funext fun a => congrArg _ (funext fun a' => ?_)))
  simp only [lazy_sample]
  rfl
/-- The seed values may be drawn again. -/
theorem secret_again {β : Type} (f : rowsSk.Sec → PMF β) :
    (rowsSk.secret.bind fun x => (rowsSk.secret.map (·.2)).bind fun w => f (x.1, w)) = rowsSk.secret.bind f := by
  have e : rowsSk.secret = (partsOf sparseTernary).bind fun S => (each 3 fun _ => partsOf (gauss 284.3)).bind fun w => .pure (S, w) := rfl
  rw [e]
  simp only [PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, PMF.bind_const]
theorem draw_eq (G : Drawing) (c κ) : (G.draw c κ).map (put κ) = (gammas (G.coset c) κ.s).bind fun Γ => (G.seeds c).bind fun w =>
    (Rows.body { rowsSk with noise := G.noiseSk } κ.table.halvesSk (κ.sk.1, w) (payloadSk (κ.sk.1, w) κ.s Γ)).bind fun b =>
    (Rows.body { rowsOk with noise := G.noiseOk } κ.table.halvesOk κ.ok (payloadOk (κ.sk.1, w) κ.s.1 κ.g κ.ok)).bind fun b' =>
    .pure (put κ ((b, b'), Γ, w)) :=
  (PMF.map_bind ..).trans (congrArg _ (funext fun _ => (PMF.map_bind ..).trans (congrArg _ (funext fun _ =>
    (PMF.map_bind ..).trans (congrArg _ (funext fun _ => (PMF.map_bind ..).trans (congrArg _ (funext fun _ => PMF.pure_map ..))))))))
theorem again {Γ G S W O B B' δ : Type} (p : PMF Γ) (q : PMF G) (r : PMF (S × W)) (u : PMF W) (v : PMF O)
    (b : Γ → S × W → PMF B) (b' : S × W → G → O → PMF B') (k : Γ → G → S × W → O → B → B' → PMF δ)
    (h : ∀ f : S × W → PMF δ, (r.bind fun x => u.bind fun w => f (x.1, w)) = r.bind f) :
    (p.bind fun γ => q.bind fun g => r.bind fun x => v.bind fun o => (b γ x).bind fun _ => (b' x g o).bind fun _ =>
      p.bind fun γ => u.bind fun w => (b γ (x.1, w)).bind fun y => (b' (x.1, w) g o).bind (k γ g (x.1, w) o y)) =
    p.bind fun γ => q.bind fun g => r.bind fun x => v.bind fun o => (b γ x).bind fun y => (b' x g o).bind (k γ g x o y) := by
  simp only [PMF.bind_const, ← PMF.bind_comm p]
  refine congrArg _ (funext fun γ => congrArg _ (funext fun g => ?_))
  exact (congrArg _ (funext fun x => PMF.bind_comm ..)).trans (h fun x => v.bind fun o => (b γ x).bind fun y => (b' x g o).bind (k γ g x o y))
theorem inside {α β γ : Type} {p : PMF α} {f : α → PMF β} {g : β → PMF γ} {f' : α → PMF γ} (h : ∀ a, (f a).bind g = f' a) :
    (p.bind f).bind g = p.bind f' := (PMF.bind_bind ..).trans (congrArg _ (funext h))
theorem dealt_law : (keyGenDist.bind fun κ => (dealt.draw () κ).map (put κ)) = keyGenDist := by
  refine (congrArg (PMF.bind · _) keys_law).trans (Eq.trans ?_ keys_law.symm)
  refine inside fun ρ => inside fun seed => inside fun A => inside fun a => inside fun a' => inside fun s => Eq.trans ?_
    (again _ _ _ _ _ (fun Γ sk => rowsSk.body a sk (payloadSk sk s Γ)) (fun sk g ok => rowsOk.body a' ok (payloadOk sk s.1 g ok))
      (fun Γ g sk ok b b' => .pure (⟨⟨⟨ρ, Common.image A s, seed, b, b'⟩, A, a, a'⟩, s, Γ, g, sk, ok⟩ : Keys)) secret_again)
  exact inside fun Γ => inside fun g => inside fun sk => inside fun ok => inside fun b => inside fun b' =>
    (PMF.pure_bind ..).trans (draw_eq dealt ..)
end Graupel.Flat.Tamper
