import ExactSeeds.Proof.BatchGone
import ExactSeeds.Proof.BatchLaw
/-! # The batch in rounds realizes the ideal preparation -/
noncomputable section
namespace ExactSeeds.Proof.Batch
open Classical Finset Function ExactSeeds.Protocol ExactSeeds.Batch
open Common hiding law
open scoped ENNReal

variable {W : World} {Γ : Profile} {G : Program Γ.N} {Δ : Dealing G} {C : Finset (Fin Γ.N)} {cap : ℕ} {pk : Online.Key} {s : Pair}
  {E : Type} {g : (x : W.Q) → E → PMF (W.R x × E)} {t : Late Δ}

theorem tied_ite {α : Type} {A : Mat} {c : Prop} [Decidable c] {p q : Hid Δ → W.Prog (α × Left Δ)} {p' q' : W.Prog (α × Right Δ)}
    (h : c → Tied A g t p p') (h' : ¬ c → Tied A g t q q') :
    Tied A g t (fun v => if c then p v else q v) (if c then p' else q') := by
  split_ifs with e
  exacts [h e, h' e]
theorem tied_living (h : Inv pk.1.2 t) (b : ℕ) {k : Hid Δ → Note Δ → W.Prog (Shown Δ × Left Δ)}
    {k' : Note Δ → W.Prog (Shown Δ × Right Δ)}
    (e : ∀ z, t.d.note z.b = some z → ¬ t.d.gone z.b → Tied pk.1.2 g t (k · z) (k' z)) :
    Tied pk.1.2 g t (fun v => living t.d (t.store v) b (k v)) (living t.d (t.os, t.st) b k') := by
  refine tied_ite (fun _ => tied_pure h _) fun c => ?_
  cases a : t.d.note b with
  | none => exact tied_pure h _
  | some z =>
    obtain rfl := (h.note b z a).index
    exact e z a c
/-- Each step carries tests that agree to equal means. -/
theorem tied_steps (hG : G.Sound) (small : G.f ≤ 255) (h : Inv pk.1.2 t) (x : W.Q ⊕ Move Δ) :
    Tied pk.1.2 g t (fun v => steps pk.1.2 (circuits W Γ Δ C cap pk s) x (t.d, t.store v))
      (steps pk.1.2 (served W Γ Δ C cap pk s) x (t.d, t.os, t.st)) := by
  rcases x with y | m
  · exact tied_call h y
  rw [steps_inr, funext fun v => steps_inr pk.1.2 (circuits W Γ Δ C cap pk s) t.d (t.store v) m]
  rcases m with x | ⟨b, p⟩ | ⟨b, F, y, given⟩ | ⟨b, given⟩
  · cases x
    case go => exact tied_pure h _
    case spoil b =>
      exact tied_ite (fun _ => tied_pass (x := .spoil b) not_false h) fun _ =>
        tied_living h b fun z a c => tied_go batchLaw hG small h a c true
    all_goals exact tied_pass not_false h
  · simp only [moving]
    cases a : t.d.reqs[b]? with
    | none => exact tied_pure h _
    | some r => exact tied_ite (fun c => tied_begin batchLaw hG h a p c.1 c.2) fun _ => tied_pure h _
  · exact tied_living h b fun z a c => tied_ite (fun _ => tied_pure h _) fun new =>
      tied_ite (fun e => tied_enter batchLaw hG h a c new e.2) fun _ => tied_go batchLaw hG small h a c true
  · exact tied_living h b fun z a c => tied_ite (fun _ => tied_go batchLaw hG small h a c true) fun _ =>
      tied_ite (fun _ => tied_go batchLaw hG small h a c false) fun _ => tied_pure h _

/-- Whole runs agree on each test that reads the result, the signed messages, the given signatures and the world. -/
theorem runs_agree (hG : G.Sound) (small : G.f ≤ 255) {α : Type} (B : Prog (W.Q ⊕ Move Δ) (Two W.R fun _ => Shown Δ) α) (e : E)
    (φ : α → List Bytes → List (Bytes × Sig) → E → ℝ≥0∞) :
    (mean (lawWith g (B.serve (steps pk.1.2 (circuits W Γ Δ C cap pk s)) (⟨[], fun _ => false, fun _ => none⟩,
      State.start (Held.empty _, fun _ => none, fun _ => none))) e) fun r => φ r.1.1 r.1.2.2.signed r.1.2.2.given r.2) =
    mean (lawWith g ((B.serve (steps pk.1.2 (simulator W Γ Δ)) (⟨[], fun _ => false, fun _ => none⟩, fun _ => none)).serve
      (parties W Γ Δ C cap pk s) (State.start (Held.empty _))) e) fun r => φ r.1.1.1 r.1.2.signed r.1.2.given r.2 := by
  let t₀ : Late Δ := ⟨⟨[], fun _ => false, fun _ => none⟩, fun _ => none, State.start (Held.empty _), fun _ => none, fun _ => none⟩
  have key := mean_kernel (under g (steps pk.1.2 (circuits W Γ Δ C cap pk s))) (under g (steps pk.1.2 (served W Γ Δ C cap pk s)))
    (fun u : Late Δ × E => u.1.hid.map fun v => ((u.1.d, u.1.store v), u.2)) (fun u => ((u.1.d, u.1.os, u.1.st), u.2))
    (fun u => Inv pk.1.2 u.1) (fun x F F' hF u hu => by
      simp only [under, mean_map] at hF ⊢
      exact tied_steps hG small hu x _ _ (fun a t e h => hF a (t, e) h) u.2)
    (fun r => φ r.1 r.2.1.2.signed r.2.1.2.given r.2.2) (fun r => φ r.1 r.2.1.2.2.signed r.2.1.2.2.given r.2.2)
    (fun a u _ => by rw [mean_map]; exact mean_const _ (φ a u.1.st.signed u.1.st.given u.2)) B (t₀, e) ⟨rfl, nofun, nofun, nofun⟩
  rw [mean_map] at key
  rw [serve_serve_pair, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve]
  refine ((mean_pure' _ _).symm.trans key).trans ?_
  have abs := lawWith_abs (h := under g fun x (u : (Desk Δ × (ℕ → Option Opened)) × State Γ.N (Held Δ.rule)) =>
      (fun r => (r.1.1, r.1.2, r.2)) <$> (steps pk.1.2 (simulator W Γ Δ) x u.1).serve (parties W Γ Δ C cap pk s) u.2)
    (fun u => ((u.1.1.1, u.1.1.2, u.1.2), u.2)) (h' := under g (steps pk.1.2 (served W Γ Δ C cap pk s)))
    (fun x ⟨⟨⟨d, os⟩, st⟩, e⟩ => ext_mean fun ψ => by
      simp only [under, mean_map, steps_serve, mean_lawWith_map]; rfl)
    B (((t₀.d, t₀.os), t₀.st), e)
  rw [← abs, mean_map]
end ExactSeeds.Proof.Batch

namespace ExactSeeds.Proof
open Common ExactSeeds.Batch Batch
theorem spoil : Spoil := spoil_of batchLaw
theorem simulated : Simulated := fun W Γ G Δ C cap strong B valid hG slots f => by
  have small : G.f ≤ 255 := by have := valid.online; have := valid.small; omega
  simp only [World.Pr, Env.pr_eq_mean, game, Protocol.game, toIdeal, ← slots, mean_lawWith_seq, serve_map, mean_lawWith_map]
  refine congrArg _ (congrArg _ (funext fun e => congrArg _ (funext fun a => congrArg _ (funext fun s => ?_))))
  exact runs_agree (pk := (a.1, image a.1.2 s.1)) hG small (B _) s.2 fun r signed given e => mean (lawWith W.env.answer
    (accepts W.hash 55 (.of a.1 (image a.1.2 s.1)) r.1 r.2) e) fun y => mean (lawWith W.env.answer
      (pure (y.1 ∧ if strong then (r.1, r.2) ∉ given else r.1 ∉ signed)) y.2) fun r => ind r.1
/-- The bound for the protocol over the ideal preparation passes to the game with batches in rounds. -/
theorem batchUnforgeable_of (h : Protocol.Unforgeable) : Batch.Unforgeable :=
  fun H e Γ G Δ C Q L B valid hG slots f hC hδ => by
    simp only [simulated _ Γ G Δ C Q _ B valid hG slots f]
    exact h H e Γ Δ.rule C Q L _ valid hC hδ
end ExactSeeds.Proof
