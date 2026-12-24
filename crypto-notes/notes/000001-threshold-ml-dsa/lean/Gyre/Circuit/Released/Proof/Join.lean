import Gyre.Circuit.Released.Proof.Pair
/-! # With one key, the game against the reduction's run -/
noncomputable section
namespace Gyre.Circuit.Released
open Common hiding law
open Classical Gyre.Circuit.Reduce
open Gyre.Online (Closed law_ret law_draw law_bind' law_map)
open LowerBounds.Exact (law)
open scoped ENNReal
variable {α σ ρ D Sh En Q : Type} {len : ℕ} {R : Q → Type}
attribute [local irreducible] Circ.run List.ofFn

section Late
variable {G : Runs len ρ} [Fintype D] [Nonempty D] (Φ : Tp len × D ≃ Tp len × D) {rd : D → ρ → ρ}
  (hΦ : ∀ τ δ, G (Φ (τ, δ)).1 = ((G τ).1, (G τ).2.map (rd δ))) (sign : Call → ρ → Bytes → σ → PMF (List (List Fq) × σ))
include hΦ
theorem mix_each (p : Prog Call (fun _ => List Fq) α) (φ : α × St len σ → ℝ≥0∞) {w : St len σ → ℝ≥0∞} (hw : Blind G w) :
    ∑' s, w s * avg (lawWith (fun x => step G (late rd (sign x)) x) p s) φ =
      ∑' s, w s * avg (lawWith (fun x => step G (sign x) x) p s) φ := by
  induction p generalizing w with
  | ret a => rfl
  | draw κ k ih =>
    simp only [lawWith, avg_bind, ← ENNReal.tsum_mul_left, mul_left_comm (w _)]
    rw [ENNReal.tsum_comm, ENNReal.tsum_comm (f := fun s b => κ b * (w s * avg (lawWith (fun x => step G (sign x) x) (k b) s) φ))]
    refine tsum_congr fun b => ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ih b hw]
  | ask x k ih =>
    have key (h : St len σ → PMF (List Fq × St len σ)) (h' : Call → St len σ → PMF (List Fq × St len σ)) :
        ∑' s, w s * avg ((h s).bind fun r => lawWith h' (k r.1) r.2) φ =
        ∑' o, ∑' s', (∑' s, w s * h s (o, s')) * avg (lawWith h' (k o) s') φ := by
      simp only [avg_bind, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right, mul_assoc]
      rw [ENNReal.tsum_comm, ENNReal.tsum_prod']
    simp only [lawWith]
    rw [key, key]
    refine tsum_congr fun o => ?_
    simp only [mix_step Φ hΦ hw]
    exact ih o (hw.step x o)
/-- The hidden values may be drawn at the message, also if the answer reads the call. -/
theorem late_each (p : Prog Call (fun _ => List Fq) α) (φ : α × St len σ → ℝ≥0∞) (t : σ) :
    mean (lawWith (fun x => step G (late rd (sign x)) x) p ([], t)) φ = mean (lawWith (fun x => step G (sign x) x) p ([], t)) φ := by
  have hw : Blind G fun s : St len σ => if s = ([], t) then 1 else 0 := fun j π _ s => by
    have e : act j π (([], t) : St len σ) = ([], t) := by simp [act]
    have : act j π s = ([], t) ↔ s = ([], t) := by
      conv_lhs => rw [← e]
      exact (actEquiv j π).injective.eq_iff
    simp only [this]
  have h := mix_each Φ hΦ sign p φ hw
  rw [tsum_eq_single ([], t) fun s hs => by simp [hs], tsum_eq_single ([], t) fun s hs => by simp [hs]] at h
  simpa [avg, mean] using h
end Late

variable (prep : Tp len → Circ Fq (Option ρ)) {early : ρ → Bytes → Prog Q R (List (List Fq))} {last : ℕ → Prog Q R (List Fq)}
  {g : (x : Q) → List En → Closed (R x × List En)} {att : ρ → Bytes → PMF (Sh × Option Sig)} {first : ρ → Sh → List (List Fq)}
  {tail : Sh → Option (List Fq)} {K : Book Sh En}
  (hE : ∀ r m es, law ((early r m).serve g es) = (att r m).map fun y => (first r y.1, es ++ [K.new m y.1 y.2]))
  (hL : ∀ j es, law ((last j).serve g es) =
    .pure ((es[j]?.bind fun e => tail (K.shown e)).getD [], (es[j]?).elim es fun e => es.set j (K.mark e)))
include hE hL
theorem relay_serve (x : Call) (as : List (Attempt len)) (ix : List ℕ) (es : List En) :
    law ((relay prep early last x (as, ix)).serve g es) =
      (parted (runs prep) att first tail K x (as, ix, es)).map fun r => ((r.1, r.2.1, r.2.2.1), r.2.2.2) := by
  unfold relay parted
  dsimp only
  split_ifs with h
  · rw [Law.map_eq, Law.serve_bind, law_bind', hL, PMF.pure_bind, PMF.pure_map]; exact law_ret _
  cases x with
  | start =>
    simp only [step, PMF.map_comp]
    exact (law_draw _ _).trans (congrArg _ (funext fun τ => law_ret _))
  | step i =>
    simp only [step, PMF.pure_map, respond]
    rcases as[i]? with _ | ⟨τ, n⟩ | (_ | ⟨o, rest⟩) | _ <;> exact law_ret _
  | message i m =>
    rw [respond_message]
    simp only [step]
    cases readyAt (runs prep) as i with
    | none => simp only [Option.elim, PMF.pure_map]; exact law_ret _
    | some r =>
      simp only [Option.elim, PMF.map_comp, Law.map_eq, Law.bind_assoc]
      rw [Law.serve_bind, law_bind', hE, PMF.bind_map]
      exact congrArg _ (funext fun y => law_ret _)
  | disclose i =>
    simp only [step, PMF.pure_map, respond]
    rcases as[i]? with _ | ⟨τ, n⟩ | _ | _ <;> exact law_ret _
theorem relay_run (p : Prog Call (fun _ => List Fq) α) (as : List (Attempt len)) (ix : List ℕ) (es : List En) :
    law ((p.serve (relay prep early last) (as, ix)).serve g es) =
      (lawWith (parted (runs prep) att first tail K) p (as, ix, es)).map fun r => ((r.1, r.2.1, r.2.2.1), r.2.2.2) := by
  induction p generalizing as ix es with
  | ret a => simp only [lawWith, PMF.pure_map]; exact law_ret _
  | draw κ k ih => exact (law_draw _ _).trans ((congrArg _ (funext fun b => ih b as ix es)).trans (PMF.map_bind _ _ _).symm)
  | ask x k ih =>
    rw [Prog.serve, Law.serve_bind, law_bind', relay_serve prep hE hL, PMF.bind_map, lawWith, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2.1 r.2.2.1 r.2.2.2)
/-- The game's host, for a completion `sg` that gives openings and a signature. -/
def signing (prep : Tp len → Circ Fq (Option ρ)) (sg : ρ → Bytes → List (List Fq) × Option Sig) (x : Call) :
    St len Log → Closed (List Fq × St len Log) :=
  respond prep (fun r m log => pure ((sg r m).1, (place x, m, (sg r m).2) :: log)) x
theorem keyed_le [Fintype D] [Nonempty D] (Φ : Tp len × D ≃ Tp len × D) {rd : D → ρ → ρ}
    (hΦ : ∀ τ δ, runs prep (Φ (τ, δ)).1 = ((runs prep τ).1, (runs prep τ).2.map (rd δ)))
    {sg : ρ → Bytes → List (List Fq) × Option Sig}
    (hs : ∀ r m, (unif D).map (fun δ => sg (rd δ r) m) = (att r m).map fun y => (first r y.1 ++ (tail y.1).toList, y.2))
    (v : Bytes × Sig → ℝ≥0∞) (p : Prog Call (fun _ => List Fq) (Bytes × Sig)) :
    mean (law (p.serve (signing prep sg) ([], []))) (fun z => v z.1 * ind (¬ Given z.2.1 z.2.2 z.1.1 z.1.2)) ≤
      mean (law ((Prod.fst <$> p.serve (relay prep early last) ([], [])).serve g []))
        fun z => v z.1 * ind (¬ ∃ e ∈ z.2, K.out e ∧ K.pair e = (z.1.1, some z.1.2)) := by
  rw [Law.map_eq, Law.serve_bind, law_bind', relay_run prep hE hL, law_serve, mean_bind, mean_map]
  simp only [signing, respond_law]
  rw [← late_each Φ hΦ]
  have e : (fun x => step (runs prep) (late rd fun r m (log : Log) =>
      law (pure ((sg r m).1, (place x, m, (sg r m).2) :: log) : Closed _)) x) = whole (runs prep) att first tail := by
    funext x
    refine congrArg (step (runs prep) · x) (funext fun r => funext fun m => funext fun log => ?_)
    have := congrArg (PMF.map fun z : List (List Fq) × Option Sig => (z.1, (place x, m, z.2) :: log)) (hs r m)
    rw [PMF.map_comp, PMF.map_comp] at this
    exact (congrArg _ (funext fun δ => law_ret _)).trans this
  rw [e]
  refine beside_run _ _ _ (fun o s s' h => ?_) p rel_empty
  refine le_trans ?_ ((congrArg (mean · _) (law_ret _)).trans (mean_pure _ _)).ge
  refine mul_le_mul_right (ind_mono fun hn ⟨y, hy, ho, hp⟩ => hn ?_) _
  obtain ⟨i, h1, h2⟩ := h.given y hy ho
  exact ⟨i, by rwa [hp] at h1, h2⟩
omit hE hL in
theorem calls_relay {o : Q → Bool} (h1 : ∀ r m, (early r m).Calls o 1) (h2 : ∀ j, (last j).Calls o 0) (x : Call) (s) :
    (relay prep early last x s).Calls o (x matches .message ..).toNat := by
  obtain ⟨as, ix⟩ := s
  unfold relay
  split_ifs
  · exact calls_mono (calls_bind (n := 0) (h2 _) fun _ => trivial) (Nat.zero_le _)
  cases x with
  | start => exact fun _ => trivial
  | step i => trivial
  | message i m =>
    rw [respond_message]
    cases readyAt (runs prep) as i with
    | none => trivial
    | some r => exact calls_bind (n := 0) (calls_bind (n := 0) (h1 r m) fun _ => trivial) fun _ => trivial
  | disclose i => trivial
end Gyre.Circuit.Released
