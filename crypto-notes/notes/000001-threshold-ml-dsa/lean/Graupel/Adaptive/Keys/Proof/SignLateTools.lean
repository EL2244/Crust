import Graupel.Adaptive.Whole.Proof.SignFix
import Graupel.Proof.IdealKeygen.Draws
open Common.Hop
/-! # Hosts at a fixed table that take a change, against hosts that read a drawn table -/
noncomputable section
namespace Graupel.Adaptive.After.Strings
open Classical Function Common Graupel.Proof
open Common (Game Layer Nothing)
open Graupel.Proof.Sign.Boxed (down bare_on)
open Graupel.Tamper (Named Only passing lastL fixed_lost play_abs mm mb bm)
open Graupel.IdealKeygen (hostD drawOn)
open Graupel.Falls.Signer (mean_swap avg_push val_le_mean mean_le_val)
open Common.Hop.Key (avg_mono)
open scoped ENNReal
variable {I Q α I' Q' α' D Z σ τ β γ W : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

section
variable (o : Q → Bool) (no : (x : Q) → R x)
/-- The answers of h, where the change draws a value and puts it in the state. -/
def lateP (h : (x : Q) → σ → PMF (R x × σ)) (μ : D → σ → PMF β) (put : D → β → σ → σ) :
    (x : Q ⊕ D) → Option Bool × σ → PMF (Named R D x × Option Bool × σ)
  | .inl x, s => if s.1.isSome ∨ o x then (h x s.2).map fun r => (r.1, s.1, r.2) else .pure (no x, s)
  | .inr d, s => if s.1.isSome then .pure ((), s) else (μ d s.2).map fun b => ((), some true, put d b s.2)
/-- The verdict, which is lost with no change. -/
def finP (fin : α → σ → ℝ≥0∞) (a : α) (s : Option Bool × σ) : ℝ≥0∞ := if s.1 = some true then fin a s.2 else 0
theorem fixed_drawOn (g : (z : Z) → V z) (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool)
    (μ : D → σ → PMF β) (put) (A) : fixed g (play ((fun y => (y.1, none, y.2)) <$> f) (hostD h o no μ put) (lastL l) A) true =
    avg (fixed g f) fun y => val (lateP o no (fun x s => fixed g (h x s)) μ put) (finP fun a s => fixed g (l a s) true) (A y.1) (none, y.2) := by
  rw [Lock.fixed_play, fixed_map, avg_push]
  refine congrArg _ (funext fun y => Lock.val_congr (fun x s => ?_) (fun a s => ?_) ..)
  · rcases x with x | d <;> simp only [hostD, lateP] <;> split_ifs <;> first | rfl | exact fixed_map ..
  · obtain ⟨_ | _ | _, s⟩ := s
    · exact PMF.pure_apply_of_ne _ _ nofun
    · exact fixed_lost ..
    · exact congrArg (fixed g · true) (id_map _)
variable {μ : D → σ → PMF β} {put : D → β → σ → σ} {μ' : D → τ → PMF β} {put' : D → β → τ → τ} {fin : α → σ → ℝ≥0∞}
  {fin' : α → τ → ℝ≥0∞}
/-- A host with its secrets in the state, against a host that reads them from a fitted table, where both take a change. -/
theorem late_le_mean (w : PMF W) {h : (x : Q) → σ → PMF (R x × σ)} {h' : W → (x : Q) → τ → PMF (R x × τ)} (π : σ → τ) (fit : σ → W → W)
    (last : ∀ a s, fin a s ≤ fin' a (π s))
    (step : ∀ x s (F : R x × σ → ℝ≥0∞) (F' : W → R x × τ → ℝ≥0∞), (∀ r s', F (r, s') ≤ avg w fun K => F' (fit s' K) (r, π s')) →
      avg (h x s) F ≤ avg w fun K => avg (h' (fit s K) x (π s)) (F' (fit s K)))
    (moved : ∀ d s, μ' d (π s) = μ d s ∧ ∀ b, π (put d b s) = put' d b (π s) ∧ fit (put d b s) = fit s) (p s) :
    val (lateP o no h μ put) (finP fin) p (none, s) ≤ avg w fun K => val (lateP o no (h' (fit s K)) μ' put') (finP fin') p (none, π s) := by
  refine val_le_mean w (h := lateP o no h μ put) (h' := fun K => lateP o no (h' K) μ' put') (fin := finP fin) (fin' := finP fin')
    (fun s : Option Bool × σ => (s.1, π s.2)) (fun s => fit s.2) (fun a s => ?_) ?_ p (none, s)
  · unfold finP; split_ifs; exacts [last .., le_rfl]
  rintro (x | d) ⟨b, s⟩ F F' u <;> simp only [lateP] <;> split_ifs
  · simp only [avg_push]
    exact step x s (fun r => F (r.1, b, r.2)) (fun K r => F' K (r.1, b, r.2)) fun r s' => u r (b, s')
  · simpa only [avg_pure] using u _ (b, s)
  · simpa only [avg_pure] using u _ (b, s)
  · simp only [avg_push, (moved d s).1]
    rw [mean_swap]
    refine avg_mono _ fun c => (u _ (some true, put d c s)).trans_eq ?_
    simp only [((moved d s).2 c).1, ((moved d s).2 c).2]
/-- A host that reads a fitted table, against a host with no table, where both take a change. Each call costs δ. -/
theorem mean_le_late (w : PMF W) {h : W → (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    (Rel : σ → τ → γ → Prop) (fit : σ → τ → γ → W → W) (δ : ℝ≥0∞) (one : ∀ a s, fin a s ≤ 1) (last : ∀ a s t d, Rel s t d → fin a s ≤ fin' a t)
    (step : ∀ x s t d (F : W → R x × σ → ℝ≥0∞) (F' : R x × τ → ℝ≥0∞), Rel s t d → (∀ U r, F U r ≤ 1) →
      (∀ r s' t' d', Rel s' t' d' → avg w (fun U => F (fit s' t' d' U) (r, s')) ≤ F' (r, t')) →
      avg w (fun U => avg (h (fit s t d U) x s) (F (fit s t d U))) ≤ avg (h' x t) F' + δ)
    (moved : ∀ c s t d, Rel s t d → μ' c t = μ c s ∧ ∀ b, Rel (put c b s) (put' c b t) d ∧ fit (put c b s) (put' c b t) d = fit s t d)
    (p) (n : ℕ) (s t d) (few : Law.Calls (fun _ => true) p n) (r : Rel s t d) :
    avg w (fun U => val (lateP o no (h (fit s t d U)) μ put) (finP fin) p (none, s)) ≤
      val (lateP o no h' μ' put') (finP fin') p (none, t) + n * δ := by
  refine mean_le_val w (h := fun U => lateP o no (h U) μ put) (h' := lateP o no h' μ' put') (fin := finP fin) (fin' := finP fin')
    (fun (s : Option Bool × σ) (t : Option Bool × τ) d => s.1 = t.1 ∧ Rel s.2 t.2 d) (fun s t => fit s.2 t.2) δ
    (fun a s => ?_) (fun a s t d r => ?_) ?_ p n (none, s) (none, t) d few ⟨rfl, r⟩
  · unfold finP; split_ifs; exacts [one .., zero_le]
  · unfold finP; rw [← r.1]; split_ifs; exacts [last _ _ _ _ r.2, le_rfl]
  rintro (x | c) ⟨b, s⟩ ⟨_, t⟩ d F F' ⟨rfl, r⟩ top u <;> simp only [lateP] <;> split_ifs
  · simp only [avg_push]
    exact step x s t d (fun K r => F K (r.1, b, r.2)) (fun r => F' (r.1, b, r.2)) r (fun _ _ => top ..)
      fun y s' t' d' r' => u y (b, s') (b, t') d' ⟨rfl, r'⟩
  · simpa only [avg_pure] using le_add_right (u _ (b, s) (b, t) d ⟨rfl, r⟩)
  · simpa only [avg_pure] using le_add_right (u _ (b, s) (b, t) d ⟨rfl, r⟩)
  · simp only [avg_push, (moved c s t d r).1]
    rw [mean_swap]
    refine le_add_right (avg_mono _ fun y => le_of_eq_of_le ?_ (u _ (some true, put c y s) (some true, put' c y t) d
      ⟨rfl, ((moved c s t d r).2 y).1⟩))
    simp only [((moved c s t d r).2 y).2]
end

/-! ## A layer with no oracle of its own that passes the change on -/
variable {h₁ : (x : Q') → τ → Prog Z V (R' x × τ)} {o' : Q' → Bool} {no' : (x : Q') → R' x} {μ : D → τ → PMF β} {put : D → β → τ → τ}
theorem serve_down (p : Prog (Q' ⊕ Empty) (Two R' Nothing) γ) (b : Option Bool) (h : b.isSome ∨ Only o' p) (t : τ) :
    (p.via Tamper.widen).serve (down (hostD h₁ o' no' μ put)) (b, t) = (fun r => (r.1, b, r.2)) <$> p.serve (down h₁) t := by
  induction p generalizing t with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun c => ih c (h.imp_right (· c)) t)
  | ask y k ih =>
    rcases y with x | z
    swap; · exact z.elim
    have e : hostD h₁ o' no' μ put (.inl x) (b, t) = (fun r => (r.1, b, r.2)) <$> h₁ x t := if_pos (h.imp_right (·.1))
    refine (congrArg (· >>= _) e).trans ((bm ..).trans (Eq.trans ?_ (mb ..).symm))
    exact bind_congr fun r => ih _ (h.imp_right (·.2 _)) _
theorem bare_pass {ν : (z : Z) → PMF (V z)} (e : (z : Empty) → PMF (Nothing z)) (first : I' → Prog (Q' ⊕ Empty) (Two R' Nothing) (I × σ))
    (host : (x : Q) → σ → Prog (Q' ⊕ Empty) (Two R' Nothing) (R x × σ)) (last : α → σ → Prog (Q' ⊕ Empty) (Two R' Nothing) α')
    (f₁ : Prog Z V (I' × τ)) (l₁ : α' → τ → Prog Z V Bool) {o : Q → Bool} {no lost} (start : ∀ i, Only o' (first i))
    (only : ∀ x s, o x → Only o' (host x s)) (A) : (drawOn ν f₁ h₁ l₁ o' no' μ put).chance
      ((passing ⟨σ, Empty, Nothing, e, first, host, last⟩ o no lost id fun _ s => pure s).run A) =
    (drawOn ν (f₁ >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> (first y.1).serve (down h₁) y.2)
      (fun x s => (fun r => (r.1.1, r.1.2, r.2)) <$> (host x s.1).serve (down h₁) s.2)
      (fun a s => (last a s.1).serve (down h₁) s.2 >>= fun r => l₁ r.1 r.2) o no (fun d s => μ d s.2)
      fun d b s => (s.1, put d b s.2)).chance A := by
  let L := passing (⟨σ, Empty, Nothing, e, first, host, last⟩ : Layer I R α I' R' α') o no lost (id : D → D) fun _ s => pure s
  refine (bare_on e L.first L.host L.last _ _ _ A).trans ?_
  rw [drawOn, chance_on, chance_on]
  refine congrArg (fun p => (lazy ν p _ true).toReal) (play_abs
    (fun s : Option Bool × σ × τ => ((s.1.map fun _ => true, s.2.1), s.1, s.2.2)) ?_ (fun x s => ?_) (fun a s => ?_) A)
  · refine (bm ..).trans (Eq.trans (bind_congr fun y => ?_) ((mm ..).trans (mb ..)).symm)
    refine (congrArg _ ((Common.serve_map ..).trans (congrArg _ (serve_down _ none (.inr (start _)) _)))).trans ?_
    refine ((mm ..).trans (mm ..)).trans (Eq.symm ?_); exact mm ..
  · obtain ⟨b, s, t⟩ := s
    rcases x with x | d
    · by_cases h : b.isSome ∨ o x
      · have e : L.host (.inl x) (b.map fun _ => true, s) = (fun r => (r.1, b.map fun _ => true, r.2)) <$> (host x s).via Tamper.widen :=
          if_pos (by simpa using h)
        refine (congrArg (fun u => _ <$> Prog.serve _ u _) e).trans ((congrArg _ ((Common.serve_map ..).trans
          (congrArg _ (serve_down _ b (h.imp_right (only x s)) t)))).trans (Eq.trans ?_ (congrArg _ (if_pos h).symm)))
        refine ((mm ..).trans (mm ..)).trans (Eq.symm ((mm ..).trans ?_)); exact mm ..
      · have e : L.host (.inl x) (b.map fun _ => true, s) = pure (no x, b.map fun _ => true, s) := if_neg (by simpa using h)
        refine (congrArg (fun u => _ <$> Prog.serve _ u _) e).trans (Eq.symm ?_)
        exact congrArg (_ <$> ·) (if_neg h)
    · cases b <;> rfl
  · obtain ⟨_ | b, s, t⟩ := s
    · rfl
    refine (congrArg (· >>= _) ((Common.serve_map ..).trans (congrArg _ (serve_down _ (some b) (.inl rfl) _)))).trans ?_
    refine Eq.trans ?_ (mb ..).symm
    exact (congrArg (· >>= _) (mm ..)).trans (bm ..)
end Graupel.Adaptive.After.Strings
