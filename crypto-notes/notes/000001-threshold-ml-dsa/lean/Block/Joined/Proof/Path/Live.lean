import Block.Joined.Proof.Path.Plain
import Block.Joined.Proof.Path.Signs
import Block.Engine.Proof.Witness.CalmProg
import Block.Engine.Proof.Witness.CalmPlan
import Block.Engine.Witness.Game
/-! # On true values with all candidates 0 the programs give outputs -/
open MoulinBlock.Engine MoulinBlock.Engine.Witness
noncomputable section
namespace Block.Joined.Path
open Classical Finset Function MoulinUnaided.Box Block.Joined.Layout Block.Joined.Names
open Moulin.Engine (OnePolynomial)
variable {G : Moulin.Engine.Setup} (P : Placing) (φ : Lin →ₗ[Fp] Fp)

def next (V : View) (n : ℕ) : View := V.hear (V.order P n) ((V.order P n).map fun x => φ (V.told x))
def far : ℕ → ℕ → View → View | 0, _, V => V | f + 1, n, V => far f (n + 1) (next P φ V n)
def Upto (n : ℕ) (V : View) : Prop := ∀ x, V.Shows x → x.round V.k < n → V.sh x = φ (V.told x)
variable {P φ} {V : View} {n : ℕ}
theorem next_low (x) (hx : x.round V.k < n) : V.sh x = (next P φ V n).sh x :=
  (if_neg fun h => by have := (mem_order.1 h).2; omega).symm
theorem far_re : ∀ f n (V : View), ∃ s, far P φ f n V = V.re s ∧ ∀ x, x.round V.k < n → V.sh x = s x
  | 0, _, V => ⟨V.sh, rfl, fun _ _ => rfl⟩
  | f + 1, n, V => let ⟨s, e, h⟩ := far_re f (n + 1) (next P φ V n)
    ⟨s, e, fun x hx => (next_low x hx).trans (h x (Nat.lt_succ_of_lt hx))⟩
theorem upto_next (h : Upto φ n V) : Upto φ (n + 1) (next P φ V n) := fun x hx hn => by
  have hn : x.round V.k ≤ n := Nat.le_of_lt_succ hn
  have low := next_low (P := P) (φ := φ) (V := V) (n := n)
  have hx' := (shows_re low hn).2 hx
  refine .trans ?_ ((near_same (φ := φ) (φ' := φ) low rfl (fun _ => rfl) fun _ => rfl).told hx' hn fun _ _ => rfl)
  rcases hn.eq_or_lt with e | e
  · have m := mem_order (P := P).2 ⟨hx', e⟩
    have l := List.idxOf_lt_length_of_mem m
    show ite _ _ _ = _
    rw [if_pos m, List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map, List.getElem_idxOf]
  · exact (next_low x e).symm.trans (h x hx' e)
theorem upto_far : ∀ f n (V : View), Upto φ n V → Upto φ (n + f) (far P φ f n V)
  | 0, _, _, h => h
  | f + 1, n, V, h => by rw [far, add_comm f, ← add_assoc]; exact upto_far f _ _ (upto_next h)
theorem steps_live {val g y} (dst) (f : ℕ) : ∀ n (V : View) (h : Heard G), 4 ≤ n → (∀ x, onL val (P.form V.k x) = φ x) →
    (n = 4 → ∀ ρ ∈ dst, OnePolynomial ρ (fun l => (far P φ f n V).sh (.Y l)) y) → (n ≤ 10 → 10 < n + f → (far P φ f n V).Goods) →
    (n ≤ 5 → 5 < n + f → (far P φ f n V).Cubes) →
    (truly val g y (steps P dst f n V) h).1 ≠ none := by
  induction f with
  | zero => intro n V h _ _ _ _ _; rw [steps, truly]; exact Option.some_ne_none _
  | succ f ih =>
    intro n V h hn he hY hG hC
    have e : ((V.order P n).map (P.form V.k ∘ V.told)).map (fun f => f.on val + f.2) = (V.order P n).map fun x => φ (V.told x) := by
      rw [List.map_map]; exact List.map_congr_left fun x _ => by rw [comp_apply, comp_apply, ← onL_apply, he]
    obtain ⟨s, es, hs⟩ := far_re (P := P) (φ := φ) f (n + 1) (next P φ V n)
    rw [steps, truly]
    dsimp only
    rw [e, ← next, if_pos]
    · exact ih (n + 1) _ _ (by omega) he (fun h => by omega) (fun h1 h2 => hG (by omega) (by omega))
        fun h1 h2 => hC (by omega) (by omega)
    refine ⟨fun h4 ρ hρ => ?_, fun h10 => ?_, fun h5 => ?_⟩
    · have := hY h4 ρ hρ
      rw [far, es] at this
      rw [if_pos (by rw [h4, Option.mem_def.1 hρ]; rfl), funext fun l => hs (.Y l) (by show 4 < _; omega)]
      exact this
    · have gd := hG h10.le (by omega)
      rw [far, es] at gd
      have e (c) := hs (.good c) (by show 10 < _; omega)
      exact ⟨fun c hc => by simpa only [e] using gd.1 c hc, fun hk => by simpa only [View.goods, e] using gd.2 hk⟩
    · have gd := hC h5.le (by omega)
      rw [far, es] at gd
      have e (i) := hs (.cube i) (by show 5 < _; omega)
      exact fun hk i => by simpa only [e] using gd hk i

/-- The values of the names, if the cells hold `z`. -/
def cellsOf (P : Placing) (z : MoulinBlock.Engine.Spot → Fp) : States Unit := ⟨fun _ => z ∘ P.spot, fun _ => 0⟩
theorem live {z : MoulinBlock.Engine.Spot → Fp} {σ : Sign → Bool} (X : Crew G) (D : Scene G) (hD : Start D) {r} (hP : P.Ok (kindOf D.t))
    (e2 : D.L = P.layout (kindOf D.t) r D.t.to) (hv : X.val D = D.L.exact z)
    (hz : ∀ s, s.Uses (kindOf D.t) → z (P.spot (.sign s)) = Moulin.Proof.sign (σ s)) (hc : ∀ c i a, σ (.bit (.cand c) i a) = false)
    (h0 : kindOf D.t = .keygen → ∀ i, z (P.spot (.source i)) ≠ 0) : (X.ran D).1 ≠ none ∧
      ∀ s, s.Uses (kindOf D.t) → (P.view (kindOf D.t) r (X.shown D) (X.g0 D) (X.coins D).1.2).sq s = 1 := by
  have poly ρ := Calm.one_poly X hD (ρ := ρ)
  have hg : D.t.to.isSome = true → X.g0 D = X.g := fun h => if_pos h
  let V₀ := P.view (kindOf D.t) r (X.shown D) (X.g0 D) (X.coins D).1.2
  let φ := (cellsOf P z).φ (kindOf D.t) ()
  have he (f) : onL (X.val D) (P.form (kindOf D.t) f) = φ f := by
    rw [hv, e2]; exact form_ev P hP _ f
  have hq (s) (hs : s.Uses (kindOf D.t)) : V₀.sq s = 1 := by
    have := he (prod (.sign s))
    rw [φ_sign _ hs, φ_name _ (x := .sign s) hs, prod, Placing.form, lift_atom] at this
    show X.shown D _ _ = 1
    rw [Crew.shown, if_pos (by rw [e2]; exact ⟨s, hs, rfl⟩), ← sign_mul_sign (σ s), ← hz s hs]
    simp only [if_pos (show (Pr.sign s).Uses _ from ⟨hs, hs⟩), onL_one] at this
    exact this
  refine ⟨?_, hq⟩
  obtain ⟨sh, es, -⟩ := far_re (P := P) (φ := φ) ((kindOf D.t).last - 3) 4 V₀
  have all (x) (hx : (V₀.re sh).Shows x) : sh x = φ ((V₀.re sh).told x) := by
    have := upto_far (P := P) (φ := φ) ((kindOf D.t).last - 3) 4 V₀ fun x hx h => absurd (flight_le hx).1 (not_le.2 h)
    rw [es] at this
    exact this x hx (by
      have : x.round (kindOf D.t) ≤ (kindOf D.t).last := (flight_le hx).2
      show x.round (kindOf D.t) < _; omega)
  rw [Calm.ran_eq, program, e2, run_eq,
    if_pos (show V₀.Squares from fun s hs => by rw [hq s hs]; exact ⟨IsSquare.one, one_ne_zero⟩)]
  refine steps_live (φ := φ) _ _ 4 V₀ _ le_rfl he (fun _ ρ hρ => ?_) (fun _ _ => ?_) fun _ _ => ?_ <;> rw [es]
  · have ky : (kindOf D.t).Deals := by
      unfold kindOf
      cases e : D.t.kind <;> simp [Task.to, e, Kind.Deals] at hρ ⊢
    have h0 := hg (by rw [Option.mem_def.1 hρ]; rfl)
    have := poly ρ hρ
    rw [e2, ← h0, ← funext (told_Y (V := V₀.re sh) (g := X.g0 D) D.t r _ _ rfl rfl)] at this
    rw [← h0, funext fun l => (all (.Y l) ky).trans (he _).symm]
    exact this
  · have gd (c) (hc' : c.Uses (kindOf D.t)) : sh (.good c) = 1 := (all (.good c) hc').trans
      (Signs.good (Z := cellsOf P z) (V := V₀.re sh) ⟨fun m hm => all _ hm, hq, hz⟩ hc' (hc c))
    refine ⟨fun c hc => .inr (gd c hc), fun hk => ?_⟩
    rw [View.goods, List.filter_eq_self.2 fun c _ => decide_eq_true (gd (.key c) hk)]
    simp
  · exact cubes_of (Z := cellsOf P z) (V := V₀.re sh) (ω := ()) (fun m hm => all _ hm) all h0
theorem lives {t : Task G} (hP : P.Ok (kindOf t)) (r) : Lives t (P.layout (kindOf t) r t.to) :=
  ⟨fun _ => -1, 0, fun D g x hD e1 e2 hz => by
    subst e1
    let X : Crew G := ⟨fun j => ⟨x j, 0, 0, 0, 0, 0, 0, 0, 0⟩, fun _ _ => (0, 0, 1, 0), g⟩
    have c : (X.coins D).1.2 = 0 := by unfold Crew.coins; cases (D.t.old.sort (· ≤ ·)).head? <;> rfl
    have := (live (z := fun _ => -1) (σ := fun _ => false) X D hD hP e2 (congrArg D.L.exact hz) (fun _ _ => by simp [Moulin.Proof.sign]) (fun _ _ _ => rfl)
      fun _ _ => neg_ne_zero.2 one_ne_zero).1
    rwa [Crew.ran, c] at this⟩
end Block.Joined.Path
