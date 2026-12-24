import Fips204.Proof.Derived.Hop
import Common.Hops.Back
/-! # From Game 1 back to Game 0

The two uses of Hide run the other way under the premise Gains.Back. The steps that count no call of the forger hold for the
chance to lose as well, so they hold both ways. -/
noncomputable section
namespace Fips204.Derived.Hops
open Common Common.Hop Function Classical
open scoped ENNReal
set_option exponentiation.threshold 512
variable {Q Z Tok : Type} {A : Q → Type} {V : Z → Type} {N : ℕ}

theorem odd_add (ν : (z : Z) → PMF (V z)) (p : Prog Z V Bool) : odd id ν p + odd not ν p = 1 := by
  have := mean_ind_add_not (lazy ν p fun _ => none) (· = true)
  simpa [odd] using this
theorem mean_odd_add {σ : Type} (ω : PMF σ) (ν : (z : Z) → PMF (V z)) (p : σ → Prog Z V Bool) :
    (mean ω fun s => odd id ν (p s)) + (mean ω fun s => odd not ν (p s)) = 1 := by
  rw [← mean_add]; simp only [odd_add, mean_const]
theorem flip_le {a a' c c' e : ℝ≥0∞} (h : a + a' = 1) (h' : c + c' = 1) (le : a' ≤ c' + e) : c ≤ a + e := by
  have ne : c' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (h' ▸ le_add_self)
  refine (ENNReal.add_le_add_iff_right ne).1 ?_
  calc c + c' = a + a' := h'.trans h.symm
    _ ≤ a + (c' + e) := by gcongr
    _ = a + e + c' := by ring

variable (strong full : Bool) (G : Bytes → ℕ → Fin 256) (b : Bound)
theorem returns_play (o : Ops (Hide.Call Q Bytes) (Ask A) N Tok) (hask : ∀ y, o.ask y = call (Hide.Call.ask y))
    (h0 : Costs isAsk 0 0 o) (h1 : Costs isLook 1 0 o) {B : RealForger} {v : Gains}
    (hv : v.Back Sum.isLeft B) (hB : Sends Sum.isLeft B N) {μ : ℝ} (hμ : 0 ≤ μ) :
    Hide.Returns id (playN strong full G b o B) μ (v.hideX 1 (N + 2) μ) (v.hideE 1 (N + 2) μ) := by
  let L : Layer Key Reply (Bytes × Bytes) Unit (Ask A) Bool :=
    ⟨St, Empty, Nothing, fun e => e.elim, fun _ => (firstN full G b o).via lift, fun x s => (hostN b o x s).via lift,
      fun a s => (lastN strong G b o a s).via lift⟩
  have run : L.run B () = playN strong full G b o B :=
    (congrArg (aside _) (via_play lift _ _ _ B).symm).trans (aside_lift _ _)
  have prof : L.Profile Sum.isLeft isAsk id := by
    rintro (y | M) s hx
    · refine ⟨.ask (.inl (.ask y)) .ret, ?_, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
      show ((·, s) <$> o.ask y).via lift = _
      rw [hask]; rfl
    · cases hx
  have own : L.Own Sum.isLeft (onBelow isAsk) B (0 * (N + 2)) := by
    refine (owns _ _ _ _ _ _ _ _ L _ _ B N hB).1 (fun _ => True) 0 ⟨fun _ => spends_of_calls (calls_lift (h0.first full G b)), ?_,
      fun a s _ => (calls_lift (h0.last strong G b a s)).law⟩
    rintro (y | M) s hx -
    · exact absurd rfl hx
    · exact spends_of_calls (calls_lift (Prog.Calls.map ((h0.answer b s M).mono (by split <;> rfl))))
  have looks : Law.Calls isLook (L.run B ()) (N + 2) := by
    rw [run]
    exact ((h1.play strong full G b (fun y => hask y ▸ Prog.Calls.call_zero rfl 0) B).mono (by omega)).law
  have bounds := back.1 _ _ _ _ _ _ _ _ L _ _ _ B v _ prof ⟨(none, [])⟩ own hv
  have := back.2.2 Q Bytes A _ (L.run B) (v.under id (0 * (N + 2))) (N + 2) μ hμ
    (by convert bounds using 1; funext x; cases x <;> rfl) (by convert looks using 1; funext x; cases x <;> rfl)
  rw [run] at this
  simpa [Gains.under] using this

theorem Still.back (C : Still A V) {D : Prog (Hide.Call Q Bytes) (Ask A) Bool} {μ x e : ℝ} (hD : Hide.Returns id D μ x e)
    (hμ : 0 ≤ μ) (nodraw : ∀ w s p, NoDraw (C.read w s p)) (off : ∀ s p, ¬ C.hit s p → C.read true s p = C.read false s p)
    (hidden : ∀ P : Prog (Hide.Call Q Bytes) (Ask A) (Option Bytes), mean C.ω (fun s =>
      mean (lazy C.ν (P.via (C.answer false s)) fun _ => none) fun a => ind (∃ p ∈ a, C.hit s p)) ≤ .ofReal μ) :
    Near (mean C.ω fun s => odd id C.ν (D.via (C.answer false s))).toReal
      (mean C.ω fun s => odd id C.ν (D.via (C.answer true s))).toReal x e := by
  have := hD Z V C.host (fun a _ => pure (id a)) ⟨nodraw, fun _ _ => trivial, fun g s p h => by
    have h : PMF.pure (decide (C.hit s p)) = PMF.pure false := h
    have := congrArg (· false) h
    exact congrArg (fixed g) (off s p (by simpa [PMF.pure_apply] using this))⟩ (fun _ _ => rfl) fun P => by
      have e : (fun (o : Option Bytes) (s : C.host.σ) => o.elim (pure false) (C.host.hit s)) =
          fun o s => pure (decide (∃ p ∈ o, C.hit s p)) := by funext o s; cases o <;> simp
      rw [Hide.names, e, C.chance_eq]
      simpa using ENNReal.toReal_le_of_le_ofReal hμ (hidden P)
  rwa [C.chance_eq true D fun a _ => id a, C.chance_eq false D fun a _ => id a] at this

variable {b} {B : RealForger} {v : Gains} (hv : v.Back Sum.isLeft B) (hB : Sends Sum.isLeft B N)
include hv hB
theorem backKey : Near (oddM N strong full G b B id).toReal
    (odd id (fun _ => unif Long) (plainGame N strong full G b call B)).toReal
      (v.hideX 1 (N + 2) (1 / 2 ^ 256)) (v.hideE 1 (N + 2) (1 / 2 ^ 256)) := by
  have cost (m : Hide.Call MsgA Bytes → Bool) (c : ℕ) (h1 : ∀ x, m (.send x) = false) (h2 : ∀ y, (m (.look y)).toNat ≤ c) :
      Costs m c 0 (opsA N) :=
    ⟨fun y => .ite (.call_zero (h1 _) _) ((Prog.Calls.call _).mono (h2 y)),
      fun y h => by rw [show (opsA N).look y = _ from if_pos h]; exact .call_zero (h1 _) _,
      .call_zero (h1 _) _, fun _ _ _ => .map (.call_zero (h1 _) _), fun _ _ => .call_zero (h1 _) _⟩
  rw [trueA, ← falseA]
  refine hostA.back (returns_play strong full G b (opsA N) (fun _ => rfl) (cost _ 0 (fun _ => rfl) fun _ => le_rfl)
    (cost _ 1 (fun _ => rfl) fun _ => le_rfl) hv hB (by positivity)) (by positivity) (fun w s p => ?_)
    (fun s p h => readA_off true s h) hiddenA
  cases w
  · exact fun _ => trivial
  · show NoDraw ((preA s p).elim _ pure)
    cases preA s p
    exacts [fun _ => trivial, trivial]
theorem backName (hb : b.tries ≤ 13107) :
    ∃ x : ℝ≥0∞, x ≤ oddNew N strong full G b B id + ((N + 1) * N : ℕ) * .ofReal (1 / 2 ^ 512) ∧
      Near (odd id (fun _ => unif Long) (plainGame N strong full G b (fun _ => sample (unif Long)) B)).toReal x.toReal
        (v.hideX 1 (N + 2) ((N + 1) / 2 ^ 512)) (v.hideE 1 (N + 2) ((N + 1) / 2 ^ 512)) := by
  have cost (m : Hide.Call (Bytes ⊕ Place N) Bytes → Bool) (c : ℕ) (h1 : ∀ x, m (.send x) = false)
      (h2 : ∀ y, (m (.look y)).toNat ≤ c) : Costs m c 0 (opsB N) :=
    ⟨fun y => .ite (.call_zero (h1 _) _) ((Prog.Calls.call _).mono (h2 y)),
      fun y h => by rw [show (opsB N).look y = _ from if_pos h]; exact .call_zero (h1 _) _,
      fun _ => trivial, fun _ _ => trivial, fun _ _ => .call_zero (h1 _) _⟩
  refine ⟨_, flip_le (mean_odd_add ..) (mean_odd_add ..)
    ((new_eq strong full G b B not hb).trans_le (trueB strong full G b B not)), ?_⟩
  rw [← falseB strong full G b B id hb]
  refine (hostB N).back (returns_play strong full G b (opsB N) (fun _ => rfl) (cost _ 0 (fun _ => rfl) fun _ => le_rfl)
    (cost _ 1 (fun _ => rfl) fun _ => le_rfl) hv hB (by positivity)) (by positivity) (fun w s p => ?_)
    (fun s p h => readB_off true s h) hiddenB
  cases w
  · exact fun _ => trivial
  · show NoDraw ((preB s p).elim _ pure)
    cases preB s p
    exacts [fun _ => trivial, trivial]

/-- **The step back in root form.** -/
theorem hop_back (hb : b.tries ≤ 13107) (h0 : ∀ μ, 0 ≤ μ → 0 ≤ v.hideX 1 (N + 2) μ ∧ 0 ≤ v.hideE 1 (N + 2) μ) :
    Near (game1 strong full G b B) (game0 strong full G b B) (hopX v N) (hopE v N) := by
  rw [game0, game1, forge_plain strong full _ hB, forge_plain strong full _ hB, win_eq, win_eq]
  obtain ⟨x, h2, h3⟩ := backName strong full G hv hB hb
  have h1 : oddNew N strong full G b B id ≤ oddM N strong full G b B id + N * (N / 2 ^ 256) :=
    flip_le (mean_odd_add ..) (mean_odd_add ..) (stepRnd strong full G b B not)
  have h1 := h2.trans (add_le_add_left h1 _)
  have e : N * (N / 2 ^ 256 : ℝ≥0∞) + ((N + 1) * N : ℕ) * ENNReal.ofReal (1 / 2 ^ 512) =
      .ofReal (N ^ 2 / 2 ^ 256 + (N + 1) * N / 2 ^ 512) := by
    rw [← ENNReal.ofReal_toReal (a := _ + _) (by finiteness)]
    congr 1
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    rw [ENNReal.toReal_ofReal (by positivity)]
    push_cast; ring
  rw [add_assoc, e] at h1
  have m1 : oddM N strong full G b B id ≤ 1 := mean_le_one _ fun _ => odd_le_one ..
  have h1 := toReal_le_add (ne_top_of_le_ne_top ENNReal.one_ne_top m1) ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_ofReal (by positivity)] at h1
  have a := h0 (1 / 2 ^ 256) (by positivity)
  have c := h0 ((N + 1) / 2 ^ 512) (by positivity)
  have := chains.2.1 _ _ _ _ _ _ _ ENNReal.toReal_nonneg (add_nonneg ENNReal.toReal_nonneg a.2)
    (add_nonneg (show (0 : ℝ) ≤ N ^ 2 / 2 ^ 256 + (N + 1) * N / 2 ^ 512 by positivity) c.2) a.1
    (chains.2.2.1 _ _ _ _ _ _ _ (by linarith) le_rfl h3) (backKey (b := b) strong full G hv hB)
  exact chains.2.2.1 _ _ _ _ _ _ _ (by rw [hopE]; linarith) (by rw [hopX]; linarith) this

end Fips204.Derived.Hops
