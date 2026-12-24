import Common.Hops.Proof.On
import MoulinHelped.Proof.LinkGuessAll
import MoulinHelped.Proof.RealYSplitBox
open Common.Hop
noncomputable section
namespace MoulinHelped.ByteMove
open Classical Function Shared.Games Common MoulinHelped
open Common (Layer Game Nothing)
open Common.Hop (raise val)
open scoped ENNReal
variable {G : Setup}

theorem mean_unif {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ≥0∞) : avg (unif A) f = (Fintype.card A : ℝ≥0∞)⁻¹ * ∑ a, f a := by
  simp only [avg, PMF.uniformOfFintype_apply, tsum_fintype, Finset.mul_sum]
theorem sum_two (S : Type) [Fintype S] (F : S → S → ℝ≥0∞) : ∑ y : Fin 2 → S, F (y 0) (y 1) = ∑ a, ∑ b, F a b := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (piFinTwoEquiv fun _ => S) _ _ fun y => rfl
theorem agree_small {K K' : Bytes} (hne : K ≠ K') :
    avg (unif (Fin 2 → Stream)) (fun y => indB (Agree K K' (y 0) (y 1))) ≤ .ofReal (1 / 2 ^ 256) := by
  have inner (a : Stream) : ∑ b : Stream, indB (Agree K K' a b) ≤ Fintype.card Stream * .ofReal (1 / 2 ^ 256) := by
    have g := Linking.Guess.guess (a.read 0 32)
    rw [mean_unif] at g
    have hn : (Fintype.card Stream : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hn' : (Fintype.card Stream : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have e : ∑ b : Stream, indB (Agree K K' a b) = ∑ b : Stream, indB (decide (a.read 0 32 = b.read 0 32)) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [Agree, hne]
    rw [e]
    calc _ = (Fintype.card Stream : ℝ≥0∞) * ((Fintype.card Stream : ℝ≥0∞)⁻¹ * ∑ b : Stream, indB (decide (a.read 0 32 = b.read 0 32))) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hn hn', one_mul]
      _ ≤ _ := by gcongr
  rw [mean_unif, sum_two Stream fun a b => indB (Agree K K' a b), Fintype.card_fun, Fintype.card_fin]
  have hn : (Fintype.card Stream : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hn' : (Fintype.card Stream : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc _ ≤ ((Fintype.card Stream ^ 2 : ℕ) : ℝ≥0∞)⁻¹ * ∑ _a : Stream, (Fintype.card Stream : ℝ≥0∞) * .ofReal (1 / 2 ^ 256) :=
        by gcongr with a; exact inner a
    _ = (((Fintype.card Stream : ℝ≥0∞) ^ 2)⁻¹ * (Fintype.card Stream : ℝ≥0∞) ^ 2) * .ofReal (1 / 2 ^ 256) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_pow]; ring
    _ = _ := by rw [ENNReal.inv_mul_cancel (pow_ne_zero 2 hn) (ENNReal.pow_ne_top hn'), one_mul]

abbrev boxNewGame : Game Unit BoxReply Bool := Redraw.game Stream true 1 (1 / 2 ^ 512)

theorem bind_true_le {β : Type} {p : PMF β} {f : β → PMF Bool} {c : ℝ≥0∞} (h : ∀ b, f b true ≤ c) : (p.bind f) true ≤ c := by
  rw [PMF.bind_apply]
  calc _ ≤ ∑' b, p b * c := ENNReal.tsum_le_tsum fun b => by gcongr; exact h b
    _ = c := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
theorem bind_true_avg {β : Type} (p : PMF β) (f : β → PMF Bool) : (p.bind f) true = avg p fun b => f b true := by
  rw [PMF.bind_apply]; rfl
theorem pure_ret {Q β : Type} {R : Q → Type} (x : β) : (pure x : Prog Q R β) = Prog.ret x := rfl
theorem map_ret {Q β γ : Type} {R : Q → Type} (f : β → γ) (x : β) : f <$> (Prog.ret x : Prog Q R β) = Prog.ret (f x) := rfl
theorem bind_ret {Q β γ : Type} {R : Q → Type} (x : β) (f : β → Prog Q R γ) : Prog.bind (Prog.ret x) f = f x := rfl
theorem right_lower_ret {Z Z₀ β : Type} {V : Z → Type} {V₀ : Z₀ → Type} (x : β) :
    right (V₀ := V₀) (lower (Prog.ret x : Prog Z V β)) = Prog.ret x := rfl
theorem write_a {T : Fun → Option Stream} {a b : Fun} (h : a ≠ b) (y : Fin [a, b].length → Stream) :
    Redraw.write T [a, b] y a = some (y 0) := by
  simp [Redraw.write, Function.update_of_ne h]
theorem write_b {T : Fun → Option Stream} {a b : Fun} (y : Fin [a, b].length → Stream) :
    Redraw.write T [a, b] y b = some (y 1) := by
  simp [Redraw.write]
theorem inner_eq (K K' : Bytes) (a b : Fun) (s : ℕ × (Fun → Option Stream)) (va vb : Stream) (ha : s.2 a = some va)
    (hb : s.2 b = some vb) (T : Tab (Two (fun _ : Bytes => Dig) boxNewGame.V)) :
    lazy (laws (fun _ => unif Dig) boxNewGame.ν) (raise (Prog.serve (Layer.inner boxNewGame fun _ => Dig)
      (Prog.ask (Sum.inl (Redraw.Call.ask a)) fun v => Prog.ask (Sum.inl (Redraw.Call.ask b)) fun v' =>
        pure (Agree K K' v v') : Bp Bool) s >>= fun r => right (boxNewGame.last r.1 r.2))) T true ≤ indB (Agree K K' va vb) := by
  simp only [Prog.serve, Layer.inner, boxNewGame, Redraw.game, Hop.box, Game.on, pure_ret, map_ret, right_lower_ret,
    bind_ret, ha, hb, Option.elim_some]
  show (PMF.pure (Agree K K' va vb && _)) true ≤ _
  cases Agree K K' va vb
  · simp [indB]
  · exact (PMF.coe_le_one _ _).trans (by simp [indB])
theorem fin_le (k : Kit G) (a : Bool) (s : ((bot k).comp boxNewGame).σ × Tab ((bot k).comp boxNewGame).V) :
    Game.fin ((bot k).comp boxNewGame) a s ≤ .ofReal (1 / 2 ^ 256) := by
  obtain ⟨⟨s1, s2⟩, T⟩ := s
  cases a
  · simp only [Game.fin, Layer.comp, bot, Bool.false_eq_true, if_false]
    exact (le_of_eq (PMF.pure_apply_of_ne false true (by simp))).trans zero_le
  · simp only [Game.fin, Layer.comp, bot, if_true]
    unfold botEnd
    rcases hK : keysOf s1.1 with _ | ⟨K, K'⟩
    · exact (le_of_eq (PMF.pure_apply_of_ne false true (by simp))).trans zero_le
    · have hne : K ≠ K' := by simpa using List.find?_some hK
      simp only [Layer.inner, Prog.serve]
      by_cases hc : s2.1 < 1 ∧ ∀ x, ((setLaw K K').map fun z => x ∈ z.1) True ≤ .ofReal (1 / 2 ^ 512)
      · have e : boxNewGame.host (Redraw.Call.set (setLaw K K')) s2 = lower (.draw (setLaw K K') fun z =>
            .draw (unif (Fin z.1.length → Stream)) fun y => .ret (some z, s2.1 + 1, Redraw.write s2.2 z.1 y)) :=
          congrArg lower (if_pos hc)
        rw [e]
        show ((setLaw K K').bind fun z => (unif (Fin z.1.length → Stream)).bind fun y =>
          lazy (laws (fun _ => unif Dig) boxNewGame.ν) (raise (Prog.serve (Layer.inner boxNewGame fun _ => Dig)
            (Prog.ask (Sum.inl (Redraw.Call.ask (ptOf K z.2))) fun v => Prog.ask (Sum.inl (Redraw.Call.ask (ptOf K' z.2)))
              fun v' => pure (Agree K K' v v') : Bp Bool) (s2.1 + 1, Redraw.write s2.2 z.1 y) >>= fun r =>
                right (boxNewGame.last r.1 r.2))) T) true ≤ _
        rw [setLaw, PMF.bind_map]
        refine bind_true_le fun u => ?_
        rw [Function.comp_apply, bind_true_avg]
        have hab : ptOf K (List.ofFn u) ≠ ptOf K' (List.ofFn u) := by simp [ptOf, hne]
        refine (avg_le_avg fun y _ => ?_).trans (agree_small hne)
        exact inner_eq K K' (ptOf K (List.ofFn u)) (ptOf K' (List.ofFn u)) _ (y 0) (y 1) (write_a hab y) (write_b y) T
      · have e : boxNewGame.host (Redraw.Call.set (setLaw K K')) s2 = lower (.ret (none, s2)) :=
          congrArg lower (if_neg hc)
        rw [e]
        exact (le_of_eq (PMF.pure_apply_of_ne false true (by simp))).trans zero_le

theorem avg_const_here {β : Type} (p : PMF β) (c : ℝ≥0∞) : avg p (fun _ => c) = c := by
  unfold avg; rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
theorem boxNew : BoxNew := by
  intro G k C
  have v := tools.valued _ _ _ _ ((bot k).comp boxNewGame) C
  rw [chance_comp] at v
  have hval : ∀ p s, val (Game.law ((bot k).comp boxNewGame)) (Game.fin ((bot k).comp boxNewGame)) p s ≤
      .ofReal (1 / 2 ^ 256) := fun p s => (avg_le_avg fun r _ => fin_le k r.1 r.2).trans (le_of_eq (avg_const_here _ _))
  have hle : ENNReal.ofReal (boxNewGame.chance ((bot k).run C)) ≤ ENNReal.ofReal (1 / 2 ^ 256) := by
    rw [v]; exact (avg_le_avg fun y _ => hval _ _).trans (le_of_eq (avg_const_here _ _))
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle
end MoulinHelped.ByteMove
