import MoulinUnaided.Proof.Active.KeysJoint
import MoulinUnaided.Proof.Active.KeysDrawn
import MoulinUnaided.Proof.Active.WrittenFigure
/-! # The claims for tools that read the public keys -/
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
noncomputable section
namespace MoulinUnaided.KeysFirst
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Active (plan Plain Hashes card_octets scheme_le large_faults game_asks)
open OneKey (Tools Stream tiny AtCaps collision_eq)
open EngineWire (Limits naming compileParts)
open EngineWire.Join
open JoinedWhole (translate_calls)
open IdealSigner (Oracle)
open scoped ENNReal

/-- An adversary that draws first wins as often as the mean of its parts. -/
theorem mixed_le {O I Q α β : Type} {RO : O → Type} {R : Q → Type} (E : Env O RO) (Γ : Game I R α) (d : PMF β) {p : β → Prog O RO Prop}
    {B : β → I → Prog Q R α} {c : ℝ} (hc : 0 ≤ c) (h : ∀ w, E.Pr (p w) ≤ Γ.chance (B w) + c) :
    E.Pr (sample d >>= p) ≤ (Γ.chance fun x => sample d >>= fun w => B w x) + c := by
  have same : (sample d >>= fun w => Γ.play (B w)).Same (Γ.play fun x => sample d >>= fun w => B w x) := by
    simp only [Game.play, Hop.play, serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc]
    exact Prog.Same.sample_comm d _ _
  rw [Hop.plays.2, ← same.lazy_eq, Env.Pr, law_sample, ← ENNReal.toReal_ofReal hc]
  refine toReal_le_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top ?_
  refine (mean_mono (g' := fun w => lazy Γ.ν (Γ.play (B w)) (fun _ => none) true + .ofReal c) _ fun w _ => ?_).trans_eq ?_
  · rw [← Env.ofReal_pr, ← ENNReal.ofReal_toReal (PMF.apply_ne_top (lazy Γ.ν (Γ.play (B w)) fun _ => none) true), ← Hop.plays.2,
      ← ENNReal.ofReal_add (by rw [Hop.plays.2]; exact ENNReal.toReal_nonneg) hc]
    exact ENNReal.ofReal_le_ofReal (h w)
  · rw [mean_add, mean_const]; rfl
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {L : Limits} {n : ℕ} {K₀ X X' : Type} {κ : Capsule K₀} {σ : Slots}
attribute [local irreducible] Prog.Same layout handed redrawn Engine.crs in
theorem net_le (hG : Gives) (hT : Translates) (ok : Z.Ok C) (B) : let ν := naming L (Z.setup C R)
    (Engine.Shared.game ν (rules n) (after Q Z C R)).chance B ≤
      Engine.Shared.trapdoorTerms ν (rules n) (drawn Q Z C R) B + Engine.soundnessError n + Engine.factor n *
        (Engine.Shared.hidingTerms ν (rules n) (drawn Q Z C R) B + MoulinUnaided.forgery Q C (translate Q (Z := Z) (C := C) (R := R)
          ((Engine.Shared.simulator (F := (rest Q Z C R).face) ν (rules n)).run B))) := by
  have e := drawn_same (Q := Q) (R := R) hG ok
  have := JoinedReal.sharedDrawn _ (draw Q Z C R) (rules n) (naming L _) B (setup_ok ok) (EngineWire.names _ L (setup_ok ok))
    (rules_ok n) (draw_right hG ok)
  refine ((JoinedReal.shared_eq (after Q Z C R) _ e ..).symm.trans_le this).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right
    ((ideal_eq (after Q Z C R) _ e _).trans_le (hT Q Z C R _ ok)) _) (Real.exp_pos _).le) _
attribute [local irreducible] Active.game in
theorem extending : Extends := by
  intro Q Z C R T L n K₀ X X' κ σ _ party tag F₀ F₁ Ψ A h
  unfold forgery chance real Active.forgery Active.chance Crossed.chance Crossed.real
  simp only [h]
  refine congrArg _ (congrArg (sample drawAll >>= ·) (funext fun w => congrArg (Prog.via · _) (funext fun y => ?_)))
  rcases y with (_ | _ | _ | _) | ⟨⟨_, _⟩, _, _, _⟩ <;> rfl
section
variable [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] {T : Publics κ σ → Tools (Z.setup C R)} {party : Fin σ.U → Fin Z.n} {tag : Publics κ σ → X → X'}
  {F₀ : K₀ → Half κ σ (KeyChain.Context (plans T).all κ σ X') → Octets 32} {Ψ : Storing T} {A : ∀ e, Active.Player Q (T e) L n κ σ X (Forgery τ)}
  {x₀ : (plans T).all.H}
theorem clash_le : collision (.random Oracle.law) (fun x => pure (x.1, Active.flat (T x.1) x.2))
    (toTwo (P := plans T) tag party F₀ (fun e => Active.flat (T e)) (games A) x₀) ≤ collisions party tag F₀ A x₀ := by
  rw [collisions, collision_eq, collision_eq, toHash, Functor.map_map]
  refine Env.pr_mono_map _ _ fun ⟨⟨e, x⟩, e', x'⟩ _ h => ?_
  dsimp only at h ⊢
  obtain ⟨rfl, h'⟩ := Prod.mk.inj h.2
  have ex := Active.clash (T := T e) (x := x) (x' := x') (fun c => h.1 (by rw [c])) h'
  rw [dif_pos ex]
  exact ⟨fun c => ex.choose_spec.2.2.1 (Prod.mk.inj c).2, Prod.ext rfl ex.choose_spec.2.2.2⟩
theorem total_mono {s m q} {x y : ℝ} (h : x ≤ y) : total party tag F₀ Ψ A x₀ s m q x ≤ total party tag F₀ Ψ A x₀ s m q y := by
  have : Engine.factor n * x ≤ Engine.factor n * y := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  simp only [total, mul_add]; linarith
end
attribute [local irreducible] Active.game collisions Crossed.terms Crossed.faults compileParts plainlyAt judgedAt toTwo Env.Pr joint in
theorem toScheme (hK : Claim) (hS : Apart.SameCalls) (hR : Readers) (hF : EngineWire.Forgets) (hW : Apart.Realizes) (hB : Active.OnBoard)
    (hE : EngineWire.Apart.Compiles) (hG : Gives) (hT : Translates) : ToScheme := by
  intro Q Z C R L n K₀ X X' κ σ _ _ _ T party tag F₀ Ψ A x₀ k s m w p d b ok inj tg
  have a := hK _ _ _ _ _ _ _ _ κ σ (plans T) tag party F₀ Ψ.prf (fun e => Active.flat (T e)) (games A) (.random Oracle.law) inj tg x₀
  have c := clash_le (party := party) (tag := tag) (F₀ := F₀) (A := A) (x₀ := x₀)
  have e := mixed_le (.random Oracle.law) (Engine.Shared.game (naming L (Z.setup C R)) (rules n) (after Q Z C R)) (drawAll (κ := κ) (σ := σ))
    (c := EngineWire.guesses (T x₀.1).engine m (w + p) + 1 / 2 ^ 149 + (s + 256 * m) / 2 ^ 256) (by unfold EngineWire.guesses; positivity)
    fun v : Drawn κ σ => Active.Drawn.ideal_le (party := party) (F₀ := fun k y => F₀ k (carry (P := plans T) tag v.keys y)) (v := v) hS hR hF hW hB hE (b v.keys) ok
  have h := net_le (L := L) (n := n) hG hT ok (mixed party tag F₀ A)
  have sum {r P c c' k₁ k₂ N Y g u t : ℝ} (a : r ≤ P + c + k₁ + k₂) (c₁ : c ≤ c') (e : P ≤ N + (g + u + t)) (h : N ≤ Y) :
    r ≤ Y + g + u + t + c' + (k₁ + k₂) := by linarith
  exact sum a c e h
attribute [local irreducible] Active.game Law.Calls compileParts plainlyAt joint in
theorem counted (hS : Apart.SameCalls) (hM : EngineWire.Apart.SameMoves) (hJ : Counts) (hK : Crossed.Solvers) (hU : InUse.Counted)
    (hW : Written.Counted) : Counted := by
  intro Q Z C R L n K₀ X X' κ σ _ _ _ T party tag F₀ Ψ A x₀ k s m w p d b
  have c (v : Drawn κ σ) := Active.Drawn.compiled (party := party) (F₀ := fun k y => F₀ k (carry (P := plans T) tag v.keys y)) (v := v) hS (b v.keys) hM
  have draw {o} {k} {i} (h : ∀ v : Drawn κ σ, Law.Calls o (compileParts L (plainlyAt party (T := T v.keys)
      (fun k y => F₀ k (carry (P := plans T) tag v.keys y)) (A v.keys) v) i) k) : Law.Calls o (mixed party tag F₀ A i) k := by
    show Law.Calls o (.draw _ _) k
    unfold Law.Calls
    exact fun v _ => h v
  have a := (hJ _ _ _ _ _ _ _ _ κ σ (plans T) tag party F₀ Ψ.prf (fun e => Active.flat (T e)) (games A) (.random Oracle.law)).1 _ _ _ fun e => game_asks (b e)
  have g := hK _ _ _ _ _ _ _ (plans T).all κ σ party F₀ Ψ.prf (fun x => Active.flat (T x.1) x.2) _ (.random Oracle.law) _ _ _ a
  exact ⟨fun i => translate_calls (t := false) (fun _ _ _ => rfl) (fun i => draw fun v => (c v i).1) i,
    fun i => translate_calls (c := (!Move.isOracle ·)) (t := true) (fun _ _ _ => rfl) (fun i => draw fun v => (c v i).2) i, g, (g.clash _).map,
    fun t u => hU _ _ _ _ _ _ _ (plans T).all κ σ party F₀ Ψ.prf _ _ (.random Oracle.law) t _ _ u a.oracles a.streams,
    fun W G enc => hW _ _ _ _ _ _ _ (plans T).all κ σ party F₀ Ψ.prf _ _ (.random Oracle.law) W G enc _ _ _ a⟩
attribute [local irreducible] reduce forgery total Law.Calls Sends MoulinUnaided.forgery reduction in
theorem secure (hS : ToScheme) (hN : Counted) (hC : MoulinUnaided.Secure) : Secure := by
  intro Q Z C R L n K₀ X X' κ σ _ _ _ T party tag F₀ Ψ A x₀ k s m w p d₀ b α ok inj tg hQ hα le
  obtain ⟨c, c', -⟩ := hN Q Z C R L n K₀ X X' κ σ T party tag F₀ Ψ A x₀ k s m w p d₀ b
  obtain ⟨h₁, h₂⟩ := scheme_le (C := C) hC _ c c' hQ hα le
  have e := hS Q Z C R L n K₀ X X' κ σ T party tag F₀ Ψ A x₀ k s m w p d₀ b ok inj tg
  exact ⟨e.trans (total_mono h₁), e.trans (total_mono h₂)⟩
attribute [local irreducible] reduce forgery Law.Calls Sends reduction collisions keyTerms mixed in
set_option exponentiation.threshold 600 in
theorem figure_keys (hS : ToScheme) (hN : Counted) (hC : MoulinUnaided.Secure) (hs : JoinedReal.Small) :
    Each fun Q Z C _ L n _ _ _ _ _ _ _ _ _ party tag F₀ Ψ A x₀ k _ m w p _ => ∀ x : ℝ, Z.Ok C → Injective party → (∀ e, Injective (tag e)) →
      AtCaps Q Z L n k m w p → keyTerms party tag F₀ Ψ A ≤ x + 1 / 2 ^ 79 → let D := reduction Q C (reduce party tag F₀ A)
      let rest := x + lattices party tag F₀ A + collisions party tag F₀ A x₀ + 1 / 2 ^ 68
      forgery party tag F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toLattices Q.signer D + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) ∧
      forgery party tag F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toForgery Q.signer D + 1 / 2 ^ 300) ^ (0.9978 : ℝ) := by
  intro Q Z C R L n K₀ X X' κ σ _ _ _ T party tag F₀ Ψ A x₀ k s m w p d₀ b x ok inj tg ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _⟩ kt
  have hs' := (b x₀.1).caps.1
  obtain ⟨c, c', -⟩ := hN Q Z C R L n K₀ X X' κ σ T party tag F₀ Ψ A x₀ k s m w p d₀ b
  have h := scheme_le (C := C) (α := 4096) hC _ c c' h1 ⟨h4, by show 8 * Q.batches ≤ _; omega, by norm_num, by norm_num⟩ (by omega)
  have v₀ := hS Q Z C R L n K₀ X X' κ σ T party tag F₀ Ψ A x₀ k s m w p d₀ b ok inj tg
  have sm : ((s : ℝ) + 256 * m) / 2 ^ 256 ≤ 1 / 2 ^ 170 := by
    have a : (s : ℝ) ≤ 2 ^ 72 := by exact_mod_cast hs'
    have b : (m : ℝ) ≤ 2 ^ 72 := by exact_mod_cast h8
    exact (div_le_div_of_nonneg_right (add_le_add a (mul_le_mul_of_nonneg_left b (by norm_num))) (by positivity)).trans (by norm_num)
  generalize hM : 5 * s + 2 * m = M at h
  have M' : (M : ℝ) ≤ 2 ^ 75 := by exact_mod_cast (by omega : M ≤ 2 ^ 75)
  have k' : (k : ℝ) ≤ 2 ^ 180 := by exact_mod_cast h7
  have e0 : (0 : ℝ) ≤ hashed k M - 1 := by
    unfold hashed; have : (0 : ℝ) ≤ k + 462 * M + 64 * (96 * M) := by positivity
    linarith
  have e1 : hashed k M ≤ 2 ^ 181 := by unfold hashed; linarith
  have e3 : 0 ≤ Q.checks ∧ Q.checks ≤ (2 + 3 * 2 ^ 22 + 2 * 2 ^ 55 + 2 ^ 60) / (Moulin.P : ℝ) ^ 3 := by
    have a : (Q.resharings : ℝ) ≤ 2 ^ 22 := by exact_mod_cast h2
    have b : (Q.batches : ℝ) ≤ 2 ^ 55 := by exact_mod_cast h3
    have c : (Q.attempts : ℝ) ≤ 2 ^ 60 := by exact_mod_cast h4
    rw [Caps.checks, h1]; exact ⟨by positivity, div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)⟩
  have e4 : hashed k M * (hashed k M - 1) / 2 / 2 ^ 512 ≤ 2 ^ 181 * 2 ^ 181 / 2 / 2 ^ 512 := by gcongr; linarith
  have x0 : 0 ≤ Q.extra k M := add_nonneg (by have : 0 ≤ hashed k M := by linarith
                                              positivity) e3.1
  have x1 : Q.extra k M + 1 / 2 ^ 78 ≤ 1 / 2 ^ 71 := (add_le_add_left (add_le_add e4 e3.2) _).trans (by norm_num [Moulin.P])
  obtain ⟨s1, s2, -⟩ := hs _ (T x₀.1).engine L n m (w + p) _ h6 h5 (card_octets 32) h8 h9 x1
  have f1 : 1 ≤ Engine.factor n := Real.one_le_exp (by positivity)
  have one : MoulinUnaided.forgery Q C (reduce party tag F₀ A) - Q.extra k M ≤ 1 := (sub_le_self _ x0).trans (Env.pr_le_one ..)
  have fin {Y W : ℝ} (y0 : 0 ≤ Y + 1 / 2 ^ 4000) (hW : Y + 1 / 2 ^ 4000 ≤ W)
      (hY : MoulinUnaided.forgery Q C (reduce party tag F₀ A) ≤ IdealSigner.bound Q.resharings Q.attempts 4096 Y + Q.extra k M) :
      forgery party tag F₀ Ψ A ≤ x + lattices party tag F₀ A + collisions party tag F₀ A x₀ + 1 / 2 ^ 68 + 1.03 * W ^ (0.9978 : ℝ) := by
    have u := IdealSigner.bound_figure h2 h4 one y0 hW (by linarith)
    have w0 : 0 ≤ W ^ (0.9978 : ℝ) := Real.rpow_nonneg (y0.trans hW) _
    have v := v₀.trans (total_mono (y := 1.02 * W ^ (0.9978 : ℝ) + (Q.extra k M + 1 / 2 ^ 137)) (by linarith))
    have z : Engine.factor n * (1.02 * W ^ (0.9978 : ℝ)) ≤ 1.03 * W ^ (0.9978 : ℝ) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right s2 (by norm_num)).trans (by norm_num)) w0
    have g : Engine.factor n * (1 / 2 ^ 137) + (1 / 2 ^ 170 + 1 / 2 ^ 79) ≤ Engine.factor n * (1 / 2 ^ 78) := by
      have : (1 : ℝ) / 2 ^ 170 + 1 / 2 ^ 79 ≤ 1 * (1 / 2 ^ 78 - 1 / 2 ^ 137) := by norm_num
      nlinarith [mul_le_mul_of_nonneg_right f1 (show (0 : ℝ) ≤ 1 / 2 ^ 78 - 1 / 2 ^ 137 by norm_num)]
    simp only [total, lattices, mul_add, mul_sub] at v s1 ⊢
    linarith
  have t0 : 0 ≤ IdealSigner.toForgery Q.signer (reduction Q C (reduce party tag F₀ A)) := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have t1 : hashed k M / 2 ^ 512 + 1 / 2 ^ 4000 ≤ 1 / 2 ^ 300 :=
    (add_le_add (div_le_div_of_nonneg_right e1 (by positivity)) tiny).trans (by norm_num)
  have t2 : 0 ≤ hashed k M / 2 ^ 512 := div_nonneg (by linarith) (by positivity)
  exact ⟨fin (IdealSigner.positive _ _) le_rfl h.1, fin (add_nonneg (add_nonneg t0 t2) (by positivity)) ((add_assoc ..).trans_le (add_le_add_right t1 _)) h.2⟩
attribute [local irreducible] reduce forgery reduction collisions lattices Crossed.terms Crossed.faults Active.game Written.clash Written.Random joint
  Written.toTasks in
theorem figure (hS : ToScheme) (hN : Counted) (hC : MoulinUnaided.Secure) (hs : JoinedReal.Small) (hP : Written.Priced) (hR : Written.Rises)
    (hF : Crossed.Numbers) (hJ : Counts) (hT : Tasks) : Figure := by
  intro Q Z C R L n K₀ Dg κ σ _ _ _ T hash number t₀ party G Ψ A k s m w p d x₀ y₀ ε ε' φ tag F₀ E V h N b ok inj good num caps hf hγ e0 e1 rnd D tasks Holds ν
  have j := hJ _ _ _ _ _ _ _ _ κ σ (plans T) tag party F₀ Ψ.prf (fun e => Active.flat (T e)) (games A) E
  have pr := hP _ _ _ _ _ _ (plans T).all φ κ σ party G Ψ.prf h V E y₀
    ⟨fun t => num t.2, fun _ _ a b => Prod.ext (Prod.mk.inj a).1 (Prod.ext (Prod.mk.inj a).2 b), inj, good⟩
    (j.2.2 fun e => hR Q Z C R (T e) L n K₀ _ κ σ party (fun _ _ => 0) ⟨Ψ.prf, Ψ.agrees e⟩ (A e) k s m w p d (b e)) ε ε' rnd
  have tk : Written.clash φ party G Ψ.prf h V E y₀ ≤ tasks := (hT _ _ _ _ Stream _ _ _ κ σ (plans T) hash Prod.fst number _ t₀ party G).2 Ψ.prf h (games A) E y₀ |>.1
  have fig (x) := figure_keys hS hN hC hs Q Z C R L n K₀ _ _ κ σ T party tag F₀ Ψ A x₀ k s m w p d b x ok inj
    (fun _ ⟨_, _⟩ ⟨_, _⟩ q => by cases q; rfl) caps
  refine ⟨(hs _ (T x₀.1).engine L n m (w + p) 0 caps.2.2.2.2.2.1 caps.2.2.2.2.1 (card_octets 32) caps.2.2.2.2.2.2.2.1 caps.2.2.2.2.2.2.2.2.1
    (by positivity)).2.2, fun hn a => fig _ ?_, fun t laid ht u a => fig _ ?_⟩
  · have kf := (hF _ κ σ _ hγ).2 hn hf le_rfl
    have := mul_le_mul_of_nonneg_right (show (σ.n : ℝ) ≤ 2 ^ 38 by exact_mod_cast hn) (show 0 ≤ ε + 3 * ε' by positivity)
    have small : (1 : ℝ) / 2 ^ 134 ≤ 1 / 2 ^ 79 := by norm_num
    have := pr.1 a
    unfold keyTerms; linarith
  · have hU : σ.U ≤ 2 ^ 29 := by
      simpa using (Fintype.card_le_of_injective party inj).trans (show Fintype.card (Fin Z.n) ≤ 2 ^ 29 by simpa using caps.2.2.2.2.2.2.2.2.2.2)
    have := large_faults hU laid ht hf
    have := pr.2 t _ _ (j.2.1 t u) laid hγ a
    unfold keyTerms; linarith
end MoulinUnaided.KeysFirst
