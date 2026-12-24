import MoulinUnaided.Refused.Engine.Mono
import MoulinUnaided.Refused.OneKey.Statement
import MoulinUnaided.Proof.OneKey.Plan
import MoulinUnaided.Proof.OneKey.Top
import MoulinUnaided.Proof.OneKey.MadeTop
import MoulinUnaided.Proof.OneKey.Logs
import MoulinUnaided.Proof.OneKey.Board
import MoulinUnaided.Proof.OneKey.Made
import MoulinUnaided.OneKey.Main
import MoulinUnaided.Refused.Real.Proof
/-! # The last steps read only that the key was born -/
noncomputable section
open Common.Threshold.Refused.Proof (new_bearing protects_bearing bearingPlain)
section
namespace MoulinUnaided.OneKey
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Joined
def OnBoardBorn : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (T : Tools (Z.setup C R)) L n (A : Player Q T L n (Forgery τ))
  (E : Env (Ora (Z.setup C R)) (Ora.Ans _)), (board Q T L n).adv E C (logged ((board Q T L n).bearing.unanswered 4)).onBoard (simulator 2 (lifted A)) ≤
    E.Pr (EngineWire.wholeGame T.wider (rules n) L (Refused.after Q Z C R) (lower A))
end MoulinUnaided.OneKey
end

section
set_option maxRecDepth 8000
namespace MoulinUnaided.OneKey
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open IdealSigner (Oracle)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : EngineWire.Limits} {n : ℕ}
variable (A : Player Q T L n (Forgery τ))
theorem random_leBorn (hB : OnBoardBorn) {s} (hs : s ≤ 2 ^ 72) (B : Budget (τ := τ) _ T.suite (lifted A) s (2 ^ 180) 2) : Refused.random A ≤
    (Env.random Oracle.law).Pr (aside (fun _ => unif _) (EngineWire.wholeGame T.wider (rules n) L (Refused.after Q Z C R) (lower A))) +
      collision (.random Oracle.law) (fun y => pure (T.hash y)) (Refused.toHash' A) + 1 / 2 ^ 149 := by
  let E := Env.random Oracle.law
  let E' := tabled E (EngineWire.Handle (Z.setup C R) × Early (Z.setup C R)) ((Octets 32 × Engine.Dealt) × EngineWire.Pad)
  let D := openGame (board Q T L n) C (logged ((board Q T L n).bearing.unanswered 4)) (lifted A)
  let v₀ : T.suite.View := ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])
  have e : game ((board Q T L n).bearing.unanswered 4) A = (D.via (renamed Sum.inl fun y => (keyFor T y.1, T.suite.hashed y.2))).via mix := by
    rw [via_via]; exact congrArg D.via (funext fun y => by rcases y with (_ | _) | _ <;> rfl)
  have a : Refused.random A ≤ E'.Pr (aside (fun _ => unif T.suite.Stream) (D.via (through fun y => (keyFor T y.1, T.suite.hashed y.2)))) := by
    rw [Refused.random, e]; exact (mix_le E _).trans (renamed_le E Sum.inl_injective _ D)
  have b := digests_le (τ := τ) (Γ := T.suite) E' (keyFor T) keyFor_ends (open_stray (τ := τ) _ _ _ _ : D.Calls _ 0) v₀
  have c := core_le (τ := τ) E' (board Q T L n) C (logged ((board Q T L n).bearing.unanswered 4)) B
  have d := (hB Q Z C R T L n A E').trans_eq (pr_tabled E _)
  have g : guesses (τ := τ) T.suite s (2 ^ 180) 2 ≤ 1 / 2 ^ 149 := by
    have card (n : ℕ) : Fintype.card (Octets n) = 2 ^ (8 * n) := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_mul]; rfl
    exact figure τ rounds T.suite _ _ _ (card 32) (card 64) (card 64) le_rfl (Nat.le_of_ble_eq_true rfl) hs le_rfl
  have r : collision E' (fun v => pure (T.suite.digest v)) (toCollision (τ := τ) D v₀) ≤ collision E (fun y => pure (T.hash y)) (Refused.toHash' A) := by
    refine (running _ _ _ _ _ _ E' T.later.hash readView (toCollision (τ := τ) D v₀) readView_injective).trans ?_
    rw [collision_eq, collision_eq, Refused.toHash', Functor.map_map, Functor.map_map, pr_map_tabled]
    exact E.pr_mono_map _ fun p _ h => ⟨fun q => h.1 (Sum.inr.inj q), T.bytes.injective h.2⟩
  exact (a.trans (b.trans (add_le_add (c.trans (add_le_add d g)) r))).trans_eq (add_right_comm ..)
theorem total_monoBorn {m q} {x y : ℝ} (h : x ≤ y) : Refused.total A m q x ≤ Refused.total A m q y := by
  have : Engine.factor n * x ≤ Engine.factor n * y := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  simp only [Refused.total, mul_add]; linarith
theorem toSchemeBorn (hB : OnBoardBorn) (hA : Asking) (hS : JoinedWhole.Refused.ToScheme) : Refused.ToScheme := fun Q Z C R T L n A k s m w p b ok => by
  have a := random_leBorn A hB b.caps.1 (hA Q Z C R T L n A k s m w p b).2
  have c := hS Q Z C R T.engine T.wider L n (lower A) m (w + p) ok (hA Q Z C R T L n A k s m w p b).1
  have d : collision (.random Oracle.law) (fun y => pure (T.engine.hash y)) (EngineWire.toHash (Refused.after Q Z C R) (EngineWire.openParts (rules n) L
      (Refused.after Q Z C R) (EngineWire.drawingParts T.wider (lower A)))) ≤ collision (.random Oracle.law) (fun y => pure (T.hash y)) (Refused.toHash A) :=
    collision_map _ T.hash Sum.inl_injective _
  have sum {r P P₁ X c₁ c₁' c₂ g e : ℝ} (a : r ≤ P + c₂ + e) (c : P₁ ≤ X + (P₁ - P + c₁ + g)) (d : c₁ ≤ c₁') : r ≤ X + (c₁' + c₂) + g + e := by
    linarith
  exact sum a c d
theorem scheme_leBorn (hN : Counted) (hC : MoulinUnaided.Refused.Secure) {k s m w p α} (b : Bounded A k s m w p) (hQ : Q.names = 1)
    (hα : IdealSigner.Range Q.signer α) (le : k + 558 * (5 * s + 2 * m) ≤ 2 ^ 256) :
    MoulinUnaided.Refused.forgery Q C (reduce A) ≤ IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer (reduction Q C (reduce A))) +
      Q.extra k (5 * s + 2 * m) ∧ MoulinUnaided.Refused.forgery Q C (reduce A) ≤ IdealSigner.bound Q.resharings Q.attempts α
        (IdealSigner.toForgery Q.signer (reduction Q C (reduce A)) + hashed k (5 * s + 2 * m) / 2 ^ 512) + Q.extra k (5 * s + 2 * m) := by
  have c : (∀ i, Law.Calls Move.isOracle (reduce A i) k) ∧ Sends Move.isOracle (reduce A) (5 * s + 2 * m) := hN Q Z C R T L n A k s m w p b
  generalize reduce A = B at c ⊢
  exact hC Q C B α k _ ⟨hQ, hα, c.1, c.2, le⟩
theorem random_totalBorn (hS : Refused.ToScheme) {k s m w p x} (b : Bounded A k s m w p) (ok : Z.Ok C) (h : MoulinUnaided.Refused.forgery Q C (reduce A) ≤ x) :
    Refused.random A ≤ Refused.total A m (w + p) x := (hS Q Z C R T L n A k s m w p b ok).trans (total_monoBorn A h)
theorem secureBorn (hS : Refused.ToScheme) (hN : Counted) (hC : MoulinUnaided.Refused.Secure) : Refused.Secure := fun Q Z C R T L n A k s m w p b α ok hQ hα le => by
  obtain ⟨h₁, h₂⟩ := scheme_leBorn A hN hC b hQ hα le
  have e : Refused.forgery A = Refused.random A + Refused.prfTerm A := by unfold Refused.forgery chance Refused.random Refused.prfTerm prfMany; ring
  exact ⟨e.trans_le (add_le_add_left (random_totalBorn A hS b ok h₁) _), e.trans_le (add_le_add_left (random_totalBorn A hS b ok h₂) _)⟩
set_option exponentiation.threshold 600 in
theorem figure_ofBorn (hS : Refused.ToScheme) (hN : Counted) (hC : MoulinUnaided.Refused.Secure) (hs : JoinedReal.Small) : Refused.Figure :=
    fun Q Z C R T L n A k s m w p b ok ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ => by
  have hs' := b.caps.1
  have h := scheme_leBorn A (α := 4096) hN hC b h1 ⟨h4, by show 8 * Q.batches ≤ _; omega, by norm_num, by norm_num⟩ (by omega)
  generalize hM : 5 * s + 2 * m = M at h
  have M' : (M : ℝ) ≤ 2 ^ 75 := by exact_mod_cast (by omega : M ≤ 2 ^ 75)
  have k' : (k : ℝ) ≤ 2 ^ 180 := by exact_mod_cast h7
  have e0 : (0 : ℝ) ≤ hashed k M - 1 := by unfold hashed; have : (0 : ℝ) ≤ k + 462 * M + 64 * (96 * M) := by positivity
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
  have x1 : Q.extra k M + 1 / 2 ^ 137 ≤ 1 / 2 ^ 71 := (add_le_add_left (add_le_add e4 e3.2) _).trans (by norm_num [Moulin.P])
  have card : Fintype.card T.engine.Tag = 2 ^ 256 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show (256 : ℕ) ^ 32 = (2 ^ 8) ^ 32 from rfl, ← pow_mul]
  obtain ⟨s1, s2, s3⟩ := hs _ T.engine L n m (w + p) _ h6 h5 card h8 h9 x1
  have f0 : 0 ≤ Engine.factor n := (Real.exp_pos _).le
  have one : MoulinUnaided.Refused.forgery Q C (reduce A) - Q.extra k M ≤ 1 := (sub_le_self _ x0).trans (Env.pr_le_one ..)
  have fin {Y W : ℝ} (y0 : 0 ≤ Y + 1 / 2 ^ 4000) (hW : Y + 1 / 2 ^ 4000 ≤ W)
      (hY : MoulinUnaided.Refused.forgery Q C (reduce A) ≤ IdealSigner.bound Q.resharings Q.attempts 4096 Y + Q.extra k M) :
      Refused.random A ≤ Refused.lattices A + Refused.collisions A + 1.03 * W ^ (0.9978 : ℝ) + 1 / 2 ^ 68 := by
    have u := IdealSigner.bound_figure h2 h4 one y0 hW (by linarith)
    have w0 : 0 ≤ W ^ (0.9978 : ℝ) := Real.rpow_nonneg (y0.trans hW) _
    have v := random_totalBorn A hS b ok (x := 1.02 * W ^ (0.9978 : ℝ) + (Q.extra k M + 1 / 2 ^ 137)) (by linarith)
    have z : Engine.factor n * (1.02 * W ^ (0.9978 : ℝ)) ≤ 1.03 * W ^ (0.9978 : ℝ) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right s2 (by norm_num)).trans (by norm_num)) w0
    simp only [Refused.total, Refused.lattices, mul_add, mul_sub] at v s1 ⊢
    linarith
  have t0 : 0 ≤ IdealSigner.toForgery Q.signer (reduction Q C (reduce A)) := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have t1 : hashed k M / 2 ^ 512 + 1 / 2 ^ 4000 ≤ 1 / 2 ^ 300 :=
    (add_le_add (div_le_div_of_nonneg_right e1 (by positivity)) tiny).trans (by norm_num)
  have t2 : 0 ≤ hashed k M / 2 ^ 512 := div_nonneg (by linarith) (by positivity)
  exact ⟨s3, fin (IdealSigner.positive _ _) le_rfl h.1, fin (add_nonneg (add_nonneg t0 t2) (by positivity)) ((add_assoc ..).trans_le (add_le_add_right t1 _)) h.2⟩
end MoulinUnaided.OneKey
end

section
namespace MoulinUnaided.MadeKeys
open Common MoulinUnaided.OneKey
theorem secureBorn (hT : Refused.ToRandom) (hS : OneKey.Refused.ToScheme) (hN : OneKey.Counted) (hC : MoulinUnaided.Refused.Secure) : Refused.Secure := by
  intro Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w p α b ok hQ hα le
  obtain ⟨h₁, h₂⟩ := scheme_leBorn _ hN hC b hQ hα le
  have e := hT Q Z C R T L n K₀ X κ σ party F₀ Ψ A
  exact ⟨e.trans (add_le_add_left (random_totalBorn _ hS b ok h₁) _), e.trans (add_le_add_left (random_totalBorn _ hS b ok h₂) _)⟩
theorem figureBorn (hT : Refused.ToRandom) (hF : OneKey.Refused.Figure) : Refused.Figure := by
  intro Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w p b ok caps
  obtain ⟨-, h₁, h₂⟩ := hF Q Z C R T L n _ k s m w p b ok caps
  have e := hT Q Z C R T L n K₀ X κ σ party F₀ Ψ A
  have sum {f r t a c y z : ℝ} (e : f ≤ r + t) (h : r ≤ a + c + y + z) : f ≤ t + a + c + y + z := by linarith
  exact ⟨sum e h₁, sum e h₂⟩
end MoulinUnaided.MadeKeys
end

section
namespace MoulinUnaided.OneKey
open Common Common.Threshold Common.Channels Moulin Classical Function
open MoulinUnaided.Joined
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {T : Tools (Z.setup C R)} {L : EngineWire.Limits}
variable {b : Book Q T L n} {w : Log (scheme Q)} (h : Logs b w)
include h
theorem Logs.winsBorn (f : Forgery τ) (p : (board Q T L n).bearing.Protects b.1 (strictAt 4) f.origin ∧ (board Q T L n).bearing.New b.1 b.1.Answered true 4 f) :
    (model Q).bearing.Protects w (strictAt 4) f.origin ∧ (model Q).bearing.New w w.Answered true 4 f := by
  refine ⟨⟨by simpa only [Log.Born, Log.Party, h.both] using p.1.1, fun _ _ => trivial⟩,
    new_bearing.2 fun x l t => new_bearing.1 p.2 x (h.line l) ?_⟩
  · obtain ⟨r, t1, t2, t3, t4⟩ := t
    exact ⟨r, t1, h.enough ▸ h.answered ▸ t2, h.honest ▸ h.answered ▸ t3, fun e c c1 c2 =>
      ⟨(t4 e c (h.honest ▸ c1) (h.answered ▸ c2)).1, nofun⟩⟩
end MoulinUnaided.OneKey
end

section
set_option maxRecDepth 8000
namespace MoulinUnaided.OneKey
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Crs Tossed Top Face Rules)
open EngineWire (Limits Wider lines atop)
open JoinedWhole (Want isBase)
open IdealSigner (Oracle)
attribute [local irreducible] Prog.Same Prog.Below layout handed Engine.crs EngineWire.constants
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {T : Tools (Z.setup C R)} {L₀ : Limits} (s : Crs (Z.setup C R))
def realBorn (T : Tools (Z.setup C R)) (L₀ : Limits) (n : ℕ) (y : EngineWire.Move (rest Q Z C R).face T.engine ⊕ EngineWire.Small T.engine)
    (t : Under Q T) : Prog (Ora (Z.setup C R)) (Ora.Ans _) (EngineWire.Asking _ T.engine y × Under Q T) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (lines T.wider (rules n) L₀ s y t.1).serve (atop (Γ := T.engine) (Refused.after Q Z C R)) t.2
def loweredBorn (x : Move (opened Q T L₀ n).onBoard) (u : Book Q T L₀ n × Under Q T) :
    Prog (Ora (Z.setup C R)) (Ora.Ans _) (x.Reply × Book Q T L₀ n × Under Q T) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (lowering s x u.1).serve (realBorn s T L₀ n) u.2
theorem below_realBorn (x) (t : Under Q T) : (JoinedWhole.below Q T.engine x).serve (realBorn s T L₀ n) t =
    (fun r => (some r.1, t.1, (r.2, t.2.1.2), t.2.2)) <$> inner (gate Q t.2.1.2 (model Q).answer x t.2.1.1) := by
  rw [JoinedWhole.below, serve_call, realBorn, lines_base (F := (rest Q Z C R).face) (x := Sum.inl x) _ _ _ _ rfl]
  show _ <$> (inner ((rest Q Z C R).functionality layout (.inl x) t.2) >>= _) = _
  simp only [Engine.Rest.functionality]
  erw [inner_map, inner_map]
  simp only [← bind_pure_comp, Prog.bind_eq]; (repeat erw [Prog.bind_assoc]); rfl
theorem engine_realBorn {y : EngineWire.Move (rest Q Z C R).face T.engine ⊕ EngineWire.Small T.engine} (hy : ∀ x, y ≠ .inl (.base x)) (w) (g : Cfg Q)
    (z : Store Z C R) : let φ (z : Store Z C R) := ((g.setSh ((z.1.1, 0), g.shared.2), z.1.2), z.2)
    (realBorn s T L₀ n y (w, φ z)).Same ((fun r => (r.1.1, r.1.2, φ r.2)) <$> (lines T.wider (rules n) L₀ s y w).serve (onStore Q) z) := by
  intro φ
  refine Prog.Same.trans ((serve_hosts (B := fun _ => True) (φ := φ) (h := onStore Q) (h' := atop (Γ := T.engine) (Refused.after Q Z C R)) (mark := Sum.elim outside fun _ => false)
    (fun _ _ _ _ => Leaves.of_forall (fun _ => trivial) _) (fun x z m _ => ?_) _
    (calls_lines (e := outside) T.wider L₀ (rules n) s (fun _ _ => rfl) (fun _ _ => rfl) hy w) z trivial).map fun r => (r.1.1, r.1.2, r.2)) (.of_eq (Functor.map_map ..))
  rcases x with x | x
  swap; · rfl
  refine (congrArg inner ?_).trans (inner_map ..)
  rcases x with (x | ⟨_ | v, _ | _⟩) | _ | ⟨v, e⟩ <;> first | cases m | skip
  · show ite _ _ _ = _ <$> ite _ _ _
    split_ifs <;> rfl
  · rfl
  · refine (if_pos trivial).trans ?_
    show _ <$> ite (Takes Q C z.1.1 v.sid (taskOf v.key e.t)) _ _ = _ <$> ite (Takes Q C z.1.1 v.sid (taskOf v.key e.t)) _ _
    split_ifs
    · exact congrArg (Prog.draw _) (funext fun _ => rfl)
    · rfl
theorem moveBorn (hN : NoName) (x) (hx : streams x = false) {u : Book Q T L₀ n × Under Q T} (hu : Inv u) : ∃ p, Leaves (fun r => Inv r.2) p ∧ (loweredBorn s x u).Same p ∧
    ((board Q T L₀ n).answer x (raised s u)).Same ((fun r => (r.1, raised s r.2)) <$> p) := by
  obtain ⟨⟨L, run⟩, w, ⟨g, live⟩, coins⟩ := u
  by_cases he : ∃ c y, x = .ideal c (.inl (.engine y)) ∧ (∀ i ∈ c, L.Corrupt i) ∧ ∀ x, y ≠ .inl (.base x)
  · obtain ⟨c, y, rfl, h1, hy⟩ := he
    have h2 : ¬ isBase Q T.engine y = true := by
      rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | exact absurd rfl (hy _) | exact nofun
    have eg : g.setSh ((g.prep, 0), g.shared.2) = g := by rw [← hu.2]; rfl
    have := engine_realBorn (n := n) (L₀ := L₀) (T := T) s hy w g ((g.prep, live), coins)
    dsimp only at this
    rw [eg] at this
    rw [Model.answer, if_pos (by exact h1), loweredBorn, lowering, if_pos h1]
    dsimp only
    rw [if_neg h2, if_neg h2, serve_map, serve_call]
    refine ⟨_, ?_, (this.map _).map _, .of_eq ?_⟩
    · exact Leaves.map _ (Leaves.map _ (Leaves.map _ (Leaves.of_forall (fun _ => ⟨hu.1, rfl⟩) _)))
    · simp only [Functor.map_map]; rfl
  suffices h : _ ∧ _ from ⟨_, h.1, .refl _, h.2⟩
  have still {x : Move (opened Q T L₀ n).onBoard} (r : x.Reply)
      (h1 : lowering s x (L, run) = pure (r, L, run))
      (h2 : (board Q T L₀ n).answer x (raised s ((L, run), w, (g, live), coins)) = pure (r, raised s ((L, run), w, (g, live), coins))) :
      Leaves (fun r => Inv r.2) (loweredBorn s x ((L, run), w, (g, live), coins)) ∧ ((board Q T L₀ n).answer x
        (raised s ((L, run), w, (g, live), coins))).Same ((fun r => (r.1, raised s r.2)) <$> loweredBorn s x ((L, run), w, (g, live), coins)) := by
    rw [h2, loweredBorn, h1]; exact ⟨hu, .refl _⟩
  obtain ⟨hl, hk⟩ : Logs (L, run) g.log ∧ g.key = 0 := hu
  have hb : L.Corrupt = g.log.Corrupt := funext fun i => propext (hl.corrupt i)
  rcases x with (z | z) | ⟨i, k, x⟩ | i | ⟨c, y | y⟩
  · rw [loweredBorn, lowering, serve_map, below_realBorn]
    exact ⟨fun _ => ⟨hl, hk⟩, .refl _⟩
  · cases hx
  · by_cases h1 : ¬ L.Corrupt i ∧ (board Q T L₀ n).allows L i k x ∧ (x.isLeft → ∀ t, ¬ L.Started i k t)
    swap
    · exact still none (if_neg h1) (if_neg h1)
    have quiet (h : ∀ t, x = .inl t → ∃ r, t = .sign r) : Inv ((L.add (.step i k x none []), run), w, (g, live), coins) :=
      ⟨hl.quiet h1.2.2 h, hk⟩
    have same : @update _ _ (fun _ _ => propDecidable _) (fun j => (g.state j, run j)) i (g.state i, run i) = fun j => (g.state j, run j) :=
      @update_eq_self _ _ (_) _ _
    rw [Model.answer, if_pos (by exact h1), loweredBorn, lowering, if_pos h1]
    by_cases h2 : x.isRight ∧ k ∉ run i
    · rw [if_pos h2]
      refine ⟨quiet fun t e => (by rw [e] at h2; cases h2.1), .trans (Prog.Same.sample_pure ..) (.of_eq ?_)⟩
      simp only [raised]
      erw [if_pos h2]
      exact congrArg (fun f => (pure (some (none, []), (⟨L.add (.step i k x none []), f,
          (raised s ((L, run), w, (g, live), coins)).shared⟩ : Config _)) : Prog (Ora (Z.setup C R)) (Ora.Ans _) _)) same
    rw [if_neg h2, serve_map, below_realBorn]
    have asks : ((opened Q T L₀ n).onBoard.step i k x () (g.state i, run i)).serve ((opened Q T L₀ n).onBoard.link L.Corrupt i)
        (raised s ((L, run), w, (g, live), coins)).shared = if Open Q live (.step i k x) then (fun r => ((r.1.1, r.1.2, insert k (run i)), r.2)) <$>
          ((((g.state i).step i k x |>.via (JoinedWhole.pass Q T.engine)).via raise).via (opened Q T L₀ n).route).serve
            ((opened Q T L₀ n).onBoard.link L.Corrupt i) (raised s ((L, run), w, (g, live), coins)).shared
        else pure (((none, []), g.state i, run i), (raised s ((L, run), w, (g, live), coins)).shared) := by
      show Prog.serve _ (Prog.via _ ((opened Q T L₀ n).step i k x () _)) _ = _
      rw [opened_step]
      simp only [if_neg h2, open_iff]
      cases asked x with
      | none => simp only [Option.elim_none, pure_bind, if_true, via_map, serve_map]; exact (if_pos trivial).symm
      | some y =>
        have e : ((∃ j ∈ some i, ¬ L.Corrupt j) ∧ live y.1 y.2) = live y.1 y.2 := propext ⟨And.right, fun h => ⟨⟨i, rfl, h1.1⟩, h⟩⟩
        show Prog.serve _ (Prog.via _ (Prog.via _ (@ite _ ((∃ j ∈ some i, ¬ L.Corrupt j) ∧ live y.1 y.2) (propDecidable _) _ _))) _ = _
        by_cases h : live y.1 y.2
        · rw [if_pos (e.mpr h), if_pos (by exact h), via_map, via_map, serve_map]
        · rw [if_neg (mt e.mp h), if_neg (by exact h)]; rfl
    by_cases h3 : Open Q live (.step i k x)
    swap
    · rw [show gate Q live (model Q).answer (.step i k x) g = pure (none, g) from if_neg h3]
      refine ⟨quiet fun t e => ?_, .trans (Prog.Same.sample_pure ..) (.of_eq ?_)⟩
      · subst e; rcases t with _ | _ | r | _ | _ | _ <;> first | exact ⟨_, rfl⟩ | exact absurd trivial h3
      · erw [asks, if_neg h3]
        exact congrArg (fun f => (pure (some (none, []), (⟨L.add (.step i k x none []), f,
          (raised s ((L, run), w, (g, live), coins)).shared⟩ : Config _)) : Prog (Ora (Z.setup C R)) (Ora.Ans _) _)) same
    have h4 : ¬ g.log.Corrupt i ∧ (model Q).allows g.log i k x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i k t) :=
      ⟨hb ▸ h1.1, le_trans (Set.encard_le_encard fun a ha => by
        obtain ⟨h, S, m, e⟩ := ha
        exact ⟨h, S, m, e.imp id fun ⟨j, k, e⟩ => ⟨j, k, hl.started_up e⟩⟩) h1.2.1,
        fun e t st => h1.2.2 e t (hl.started_up st)⟩
    rw [gate_open h3, step_eq, if_pos h4]
    refine ⟨fun _ => Leaves.map _ (Leaves.map _ (Leaves.map _ (WireKeys.leaves_via (Leaves.map _ ((leaves_serve (link_kept g.shared) _ (hN ..) _
      ⟨rfl, rfl, rfl, fun _ => ⟨fun _ => rfl, id⟩⟩).mono fun r hr => ⟨hl.step h1.2.2 h2, hr.2.2.1.trans hk⟩)) _))), Prog.Same.right _ fun _ => ?_⟩
    erw [asks, if_pos h3]
    rw [bind_map_left, hb]
    refine ((step_real hN g.log.Corrupt i k x (g.state i) (s, w) live coins g.shared hk).left _).trans (.of_eq ?_)
    show _ = _ <$> _ <$> _ <$> _ <$> inner (_ <$> Prog.serve _ _ _)
    simp only [inner_map, Functor.map_map, bind_map_left, bind_pure_comp]
    refine congrArg (· <$> _) (funext fun r => congrArg (fun f => (some r.1.1, (⟨L.add (.step i k x r.1.1.1 r.1.1.2), f,
      ((s, w), (r.2.1.1, live), coins), r.2.2⟩ : Config _))) (funext fun j => ?_))
    by_cases e : j = i
    · subst e; simp
    · simp [raised, e]
  · exact still none rfl (by simp only [Model.answer, board, capped, Model.static, false_and, if_false])
  · by_cases h1 : ∀ i ∈ c, L.Corrupt i
    swap
    · exact still none (if_neg h1) (if_neg h1)
    rcases y with ⟨sid, t, new⟩ | ⟨sid, a⟩ | _ | y
    · refine still (some none) (if_pos h1) ((if_pos h1).trans ?_)
      rcases c with _ | c
      · rfl
      · have : g.prep.may L.Corrupt c sid t new = none := by
          simp only [Prep.may, Option.bind_eq_none_iff]; exact fun _ _ => if_neg fun h => h.2.1 (h1 c rfl)
        simp only [raised, Prep.answer, this]; rfl
    · refine still (some False) (if_pos h1) ((if_pos h1).trans ?_)
      exact congrArg (fun P => (pure (some P, raised s ((L, run), w, (g, live), coins)) : Prog (Ora (Z.setup C R)) (Ora.Ans _) _)) (eq_false fun h : (∃ i ∈ c, ¬ L.Corrupt i) ∧ live sid a => h.1.elim fun i hi => hi.2 (h1 i hi.1))
    · exact still (some s) (if_pos h1) (if_pos h1)
    obtain ⟨x, rfl⟩ : ∃ x, y = .inl (.base x) := by_contra fun h => he ⟨c, y, rfl, h1, fun x e => h ⟨x, e⟩⟩
    exact still (some none) (if_pos h1) (if_pos h1)
  · have hn : ¬ Move.names (Q := Q) (.ideal c (.inr y)) := id
    rw [loweredBorn, lowering, serve_map, below_realBorn, gate_open (show Open Q live (.ideal c (.inr y)) from trivial)]
    refine ⟨?_, .of_eq ?_⟩
    · obtain ⟨p, hp⟩ := answer_still (x := .ideal c (.inr y)) id hn g.log
      rw [hp g rfl, inner_map]
      exact Leaves.map _ (Leaves.map _ (Leaves.map _ (Leaves.map _ (Leaves.of_forall (fun _ => ⟨hl, hk⟩) _))))
    · simp only [Model.answer, raised, hb]
      split_ifs with h
      · rcases y with y | y
        · rcases c with _ | c
          · rfl
          · simp only [if_pos (h c rfl)]; rfl
        · rfl
      · rfl
theorem playBorn (hN : NoName) (p : Prog (Move (opened Q T L₀ n).onBoard) Move.Reply (Forgery τ)) (hp : p.Calls streams 0) (u) (hu : Inv u) :
    (p.serve (board Q T L₀ n).answer (raised s u) >>= fun r => (board Q T L₀ n).bearing.unanswered 4 r.1 r.2).Below
      (p.serve (loweredBorn s) u >>= fun r => inner (verdictBorn r.1 r.2.2.2.1.1.log)) := by
  induction p generalizing u with
  | ret a =>
    have := Prog.Below.map (inner (G := Z.setup C R) ((protocol Q).verify () a.origin.key a.msg a.sig)) (A := fun v => (v ∧ _) ∧ _) (B := fun v => (v ∧ _) ∧ _)
      fun v h => let w := hu.1.winsBorn a ⟨h.1.2, h.2⟩; ⟨⟨h.1.1, w.1⟩, w.2⟩
    show ((board Q T L₀ n).bearing.unanswered 4 a (raised s u)).Below (inner (verdictBorn a u.2.2.1.1.log))
    simp only [← bind_pure_comp, Joined.verdictBorn, Model.unanswered, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind, inner, via_bind,
      via_pure] at this ⊢
    exact this
  | draw d f ih => exact Prog.Below.right (sample d) fun b => ih b (hp b) u hu
  | ask x f ih =>
    have m : streams x = false := by have := hp.1; cases e : streams x <;> simp_all
    obtain ⟨p, h1, h2, h3⟩ := moveBorn s hN x m hu
    have e {σ : Type} (h) (w : σ) (k : Forgery τ × σ → Prog (Ora (Z.setup C R)) (Ora.Ans _) Prop) : ((Prog.ask x f).serve h w >>= k) =
        h x w >>= fun r => (f r.1).serve h r.2 >>= k := LawfulMonad.bind_assoc (h x w) _ _
    rw [e, e]
    refine (Prog.Below.of_same (h3.left _)).trans (.trans ?_ (.of_same (h2.left _).symm))
    rw [bind_map_left]
    exact below_leaves h1 fun r hr => ih r.1 (by simpa [m] using hp.2 r.1) r.2 hr
end MoulinUnaided.OneKey
end

section
set_option maxRecDepth 8000
namespace MoulinUnaided.OneKey
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Crs Tossed Top Face Rules)
open EngineWire (Limits Wider lines atop)
open JoinedWhole (Want isBase)
open IdealSigner (Oracle)
attribute [local irreducible] Prog.Same Prog.Below layout handed Engine.crs EngineWire.constants
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {T : Tools (Z.setup C R)} {L₀ : Limits} (s : Crs (Z.setup C R))
omit s
theorem game_boardBorn (B : Adversary (opened Q T L₀ n).onBoard (Forgery τ)) :
    (board Q T L₀ n).game C ((board Q T L₀ n).bearing.unanswered 4) B = EngineWire.constants >>= fun s =>
    (B (input C)).serve (board Q T L₀ n).answer (raised s (begin Q T L₀ n)) >>= fun r => (board Q T L₀ n).bearing.unanswered 4 r.1 r.2 := by
  have e : input C = ((), fun j => @ite _ (j ∈ C) (propDecidable _) (some (Machine.init, ∅)) none) :=
    Prod.ext rfl (funext fun k => by by_cases h : k ∈ C <;> simp [input, h])
  generalize (board Q T L₀ n).bearing.unanswered 4 = win
  rw [e, Model.game, Model.play]
  simp only [← bind_pure_comp, LawfulMonad.bind_assoc, pure_bind]
  congr! 5
  exact Prod.ext rfl (funext fun _ => by dsimp only; congr)
end MoulinUnaided.OneKey
end

section
set_option maxRecDepth 8000
namespace MoulinUnaided.OneKey
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Crs Tossed Top Face Rules)
open EngineWire (Limits Wider lines atop)
open JoinedWhole (Want isBase)
open IdealSigner (Oracle)
attribute [local irreducible] Prog.Same Prog.Below layout handed Engine.crs EngineWire.constants
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {T : Tools (Z.setup C R)} {L₀ : Limits} (s : Crs (Z.setup C R))
omit s
variable (A : Player Q T L₀ n (Forgery τ))
theorem whole_eqBorn : EngineWire.wholeGame T.wider (rules n) L₀ (Refused.after Q Z C R) (lower A) = EngineWire.constants >>= fun s =>
    (simulator 2 (lifted A) (input C)).serve (loweredBorn s) (begin Q T L₀ n) >>= fun r => inner (verdictBorn r.1 r.2.2.2.1.1.log) := by
  rw [EngineWire.wholeGame]
  refine congrArg (EngineWire.constants >>= ·) (funext fun s => ?_)
  show (lower A (((), fun i => if i ∈ C then some .init else none), s)).serve (realBorn s T L₀ n) (begin Q T L₀ n).2 >>=
    (fun r => (· = true) <$> inner ((decide ·) <$> verdictBorn r.1 r.2.2.1.1.log)) = _
  simp only [lower, serve_map, serve_serve_pair, bind_map_left, Functor.map_map, decide_eq_true_eq, id_map', inner_map]
  rfl
theorem onBoardBorn (hN : NoName) : OnBoardBorn := fun Q Z C R T L n A E => by
  have none := (sameCalls τ _ _ _ rounds (opened Q T L n) T.suite (lifted A) 2 0).1 Sum.isRight false (fun _ => false)
    (lifted_calls (o := fun _ => false) (fun x => by
      rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) fun _ => .none _ 0)
  rw [whole_eqBorn]
  show E.Pr ((board Q T L n).game C ((board Q T L n).bearing.unanswered 4) _) ≤ _
  rw [game_boardBorn]
  exact (Prog.Below.right _ fun s => playBorn s hN _ (none _) _ inv_begin).pr E
end MoulinUnaided.OneKey
end

section
set_option maxRecDepth 8000
namespace MoulinUnaided.MadeKeys
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined MoulinUnaided.OneKey Prog
open EngineWire (Limits)
open IdealSigner (Oracle)
open WireKeys (square game_draw)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
  [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32)
theorem toRandomBorn (h : KeyChain.Claim) : Refused.ToRandom := by
  intro Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A
  have a := h _ _ _ _ _ _ _ (plan T) κ σ party F₀ Ψ.prf (game ((board Q T L n).bearing.unanswered 4) A) (.random Oracle.law)
  have b := (((ideal_game F₀ ((board Q T L n).bearing.unanswered 4) A).serve (keeps fun _ => unif Stream) fun _ => none).map Prod.fst).pr (.random Oracle.law)
  unfold aside at a
  unfold Refused.forgery Refused.keyTerms chance Refused.random aside
  exact a.trans_eq ((add_assoc ..).trans (congrArg (· + _) b))
end MoulinUnaided.MadeKeys
end

section
namespace MoulinUnaided
theorem one_key_to_schemeBorn : OneKey.Refused.ToScheme := OneKey.toSchemeBorn (OneKey.onBoardBorn Joined.noName) OneKey.asking whole_to_schemeBorn
theorem one_key_secureBorn : OneKey.Refused.Secure := OneKey.secureBorn one_key_to_schemeBorn one_key_counts (composesBorn Moulin.IdealSigner.secure_classical)
theorem one_key_numbersBorn : OneKey.Refused.Figure :=
  OneKey.figure_ofBorn one_key_to_schemeBorn one_key_counts (composesBorn Moulin.IdealSigner.secure_classical) real_numbers
theorem made_keys_to_randomBorn : MadeKeys.Refused.ToRandom := MadeKeys.toRandomBorn key_chain
theorem made_keys_secureBorn : MadeKeys.Refused.Secure :=
  MadeKeys.secureBorn made_keys_to_randomBorn one_key_to_schemeBorn one_key_counts (composesBorn Moulin.IdealSigner.secure_classical)
theorem made_keys_numbersBorn : MadeKeys.Refused.Figure := MadeKeys.figureBorn made_keys_to_randomBorn one_key_numbersBorn
end MoulinUnaided
end

noncomputable section
namespace MoulinUnaided
open Common Common.Threshold Common.Channels Common.Threshold.Refused.Proof
theorem oneKeyLarger : Refused.OneKeyLarger := ⟨(by
    intro Q Z C R T L n A; unfold OneKey.forgery OneKey.Refused.forgery OneKey.chance OneKey.game
    exact (((openGame_paired (τ := τ) _ _ (fun _ _ => unanswered_paired _ _ _ _) _).via _).served _ _).pr _),
  (by
    intro Q Z C R T L n A; unfold OneKey.random OneKey.Refused.random OneKey.game
    exact (((openGame_paired (τ := τ) _ _ (fun _ _ => unanswered_paired _ _ _ _) _).via _).aside _).pr _),
  (by
    intro Q Z C R T L n K₀ X κ σ _ party F₀ Ψ A; unfold MadeKeys.forgery MadeKeys.Refused.forgery MadeKeys.chance MadeKeys.game
    exact KeyChain.chance_mono _ _ _ ((beside_paired _ _ (fun _ _ => (unanswered_paired _ _ _ _).via _) _).via _) _)⟩
end MoulinUnaided
end
