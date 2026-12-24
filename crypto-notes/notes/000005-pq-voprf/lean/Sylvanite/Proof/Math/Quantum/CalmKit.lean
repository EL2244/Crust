import Sylvanite.Proof.Math.Quantum.CalmTop
import Sylvanite.Proof.Math.Quantum.SharpBase
/-! The cost of extraction when honest clients run their proofs inside the adversary. -/
open ENNReal
set_option maxRecDepth 8000
namespace Sylvanite.Final
open Quantum Suite Suite.QPrf Model Scheme Bridge Seeding
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {α : Type}
  {M : Reg Bytes}

/-- `B` costs no more than `a` hash queries and `b` simulated clients, for every spare weight. -/
def Setting.Hushed {G RG} (B : (T.qmodel M).Adv G RG α) (a b : ℕ) : Prop :=
  ∀ c p v, (C.suite N).cl.Spare c p v → Owing (clT c) B (a + P.blindTries * p * b)

theorem Model.Hashes.hushed {G RG} {B : (T.qmodel M).Adv G RG α} {a} (h : Model.Hashes B a) :
    Setting.Hushed B a 0 := fun _ _ _ s => h.owing (clT_le s.le)

theorem Setting.Hushed.map {G RG β} {B : (T.qmodel M).Adv G RG α} {a b} (h : Setting.Hushed B a b)
    (f : α → β) : Setting.Hushed (f <$> B) a b := fun c p v s => Owes.map (h c p v s) f

theorem Setting.blank_hushed {B : (T.qmodel M).Adv Pw (Pw.Ans ℕ) Bytes}
    {qH qK qU qE qF qV qS qN mL mS mF} (h : PwBound B qH qK qU qE qF qV qS qN mL mS mF) (v) :
    Setting.Hushed (wrap (blankVictim T.sim) B v) qH mS := fun c p _ s => by
  have z := Setting.stills (T := T) (σ := fun _ => 1) s
  refine Owing.wrap (fun q v => ?_) (h.hash.owing (clT_le s.le)) (h.start.smul _) _
  cases hq : q.isCli with
  | false =>
    rw [show blankVictim T.sim q v = T.sim.mute.victim q v by cases q <;> first | rfl | cases hq]
    exact Model.Hashes.owing (clT_le s.le) (Cost.mono (cost_victim (w := fun _ => 0) _
      ⟨by simp, by simp, by simp⟩ (fun _ => rfl) q hq v) (by cases q <;> simp [Pw.srvW]))
  | true =>
    obtain ⟨q, rfl⟩ : ∃ q', q = .cli q' := by cases q <;> first | exact ⟨_, rfl⟩ | cases hq
    refine Owes.map (Owing.hon ?_) _
    rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, _⟩ | ⟨j, r⟩ <;> simp only [pwClient, clients]
    · exact ((z.validate _ _).bind (m := 0) fun _ => .pure _).mono (Nat.zero_le _)
    · split
      · exact .pure _
      refine Owes.mono (Owes.bind (n := 0) (m := 0) ((pays_up (Owes.map ?_ _)).map _)
        fun _ => .pure _) (Nat.zero_le _)
      unfold loadShort; split
      · exact .pure _
      refine (pays_lift (pays_hash _)).bind (m := 0) fun r => ?_
      split
      exacts [fun _ _ _ => le_rfl, .pure _]
    · split
      exacts [((z.start _ _ _).bind (m := 0) fun _ => .pure _).mono (mul_one _).ge, .pure _]
    · refine Owes.map ?_ _
      split
      · split
        exacts [.pure _, (((z.finish _ _).map _).bind (m := 0) fun _ => .pure _).mono (Nat.zero_le _)]
      · exact .pure _

theorem Setting.pwPrf_hushed {B : (T.qmodel M).Adv Pw (Pw.Ans ℕ) Bytes}
    {qH qK qU qE qF qV qS qN mL mS mF} (h : PwBound B qH qK qU qE qF qV qS qN mL mS mF) (g p) :
    Setting.Hushed (pwPrf T.sim g p B) qH mS := (blank_hushed h _).map _

/-- What the bound needs of the extractors. -/
def Setting.PrfKit.Calm (κ : T.PrfKit) (cc cv : ℕ) : Prop := P.blindTries ≤ 32 ∧
  ∃ wm ps p, p ≤ 30 ∧ (C.suite N).cl.Spare (fun q _ => wm q) p p ∧ (C.suite N).cl.Spare ps 1 1 ∧
    ∀ u, (κ.X u).Calm wm ps cc (Nizk.dlCalm Digest Digest (2 ^ num(level))⁻¹ cc cv) (Nizk.cm384 cv)

open QPrf in
/-- **Extraction costs `extractingHalf s n` in amplitude**: `8 s / 2 ^ (level / 2)`, where `s²` bounds the loud calls
times all calls, and `n √n / 2 ^ (digestBits / 2 - 6)`, where `n` bounds all hash queries. -/
theorem Setting.PrfKit.extracts_calm (κ : T.PrfKit) {K cc cv u qH qE qV qS a b s m n : ℕ} {d}
    (hκ : κ.Calm cc cv) (h : PrfHyp T κ.Xk κ.Y κ.rs K cc cv)
    (hX : (κ.X (u + 1)).Sound (C.suite N).RelCl (Nizk.dl192 cc cv) (Nizk.cm384 cv))
    {B : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α} (hA : Slimmed (rest B) qH qE qV)
    (hE : Calls B Srv.wEval qE) (hS : Calls B Srv.wSession qS) (hB : Hushed B a b)
    (hs : (a + 2 * qE + 33 * (qS + b)) * m ≤ s ^ 2)
    (ha : a + 2 ^ 10 * qE + 2 ^ 15 * (qS + b) ≤ m) (hm : qH + qE ≤ m) (hm' : m ≤ n)
    (hT : qH + 2 ^ 9 * (qE + 1) + 2 ^ 43 * (u + 1) ≤ n) (hn : n ≤ 2 ^ num(digestBits)) :
    Extracts T d (κ.X (u + 1)) (rest B) (extractingHalf s n) := fun E => by
  obtain ⟨ht, wm, ps, p, hp, s₁, s₂, hC⟩ := hκ
  obtain ⟨r, c, -, -, -, hk, -⟩ := h.key
  have hu : u + 1 ≤ 2 ^ 43 * (u + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  have hc := clash_le T (u := u + 1) (h.kid ▸ (by omega : u + 1 ≤ n).trans hn) h.fresh
  have t₁ : P.blindTries * p ≤ 32 * 30 := Nat.mul_le_mul ht hp
  have w₁ : ∀ m, Owing (clT fun q _ => wm q) (rest B m) (a + 30 * qE + 990 * (qS + b)) := fun m =>
    Owes.mono (rest_owing s₁ hE hS (hB _ _ _ s₁) m) (by nlinarith)
  have w₂ : ∀ m, Owing (clT ps) (rest B m) (a + qE + 33 * (qS + b)) := fun m =>
    Owes.mono (rest_owing s₂ hE hS (hB _ _ _ s₂) m) (by nlinarith)
  refine (real_le_extracted_calm (d := d) hX (hC _) (fun q => s₁.le q (Classical.arbitrary _)) s₂.le hA w₁ w₂ E).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  have e2 := (extract_closed (qH := qH) (qE := qE) (T := n) h.cc hk.cv (by omega)).2
  have c' (a b : ℕ) (h : a ≤ b) : (a : ℝ≥0∞) ≤ b := by exact_mod_cast h
  have x : a + 38 * qE + 990 * (qS + b) ≤ s := by
    refine (Nat.pow_le_pow_iff_left two_ne_zero).1 (le_trans ?_ ((Nat.mul_le_mul_left _ ha).trans hs))
    generalize qS + b = y
    nlinarith [Nat.zero_le (a * qE), Nat.zero_le (a * y), Nat.zero_le (qE * y), Nat.zero_le (qE * qE),
      Nat.zero_le (y * y)]
  have y := Nat.mul_le_mul_right qE h.cc
  have a' := dlCalm_le (H := 4 * (a + 30 * qE + 990 * (qS + b)) + cc * qE)
    (j := a + qE + 33 * (qS + b) + qE) (q := qH) (e := qE) (s := s) (n := n) h.cc hk.cv (by omega)
    ((Nat.mul_le_mul (by omega) (by omega)).trans hs) (by omega) (by omega) (by omega)
  have b' : Nizk.cm384 cv qH qE ≤ n * rt n * (2 ^ num(digestBits / 2 - 4))⁻¹ := by
    grw [e2, rt_mono (c' qE n (by omega)),
      ← two_pow_inv_le (a := num(digestBits / 2)) (b := num(digestBits / 2 - 4)) 12 4 (by norm_num) rfl]
    exact le_of_eq (by rw [div_eq_mul_inv]; ring)
  have d' : rt (Pr (phase T (u + 1)) fun o => ¬ Distinct (u + 1) o.1) ≤ n * rt n * (2 ^ num(digestBits / 2 - 4))⁻¹ := by
    have : (u + 1).choose 2 * 2 ^ 86 ≤ n ^ 3 :=
      calc _ ≤ (u + 1) ^ 2 * 2 ^ 86 := Nat.mul_le_mul_right _ (Nat.choose_le_pow _ 2)
        _ = (2 ^ 43 * (u + 1)) ^ 2 := by ring
        _ ≤ n ^ 2 := Nat.pow_le_pow_left (le_of_add_le_right hT) 2
        _ ≤ _ := Nat.pow_le_pow_right ((Nat.succ_pos u).trans_le (hu.trans (le_of_add_le_right hT)))
          (by norm_num)
    refine rt_le_pow _ 1 num(digestBits + 63) num(digestBits / 2 - 4) 71 ?_ (by norm_num) rfl
    calc _ ≤ ((u + 1).choose 2 * 2 ^ 86 : ℕ) * (2 ^ num(digestBits + 63) : ℝ≥0∞)⁻¹ := by
          refine hc.trans (le_of_eq ?_)
          rw [one_div, show (2 : ℝ≥0∞) ^ num(digestBits + 63) = 2 ^ 86 * 2 ^ num(digestBits - 23) by rw [← pow_add],
            ENNReal.mul_inv (by simp) (by simp), Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc,
            ← mul_assoc (2 ^ 86), ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
      _ ≤ _ := by rw [one_mul, ← cube_eq]; gcongr; exact_mod_cast this
  grw [a', b', d', extractingHalf, div_eq_mul_inv _ (2 ^ num(digestBits / 2 - 5)), div_eq_mul_inv _ (2 ^ num(digestBits / 2 - 6)),
    show ((2 : ℝ≥0∞) ^ num(digestBits / 2 - 5))⁻¹ ≤ 2 * (2 ^ num(digestBits / 2 - 4))⁻¹ by
      rw [pow_succ' 2 num(digestBits / 2 - 5), ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
        ENNReal.mul_inv_cancel (by simp) (by simp), one_mul],
    ← two_pow_inv_le (a := num(digestBits / 2 - 4)) (b := num(digestBits / 2 - 6)) 4 2 (by norm_num) rfl]
  exact le_of_eq (by ring)

open QPrf in
theorem Setting.PrfKit.extracts_heard (κ : T.PrfKit) {K b₀ cc cv u qH qU qE qF qV qS qN a b U : ℕ} {d}
    (ho : T.Outer b₀) (hκ : κ.Calm cc cv) (h : PrfHyp T κ.Xk κ.Y κ.rs K cc cv)
    (hX : (κ.X (u + 1)).Sound (C.suite N).RelCl (Nizk.dl192 cc cv) (Nizk.cm384 cv))
    {B : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α} (hB : SrvBound B qH (u + 1) qU qE qF qV qS qN)
    (hb : Hushed B a b) {n : Count} (h₁ : a + 2 * qE + 33 * (qS + b) ≤ n.loud)
    (h₂ : a + 2 ^ 10 * qE + 2 ^ 15 * (qS + b) ≤ n.proved)
    (h₃ : qH + 1025 * qE + 3 * qV + (2 ^ 38 + 2 ^ 12) * qS + 2 ^ 5 * qN ≤ n.proved)
    (h₄ : n.proved ≤ U)
    (w : qH + 2 ^ 43 * (u + 1) + 1536 * qE + 3 * qV + (2 ^ 38 + 2 ^ 12) * qS + 2 ^ 5 * qN + 2 ^ 9 ≤ U)
    (hn : U ≤ 2 ^ num(digestBits)) : Extracts T d (κ.X (u + 1)) (rest B) (extractingHalf n.heard U) :=
  have s := Setting.Outer.slimBound (k := ⟨0, b₀, 0⟩) ho hB
  κ.extracts_calm hκ h hX
    ⟨fun m => (s m).slim, fun m => (s m).hash, fun m => (s m).eval, fun m => (s m).value⟩
    hB.eval hB.session hb ((Nat.mul_le_mul_right _ h₁).trans (Nat.lt_succ_sqrt' _).le) h₂
    (by clear hn; omega) h₄ (by clear hn; generalize 2 ^ 43 * (u + 1) = y at *; omega) hn

end Sylvanite.Final
