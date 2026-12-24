import Sylvanite.Proof.Math.Leak.QSharpCalm
import Sylvanite.Proof.Math.Quantum.CalmKit
/-! Proof/Math/Quantum/CalmKit.lean for the parties with leakage. -/
open ENNReal
set_option maxRecDepth 8000
namespace Sylvanite.Final.QPrfL
open Quantum hiding hon
open Suite Suite.QPrf QPrf Model Scheme Bridge Seeding Leak Setting
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {L : N.Shows} {T : Setting C N}
  {kept : Kept C N} {α : Type} {M : Reg Bytes}

variable (C N) in
/-- `Spare`, also for the prover on given coins. -/
def SpareL (c : ∀ q, (C.suite N).cl.R q → ℕ) (p v : ℕ) : Prop :=
  (C.suite N).cl.Spare c p v ∧ ∀ st K w y r, Owes c (N.proveCl st K w y r) p

/-- `B` owes at most `a + P.blindTries * p * b` under `clT c σ` for all `c`, `p` and `v` with `SpareL C N c p v`, where
strings weigh `σ`. -/
def HushedL {G RG} (B : (T.qmodel M).Adv G RG α) (a b : ℕ) (σ : Bytes → ℕ := fun _ => 1) : Prop :=
  ∀ c p v, SpareL C N c p v → Owing (clT c σ) B (a + P.blindTries * p * b)

variable {σ : Bytes → ℕ}

theorem hushedL_lite {G RG} {B : (T.qmodel M).Adv G RG α} {a} (h : Lite (Sum.elim σ fun _ => 1) B a) :
    HushedL B a 0 σ := fun _ _ _ s => Cost.owes h (by
  rintro ((_ | _ | q) | _) r
  exacts [le_rfl, le_rfl, clT_le s.1.le (fun _ => le_rfl) (.inr q) r, le_rfl])

theorem blank_hushedL (hL : L.Ok) (hσ : ∀ b, σ b ≤ 1) {B : (T.qmodel M).Adv Pw (Pw.Ans Shown) Bytes} {a mS}
    (h : HushedL B a 0 σ) (hS : Calls B (Pw.cliW Cli.wStart) mS) (v) :
    HushedL (wrap (blankVictim (T.XL L)) B v) a mS σ := fun c p _ s => by
  have z := stillsL (T := T) (σ := σ) hL s.1 s.2
  refine Owing.wrap (fun q v => ?_) (h c p _ s) (hS.smul _) _
  cases hq : q.isCli with
  | false =>
    rw [show blankVictim (T.XL L) q v = (T.XL L).mute.victim q v by cases q <;> first | rfl | cases hq]
    exact Model.Hashes.owing (clT_le s.1.le hσ) (Cost.mono (cost_victim (w := fun _ => 0) _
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

/-- One for the kinds of the client's proof. -/
def ofClient (b : Bytes) : ℕ := if 0x40 ≤ kindOf b ∧ kindOf b < 0x80 then 1 else 0
/-- One for the kinds that stand for its query streams. -/
def ofQuery (b : Bytes) : ℕ := if kindOf b = 0x46 ∨ kindOf b = 0x7f then 1 else 0

theorem ofClient_le (b) : ofClient b ≤ 1 := by unfold ofClient; split <;> simp
theorem ofQuery_le (b) : ofQuery b ≤ 1 := by unfold ofQuery; split <;> simp

theorem covers_client {c} (h : ∀ q r, c q r ≤ 1) : Outweighs T c ofClient := by
  rintro ⟨(q | q | q) | q, i⟩ r
  any_goals exact Nat.zero_le _
  have := T.E.kcl ⟨q, i⟩
  exact (h q r).trans (if_pos ⟨this.1, this.2.1⟩).ge

def CalmL (κ : T.PrfKit) (cc cv : ℕ) : Prop := P.blindTries ≤ 32 ∧
  ∃ wm ps p, p ≤ 30 ∧ SpareL C N (fun q _ => wm q) p p ∧ SpareL C N ps 1 1 ∧ Outweighs T ps ofQuery ∧
    ∀ u, (κ.X u).Calm wm ps cc (Nizk.dlCalm Digest Digest (2 ^ num(level))⁻¹ cc cv) (Nizk.cm384 cv)

/-- **Extraction costs `8 s / 2 ^ (level / 2)`, where `s` bounds the reads of challenges and `s²` the loud calls times all
calls.** -/
theorem extracts_calmL (κ : T.PrfKit) (hL : L.Ok) (hy : KeyHyp L T kept) {K cc cv u qH qE qV qS a z b s m n : ℕ} {d}
    (hκ : CalmL κ cc cv) (h : PrfHyp T κ.Xk κ.Y κ.rs K cc cv)
    (hX : (κ.X (u + 1)).Sound (C.suite N).RelCl (Nizk.dl192 cc cv) (Nizk.cm384 cv))
    {B : (T.qmodel M).Adv Srv (Srv.Ans Shown) α} (hA : Slimmed (restL L T B) qH qE qV)
    (hE : Calls B Srv.wEval qE) (hS : Calls B Srv.wSession qS) (hB : HushedL B a b ofClient)
    (hZ : HushedL B z b ofQuery) (hs : (z + 2 * qE + 33 * (qS + b)) * m ≤ s ^ 2)
    (x : a + 38 * qE + 990 * (qS + b) ≤ s) (hz : z ≤ a)
    (ha : a + 2 ^ 10 * qE + 2 ^ 15 * (qS + b) ≤ m) (hm : qH + qE ≤ m) (hm' : m ≤ n)
    (hT : qH + 2 ^ 9 * (qE + 1) + 2 ^ 43 * (u + 1) ≤ n) (hn : n ≤ 2 ^ num(digestBits)) :
    ExtractsK L T d (κ.X (u + 1)) (restL L T B) (extractingHalf s n) := fun E => by
  obtain ⟨ht, wm, ps, p, hp, s₁, s₂, s₃, hC⟩ := hκ
  obtain ⟨r, c, -, -, -, hk, -⟩ := h.key
  have hu : u + 1 ≤ 2 ^ 43 * (u + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  have hc := clash_leK hy.makes (u := u + 1) (h.kid ▸ (by omega : u + 1 ≤ n).trans hn) hy.fresh
  have t₁ : P.blindTries * p ≤ 32 * 30 := Nat.mul_le_mul ht hp
  have w₁ : ∀ m, Owing (clT fun q _ => wm q) (restL L T B m) (a + 30 * qE + 990 * (qS + b)) := fun m =>
    Owes.mono (restL_owing hL s₁.1 s₁.2 hE hS (covers_client s₁.1.le) (hB _ _ _ s₁) m) (by nlinarith)
  have w₂ : ∀ m, Owing (clT ps) (restL L T B m) (z + qE + 33 * (qS + b)) := fun m =>
    Owes.mono (restL_owing hL s₂.1 s₂.2 hE hS s₃ (hZ _ _ _ s₂) m) (by nlinarith)
  refine (real_le_extracted_calmK (d := d) hy.makes hX (hC _) (fun q => s₁.1.le q (Classical.arbitrary _)) s₂.1.le hA w₁ w₂ E).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  have e2 := (extract_closed (qH := qH) (qE := qE) (T := n) h.cc hk.cv (by omega)).2
  have c' (a b : ℕ) (h : a ≤ b) : (a : ℝ≥0∞) ≤ b := by exact_mod_cast h
  have y := Nat.mul_le_mul_right qE h.cc
  have a' := dlCalm_le (H := 4 * (a + 30 * qE + 990 * (qS + b)) + cc * qE)
    (j := z + qE + 33 * (qS + b) + qE) (q := qH) (e := qE) (s := s) (n := n) h.cc hk.cv (by omega)
    ((Nat.mul_le_mul (by omega) (by omega)).trans hs) (by omega) (by omega) (by omega)
  have b' : Nizk.cm384 cv qH qE ≤ n * rt n * (2 ^ num(digestBits / 2 - 4))⁻¹ := by
    grw [e2, rt_mono (c' qE n (by omega)),
      ← two_pow_inv_le (a := num(digestBits / 2)) (b := num(digestBits / 2 - 4)) 12 4 (by norm_num) rfl]
    exact le_of_eq (by rw [div_eq_mul_inv]; ring)
  have d' : rt (Pr (phaseK L T (u + 1)) fun o => ¬ Distinct (u + 1) o.1) ≤ n * rt n * (2 ^ num(digestBits / 2 - 4))⁻¹ := by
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

/-- `Count.heard` for `y` reads of strings of the client's proof, `z` of them in query streams. -/
def _root_.Sylvanite.Final.Count.heardBy (n : Count) (y z : ℕ) : ℕ :=
  max (((z + 2 * n.eval + 33 * (n.session + n.start)) * n.proved).sqrt + 1)
    (y + 38 * n.eval + 990 * (n.session + n.start))

theorem _root_.Sylvanite.Final.Count.heardBy_hash (n : Count) : n.heardBy n.hash n.hash = n.heard := by
  refine max_eq_left ((Nat.pow_le_pow_iff_left two_ne_zero).1 (le_trans ?_ (Nat.lt_succ_sqrt' _).le))
  refine le_trans ?_ (Nat.mul_le_mul_left _ (show n.hash + 2 ^ 10 * n.eval + 2 ^ 15 * (n.session + n.start) ≤ n.proved by
    simp only [Count.proved, Count.few]; omega))
  generalize n.session + n.start = y, n.hash = a, n.eval = e
  nlinarith [Nat.zero_le (a * e), Nat.zero_le (a * y), Nat.zero_le (e * y), Nat.zero_le (e * e),
    Nat.zero_le (y * y)]

theorem extracts_byL (κ : T.PrfKit) (hy : KeyHyp L T kept) {K b₀ cc cv u qH qU qE qF qV qS qN y z b s U : ℕ} {d}
    (ho : OuterL L T b₀) (hκ : CalmL κ cc cv) (h : PrfHyp T κ.Xk κ.Y κ.rs K cc cv)
    (hX : (κ.X (u + 1)).Sound (C.suite N).RelCl (Nizk.dl192 cc cv) (Nizk.cm384 cv))
    {B : (T.qmodel M).Adv Srv (Srv.Ans Shown) α} (hB : SrvBound B qH (u + 1) qU qE qF qV qS qN)
    (hb : HushedL B y b ofClient) (hz : HushedL B z b ofQuery) {n : Count} (h₀ : z ≤ y ∧ y ≤ n.hash ∧ n.heardBy y z ≤ s)
    (h₁ : qE ≤ n.eval ∧ qS + b ≤ n.session + n.start)
    (h₃ : qH + 1025 * qE + qF + 5 * qV + (2 ^ 38 + 2 ^ 12) * qS + 2 ^ 5 * qN ≤ n.proved)
    (h₄ : n.proved ≤ U)
    (w : qH + 2 ^ 43 * (u + 1) + 1536 * qE + qF + 5 * qV + (2 ^ 38 + 2 ^ 12) * qS + 2 ^ 5 * qN + 2 ^ 9 ≤ U)
    (hn : U ≤ 2 ^ num(digestBits)) : ExtractsK L T d (κ.X (u + 1)) (restL L T B) (extractingHalf s U) :=
  extracts_calmL κ ho.cores.ok hy hκ h hX (OuterL.slimmed (k := ⟨0, b₀, 0⟩) ho hB)
    hB.eval hB.session hb hz (((Nat.mul_le_mul_right _ (by clear hn; omega)).trans (Nat.lt_succ_sqrt' _).le).trans
      (Nat.pow_le_pow_left ((le_max_left ..).trans h₀.2.2) 2))
    (le_trans (by clear hn; omega) ((le_max_right ..).trans h₀.2.2)) h₀.1
    (by clear hn; simp only [Count.proved, Count.few]; omega)
    (by clear hn; omega) h₄ (by clear hn; generalize 2 ^ 43 * (u + 1) = y at *; omega) hn

end Sylvanite.Final.QPrfL
