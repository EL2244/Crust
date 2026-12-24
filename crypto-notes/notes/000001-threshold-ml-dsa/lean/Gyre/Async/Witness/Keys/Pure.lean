import Gyre.Async.Proof.Circuit.All
import Gyre.Async.Proof.Runs.AcceptTest
import Gyre.Async.Proof.Signing.SignsPure
import Gyre.Async.Statement.Circuit.Keygen
import Gyre.Async.Statement.Circuit.Replay
import Gyre.Async.Witness.Keys.PurePrep
open Gyre.Async.Circuit Common Common.Coin
noncomputable section
namespace Gyre.Async.Base.Wit.Sg
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.JoinRun Classical
variable (H : Bytes → Common.Out)

attribute [local irreducible] prepare stepsOn passing in
theorem pre_of_bits (A : Arith.Mat) {F : ℕ → Fq} (hF : GivesBits F) :
    ∃ ans rd, Runs H (prepare A) ans (some rd) ∧ PrepVals rd ∧
      ∀ b, (stepsOn H F 28 (prepare A, 0)).2.1 = .ret b → b = some rd := by
  obtain ⟨ans, rd, hl, run, hp⟩ := prepare_bits A hF
  refine ⟨ans, rd, Wit.runs_of_runOn H run, hp, ?_⟩
  rw [← hl]
  exact Wit.steps_of_runOn H run

/-- The trit that key generation makes of a cube root of 1. -/
def trit (a : Fq) : Fq := (1898495 : Fq)⁻¹ * (a - a * a)
/-- Coefficient c of the key that the slot values a give. -/
def coef (a : ℕ → Fq) (c : ℕ) : Fq := 3 • trit (a (2 * c)) + trit (a (2 * c + 1))
theorem keyOf_roots (a : ℕ → Fq) : Forms.keyOf (S := Fq) (fun i => a i) (fun i => a i * a i) (fun _ => 1) =
    some ((fun c => coef a c : Vec 5 Fq), (fun c => coef a (1280 + c) : Vec 6 Fq)) := by
  obtain ⟨pl, e, hp⟩ := Witness.passing_all (m := 5632) (n := 5640) (p := fun i => (fun _ => (1 : Fq)) i ≠ 0)
    (fun _ => one_ne_zero) (by norm_num)
  rw [Forms.keyOf, e, Option.map_some]
  have z (i) (hi : i < 5640) : (1898495 : Fq)⁻¹ • ((nth (fun _ : Fin 5640 => (1 : Fq)) (pl i) ^ 1862315)⁻¹ •
      nth (fun i : Fin 5640 => a i) (pl i) - (nth (fun _ : Fin 5640 => (1 : Fq)) (pl i) ^ 1862315)⁻¹ ^ 2 •
        nth (fun i : Fin 5640 => a i * a i) (pl i)) = trit (a i) := by
    simp only [hp i hi, nth, dif_pos hi, one_pow, inv_one, one_smul, smul_eq_mul, trit, one_mul]
  refine congrArg some (Prod.ext (funext fun c => ?_) (funext fun c => ?_)) <;> have := c.isLt <;>
    simp only [coef] <;> rw [z _ (by omega), z _ (by omega)]
theorem keyRun (A : Arith.Mat) {a : ℕ → Fq} (ha : ∀ i, a i * (a i * a i) = 1) : ∃ ws, Runs H (keygen A) ws
    (some (fun c => coef a c, A.app (fun c => coef a c) + fun c : Fin (6 * 256) => coef a (1280 + c))) := by
  suffices Witness.Ok H (· = ((fun c => coef a c : Vec 5 Fq), A.app (fun c => coef a c) + fun c : Fin (6 * 256) => coef a (1280 + c)))
      (keygen (S := Fq) A) 3 by
    obtain ⟨_, rfl, h⟩ := this
    exact runs_of_reach H h
  unfold keygen
  refine .fresh (fun i => a i) fun b hb => .product fun b2 h2 => .multiply fun cube hc => ?_
  obtain rfl : cube = fun _ => 1 := funext fun i => by simp [hc, h2, hb, ha]
  obtain rfl : b2 = fun i : Fin 5640 => a i * a i := by rw [h2, hb]; rfl
  subst hb
  obtain ⟨pl, e, k⟩ := Option.map_eq_some_iff.1 (keyOf_roots a)
  rw [e]
  obtain ⟨k1, k2⟩ := Prod.mk.inj k
  refine .reveal fun t ht => .pure ?_
  rw [ht, ← k1, ← k2]
/-- Each value from -4 to 4 is the coefficient of two cube roots of 1. -/
theorem roots_of {s : ℕ → Fq} (hs : ∀ c, ∃ m : ℤ, -4 ≤ m ∧ m ≤ 4 ∧ s c = m) :
    ∃ a : ℕ → Fq, (∀ i, a i * (a i * a i) = 1) ∧ ∀ c, coef a c = s c := by
  have one (t : ℤ) (h0 : -1 ≤ t) (h1 : t ≤ 1) : ∃ a : Fq, a * (a * a) = 1 ∧ trit a = t := by
    have inv : (1898495 : Fq)⁻¹ * 1898495 = 1 := inv_mul_cancel₀ (by decide)
    interval_cases t
    · refine ⟨7431169, by decide, ?_⟩
      rw [trit, show (7431169 - 7431169 * 7431169 : Fq) = -1898495 by decide, mul_neg, inv]; rfl
    · exact ⟨1, by decide, by simp [trit]⟩
    · refine ⟨949247, by decide, ?_⟩
      rw [trit, show (949247 - 949247 * 949247 : Fq) = 1898495 by decide, inv]; rfl
  choose m h0 h1 hm using hs
  choose u hu hu' using fun c => one ((m c + 4) / 3 - 1) (by have := h0 c; omega) (by have := h1 c; omega)
  choose v hv hv' using fun c => one ((m c + 4) % 3 - 1) (by omega) (by omega)
  refine ⟨fun i => if i % 2 = 0 then u (i / 2) else v (i / 2), fun i => by dsimp only; split_ifs; exacts [hu _, hv _], fun c => ?_⟩
  rw [coef, if_pos (by omega), if_neg (by omega), show 2 * c / 2 = c by omega, show (2 * c + 1) / 2 = c by omega, hu', hv', hm,
    show m c = 3 * ((m c + 4) / 3 - 1) + ((m c + 4) % 3 - 1) by omega]
  push_cast
  simp only [show 3 * ((m c + 4) / 3 - 1) + ((m c + 4) % 3 - 1) = m c by omega, nsmul_eq_mul]
  ring

theorem accepts_near (t : Vec 6 Fq) (o : Common.Out) (w1 u : Vec 6 (ZMod 16)) {psi a : Vec 5 Fq} {lam' x b : Vec 6 Fq}
    (h1 : ∀ i, psi i = ((4187936 : ℕ) : Fq) + 8 • a i) (ha : ∀ i, ∃ m : ℤ, a i = m ∧ |m| ≤ 196) (hl : Within lam' (-9) 8)
    (hx : ∀ k, x k = 16 * (lam' k + 261880) + ((u k).val : Fq) - 16 • b k) (hb : ∀ i, ∃ m : ℤ, b i = m ∧ |m| ≤ 196) :
    Circuit.accepts t (Arith.sampleInBall o) (w1, psi, x) := by
  have hq : q = 8380417 := rfl
  have hv (k : Fin (6 * 256)) : -205 ≤ ((((x k).val + (w1 k).val) / 16 : ℕ) : ℤ) - 261880 ∧
      ((((x k).val + (w1 k).val) / 16 : ℕ) : ℤ) - 261880 ≤ 205 := by
    obtain ⟨m, m0, m1, hm⟩ := hl k
    obtain ⟨n, hn, n0⟩ := hb k
    obtain ⟨n0, n1⟩ := abs_le.1 n0
    have := ZMod.val_lt (u k)
    have := ZMod.val_lt (w1 k)
    have := Signs.val_of_int (x := x k) (m := 16 * (m - n + 261880) + (u k).val) (by rw [hx, hm, hn]; push_cast; simp; ring)
      (by omega) (by omega)
    omega
  refine ⟨fun i => ?_, fun k => by have := hv k; dsimp only; omega, ?_⟩
  · obtain ⟨n, hn, n0⟩ := ha i
    obtain ⟨n0, n1⟩ := abs_le.1 n0
    have := Signs.val_of_int (x := psi i) (m := 4187936 + 8 * n) (by rw [h1, hn]; push_cast; simp) (by omega) (by omega)
    dsimp only
    omega
  · rw [Finset.filter_false_of_mem fun k _ => by
      have := hv k
      have := Signs.infNorm_le.1 (scaleShort 6 o _ _ (Accepted.low_short t)) k
      dsimp only
      omega]
    exact Nat.zero_le _

structure Signed (k : Key) (s1 : Vec 5 Fq) (rd : Ready Fq) (m mu : Bytes) (e a b l : List Fq) : Prop where
  opens : ∀ sup u, (stepsOn H sup 4 (finish k.A k.t s1 rd mu, u)).1 = [e, a, b, l]
  len : e.length = 308 ∧ a.length = 1280 ∧ b.length = 1536 ∧ l.length = 640
  clear : (∀ v ∈ e, v.val < 16 ^ 5) ∧ (e.getD 307 0).val < 16
  accepts : ∀ o w1, Circuit.accepts k.t (Arith.sampleInBall o) (w1, fun i => a.getD i 0, fun i => b.getD i 0)
  small : ∀ v ∈ l, v.val < 1024 ^ 2
  sign : PrH H (signature k.A k.t rd.d m mu e a l >>= Circuit.verify k.rho k.A k.t) = 1

theorem signed (k : Key) {s1 ws} (hk : Runs H (keygen k.A) ws (some (s1, k.t))) {rd : Ready Fq} {pre}
    (hr : Runs H (prepare k.A) pre (some rd)) (hp : PrepVals rd) (m : Bytes) :
    ∃ e a b l, Signed H k s1 rd m (take 64 (H (take 64 (H (pkEncode k.rho k.t)) ++ m))) e a b l := by
  obtain ⟨rho, A, t⟩ := k
  dsimp only at hk hr ⊢
  set mu := take 64 (H (take 64 (H (pkEncode rho t)) ++ m))
  obtain ⟨lam', u, hl, hl', hx, he⟩ := Accepted.prepared_drawn prepared hr
  obtain ⟨k1, k2⟩ := Signs.key_short keyDist hk
  have one : (fun i => t i • (1 : Fq)) = t := funext fun i => by simp
  have y : yOf rd.xi = rd.lam := by rw [hp.1, hp.2]; exact funext fun _ => show ((((4187936 : ℕ) : Fq).val / 8 : ℕ) : Fq) - 523776 = -284 by decide
  have ok (o o' w1) : Circuit.accepts t (Arith.sampleInBall o') (w1, rd.xi + 8 • Arith.scale (Arith.sampleInBall o) s1,
      rd.x - 16 • Arith.scale (Arith.sampleInBall o) ((fun i => t i • (1 : Fq)) - A.app s1)) :=
    accepts_near t o' w1 u (fun i => by rw [hp.1]; rfl) (scale_int o (η := 4) (Signs.norm_of_int k1)) hl'
      (b := Arith.scale (Arith.sampleInBall o) (t - A.app s1)) (fun k => by
        rw [hx, one]
        generalize Arith.scale (Arith.sampleInBall o) (t - A.app s1) = b
        simp [xOf, y, const, mul_add]) (scale_int o (η := 4) (Signs.norm_of_int k2))
  let w1 : Vec 6 (ZMod 16) := fun k => ((nth (pack 308 5 16 (rd.e - 1)) (k / 5)).val / 16 ^ (k % 5 : ℕ) % 16 : ℕ) + 1 - (rd.d k).val
  let c := Arith.sampleInBall (H (take 48 (H (mu ++ w1Encode w1))))
  let T (f : (Fin 256 → Fq) → Vec 5 Fq) (g : (Fin 256 → Fq) → Vec 6 Fq) : Attempt :=
    .ask (.reveal _ (pack 308 5 16 (rd.e - 1))) fun e =>
      let w1 : Vec 6 (ZMod 16) := fun k => ((nth e (k / 5)).val / 16 ^ (k % 5 : ℕ) % 16 : ℕ) + 1 - (rd.d k).val
      .ask (.hash (mu ++ w1Encode w1)) fun o => .ask (.hash (take 48 o)) fun o =>
      .ask (.reveal _ (f (Arith.sampleInBall o))) fun psi => .ask (.reveal _ (g (Arith.sampleInBall o))) fun psi' =>
      if Circuit.accepts t (Arith.sampleInBall o) (w1, psi, psi') then
        .ask (.reveal _ (pack 640 2 1024 (rd.lam + const 288))) fun _ => .ret none
      else .ret none
  have fin : finish A t s1 rd mu = T (fun c => rd.xi + 8 • Arith.scale c s1)
      fun c => rd.x - 16 • Arith.scale c ((fun i => t i • (1 : Fq)) - A.app s1) := by
    simp only [T, finish, reveal, Coin.call, bind, Coin.Prog.bind, pure, discard]
    congr 1
  simp only [T] at fin
  have run : Runs H (finish A t s1 rd mu) [List.ofFn (pack 308 5 16 (rd.e - 1)), List.ofFn (rd.xi + 8 • Arith.scale c s1),
      List.ofFn (rd.x - 16 • Arith.scale c ((fun i => t i • (1 : Fq)) - A.app s1)),
      List.ofFn (pack 640 2 1024 (rd.lam + const 288))] none := by
    rw [fin]
    refine .reveal (.hash (.hash (.reveal (.reveal ?_))))
    erw [if_pos (ok _ _ _)]
    exact .reveal (.ret _)
  have hE := Wit.pack_val (len := 308) (m := 5) (b := 16) (v := rd.e - 1)
    (a := fun k => (w1Of rd.d rd.x u k + (rd.d k).val - 1).val)
    (fun k => by rw [he, add_sub_cancel_right]; rfl) (fun _ => ZMod.val_lt _) (by norm_num) (by norm_num)
  choose n h0 h1 hn using hl
  have hL := Wit.pack_val (len := 640) (m := 2) (b := 1024) (v := rd.lam + const 288) (a := fun i => (n i + 288).toNat)
    (fun i => by rw [← Int.cast_natCast, Int.toNat_of_nonneg (by have := h0 i; omega)]; simp [const, hn])
    (fun i => by have := h1 i; omega) (by norm_num) (by norm_num)
  refine ⟨_, _, List.ofFn (rd.x - 16 • Arith.scale c ((fun i => t i • (1 : Fq)) - A.app s1)), _, fun sup u => ?_, ⟨List.length_ofFn, List.length_ofFn, List.length_ofFn, List.length_ofFn⟩,
    ⟨fun v hv => ?_, ?_⟩, fun o w1 => ?_, fun v hv => ?_, stock_signs H rho A m s1 t rd ws pre _ _ _ _ hk hr run⟩
  · rw [fin]
    simp only [stepsOn, nextOn]
    erw [if_pos (ok _ _ _)]
    simp only [nextOn]
    rfl
  · obtain ⟨g, rfl⟩ := List.mem_ofFn.1 hv
    exact (hE g).1
  · rw [Signs.getD_ofFn, nth, dif_pos (by norm_num), (hE _).2]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, nth]
    norm_num
    exact ZMod.val_lt _
  · simpa only [getD_ofFn] using ok _ o w1
  · obtain ⟨g, rfl⟩ := List.mem_ofFn.1 hv
    exact (hL g).1

theorem signature_prefix {A t d m mu} {e e' a a' l : List Fq} (he : e <+: e') (ha : a <+: a') (h1 : e.length = 308)
    (h2 : a.length = 1280) : signature A t d m mu e' a' l = signature A t d m mu e a l := by
  have e1 : ∀ k : Fin (6 * 256), e'.getD (k / 5) 0 = e.getD (k / 5) 0 := fun k => Wit.getD_prefix he (by omega)
  have e2 : ∀ i : Fin (5 * 256), a'.getD i 0 = a.getD i 0 := fun i => Wit.getD_prefix ha (by omega)
  simp only [signature, e1, e2]
end Gyre.Async.Base.Wit.Sg
