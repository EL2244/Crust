import Frm.ArrLatEx
import Frm.EvCyc
import Frm.EvHonest
namespace Frm.Arr
open Skel Comp Lean.Grind Frm.Ev
attribute [local instance] Ring.intCast
variable {F K M Pr Pb HX HY : Type} {a : Arr} (hv : a.valid = true) (ho : a.cls.once = true) (hf : a.form ≠ .gated) (w : World a)
  (who : Pb → Option (List (Fin a.N))) (mk : List (Fin a.N) → Pb) {uY : List HY} (hU : uY ≠ [])

theorem cyc_lists [CommRing F] {u : List F} (h : ∀ x, x ∈ u) : ∀ k, ∃ l : List (Cyc F k), Lists l
  | 0 => let ⟨l, a, b⟩ := exists_cover u; ⟨l, a, fun x => b x (h x)⟩
  | k + 1 =>
    let ⟨v, hv⟩ := cyc_lists h k
    let ⟨l, a, b⟩ := exists_cover (v.flatMap fun x => v.map (Cyc.mk x))
    ⟨l, a, fun z => b z (List.mem_flatMap.2 ⟨z.re, hv.2 _, List.mem_map.2 ⟨z.im, hv.2 _, rfl⟩⟩)⟩
theorem root_two : Fin.ofNat (2 ^ 127 - 1) (2 ^ 64) * Fin.ofNat (2 ^ 127 - 1) (2 ^ 64) = 2 ∧ (1 : Fin (2 ^ 127 - 1)) ≠ 0 := by
  decide +kernel
/-- A plaintext symbol in each coefficient, scaled by Δ, and rounding in each coefficient. -/
def cycEnc (q t Δ k : Nat) [NeZero q] (μ : Fin (2 ^ k) → Fin t) : Cyc (Fin q) k :=
  Cyc.of k fun i => if h : i < 2 ^ k then scale q Δ (μ ⟨i, h⟩) else 0
def cycDec (q t Δ k : Nat) [NeZero q] [NeZero t] (z : Cyc (Fin q) k) (i : Fin (2 ^ k)) : Fin t := round t Δ (Cyc.co k i z)
theorem cyc_decodes {q t Δ k l e B b r : Nat} [NeZero q] [NeZero t] (hq : t * Δ ≤ q) (hr : 2 * r < Δ) {lo gen} {pub : _ → Pb}
    {guard : Pb → _ × _ × Pr → HP HX HY Bool} :
    (ring (Cyc.x (Fin q) k) (2 ^ k) l e B b lo gen pub (cycEnc q t Δ k) (cycDec q t Δ k) guard).Decodes (Cyc (Fin q) k) r := by
  have H := Cyc.const_hom (F := Fin q) k
  refine Lat.rounds _ (β := fun i : Fin (2 ^ k) => Cyc.x (Fin q) k ^ i.val) (co := fun i => Cyc.co k i) ⟨fun i y z => ?_, fun i j z => ?_⟩
    (List.nodup_finRange _) rfl hq hr (fun μ i => (Cyc.co_of k _ _ i.isLt).trans (dif_pos i.isLt)) fun _ _ => rfl
  · have := Cyc.co_lin k i y z 1
    have one := H.int 1
    rw [Ring.intCast_one, Ring.intCast_one] at one
    rwa [one, Semiring.one_mul, Semiring.one_mul] at this
  · have := Cyc.co_lin k i 0 (Cyc.x (Fin q) k ^ j.val) (z : Fin q)
    rw [H.int, Cyc.co_zero, Cyc.co_pow k _ _ i.isLt j.isLt, Semiring.add_comm, Semiring.add_zero] at this
    refine this.trans ?_
    simp only [Fin.val_inj]
    split <;> grind
open Classical in
/-- The guard that checks the coins: the ciphertext is a sum of at most m samples of the public key plus the encoded plaintext. -/
noncomputable def coinGuard [CommRing K] {l m : Nat} (A : Fin m → Fin l → K) (enc : M → K) {Z : Type} (p : (Fin m → K) ⊕ Z)
    (c : (Fin l → K) × K × List (Fin m) × M) : HP HX HY Bool := .ret (match p with
  | .inl y => decide (c.2.2.1.length ≤ m ∧ c.1 = (fun j => Lss.ksum c.2.2.1 (A · j)) ∧ c.2.1 = Lss.ksum c.2.2.1 y + enc c.2.2.2)
  | .inr _ => false)
/-- **A sound guard for this ring.** At the parameters of cyc_dealt, with m samples of error at most η in the public key and
m η = 2^30, the guard that checks the coins is sound, and it accepts each sum of at most m samples plus a plaintext. -/
theorem cyc_sound {q k l m η : Nat} [NeZero q] (hq : q = 2 ^ 127 - 1) (hm : m * η = 2 ^ 30) {Z : Type}
    (A : Fin m → Fin l → Cyc (Fin q) k) {gen : Dist (Fin (l + m) → Cyc (Fin q) k)} :
    let enc := cycEnc q (2 ^ 15) (2 ^ 112 - 1) k
    let pub (s : Fin (l + m) → Cyc (Fin q) k) : _ ⊕ Z := .inl fun i => inner (A i) s + s (i.natAdd l)
    let L := ring (Cyc.x (Fin q) k) (2 ^ k) l m (2 ^ 110) (2 ^ 30) (-2 ^ 109) gen pub enc (cycDec q (2 ^ 15) (2 ^ 112 - 1) k)
      (coinGuard (HX := HX) (HY := HY) A enc)
    (∀ s, gen.Supp s → ∀ i : Fin m, Small (Cyc (Fin q) k) η L.bs (s (i.natAdd l))) → (L.gev (Cyc (Fin q) k)).Sound ∧
      ∀ s (I : List (Fin m)) μ, I.length ≤ m → L.guard (pub s) (fun j => Lss.ksum I (A · j),
        Lss.ksum I (fun i => inner (A i) s + s (i.natAdd l)) + enc μ, I, μ) = .ret true := by
  intro enc pub L hg
  refine ⟨fun s c hs v => ?_, fun s I μ h => by classical exact congrArg HP.ret (_root_.decide_eq_true ⟨h, rfl, rfl⟩)⟩
  obtain ⟨s', hs', rfl⟩ := Dist.supp_map hs
  obtain ⟨a, b, I, μ⟩ := c
  obtain ⟨h, rfl, rfl⟩ : I.length ≤ m ∧ a = (fun j => Lss.ksum I (A · j)) ∧
    b = Lss.ksum I (fun i => inner (A i) s' + s' (i.natAdd l)) + enc μ := by classical exact of_decide_eq_true v
  have := (ring_good (B := 2 ^ 110) (lo := -2 ^ 109) (gen := gen) (pub := pub) (guard := coinGuard (HX := HX) (HY := HY) A enc) A
    (cyc_decodes (t := 2 ^ 15) (Δ := 2 ^ 112 - 1) (by rw [hq]; decide) (by rw [hm]; decide)) (hg s' hs') I h μ (I, μ) 0).1
  rwa [hm] at this
/-- On the ordinary dealer with n noise records, a sound guard gives the error of the configuration plus ε, and any other guard adds
its term. -/
def Noisy {X In O Out : Type} [CommRing F] [Mod F X] [Mod F O] (E : Env a F X O) (N : Gev X Pb In O Out HX HY) (n : Nat) (uY : List HY)
    (u : List X) (ε : Rat) : Prop :=
  let p := Dl.onDealer w E (N.src mk n) (Dl.stdBorn ..) (N.prg who 0) uY u (fun e => (hf e).elim) fun e => (hf e).elim
  let σ := Std.simStd (N.prg who 0) (target a w) mk some n N.sim
  (N.Sound → Realizes (err a E 0 + ε) p.R (p.σ.comp σ) (N.alg.res (target a w) true uY)) ∧
    ∀ (α : Type) (T : Prog _ _ α), Close (err a E 0 + ε + Std.unsound N.alg uY (Std.Passes N.good) (Std.toAsk (σ.absorb (p.σ.absorb T))))
      (T.out p.R.sys) ((σ.absorb (p.σ.absorb T)).out (N.alg.res (target a w) true uY).sys)
include hv ho hU

/-- **Module LWE with scalars from a field.** If a finite field F of more than N elements maps into the finite ring K, each valid
one-time configuration without conditional release, with MACs or not, has a setting over F, and a sound guard gives the error of the
configuration plus n d b / B. A guard that is not sound adds its term. -/
theorem ring_field [Field F] [CommRing K] {φ : F → K} (h : Scalars φ) {uF : List F} (hF : Lists uF) (hN : a.N < uF.length)
    {uK : List K} (hK : Lists uK) (n : Nat) {x : K} {d l e B b : Nat} {lo gen} {pub : _ → Pb} {enc : M → K} {dec}
    {guard : Pb → _ × _ × Pr → HP HX HY Bool} : letI := h.mod
    ∃ (E : Env a F ((Fin (l + e) → K) × K) K) (u : List _), E.Total ∧ Lists u ∧ (∀ lam, E.eps lam = ((uF.length : Rat)⁻¹) ^ lam) ∧
      Noisy hf w who mk E ((ring x d l e B b lo gen pub enc dec guard).gev K) n uY u (n * (d * (b / B))) := by
  letI := h.mod
  obtain ⟨uS, hS⟩ := lists_fun hK.2 (l + e)
  obtain ⟨u, hu⟩ := lists_prod hS.2 hK.2
  obtain ⟨E, tot, -, -, -, eps, ind⟩ := env_exists (K := F) (X := (Fin (l + e) → K) × K) (O := K) a hF hN hu hK 0 0
  refine ⟨E, u, tot, hu, eps, ?_⟩
  obtain ⟨lin, same⟩ := ring_scalars h (x := x) (N := d) (l := l) (w := e) (B := B) (b := b) (lo := lo) (gen := gen) (pub := pub)
    (enc := enc) (dec := dec) (guard := guard)
  have len : (ring x d l e B b lo gen pub enc dec guard).bs.length = d := by simp only [ring, List.length_map, List.length_finRange]
  rw [← same]
  refine ⟨fun hs => ?_, fun α T => ?_⟩
  · have := (lat_pick hv ho hf w n _ lin hs who mk E hU).2 (Dl.stdBorn ..) u hu.1 hu.2 fun lam _ _ => ind lam
    rwa [len] at this
  · have := lat_guarded hv ho hf w n _ lin who mk E hU hu.1 hu.2 (fun lam _ _ => ind lam) T
    rwa [Lat.err, len] at this

/-- **Module LWE over ℤ_q[x] / (x^1024 + 1), with numbers.** At the parameters of rows_numbers, with a plaintext symbol in each
coefficient: the ring fails the condition that a setting with MACs puts on its scalars, the opened value decodes, the scalars ℤ_q
give a setting, and 2^20 slots cost 2^(−50) beside the error of the configuration and the term of a guard that is not sound. -/
theorem cyc_dealt {q k : Nat} [NeZero q] (hq : q = 2 ^ 127 - 1) (hk : k = 10) (hN : a.N < q) {l e : Nat}
    {gen : Dist (Fin (l + e) → Cyc (Fin q) k)} {pub : (Fin (l + e) → Cyc (Fin q) k) → Pb}
    {guard : Pb → (Fin l → Cyc (Fin q) k) × Cyc (Fin q) k × Pr → HP HX HY Bool} : letI := (Cyc.const_hom (F := Fin q) k).mod
    ¬ Mac.Free (Cyc (Fin q) k) (Cyc (Fin q) k) ∧
    ∃ (E : Env a (Fin q) ((Fin (l + e) → Cyc (Fin q) k) × Cyc (Fin q) k) (Cyc (Fin q) k)) (u : List _),
      E.Total ∧ Lists u ∧ (∀ lam, E.eps lam = (1 / (2 ^ 127 - 1)) ^ lam) ∧
      let N := (ring (Cyc.x (Fin q) k) (2 ^ k) l e (2 ^ 110) (2 ^ 30) (-2 ^ 109) gen pub (cycEnc q (2 ^ 15) (2 ^ 112 - 1) k)
        (cycDec q (2 ^ 15) (2 ^ 112 - 1) k) guard).gev (Cyc (Fin q) k)
      (∀ s c y, N.good s c → N.noise.Supp y → cycDec q (2 ^ 15) (2 ^ 112 - 1) k (c.2.1 + N.opn c s y) = N.val c s) ∧
        Noisy hf w who mk E N (2 ^ 20) uY u (1 / 2 ^ 50) := by
  haveI : Arith.FermatPrime q := by rw [hq]; exact Arith.prime_m127.fermatPrime (by decide)
  have hF : Lists (List.finRange q) := ⟨List.nodup_finRange _, List.mem_finRange⟩
  refine ⟨by subst hq hk; exact Cyc.not_free root_two.1 root_two.2 8, ?_⟩
  obtain ⟨uK, hK⟩ := cyc_lists hF.2 k
  obtain ⟨E, u, tot, hu, eps, r⟩ := ring_field (F := Arith.Zp q) hv ho hf w who mk hU (Cyc.const_hom (F := Fin q) k) hF
    (Nat.lt_of_lt_of_eq hN List.length_finRange.symm) hK (2 ^ 20) (x := Cyc.x (Fin q) k) (d := 2 ^ k) (B := 2 ^ 110) (b := 2 ^ 30)
    (lo := -2 ^ 109) (gen := gen) (pub := pub) (enc := cycEnc q (2 ^ 15) (2 ^ 112 - 1) k) (dec := cycDec q (2 ^ 15) (2 ^ 112 - 1) k)
    (guard := guard)
  have num : ((2 ^ 20 : Nat) : Rat) * (((2 ^ k : Nat) : Rat) * (((2 ^ 30 : Nat) : Rat) / ((2 ^ 110 : Nat) : Rat))) = 1 / 2 ^ 50 := by
    rw [hk]; decide +kernel
  rw [num] at r
  refine ⟨E, u, tot, hu, fun lam => (eps lam).trans (congrArg (· ^ lam) ?_), fun s c y => ?_, r⟩
  · exact (congrArg (fun n : Nat => (n : Rat)⁻¹) (List.length_finRange.trans hq)).trans (by decide +kernel)
  · refine Lat.decodes _ _ (R := 2 ^ 109) (Int.le_refl _) (by show (-2 ^ 109 : Int) + (2 ^ 110 : Nat) ≤ _; decide)
      (cyc_decodes (r := 2 ^ 30 + 2 ^ 109) ?_ (by decide))
    rw [hq]; decide

end Frm.Arr
