import OnProgram.FastArith
import OnProgram.FastTw
import Routines.Proof.Mul
/-! The transform, two layers at a time. -/
namespace MlDsa.PCode
open MlDsa.Lang MlDsa.Pf MlDsa.Code MlDsa.PPf
open MlDsa.Signer.Spec (Short Pass pattern secret packed unpacked rows flat cent high failZ failR hint hintOk)
open Problems (Mat tab polysQ)
open Sig.Polys (Rq coef toq ofInts matVec)
open Sig.Encode (sigEncode weight hintBitPack hintBitUnpack)
open Rounding (power2Round highBits lowBits useHint)
open Classical
variable (O : Oracle)

/-- Places in P hold F with the bound B', the others hold W with the bound B, modulo q. -/
def Part (a : Vec) (F W : Nat → Nat) (B' B : Nat) (P : Nat → Prop) : Prop := ∀ i, i < 256 →
  (P i → rd a i % 8380417 = F i ∧ rd a i < B') ∧ (¬ P i → rd a i % 8380417 = W i ∧ rd a i < B)
def Done (s h j i : Nat) : Prop :=
  i < j ∨ (s + h ≤ i ∧ i < j + h) ∨ (s + 2 * h ≤ i ∧ i < j + 2 * h) ∨ (s + 3 * h ≤ i ∧ i < j + 3 * h)
section
variable {a : Vec} {F W : Nat → Nat} {B' B s h j : Nat}
theorem Part.cast {P P' : Nat → Prop} (e : Part a F W B' B P) (k : ∀ i, i < 256 → (P' i ↔ P i)) : Part a F W B' B P' :=
  fun i hi => ⟨fun p => (e i hi).1 ((k i hi).1 p), fun p => (e i hi).2 fun c => p ((k i hi).2 c)⟩
theorem Part.fly {x0 x1 x2 x3 : Nat} (e : Part a F W B' B (Done s h j)) (sz : a.size = 256) (h1 : s ≤ j) (h2 : j < s + h)
    (h3 : s + 4 * h ≤ 256) (k : (x0 % 8380417 = F j ∧ x0 < B') ∧ (x1 % 8380417 = F (j + h) ∧ x1 < B') ∧
      (x2 % 8380417 = F (j + 2 * h) ∧ x2 < B') ∧ (x3 % 8380417 = F (j + 3 * h) ∧ x3 < B')) :
    Part (wr (wr (wr (wr a j x0) (j + h) x1) (j + 2 * h) x2) (j + 3 * h) x3) F W B' B (Done s h (j + 1)) := by
  intro i hi
  have o := e i hi
  unfold Done at o ⊢
  by_cases c3 : i = j + 3 * h
  · rw [c3, rd_wr_same (by simp only [size_wr]; omega)]; exact ⟨fun _ => k.2.2.2, fun n => absurd (by omega) n⟩
  rw [rd_wr_ne c3]
  by_cases c2 : i = j + 2 * h
  · rw [c2, rd_wr_same (by simp only [size_wr]; omega)]; exact ⟨fun _ => k.2.2.1, fun n => absurd (by omega) n⟩
  rw [rd_wr_ne c2]
  by_cases c1 : i = j + h
  · rw [c1, rd_wr_same (by simp only [size_wr]; omega)]; exact ⟨fun _ => k.2.1, fun n => absurd (by omega) n⟩
  rw [rd_wr_ne c1]
  by_cases c0 : i = j
  · rw [c0, rd_wr_same (by omega)]; exact ⟨fun _ => k.1, fun n => absurd (by omega) n⟩
  rw [rd_wr_ne c0]
  exact ⟨fun p => o.1 (by omega), fun p => o.2 (by omega)⟩
theorem Part.old (e : Part a F W B' B (Done s h j)) (h1 : s ≤ j) (h2 : j < s + h) (h3 : s + 4 * h ≤ 256) :
    (rd a j % 8380417 = W j ∧ rd a j < B) ∧ (rd a (j + h) % 8380417 = W (j + h) ∧ rd a (j + h) < B) ∧
    (rd a (j + 2 * h) % 8380417 = W (j + 2 * h) ∧ rd a (j + 2 * h) < B) ∧
    (rd a (j + 3 * h) % 8380417 = W (j + 3 * h) ∧ rd a (j + 3 * h) < B) :=
  ⟨(e _ (by omega)).2 (by unfold Done; omega), (e _ (by omega)).2 (by unfold Done; omega),
    (e _ (by omega)).2 (by unfold Done; omega), (e _ (by omega)).2 (by unfold Done; omega)⟩
end

theorem forth_shape : ∀ l, l < 4 → 128 / 2 ^ (2 * l) = 2 * (64 / 2 ^ (2 * l)) ∧ 128 / 2 ^ (2 * l + 1) = 64 / 2 ^ (2 * l) ∧
    2 ^ (2 * l + 1) = 2 * 2 ^ (2 * l) ∧ 4 * (64 / 2 ^ (2 * l)) * 2 ^ (2 * l) = 256 ∧ 2 ^ (2 * l) ≤ 64 := by decide
theorem forth_block {l b : Nat} (hl : l < 4) (hb : b < 2 ^ (2 * l)) : 4 * (64 / 2 ^ (2 * l)) * b + 4 * (64 / 2 ^ (2 * l)) ≤ 256 := by
  rw [← (forth_shape l hl).2.2.2.1, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hb
/-- Four places through two layers. -/
theorem forth_fly {l b j h n s B u v x2 x3 r t e0 e f0 f z y x : Nat} (w : Nat → Nat) (hl : l < 4) (hh : h = 64 / 2 ^ (2 * l))
    (hn : n = 2 ^ (2 * l)) (hs : s = 4 * h * b) (h1 : s ≤ j) (h2 : j < s + h) (hz : z = Pm.zeta (n + b) * 4193792 % 8380417)
    (hy : y = Pm.zeta (2 * (n + b)) * 4193792 % 8380417) (hx : x = Pm.zeta (2 * (n + b) + 1) * 4193792 % 8380417)
    (a0 : u % 8380417 = Pm.fwdTo w (2 * l) j ∧ u < B) (a1 : v % 8380417 = Pm.fwdTo w (2 * l) (j + h) ∧ v < B)
    (a2 : x2 % 8380417 = Pm.fwdTo w (2 * l) (j + 2 * h)) (a3 : x3 % 8380417 = Pm.fwdTo w (2 * l) (j + 3 * h))
    (m1 : r < 16760834 ∧ r * 4294967296 % 8380417 = z * x2 % 8380417) (m2 : t < 16760834 ∧ t * 4294967296 % 8380417 = z * x3 % 8380417)
    (m3 : e < 16760834 ∧ e * 4294967296 % 8380417 = y * e0 % 8380417) (m4 : f < 16760834 ∧ f * 4294967296 % 8380417 = x * f0 % 8380417)
    (he : e0 = v + t) (hf : f0 = v + 16760834 - t) :
    ((u + r + e) % 8380417 = Pm.fwdTo w (2 * (l + 1)) j ∧ u + r + e < B + 33521668) ∧
    ((u + r + 16760834 - e) % 8380417 = Pm.fwdTo w (2 * (l + 1)) (j + h) ∧ u + r + 16760834 - e < B + 33521668) ∧
    ((u + 16760834 - r + f) % 8380417 = Pm.fwdTo w (2 * (l + 1)) (j + 2 * h) ∧ u + 16760834 - r + f < B + 33521668) ∧
    ((u + 33521668 - r - f) % 8380417 = Pm.fwdTo w (2 * (l + 1)) (j + 3 * h) ∧ u + 33521668 - r - f < B + 33521668) := by
  obtain ⟨e1, e2, e3, -, -⟩ := forth_shape l hl
  rw [← hh] at e1 e2
  rw [← hn] at e3
  have s1 : 2 * (2 * h) * b = s := by rw [hs]; grind
  have s2 : 2 * h * (2 * b) = s := by rw [hs]; grind
  have s3 : 2 * h * (2 * b + 1) = s + 2 * h := by rw [hs]; grind
  have A := Pm.fwd_at (l := 2 * l) (b := b) (j := j) (by omega) (Pm.fwdTo w (2 * l)) (by rw [e1, s1]; omega) (by rw [e1, s1]; omega)
  have A' := Pm.fwd_at (l := 2 * l) (b := b) (j := j + h) (by omega) (Pm.fwdTo w (2 * l)) (by rw [e1, s1]; omega) (by rw [e1, s1]; omega)
  have C := Pm.fwd_at (l := 2 * l + 1) (b := 2 * b) (j := j) (by omega) (Pm.fwdTo w (2 * l + 1)) (by rw [e2, s2]; omega)
    (by rw [e2, s2]; omega)
  have C' := Pm.fwd_at (l := 2 * l + 1) (b := 2 * b + 1) (j := j + 2 * h) (by omega) (Pm.fwdTo w (2 * l + 1)) (by rw [e2, s3]; omega)
    (by rw [e2, s3]; omega)
  have V : Pm.fwdLayer (128 / 2 ^ (2 * l)) (Pm.fwdTo w (2 * l)) = Pm.fwdTo w (2 * l + 1) := rfl
  have F : Pm.fwdLayer (128 / 2 ^ (2 * l + 1)) (Pm.fwdTo w (2 * l + 1)) = Pm.fwdTo w (2 * (l + 1)) := rfl
  rw [V, e1, ← hn] at A A'
  rw [F, e2, e3] at C C'
  rw [show j + h + 2 * h = j + 3 * h by omega] at A'
  rw [show 2 * n + 2 * b = 2 * (n + b) by omega] at C
  rw [show 2 * n + (2 * b + 1) = 2 * (n + b) + 1 by omega, show j + 2 * h + h = j + 3 * h by omega] at C'
  have r' := mont_tw hz m1.2 (a2.trans (show _ = Pm.fwdTo w (2 * l) (j + 2 * h) % 8380417 by omega))
  have t' := mont_tw hz m2.2 (a3.trans (show _ = Pm.fwdTo w (2 * l) (j + 3 * h) % 8380417 by omega))
  have e' := mont_tw hy m3.2 (y := Pm.fwdTo w (2 * l + 1) (j + h)) (by rw [A'.1, ← t', ← a1.1, he]; omega)
  have f' := mont_tw hx m4.2 (y := Pm.fwdTo w (2 * l + 1) (j + 3 * h)) (by rw [A'.2, ← t', ← a1.1, hf]; have := m2.1; omega)
  rw [C.1, C.2, C'.1, C'.2, ← e', ← f', A.1, A.2, ← r', ← a0.1]
  have b0 := a0.2; have b1 := m1.1; have b3 := m3.1; have b4 := m4.1
  clear A A' C C' V F r' t' e' f' m1 m2 m3 m4 a0 a1 a2 a3 hz hy hx s1 s2 s3 e1 e2 e3 he hf hs hh hn
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

theorem forth_layers (a : Vec) (w : Nat → Nat) (sa : a.size = 256) (ba : Bnd a 8380417) (hw : ∀ i, i < 256 → rd a i = w i) :
    forth.Does O [] [a] fun _ out => Bnd (out 0) (17 * 8380417) ∧ ∀ k, k < 256 → rd (out 0) k % 8380417 = Pm.ntt w k := by
  vc_start
  vc_for ∀ i, i < 256 → rd a i % 8380417 = Pm.fwdTo w (2 * l) i ∧ rd a i < 8380417 + 33521668 * l
  · intro i hi
    have := ba i
    exact ⟨by rw [Nat.mod_eq_of_lt this, hw i hi]; rfl, by omega⟩
  · have sh := (forth_shape l hi_l).2.2.2
    vc
    vc_for Part a (Pm.fwdTo w (2 * (l + 1))) (Pm.fwdTo w (2 * l)) (8380417 + 33521668 * l + 33521668) (8380417 + 33521668 * l)
      (· < 4 * h * b)
    · exact fun i hi => ⟨fun p => absurd p (by simp), fun _ => inv i hi⟩
    · have bl := forth_block hi_l (hnb ▸ hi_b)
      rw [← hh] at bl
      have nl : nb ≤ 64 := hnb ▸ sh.2
      vc
      rw [← hs] at bl
      rw [twiddles.eq _ (by omega)] at hz hy hx
      have bz : z < 8380417 := by omega
      have by' : y < 8380417 := by omega
      have bx : x < 8380417 := by omega
      vc_for Part a (Pm.fwdTo w (2 * (l + 1))) (Pm.fwdTo w (2 * l)) (8380417 + 33521668 * l + 33521668) (8380417 + 33521668 * l)
        (Done s h j)
      · exact inv.cast fun i _ => by unfold Done; omega
      · obtain ⟨o0, o1, o2, o3⟩ := inv.old lo_j hi_j bl
        have p1 := prod_lt bz (show rd a (j + 2 * h) < 4294967296 by omega)
        have p2 := prod_lt bz (show rd a (j + 3 * h) < 4294967296 by omega)
        vc_step 1
        have m1 := h_mont
        vc_step 1
        have m2 := h_mont
        vc_step 3
        have p3 := prod_lt by' (show e < 4294967296 by omega)
        vc_step 1
        have m3 := h_mont
        vc_step 1
        have p4 := prod_lt bx (show f < 4294967296 by omega)
        vc_step 1
        have m4 := h_mont
        vc
        exact inv.fly sz_a lo_j hi_j bl (forth_fly w hi_l hh hnb hs lo_j hi_j hz hy hx (hu ▸ o0) (hv ▸ o1) o2.1 o3.1 m1 m2 m3 m4 he hf)
      · vc
        exact inv.cast fun i _ => by unfold Done; rw [Nat.mul_succ, ← hs]; omega
    · vc
      intro i hi
      have := (inv i hi).1 (by show i < 4 * h * nb; rw [hh, hnb, sh.1]; exact hi)
      exact ⟨this.1, by omega⟩
  · vc
    exact ⟨Bnd.of_lt (by decide) fun i hi => by have := (inv i (by omega)).2; omega, fun k hk => (inv k hk).1⟩

theorem forth.spec (a : Vec) (p : Nat → Rq) (h : Coefs a 1 p) : forth.Does O [] [a] fun _ out =>
    Bnd (out 0) (17 * 8380417) ∧ ∀ k, k < 256 → rd (out 0) k % 8380417 = Pm.hat (p 0) k := by
  have sa : a.size = 256 := by have := h.size; omega
  have m : ∀ (r : Nat) (out : Nat → Vec), (Bnd (out 0) (17 * 8380417) ∧ ∀ k, k < 256 → rd (out 0) k % 8380417 = Pm.ntt (rd a) k) →
      Bnd (out 0) (17 * 8380417) ∧ ∀ k, k < 256 → rd (out 0) k % 8380417 = Pm.hat (p 0) k :=
    fun _ _ e => ⟨e.1, fun k hk => by rw [e.2 k hk, Pm.ntt_eq _ hk, poly_of_coefs h]⟩
  exact @Proc.Does.mono O forth [] [a] _ _ (forth_layers O a (rd a) sa (Coefs.bnd h) fun _ _ => Eq.refl _) m
theorem fntt.spec (a : Vec) (p : Nat → Rq) (h : Coefs a 1 p) : fntt.Does O [] [a] fun _ out => Hats (out 0) 1 p := by
  have sa : a.size = 256 := by have := h.size; omega
  vc_start
  vc_call forth.spec O _ p h
  vc_call fold.spec O _ (h_forth.1.mono (by decide))
  vc_call lower.spec O _ h_fold.1
  vc
  refine ⟨h_lower.1.trans (by omega), fun k hk => ?_⟩
  have hk' : k < 256 := hk
  show _ = Pm.hat (p (k / 256)) (k % 256)
  rw [h_lower.2 k (by omega), Nat.div_eq_of_lt hk', Nat.mod_eq_of_lt hk']
  exact (h_fold.2 k (by omega)).trans (h_forth.2 k hk')
theorem fntts.spec (a : Vec) (k : Nat) (p : Nat → Rq) (h : Coefs a k p) (hk : k ≤ 11) :
    fntts.Does O [] [a] fun _ out => Hats (out 0) k p := by
  have sz := h.size
  vc_start
  vc_for Fill a a₀ (fun n => Pm.hat (p (n / 256)) (n % 256)) (256 * i)
  · exact Fill.start
  · have hr : Coefs (slice a (256 * i) 256) 1 fun _ => p i := by
      rw [inv.slice (by omega) (Nat.le_refl _)]; exact coefs_row h (by omega)
    vc
    exact fill_row (G := fun r c => Pm.hat (p r) c) inv (by omega) h_fntt
  · vc
    exact (inv.cast (by omega)).is (by omega)
end MlDsa.PCode
