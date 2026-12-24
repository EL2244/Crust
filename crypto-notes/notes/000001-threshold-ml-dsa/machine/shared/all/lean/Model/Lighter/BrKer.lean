import Model.Lighter.Part
import Model.Reject.Bridge
/-! One part: the kernel of the grid followed by a discrete Gaussian against the discrete Gaussian of the whole width. -/
set_option exponentiation.threshold 600
namespace Lighter.Br
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo Sm.prodTo expPow vecE sumVec sumSub
open Rej.Br (k2 eps_small' one_le_k2)
variable {p : Part} {L t : Rat}

def ql (p : Part) : Int := 𝐪 * (1944 / (p.G : Int))
noncomputable def sc (p : Part) (L : Rat) : ℝ := ((ql p : Int) : ℝ) * p.sv L
noncomputable def t0 (p : Part) (L t : Rat) : ℝ := ofRat t - sc p L * sc p L * p.bb
def WideT (p : Part) (L t : Rat) : Prop := p.al * L * 𝐩ₙ ^ 2 ≤ t * p.G

theorem div_G : ∀ G : Nat, G < 37 → 1944 % G = 0 → 4 ≤ G → 1944 / (G : Int) * G = 1944 ∧ 0 < 1944 / (G : Int) ∧ 1944 / (G : Int) ≤ 486 := by
  decide +kernel
theorem ql_facts (h : p.Ok L) : ql p * p.G = 16291530648 ∧ 0 < ql p ∧ ql p ≤ 4072882662 := by
  obtain ⟨-, -, a, b, -, c, -⟩ := h.num
  obtain ⟨x, y, z⟩ := div_G p.G (by omega) c a
  unfold ql
  refine ⟨by rw [Int.mul_assoc, x]; rfl, by omega, by omega⟩
theorem sv_pos (h : p.Ok L) : 0 < p.sv L := by have := (Part.sv_range h).1; grind
theorem ql_pos (h : p.Ok L) : 0 < ((ql p : Int) : ℝ) := by
  have := Real.ofRat_lt.2 (show (0 : Rat) < ((ql p : Int) : Rat) from Rat.intCast_pos.2 (ql_facts h).2.1)
  exact this
theorem sc_pos (h : p.Ok L) : 0 < sc p L := mul_pos' (ql_pos h) (sv_pos h)
theorem qG (h : p.Ok L) : ((ql p : Int) : ℝ) * (p.G : ℝ) = 16291530648 := by
  have := congrArg (fun z : Int => (z : ℝ)) (ql_facts h).1
  simp only [Ring.intCast_mul, Ring.intCast_natCast] at this
  rw [this]; exact Ring.intCast_ofNat _
theorem num_real (h : p.Ok L) : 1 / 4 ≤ ofRat p.al ∧ 2147483648 ≤ ofRat L ∧ 4 ≤ (p.G : ℝ) ∧ (p.G : ℝ) ≤ 36 := by
  obtain ⟨a, -, b, c, -, -, d, -⟩ := h.num
  have a' := Real.ofRat_le.2 a
  have d' := Real.ofRat_le.2 (Rat.le_trans (show (2147483648 : Rat) ≤ 2 ^ 31 by decide +kernel) d)
  rw [Real.ofRat_div] at a'
  have b' := Noise.cast_le (K := ℝ) b
  have c' := Noise.cast_le (K := ℝ) c
  rw [Noise.cast_lit 4] at b'
  rw [Noise.cast_lit 36] at c'
  exact ⟨a', d', b', c'⟩
theorem bb_eq (h : p.Ok L) : p.bb = ofRat p.al * p.r2 := by
  have a := (num_real h).1
  unfold Part.bb Part.r2
  rw [Real.ofRat_div, Real.ofRat_add, Real.ofRat_one]
  have : 1 + ofRat p.al ≠ 0 := by grind
  grind
theorem s_eq (h : p.Ok L) : (p.G : ℝ) * (sc p L * sc p L * p.bb) = 16291530648 * 16291530648 * (ofRat p.al * ofRat L) := by
  have a := Part.sv_sq h
  have b := qG h
  rw [bb_eq h, ← b]
  unfold sc
  have : (p.G : ℝ) * (((ql p : Int) : ℝ) * p.sv L * (((ql p : Int) : ℝ) * p.sv L) * (ofRat p.al * p.r2))
      = (p.G : ℝ) * ((ql p : Int) : ℝ) * ((ql p : Int) : ℝ) * ofRat p.al * (p.sv L * p.sv L * p.r2) := by grind
  rw [this, a]; grind
theorem aL_ge (h : p.Ok L) : 536870912 ≤ ofRat p.al * ofRat L := by
  obtain ⟨a, b, -, -⟩ := num_real h
  have := Noise.mul_le_mul4 (show (0 : ℝ) ≤ 1 / 4 by grind) a (show (0 : ℝ) ≤ 2147483648 by grind) b
  grind
theorem wide_real (hw : WideT p L t) : 16291530649 * 16291530649 * (ofRat p.al * ofRat L) ≤ (p.G : ℝ) * ofRat t := by
  have a := Real.ofRat_le.2 hw
  rw [Real.ofRat_mul, Real.ofRat_mul, Real.ofRat_mul, Real.ofRat_pow, Real.ofRat_natCast, Real.ofRat_natCast,
    Noise.cast_lit 16291530649] at a
  grind
theorem s_ge (h : p.Ok L) : 38 ≤ sc p L * sc p L * p.bb := by
  have := s_eq h; have := aL_ge h
  obtain ⟨-, -, c, d⟩ := num_real h
  apply Noise.le_of_mul_le (c := (p.G : ℝ)) (by grind)
  grind
theorem t0_ge (h : p.Ok L) (hw : WideT p L t) : 38 ≤ t0 p L t := by
  have := s_eq h; have := aL_ge h; have := wide_real hw
  obtain ⟨-, -, c, d⟩ := num_real h
  apply Noise.le_of_mul_le (c := (p.G : ℝ)) (by grind)
  unfold t0
  grind
theorem t_ge (h : p.Ok L) (hw : WideT p L t) : 2 ^ 90 ≤ ofRat t := by
  have := aL_ge h; have := wide_real hw
  obtain ⟨-, -, c, d⟩ := num_real h
  apply Noise.le_of_mul_le (c := (p.G : ℝ)) (by grind)
  grind
theorem t_pos (h : p.Ok L) (hw : WideT p L t) : 0 < ofRat t := by have := t_ge h hw; grind
theorem t0_pos (h : p.Ok L) (hw : WideT p L t) : 0 < t0 p L t := by have := t0_ge h hw; grind

theorem big {s t z : ℝ} (hs : 38 ≤ s) (ht : 38 ≤ t) (hz : 0 < z) (hz1 : z ≤ 1) : 19 ≤ s * t / (s + t) / (z * z) := by
  have zz := mul_pos' hz hz
  have z1 := Noise.mul_le_mul4 (Std.le_of_lt hz) hz1 (Std.le_of_lt hz) hz1
  have st := mul_nonneg' (a := s - 38) (b := t - 38) (by grind) (by grind)
  have a : 19 / 1 ≤ s * t / (s + t) := kn_div_le (by grind) (by grind) (by grind)
  have b : 19 / 1 ≤ s * t / (s + t) / (z * z) := kn_div_le (by grind) zz (by grind)
  grind

theorem coord (hp : p.Ok L) (hw : WideT p L t) {h : ℝ} (h0 : 0 < h) (hz1 : sc p L * h ≤ 1) (K : Nat) (ci Z : Int) :
    E1 h K (fun a => p.ker h K (h * (a : ℝ)) (h * (ci : ℝ)) * DG (t0 p L t) (sc p L * (h * (a : ℝ))) Z)
      ≤ k2 * DG (ofRat t) (sc p L * (h * (ci : ℝ))) Z := by
  have s0 := sc_pos hp
  have hz := mul_pos' s0 h0
  have s2 := s_ge hp
  have tg := t0_ge hp hw
  have bg := big s2 tg hz hz1
  have bl := blur_le_DG (s := sc p L * sc p L * p.bb) (t := t0 p L t) (by grind) (by grind) hz (e := 1 / 2 ^ 513)
    (by grind) (eps_small' (by grind)) (eps_small' bg) (sc p L * (h * (ci : ℝ))) Z
  have hs := ((blurThen_hasSum (s := sc p L * sc p L * p.bb) (t := t0 p L t) (by grind) (by grind) hz (sc p L * (h * (ci : ℝ))) Z).ub.inj
    (T := All) (fun a : Int => a - ci) (fun _ _ => trivial) (fun _ _ _ _ e => by omega)).symSum_le K
  have e1 : sc p L * sc p L * p.bb / (sc p L * h * (sc p L * h)) = p.bb / (h * h) := by
    have : sc p L ≠ 0 := by grind
    have : h ≠ 0 := by grind
    grind
  have e2 : E1 h K (fun a => p.ker h K (h * (a : ℝ)) (h * (ci : ℝ)) * DG (t0 p L t) (sc p L * (h * (a : ℝ))) Z)
      = symSum K (fun a => DG (sc p L * sc p L * p.bb / (sc p L * h * (sc p L * h))) 0 (a - ci) *
          DG (t0 p L t) (sc p L * (h * (ci : ℝ)) + sc p L * h * ((a - ci : Int) : ℝ)) Z) := by
    unfold E1 symSum
    rw [Field.div_eq_mul_inv, ← sumTo_mul_right]
    refine sumTo_congr (fun n _ => ?_)
    generalize (n : Int) - K = a
    dsimp only
    rw [e1, ← Part.weight_ker hp h0 K a ci, Ring.intCast_sub,
      show sc p L * (h * (ci : ℝ)) + sc p L * h * ((a : ℝ) - (ci : ℝ)) = sc p L * (h * (a : ℝ)) by grind, Field.div_eq_mul_inv]
    grind
  rw [e2]
  refine Std.le_trans hs ?_
  rw [show sc p L * sc p L * p.bb + t0 p L t = ofRat t by unfold t0; grind] at bl
  have dp := DG_pos (t_pos hp hw) (sc p L * (h * (ci : ℝ))) Z
  generalize DG (ofRat t) (sc p L * (h * (ci : ℝ))) Z = d at *
  generalize blurThen _ _ _ _ _ = w at *
  apply Noise.le_of_mul_le (c := (1 : ℝ) - 1 / 2 ^ 513) (by grind)
  unfold k2
  grind

theorem d_pos (h : p.Ok L) : 0 < p.d := by have := h.size.2.2.1; unfold Part.d; omega
theorem idx {B j u : Nat} (hu : u < B) : (B * j + u) / B = j ∧ (B * j + u) % B = u :=
  ⟨by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hu]; rfl, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hu]⟩
/-- A product over attempts as a product over coordinates. -/
theorem flat (B m : Nat) (on : Nat → Bool) (g : Nat → Nat → ℝ) :
    prodTo m (fun a => if on a then prodTo B (g a) else 1) = prodTo (m * B) fun i => if on (i / B) then g (i / B) (i % B) else 1 := by
  rw [prodTo_mul_index]
  refine prodTo_congr (fun a _ => ?_)
  cases ho : on a with
  | false =>
    refine Eq.symm (Eq.trans (prodTo_congr (g := fun _ => 1) (fun u hu => ?_)) (prodTo_one _))
    show (if on ((B * a + u) / B) then _ else _) = _
    rw [(idx hu).1, ho]; rfl
  | true => exact prodTo_congr (fun u hu => by rw [(idx hu).1, ho, (idx hu).2]; rfl)
/-- The mean of a product over coordinates. -/
theorem EA_flat (h : ℝ) (K B m : Nat) (on : Nat → Bool) (g : Nat → Nat → Int → ℝ) :
    EA h K (m * B) (fun k => prodTo m fun a => if on a then prodTo B (fun u => g a u (k (B * a + u))) else 1)
      = prodTo m fun a => if on a then prodTo B (fun u => E1 h K (g a u)) else 1 := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · simp only [prodTo_zero, ite_self, prodTo_one]; exact (mean_EA _ _ _).const _
  have e : ∀ k : Nat → Int, (prodTo m fun a => if on a then prodTo B (fun u => g a u (k (B * a + u))) else 1)
      = prodTo (m * B) fun i => (fun i z => if on (i / B) then g (i / B) (i % B) z else 1) i (k i) := fun k => by
    rw [flat]; exact prodTo_congr (fun i _ => by dsimp only; rw [Nat.div_add_mod])
  rw [funext e, flat]
  unfold EA
  rw [vecE_prod (mean_E1 _ _).toLinExp 0 (m * B) (fun i z => if on (i / B) then g (i / B) (i % B) z else 1)]
  refine prodTo_congr (fun i _ => ?_)
  split
  · rfl
  · exact (mean_E1 _ _).const _

theorem part_kernel (hp : p.Ok L) (hw : WideT p L t) {N : Nat} (hz : sc p L * (p.gr L).h N ≤ 1) (on : Nat → Bool)
    (c : Nat → Nat → ℝ) (hc : ∀ a i, ∃ ci : Int, c a i = (p.gr L).h N * (ci : ℝ)) (Z : Nat → Nat → Int) :
    EA ((p.gr L).h N) ((p.gr L).K N) p.n (fun k => prodTo 32 fun a => if on a then p.Kb L N a (pt ((p.gr L).h N) k) (c a) *
        prodTo p.d (fun u => DG (t0 p L t) (sc p L * ((p.gr L).h N * (k (p.d * a + u) : ℝ))) (Z a u)) else 1)
      ≤ k2 ^ p.n * prodTo 32 fun a => if on a then prodTo p.d (fun u => DG (ofRat t) (sc p L * c a (p.d * a + u)) (Z a u)) else 1 := by
  have h0 := (p.gr L).pos N
  have e := EA_flat ((p.gr L).h N) ((p.gr L).K N) p.d 32 on (fun a u z =>
    p.ker ((p.gr L).h N) ((p.gr L).K N) ((p.gr L).h N * (z : ℝ)) (c a (p.d * a + u)) *
      DG (t0 p L t) (sc p L * ((p.gr L).h N * (z : ℝ))) (Z a u))
  simp only [prodTo_mul] at e
  refine Std.le_trans (Std.le_of_eq e) ?_
  rw [show p.n = p.d * 32 from Nat.mul_comm _ _, Noise.pow_mul', ← prodTo_const 32, ← prodTo_mul]
  have nn : ∀ a u, 0 ≤ E1 ((p.gr L).h N) ((p.gr L).K N) (fun z : Int =>
      p.ker ((p.gr L).h N) ((p.gr L).K N) ((p.gr L).h N * (z : ℝ)) (c a (p.d * a + u)) *
      DG (t0 p L t) (sc p L * ((p.gr L).h N * (z : ℝ))) (Z a u)) := fun a u =>
    (Pos.of_mean (mean_E1 _ _)).nonneg (fun z => Std.le_of_lt (mul_pos' (Part.ker_pos hp h0 _ _ _) (DG_pos (t0_pos hp hw) _ _)))
  refine prodTo_le (fun a _ => ?_) (fun a _ => ?_)
  · split
    · exact prodTo_nonneg (fun u _ => nn a u)
    · grind
  · split
    · rw [← prodTo_const, ← prodTo_mul]
      refine prodTo_le (fun u _ => nn a u) (fun u _ => ?_)
      obtain ⟨ci, hci⟩ := hc a (p.d * a + u)
      rw [hci]; exact coord hp hw h0 hz _ ci _
    · have := Noise.one_le_pow' one_le_k2 p.d; grind

theorem ev_step (hp : p.Ok L) : Ev fun N => sc p L * (p.gr L).h N ≤ 1 := by
  have s := sc_pos hp
  refine ((p.gr L).fine (sc p L)⁻¹ (Noise.inv_pos' s)).mono (fun N hN => ?_)
  have := mul_le_left (Std.le_of_lt s) hN
  rwa [Field.mul_inv_cancel (by grind)] at this

theorem ev_one (hp : p.Ok L) (x : ℝ) {e : ℝ} (he : 0 < e) : Ev fun N =>
    1 - e ≤ E1 ((p.gr L).h N) ((p.gr L).K N) fun a => p.ker ((p.gr L).h N) ((p.gr L).K N) ((p.gr L).h N * (a : ℝ)) x := by
  have b : 0 < p.bb := by have := (Part.r2_range hp).2; unfold Part.bb; grind
  have l := Part.lim_ker hp (p.gr L) ((p.gr L).lim_mass b x)
  simp only [Semiring.mul_one] at l
  exact lim_ev_ge l (by grind)

/-- The kernels around the centres keep nearly all their mass on the grid. -/
theorem part_mass (hp : p.Ok L) (ν : Bool → Nat → Int) (C : Nat) {ε : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) : Ev fun N =>
    ∀ (on ch : Nat → Bool) x, Bdd p.n C x → 1 - ε ≤ EA ((p.gr L).h N) ((p.gr L).K N) p.n fun k =>
      prodTo 32 fun a => if on a then p.Kb L N a (pt ((p.gr L).h N) k) (p.ctr L (ν (ch a)) x) else 1 := by
  have he : 0 < ε / 65536 := by grind
  have a : ∀ j, _ := fun j => ev_forall_lt p.n (fun i _ => ev_forall_int C (fun z _ =>
    ev_one hp (p.ctr L (ν j) (fun _ => z) i) he))
  refine ((a false).and (a true)).mono (fun N hN on ch x hx => ?_)
  have e := EA_flat ((p.gr L).h N) ((p.gr L).K N) p.d 32 on (fun a u z =>
    p.ker ((p.gr L).h N) ((p.gr L).K N) ((p.gr L).h N * (z : ℝ)) (p.ctr L (ν (ch a)) x (p.d * a + u)))
  refine Std.le_trans ?_ (Std.le_of_eq e.symm)
  have q := one_sub_pow_ge (Std.le_of_lt he) (by grind) p.n
  have n1 := Noise.cast_le (K := ℝ) (Part.n_range hp).2
  rw [Noise.cast_lit 65536] at n1
  have n2 := mul_le_right (Std.le_of_lt he) n1
  refine Std.le_trans (by grind) (Std.le_trans q ?_)
  have z0 : (0 : ℝ) ≤ 1 - ε / 65536 := by grind
  rw [show p.n = p.d * 32 from Nat.mul_comm _ _, Noise.pow_mul', ← prodTo_const 32]
  refine prodTo_le (fun _ _ => pow_nonneg' z0 _) (fun a ha => ?_)
  split
  · rw [← prodTo_const]
    refine prodTo_le (fun _ _ => z0) (fun u hu => ?_)
    have hi : p.d * a + u < p.n := by
      have := Nat.mul_le_mul_left p.d (show a + 1 ≤ 32 by omega)
      unfold Part.n; rw [Nat.mul_add] at this; omega
    cases ch a
    · exact hN.1 _ hi _ (hx.2 _)
    · exact hN.2 _ hi _ (hx.2 _)
  · have := pow_le_pow_left' z0 (show 1 - ε / 65536 ≤ 1 by grind) p.d
    rwa [Semiring.one_pow] at this

theorem sc_xh (hp : p.Ok L) (x : Nat → Int) (i : Nat) : sc p L * p.xh L x i = ((ql p * x i : Int) : ℝ) := by
  have := sv_pos hp
  have : p.sv L ≠ 0 := by grind
  unfold sc Part.xh; rw [Ring.intCast_mul]; grind
theorem sc_ctr (hp : p.Ok L) (ν x : Nat → Int) (i : Nat) (w : Int) (hν : ν i = p.G * w) :
    sc p L * p.ctr L ν x i = ((ql p * x i + 𝐩 * w : Int) : ℝ) := by
  have g := qG hp
  have s0 := sv_pos hp
  have s1 : p.sv L ≠ 0 := by grind
  have r1 : p.r2 ≠ 0 := by have := (Part.r2_range hp).1; grind
  unfold Part.ctr
  rw [Semiring.left_distrib, sc_xh hp, Ring.intCast_add]
  congr 1
  unfold sc Part.dh
  rw [hν, Ring.intCast_mul, Ring.intCast_mul, Ring.intCast_natCast,
    show ((16291530649 : Int) : ℝ) = 16291530649 from Ring.intCast_ofNat _]
  generalize ((ql p : Int) : ℝ) = Q at *
  generalize ((w : Int) : ℝ) = W at *
  generalize (p.G : ℝ) = G at *
  have : Q * p.sv L * (p.r2 * (G * W * (16291530649 / 16291530648) / (p.sv L * p.r2)))
      = (Q * G) * W * (16291530649 / 16291530648) := by grind
  rw [this, g]; grind

noncomputable def k3 : ℝ := 1 + 1 / 2 ^ 180
theorem one_le_k3 : 1 ≤ k3 := by unfold k3; grind
theorem DG_le_rat (g : 2 ^ 90 ≤ ofRat t) {k : Int} (hk : k.natAbs ≤ 2 ^ 72) :
    DG (ofRat t) 0 k ≤ k3 * pm (ratGauss (1 / (2 * t)) (2 ^ 72)) k := by
  have e : ofRat (1 / (2 * t)) = 1 / (2 * ofRat t) := by rw [Real.ofRat_div, Real.ofRat_mul]; rfl
  have one : 2 * ofRat t * ofRat (1 / (2 * t)) = 1 := by
    rw [e]
    have : ofRat t ≠ 0 := by grind
    grind
  have X0 : (0 : ℝ) < ofRat (1 / (2 * t)) := by rw [e]; exact kn_div_pos (by grind) (by grind)
  generalize 1 / (2 * t) = x at *
  have X2 : ofRat x ≤ 1 / 2 ^ 90 := by
    have := mul_le_right (Std.le_of_lt X0) g; grind
  have x2 : 2 * x ≤ 1 := Real.ofRat_le.1 (by
    rw [Real.ofRat_mul]; show 2 * ofRat x ≤ 1; grind)
  have a := DG_le_ratGauss (t := ofRat t) (Real.ofRat_lt.1 X0) x2 one (2 ^ 72) hk
  refine Std.le_trans a (mul_le_right (pm_nonneg _ _) ?_)
  rw [Real.ofRat_add, Real.ofRat_mul]
  show 1 + ofRat x * ofRat x ≤ k3
  have := Noise.mul_le_mul4 (Std.le_of_lt X0) X2 (Std.le_of_lt X0) X2
  unfold k3; grind
end Lighter.Br
