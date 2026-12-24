import TableFilling.Frame
/-! The circuit of one pass: tail, copy of the flag, back to time τ, walk. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace TableFilling
open Classical

variable {E P B M N : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [Fintype B] [Fintype M] [Fintype N]
/-- The four-valued register, the clock, the tail's ancillas; then the counter and the copies. -/
abbrev Inner (T : ℕ) (N E : Type) := Reg (Fin 4) (Reg (Fin (T + 1)) (Reg N E))
instance {T : ℕ} : NormedAddCommGroup (Inner T N E) := inferInstance
instance {T : ℕ} : InnerProductSpace ℂ (Inner T N E) := inferInstance
instance {T : ℕ} : FiniteDimensional ℂ (Inner T N E) := inferInstance
abbrev Work (T L : ℕ) (C N E : Type) := Reg C (Reg (Fin (L + 1)) (Inner T N E))
instance {T L : ℕ} : NormedAddCommGroup (Work T L B N E) := inferInstance
instance {T L : ℕ} : InnerProductSpace ℂ (Work T L B N E) := inferInstance
instance {T L : ℕ} : FiniteDimensional ℂ (Work T L B N E) := inferInstance

theorem cflip_ket (Q : E →ₗ[ℂ] E) (y : E) (f) : cflip Q (Arg.ket false y) f = if f = true then Q y else y - Q y := by
  cases f <;> simp [cflip_ap, ket_ap]
theorem ctl_ket (W : E →ₗ[ℂ] E) (D : Reg Bool E →ₗ[ℂ] Reg Bool E) (y k k' f) :
    (blk (fun c => blk fun f => if c = true ∧ f = true then W else 1) * amp D :
      Reg Bool (Reg Bool E) →ₗ[ℂ] Reg Bool (Reg Bool E)) (Arg.ket k y) k' f
      = if k' = k then (if k = true ∧ f = true then W else 1) (D y f) else 0 := by
  rw [Module.End.mul_apply, ket_amp, blk_ap, blk_ap, ket_ap]
  by_cases e : k' = k <;> simp [e]
theorem chain_ap (W X Z : E →ₗ[ℂ] E) (D : Reg Bool E →ₗ[ℂ] Reg Bool E) (y f) :
    (amp W * (D * (amp X * amp Z)) : Reg Bool E →ₗ[ℂ] Reg Bool E) (Arg.ket false y) f = W (D (amp X (Arg.ket false (Z y))) f) := by
  rw [← ket_amp]; rfl

namespace Tail
variable {T0 T : ℕ} {won : P → B → E →ₗ[ℂ] E} (Y : Tail T0 T won N) (step : P → ℕ → E →ₗ[ℂ] E) (L : ℕ) (A g : ℝ)
  (Q : B → E →ₗ[ℂ] E)
/-- Copies, counter, |𝗏⟩, clock and clean ancillas. -/
def load (v : B × M → E →ₗ[ℂ] Reg (Fin (T + 1)) E) : E →ₗ[ℂ] Work T L (B × M) N E :=
  col fun c => counter L A ∘ₗ prep g ∘ₗ amp (Arg.ket Y.zero) ∘ₗ v c
def fwd (a n : ℕ) (u : P) : Work T L (B × M) N E →ₗ[ℂ] Work T L (B × M) N E :=
  blk fun c => amp (amp (amp (run (Y.U step u c.1) a n)))
def bwd (u : P) : Work T L (B × M) N E →ₗ[ℂ] Work T L (B × M) N E :=
  blk fun c => amp (amp (blk fun t : Fin (T + 1) => (run (Y.U step u c.1) t (T - t))†))
def walk (u : P) : Work T L (B × M) N E →ₗ[ℂ] Work T L (B × M) N E :=
  blk fun c => blk fun n : Fin (L + 1) => Y.turn step g (Q c.1) u c.1 ^ n.1 * (Y.turn step g (Q c.1) u c.1)† ^ (L - n)
def copy : Reg Bool (Work T L (B × M) N E) →ₗ[ℂ] Reg Bool (Work T L (B × M) N E) := cflip (amp (amp (amp (amp (lamp Y.fl)))))
def mid (u : P) : Reg Bool (Work T L (B × M) N E) →ₗ[ℂ] Reg Bool (Work T L (B × M) N E) :=
  amp (Y.bwd (M := M) step L u) * (Y.copy (M := M) L * amp (Y.fwd (M := M) step L T0 (T - T0) u))
/-- One pass, on a control bit, a flag and the work space. -/
def pass (u : P) : Reg Bool (Reg Bool (Work T L (B × M) N E)) →ₗ[ℂ] Reg Bool (Reg Bool (Work T L (B × M) N E)) :=
  blk (fun c => blk fun f => if c = true ∧ f = true then Y.walk (M := M) step L g Q u else 1) *
    amp (Y.mid (M := M) step L u)
/-- The start: the prover, a free step C, the tail, the copy, the tail undone. -/
def first (C : Work T L (B × M) N E →ₗ[ℂ] Work T L (B × M) N E) (u : P) :
    Reg Bool (Work T L (B × M) N E) →ₗ[ℂ] Reg Bool (Work T L (B × M) N E) :=
  amp (Y.fwd step L T0 (T - T0) u)† * (Y.copy L * (amp (Y.fwd step L T0 (T - T0) u) * amp (C * Y.fwd step L 0 T0 u)))
variable {step L A g Q} (hs : ∀ u t, Uni (step u t)) (hT : T0 ≤ T) (hw : ∀ u b, Proj (won u b)) (g0 : 0 ≤ g) (g1 : g ≤ 0.001)
  (hQ : ∀ b, Proj (Q b)) (hL : 0 < L)
theorem copy_uni : Uni (Y.copy (M := M) L) :=
  cflip_uni (blk_proj fun _ => blk_proj fun _ => blk_proj fun _ => blk_proj fun _ => Y.lamp_proj)
theorem idleW : One (Y.steps step) fun _ => (1 : Work T L (B × M) N E →ₗ[ℂ] _) :=
  One.blk fun _ => One.blk fun _ => One.blk fun _ => One.blk fun _ => Y.idle
theorem fwd_many {a n : ℕ} (h : a + n ≤ T) : Many (Y.steps step) n (Y.fwd (M := M) step L a n) :=
  Many.blk fun c => Many.blk fun _ => Many.blk fun _ => Many.blk fun _ => Many.run a n fun i hi => Y.one_U c.1 (by omega)
theorem bwd_many : Many (Y.steps step) T (Y.bwd (M := M) step L) :=
  Many.blk fun c => Many.blk fun _ => Many.blk fun _ => Many.blk fun t =>
    (Many.run t.1 (T - t) fun i hi => Y.one_U c.1 (by omega)).adj.more Y.idle (Nat.sub_le _ _)
include hT in
theorem first_many {C : Work T L (B × M) N E →ₗ[ℂ] _} (hC : ∀ x, ‖C x‖ ^ 2 ≤ ‖x‖ ^ 2) :
    Many (Y.steps step) (2 * T) (Y.first step L C) :=
  ((Many.blk fun _ => (Y.fwd_many (by omega)).adj).mul ((Many.free fun x => (Y.copy_uni.norm x).le).mul
    ((Many.blk fun _ => Y.fwd_many (by omega)).mul (Many.blk fun _ => (Many.free hC).mul (Y.fwd_many (by omega)))))).more
    (One.blk fun _ => Y.idleW) (by omega)
include g0 g1 hL in
theorem load_norm (v : B × M → E →ₗ[ℂ] Reg (Fin (T + 1)) E) (x) : ‖Y.load L A g v x‖ ^ 2 = ∑ c, ‖v c x‖ ^ 2 := by
  simp only [load, col_norm, comp_apply, iso_norm (counter_iso hL A), iso_norm (prep_iso g0 g1), amp_norm (ket_norm (E := E) Y.zero)]
theorem deep (K : Reg (Fin (T + 1)) (Reg N E) →ₗ[ℂ] Reg (Fin (T + 1)) (Reg N E)) (z) :
    amp (amp K) (counter L A (prep g z)) = counter L A (prep g (K z)) :=
  (col_amp _ _ _).trans (congrArg _ (col_amp _ _ _))
theorem fwd_load (c0 : B × M) (h : E →ₗ[ℂ] Reg (Fin (T + 1)) E) (k : ∀ X x, amp X (h x) = h (X x)) (u x) :
    Y.fwd step L 0 T0 u (Y.load L A g (fun c => if c = c0 then h else 0) x)
      = Y.load L A g (fun c => if c = c0 then h else 0) (run (step u) 0 T0 x) := by
  ext1 c
  refine (deep _ _).trans (congrArg (fun z => counter L A (prep g z)) ?_)
  by_cases e : c = c0
  · simp only [if_pos e, comp_apply]
    ext1 t; rw [← k]; exact Y.early u c.1 T0 le_rfl _
  · simp [e]
include g0 g1 hQ in
theorem walk_many : Many (Y.steps step) L (Y.walk (M := M) step L g Q) :=
  Many.blk fun c => Many.blk fun n => (((Y.turn_one g0 g1 (hQ c.1) c.1).pow n).mul
    ((Y.turn_one g0 g1 (hQ c.1) c.1).adj.pow (L - n))).more (One.blk fun _ => One.blk fun _ => Y.idle)
      (by have := n.2; omega)
include hT in
theorem mid_many : Many (Y.steps step) (T - T0 + 0 + T) (Y.mid (M := M) step L) :=
  (Many.blk fun _ => Y.bwd_many).mul ((Many.free fun x => (Y.copy_uni.norm x).le).mul
    (Many.blk fun _ => Y.fwd_many (by omega)))
include hT g0 g1 hQ in
theorem pass_many : Many (Y.steps step) (2 * T + L) (Y.pass (M := M) step L g Q) :=
  ((Many.blk fun c => Many.blk fun f => show Many _ L fun u => if c = true ∧ f = true then Y.walk (M := M) step L g Q u else 1 by
      split_ifs; exacts [Y.walk_many g0 g1 hQ, (Many.free fun _ => le_rfl).more Y.idleW (Nat.zero_le _)]).mul
    (Many.blk fun _ => Y.mid_many hT)).more (One.blk fun _ => One.blk fun _ => Y.idleW) (by omega)
include hs
theorem fwd_uni (a n u) : Uni (Y.fwd (M := M) step L a n u) :=
  uni_blk fun c => uni_blk fun _ => uni_blk fun _ => uni_blk fun _ => run_uni' (Y.U_uni hs u c.1) _ _
theorem first_uni {C : Work T L (B × M) N E →ₗ[ℂ] _} (hC : Uni C) (u) : Uni (Y.first step L C u) :=
  (uni_blk fun _ => (Y.fwd_uni hs _ _ u).adj).mul (Y.copy_uni.mul ((uni_blk fun _ => Y.fwd_uni hs _ _ u).mul
    (uni_blk fun _ => hC.mul (Y.fwd_uni hs _ _ u))))
theorem bwd_uni (u) : Uni (Y.bwd (M := M) step L u) :=
  uni_blk fun c => uni_blk fun _ => uni_blk fun _ => uni_blk fun _ => (run_uni' (Y.U_uni hs u c.1) _ _).adj
theorem mid_uni (u) : Uni (Y.mid (M := M) step L u) :=
  (uni_blk fun _ => Y.bwd_uni hs u).mul (Y.copy_uni.mul (uni_blk fun _ => Y.fwd_uni hs _ _ u))
include g0 g1 hQ in
theorem walk_uni (u) : Uni (Y.walk (M := M) step L g Q u) := uni_blk fun c => uni_blk fun _ =>
  ((Y.turn_uni hs g0 g1 (hQ c.1) u c.1).pow _).mul ((Y.turn_uni hs g0 g1 (hQ c.1) u c.1).adj.pow _)
include g0 g1 hQ in
theorem pass_uni (u) : Uni (Y.pass (M := M) step L g Q u) :=
  (uni_blk fun _ => uni_blk fun _ => by split_ifs; exacts [Y.walk_uni hs g0 g1 hQ u, Uni.one]).mul (uni_blk fun _ => Y.mid_uni hs u)
include hT
theorem copied (v : B × M → E →ₗ[ℂ] Reg (Fin (T + 1)) E) (u x f c) :
    Y.copy L (amp (Y.fwd step L T0 (T - T0) u) (Arg.ket false (Y.load L A g v x))) f c = counter L A (prep g
      (amp (Y.at' step u c.1 T) (amp (if f = true then won u c.1 else 1 - won u c.1) (v c x)))) := by
  have a : Y.fwd step L T0 (T - T0) u (Y.load L A g v x) c = counter L A (prep g (amp (Y.at' step u c.1 T) (v c x))) :=
    (deep _ _).trans (congrArg (fun z => counter L A (prep g z)) (by ext1 t; exact (Y.at_top hs hT u c.1 _).symm))
  have b : amp (amp (amp (lamp Y.fl))) (Y.fwd step L T0 (T - T0) u (Y.load L A g v x) c)
      = counter L A (prep g (amp (Y.at' step u c.1 T) (amp (won u c.1) (v c x)))) := by
    rw [a]; exact (deep _ _).trans (congrArg (fun z => counter L A (prep g z)) (by ext1 t; exact Y.lamp_top hs hT u c.1 _))
  rw [ket_amp, copy, cflip_ket]
  split_ifs
  · exact b
  · rw [PiLp.sub_apply, amp_ap, b, a, ← map_sub, ← map_sub, ← map_sub]; rfl
theorem first_load {C : Work T L (B × M) N E →ₗ[ℂ] _} (v : B × M → E →ₗ[ℂ] Reg (Fin (T + 1)) E) (u) {y x}
    (h : C (Y.fwd step L 0 T0 u y) = Y.load L A g v x) (f c) : Y.first step L C u (Arg.ket false y) f c = counter L A (prep g
      (amp (Arg.ket Y.zero) (amp (if f = true then won u c.1 else 1 - won u c.1) (v c x)))) := by
  rw [first, chain_ap, Module.End.mul_apply, h, fwd, adj_blk, blk_ap, ← fwd, Y.copied hs hT, adj_amp, adj_amp, adj_amp, deep]
  refine congrArg (fun z => counter L A (prep g z)) ?_
  generalize amp (if f = true then won u c.1 else 1 - won u c.1) (v c x) = z
  ext1 t
  show (run (Y.U step u c.1) T0 (T - T0))† (Y.at' step u c.1 T (z t)) = Arg.ket Y.zero (z t)
  rw [Y.at_top hs hT]
  exact LinearMap.congr_fun (run_uni' (Y.U_uni hs u c.1) T0 (T - T0)).left _
theorem pass_load (v : B × M → E →ₗ[ℂ] Reg (Fin (T + 1)) E) (u x k k' f c) :
    Y.pass step L g Q u (Arg.ket k (Arg.ket false (Y.load L A g v x))) k' f c = if k' = k then
      (if k = true ∧ f = true then blk fun n : Fin (L + 1) =>
        Y.turn step g (Q c.1) u c.1 ^ n.1 * (Y.turn step g (Q c.1) u c.1)† ^ (L - n) else 1) (counter L A (prep g
      (Y.frame step u c.1 (amp (if f = true then won u c.1 else 1 - won u c.1) (v c x))))) else 0 := by
  rw [pass, ctl_ket]
  by_cases e : k' = k
  swap; · rw [if_neg e, if_neg e]; rfl
  have a : Y.mid step L u (Arg.ket false (Y.load L A g v x)) f c
      = counter L A (prep g (Y.frame step u c.1 (amp (if f = true then won u c.1 else 1 - won u c.1) (v c x)))) := by
    refine (congrArg (amp (amp (blk fun t : Fin (T + 1) => (run (Y.U step u c.1) t (T - t))†)))
      (Y.copied hs hT v u x f c)).trans ((deep _ _).trans ?_)
    exact congrArg (fun z => counter L A (prep g z)) (by ext1 t; exact Y.back hs hT u c.1 t _)
  rw [if_pos e, if_pos e, ← a]
  split_ifs <;> rfl
end Tail

end TableFilling
