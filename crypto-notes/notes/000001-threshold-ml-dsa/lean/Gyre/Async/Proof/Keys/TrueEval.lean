import Gyre.Async.Proof.Signing.TrueChain
import Gyre.Async.Statement.Game.Run
open Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] (p : Game.Setup L) (u : Public) (b : Blank)

def chunks (L : Type) [Field L] [Algebra Fq L] (b : Blank) : ℕ → V L := fun k => vec (b.chunk k)
def keyWires (ys : ℕ → V L) : Wire → V L | .key k => ys k | _ => 0
theorem onChunks_ev (ys : ℕ → V L) (φ : Sv) :
    (p.onChunks φ).ev ys = algebraMap Fq (V L) (Sc.ev (scal p.toSetup (keyWires ys)) φ) := by
  rw [← lift_ev]
  simp only [Form.ev, Setup.onChunks, LinearMap.comp_apply]
  congr 2
  funext w
  cases w <;> rfl
theorem sc_vec {n : ℕ} (v : Fin n → Fq) (c : Fin 3584) : p.sc ((vec v : V L) c) = nth v c := sc_alg _ _
theorem value_ev (y : ℕ) : Sc.ev (scal p.toSetup (keyWires (chunks L b))) (Game.value y) =
    (List.ofFn b.s1 ++ List.ofFn b.s2 ++ List.ofFn b.ω).getD y 0 := by
  have h : y % 1280 < 1280 := Nat.mod_lt _ (by norm_num)
  rw [Game.value, Sc.ev_coord]
  show p.sc ((vec (b.chunk (y / 1280)) : V L) _) = _
  rw [sc_vec, nth, dif_pos (by simp [Nat.mod_eq_of_lt (show y % 1280 < 3584 by omega)]; omega)]
  simp only [Blank.chunk, Fin.val_ofNat, Nat.mod_eq_of_lt (show y % 1280 < 14 * 256 by omega), Nat.div_add_mod]
theorem value_s1 (c : Fin (5 * 256)) : (List.ofFn b.s1 ++ List.ofFn b.s2 ++ List.ofFn b.ω).getD c 0 = b.s1 c := by
  rw [List.append_assoc, List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact c.2)]
  exact congrFun (getD_ofFn b.s1) c
theorem value_s2 (c : Fin (6 * 256)) : (List.ofFn b.s1 ++ List.ofFn b.s2 ++ List.ofFn b.ω).getD (1280 + c) 0 = b.s2 c := by
  rw [List.getD_append _ _ _ _ (by rw [List.length_append, List.length_ofFn, List.length_ofFn]; omega),
    List.getD_append_right _ _ _ _ (by rw [List.length_ofFn]; omega), List.length_ofFn,
    show 1280 + c.1 - 5 * 256 = c.1 by omega]
  exact congrFun (getD_ofFn b.s2) c
theorem value_omega (g : Fin 12) : (List.ofFn b.s1 ++ List.ofFn b.s2 ++ List.ofFn b.ω).getD (2816 + g) 0 = b.ω g := by
  rw [List.getD_append_right _ _ _ _ (by rw [List.length_append, List.length_ofFn, List.length_ofFn]; omega),
    List.length_append, List.length_ofFn, List.length_ofFn, show 2816 + g.1 - (5 * 256 + 6 * 256) = g.1 by omega]
  exact congrFun (getD_ofFn b.ω) g
theorem chunk_zero : b.chunk 0 = b.s1 := funext fun c => by
  rw [← value_s1 b c, Blank.chunk, Nat.mul_zero, Nat.zero_add]
theorem chunk_late {k : ℕ} (hk : 3 ≤ k) : chunks L b k = 0 := funext fun c => by
  show algebraMap Fq L (nth (b.chunk k) c) = 0
  unfold nth
  split_ifs
  · rw [Blank.chunk, List.getD_eq_default _ _ (by
      rw [List.length_append, List.length_append, List.length_ofFn, List.length_ofFn, List.length_ofFn]; omega), map_zero]
  · exact map_zero _
theorem tee_ev (A : Arith.Mat) (i : Fin (6 * 256)) : Sc.ev (scal p.toSetup (keyWires (chunks L b)))
    ((A.app (fun c => Game.value c) + fun c : Fin (6 * 256) => Game.value (1280 + c)) i) = (A.app b.s1 + b.s2) i := by
  rw [Pi.add_apply, Pi.add_apply, map_add, value_ev, value_s2, Arith.Mat.app, Arith.Mat.app, map_sum]
  refine congrArg (· + b.s2 i) (Finset.sum_congr rfl fun j _ => ?_)
  rw [ringMul_map]
  exact congrArg (Arith.ringMul _ · _ _) (funext fun c => (value_ev p b c).trans (value_s1 b c))
variable {p u} {H : Bytes → Common.Out} {c : Ctx Fq (V L) ℕ} (hc : c.circ = p.circuit u H)
include hc
theorem omegaOn_eq : c.omegaOn (chunks L b) = lifted (List.ofFn b.ω) := by
  have e : c.circ.omega = (List.range 12).map fun g => p.onChunks (Game.value (2816 + g)) := by rw [hc]; rfl
  rw [Ctx.omegaOn, e, List.map_map]
  refine List.ext_getElem (by simp [lifted]) fun i h1 _ => ?_
  have hi : i < 12 := by simpa using h1
  simp only [lifted, List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp, onChunks_ev, value_ev]
  exact congrArg _ (value_omega b ⟨i, hi⟩)
theorem teeOn_eq (xs : List (V L)) :
    c.teeOn xs (chunks L b) = lifted (List.ofFn ((u.key (p.omegaOf xs) 0).A.app b.s1 + b.s2)) := by
  rw [Ctx.teeOn, hc, lifted, List.map_ofFn]
  simp only [Setup.circuit, Plan.circ, Setup.whole]
  rw [List.map_ofFn]
  refine congrArg List.ofFn (funext fun i => ?_)
  exact (onChunks_ev p _ _).trans (congrArg _ (tee_ev p b _ i))
omit hc in
theorem scalars_getD (f : ℕ) {n : ℕ} (v : Fin n → Fq) (i : Fin n) :
    (p.scalars (padded f (lifted (List.ofFn v) : List (V L)))).getD i 0 = v i := by
  obtain ⟨r, e⟩ := scalars_padded (p := p.toSetup) f (List.ofFn v)
  rw [← e, List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact i.2)]
  exact congrFun (getD_ofFn v) i
theorem omegaOf_eq (f : ℕ) : p.omegaOf (padded f (c.omegaOn (chunks L b))) = b.ω := funext fun i => by
  rw [omegaOn_eq b hc]; exact scalars_getD f b.ω i
theorem tee_key (f : ℕ) : c.teeOn (padded f (c.omegaOn (chunks L b))) (chunks L b) = lifted (List.ofFn (b.key u).t) := by
  rw [teeOn_eq b hc, omegaOf_eq b hc]; rfl
theorem keyAt_eq {s : Sd L} {f : ℕ} (h : s.key = some (c.keyOn f (chunks L b))) : p.keyAt u s = b.key u := by
  have e (xs ts) : c.circ.key xs ts = (vec fun i => ((u.2.1 (p.omegaOf xs) i).val : Fq),
      vec fun i : Fin 1536 => (p.scalars ts).getD i 0) := by rw [hc]; rfl
  have n1 {n : ℕ} (v : Fin n → Fq) (i : Fin n) (hn : n ≤ 3584) : p.sc (nth (vec v : V L) i) = v i := by
    rw [nth, dif_pos (by omega), sc_vec, nth, dif_pos i.2]
  rw [Ctx.keyOn, e, tee_key b hc, omegaOf_eq b hc] at h
  have r : (fun i => Fin.ofNat 256 (p.sc (nth (vec fun i => ((u.2.1 b.ω i).val : Fq) : V L) i.val)).val : Game.Rho) = u.2.1 b.ω :=
    funext fun i => by
      rw [n1 _ i (by norm_num), ZMod.val_cast_of_lt (lt_trans (u.2.1 b.ω i).2 (by norm_num [q]))]
      exact Fin.ext (Nat.mod_eq_of_lt (u.2.1 b.ω i).2)
  simp only [Setup.keyAt, h, Option.getD_some, r]
  refine congrArg (Key.mk _ _) (funext fun i => ?_)
  exact (n1 (n := 1536) _ i (by norm_num)).trans (scalars_getD f _ i)
end Gyre.Async.Coupling
