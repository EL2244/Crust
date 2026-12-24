import Moulin.Proof.Lines.Rows.Dither
import Block.Signer.Proof.Chain.Blur
/-! # The calls on attempts at a fixed hash -/
open Common Shared.Games.Lifted Moulin.Proof.Lines Moulin.Proof.Lines.Chain Moulin.Proof.Lines.Box Moulin.Proof.Lines.Chain.Dither
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable [Moulin.Proof.Lines.Kit] [BlockSigner.Chain.Steer]
noncomputable section
namespace BlockSigner.Chain.Dith
open Classical Function Shared.Games
open scoped ENNReal
open Shared.Gauss (Chal)
open Shared.Gauss.Numbers (RealPair gaussAt coin)
open Moulin (Fp)
variable (C : Caps) (g : Bytes → Out) (s : Pair) (r : Row) (pk : PK) (T : Vec 6 Fq) (f : ℕ)

def pickAt (A : Mat) (set : Cover) (wt : Digits) (o : Fin 16 → Out) : Option Pick :=
  chosen f A wt (fun j => take 48 (o j)) fun j => sampleInBall (rd g set (take 48 (o j)))
def pickOf (A : Mat) (set : Cover) (mu : Bytes) (wt : Digits) : Option Pick :=
  pickAt g f A set wt fun j => rd g set (points f A mu wt j)
variable (m : Bytes) (aw : Fin 768 → Fp) (sh : Digits)
def real1 (τ : Attempt) (set : Cover) : PMF (Vec 6 Fq × Attempt × Cover) :=
  let w := image pk.A τ.y; let mu := muOf g pk m set
  PMF.pure (w, { τ with stage := .opened mu w (pickOf g f pk.A set mu (digits w aw sh)) }, set)
def split1 (τ : Attempt) (set : Cover) : PMF (Vec 6 Fq × Attempt × Cover) :=
  let mu := muOf g pk m set
  (unif (Vec 6 Fq)).map fun w => (w, { τ with stage := .opened mu w (pickOf g f pk.A set mu (digits w aw sh)) }, set)
def set1 (τ : Attempt) (set : Cover) : PMF (Vec 6 Fq × Attempt × Cover) :=
  let mu := muOf g pk m set
  (unif (Vec 6 Fq)).bind fun w => (unif (Fin 16 → Out)).map fun o =>
    let set' := Chain.written set f pk.A mu (digits w aw sh) o
    (w, { τ with stage := .opened mu w (pickOf g f pk.A set' mu (digits w aw sh)) }, set')
def early1 (τ : Attempt) (set : Cover) : PMF (Vec 6 Fq × Attempt × Cover) :=
  let mu := muOf g pk m set
  (unif (Fin 16 → Out)).bind fun o => let c j := sampleInBall (rd g set (take 48 (o j)))
    (gaussAt (width r.d1) (width r.d2) (centre r τ)).bind fun Z =>
      ((first c).elim (unif _) fun j => PMF.pure (image pk.A Z - scale (c j) T)).map fun w =>
        (w, { τ with y := Z, stage := .opened mu w (pickAt g f pk.A set (digits w aw sh) o) },
          Chain.written set f pk.A mu (digits w aw sh) o)
def onDraw (no : ℕ) : Ans Kit.Pub := fun x =>
  if Draws C x.1 no then (unif Kit.Pub).map fun p => (some p, ⟨x.1.blocks, x.1.mus, x.1.drawn ++ [(no, p)]⟩, x.2)
  else PMF.pure (none, x)
def form (blk : Kit.Pub → (Slot → Both Fp) → PMF (Slot → Attempt))
    (b1 : ℕ → Bytes → (Fin 768 → Fp) → Digits → Attempt → Cover → PMF (Vec 6 Fq × Attempt × Cover)) (b2 : Chal → Attempt → PMF Fp)
    (b3 : Attempt → Vec 6 Fq → Chal → Fp → PMF (Option (Vec 5 Fq))) : (u : Use) → Ans u.Value
  | .draw no => onDraw C no
  | .block no a => onBlock C no (blk · a)
  | .commit n i m aw sh => onTry n.unpair.1 i (first1 C (muOf g pk m) (b1 n.unpair.2 m aw sh))
  | .test no i c => onTry no i (second c (b2 c))
  | .release no i => onTry no i (third b3)
theorem fixed_steer (A : Mat) (set : Cover) (mu : Bytes) (wt : Digits) :
    fixed g (steer f (read set) A mu wt) = PMF.pure (pickOf g f A set mu wt) := by
  have e : fixed g (each 16 fun j => take 48 <$> read set (points f A mu wt j)) =
      PMF.pure fun j => take 48 (rd g set (points f A mu wt j)) :=
    fixed_each g fun j => by rw [fixed_map', Dither.fixed_read, PMF.pure_map]
  rw [steer, pickOf, pickAt, chosen]
  split_ifs
  · rfl
  · simp only [fixed_bind', e, fixed_balls, PMF.pure_bind]; rfl
variable (u : Use) (x : Attempts × Cover) (k : (keys x.1.blocks).Nodup)
include k
theorem real_form : ans (code C .real s r pk T) g u x =
    form C g pk (realBlock r) (real1 g pk) (real2 s r) (real3 s r) u x := by
  cases u with
  | block no a => exact Dither.real_form C g s r pk T (.block no a) x k
  | test no i c => exact Dither.real_form C g s r pk T (.test no i c) x k
  | release no i => exact Dither.real_form C g s r pk T (.release no i) x k
  | draw no =>
    refine ext_mean fun F => ?_
    simp only [ans, code, use, form, onDraw]
    split_ifs <;> simp only [fixed_map', fixed_sample', fixed_pure', mean_map, mean_pure, mean_pure', Option.map]
  | commit no i m aw sh =>
    obtain ⟨⟨l, mus, drawn⟩, set⟩ := x
    have back {no i τ} (h : getL l no i = some τ) : putL l no i τ = l := put_get k h
    refine ext_mean fun F => ?_
    simp only [ans, code, use, form, onTry, get_eq, put_eq]
    rcases h : getL l no.unpair.1 i with _ | ⟨x, gn, gr, a, e, y, _ | _ | _ | _⟩ <;> simp only [first1] <;> (try split_ifs) <;>
      simp only [fixed_map', fixed_bind', fixed_pure', Dither.fixed_digest, fixed_steer, mean_map, mean_bind, mean_pure, mean_pure',
        real1, Option.map, back, h]
omit k in
theorem draw_form (m : Mode) (hm : m ≠ .real) (no) : ans (code C m s r pk T) g (.draw no) x = onDraw C no x := by
  have e : code C m s r pk T (.draw no) x = simulate C r pk T (.draw no) x := by cases m <;> first | rfl | exact (hm rfl).elim
  obtain ⟨t, set⟩ := x
  refine ext_mean fun F => ?_
  simp only [ans, e, simulate, onDraw]
  split_ifs <;> simp only [fixed_map', fixed_sample', fixed_pure', mean_map, mean_pure, mean_pure', Option.map]
theorem split_form : ans (code C .split s r pk T) g u x =
    form C g pk made (split1 g pk) (fun _ _ => unif Fp) (split3 s r pk T) u x := by
  cases u with
  | block no a => exact Dither.split_form C g s r pk T (.block no a) x k
  | test no i c => exact Dither.split_form C g s r pk T (.test no i c) x k
  | release no i => exact Dither.split_form C g s r pk T (.release no i) x k
  | draw no => exact draw_form C g s r pk T x .split nofun no
  | commit no i m aw sh =>
    obtain ⟨⟨l, mus, drawn⟩, set⟩ := x
    have back {no i τ} (h : getL l no i = some τ) : putL l no i τ = l := put_get k h
    refine ext_mean fun F => ?_
    simp only [ans, code, late, reduceCtorEq, if_false, if_true, form, onTry, get_eq, put_eq]
    rcases h : getL l no.unpair.1 i with _ | ⟨x, gn, gr, a, e, y, _ | _ | _ | _⟩ <;> simp only [first1] <;> (try split_ifs) <;>
      simp only [fixed_bind', fixed_sample', fixed_pure', Dither.fixed_digest, fixed_steer, mean_map, mean_bind, mean_pure,
        mean_pure', mean_const, split1, back, h]
theorem set_form : ans (code C .set s r pk T) g u x =
    form C g pk made (set1 g pk) (fun _ _ => unif Fp) (set3 r pk T) u x := by
  cases u with
  | block no a => exact Dither.set_form C g s r pk T (.block no a) x k
  | test no i c => exact Dither.set_form C g s r pk T (.test no i c) x k
  | release no i => exact Dither.set_form C g s r pk T (.release no i) x k
  | draw no => exact draw_form C g s r pk T x .set nofun no
  | commit no i m aw sh =>
    obtain ⟨⟨l, mus, drawn⟩, set⟩ := x
    have back {no i τ} (h : getL l no i = some τ) : putL l no i τ = l := put_get k h
    refine ext_mean fun F => ?_
    simp only [ans, code, late, reduceCtorEq, if_false, if_true, form, onTry, get_eq, put_eq]
    rcases h : getL l no.unpair.1 i with _ | ⟨x, gn, gr, a, e, y, _ | _ | _ | _⟩ <;> simp only [first1] <;> (try split_ifs) <;>
      simp only [fixed_bind', fixed_sample', fixed_pure', Dither.fixed_digest, fixed_steer, mean_map, mean_bind, mean_pure,
        mean_pure', set1, back, h]
theorem first_form : ans (code C .first s r pk T) g u x =
    form C g pk made (early1 g r pk T) (fun _ _ => unif Fp) (early3 r) u x := by
  cases u with
  | block no a => exact Dither.first_form C g s r pk T (.block no a) x k
  | test no i c => exact Dither.first_form C g s r pk T (.test no i c) x k
  | release no i => exact Dither.first_form C g s r pk T (.release no i) x k
  | draw no => exact draw_form C g s r pk T x .first nofun no
  | commit no i m aw sh =>
    obtain ⟨⟨l, mus, drawn⟩, set⟩ := x
    have back {no i τ} (h : getL l no i = some τ) : putL l no i τ = l := put_get k h
    refine ext_mean fun F => ?_
    simp only [ans, code, simulate, form, onTry, get_eq, put_eq]
    rcases h : getL l no.unpair.1 i with _ | ⟨x, gn, gr, a, e, y, _ | _ | _ | _⟩ <;> simp only [first1] <;> (try split_ifs) <;>
      simp only [fixed_bind', fixed_sample', fixed_pure', Dither.fixed_digest, fixed_balls, fixed_elim, mean_map, mean_bind,
        mean_pure, mean_pure', early1, pickAt, back, h]
end BlockSigner.Chain.Dith
