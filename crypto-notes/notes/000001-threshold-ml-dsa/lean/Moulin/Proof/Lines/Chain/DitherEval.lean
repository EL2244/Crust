import Moulin.Proof.Lines.Chain.DitherStep
import Moulin.Proof.Lines.Chain.Plan
open Common Shared.Games.Lifted
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Chain.Dither
open Classical Function Shared.Games Common Moulin.Proof.Lines.Box
open scoped ENNReal
open Shared.Gauss (Chal)
open Shared.Gauss.Numbers (RealPair gaussAt coin)
variable (C : Caps) (g : Bytes → Out) (s : Pair) (r : Row) (pk : PK) (T : Vec 6 Fq)

def rd (set : Cover) (y : Bytes) : Out := (set y).getD (g y)
def muOf (m : Bytes) (set : Cover) : Bytes := take 64 (rd g set (take 64 (rd g set pk.encode) ++ m))
def pickAt (A : Mat) (set : Cover) (wt : Digits) (o : Fin 16 → Out) : Option Pick :=
  let c j := sampleInBall (rd g set (take 48 (o j)))
  (first c).map fun j => ⟨least r A wt j, take 48 (o j), c j⟩
def pickOf (A : Mat) (set : Cover) (mu : Bytes) (wt : Digits) : Option Pick :=
  pickAt g r A set wt fun j => rd g set (points r A mu wt j)
def realBlock (p : Kit.Pub) (a : Slot → Both Fp) : PMF (Slot → Attempt) :=
  (unif (Kit.Sec × (Slot → Coin × Fp))).bind fun x => (each Kit.m fun _ => dither r).map fun d i =>
    let e := residue r (modP (Kit.src.nonce p x.1 i) - a i) (d i)
    ⟨Kit.src.nonce p x.1 i, (x.2 i).1.gn, (x.2 i).2, a i, e, d i + e, .made⟩
variable (m : Bytes) (aw : Fin 768 → Fp) (sh : Digits)
def real1 (τ : Attempt) (set : Cover) : PMF (Vec 6 Fq × Attempt × Cover) :=
  let w := image pk.A τ.y; let mu := muOf g pk m set
  PMF.pure (w, { τ with stage := .opened mu w (pickOf g r pk.A set mu (digits w aw sh)) }, set)
def split1 (τ : Attempt) (set : Cover) : PMF (Vec 6 Fq × Attempt × Cover) :=
  let mu := muOf g pk m set
  (unif (Vec 6 Fq)).map fun w => (w, { τ with stage := .opened mu w (pickOf g r pk.A set mu (digits w aw sh)) }, set)
def set1 (τ : Attempt) (set : Cover) : PMF (Vec 6 Fq × Attempt × Cover) :=
  let mu := muOf g pk m set
  (unif (Vec 6 Fq)).bind fun w => (unif (Fin 16 → Out)).map fun o =>
    let set' := set.put (points r pk.A mu (digits w aw sh)) o
    (w, { τ with stage := .opened mu w (pickOf g r pk.A set' mu (digits w aw sh)) }, set')
def early1 (τ : Attempt) (set : Cover) : PMF (Vec 6 Fq × Attempt × Cover) :=
  let mu := muOf g pk m set
  (unif (Fin 16 → Out)).bind fun o => let c j := sampleInBall (rd g set (take 48 (o j)))
    (gaussAt (width r.d1) (width r.d2) (centre r τ)).bind fun Z =>
      ((first c).elim (unif _) fun j => PMF.pure (image pk.A Z - scale (c j) T)).map fun w =>
        (w, { τ with y := Z, stage := .opened mu w (pickAt g r pk.A set (digits w aw sh) o) },
          set.put (points r pk.A mu (digits w aw sh)) o)
def real2 (c : Chal) (τ : Attempt) : PMF Fp := PMF.pure (logRatio r τ.x s c + τ.gn + τ.gr)
def real3 (τ : Attempt) (_ : Vec 6 Fq) (c : Chal) (gv : Fp) : PMF (Option (Vec 5 Fq)) :=
  PMF.pure (if Accepts r gv τ.gr then some (modq (τ.y.1 + scale c s.1)) else none)
def split3 (τ : Attempt) (w : Vec 6 Fq) (c : Chal) (gv : Fp) : PMF (Option (Vec 5 Fq)) :=
  (unif Coin).bind fun u => (blur r pk.A (centre r τ + ((fun k => (scale c s.1 k : ℤ), fun k => (scale c s.2 k : ℤ)) : RealPair))
    (w + scale c T)).map fun Z => if Accepts r gv (gv - (logRatio r τ.x s c + u.gn)) then some (modq Z.1) else none
def set3 (τ : Attempt) (w : Vec 6 Fq) (c : Chal) (gv : Fp) : PMF (Option (Vec 5 Fq)) :=
  (coin (rate r gv)).bind fun acc => (blur r pk.A (centre r τ) (w + scale c T)).map fun Z =>
    if acc then some (modq Z.1) else none
def early3 (τ : Attempt) (_ : Vec 6 Fq) (_ : Chal) (gv : Fp) : PMF (Option (Vec 5 Fq)) :=
  (coin (rate r gv)).map fun acc => if acc then some (modq τ.y.1) else none

def form (blk : Kit.Pub → (Slot → Both Fp) → PMF (Slot → Attempt))
    (b1 : Bytes → (Fin 768 → Fp) → Digits → Attempt → Cover → PMF (Vec 6 Fq × Attempt × Cover)) (b2 : Chal → Attempt → PMF Fp)
    (b3 : Attempt → Vec 6 Fq → Chal → Fp → PMF (Option (Vec 5 Fq))) : (u : Use) → Ans u.Value
  | .draw no => onDraw C no
  | .block no a => onBlock C no (blk · a)
  | .commit no i m aw sh => onTry no i (first1 C (muOf g pk m) (b1 m aw sh))
  | .test no i c => onTry no i (second c (b2 c))
  | .release no i => onTry no i (third b3)
section Reads
theorem fixed_read (set : Cover) (y : Bytes) : fixed g (read set y) = PMF.pure (rd g set y) := by
  unfold read rd; cases set y <;> rfl
theorem fixed_each {n : ℕ} {β : Type} {f : Fin n → Common.P β} {v : Fin n → β} (h : ∀ i, fixed g (f i) = PMF.pure (v i)) :
    fixed g (each n f) = PMF.pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [each, fixed_bind', h, PMF.pure_bind, ih (v := fun i => v i.succ) fun i => h i.succ, fixed_pure']
    exact congrArg PMF.pure (Fin.cons_self_tail v)
theorem fixed_digest (set : Cover) : fixed g (digest (read set) pk m) = PMF.pure (muOf g pk m set) := by
  simp only [digest, fixed_bind', fixed_read, PMF.pure_bind]; rfl
theorem fixed_balls (set : Cover) (ct : Fin 16 → Bytes) :
    fixed g (each 16 fun j => sampleInBall <$> read set (ct j)) = PMF.pure fun j => sampleInBall (rd g set (ct j)) :=
  fixed_each g fun j => by rw [fixed_map', fixed_read, PMF.pure_map]
theorem fixed_steer (A : Mat) (set : Cover) (mu : Bytes) (wt : Digits) :
    fixed g (pickOffset r (read set) A mu wt) = PMF.pure (pickOf g r A set mu wt) := by
  have e : fixed g (each 16 fun j => take 48 <$> read set (points r A mu wt j)) =
      PMF.pure fun j => take 48 (rd g set (points r A mu wt j)) :=
    fixed_each g fun j => by rw [fixed_map', fixed_read, PMF.pure_map]
  simp only [pickOffset, fixed_bind', e, fixed_balls, PMF.pure_bind]; rfl
theorem fixed_elim {α β : Type} (o : Option α) (p : PMF β) (f : α → β) :
    fixed g (o.elim (sample p) fun j => pure (f j) : Common.P β) = o.elim p fun j => PMF.pure (f j) := by
  cases o
  exacts [fixed_sample' g p, rfl]
end Reads
theorem get_eq (t : Attempts) (no i) : t.get no i = getL t.blocks no i := rfl
theorem put_eq (t : Attempts) (no i τ) : t.put no i τ = ⟨putL t.blocks no i τ, t.mus, t.drawn⟩ := rfl
variable (u : Use) (x : Attempts × Cover) (k : (keys x.1.blocks).Nodup)
include k
theorem real_form : ans (code C .real s r pk T) g u x =
    form C g pk (realBlock r) (real1 g r pk) (real2 s r) (real3 s r) u x := by
  obtain ⟨⟨l, mus, drawn⟩, set⟩ := x
  have back {no i τ} (h : getL l no i = some τ) : putL l no i τ = l := put_get k h
  refine ext_mean fun F => ?_
  cases u <;> simp only [ans, code, use, form, onBlock, onTry, get_eq, put_eq]
  case draw no =>
    by_cases h : drawn.lookup no = none ∧ drawn.length < C.blocks <;>
      simp only [onDraw, h, and_self, ↓reduceIte, fixed_map', fixed_sample', fixed_pure', mean_map, mean_pure, mean_pure', Option.map]
  case block no a =>
    rcases hd : drawn.lookup no with _ | p <;> simp only [hd] <;> (try split_ifs) <;>
      simp only [fixed_map', fixed_bind', fixed_sample', fixed_pure', mean_map, mean_bind, mean_pure, mean_pure', realBlock, Option.map]
  case commit no i m aw sh =>
    rcases h : getL l no i with _ | ⟨x, gn, gr, a, e, y, _ | _ | _ | _⟩ <;> simp only [first1] <;> (try split_ifs) <;>
      simp only [fixed_map', fixed_bind', fixed_pure', fixed_digest, fixed_steer, mean_map, mean_bind, mean_pure, mean_pure',
        real1, Option.map, back, h]
  case test no i c =>
    rcases h : getL l no i with _ | ⟨x, gn, gr, a, e, y, _ | _ | _ | _⟩ <;>
      simp only [fixed_map', fixed_pure', mean_map, mean_pure, mean_pure', second, real2, Option.map, back, h]
  case release no i =>
    rcases h : getL l no i with _ | ⟨x, gn, gr, a, e, y, _ | _ | ⟨_, _, _ | p, c, gv⟩ | _⟩ <;> simp only [third, real3] <;>
      (try split_ifs) <;> simp only [fixed_map', fixed_pure', mean_map, mean_pure, mean_pure', Option.map, back, h]
theorem split_form : ans (code C .split s r pk T) g u x =
    form C g pk made (split1 g r pk) (fun _ _ => unif Fp) (split3 s r pk T) u x := by
  obtain ⟨⟨l, mus, drawn⟩, set⟩ := x
  have back {no i τ} (h : getL l no i = some τ) : putL l no i τ = l := put_get k h
  refine ext_mean fun F => ?_
  cases u <;> simp only [ans, code, late, simulate, reduceCtorEq, if_false, if_true, form, onBlock, onTry, get_eq,
    put_eq]
  case draw no =>
    by_cases h : drawn.lookup no = none ∧ drawn.length < C.blocks <;>
      simp only [onDraw, h, and_self, ↓reduceIte, fixed_map', fixed_sample', fixed_pure', mean_map, mean_pure, mean_pure', Option.map]
  case block no a =>
    rcases hd : drawn.lookup no with _ | p <;> simp only [hd] <;> (try split_ifs) <;>
      simp only [fixed_map', fixed_sample', fixed_pure', mean_map, mean_pure, mean_pure']
  case commit no i m aw sh =>
    rcases h : getL l no i with _ | ⟨x, gn, gr, a, e, y, _ | _ | _ | _⟩ <;> simp only [first1] <;> (try split_ifs) <;>
      simp only [fixed_bind', fixed_sample', fixed_pure', fixed_digest, fixed_steer, mean_map, mean_bind, mean_pure,
        mean_pure', mean_const, split1, back, h]
  case test no i c =>
    rcases h : getL l no i with _ | ⟨x, gn, gr, a, e, y, _ | _ | _ | _⟩ <;>
      simp only [fixed_map', fixed_sample', fixed_pure', mean_map, mean_pure, mean_pure', second, back, h]
  case release no i =>
    rcases h : getL l no i with _ | ⟨x, gn, gr, a, e, y, _ | _ | ⟨_, _, _ | p, c, gv⟩ | _⟩ <;> simp only [third, split3] <;>
      (try split_ifs) <;> simp only [fixed_bind', fixed_sample', fixed_pure', mean_map, mean_bind, mean_pure, mean_pure',
        decide_eq_true_eq, back, h]
theorem set_form : ans (code C .set s r pk T) g u x =
    form C g pk made (set1 g r pk) (fun _ _ => unif Fp) (set3 r pk T) u x := by
  obtain ⟨⟨l, mus, drawn⟩, set⟩ := x
  have back {no i τ} (h : getL l no i = some τ) : putL l no i τ = l := put_get k h
  refine ext_mean fun F => ?_
  cases u <;> simp only [ans, code, late, simulate, reduceCtorEq, if_false, if_true, add_zero, form, onBlock, onTry, get_eq,
    put_eq]
  case draw no =>
    by_cases h : drawn.lookup no = none ∧ drawn.length < C.blocks <;>
      simp only [onDraw, h, and_self, ↓reduceIte, fixed_map', fixed_sample', fixed_pure', mean_map, mean_pure, mean_pure', Option.map]
  case block no a =>
    rcases hd : drawn.lookup no with _ | p <;> simp only [hd] <;> (try split_ifs) <;>
      simp only [fixed_map', fixed_sample', fixed_pure', mean_map, mean_pure, mean_pure']
  case commit no i m aw sh =>
    rcases h : getL l no i with _ | ⟨x, gn, gr, a, e, y, _ | _ | _ | _⟩ <;> simp only [first1] <;> (try split_ifs) <;>
      simp only [fixed_bind', fixed_sample', fixed_pure', fixed_digest, fixed_steer, mean_map, mean_bind, mean_pure,
        mean_pure', set1, back, h]
  case test no i c =>
    rcases h : getL l no i with _ | ⟨x, gn, gr, a, e, y, _ | _ | _ | _⟩ <;>
      simp only [fixed_map', fixed_sample', fixed_pure', mean_map, mean_pure, mean_pure', second, back, h]
  case release no i =>
    rcases h : getL l no i with _ | ⟨x, gn, gr, a, e, y, _ | _ | ⟨_, _, _ | p, c, gv⟩ | _⟩ <;> simp only [third, set3] <;>
      (try split_ifs) <;> simp only [fixed_bind', fixed_sample', fixed_pure', mean_map, mean_bind, mean_pure, mean_pure', back, h]
theorem first_form : ans (code C .first s r pk T) g u x =
    form C g pk made (early1 g r pk T) (fun _ _ => unif Fp) (early3 r) u x := by
  obtain ⟨⟨l, mus, drawn⟩, set⟩ := x
  have back {no i τ} (h : getL l no i = some τ) : putL l no i τ = l := put_get k h
  refine ext_mean fun F => ?_
  cases u <;> simp only [ans, code, simulate, form, onBlock, onTry, get_eq, put_eq]
  case draw no =>
    by_cases h : drawn.lookup no = none ∧ drawn.length < C.blocks <;>
      simp only [onDraw, h, and_self, ↓reduceIte, fixed_map', fixed_sample', fixed_pure', mean_map, mean_pure, mean_pure', Option.map]
  case block no a =>
    rcases hd : drawn.lookup no with _ | p <;> simp only [hd] <;> (try split_ifs) <;>
      simp only [fixed_map', fixed_sample', fixed_pure', mean_map, mean_pure, mean_pure']
  case commit no i m aw sh =>
    rcases h : getL l no i with _ | ⟨x, gn, gr, a, e, y, _ | _ | _ | _⟩ <;> simp only [first1] <;> (try split_ifs) <;>
      simp only [fixed_bind', fixed_sample', fixed_pure', fixed_digest, fixed_balls, fixed_elim, mean_map, mean_bind,
        mean_pure, mean_pure', early1, pickAt, back, h]
  case test no i c =>
    rcases h : getL l no i with _ | ⟨x, gn, gr, a, e, y, _ | _ | _ | _⟩ <;>
      simp only [fixed_map', fixed_sample', fixed_pure', mean_map, mean_pure, mean_pure', second, back, h]
  case release no i =>
    rcases h : getL l no i with _ | ⟨x, gn, gr, a, e, y, _ | _ | ⟨_, _, _ | p, c, gv⟩ | _⟩ <;> simp only [third, early3] <;>
      (try split_ifs) <;> simp only [fixed_map', fixed_sample', fixed_pure', mean_map, mean_pure, mean_pure', back, h]
end Moulin.Proof.Lines.Chain.Dither
