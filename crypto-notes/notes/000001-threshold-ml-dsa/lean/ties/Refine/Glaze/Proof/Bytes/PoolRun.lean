import Refine.Glaze.Proof.Bytes.PoolDry
import Refine.Glaze.Proof.Bytes.TapeHop
/-! # The reduction with tapes for the streams of Pool1 -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open Common.Threshold.Witness (lazy_eq_lintegral measurable_fixed)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup} {α β : Type}
open scoped ENNReal
open Common.Hop (calls_add calls_le calls_each)

def idxOf (y : Spot) : Option (Idx Y) := anyOf (pooling · = y)
theorem idx_eq {y : Spot} {x : Idx Y} (e : idxOf y = some x) : pooling x = y := anyOf_some (P := (pooling · = y)) e
/-- The streams of Pool1 are answered by b. -/
def ansPool (b : Idx Y → Pre Y) : (y : Asked Y) → Prog (Asked Y) (Shown₆ Y) (Shown₆ Y y)
  | .inl (.inr y) => (idxOf y).elim (call (R := Shown₆ Y) (.inl (.inr y))) fun x => pure (b x)
  | y => call y
def putPre (b : Idx Y → Pre Y) (pre : Spot → Pre Y) (y : Spot) : Pre Y := (idxOf y).elim (pre y) b
theorem ans_answered (b : Idx Y → Pre Y) (pre) (p : Prog (Asked Y) (Shown₆ Y) α) : (p.via (ansPool b)).via (answered pre) = p.via (answered (putPre b pre)) := by
  rw [Common.via_via]
  refine congrArg (p.via ·) (funext fun y => ?_)
  rcases y with (z | y) | m
  · rfl
  · simp only [ansPool, answered, putPre]
    cases idxOf (Y := Y) y <;> rfl
  · rfl

abbrev Memo₇ (Y : Setup) := Cells.Memo (Place Y) Spot (Pre Y) × Watch Y × Notes Y
/-- A layer that calls no typed oracle of Pool1. -/
class DryEar (Y : Setup) extends Ear Y where
  dry : ∀ φ k y w, Common.Law.Calls poolCall (run φ k y w) (1 * (poolCall y).toNat)
@[reducible] def listeningDry (Y : Setup) : DryEar Y := { listening Y with dry := listen_dry }
variable [DryEar Y] (φ : Form) (k : Public)
def inner₇ (x : Y.Point ⊕ Move Y) (u : Watch Y × Notes Y) : Below Y (Tells Y x × Watch Y × Notes Y) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (Ear.run φ k x u.1).serve (front φ k) u.2
/-- The three layers as one host. -/
def whole₇ (y : Asked Y) (s : Memo₇ Y) : Below Y (Shown₆ Y y × Memo₇ Y) := (fun r => (r.1.1, r.1.2, r.2)) <$> (filling y s.1).serve (inner₇ φ k) s.2
def forged₇ (o : Bytes × Bytes) : Forgery (types Y.G) := ⟨Glaze.Game.holding k, o.1, Fips204.decodeSig o.2⟩
theorem layers (K : Funs Y) (A : Reader Y) (x) : toModel K (heeding K (filled A)) x =
    (fun r => forged₇ x.1.1 r.1) <$> (A x).serve (whole₇ K.φ x.1.1) ((fun _ => none, fun _ => none), {}, {}) := by
  unfold toModel heeding filled
  rw [Common.serve_map (p := Prog.serve _ _ _), Common.serve_serve_pair (p := Prod.fst <$> _)]
  simp only [Functor.map_map, Common.serve_map]
  rw [Common.serve_serve_pair (p := A x)]
  simp only [Functor.map_map]
  rfl
def wholeT : (y : Asked Y) → Memo₇ Y → Taping Y (Shown₆ Y y × Memo₇ Y)
  | .inl (.inr y), s => (idxOf y).elim (inward (whole₇ φ k (.inl (.inr y)) s)) fun x =>
      (·, s) <$> call (R := Two Common.Threshold.Move.Reply fun _ => Pre Y) (.inr x)
  | y, s => inward (whole₇ φ k y s)
def taping (p : Prog (Asked Y) (Shown₆ Y) (Bytes × Bytes)) : Taping Y (Forgery (types Y.G)) :=
  (fun r => forged₇ k r.1) <$> p.serve (wholeT φ k) ((fun _ => none, fun _ => none), {}, {})
theorem taping_ans (K : Funs Y) (A : Reader Y) (b : Idx Y → Pre Y) (x) :
    (taping K.φ x.1.1 (A x)).via (ansT b) = toModel K (heeding K (filled fun x => (A x).via (ansPool b))) x := by
  rw [layers, taping, Common.via_map, Common.via_serve, Common.serve_via]
  refine congrArg (fun h => _ <$> (A x).serve h _) (funext fun y => funext fun s => ?_)
  rcases y with (z | y) | m
  · exact (inward_ans ..).trans (Common.serve_call ..).symm
  · simp only [wholeT, ansPool]
    cases idxOf (Y := Y) y
    · exact (inward_ans ..).trans (Common.serve_call ..).symm
    · rfl
  · exact (inward_ans ..).trans (Common.serve_call ..).symm
theorem inner_dry (x : Y.Point ⊕ Move Y) (u) : Common.Law.Calls offTape (inner₇ φ k x u) (1 * (poolCall x).toNat) :=
  calls_le (m := 0) (calls_serve (front_dry φ k) _ _ _ (DryEar.dry φ k x u.1)) (fun _ => trivial) (by simp)
theorem whole_dry (y : Asked Y) (s) : Common.Law.Calls offTape (whole₇ φ k y s) 0 :=
  calls_add (m := 0) (calls_serve (inner_dry φ k) _ 0 _ (filling_dry y s.1)) fun _ => trivial
omit [DryEar Y] in
theorem serve_none {Q Q' σ : Type} {V : Q → Type} {V' : Q' → Type} {o : Q' → Bool} {h : (x : Q) → σ → Prog Q' V' (V x × σ)}
    (hh : ∀ x s, Common.Law.Calls o (h x s) 0) (p : Prog Q V α) (s) : Common.Law.Calls o (p.serve h s) 0 :=
  calls_serve (o := fun _ => false) (c := 0) hh p 0 s (Common.Ladder.law_calls_of_calls (c_none p))
theorem model_dry (K : Funs Y) (A : Reader Y) (x) : Common.Law.Calls offTape (toModel K (heeding K (filled A)) x) 0 := by
  rw [layers]; exact calls_add (m := 0) (serve_none (whole_dry _ _) _ _) fun _ => trivial
theorem taping_dry (p) : Common.Law.Calls (·.elim offTape fun _ => false) (taping (Y := Y) φ k p) 0 := by
  refine calls_add (m := 0) (serve_none (fun y s => ?_) _ _) fun _ => trivial
  rcases y with (z | y) | m
  · exact inward_calls (whole_dry ..)
  · simp only [wholeT]
    cases idxOf (Y := Y) y
    exacts [inward_calls (whole_dry ..), ⟨le_rfl, fun _ => trivial⟩]
  · exact inward_calls (whole_dry ..)
theorem taping_calls {p q} (h : Common.Law.Calls Sum.isLeft p q) : Common.Law.Calls Sum.isRight (taping (Y := Y) φ k p) q := by
  refine calls_le (m := 0) (calls_serve (c := 1) (fun y s => ?_) _ _ _ h) (fun _ => trivial) (by omega)
  have none' (y : Asked Y) (n) : Common.Law.Calls Sum.isRight (inward (whole₇ φ k y s)) n :=
    Common.Law.calls_mono (Common.Hop.calls_via (k := 0) (whole_dry φ k y s) fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩) (Nat.zero_le _)
  rcases y with (z | y) | m
  · exact none' _ _
  · simp only [wholeT]
    cases idxOf (Y := Y) y
    exacts [none' _ _, ⟨le_rfl, fun _ => trivial⟩]
  · exact none' _ _

/-! ## Private tapes are uniform bytes -/
def merged₇ (s : Memo₇ Y) (T : Idx Y → Option (Tape₇ Y)) : Memo₇ Y :=
  ((s.1.1, fun y => (idxOf y).elim (s.1.2 y) fun x => (T x).map (·.pre)), s.2)
theorem whole_joined (y : Asked Y) (n : ∀ y', y = .inl (.inr y') → idxOf (Y := Y) y' = none) (s T) :
    whole₇ φ k y (merged₇ s T) = (fun r => (r.1, merged₇ r.2 T)) <$> whole₇ φ k y s := by
  have : filling y (merged₇ s T).1 = (fun r => (r.1, (merged₇ (r.2, s.2) T).1)) <$> filling y s.1 := by
    rcases y with (z | y) | m
    · rfl
    swap; · rfl
    have e := n y rfl
    unfold filling
    dsimp only
    split
    · rw [map_bind]; rfl
    · have one : (merged₇ s T).1.2 y = s.1.2 y := by simp only [merged₇, e, Option.elim_none]
      rw [one, Functor.map_map]
      refine congrArg (· <$> _) (funext fun x => congrArg (x, s.1.1, ·) (funext fun y' => ?_))
      by_cases c : y' = y
      · subst c; simp only [update_self, merged₇, e, Option.elim_none]
      · simp only [update_of_ne c, merged₇]
  rw [whole₇, this, Common.serve_map, whole₇, Functor.map_map, Functor.map_map]
  rfl
omit [DryEar Y] in
theorem inward_an {law : PMF (Tape₇ Y)} (B : Below Y α) (T) : (inward B).serve (anT law) T = (·, T) <$> B := by
  induction B with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem priv_same (a : Apart₆ Y) {law : PMF (Tape₇ Y)} (pre : law.map (·.2) = Common.unif (Pre Y))
    (p : Prog (Asked Y) (Shown₆ Y) α) : ∀ s T, ((fun r => r.1.1) <$> (p.serve (wholeT φ k) s).serve (anT law) T).Same
      (Prod.fst <$> p.serve (whole₇ φ k) (merged₇ s T)) := by
  induction p with
  | ret a => exact fun _ _ => .refl _
  | draw q c ih => exact fun s T => Prog.Same.sample_right q fun b _ => ih b s T
  | ask y c ih =>
    intro s T
    rw [show (Prog.ask y c).serve (wholeT φ k) s = wholeT φ k y s >>= fun r => (c r.1).serve (wholeT φ k) r.2 from rfl,
      show (Prog.ask y c).serve (whole₇ φ k) (merged₇ s T) = whole₇ φ k y (merged₇ s T) >>= fun r => (c r.1).serve (whole₇ φ k) r.2 from rfl,
      Common.serve_seq, map_bind, map_bind]
    have plain (n : ∀ y', y = .inl (.inr y') → idxOf (Y := Y) y' = none) (e : wholeT φ k y s = inward (whole₇ φ k y s)) :
        ((wholeT φ k y s).serve (anT law) T >>= fun r => (fun r => r.1.1) <$> ((c r.1.1).serve (wholeT φ k) r.1.2).serve (anT law) r.2).Same
          (whole₇ φ k y (merged₇ s T) >>= fun r => Prod.fst <$> (c r.1).serve (whole₇ φ k) r.2) := by
      rw [e, inward_an, whole_joined φ k y n, bind_map_left, bind_map_left]
      exact .right _ fun r => ih _ _ _
    rcases y with (z | y) | m
    · exact plain nofun rfl
    swap; · exact plain nofun rfl
    cases e : idxOf (Y := Y) y with
    | none => exact plain (fun _ w => by cases w; exact e) (by simp only [wholeT, e, Option.elim_none])
    | some x =>
      have free : (anyOf fun c : Place Y => y ∈ c.spots) = none := by
        cases w : anyOf fun c : Place Y => y ∈ c.spots with
        | none => rfl
        | some c =>
          have m := anyOf_some (P := fun c : Place Y => y ∈ c.spots) w
          rw [← idx_eq e] at m
          rcases c with z | seed
          exacts [(a.2 z _ (Place.mem_inl m).2 rfl).elim, (a.2 (weightAt seed 0) _ m rfl).elim]
      have at' : (merged₇ s T).1.2 y = (T x).map (·.pre) := by simp only [merged₇, e, Option.elim_some]
      have up (v : Tape₇ Y) : ((s.1.1, update (merged₇ s T).1.2 y (some v.pre)), s.2) = merged₇ s (update T x (some v)) := by
        refine congrArg (fun f => ((s.1.1, f), s.2)) (funext fun y' => ?_)
        by_cases c : y' = y
        · subst c; simp only [update_self, e, Option.elim_some, Option.map_some]
        · simp only [update_of_ne c, merged₇]
          cases e' : idxOf (Y := Y) y' with
          | none => rfl
          | some x' => rw [Option.elim_some, Option.elim_some, update_of_ne fun w => c (by rw [← idx_eq e', w, idx_eq e])]
      simp only [wholeT, e, Option.elim_some, Common.serve_map, Common.serve_call, anT, whole₇, filling, free, at']
      cases eT : T x with
      | some v =>
        have := up v
        rw [← eT, update_eq_self] at this
        exact (ih v.pre s T).trans (.of_eq (congrArg (fun u => Prod.fst <$> (c v.pre).serve (whole₇ φ k) u) this.symm))
      | none =>
        simp only [Option.elim_none, Option.map_none, Common.serve_sample, Functor.map_map, bind_map_left, ← pre]
        exact (Prog.Same.right _ fun v => (ih v.pre s _).trans (.of_eq (congrArg (fun u => Prod.fst <$> (c v.pre).serve (whole₇ φ k) u) (up v).symm))).trans
          (Prog.Same.sample_map law (·.2) fun b => Prod.fst <$> (c b).serve (whole₇ φ k) ((s.1.1, update (merged₇ s T).1.2 y (some b)), s.2)).symm
theorem taping_same (a : Apart₆ Y) {law : PMF (Tape₇ Y)} (pre : law.map (·.2) = Common.unif (Pre Y))
    (K : Funs Y) (A : Reader Y) (x) : (privT law (taping K.φ x.1.1 (A x))).Same (toModel K (heeding K (filled A)) x) := by
  have := (priv_same K.φ x.1.1 a pre (A x) ((fun _ => none, fun _ => none), {}, {}) fun _ => none).map (forged₇ (Y := Y) x.1.1)
  rw [show merged₇ (Y := Y) ((fun _ => none, fun _ => none), {}, {}) (fun _ => none) = ((fun _ => none, fun _ => none), {}, {}) from
    Prod.ext (Prod.ext rfl (funext fun y => by simp only [merged₇]; cases idxOf (Y := Y) y <;> rfl)) rfl] at this
  rw [layers, privT, taping, Common.serve_map]
  simpa only [Functor.map_map] using this

end Refine.Glaze.Play
