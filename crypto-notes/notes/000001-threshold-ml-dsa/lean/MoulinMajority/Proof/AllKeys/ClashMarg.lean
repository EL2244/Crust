import MoulinMajority.Proof.AllKeys.ClashDefs
import MoulinMajority.Proof.AllKeys.ClashPlanted
open Moulin.Proof
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open scoped ENNReal
variable (C : Caps)

def lateAt (w : Plants) (i : ℕ) : Option Late := match w.1 i, w.2.1 i, w.2.2 i with
  | some s, some ω, some qm => some (s, ω, qm)
  | _, _, _ => Option.none
def Full (w : Plants) : Prop := ∀ i < C.keys, (w.1 i).isSome ∧ (w.2.1 i).isSome ∧ (w.2.2 i).isSome

theorem nest_le_good {W Y : Type} (q : PMF Y) (put : ℕ → Y → W → W) (Good : W → Prop) (hg : ∀ n v w, Good w → Good (put n v w))
    (Done : ℕ → W → Prop) (hput : ∀ m v w, Done m (put m v w)) (hkeep : ∀ m m' v w, Done m w → Done m (put m' v w))
    (N : ℕ) {F G : W → ℝ≥0∞} (h : ∀ w, Good w → (∀ m < N, Done m w) → F w ≤ G w) :
    ∀ n w, Good w → (∀ m, n ≤ m → m < N → Done m w) → nest q put n F w ≤ nest q put n G w := by
  intro n
  induction n with
  | zero => intro w g hw; exact h w g fun m hm => hw m (Nat.zero_le _) hm
  | succ n ih =>
    intro w g hw
    refine avg_mono' q fun v => ih _ (hg _ _ _ g) fun m hm hmN => ?_
    rcases Nat.lt_or_ge m (n + 1) with e | e
    · obtain rfl : m = n := by omega
      exact hput _ _ _
    · exact hkeep _ _ _ _ (hw m e hmN)

theorem planted_le_on {F G : Plants → ℝ≥0∞} (h : ∀ w, Full C w → F w ≤ G w) : planted C F ≤ planted C G := by
  unfold planted
  refine nest_le_good keyLaw Plants.putS (fun _ => True) (fun _ _ _ _ => trivial) (fun m w => (w.1 m).isSome)
    (fun m v w => by simp [Plants.putS]) (fun m m' v w h => ?_) C.keys (fun w _ hS => ?_) C.keys Plants.none trivial
    fun m h1 h2 => absurd h2 (by omega)
  · by_cases e : m = m'
    · subst e; simp [Plants.putS]
    · simpa [Plants.putS, update_of_ne e] using h
  refine nest_le_good (unif Omega) Plants.putO (fun w => ∀ m < C.keys, (w.1 m).isSome) (fun _ _ _ g => g)
    (fun m w => (w.2.1 m).isSome) (fun m v w => by simp [Plants.putO]) (fun m m' v w h => ?_) C.keys (fun w' hS' hO => ?_)
    C.keys w hS fun m h1 h2 => absurd h2 (by omega)
  · by_cases e : m = m'
    · subst e; simp [Plants.putO]
    · simpa [Plants.putO, update_of_ne e] using h
  refine nest_le_good (unif Moulin.Proof.Quotient) Plants.putQ (fun w => ∀ m < C.keys, (w.1 m).isSome ∧ (w.2.1 m).isSome)
    (fun _ _ _ g => g) (fun m w => (w.2.2 m).isSome) (fun m v w => by simp [Plants.putQ]) (fun m m' v w h => ?_) C.keys
    (fun w'' g hQ => h w'' fun i hi => ⟨(g i hi).1, (g i hi).2, hQ i hi⟩) C.keys w' (fun m hm => ⟨hS' m hm, hO m hm⟩)
    fun m h1 h2 => absurd h2 (by omega)
  · by_cases e : m = m'
    · subst e; simp [Plants.putQ]
    · simpa [Plants.putQ, update_of_ne e] using h

theorem putS_comm (m m' : ℕ) (v v' : Pair) (w : Plants) (h : m ≠ m') : (w.putS m' v').putS m v = (w.putS m v).putS m' v' := by
  simp only [Plants.putS, update_comm h]
theorem putO_comm (m m' : ℕ) (v v' : Omega) (w : Plants) (h : m ≠ m') : (w.putO m' v').putO m v = (w.putO m v).putO m' v' := by
  simp only [Plants.putO, update_comm h]
theorem putQ_comm (m m' : ℕ) (v v' : Moulin.Proof.Quotient) (w : Plants) (h : m ≠ m') : (w.putQ m' v').putQ m v = (w.putQ m v).putQ m' v' := by
  simp only [Plants.putQ, update_comm h]
theorem lateAt_putS {m i : ℕ} (h : m ≠ i) (v : Pair) (w : Plants) : lateAt (w.putS m v) i = lateAt w i := by
  simp only [lateAt, Plants.putS, update_of_ne (Ne.symm h)]
theorem lateAt_putO {m i : ℕ} (h : m ≠ i) (v : Omega) (w : Plants) : lateAt (w.putO m v) i = lateAt w i := by
  simp only [lateAt, Plants.putO, update_of_ne (Ne.symm h)]
theorem lateAt_putQ {m i : ℕ} (h : m ≠ i) (v : Moulin.Proof.Quotient) (w : Plants) : lateAt (w.putQ m v) i = lateAt w i := by
  simp only [lateAt, Plants.putQ, update_of_ne (Ne.symm h)]
theorem lateAt_put (i : ℕ) (e : Pair) (c : Omega) (a : Moulin.Proof.Quotient) (w : Plants) :
    lateAt (((w.putS i e).putO i c).putQ i a) i = some (e, c, a) := by
  simp [lateAt, Plants.putS, Plants.putO, Plants.putQ]
theorem avg_lateLaw (T : Late → ℝ≥0∞) :
    avg lateLaw T = avg keyLaw fun e => avg (unif Omega) fun c => avg (unif Moulin.Proof.Quotient) fun a => T (e, c, a) := by
  show avg (keyLaw.bind fun e => (unif Omega).bind fun c => (unif Moulin.Proof.Quotient).bind fun a => PMF.pure (e, c, a)) T = _
  simp only [Shared.Gauss.Core.Mix.avg_bind', avg_pure]

def atOne (T : Late → ℝ≥0∞) (i : ℕ) (w : Plants) : ℝ≥0∞ := (lateAt w i).elim 0 T
theorem planted_one (i : ℕ) (hi : i < C.keys) (T : Late → ℝ≥0∞) : planted C (atOne T i) = avg lateLaw T := by
  unfold planted
  have eQ : (fun w => nest (unif Moulin.Proof.Quotient) Plants.putQ C.keys (atOne T i) w) =
      fun w => avg (unif Moulin.Proof.Quotient) fun a => atOne T i (w.putQ i a) :=
    funext (nest_one (fun m m' v v' w h => putQ_comm m m' v v' w h) C.keys i hi fun m _ hm v w => by
      simp only [atOne, lateAt_putQ hm])
  have eO : (fun w => nest (unif Omega) Plants.putO C.keys (fun w => avg (unif Moulin.Proof.Quotient) fun a => atOne T i (w.putQ i a)) w) =
      fun w => avg (unif Omega) fun c => avg (unif Moulin.Proof.Quotient) fun a => atOne T i ((w.putO i c).putQ i a) :=
    funext (nest_one (fun m m' v v' w h => putO_comm m m' v v' w h) C.keys i hi fun m _ hm v w => by
      simp only [atOne]; exact congrArg _ (funext fun a => by
        rw [show (w.putO m v).putQ i a = (w.putQ i a).putO m v from rfl, lateAt_putO hm]))
  rw [eQ, eO, nest_one (fun m m' v v' w h => putS_comm m m' v v' w h) C.keys i hi fun m _ hm v w => by
    simp only [atOne]; exact congrArg _ (funext fun c => congrArg _ (funext fun a => by
      rw [show ((w.putS m v).putO i c).putQ i a = (((w.putO i c).putQ i a).putS m v) from rfl, lateAt_putS hm]))]
  simp only [atOne, lateAt_put, Option.elim, avg_lateLaw]

def atTwo (T : Late → Late → ℝ≥0∞) (i j : ℕ) (w : Plants) : ℝ≥0∞ := (lateAt w i).elim 0 fun x => (lateAt w j).elim 0 (T x)
theorem planted_pair (i j : ℕ) (hij : i ≠ j) (hi : i < C.keys) (hj : j < C.keys) (T : Late → Late → ℝ≥0∞) :
    planted C (atTwo T i j) = avg lateLaw fun x => avg lateLaw fun y => T x y := by
  unfold planted
  have eQ : (fun w => nest (unif Moulin.Proof.Quotient) Plants.putQ C.keys (atTwo T i j) w) =
      fun w => avg (unif Moulin.Proof.Quotient) fun a => avg (unif Moulin.Proof.Quotient) fun b => atTwo T i j ((w.putQ j b).putQ i a) :=
    funext (nest_pair (fun m m' v v' w h => putQ_comm m m' v v' w h) C.keys i j hij hi hj fun m _ hmi hmj v w => by
      simp only [atTwo, lateAt_putQ hmi, lateAt_putQ hmj])
  have eO : (fun w => nest (unif Omega) Plants.putO C.keys (fun w => avg (unif Moulin.Proof.Quotient) fun a => avg (unif Moulin.Proof.Quotient) fun b =>
      atTwo T i j ((w.putQ j b).putQ i a)) w) = fun w => avg (unif Omega) fun c => avg (unif Omega) fun d =>
        avg (unif Moulin.Proof.Quotient) fun a => avg (unif Moulin.Proof.Quotient) fun b => atTwo T i j (((((w.putO j d).putO i c)).putQ j b).putQ i a) :=
    funext (nest_pair (fun m m' v v' w h => putO_comm m m' v v' w h) C.keys i j hij hi hj fun m _ hmi hmj v w => by
      refine congrArg _ (funext fun a => congrArg _ (funext fun b => ?_))
      rw [show ((w.putO m v).putQ j b).putQ i a = (((w.putQ j b).putQ i a).putO m v) from rfl]
      simp only [atTwo, lateAt_putO hmi, lateAt_putO hmj])
  rw [eQ, eO, nest_pair (fun m m' v v' w h => putS_comm m m' v v' w h) C.keys i j hij hi hj fun m _ hmi hmj v w => by
    refine congrArg _ (funext fun c => congrArg _ (funext fun d => congrArg _ (funext fun a => congrArg _ (funext fun b => ?_))))
    rw [show ((((w.putS m v).putO j d).putO i c).putQ j b).putQ i a = (((((w.putO j d).putO i c).putQ j b).putQ i a).putS m v)
      from rfl]
    simp only [atTwo, lateAt_putS hmi, lateAt_putS hmj]]
  have li (e f c d a b) : lateAt ((((((Plants.none.putS j f).putS i e).putO j d).putO i c).putQ j b).putQ i a) i = some (e, c, a) := by
    simp [lateAt, Plants.putS, Plants.putO, Plants.putQ, Plants.none, update_of_ne hij]
  have lj (e f c d a b) : lateAt ((((((Plants.none.putS j f).putS i e).putO j d).putO i c).putQ j b).putQ i a) j = some (f, d, b) := by
    simp [lateAt, Plants.putS, Plants.putO, Plants.putQ, Plants.none, update_of_ne (Ne.symm hij)]
  simp only [atTwo, li, lj, Option.elim, avg_lateLaw]
  refine congrArg _ (funext fun e => ?_)
  simp only [avg_swap' keyLaw (unif Omega), avg_swap' keyLaw (unif Moulin.Proof.Quotient), avg_swap' (unif Omega) (unif Moulin.Proof.Quotient)]
end MoulinMajority.AllKeys
