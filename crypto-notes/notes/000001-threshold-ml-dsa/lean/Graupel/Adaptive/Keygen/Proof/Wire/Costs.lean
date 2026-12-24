import Graupel.Adaptive.Keygen.Statement.Wired
import Graupel.Adaptive.Keygen.Proof.Costs
import Graupel.Keygen.Links.Proof.Tidy
/-! # Rounds 23 to 32 on real messages under adaptive corruption: the calls of the layer -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream)
open Graupel.Keygen.Links (Tools Ring Seat Order Steps)
open Graupel.Keygen.Links.Counts (Weighs Rates weighs_among weighs_plus)
open Graupel.Proof.Whole (costs_add costs_le costs_map costs_then costs_ite costs_elim costs_drawn costs_via costs_serve costs_each
  costs_of_calls costs_call sided)
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {whole : Bool}

/-- The weights a for calls of oracles, b for calls of G, m for messages and 0 for looks. -/
def rate (a b m : ℕ) (x : Call Λ T N F ⊕ Names) : ℕ :=
  a * (isOracle Λ T N F x).toNat + b * (isHash Λ T N F x).toNat + m * (isMessage Λ T N F x).toNat
theorem weighs_counted {A : Adversary Λ T N F} {qH q M : ℕ} (u : Counted Λ T N F A qH q M) (a b m : ℕ) :
    Weighs (rate a b m) (A ()) (a * qH + b * q + m * M) :=
  weighs_plus (weighs_plus (costs_of_calls u.1 fun _ => le_rfl) (costs_of_calls u.2.1 fun _ => le_rfl)) (costs_of_calls u.2.2 fun _ => le_rfl)

/-! ## The key store -/
section
variable {Q : Type} {R : Q → Type} {w : Q → ℕ} {a b d e g : ℕ}
/-- The weights a for oracles, g for G, b for streams of pairs, e for errors and d for other coins. -/
def cells (a g b d e : ℕ) : Cell Λ → ℕ
  | .inl _ => a | .inr (.inl _) => g | .inr (.inr (.inl _)) => b | .inr (.inr (.inr (.errors ..))) => e | .inr (.inr (.inr _)) => d
/-- What the real store pays for each call. -/
def paid (a g b d e : ℕ) : Rates := ⟨a, 128 * b, b, b, b, d, e, 128 * b + (d + g), 0, g⟩
theorem weighs_running {α : Type} {read : (z : Cell Λ) → Prog Q R z.Ans} (r : ∀ z, Weighs w (read z) (cells a g b d e z))
    {p : Steps Λ α} {n : ℕ} (u : Weighs (paid a g b d e).weight p n) (C s) : Weighs w (running N read C p s) n := by
  refine costs_serve (fun x s => ?_) u s
  rcases x with (z | z) | x
  · exact costs_map (r _)
  · exact costs_map (r _)
  let v : Keygen.Links.Public ⊕ Secret Λ → ℕ := fun
    | .inl (.inl _) => a | .inl (.inr z) => cells (Λ := Λ) a g b d e (.inr (.inl z)) | .inr z => cells a g b d e (.inr (.inr z))
  refine costs_map (costs_via (w := v) (fun z => ?_) ?_)
  · rcases z with ((z | z) | z) | z | z <;> exact r _
  have stream (C i j y) : Weighs v (s.1.stream C i j y) b := costs_ite (fun _ => trivial) ⟨le_rfl, fun _ => trivial⟩
  have zero (C i ι h) : Weighs v (s.1.zeroShare N C i ι h) (128 * b) := costs_map (weighs_among fun _ _ => costs_map (stream ..))
  cases x with
  | link | reveal => trivial
  | pad => exact costs_map (zero ..)
  | masks | errors | coinKey | G => exact ⟨le_rfl, fun _ => trivial⟩
  | vow =>
    simp only [Ring.answer]; split
    · trivial
    · exact costs_add (zero ..) fun _ => costs_add ⟨le_rfl, fun _ => trivial⟩ fun _ => ⟨le_rfl, fun _ => trivial⟩
  | _ => exact costs_map (stream ..)
variable {ask : (z : Ask) → Prog Q R z.Ans} (o : ∀ z, Weighs w (ask z) a)
omit o in
theorem weighs_note (x : Note Λ) (n : ℕ) : Weighs (sided w 0) (note (R := R) x) n := ⟨Nat.zero_le _, fun _ => trivial⟩
include o
theorem weighs_real (v : Vault Λ) (C x) : Weighs (sided w 0) (v.real N ask C x) ((paid a 0 0 0 0).weight x) := by
  refine costs_map (weighs_running (a := a) (g := 0) (b := 0) (d := 0) (e := 0) (fun z => ?_) (costs_call x le_rfl) ..)
  rcases z with z | z
  exacts [costs_via (fun _ => ⟨le_rfl, fun _ => trivial⟩) (o z), weighs_note ..]
theorem weighs_guarded (C e P x) (v : Vault Λ) : Weighs (sided w 0) (guarded N h ask C e P x v) ((paid a 0 0 0 0).weight x) := by
  have real (x : Keygen.Links.Prim Λ) (v : Vault Λ) (n) : Weighs (sided w 0) (v.real N ask C (.inr x)) n :=
    (weighs_real o v C _).mono (le_trans (by cases x <;> exact le_rfl) (Nat.zero_le n))
  rcases x with z | x
  · exact weighs_real o v C _
  cases x with
  | point => exact costs_ite (fun _ => trivial) (costs_map (costs_ite (fun _ => trivial) (real ..)))
  | encrypt => exact costs_ite (fun _ => real ..) (costs_map (costs_ite (fun _ => real ..) trivial))
  | decrypt | masks | errors => exact costs_ite (fun _ => trivial) (real ..)
  | vow => exact costs_ite (fun _ => real ..) (costs_le (n := 0) (m := 0) (real ..) (fun _ _ _ => trivial) (Nat.zero_le _))
  | reveal => exact costs_ite (fun _ _ _ => trivial) (real ..)
  | stored => exact costs_ite (fun _ => costs_map (weighs_note ..)) trivial
  | coinKey => trivial
  | G => exact costs_map (real ..)
  | _ => exact real ..
theorem weighs_step (k : Desk Λ) (e P i) (s : Seat Λ) (x) : Weighs (sided w 0) (k.step T N h loads e ask P i s x) (3 * a) :=
  costs_map (costs_serve (weighs_guarded o _ e P) (((paid a 0 0 0 0).rated ..).step (k := 0) (by simp [Rates.Fits, paid]) x) _)
theorem weighs_keys (k : Desk Λ) (e) : Weighs (sided w 0) (k.keys N h e ask) 0 :=
  costs_map (costs_each (n := 0) fun _ => weighs_among (n := 0) fun _ _ => costs_map (weighs_guarded o ..))
omit o in
theorem weighs_shows (k : Desk Λ) (e j x y K) : Weighs (sided w 0) (k.shows (R := R) T N h e j x y K) 0 := by
  unfold Desk.shows
  extract_lets d n u last middle
  have last' (x) : Weighs (sided w 0) (last x) 0 := costs_ite (fun _ => weighs_note ..) trivial
  have middle' (x) : Weighs (sided w 0) (middle x) 0 := costs_ite (fun _ => costs_add (n := 0) (m := 0)
    (costs_each (n := 0) fun _ => costs_ite (fun _ => weighs_note ..) trivial) fun _ => last' ()) (last' ())
  refine costs_ite (fun _ => costs_add (n := 0) (m := 0) ?_ middle') (middle' ())
  split_ifs <;> exact weighs_note ..
end

/-! ## The layer -/
section
variable {w : Solo.Call T N F ⊕ Names → ℕ} {a l r d m : ℕ}
  (oracle : ∀ z, w (.inl (.move (.oracle z))) ≤ a) (stream : ∀ z, w (.inl (.stream z)) ≤ a) (list : ∀ i, w (.inl (.list i)) ≤ l)
  (reply : ∀ x, w (.inl (.reply x)) ≤ r) (change : ∀ x, w (.inl (.change x)) ≤ d)
theorem weighs_solo (x : Solo.Call T N F) {n : ℕ} (u : w (.inl x) ≤ n) : Weighs (sided w 0) (solo' (Λ := Λ) T N F x) n := ⟨u, fun _ => trivial⟩
include reply in
theorem weighs_own (k : Desk Λ) (s b o early x) : Weighs (sided w 0) (own T N h F k s b o early x) (if early.isSome then 0 else r) := by
  have rest (y) : Weighs (sided w 0) ((early.elim (solo' (Λ := Λ) T N F (.reply y)) pure)) (if early.isSome then 0 else r) := by
    cases early; exacts [weighs_solo _ (reply _), trivial]
  unfold own
  extract_lets jp
  have jp' (x) : Weighs (sided w 0) (jp x) (if early.isSome then 0 else r) := costs_add (m := 0) (rest _) fun _ =>
    costs_elim trivial fun _ => costs_ite (fun _ => ⟨le_rfl, fun _ => trivial⟩) trivial
  exact costs_ite (fun _ => costs_le (n := 0) (weighs_among (n := 0) fun _ _ => costs_map (weighs_note ..)) jp' (zero_add _).le) (jp' _)
include oracle stream list reply change in
theorem weighs_ordered (k : Desk Λ) (e i o) : Weighs (sided w 0) (ordered T N h loads F k e i o) (r + l + 3 * a + d) := by
  have ask (z) : Weighs w (toSolo T N F z) a := by cases z; exacts [⟨oracle _, fun _ => trivial⟩, ⟨stream _, fun _ => trivial⟩]
  unfold ordered
  extract_lets s jp
  have jp' (early) : Weighs (sided w 0) (jp early) (l + (3 * a + (d + if early.isSome then 0 else r))) := by
    refine costs_ite (fun _ => trivial) ?_
    extract_lets rest
    have rest' (y) : Weighs (sided w 0) (rest y) (3 * a + (d + if early.isSome then 0 else r)) := by
      refine costs_add (weighs_step ask ..) ?_
      rintro ⟨_ | m, _ | p, k'⟩
      · trivial
      · trivial
      · exact costs_ite (fun _ => trivial) ((weighs_own reply ..).mono (Nat.le_add_left ..))
      · exact costs_ite (fun _ => trivial) (costs_le (weighs_keys ask ..) (fun _ => costs_add (m := 0) (weighs_solo _ (change _))
          fun _ => trivial) (by omega))
    exact costs_ite (fun _ => costs_add (costs_map (weighs_solo _ (list _))) rest') ((rest' 0).mono (Nat.le_add_left ..))
  have none' : Weighs (sided w 0) (jp none) (r + l + 3 * a + d) := (jp' none).mono (by simp; omega)
  split
  · exact costs_ite (fun _ => ⟨(reply _).trans (by omega), fun y => (jp' (some y)).mono (by
      have := reply (.coin ‹_›); simp only [sided, Sum.elim_inl, Option.isSome_some, if_true]; omega)⟩) none'
  · exact none'
variable (move : ∀ x : Move (scheme F T N), w (.inl (.move x)) ≤ if x.isOracle then a else m) (step : r + l + 3 * a + d ≤ m)
  (fall : ∀ i, w (.inl (.move (.corrupt i))) + w (.inl (.point i)) ≤ m) (name : ∀ σ, w (.inr σ) ≤ m)
include oracle stream list reply change move step fall name
theorem weighs_serving (e whole x) (k : Desk Λ) : Weighs (sided w 0) (serving Λ T N h loads F e whole x k) (rate a 0 m x) := by
  rcases x with (x | z | x | ⟨i, o⟩ | j | z | _) | σ
  · refine costs_map (costs_ite (fun _ => weighs_solo _ ((move x).trans ?_)) trivial)
    simp only [rate, isOracle, isMessage]; cases x.isOracle <;> simp
  · exact costs_map (weighs_solo _ ((stream z).trans (by simp [rate, isOracle])))
  · exact costs_map (weighs_note ..)
  · exact costs_ite (fun _ => trivial) ((weighs_ordered oracle stream list reply change ..).mono (step.trans (by simp [rate, isMessage])))
  · refine costs_ite (fun _ => trivial) (costs_le (weighs_solo _ le_rfl) (m := w (.inl (.point j))) (fun u => costs_elim trivial fun u =>
      costs_add (m := 0) (weighs_solo _ le_rfl) fun _ => costs_add (n := 0) (m := 0) (weighs_shows ..) fun _ => trivial)
      ((fall j).trans (by simp [rate, isMessage])))
  · exact costs_ite (fun _ => costs_map (weighs_note ..)) trivial
  · trivial
  · exact costs_ite (fun _ => trivial) (costs_ite (fun _ => ⟨(name _).trans (by simp [rate, isMessage]), fun _ => trivial⟩)
      fun _ _ => ⟨(name _).trans (by simp [rate, isMessage]), fun _ => trivial⟩)
theorem weighs_wired {A : Adversary Λ T N F} {qH q M : ℕ} (u : Counted Λ T N F A qH q M) :
    Weighs w (wired Λ T N h loads F c whole A ()) (a * qH + m * M) := by
  refine costs_drawn fun e => costs_add (m := 0) (costs_serve (w := sided w 0) (fun x t => ?_)
    ((costs_serve (weighs_serving oracle stream list reply change move step fall name e whole) (weighs_counted u a 0 m) _).mono (by simp)) _)
    fun _ => trivial
  rcases x with x | x
  · exact ⟨le_rfl, fun _ => trivial⟩
  cases x with
  | read z => exact costs_elim (fun _ _ => trivial) fun _ => trivial
  | _ => trivial
end
open Counting
variable {A : Adversary Λ T N F} {qH q M : ℕ} (u : Counted Λ T N F A qH q M)
include u
/-- The adversary in the game with one party makes at most qH + 6 M calls of any kind. -/
theorem within : Law.Calls (fun _ => true) (wired Λ T N h loads F c whole A ()) (qH + 6 * M) := by
  have := weighs_wired (h := h) (loads := loads) (c := c) (whole := whole) (w := fun _ => 1) (a := 1) (l := 1) (r := 1) (d := 1) (m := 6) (fun _ => le_rfl)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun x => by split_ifs <;> simp) le_rfl (fun _ => by simp)
    (fun _ => by simp) u
  rw [one_mul] at this
  exact this.calls fun _ => le_rfl
theorem bounded : After.Bounded F T N (Solo.forger T N F c h (wired Λ T N h loads F c whole A)) (qH + 6 * M) (M + 1) := by
  have a := weighs_wired (h := h) (loads := loads) (c := c) (whole := whole) (w := fun x => (asks x).toNat) (a := 1) (l := 0) (r := 0) (d := 0) (m := 3)
    (fun _ => le_rfl) (fun _ => zero_le_one) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun x => by cases x <;> simp [asks, Move.isOracle]) le_rfl (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) u
  have b := weighs_wired (h := h) (loads := loads) (c := c) (whole := whole) (w := fun x => (steps x).toNat) (a := 0) (l := 0) (r := 1) (d := 0) (m := 1)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => Nat.zero_le _) le_rfl
    (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) u
  have m := weighs_wired (h := h) (loads := loads) (c := c) (whole := whole) (w := fun x => (moves x).toNat) (a := 0) (l := 0) (r := 0) (d := 1) (m := 1)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun x => by cases x <;> simp [moves, Move.isOracle]) le_rfl (fun _ => le_rfl) (fun _ => Nat.zero_le _) u
  have := forger_calls (a.calls fun _ => le_rfl) (b.calls fun _ => le_rfl) (m.calls fun _ => le_rfl)
  rwa [show 1 * qH + 3 * M + 3 * (0 * qH + 1 * M) = qH + 6 * M by ring, show 0 * qH + 1 * M + 1 = M + 1 by ring] at this
omit u in
theorem costs : Costs := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ u _ _ => bounded u
end Graupel.Adaptive.Keygen.Wire
