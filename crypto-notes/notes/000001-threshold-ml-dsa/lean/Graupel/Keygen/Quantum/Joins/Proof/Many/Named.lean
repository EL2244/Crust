import Graupel.Keygen.Quantum.Joins.Statement.Late
import Graupel.Keygen.Quantum.Proof.Late.Many
import Graupel.Keygen.Quantum.Proof.Ideal.Front
import Graupel.Keygen.Joins.Proof.Many.Costs
import Graupel.Keygen.Joins.Proof.Wire.Costs
import Graupel.Keygen.Joins.Proof.Engine.Costs
/-! # The three reductions pass calls and keep the counts -/
noncomputable section
namespace Graupel.Keygen.Quantum.Joins
open Classical Finset Function Common Whole _root_.Graupel.Keygen.Joins
open Links (Tools)
open Links.Counts (Weighs Rates reads paid weighs_below)
open Common.Hop (Weigh calls_ite calls_le calls_via calls_one calls_call)
open Graupel.Proof.Whole (costs_le costs_map costs_then costs_ite costs_via costs_serve sided)
open Links.Joins (Among guessing atRun among' outside sit wire many)
open Links.Joins.Many (rate rate_guessing)

/-! ## Replies exist -/
theorem some_out {Q β : Type} {R : Q → Type} (ne : ∀ x, Nonempty (R x)) (p : Prog Q R β) : Nonempty β := by
  induction p with
  | ret a => exact ⟨a⟩
  | draw l k ih => exact ih l.support_nonempty.some
  | ask x k ih => exact ih (ne x).some
section
variable {Λ : Tools} {D α : Type}
instance some_later {F : After D α} (x : F.Q) : Nonempty (F.R x) :=
  (some_out (fun z => ⟨z.dist.support_nonempty.some⟩) (F.answer x F.init)).map Prod.fst
instance some_call (z : Oracle ⊕ Stream) : Nonempty (Two Oracle.Ans Stream.Ans z) := ⟨(dist z).support_nonempty.some⟩
instance some_engine {F : After D α} : (x : Whole.Joins.Call F ⊕ Names) → Nonempty (Tamper.Named (Whole.Joins.Call.Ans F) Names x)
  | .inl (.inl x) => some_later x | .inl (.inr (.inl z)) => some_call z | .inl (.inr (.inr _)) => ⟨none⟩ | .inr _ => ⟨()⟩
instance some_wire {F : After Λ.Hist α} : (x : Links.Joins.Call Λ F ⊕ Names) → Nonempty (Tamper.Named (Links.Joins.Call.Ans Λ F) Names x)
  | .inl (.inl x) => some_later x | .inl (.inr (.inl z)) => some_call z | .inl (.inr (.inr (.inl _))) => ⟨0⟩
  | .inl (.inr (.inr (.inr _))) => ⟨none⟩ | .inr _ => ⟨()⟩
instance some_among {F : After Λ.Hist α} : (x : Among Λ F ⊕ Names) → Nonempty (Tamper.Named (Among.Ans Λ F) Names x)
  | .inl (.pub z) => ⟨z.dist.support_nonempty.some⟩ | .inl (.name _) | .inr _ => ⟨()⟩ | .inl (.within ..) => ⟨none⟩
  | .inl (.later x) => some_later x
end

/-! ## The reduction to the ideal key generation -/
section
open Whole.Joins (toIdeal tied)
open Whole.Joins.Tally
variable (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {D α : Type} (F : After D α)
theorem routine (x s) (hx : Whole.Joins.isOracle F x) : ∃ f, (toIdeal T N C loads F).host x s = (·, s) <$> f ∧
    Leans (Keygen.Joins.Ideal.isOracle F) f 1 ∧ ∀ k, Weigh (Keygen.Joins.Ideal.isOracle F) k f (max k 1) := by
  obtain ⟨K, named, s⟩ := s
  rcases x with (x | (z | ω | ω | ω) | _) | _ <;> try cases hx
  · exact ⟨.ask (.inl (.later x)) .ret, rfl, ⟨hx, fun r => ⟨r, rfl⟩⟩, fun k => ⟨hx, le_max_left .., fun _ => trivial⟩⟩
  · exact ⟨.ask (.inl (.oracle z)) .ret, rfl, ⟨rfl, fun r => ⟨r, rfl⟩⟩, fun k => ⟨rfl, le_max_left .., fun _ => trivial⟩⟩
  all_goals exact ⟨_, rfl, Ideal.either (P := fun f => Leans (Keygen.Joins.Ideal.isOracle F) f 1 ∧
    ∀ k, Weigh (Keygen.Joins.Ideal.isOracle F) k f (max k 1)) ⟨trivial, fun _ => trivial⟩
    ⟨⟨one_pos, fun _ => trivial⟩, fun k => ⟨le_max_right .., fun _ => trivial⟩⟩⟩
theorem leans_toIdeal (x s) (hx : Whole.Joins.isOracle F x) :
    ∃ f, Leans (Keygen.Joins.Ideal.isOracle F) f 1 ∧ (toIdeal T N C loads F).host x s = (·, s) <$> f :=
  let ⟨f, e, l, _⟩ := routine T N C loads F x s hx; ⟨f, l, e⟩
theorem passes_toIdeal : Passes (toIdeal T N C loads F) (Whole.Joins.isOracle F) (Keygen.Joins.Ideal.isOracle F) 1 3 3 := by
  refine ⟨leans_toIdeal T N C loads F, ⟨fun _ => True, fun y => ?_, fun x s hx _ => ?_, fun _ _ _ => trivial⟩,
    fun _ => True, fun y => ?_, fun x s hx _ => ?_, fun _ _ _ => trivial⟩ <;> refine Law.calls_iff.1 ?_
  · intro _ _ _ _ _ _ _ _ _ _ _ _
    exact Whole.Counting.dite_calls (fun _ => ⟨Nat.zero_le _, fun _ _ _ => trivial⟩) fun _ _ _ => trivial
  · obtain ⟨K, named, s⟩ := s
    rcases x with (x | z | ⟨i, r, d⟩) | σ
    · exact Law.calls_map.2 (calls_call _ ((Bool.toNat_le _).trans (by omega)))
    · exact absurd rfl hx
    · refine calls_ite trivial (calls_le (m := 0) (calls_via (k := 1) (Whole.Counting.step_calls T N C loads s i r) fun z => ?_) (fun y => ?_) le_rfl)
      · rcases z with z | (ω | ω | ω)
        · exact calls_one _
        all_goals exact calls_ite trivial (calls_one _)
      · exact calls_ite ⟨le_rfl, fun _ => calls_ite ⟨le_rfl, fun _ => trivial⟩ trivial⟩ (calls_ite ⟨le_rfl, fun _ => trivial⟩ trivial)
    · trivial
  · exact first_calls T N C loads F (c := (!Keygen.Joins.Ideal.isOracle F ·)) (fun _ => (Bool.toNat_le _).trans (by omega)) y
  · obtain ⟨K, named, s⟩ := s
    rcases x with (x | z | ⟨i, r, d⟩) | σ
    · exact Law.calls_map.2 (calls_call _ ((Bool.toNat_le _).trans (by omega)))
    · exact absurd rfl hx
    · refine calls_ite trivial (calls_le (m := 2) (calls_via (k := 0) (Whole.Counting.step_calls T N C loads s i r) fun z => ?_) (fun y => ?_)
        (by omega))
      · exact relay_calls F (c := (!Keygen.Joins.Ideal.isOracle F ·)) (k := 0) (fun _ => le_rfl) _ z
      · exact calls_ite ⟨one_le_two, fun _ => calls_ite ⟨le_rfl, fun _ => trivial⟩ trivial⟩ (calls_ite ⟨one_le_two, fun _ => trivial⟩ trivial)
    · trivial
variable {T N C loads F} {q d h M : ℕ}
theorem acts_tied {A : Whole.Joins.Adversary T N C loads F} (u : Acts (Whole.Joins.isOracle F) q d h A) (s : Sends (Whole.Joins.isOracle F) A M) :
    Acting (tied T N C loads F A) q d (h + 3 * M) (M + 1) := by
  have : Nonempty α := some_out some_engine (A ())
  obtain ⟨k, hk⟩ := Acts.finite (R := Tamper.Named (Whole.Joins.Call.Ans F) Names) u
  refine ⟨Acts.run (R := Tamper.Named (Whole.Joins.Call.Ans F) Names) u (toIdeal T N C loads F) (B := fun _ => True) (w₁ := 0) (w := 3) (w₃ := 0)
    (leans_toIdeal T N C loads F) s (fun y => Law.calls_iff.1 (first_calls T N C loads F (fun _ => le_rfl) y))
    (fun x t hx _ => Law.calls_iff.1 (Law.calls_mono (host_calls T N C loads F (c := Keygen.Joins.Ideal.isOracle F) (k := 1) (k' := 3) (j := 0)
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => rfl) le_rfl (fun x => by cases e : F.isOracle x <;> simp [Keygen.Joins.Ideal.isOracle, e]) x t)
      (by simp [hx]))) fun _ _ _ => trivial, fun t => (Whole.Joins.costs T N C loads D α F A k M ⟨hk (), s ()⟩ t).2⟩
end

variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {α : Type} {F : After Λ.Hist α} {a b e Q g q d h M : ℕ}

/-! ## The simulator -/
theorem leans_simulator (x s) (hx : single x) : ∃ f, Leans (Whole.Joins.isOracle F) f 2 ∧ (simulator T N C F).host x s = (·, s) <$> f := by
  rcases x with (x | z | x | _) | _ <;> try cases hx
  · exact ⟨.ask (Sum.inl (Sum.inl (Sum.inl x))) .ret, ⟨(Bool.or_false _).symm.trans hx, fun r => ⟨r, rfl⟩⟩, rfl⟩
  · exact ⟨.ask (Sum.inl (Sum.inl (Sum.inr (Sum.inl z)))) .ret, ⟨rfl, fun r => ⟨r, rfl⟩⟩, rfl⟩
  · exact ⟨_, Late.leans_look s.2.2 x, rfl⟩
theorem profile_simulator : (simulator T N C F).Profile single (Whole.Joins.isOracle F) (max · 2) := fun x s hx => by
  rcases x with (x | z | x | _) | _ <;> try cases hx
  · exact ⟨.ask (Sum.inl (Sum.inl (Sum.inl x))) .ret, rfl, fun _ =>
      ⟨(Bool.or_false _).symm.trans hx, le_max_left .., fun _ => trivial⟩⟩
  · exact ⟨.ask (Sum.inl (Sum.inl (Sum.inr (Sum.inl z)))) .ret, rfl, fun _ => ⟨rfl, le_max_left .., fun _ => trivial⟩⟩
  · refine ⟨_, rfl, fun k => ?_⟩
    unfold Late.look; split
    · exact ⟨show 1 ≤ max k 2 by omega, fun _ => ⟨show 1 ≤ max k 2 - 1 by omega, fun _ => trivial⟩⟩
    · cases s.2.2.com x; exacts [⟨show 1 ≤ max k 2 by omega, fun _ => trivial⟩, trivial]
theorem weighs_simulated (x d) (hx : ¬ single x) : Weighs (Links.Joins.ideal a b) (Links.Joins.simulated (Λ := Λ) T N C F x d) (a * 3 + b) := by
  obtain ⟨_, s, t⟩ := d
  rcases x with (x | z | x | ⟨i, o⟩) | σ
  · refine ⟨?_, fun _ => trivial⟩
    show (if F.isOracle x then a else b) ≤ _
    rw [if_neg (by simpa [single, Links.Joins.isOracle, Links.Joins.isHash] using hx)]; exact Nat.le_add_left ..
  · exact absurd rfl hx
  · exact absurd rfl hx
  · exact costs_ite (fun _ => trivial) (costs_map (Links.Joins.weighs_relay ..))
  · exact ⟨Nat.le_add_left .., fun _ => trivial⟩
theorem weighs_simulator (x s) (hx : ¬ single x) :
    Weighs (sided (Links.Joins.ideal a b) e) ((simulator T N C F).host x s) (a * 3 + b + 256 * e) := by
  have below (x d) (hx : ¬ single x) : Weighs (sided (Z := Late.Cell) (Links.Joins.ideal a b) e)
      ((Links.Joins.simulated (Λ := Λ) T N C F x d).via (R' := Two _ Late.Cell.Ans) fun y => .ask (.inl y) .ret) (a * 3 + b) :=
    costs_via (fun _ => ⟨le_rfl, fun _ => trivial⟩) (weighs_simulated x d hx)
  obtain ⟨n, s, t⟩ := s
  rcases x with (x | z | x | ⟨i, _ | _⟩) | σ
  any_goals exact (below _ _ hx).mono (Nat.le_add_right ..)
  · exact absurd rfl hx
  · exact costs_le (costs_via (w := fun _ => e) (fun _ => ⟨le_rfl, fun _ => trivial⟩) (Late.weighs_fetch ..)) (fun _ => below _ _ hx) (by omega)
  · exact (below (.inr σ) (n, s, t) hx).mono (Nat.le_add_right ..)
theorem once (y : Bool) : y.toNat ≤ if y then 1 else 0 := by cases y <;> simp
theorem other (y : Bool) : (!y).toNat ≤ if y then 0 else 1 := by cases y <;> simp
theorem calls_simulator (a b e : ℕ) {c : _ ⊕ Late.Cell → Bool} (l : ∀ y, (c (.inl y)).toNat ≤ if Whole.Joins.isOracle F y then a else b)
    (l' : ∀ z, (c (.inr z)).toNat ≤ e) (x s) (hx : ¬ single x) : Law.Calls c ((simulator T N C F).host x s) (a * 3 + b + 256 * e) :=
  (weighs_simulator x s hx).calls fun | .inl y => l y | .inr z => l' z
theorem passes_simulator : Passes (simulator T N C F) single (Whole.Joins.isOracle F) 2 259 1 :=
  ⟨leans_simulator, ⟨fun _ => True, fun _ _ _ => trivial, fun x s hx _ => Law.calls_iff.1 (calls_simulator 1 0 1
      (fun y => once (Whole.Joins.isOracle F y)) (fun _ => le_rfl) x s hx), fun _ _ _ => trivial⟩,
    fun _ => True, fun _ _ _ => trivial, fun x s hx _ => Law.calls_iff.1 (calls_simulator 0 1 0
      (fun y => other (Whole.Joins.isOracle F y)) (fun _ => le_rfl) x s hx), fun _ _ _ => trivial⟩
theorem acts_simulate {A : Links.Joins.Adversary Λ T N C loads F} (u : Acts single q d h A) (s : Sends single A M) :
    Acts (Whole.Joins.isOracle F) q d (h + 3 * M) (simulate T N C F A) ∧ Sends (Whole.Joins.isOracle F) (simulate T N C F A) M := by
  have : Nonempty α := some_out some_wire (A ())
  refine ⟨Acts.run (R := Tamper.Named (Links.Joins.Call.Ans Λ F) Names) u (simulator T N C F) (w := 3) (w₁ := 0) (w₃ := 0) (B := fun _ => True)
    leans_simulator s (fun _ _ _ => trivial) (fun x t hx _ => Law.calls_iff.1 ?_) fun _ _ _ => trivial,
    Late.sends_run leans_simulator (fun _ _ _ => trivial) (fun x t hx => ?_) (fun _ _ => trivial) s⟩
  · exact Law.calls_mono (calls_simulator 1 0 0 (fun y => once (Whole.Joins.isOracle F y))
      (fun _ => le_rfl) x t hx) (by simp [hx])
  · exact Law.calls_mono (calls_simulator 0 1 0 (fun y => other (Whole.Joins.isOracle F y))
      (fun _ => le_rfl) x t hx) (by simp [hx])

/-! ## The guess of the session -/
theorem run_guesser (A : (many Λ T N C loads F Q).Adversary) : (guesser T N C loads F Q g).run A = atRun g A := rfl
theorem leans_guesser (x s) (hx : shared x) : ∃ f, Leans single f 0 ∧ (guesser T N C loads F Q g).host x s = (·, s) <$> f := by
  rcases x with ((z | z) | _ | _ | x) | _ <;> try cases hx
  iterate 2 exact ⟨_, by exact ⟨rfl, fun r => ⟨r, rfl⟩⟩, rfl⟩
  exact ⟨.ask (.inl (.inl (.inl x))) .ret, ⟨(Bool.or_false _).trans hx, fun r => ⟨r, rfl⟩⟩, rfl⟩
theorem moves_le (x : Among Λ F ⊕ Names) (hx : ¬ shared x) {k} (l : a ≤ k) :
    a * (among' Links.Joins.isOracle x).toNat + a * (among' Links.Joins.isHash x).toNat + k * (among' Links.Joins.isMessage x).toNat ≤
      k * (moves x).toNat := by
  rcases x with (z | n | ⟨n, x | z | x | x⟩ | x) | σ
  · exact absurd rfl hx
  all_goals simp only [among', moves, shared, Links.Joins.isOracle, Links.Joins.isHash, Links.Joins.isMessage] at hx ⊢
  any_goals first | (simp; done) | (simp; omega)
  all_goals cases e : F.isOracle x <;> simp_all
theorem marked_guesser (x s) (hx : ¬ shared x) : Law.Calls (onBelow single) ((guesser T N C loads F Q g).host x s) (131 * (moves x).toNat) := by
  refine Law.calls_mono ((rate_guessing (a := 1) (b := 1) (c := 0) (k := 131) le_rfl (Nat.zero_le _) x s).calls ?_) (moves_le x hx (by omega))
  rintro (y | _)
  · show (single y).toNat ≤ rate 1 1 0 y
    simp only [rate, single]; cases Links.Joins.isOracle y <;> cases Links.Joins.isHash y <;> simp
  · exact le_rfl
theorem sent_guesser (x s) (hx : ¬ shared x) : Law.Calls (onBelow (!single ·)) ((guesser T N C loads F Q g).host x s) (moves x).toNat := by
  refine Law.calls_mono ((rate_guessing (a := 0) (b := 0) (c := 1) (k := 1) (Nat.zero_le _) le_rfl x s).calls ?_)
    ((moves_le x hx (Nat.zero_le _)).trans_eq (one_mul _))
  rintro (y | _)
  · show (!single y).toNat ≤ rate 0 0 1 y
    simp only [rate, single, Links.Joins.isMessage]
    cases Links.Joins.isOracle y <;> cases Links.Joins.isHash y <;> simp
  · exact le_rfl
theorem secret_guesser (x s) : Weighs (sided (fun _ => 0) 1) ((guesser T N C loads F Q g).host x s) 385 := by
  have out (z) : Weighs (sided (fun _ => 0) 1) (outside Λ F z) (reads 0 1 1 1 z) := by
    rcases z with (z | z) | z | z
    iterate 3 exact ⟨le_rfl, fun _ => trivial⟩
    cases z <;> exact ⟨le_rfl, fun _ => trivial⟩
  rcases x with (z | n | ⟨n, x⟩ | x) | σ
  · exact costs_then (out _) (Nat.zero_le _)
  · trivial
  · simp only [guesser, guessing]
    split_ifs with f
    swap; · trivial
    split
    · rename_i y _
      refine costs_map (costs_via out (costs_map (costs_map (costs_serve (w := (paid 0 1 1 1).weight) weighs_below ?_ y.2))))
      rcases x with x | z | x | ⟨i, o⟩
      · exact f.elim
      · exact ⟨Nat.zero_le _, fun _ => trivial⟩
      · exact ⟨Nat.zero_le _, fun _ => trivial⟩
      · exact costs_ite (fun _ => trivial) (costs_map (((paid 0 1 1 1).rated ..).step (k := 257) (by simp [Rates.Fits, paid]) o))
    exacts [⟨Nat.zero_le _, fun _ => trivial⟩, trivial]
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  · exact costs_ite (fun _ => trivial) (costs_ite (fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩) fun _ _ => trivial)
theorem passes_guesser : Passes (guesser T N C loads F Q g) shared single 0 516 1 := by
  refine ⟨leans_guesser, ⟨fun _ => True, fun _ => trivial, fun x s hx _ => Law.calls_iff.1 ?_, fun _ _ _ => trivial⟩,
    fun _ => True, fun _ => trivial, fun x s hx _ => Law.calls_iff.1 (Law.calls_mono (sent_guesser x s hx) (Bool.toNat_le _)), fun _ _ _ => trivial⟩
  refine Law.calls_mono ((Links.Many.costs_plus (rate_guessing (a := 1) (b := 1) (c := 0) (k := 131) le_rfl (Nat.zero_le _) x s)
    (secret_guesser x s)).calls ?_) ((Nat.add_le_add_right (moves_le x hx (by omega)) _).trans (by cases moves x <;> simp))
  rintro (y | _)
  · show (single y).toNat ≤ rate 1 1 0 y + 0
    simp only [rate, single]; cases Links.Joins.isOracle y <;> cases Links.Joins.isHash y <;> simp
  · exact le_rfl
theorem acts_atRun {A : (many Λ T N C loads F Q).Adversary} (u : Acts shared q d h A) (s : Law.Calls moves (A ()) M) :
    Acts single q d (h + 131 * M) (atRun g A) ∧ Sends single (atRun g A) M := by
  have : Nonempty α := some_out some_among (A ())
  exact ⟨Acts.run (R := Tamper.Named (Among.Ans Λ F) Names) u (guesser T N C loads F Q g) (w := 131) (w₁ := 0) (w₃ := 0) (B := fun _ => True)
    leans_guesser (fun _ => s) (fun _ => trivial) (fun x t hx _ => Law.calls_iff.1 (marked_guesser x t hx)) fun _ _ _ => trivial,
    Late.sends_run (L := guesser T N C loads F Q g) leans_guesser (fun _ => trivial) sent_guesser (fun _ _ => trivial) fun _ => s⟩
theorem named : Named := fun _ T N C loads _ F =>
  ⟨⟨passes_toIdeal T N C loads F, fun x s hx => let ⟨f, e, _, w⟩ := routine T N C loads F x s hx; ⟨f, e, w⟩⟩,
    ⟨passes_simulator, profile_simulator⟩, fun _ g => ⟨⟨run_guesser, passes_guesser⟩, fun _ _ _ h M u s => by
      obtain ⟨u₁, s₁⟩ := acts_atRun (g := g) u s
      obtain ⟨u₂, s₂⟩ := acts_simulate u₁ s₁
      exact (by ring : h + 131 * M + 3 * M + 3 * M = h + 137 * M) ▸ acts_tied u₂ s₂⟩⟩
end Graupel.Keygen.Quantum.Joins
