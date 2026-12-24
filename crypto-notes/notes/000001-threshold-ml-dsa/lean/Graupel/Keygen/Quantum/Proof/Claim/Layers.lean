import Graupel.Keygen.Quantum.Statement.Late
import Graupel.Keygen.Quantum.Proof.Named
import Graupel.Keygen.Program.Proof.QuantumWire
import Graupel.Keygen.Links.Proof.Costs
/-! # The engine's solvers, its simulator and the translator pass calls -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Quantum.Layers
open Classical Common Common.Threshold Links Links.Counts
open Whole (Host)
open Program (rules draw translate translator names)
open Program.Quantum (Cheap Few Lean Answers top shape onCalls)
open Moulin.Engine (Setup Face After Rules Crs Mode Top Mid Move World)
open MoulinUnaided.EngineWire.Join (netMark)
open MoulinUnaided.Engine.Shared (Naming simulator trapdoors forTrapdoor solving)
open MoulinUnaided.Joined (cnt_crs via_calls)
open MoulinUnaided.JoinedReal (cnt_trapdoors cnt_shared)
open Graupel.Proof.Whole (costs_map costs_then costs_ite costs_serve costs_via costs_le)
attribute [local irreducible] Program.layout names Moulin.Engine.crs trapdoors

section
variable {Q Q' Z α β σ : Type} {R : Q → Type} {R' : Q' → Type} {W : Z → Type} {n : ℕ} {P : α → Prop}
theorem leaves_seq {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hp : Leaves P p) (hf : ∀ a, P a → Leaves P' (f a)) :
    Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw d k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun v => ih v (hp v)
theorem leaves_all (h : ∀ a, P a) (p : Prog Q R α) : Leaves P p := by
  induction p with
  | ret a => exact h a
  | draw d k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_after {P' : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (hf : ∀ a, Leaves P' (f a)) : Leaves P' (p >>= f) :=
  leaves_seq (leaves_all (P := fun _ => True) (fun _ => trivial) p) fun a _ => hf a
theorem leaves_ite {p p' : Prog Q R α} {b : Prop} {i : Decidable b} (h : b → Leaves P p) (h' : Leaves P p') : Leaves P (@ite _ b i p p') := by
  cases i; exacts [h', h ‹_›]
theorem leaves_kept {g : (x : Q) → σ → Prog Q' R' (R x × σ)} {B : σ → Prop} (keep : ∀ x s, B s → Leaves (B ·.2) (g x s))
    (p : Prog Q R α) {s} (hs : B s) : Leaves (B ·.2) (p.serve g s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw d k ih => exact fun b => ih b hs
  | ask x k ih => exact leaves_seq (keep x s hs) fun r hr => ih r.1 hr
theorem spends_leaves {c : Q → Bool} {p : Prog Q R α} {B : α → Prop} (h : Law.Spends c p n fun a _ => B a) (l : Leaves P p) :
    Law.Spends c p n fun a _ => B a ∧ P a := by
  induction p generalizing n with
  | ret a => exact ⟨h, l⟩
  | draw d k ih => exact fun b hb => ih b (h b hb) (l b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r) (l r)⟩
theorem spends_lower {p : Prog Z W α} {B : α → ℕ → Prop} (h : Law.Spends (fun _ => true) p n B) :
    Law.Spends (Sum.elim (fun _ => false) fun _ => true) (Hop.lower p) n B := by
  induction p generalizing n with
  | ret b => exact h
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_lower {c : Empty → Bool} (p : Prog Z W α) : Law.Calls (onBelow c) (Hop.lower p) 0 := by
  induction p with
  | ret b => trivial
  | draw q f ih => exact fun b _ => ih b
  | ask x f ih => exact ⟨le_rfl, ih⟩
theorem leans_plain {f : Prog (Empty ⊕ Z) (Two Nothing W) α} (u : Law.Plain (fun _ => true) f n) : Leans (fun _ => false) f n := by
  induction f generalizing n with
  | ret b => trivial
  | draw q f ih => exact u.elim
  | ask x f ih => rcases x with x | x; exacts [x.elim, ⟨u.2.1, fun r => ih r (u.2.2 r)⟩]
end

/-! ## The solvers -/
section
variable {G : Setup} {F : Face G} {α : Type} {K : After F α} {c : F.Q → Bool} {w w' : ℕ} {B : K.σ → Prop}
/-- The steps of the later game keep B, and its last step makes at most w' calls on states that meet B. -/
structure Thrifty (K : After F α) (c : F.Q → Bool) (w w' : ℕ) (B : K.σ → Prop) : Prop where
  cheap : Cheap ({ K with last := fun _ _ => pure false } : After F α) c w
  init : Leaves (B ·.2) K.init
  around : ∀ x s, B s → Leaves (B ·.2) (K.around x s)
  last : ∀ a s, B s → Law.Calls (fun _ => true) (K.last a s) w'
  le : w ≤ w'
variable {P J ι β : Type} {str : P → J} {ans : P → (x : Move F) → World G → Mid F (x.Reply × World G)}
  {pre : ι → Moulin.Engine.M β} {post : β → Mid F P} {accept : World G → Prop}
theorem passes_shape (k : Thrifty K c w w' B) {D : P → Prop}
    (base : ∀ p y z, c y → ans p (.base y) z = (fun r => (some r, z)) <$> Coin.call (Top.base y))
    (few : ∀ p x z, D p → ¬ netMark c false x → Few c (ans p x z) (netMark (!c ·) true x).toNat)
    (start : ∀ b, Law.Spends (top (fun _ => true) true) (ofCoins (post b)) 0 fun p _ => D p) :
    Passes (shape K str ans pre post accept) (netMark c false) (fun _ => false) 1 w' 0 := by
  refine ⟨fun x s hx => ?_, ⟨fun t => D t.1 ∧ B t.2.2, fun j => spends_lower ?_, fun x t hx ht => spends_lower (Law.spends_map.2 ?_),
    fun a t ht => Law.calls_iff.2 (spends_lower (Law.calls_iff.1 (Law.calls_map.2 (k.last _ _ ht.2))))⟩,
    fun _ => True, fun _ => Law.calls_iff.1 (calls_lower _), fun _ _ _ _ => Law.calls_iff.1 (calls_lower _), fun _ _ _ => calls_lower _⟩
  · obtain ⟨f, u, e⟩ := Program.Quantum.shape_pointwise (str := str) (pre := pre) (post := post) (accept := accept) (K := K)
      k.cheap.marked base x s hx
    exact ⟨f, leans_plain u, e⟩
  · refine Law.spends_bind.2 (Law.spends_of_calls Program.Quantum.calls_draws (Nat.zero_le _) fun b m hm => Law.spends_bind.2
      ((spends_leaves (Law.spends_of_calls (P := fun _ _ => True) k.cheap.init (k.le.trans (by omega)) fun _ _ _ => trivial) k.init).imp
        fun y _ hy => Law.spends_bind.2 (spends_leaves (Program.Quantum.spends_serve (fun x s hx => ?_) (start b) _ _)
          (leaves_kept k.around _ hy.2))))
    cases x <;> first | exact absurd rfl hx | exact fun _ _ => trivial
  · have n := k.cheap.few (few _ x t.2.1 ht.1 hx) t.2.2
    rw [show After.around ({ K with last := fun _ _ => pure false } : After F α) = K.around from funext fun x => by cases x <;> rfl] at n
    refine spends_leaves (Law.spends_of_calls n ?_ fun _ _ _ => ht.1) (leaves_kept k.around _ ht.2)
    exact (Nat.mul_le_mul_left _ (Bool.toNat_le _)).trans ((mul_one _).le.trans k.le)
variable (ν : Naming G) (ρ : Rules G)
theorem passes_under (k : Thrifty K c w w' B) (pre : ι → Moulin.Engine.M β) {f : β → _ → Crs ν.N × Mode F} (accept)
    (hf : ∀ b π, Lean c (f b π).2) : Passes (MoulinUnaided.Engine.Shared.under ν ρ K pre (fun b => trapdoors ν >>= fun π => pure (f b π)) accept)
      (netMark c false) (fun _ => false) 1 w' 0 :=
  passes_shape (str := Prod.fst) (ans := fun p => MoulinUnaided.Engine.Shared.answer ρ (ν.str p.1) p.2) (D := fun p => Lean c p.2) k
    (fun p _ _ hy => Program.Quantum.answer_base ρ MoulinUnaided.Engine.Shared.noStr p.2 (k.cheap.outer _ hy) _)
    (fun _ x z hp hx => Program.QuantumWire.few_shared ρ k.cheap _ hp x hx z)
    fun b => Program.Quantum.spends_post (cnt_trapdoors (fun _ _ => rfl) _) (hf b)
end

/-! ## A later protocol whose last step is cheap on the states that occur -/
section
variable {α : Type} {H : Host α} {o : H.Q → Bool} {T N R n w w' : ℕ} {C : Finset Party} {B : H.S → Prop}
theorem kept_draw (marked : Answers H o) (init : Law.Calls (fun _ => true) H.init w ∧ Leaves (B ·.2) H.init)
    (other : ∀ x s, ¬ o x → Law.Calls (fun _ => true) (H.answer x s) w) (answer : ∀ x s, B s → Leaves (B ·.2) (H.answer x s))
    (entered : ∀ rows s, Law.Calls (fun _ => true) (H.enter rows s) w) (enter : ∀ rows s, B s → Leaves B (H.enter rows s))
    (last : ∀ a s, B s → Law.Calls (fun _ => true) (H.last a s) w') (le : w ≤ w') :
    Thrifty ((draw H T N C R).after Program.layout) (onCalls o) w w' (B ·.1) := by
  refine ⟨⟨?_, fun _ => Program.Quantum.outer_of, fun _ _ => ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩, Law.calls_map.2 init.1, ?_,
    fun _ _ _ => Program.Quantum.calls_if (Law.calls_map.2 (Law.calls_map.2 (entered _ _))) trivial, fun _ _ => trivial⟩,
    leaves_seq init.2 fun _ h => h, ?_, fun a t h => Law.calls_map.2 (last a _ h), le⟩
  · rintro (x | x) t hx
    exacts [Program.Quantum.functionality_pointwise marked (.inl x) t hx, by cases hx]
  · rintro (x | ⟨_ | v, y | _⟩) t hx
    exacts [Law.calls_map.2 (other x _ hx), Program.Quantum.calls_if (fun _ _ => trivial) trivial, trivial, trivial,
      Program.Quantum.calls_if (Law.calls_map.2 fun _ _ => Law.calls_map.2 (entered _ _)) trivial]
  rintro ((x | ⟨_ | v, y | _⟩) | _ | ⟨v, e⟩) t h
  · exact leaves_seq (answer x _ h) fun _ h => h
  · exact leaves_ite (fun _ => leaves_after _ fun _ => h) h
  · exact h
  · exact h
  · exact leaves_ite (fun _ => leaves_seq (P := fun r : Unit × H.S => B r.2)
      (leaves_after _ fun _ => leaves_seq (enter _ _ h) fun _ h => h) fun _ h => h) h
  · exact leaves_after _ fun _ => h
  · exact leaves_ite (fun _ => leaves_seq (P := fun r : Unit × H.S => B r.2) (leaves_seq (enter _ _ h) fun _ h => h) fun _ h => h) h
variable (ν : Naming (Program.setup T N C R))
theorem passes_forTrapdoor (k : Thrifty ((draw H T N C R).after Program.layout) (onCalls o) w w' (B ·.1)) (r) :
    Passes (forTrapdoor ν (rules T N C R n) ((draw H T N C R).after Program.layout) r) (Program.Quantum.mark o) (fun _ => false) 1 w' 0 := by
  rw [Program.Quantum.mark_eq]
  exact passes_under ν _ k _ _ fun _ _ => by unfold Lean; exact Program.Quantum.few_real _ _
attribute [local irreducible] Lean in
theorem passes_solving (k : Thrifty ((draw H T N C R).after Program.layout) (onCalls o) w w' (B ·.1)) {ι : Type} (i back) (pre : ι → _) :
    Passes (solving ν (rules T N C R n) ((draw H T N C R).after Program.layout) i back pre) (Program.Quantum.mark o) (fun _ => false) 1 w' 0 := by
  rw [Program.Quantum.mark_eq]
  exact passes_under ν _ k pre _ fun _ _ => Program.QuantumWire.lean_shared _ k.cheap ..

/-! ## The simulator and the translator -/
theorem calls_inIdeal {G : Setup} {F : Face G} {c : F.Q → Bool} {a : F.Q ⊕ Empty → Bool} (e : ∀ y, a (.inl y) = c y) {β : Type} {p : Mid F β} {k}
    (h : MoulinUnaided.Joined.Cnt (top c false) p k) : Law.Calls a (Moulin.Engine.inIdeal p) k :=
  via_calls (fun | .base y => ⟨(congrArg Bool.toNat (e y)).le, fun _ => trivial⟩ | .draw .. => fun _ _ => trivial | .enter .. => trivial) h
theorem passes_simulator : Passes (simulator (F := (Program.rest H T N C R).face) (α := α) ν (rules T N C R n)) (Program.Quantum.mark o)
    (onCalls o) 0 0 1 := by
  have first {c : (Program.rest H T N C R).Call → Bool} {a : (Program.rest H T N C R).Call ⊕ Empty → Bool} (e : ∀ y, a (.inl y) = c y) (i k) :
      Law.Calls a ((simulator (F := (Program.rest H T N C R).face) (α := α) ν (rules T N C R n)).first i) k :=
    Law.calls_mono (calls_inIdeal (F := (Program.rest H T N C R).face) e (cnt_crs.bind (m := 0) fun _ => (cnt_trapdoors (fun _ _ => rfl) _).bind (m := 0) fun _ => .pure _))
      (Nat.zero_le _)
  rw [Program.Quantum.mark_eq]
  refine ⟨fun x t hx => ?_, ⟨fun _ => True, fun i => Law.calls_iff.1 (first (fun _ => rfl) i _), fun x t hx _ => Law.calls_iff.1 ?_,
    fun _ _ _ => trivial⟩, fun _ => True, fun i => Law.calls_iff.1 (first (fun _ => rfl) i _), fun x t _ _ => Law.calls_iff.1 ?_,
    fun _ _ _ => trivial⟩
  · obtain ⟨y | y, hy, rfl⟩ := Program.Quantum.base_of hx
    · exact ⟨.ask (.inl (.inl y)) fun r => .ret (some r), ⟨hy, fun r => ⟨_, rfl⟩⟩, by
        simp only [simulator, MoulinUnaided.Engine.Shared.answer]; erw [Program.Quantum.answer_base _ _ _ rfl]; rfl⟩
    · cases hy
  · exact Law.calls_mono (calls_inIdeal (c := onCalls o) (fun _ => rfl) (.map _ (cnt_shared (b := onCalls o) (t := false) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => by exact ⟨le_rfl, fun _ => trivial⟩) ..))) (by simpa using hx)
  · exact Law.calls_mono (calls_inIdeal (c := (!onCalls o ·)) (fun _ => rfl) (.map _ (cnt_shared (b := (!onCalls o ·)) (t := true)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => by exact ⟨le_rfl, fun _ => trivial⟩) ..))) (Bool.toNat_le _)
theorem is_translate : Is (behind (translator H T N C R) [] Prod.fst) (translate H T N C R) (onCalls o) (Program.Quantum.idealMark H o) 0 0 1 := by
  have r := Program.Quantum.relays_translator (H := H) (o := o) (T := T) (N := N) (C := C) (R := R) (V := Unit) fun _ _ => 0
  refine .behind r.pointwise r.quiet fun x s _ => ?_
  rcases x with x | ⟨_ | v, _ | _⟩ <;> simp only [translator] <;> (try split_ifs) <;> first
    | trivial | exact ⟨Bool.toNat_le _, fun _ => trivial⟩ | exact fun _ _ => trivial
end

/-! ## Many sessions -/
variable {Λ : Tools} {T N R n Q : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}
theorem calls_answer (x : Links.Call Λ T N F) (y) : Law.Calls (fun _ => true) ((wire Λ T N C loads F).answer x y) 8960 := by
  obtain ⟨⟨s, c, l⟩, w⟩ := y
  refine Graupel.Proof.Whole.Costs.calls (w := reads 1 1 1 1)
    (costs_map (costs_serve (w := (paid 1 1 1 1).weight) weighs_below ?_ w)) ?_
  · rcases x with x | z | x | ⟨i, o⟩
    · refine costs_ite (fun _ => costs_then (weighs_oracles (fun _ => le_rfl) (weighs_move 1 x c)) ?_) trivial
      split <;> omega
    · exact ⟨show 1 ≤ _ by omega, fun _ => trivial⟩
    · exact ⟨show 1 ≤ _ by omega, fun _ => trivial⟩
    · exact costs_ite (fun _ => trivial) (costs_map (((paid 1 1 1 1).rated ..).step (k := 258)
        (by simp only [Rates.Fits, paid]; omega) o))
  · rintro (_ | _ | y)
    exacts [le_rfl, le_rfl, by cases y <;> exact le_rfl]
theorem calls_mapM {Z ι β : Type} {V : Z → Type} {f : ι → Prog Z V β} {k : ℕ} (h : ∀ i, Law.Calls (fun _ => true) (f i) k) (l : List ι) :
    Law.Calls (fun _ => true) (l.mapM f) (k * l.length) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact Hop.calls_le (h a) (fun _ => Hop.calls_add (m := 0) ih fun _ => trivial) (by simp [Nat.mul_succ]; omega)
theorem kept_many : Thrifty ((draw (many Λ T N C loads F Q) T N C R).after Program.layout) (onCalls fun x => Late.shared (.inl x)) 8960 (8960 + 4 * Q)
    (·.1.2.length ≤ Q) := by
  refine kept_draw (H := many Λ T N C loads F Q) (B := (·.2.length ≤ Q)) ?_ ⟨trivial, Nat.zero_le Q⟩ ?_ ?_
    (fun _ _ => Program.Quantum.calls_if trivial trivial) (fun rows s h => leaves_ite (fun l => ?_) h) (fun a s h => Law.calls_map.2 (Law.calls_mono (calls_mapM (k := 4)
      (fun y => ?_) _) (by omega))) (Nat.le_add_right ..)
  · rintro (z | _ | _) u hx <;> cases hx
    exact ⟨call (Sum.inl z), by exact ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  · rintro (z | _ | ⟨s, x⟩) u hx
    · exact absurd rfl hx
    · trivial
    · show Law.Calls _ (match u.2.lookup s with | some y => _ | none => _) _
      split
      exacts [Program.Quantum.calls_if (Law.calls_map.2 (calls_answer ..)) trivial, trivial]
  · rintro (z | _ | ⟨s, x⟩) u h
    · exact fun _ => h
    · exact h
    · show Leaves _ (match u.2.lookup s with | some y => _ | none => _)
      split
      exacts [leaves_ite (fun _ => leaves_after _ fun _ => (List.length_map _).le.trans h) h, h]
  · exact (List.length_append ..).le.trans l.1
  · exact Law.calls_map.2 (Graupel.Proof.Whole.Costs.calls (w := fun _ => 1)
      (costs_via (w := fun _ => 1) (fun _ => ⟨le_rfl, fun _ => trivial⟩) (weighs_goal 1 ..)) fun _ => le_rfl)
variable (ν : Naming (Program.setup T N C R))
theorem many_forTrapdoor (r) : Passes (forTrapdoor ν (rules T N C R n) ((draw (many Λ T N C loads F Q) T N C R).after Program.layout) r)
    (Program.Quantum.mark fun x => Late.shared (.inl x)) (fun _ => false) 1 (8960 + 4 * Q) 0 :=
  passes_forTrapdoor (H := many Λ T N C loads F Q) (B := (·.2.length ≤ Q)) ν kept_many r
theorem many_solving {ι : Type} (i back) (pre : ι → _) :
    Passes (solving ν (rules T N C R n) ((draw (many Λ T N C loads F Q) T N C R).after Program.layout) i back pre)
      (Program.Quantum.mark fun x => Late.shared (.inl x)) (fun _ => false) 1 (8960 + 4 * Q) 0 :=
  passes_solving (H := many Λ T N C loads F Q) (B := (·.2.length ≤ Q)) ν kept_many i back pre
theorem many_simulator : Passes (simulator (F := (Program.rest (many Λ T N C loads F Q) T N C R).face) (α := Forgery types) ν (rules T N C R n))
    (Program.Quantum.mark fun x => Late.shared (.inl x)) (onCalls fun x => Late.shared (.inl x)) 0 0 1 := passes_simulator ν
theorem many_translate : Is (behind (translator (many Λ T N C loads F Q) T N C R) [] Prod.fst) (translate (many Λ T N C loads F Q) T N C R) (onCalls fun x => Late.shared (.inl x)) Late.shared 0 0 1 := by
  have e : Late.shared (Λ := Λ) (T := T) (N := N) (F := F) =
      Program.Quantum.idealMark (many Λ T N C loads F Q) fun x => Late.shared (.inl x) := funext fun | .inl _ => rfl | .inr _ => rfl
  conv => enter [4]; rw [e]
  exact is_translate
end Graupel.Keygen.Quantum.Layers
