import Sylvanite.Spec.Cost.Data
import Sylvanite.Proof.Impl.ReduceLayer
import Sylvanite.Proof.Math.Protocol.Bytes.WireOmu
import Sylvanite.Proof.Math.Nizk.Defs
import Sylvanite.Proof.Math.PkCert.Key
import Sylvanite.Spec.Cost.Shown
import Sylvanite.Proof.Leak.Bound.Logic
import Sylvanite.Proof.Defs.Cost.PrfSimClaim
import Sylvanite.Spec.Sponge.Timed
import Sylvanite.Proof.Math.Oracle.Basic
/-! Lower bounds on time: each kind of step in Spec/Cost is charged. -/
open Aeneas Aeneas.Std
namespace Sylvanite.Witness.Steps
open Cost Final Leak _root_.Sylvanite.Comp
variable {X α : Type} {RX : X → Type}

theorem ticks_add (a : α) : ¬ Machine.Runs (X := X) (RX := RX)
    (.query (.inl (.tick 1)) fun _ => .query (.inl (.tick 1)) fun _ => .pure (some a)) 1 :=
  fun h => absurd (h.2 ()).1 (by simp)

theorem word_step (a : α) : ¬ Machine.Runs (X := X) (RX := RX) (.query (.inl .word) fun _ => .pure (some a)) 0 :=
  fun h => absurd h.1 (by simp)

theorem call_step (x : X) (a : α) : ¬ Machine.Runs (RX := RX) (.query (.inr x) fun _ => .pure (some a)) 0 ∧
    ¬ Machine.Calls (RX := RX) (.query (.inr x) fun _ => .pure a) 0 :=
  ⟨fun h => absurd h.1 (by simp), fun h => absurd (Cost.of_query h).1 (by simp)⟩

/-- Code that does not hash takes one step for each event of its trace. -/
theorem code_steps (a : α) (k n s) (h : ((code (fun _ => .ok a) fun _ => Prim.ops k).tree n []).Cost
    (Sum.elim id fun _ => 0) s) : k ≤ s := by
  have e : asked (Prim.ops k) = [] := by simp [asked, Prim.ops]
  have : (code (fun _ => Result.ok a) fun _ => Prim.ops k).tree n [] =
      .query (.inl (Prim.ops k).length) fun _ => .pure (some a) := by
    unfold Code.tree; simp [code, Run.of, e, Option.ofResult]
  rw [this] at h
  simpa [Prim.ops] using (Cost.of_query h).1

theorem hash_steps (n m) : (Cost.ask n m).length = n + 18 := by simp [Cost.ask, Prim.ops]

theorem exec_steps (m : Result α) (t s) (h : (Machine.exec (X := X) (RX := RX) m t).Time s) : t.length ≤ s :=
  (Cost.of_query h).1

theorem table_ticks (n T s) (h : (tableCode (X := X) (RX := RX) (.tick n) T).Time s) : n ≤ s := by
  unfold tableCode at h; exact (Cost.of_query h).1

/-- The ticks of programs over the table. -/
def ticks : TOp ⊕ X → ℕ | .inl (.tick n) => n | _ => 0

variable (P : Program) (dec : List Bytes → Option X) (enc : ∀ x, RX x → List Bytes)

/-- The driver passes the adversary's ticks on. -/
theorem serve_ticks {G RG} (C : Codec G RG) (n : ℕ) (σ s)
    (h : ((tableEnv P dec enc).serve P C (.inl (.inl n)) σ).Cost ticks s) : n ≤ s :=
  (Cost.of_query h).1

/-- It writes each message, at one step per byte. -/
theorem go_writes (n σ r m ws s) (h : ((tableEnv P dec enc).go P (n + 1) σ r m ws).Cost ticks s) :
    size m.2 + ws.length ≤ s :=
  (Cost.of_query h).1

/-- The test that routes a hash call is timed. -/
theorem route_steps (b x s) (e : toSlice b = some x)
    (h : ((tableEnv P dec enc).run true fun _ => ⟨some (), 0, [b]⟩).Cost ticks s) : (P.routeTr x).length ≤ s := by
  obtain ⟨n, f⟩ : ∃ n, Env.fuel = n + 1 := ⟨Env.fuel - 1, by decide⟩
  simp only [tableEnv, f] at h
  unfold Code.tree at h
  simp only [Option.isNone_some, List.length_nil, List.getElem?_cons_zero, Upper.lift, Comp.subst, e,
    Bool.false_eq_true, if_false] at h
  exact (Cost.of_query h).1

/-- A coin must be a word that is paid for. -/
theorem free_coin {Q R} (tick : Q → Prop) (p : PMF Word) : ¬ Cost.Words (R := R) tick (Comp.coin p) := nofun

theorem zero_tick {G} : ¬ isTick (G := G) (.inl (.inl (0 : ℕ))) ∧ ¬ Machines.isStep (X := X) (.inl (.tick 0)) :=
  ⟨by simp [isTick], by simp [Machines.isStep]⟩

theorem copied_words (v : List ℕ) : v.length ≤ copied [.pub v] := by simp [copied, Bound.words]

theorem sim_steps (a d : α) (t s) (h : (Sim.exec (.ok a) t d).Cost (Sum.elim id fun _ => 0) s) : t.length ≤ s :=
  (Cost.of_query h).1

theorem sim_panic (e) (d : α) (t s) (h : (Sim.exec (.fail e) t d).Cost (Sum.elim id fun _ => 0) s) : 2 ^ 256 ≤ s := by
  have k : ∀ n (f : Unit → α), (f <$> Sim.tick n).Cost (Sum.elim id fun _ => 0) s → n ≤ s :=
    fun _ _ h => (Cost.of_query h).1
  have n : Option.ofResult (.fail e : Result α) = none := rfl
  rw [Sim.exec, n, Option.elim_none] at h
  exact k _ _ h

theorem prfSim_steps (n : ℕ) : (prfWeight 0).own (.inl n) = n := by simp [prfWeight, Weights.own]

/-- `Cheap` covers every key. -/
theorem cheap_all {Z Leak G RG} {M : Machines Z Leak} {A : timed.Adv G RG α} {F u t e v}
    (h : Cheap M A F u t e v) (w : Cost.Words isTick A) (i) (hi : i < u) : (M.onPrf (F i)).Runs t ∧ M.Fair (F i) :=
  ⟨(h i hi).1.2.2.1, (h i hi).2 w⟩

end Sylvanite.Witness.Steps
