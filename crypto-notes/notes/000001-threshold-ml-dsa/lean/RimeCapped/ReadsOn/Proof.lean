import RimeCapped.ReadsOn.Statement
import Fips204.ReadsOn.Proof.Tools
noncomputable section
namespace RimeCapped.ReadsOn
open Common Classical _root_.ReadsOn

section
variable {Q Z α β : Type} {R : Q → Type} {V : Z → Type} {o : Q → Bool} {a b n : ℕ}
theorem calls_then {p : OptionT (Prog Q R) α} {f : α → OptionT (Prog Q R) β} (h : p.run.Calls o a) (k : ∀ x, (f x).run.Calls o b) :
    (p >>= f).run.Calls o (a + b) := Prog.Calls.bind h fun x => by cases x; exacts [trivial, k _]
theorem then0 {p : OptionT (Prog Q R) α} {f : α → OptionT (Prog Q R) β} (h : p.run.Calls o 0) (k : ∀ x, (f x).run.Calls o b) :
    (p >>= f).run.Calls o b := (calls_then h k).mono (Nat.zero_add _).le
theorem calls_lift {p : Prog Q R α} (h : p.Calls o a) : (liftM p : OptionT (Prog Q R) α).run.Calls o a := h.bind (b := 0) fun _ => trivial
theorem calls_need (v : Option α) (a : ℕ) : (need v : OptionT (Prog Q R) α).run.Calls o a := trivial
theorem each0 {f : Fin n → OptionT (Prog Q R) α} (h : ∀ l, (f l).run.Calls o 0) : (each n f).run.Calls o 0 := by
  induction n with
  | zero => trivial
  | succ n ih => exact then0 (h 0) fun _ => then0 (ih fun l => h l.succ) fun _ => trivial
theorem calls_aside (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α} (h : Law.Calls Sum.isLeft p n) :
    Law.Calls (fun _ => true) (aside ν p) n := by
  refine Law.calls_map.2 ?_
  generalize (fun _ => none : (z : Z) → Option (V z)) = T
  induction p generalizing n T with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb) T
  | ask x k ih =>
    rcases x with x | z
    · exact ⟨h.1, fun r => ih r (h.2 r) T⟩
    · rw [Prog.serve, keeps]; split
      · exact ih _ (h.2 _) _
      · exact fun v _ => ih v (h.2 v) _
theorem calls_forged {hash : Bytes → Prog Q R Out} (h : ∀ y, (hash y).Calls o 1) (k f new) : (forged hash k f new).Calls o 7 :=
  (Prog.Calls.recompute h ..).bind fun _ => (Prog.Calls.verify h ..).bind fun _ => .pure _ 0
end

variable {ρ : Row} {D : Draws ρ}
theorem calls_hash (y) : (Code.hash D y).Calls Sum.isLeft 1 := .call_one _
theorem calls_ask (c) : (Code.ask D c).Calls Sum.isLeft 0 := .call_zero rfl 0
theorem calls_take {β : Type} {n} (s : State ρ) (h) {f : Session ρ → RimeCapped.Step D (β × State ρ)} (k : ∀ u, (f u).run.Calls Sum.isLeft n) :
    (s.take D h f).Calls Sum.isLeft n := .map (k _)
theorem ask0 (c) : (liftM (Code.ask D c) : RimeCapped.Step D _).run.Calls Sum.isLeft 0 := calls_lift (calls_ask c)
theorem calls_commit (i : Fin ρ.T) (A : Mat) (gid : Dig) : (commit D i A gid).run.Calls Sum.isLeft 0 :=
  then0 (calls_lift (.sample _ _)) fun _ => then0 (ask0 _) fun _ => then0 (calls_lift (.call_zero rfl 0)) fun _ =>
    then0 (calls_lift (.each (a := 0) fun _ => .map (calls_ask _))) fun _ => then0 (calls_need _ _) fun _ => then0 (ask0 _) fun _ =>
      then0 (ask0 _) fun _ => then0 (ask0 _) fun _ => then0 (calls_need _ _) fun _ => then0 (calls_need _ _) fun _ => trivial
theorem calls_refine (A gid s sds es) : (refine D A gid s sds es).run.Calls Sum.isLeft 0 := by
  refine then0 (each0 fun _ => then0 (ask0 _) fun _ => then0 (calls_need _ _) fun _ => calls_need _ _) fun _ =>
    then0 (calls_lift (.each (a := 0) fun _ => ?_)) fun _ => trivial
  refine then0 (calls_need _ _) fun _ => then0 (ask0 _) fun _ => ?_
  with_reducible refine then0 (calls_need _ _) fun _ => then0 (ask0 _) fun _ => then0 (calls_need _ _) fun _ => ?_
  trivial
theorem calls_sign (A gid x s sds) : (sign D A gid x s sds).run.Calls Sum.isLeft (ρ.K * 2) :=
  then0 (each0 fun _ => then0 (ask0 _) fun _ => then0 (calls_need _ _) fun _ => calls_need _ _) fun _ => calls_lift (.each fun _ =>
    then0 (calls_need _ _) fun _ => then0 (calls_need _ _) fun _ => calls_then (b := 0) (calls_lift (.challengeOf calls_hash _ _)) fun _ =>
      then0 (ask0 _) fun _ => then0 (calls_need _ _) fun _ => trivial)
theorem calls_answer (i a x) (m : Move ρ) (s) : (answer D i a x m s).Calls Sum.isLeft (if m.isOracle then 1 else 2 * ρ.K + 2) := by
  cases m with
  | hash | ask => exact .map (.call_one _)
  | deal | name => trivial
  | commit =>
    simp only [answer]
    cases s.gid
    exacts [trivial, .map ((calls_commit i a.2 _).mono (Nat.zero_le _))]
  | «open» =>
    rw [answer]
    refine (calls_take (n := 0) _ _ fun u => ?_).mono (Nat.zero_le _)
    cases u <;> try trivial
    exact then0 (calls_need _ _) fun _ => then0 (then0 (calls_need _ _) fun _ => then0 (ask0 _) fun _ => trivial) fun _ => trivial
  | refine =>
    rw [answer]
    refine (calls_take (n := 0) _ _ fun u => ?_).mono (Nat.zero_le _)
    cases u <;> try trivial
    exact then0 (calls_need _ _) fun _ => then0 (calls_refine ..) fun _ => trivial
  | reveal =>
    rw [answer]
    refine (calls_take (n := 2) _ _ fun u => ?_).mono (Nat.le_add_left ..)
    cases u <;> try trivial
    exact then0 (calls_need _ _) fun _ => calls_then (b := 0) (then0 (calls_need _ _) fun _ => calls_then (b := 0) (calls_lift (.digest calls_hash _ _)) fun _ => trivial)
      fun _ => trivial
  | sign =>
    rw [answer]
    refine (calls_take (n := ρ.K * 2) _ _ fun u => ?_).mono (show _ ≤ 2 * ρ.K + 2 by omega)
    cases u <;> try trivial
    exact then0 (calls_need _ _) fun _ => calls_then (b := 0) (calls_sign ..) fun _ => trivial
  | respond =>
    rw [answer]
    refine (calls_take (n := 0) _ _ fun u => ?_).mono (Nat.zero_le _)
    cases u <;> try trivial
    exact then0 (calls_need _ _) fun _ => then0 (calls_need _ _) fun _ => trivial
  | expire => exact .map (calls_take _ _ fun _ => trivial)
theorem step : Step := by
  intro ρ D i w 𝒜 q n c
  refine ⟨rfl, within_pr (calls_aside _ fun a _ y _ => ?_) le_rfl⟩
  cases y with
  | none => trivial
  | some y =>
    refine Law.calls_mono (calls_serve' (fun m s => (calls_answer i a y.1 m s).law) (c _).1 (c _).2 _ (t := 7) fun r => ?_) (by omega)
    dsimp only
    cases r.2.key
    · trivial
    · dsimp only [Option.elim]; exact (calls_forged calls_hash ..).law
theorem lead_of (h : Unforgeable) : Lead := fun ρ κ fit D near i w 𝒜 q n c =>
  (step ρ D i w 𝒜 q n c).2.mono (add_le_add (h ρ κ fit D near i w 𝒜 q n c) le_rfl)
end RimeCapped.ReadsOn
