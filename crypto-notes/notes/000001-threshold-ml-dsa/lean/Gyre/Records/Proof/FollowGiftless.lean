import Gyre.Records.Proof.FollowHanded
import Gyre.Records.Proof.Quiet
import Gyre.Records.Proof.Walk
/-! # Parcels are signed only where a resharing sends its shares -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice pick)
open Gyre.Keyed (Key closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {α β : Type}

def giftless (enc : Text p π → Bytes) : Service p.N π ⊕ In p π → Prop
  | .inl (.sign _ m) => ∀ sid V a, m ≠ enc (.gift sid V a)
  | _ => True
/-- The code signs no parcels. -/
def Giftless (enc : Text p π → Bytes) (c : Code p π α) : Prop := Path (giftless enc) (fun _ _ => True) (fun _ => True) c
theorem Quiet.giftless {c : Code p π α} (q : Quiet c) : Giftless enc c := by
  induction c with
  | ret => trivial
  | draw l k ih => exact fun b => ih b (q b)
  | ask x k ih =>
    refine ⟨?_, fun r _ => ih r (by have := q.2 r; rwa [Nat.zero_sub] at this)⟩
    rcases x with x | x
    · cases x <;> first | trivial | simpa [Reader.signs] using q.1
    · trivial
namespace Giftless
theorem pure (a : α) : Giftless enc (pure a) := trivial
theorem bind {c : Code p π α} {f : α → Code p π β} (h : Giftless enc c) (hf : ∀ a, Giftless enc (f a)) : Giftless enc (c >>= f) :=
  Path.bind h fun a _ => hf a
theorem map {c : Code p π α} (f : α → β) (h : Giftless enc c) : Giftless enc (f <$> c) := Path.map h fun _ _ => trivial
theorem ite {c : Prop} [Decidable c] {a b : Code p π α} (ha : Giftless enc a) (hb : Giftless enc b) : Giftless enc (if c then a else b) := by
  split <;> assumption
theorem each {n : ℕ} {f : Fin n → Code p π α} (h : ∀ i, Giftless enc (f i)) : Giftless enc (each n f) := Path.each' h
theorem old {τ : Type} {z : Seeds p.N π} {ρ : Reader z τ} {c : Code p π α} (h : Giftless enc c) {t a t'} (run : ρ.Runs c t a t') {i sid V b}
    (s : ρ.Signed t' i (enc (.gift sid V b))) : ρ.Signed t i (enc (.gift sid V b)) :=
  (Path.holds (Inv := fun u => ρ.Signed u i (enc (.gift sid V b)) → ρ.Signed t i (enc (.gift sid V b))) (fun x u ok inv r hr => ⟨trivial, fun s => inv (by
    unfold Reader.Signed at s ⊢
    rcases Reader.step_signed x u r hr with e | ⟨j, m, rfl, -, e⟩ <;> rw [e] at s
    · exact s
    · exact (List.mem_cons.1 s).resolve_left fun e => ok _ _ _ (Prod.mk.inj e).2.symm)⟩) h id _ run).2 s
variable (inj : Injective enc)
include inj
theorem sign (i) {m : Text p π} (h : ∀ sid V a, m ≠ .gift sid V a) : Giftless enc (use (.sign i (enc m))) :=
  ⟨fun sid V a e => h sid V a (inj e), fun _ _ => trivial⟩
theorem test (x : Proc p π) (sid D h s a) : Giftless enc (test enc x sid D h s a) := by
  unfold Records.test
  refine bind (Quiet.each fun _ => .elim (.pure _) fun _ => .signedBy ..).giftless fun _ => ite (pure _) ?_
  refine bind (Quiet.each fun _ => .elim (.pure _) fun _ => (Quiet.ask _).map _).giftless fun _ => ite (pure _) (ite (pure _) ?_)
  refine bind (Quiet.each fun _ => .elim (.pure _) fun _ => .unmask ..).giftless fun _ => ite ?_ ?_
  · exact bind (each fun _ => ite (sign inj _ nofun) (pure _)) fun _ => pure _
  · refine bind (each fun _ => ?_) fun _ => pure _
    split; exacts [map _ (Quiet.ask _).giftless, pure _]
theorem publish (x : Proc p π) (M e links k coins mine κ item γ sigma) :
    Giftless enc (publish enc x M e links k coins mine κ item (fun _ => Pure.pure γ) sigma) :=
  bind (Quiet.each fun _ => .elim (.pure _) fun _ => (Quiet.masked ..).map _).giftless fun _ => bind (pure _) fun _ =>
    bind (sign inj _ nofun) fun _ => pure _
end Giftless
/-- The state after process `n` has sent the shares of a resharing. -/
def State.told (s : State p π) (n : ℕ) (x : Proc p π) (sid : Batch p π) (V : Script p π) : State p π :=
  { s with procs := s.procs.set n { x with script := some (V.push .told), said := .shares V [] :: x.said }
           first := if ∃ k, (sid, V, k) ∈ s.first then s.first else (sid, V, 0) :: s.first }
theorem step_hand {s : State p π} {n m : ℕ} {x : Proc p π} {sid e V w k old R r} (hV : x.script = some V) (hh : x.halted = false)
    (hp : (place Γ H E s x).1 = .tell w k) (hj : x.job = .reshare old R r) :
    step enc Γ H E n x sid e (.release m) s = reach s.seeds x R >>= fun o => o.elim (pure ({}, s)) fun links =>
      (·, s.told n x sid V) <$> hand enc x sid V links fun l k => (slice w l).getD k 0 := by
  unfold step State.told
  generalize place Γ H E s x = c at hp
  obtain ⟨c, lk⟩ := c
  obtain ⟨j, job, sl, sp, mem, out, cn, own, mn, ob, ks, pts, sc, hl, sd⟩ := x
  cases hV; cases hh; cases hp; cases hj
  exact congrArg _ (funext fun o => by cases o <;> rfl)
theorem step_giftless (inj : Injective enc) (n : ℕ) (x : Proc p π) (sid e mv) (s : State p π) :
    Giftless enc (step enc Γ H E n x sid e mv s) ∨ ∃ m V w k old R r, mv = .release m ∧ x.script = some V ∧ x.halted = false ∧
      (place Γ H E s x).1 = .tell w k ∧ x.job = .reshare old R r := by
  unfold step
  rcases place Γ H E s x with ⟨c, locked⟩
  dsimp only
  split
  · refine .inl (Quiet.elim (.pure _) fun w => (Quiet.signedBy ..).bind fun _ => ?_).giftless
    split; exacts [.pure _, (Quiet.masked ..).bind fun _ => .pure _]
  · exact .inl (.ite (.map _ (.sign inj _ nofun)) (.pure _))
  · exact .inl (.ite (.pure _) ((Quiet.tagsOn ..).map _).giftless)
  · exact .inl ((Quiet.valid ..).map _).giftless
  · exact .inl (.ite (.pure _) (.map _ (.test inj ..)))
  · split
    · split
      · refine .inl (Quiet.ite (.map _ (.mapM (fun i => ?_) _)) (.pure _)).giftless
        split
        · split; exacts [.part .., .pure _]
        · exact .pure _
      · exact .inl (.pure _)
      · exact .inl ((Quiet.ask _).map _).giftless
      · exact .inl ((Quiet.tagsOn ..).map _).giftless
      · exact .inl ((Quiet.valid ..).map _).giftless
      · exact .inl (.pure _)
      · exact .inl ((Quiet.tagsOn ..).bind fun _ => .pure _).giftless
      · split
        · exact .inr ⟨_, _, _, _, _, _, _, rfl, ‹_›, ‹_›, rfl, ‹_›⟩
        · exact .inl (.pure _)
      · exact .inl ((Quiet.valid ..).bind fun _ => .pure _).giftless
      · exact .inl (.pure _)
    · exact .inl (.pure _)
/-- A move other than dealing signs no parcels, unless a resharing sends its shares. -/
theorem drive_giftless (inj : Injective enc) (mv : Move p π) (hm : ¬ mv matches .deal ..) (s : State p π) :
    Giftless enc (drive enc Γ H E mv s) ∨ ∃ n x M V w k old R r, mv = .release n ∧ s.procs[n]? = some x ∧ x.members = some M ∧
      x.script = some V ∧ x.halted = false ∧ (place Γ H E s x).1 = .tell w k ∧ x.job = .reshare old R r := by
  have steps (h : mv.Steps) : Giftless enc (drive enc Γ H E mv s) ∨ ∃ n x M V w k old R r, mv = .release n ∧ s.procs[n]? = some x ∧
      x.members = some M ∧ x.script = some V ∧ x.halted = false ∧ (place Γ H E s x).1 = .tell w k ∧ x.job = .reshare old R r := by
    rw [drive_steps enc Γ H E h]
    cases hx : s.procs[mv.proc]? with
    | none => exact .inl (.pure _)
    | some x =>
      rw [Option.elim_some]
      cases hM : x.members with
      | none => exact .inl (.pure _)
      | some M =>
        exact (step_giftless inj mv.proc x (x.job, M.1) M.2 mv s).imp id fun ⟨m, V, w, k, old, R, r, e, f⟩ =>
          ⟨m, x, M, V, w, k, old, R, r, e, by subst e; exact hx, hM, f⟩
  cases mv with
  | deal => simp at hm
  | enrol => exact .inl ((Quiet.enrol ..).map _).giftless
  | draw =>
    rw [drive_draw]; split
    · exact .inl (.bind (Quiet.key _).giftless fun _ => .bind (.sign inj _ nofun) fun _ => .pure _)
    · exact .inl (.pure _)
  | start i job links =>
    rw [drive_start]
    cases s.seeds.slot _ with
    | none => exact .inl (.pure _)
    | some b =>
      exact .inl (.bind (Quiet.elim (.pure _) fun _ => .checkRecord ..).giftless fun _ =>
        .ite (.bind (Quiet.closed _).giftless fun _ => .bind (.sign inj _ nofun) fun _ => .pure _) (.pure _))
  | receive j sid V => rw [drive_receive]; exact .inl ((Quiet.arrive ..).map _).giftless
  | status n => obtain ⟨o, e⟩ := drive_status enc Γ H E n s; rw [e]; exact .inl (.pure _)
  | _ => exact steps trivial
end Gyre.Records
