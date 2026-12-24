import MoulinMajority.Counted.Proof.Coordinator.LastBase
import MoulinMajority.Counted.Proof.Coordinator.LastTwin
open Cost MoulinMajority.Approvals MoulinMajority.Counted.Programs.Seats
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Cheaters
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Moulin.Proof.Box (Ora X)
open MoulinMajority.OnBytes (Aim End lost)
open MoulinMajority.Approvals (Report Grant)
variable {G : Setup}
variable {α γ : Type} {k : Kit G} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n β π : ℕ}

def grantParts (d : Approvals.Hosts G) := (d.spent.map madeKey, d.spent.map handKey, fun ρ => d.committees.lookup ρ, fun j => d.disk.lookup j)
def grants : _root_.Cost.Rep (Approvals.Hosts G) := fun d =>
  _root_.Cost.both asSet (_root_.Cost.both asSet (_root_.Cost.both (table (maybe (sized 520))) (table (maybe filed)))) (grantParts d)
section
variable {g : Party G × Grant G} [h : Ev E v g spending c m]
instance : Ev E v g.1 cnt (.comp (placeCode 0) c) (m + 2) := h.place 0 fun _ u => u.1
instance : Ev E v g.2.joins (sized 2) (.comp (placeCode 1) c) (m + 4) := h.place 1 fun _ u => u.2.1
instance : Ev E v g.2.r filed (.comp (placeCode 2) c) (m + 6) := h.place 2 fun _ u => u.2.2.1
instance : Ev E v g.2.new (sized 520) (.comp (.comp .snd (.comp .snd .snd)) c) (m + 5 + 1) := h.comp fun _ u => ⟨_, _, rfl, u.2.2.2, le_rfl⟩
end
theorem grants_made (G : Setup) : Made (2 ^ 11) fun g => ∀ E β n (d : Approvals.Hosts G) w, n < 2 ^ 300 → logs β n d w →
    Ev E w d grants g (n * (2 ^ 19 + 2 * β) + 2 ^ 9) :=
  ⟨_, fun E β n d w e h => by
    have : Has (logs β n) d w := ⟨h⟩
    have g₁ := membersOf (d := 2 ^ 12) (mapOf (E := E) (v := w) (f := madeKey) (s := sized (301 + (520 + 520 + 1) + 1)) (d := 2 ^ 10) (ev d.spent)
      (fun z => codePair (h := ev z.a.1) (h' := codePair (h := ev z.a.2.r.name) (h' := ev z.a.2.new))) e (by omega)) e (by omega)
    have g₂ := membersOf (d := 2 ^ 18 + 2 ^ 13) (mapOf (E := E) (v := w) (f := handKey) (d := 2 ^ 10)
      (s := sized (301 + (520 + (2 + (520 + (2 ^ 16 + (258 + 2 ^ 16 + 1) + 1) + 1) + 1) + 1) + 1)) (ev d.spent)
      (fun z => codePair (h := ev z.a.1) (h' := codePair (h := ev z.a.2.r.name) (h' := codePair (h := ev z.a.2.joins)
        (h' := codePair (h := ev z.a.2.new) (h' := codePair (h := ev z.a.2.r.committee)
        (h' := codePair (h := ev z.a.2.r.rho) (h' := ev z.a.2.r.t))))))) e (by omega)) e (by omega)
    have g₃ := lookupOf (E := E) (v := w) (d := 2 ^ 10 + 2 * β) (ev d.committees) e (by omega)
    have g₄ := lookupOf (E := E) (v := w) (d := 2 ^ 11) (ev d.disk) e (by omega)
    exact ((ev_pair g₁ (ev_pair g₂ (ev_pair g₃ g₄))).as (e' := d) (r' := grants) fun _ => id).le (by ring_nf; omega), Sized.out.trans (by decide +kernel)⟩
section
variable {d : Approvals.Hosts G} [h : Ev E v d grants c m]
instance : Ev E v (d.spent.map madeKey) asSet (.comp (placeCode 0) c) (m + 2) := h.place 0 fun _ u => u.1
instance : Ev E v (d.spent.map handKey) asSet (.comp (placeCode 1) c) (m + 4) := h.place 1 fun _ u => u.2.1
instance {ρ : ℕ} [h' : Ev E v ρ (sized b) c' m'] :
    Ev E v (d.committees.lookup ρ) (maybe (sized 520)) (ap .get (.comp (placeCode 2) c) c') (m + 6 + m' + 2 * b + 2) :=
  table.get (f := fun ρ => d.committees.lookup ρ) (h.place 2 fun _ u => u.2.2.1) h'
instance {j : Party G} [h' : Ev E v j (sized b) c' m'] :
    Ev E v (d.disk.lookup j) (maybe filed) (ap .get (.comp (.comp .snd (.comp .snd .snd)) c) c') (m + 5 + 1 + m' + 2 * b + 2) :=
  table.get (f := fun j => d.disk.lookup j) (h.comp fun _ u => ⟨_, _, rfl, u.2.2.2, le_rfl⟩) h'
end
theorem unmade_made (k : Kit G) : Made (2 ^ 11) fun g => ∀ E β π [Lends E G k β π] (d : Approvals.Hosts G) ρ u w, grants d u → sized 257 ρ w →
    Ev E (pair u w) (Unmade d ρ) (sized 2) g (2 ^ 22 + 2 ^ 9 * π) :=
  ⟨_, fun E β π _ d ρ u w h h' => by
    have : Has grants d u := ⟨h⟩; have : Has (sized 257) ρ w := ⟨h'⟩
    have g := allOf (E := E) (v := pair u w) (d := 2 ^ 13) (ev ((G.members ρ \ G.corrupt).sort (· ≤ ·)))
      (p := fun j => (d.committees.lookup ρ).elim False fun y => (j, [], y) ∈ d.spent.map madeKey)
      (fun z => Ev.caseOption (fun o : Option Bytes => o.elim False fun y => (z.a, [], y) ∈ d.spent.map madeKey) (ev _) (ev False) fun y =>
        evMem (h := ev (d.spent.map madeKey)) (h' := codePair (h := ev z.a) (h' := codePair (h := ev (lit [])) (h' := ev y.a))))
      (by norm_num) (by decide +kernel)
    refine ((evNot g).test ?_).le (by omega)
    unfold Unmade; cases d.committees.lookup ρ <;> simp [and_assoc], Sized.out.trans (by decide +kernel)⟩
def Missing (d : Approvals.Hosts G) (t : Task G) (key : KeyInfo) (name : Bytes) : Prop := ¬ ∀ j ∈ ((t.parties ∪ t.receivers) \ G.corrupt).sort (· ≤ ·),
  (d.committees.lookup (far t)).elim False fun y => (d.committees.lookup key.committee).elim False fun y' =>
    (j, name, decide (j ∉ t.parties), y, y', key.rho, key.t) ∈ d.spent.map handKey
theorem missing_iff (d : Approvals.Hosts G) (S key ρ name) : Missing d (.reshare S key ρ) key name ↔ Unhanded d S key ρ name := by
  change (¬ ∀ j ∈ ((S ∪ G.members ρ) \ G.corrupt).sort (· ≤ ·), (d.committees.lookup ρ).elim False fun y => (d.committees.lookup key.committee).elim False fun y' =>
    (j, name, decide (j ∉ S), y, y', key.rho, key.t) ∈ d.spent.map handKey) ↔ _
  unfold Unhanded
  cases d.committees.lookup ρ <;> cases d.committees.lookup key.committee <;> simp [and_assoc]
theorem missing_made (k : Kit G) : Made (2 ^ 13) fun g => ∀ E β π [Lends E G k β π] (d : Approvals.Hosts G) t key name u w a x,
    grants d u → task t w → record key a → sized 520 name x →
    Ev E (pair (pair (pair u w) a) x) (Missing d t key name) (sized 2) g (2 ^ 32 + 520 * π) :=
  ⟨_, fun E β π _ d t key name u w a x h h' p q => by
    have : Has grants d u := ⟨h⟩; have : Has task t w := ⟨h'⟩; have : Has record key a := ⟨p⟩; have : Has (sized 520) name x := ⟨q⟩
    have g := allOf (E := E) (v := pair (pair (pair u w) a) x) (d := 2 ^ 20 + π) (ev (((t.parties ∪ t.receivers) \ G.corrupt).sort (· ≤ ·)))
      (p := fun j => (d.committees.lookup (far t)).elim False fun y => (d.committees.lookup key.committee).elim False fun y' =>
        (j, name, decide (j ∉ t.parties), y, y', key.rho, key.t) ∈ d.spent.map handKey)
      (fun z => Ev.caseOption (fun o : Option Bytes => o.elim False fun y => (d.committees.lookup key.committee).elim False fun y' =>
          (z.a, name, decide (z.a ∉ t.parties), y, y', key.rho, key.t) ∈ d.spent.map handKey) (ev _) (ev False) fun y =>
        Ev.caseOption (fun o : Option Bytes => o.elim False fun y' =>
          (z.a, name, decide (z.a ∉ t.parties), y.a, y', key.rho, key.t) ∈ d.spent.map handKey) (ev _) (ev False) fun y' =>
        evMem (h := ev (d.spent.map handKey)) (h' := codePair (h := ev z.a) (h' := codePair (h := ev name)
          (h' := codePair (h := ev (decide (z.a ∉ t.parties))) (h' := codePair (h := ev y.a) (h' := codePair (h := ev y'.a)
          (h' := codePair (h := ev key.rho) (h' := ev key.t))))))))
      (by norm_num) (by omega)
    exact (evNot g).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem honest_old [F : Fair G] {t : Task G} (h : t.Ok) : (t.parties \ G.corrupt).Nonempty := by
  rw [sdiff_nonempty]; intro u
  have := card_le_card (subset_inter h.1 u); have := (F.ok.2 t.committee).2.1; have := task_f h; unfold Task.f at this; omega
theorem lacks_iff [Fair G] (d : Approvals.Hosts G) {t : Task G} (h : t.Ok) : Lacks d t ↔ t.cap.1 = 0 ∧ Unmade d (far t) ∨
    t.cap.1 = 2 ∧ (Seats.keyOf t).elim False fun key => (t.partyList.find? (· ∉ G.corrupt)).elim False fun j =>
      Missing d t key [] ∧ Missing d t key (nameOf d j) := by
  cases t with
  | keygen ρ => simp [Lacks, Task.cap, far, Task.committee]
  | batch => simp [Lacks, Task.cap]
  | reshare S key ρ =>
    obtain ⟨j, m⟩ := honest_old h
    simp only [Lacks, Task.cap, Seats.keyOf, missing_iff, Task.partyList, Task.parties, Option.elim_some]
    cases e : (S.sort (· ≤ ·)).find? (· ∉ G.corrupt) with
    | none => exact absurd (mem_sdiff.1 m).2 (by simpa using List.find?_eq_none.1 e j ((mem_sort _).2 (mem_sdiff.1 m).1))
    | some j => simp
theorem lacks_made (k : Kit G) : Made (2 ^ 15) fun g => ∀ E β π [Lends E G k β π] (d : Approvals.Hosts G) t u w, grants d u → task t w →
    Ev E (pair u w) (Lacks d t) (sized 2) g (2 ^ 34 + 2 ^ 11 * π) :=
  ⟨_, fun E β π _ d t u w h h' => by
    have : Has grants d u := ⟨h⟩; have : Has task t w := ⟨h'⟩
    have M {v c₀ c₁ c₂ c₃ m₀ m₁ m₂ m₃ key name} (h₀ : Ev E v d grants c₀ m₀) (h₁ : Ev E v t task c₁ m₁) (h₂ : Ev E v key record c₂ m₂)
        (h₃ : Ev E v name (sized 520) c₃ m₃) := (((h₀.two h₁).two h₂).two h₃).comp fun _ ⟨_, x, e, ⟨_, a, e', ⟨u, w, e'', p, p'⟩, q⟩, q'⟩ =>
      e ▸ e' ▸ e'' ▸ (missing_made k).spec E β π d t key name u w a x p p' q q'
    have g₀ := (ev (t.cap.1 = 0)).andThen fun _ => use2 (E := E) (v := pair u w) (ev d) (ev (far t)) ((unmade_made k).spec E β π d _)
    have g₁ := (ev (t.cap.1 = 2)).andThen (E := E) (v := pair u w) fun _ =>
      Ev.caseOption (fun o : Option KeyInfo => o.elim False fun key => (t.partyList.find? (· ∉ G.corrupt)).elim False fun j =>
        Missing d t key [] ∧ Missing d t key (nameOf d j)) (ev (Seats.keyOf t)) (ev False) fun x =>
      Ev.caseOption (fun o : Option (Party G) => o.elim False fun j => Missing d t x.a [] ∧ Missing d t x.a (nameOf d j))
        (ev (t.partyList.find? (· ∉ G.corrupt))) (ev False) fun j =>
        (M (ev d) (ev t) (ev x.a) ((ev (lit [])).as fun _ => sized_le (by decide))).andThen fun _ => M (ev d) (ev t) (ev x.a)
          (Ev.caseOption (fun o : Option Report => o.elim [] (·.name)) (ev (d.disk.lookup j.a))
            ((ev (lit [])).as fun _ => sized_le (by decide)) fun y => ev y.a.name)
    refine (Ev.test inferInstance (lacks_iff d h'.2.1).symm).le ?_
    simp only [show (code (α := Bytes) []).size = 2 by decide, wd_eq, sizes]; omega, Sized.out.trans (by decide +kernel)⟩
theorem ungranted_made (k : Kit G) : Made (2 ^ 16) fun g => ∀ E β π [Lends E G k β π] n (d : Approvals.Hosts G) (s : State G) u w, n < 2 ^ 300 →
    logs β n d u → state β n s w → Ev E (pair u w) (Ungranted' d s) (sized 2) g (n * (2 ^ 35 + (2 ^ 11 + 2) * π) + 2 ^ 11) :=
  ⟨_, fun E β π L n d s u w e h h' => by
    have : Has (logs β n) d u := ⟨h⟩; have : Has (state β n) s w := ⟨h'⟩
    have g := ((ev d).comp fun _ => (grants_made G).spec E β n d _ e).keep (v := pair u w) fun x hx =>
      allOf (p := fun t => ¬ Lacks d t) (d := 2 ^ 34 + 2 ^ 10 + 2 ^ 11 * π) ((ev s).comp fun _ => (tasks_made G).spec E β n s _ e) (fun z =>
        evNot (use2 (ev_snd hx).inRound (ev_snd z.ok) ((lacks_made k).spec E β π d z.a))) e (by omega)
    have := Nat.mul_le_mul_left n L.large.2.1
    exact (Ev.test (p := ¬ ∀ t ∈ s.runs.map (·.transcript.task), ¬ Lacks d t) inferInstance (by simp [Ungranted'])).le (by ring_nf; omega),
    Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Counted.Cheaters
