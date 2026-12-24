import RobustTables.Proof.RequestsRun
import RobustTables.Proof.Chain.Calls
import RobustTables.Proof.Whole.Counts
import RobustTables.Proof.Joined.Whole.Counts

/-! # Batches on messages: the translators pass requests on one for one -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire Firm
open MoulinTables.Run (Frame)
open MoulinCores (Costs costs_iff)
open RobustTools (Extra)
open Batch (Yard Rules Copy Own Turn relay ideal' inner)
open Batch.Leaves (costs_each costs_forM costs_mapM costs_aside costs_own free_bind bind_free)
namespace Requests
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} (X : Rules F C C') {α : Type}

def onTurns : Turn Y E → ℕ | .move x => 1088 * x.Requests.toNat | _ => 0
abbrev inRelay : (Bytes ⊕ Y.firm.Move) ⊕ Own Y E → ℕ := Sum.elim onMoves fun _ => 0
theorem costs_relayed (x : Y.firm.Move) : Costs inRelay (relay (E := E) x) (1088 * x.Requests.toNat) := Costs.call le_rfl
theorem costs_free {x : Y.firm.Move} (h : x.Requests = false) : Costs inRelay (relay (E := E) x) 0 := by simpa [h] using costs_relayed (E := E) x
theorem costs_ideal {x} (h : Hashes x = false) : Costs inRelay (ideal' (Y := Y) (E := E) x) 0 := (costs_free (x := .late (.call x _)) h).map
theorem costs_inner (x : Prog (F.setting C C').Hash (Setting.Hash.Ans _) α) (n) : Costs inRelay (inner (Y := Y) (E := E) x) n :=
  Costs.via (c := fun _ => 0) (fun _ => costs_own _ 0) (Costs.zero x n)
theorem costs_engine (s : Copy Y E) (c) (n) : Costs inRelay (s.engine X c) n := by
  refine Costs.map (Costs.serve (c := fun _ => 0) ?_ (Costs.zero _ n) _)
  rintro ((z | z) | z) f
  exacts [costs_inner .., costs_inner .., (costs_own ..).map]
theorem costs_touch (s : Copy Y E) (rid S) : Costs inRelay (s.touch rid S) 0 := by
  unfold Copy.touch
  refine Costs.ite trivial (free_bind (costs_each (k := 0) fun _ => (costs_ideal rfl).map) fun _ => ?_)
  refine free_bind (costs_each (k := 0) fun _ => (costs_ideal rfl).map) fun _ => ?_
  exact free_bind (costs_each (k := 0) fun a => costs_ideal (x := .coin (Y.name rid S a)) rfl) fun _ => free_bind (Costs.sample _ 0) fun _ => trivial
theorem costs_names (s : Copy Y E) (rid o) : Costs inRelay (s.names X rid o) 0 :=
  costs_forM (k := 0) (fun _ => free_bind (costs_free rfl) fun _ => free_bind (costs_free rfl) fun _ => costs_free rfl) _
theorem costs_remake (A a j y) : Costs inRelay (remake (fun z => relay (Y := Y) (E := E) (.ask z)) A a j y) 0 :=
  free_bind (costs_free rfl) fun _ => free_bind (costs_each (k := 0) fun _ => Costs.ite (costs_free rfl) trivial) fun _ => trivial
theorem costs_copied (s : Copy Y E) (x) : Costs inRelay (s.moved x) (1088 * x.Requests.toNat) := by
  cases x
  case ask z =>
    cases z
    case leaf a j t m => exact Costs.map (by cases s.home.set (.leaf a j t m); exacts [costs_own .., trivial])
    case root => exact (costs_own ..).map
    all_goals exact (costs_relayed _).map
  case pass => exact Costs.ite (costs_relayed _).map trivial
  case hold => exact Costs.ite (costs_relayed _).map trivial
  case audit =>
    refine bind_free (costs_relayed _) fun r => ?_
    cases r
    exacts [trivial, (costs_remake ..).map]
  all_goals exact (costs_relayed _).map
theorem costs_turn (s : Copy Y E) (x) : Costs inRelay (s.move X x) (onTurns x) := by
  cases x <;> simp only [Copy.move, onTurns]
  case hash => exact costs_engine ..
  case key => exact Costs.ite trivial (free_bind (costs_ideal rfl) fun _ => free_bind (costs_free rfl) fun _ => trivial)
  case fix => exact Costs.ite trivial (costs_engine ..).map
  case read => exact Costs.ite (costs_touch ..).map trivial
  case draw => exact Costs.ite trivial (costs_engine ..).map
  case start j t =>
    refine Costs.ite ?_ trivial
    cases X.request t with
    | none => trivial
    | some o =>
      refine free_bind (costs_inner ..) fun rid => free_bind (costs_touch ..) fun s' => free_bind (costs_engine ..) fun r => ?_
      split
      · exact free_bind (Costs.sample _ 0).map fun _ => trivial
      · trivial
  case post =>
    refine free_bind (costs_engine ..) fun r => ?_
    split
    · exact Costs.ite (free_bind (costs_mapM (fun _ => (Costs.sample _ 0).map) _) fun _ => free_bind (costs_own ..) fun _ => trivial) trivial
    · trivial
  case collect j n =>
    cases s.home.runs j n with
    | none => trivial
    | some r =>
      refine Costs.ite (free_bind (costs_engine ..) fun g => ?_) trivial
      split
      · exact free_bind (costs_names ..) fun _ => free_bind (costs_free rfl) fun _ => free_bind (costs_free rfl) fun _ => trivial
      · trivial
  case cover => trivial
  case move => exact Costs.ite (costs_copied ..) trivial
theorem costs_batches {P : Batch.Player Y E α} {n} (h : Costs (Sum.elim (fun _ => 1) onTurns) P n) : Costs onMoves (Batch.translate X P) n := by
  refine Costs.map (costs_aside _ (Costs.serve ?_ h _))
  rintro (z | x) s
  exacts [Costs.map (Costs.call le_rfl), costs_turn X s x]

variable [Fintype F.R.Slot] [Fintype F.R.R₁]
section Chain
variable {R : Y.firm.Course} (code : F.Dg → Bytes)
def onActs : Bytes ⊕ Chain.Act E R → ℕ | .inl _ => 1 | .inr (.batch x) => onTurns x | _ => 0
abbrev inChain : R.Calls C ⊕ Own Y E → ℕ := Sum.elim onRun fun _ => 0
theorem costs_call (x : R.Calls C) {n} (h : onRun x ≤ n) : Costs inChain (Chain.relay (E := E) x) n := Costs.call h
theorem costs_passed {x : Batch.Relay Y E α} {n} (h : Costs inRelay x n) : Costs inChain (Chain.passed (R := R) x) n := by
  refine Costs.via ?_ h
  rintro ((z | y) | z)
  exacts [costs_call _ le_rfl, costs_call _ le_rfl, costs_own ..]
theorem costs_act (x : Chain.Act E R) (s) : Costs inChain (Chain.move X code x s) (onActs (.inr x)) := by
  obtain ⟨s, K⟩ := s
  cases x with
  | batch x =>
    have plain := (costs_passed (R := R) (costs_turn X s x)).map (f := fun r => (r.1, r.2, K))
    cases x with
    | cover a => trivial
    | move y =>
      cases y with
      | pass => trivial
      | _ => exact plain
    | _ => exact plain
  | run x =>
    cases x with
    | ask z => exact (costs_call _ le_rfl).map
    | fix k => exact (costs_call _ le_rfl).map
    | offer b o =>
      refine Costs.map ?_
      split
      · exact free_bind (costs_call (.inr (.inl (.pass ..))) le_rfl) fun _ => costs_call (.inr (.inr (.offer ..))) le_rfl
      · trivial
    | start j b x => exact Costs.ite (free_bind (costs_passed (costs_engine ..)) fun _ => Costs.map (Costs.ite (costs_call _ le_rfl) trivial)) trivial
    | reply j b y => exact Costs.ite (costs_call _ le_rfl).map trivial
    | root j b ρ => exact Costs.map (Costs.ite (costs_call _ le_rfl) trivial)
    | list j b l => exact Costs.ite (costs_call _ le_rfl).map trivial
  | told j c =>
    refine Costs.map (Costs.ite trivial ?_)
    cases c
    exacts [costs_call _ le_rfl, costs_call _ le_rfl]
theorem costs_chain {P : Chain.Player E R α} {n} (h : Costs onActs P n) : Costs onRun (Chain.translate X code P) n := by
  refine Costs.map (costs_aside _ (Costs.serve ?_ h _))
  rintro (z | x) s
  exacts [Costs.map (Costs.call le_rfl), costs_act X code x s]
end Chain

namespace OnWhole
open Whole Whole.Hop Whole.Hop.Counting
variable {J : Y.firm.Joint} (many : ℕ)
def onDeeds : Bytes ⊕ Whole.Deed E J → ℕ | .inl _ => 1 | .inr (.move (.batch (.move x))) => 1088 * x.Requests.toNat | _ => 0
theorem costs_unsworn {A : Whole.Player E J α} {h r o} (hh : Prog.Calls Sum.isLeft A h)
    (hr : Prog.Calls o A r) (e : ∀ x, onDeeds (.inr x) ≤ 1088 * (o (.inr x)).toNat) : Costs onActs (Whole.unsworn X many A) (h + 1088 * r) := by
  rw [Whole.Hop.unsworn_eq]
  refine (Pays.beside _ (pays_core X many (a := 0) (b := 0) (r := 0) (d := 0) (e := 0) (u := 0) (c' := onDeeds) ?_ (fun _ => le_rfl) ?_ (fun x _ => by simp)
    (((pays_iff.2 hh).add ((pays_iff.2 hr).times 1088)).mono ?_ le_rfl))).costs
  · constructor <;> intros <;> rfl
  · rintro (x | x | x)
    · cases x <;> simp [onActs, onDeeds, onTurns]
    all_goals simp [onActs, onDeeds]
  · rintro (z | x)
    · simp [onDeeds]
    · exact (e x).trans (Nat.le_add_left ..)
end OnWhole

namespace OnJoinedWhole
open Whole.Knit Whole.Knit.Hop Whole.Knit.Hop.Counting
variable {J : Y.firm.Knit} (many : ℕ)
def onDeeds : Bytes ⊕ Whole.Knit.Deed E J → ℕ | .inl _ => 1 | .inr (.move (.batch (.move x))) => 1088 * x.Requests.toNat | _ => 0
theorem costs_unsworn {A : Whole.Knit.Player E J α} {h r o} (hh : Prog.Calls Sum.isLeft A h)
    (hr : Prog.Calls o A r) (e : ∀ x, onDeeds (.inr x) ≤ 1088 * (o (.inr x)).toNat) : Costs onActs (Whole.Knit.unsworn X many A) (h + 1088 * r) := by
  rw [Whole.Knit.Hop.unsworn_eq]
  refine (Pays.beside _ (pays_core X many (a := 0) (b := 0) (r := 0) (d := 0) (e := 0) (u := 0) (c' := onDeeds) ?_ (fun _ => le_rfl) ?_ (fun x _ => by simp)
    (((pays_iff.2 hh).add ((pays_iff.2 hr).times 1088)).mono ?_ le_rfl))).costs
  · constructor <;> intros <;> rfl
  · rintro (x | x | x)
    · cases x <;> simp [onActs, onDeeds, onTurns]
    all_goals simp [onActs, onDeeds]
  · rintro (z | x)
    · simp [onDeeds]
    · exact (e x).trans (Nat.le_add_left ..)
end OnJoinedWhole
end Requests
open Requests

attribute [local irreducible] Costs Law.Calls Prog.Calls ForgerHashes
theorem batchRequests : BatchRequests := fun _ _ _ _ _ _ X _ _ _ hh hr => hashed fun w => costs_batches X
  (weighed (hh w) (hr w) ⟨fun _ => le_rfl, fun x => by cases x <;> exact le_rfl⟩)
theorem chainRequests : ChainRequests := fun _ _ _ _ C' _ _ _ _ X code _ _ _ hh hr => hashed fun w => costs_unshown C' (costs_chain X code
  (weighed (hh w) (hr w) ⟨fun _ => le_rfl, fun x => by
    cases x with
    | batch x => cases x <;> exact le_rfl
    | _ => exact Nat.zero_le _⟩))
theorem wholeRequests : WholeRequests := fun _ _ _ _ C' _ _ _ _ X code many _ _ _ hh hr =>
  hashed fun w => costs_unshown C' (costs_chain X code (OnWhole.costs_unsworn X many (hh w) (hr w) fun x => by
    rcases x with (x | _) | _ <;> (try cases x) <;> exact le_rfl))
theorem joinedWholeRequests : JoinedWholeRequests := fun _ _ _ _ C' _ _ _ _ X code many _ _ _ hh hr =>
  hashed fun w => costs_unshown C' (costs_chain X code (OnJoinedWhole.costs_unsworn X many (hh w) (hr w) fun x => by
    rcases x with (x | _) | _ <;> (try cases x) <;> exact le_rfl))

end RobustTables
