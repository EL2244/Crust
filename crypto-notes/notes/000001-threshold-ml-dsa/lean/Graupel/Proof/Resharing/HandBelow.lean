import Graupel.Proof.Resharing.TopRel
open Common.Hop Graupel.Proof
/-! # Graupel across resharing: the calls on processes below, at fixed tables -/
noncomputable section
namespace Graupel.Reshare.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (beside avg_under host_on val_call)
open Graupel.Proof.Whole (code number under)
open Graupel.Reshare.Out (hashed drawn Hid)
open Graupel.Reshare.Runs
open Graupel.Mirror (Outside Under)
open scoped ENNReal
open Graupel.Mirror (Low Floor)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)}
section
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} {C : Sign.Caps} {G : Low C S}
theorem val_read (c : Offsets.Cell 128) (a rd) (Y) : Hop.val G.inner Y (call (Sum.inr (Sum.inr (Sum.inr c)))) (a, rd) =
    Y (G.stream ((), .inl (Whole.under c))) (a, ((), Whole.under c, c) :: rd) := by
  refine (val_call G.inner (Sum.inr (Sum.inr (Sum.inr c))) ..).trans ((Hyb.avg_map ..).trans ?_)
  refine (val_map G.base (fun (r : Two.Whole.Point S × _) t => Y r.1 (r.2, t)) _ _ _).trans ((val_call G.base (Sum.inl ((), Whole.under c, c)) ..).trans ?_)
  exact (congrArg (avg · _) (host_on ..)).trans (avg_pure ..)
theorem val_reads {n : ℕ} (cell : Fin n → Offsets.Cell 128) (hidden : Fin n → Prop) (a rd) :
    ∃ rd', (∀ e ∈ rd', e ∈ rd ∨ ∃ k, e = ((), Whole.under (cell k), cell k)) ∧ ∀ (known : Fin n → Two.Whole.Point S) Y,
      Hop.val G.inner Y (each n fun k => if hidden k then
      call (Sum.inr (Sum.inr (Sum.inr (cell k)))) else pure (known k)) (a, rd) =
      Y (fun k => if hidden k then G.stream ((), .inl (Whole.under (cell k))) else known k) (a, rd') := by
  induction n generalizing rd with
  | zero => exact ⟨rd, fun _ => .inl, fun _ Y => (val_pure ..).trans (congrArg (Y · _) (funext fun k => k.elim0))⟩
  | succ n ih =>
    obtain ⟨rd', m, e⟩ := ih (fun k => cell k.succ) (fun k => hidden k.succ)
      (if hidden 0 then ((), Whole.under (cell 0), cell 0) :: rd else rd)
    refine ⟨rd', fun x u => (m x u).elim (fun u => ?_) fun ⟨k, z⟩ => .inr ⟨_, z⟩, fun known Y => (val_bind ..).trans ?_⟩
    · split_ifs at u
      exacts [(List.mem_cons.1 u).symm.imp id fun z => ⟨0, z⟩, .inl u]
    · have fin (y) (h : y = if hidden 0 then G.stream ((), .inl (Whole.under (cell 0))) else known 0) : Y (Fin.cons y fun k =>
          if hidden k.succ then G.stream ((), .inl (Whole.under (cell k.succ))) else known k.succ) (a, rd') =
          Y (fun k => if hidden k then G.stream ((), .inl (Whole.under (cell k))) else known k) (a, rd') :=
        congrArg (Y · _) (funext fun k => Fin.cases h (fun _ => rfl) k)
      beta_reduce
      by_cases h : hidden 0
      · rw [if_pos h] at e ⊢
        exact (val_read ..).trans ((val_bind ..).trans ((e _ _).trans ((val_pure ..).trans (fin _ (if_pos h).symm))))
      · rw [if_neg h] at e ⊢
        exact (val_pure ..).trans ((val_bind ..).trans ((e _ _).trans ((val_pure ..).trans (fin _ (if_neg h).symm))))
end
namespace Tables
variable {g : Tables F C} {κ : Up.Keys engine} {k : Setting L kem} {s : Seat L} {v : Vault L kem.CT} {d : Deep E C}
  {w : Under E (L.t 0) (L.n 0) (bad C 0)}
/-- The processes of the game below, on its streams. -/
abbrev processes (x : Two.Up.Held.Step (setup E C)) := (rosters E C).targets.answer (m := Wide.Early caps (setup E C))
  .nothing (fun c => call (Sum.inr (Sum.inr (Sum.inr c)))) (fun _ _ => sample Two.Up.Held.blind) x
theorem val_pass (he : w.mem.e = some d.store.1.e) (x : Wide.Pass (setup E C)) (no : ∀ e, x ≠ .add e) (Y) :
    Hop.val (g.rightAsk κ k s) Y (call (Sum.inr (Wide.Call.pass x))) (v, g.up κ d w) =
      Hop.val (g.at' κ d 0).low.inner (fun r u => Y (some r.1) (v, (κ.table, w.mem), ((κ, r.2, w.inputs), u.1), u.2))
        (Two.Up.Held.handing (rosters E C) caps κ.table (fun z => Wide.sealing (.ora (.inl z)))
          (fun c => call (Sum.inr (Sum.inr (Sum.inr c)))) (fun c => call (Sum.inr (Sum.inl c))) x.ask d.store)
        ((w.lots, w.drawn), d.reads) := by
  refine (val_call (g.rightAsk κ k s) (Sum.inr _) ..).trans ((Hyb.avg_map ..).trans ?_)
  refine (Low.val_request (G := (g.at' κ d 0).low) (w := w) (Wide.Call.pass x) fun y z => Y y (v, z)).trans ?_
  have one (T) : Wide.answer (C := caps) (rosters E C) (links F C) T (.pass x) w.mem =
      (fun y => (some y, w.mem)) <$> Wide.op (.pass x) := by
    cases x
    case add => exact (no _ rfl).elim
    all_goals exact if_pos (by simp [he])
  refine (congrArg (Hop.val _ _ · _) (one _)).trans ((val_map ..).trans ?_)
  exact (Low.val_op (G := (g.at' κ d 0).low) (w := w) (Wide.Op.pass x) _).trans (val_map ..)
theorem val_hand (he : w.mem.e = some d.store.1.e) (x : Two.Up.Held.Step (setup E C)) (quiet : ¬ x.shows) (Y) :
    Hop.val (g.rightAsk κ k s) Y (hand x) (v, g.up κ d w) = Hop.val (g.at' κ d 0).low.inner
      (fun r u => Y (some r.1) (v, (κ.table, w.mem), ((κ, (d.store.1, r.2), w.inputs), u.1), u.2)) (processes x d.store.2)
      ((w.lots, w.drawn), d.reads) := by
  refine (val_map ..).trans ((val_pass he (.hand x) nofun _).trans ?_)
  show Hop.val _ _ (if _ then _ else _) _ = _
  rw [if_neg quiet, val_map]
  rfl
variable (he : w.mem.e = some d.store.1.e)
include he
theorem val_startOld {U j x} (disk : d.store.2.disk U.source U.name j = some x) (ok : (rosters E C).targets.Takes U.source U.set ∧
    j ∈ U.set ∧ (rosters E C).targets.Honest U.source j) (Y) : Hop.val (g.rightAsk κ k s) Y (hand (.startOld U j)) (v, g.up κ d w) =
      Y (some (some d.store.2.next)) (v, g.up κ ⟨(d.store.1, d.store.2.start (.old U j x)), d.reads⟩ w) := by
  refine (val_hand he _ (by exact Bool.false_ne_true) _).trans ?_
  simp only [processes, Offsets.Setting.answer, disk, if_pos (And.intro (Or.inl ok.1) ok.2)]
  exact val_pure ..
theorem val_startNew {U i} (ok : (rosters E C).targets.Takes U.source U.set ∧ (rosters E C).targets.Honest U.target i) (Y) :
    Hop.val (g.rightAsk κ k s) Y (hand (.startNew U i)) (v, g.up κ d w) =
      Y (some (some d.store.2.next)) (v, g.up κ ⟨(d.store.1, d.store.2.start (.new U i)), d.reads⟩ w) := by
  refine (val_hand he _ (by exact Bool.false_ne_true) _).trans ?_
  simp only [processes, Offsets.Setting.answer, if_pos (And.intro (Or.inl ok.1) ok.2)]
  exact val_pure ..
theorem val_write {p name ρ i x} (e : d.store.2.proc p = .listed ρ i x) (free : d.store.2.disk ρ.task.target name i = none) (Y) :
    Hop.val (g.rightAsk κ k s) Y (hand (.write p name)) (v, g.up κ d w) = Y (some true) (v, g.up κ ⟨(d.store.1,
      { d.store.2.put p .gone with
        disk := fun r a k => if r = ρ.task.target ∧ a = name ∧ k = i then some x else d.store.2.disk r a k }), d.reads⟩ w) := by
  refine (val_hand he _ (by exact Bool.false_ne_true) _).trans ?_
  simp only [processes, Offsets.Setting.answer, e, if_pos free]
  exact val_pure ..
/-- The streams that a process reads. -/
def flows (g : Tables F C) (cell : Party → Offsets.Cell 128) (hidden : Party → Prop)
    (known : Party → Two.Whole.Point (setup E C)) (i : Party) : Two.Whole.Point (setup E C) :=
  if hidden i then g.stream ((), .inl (Whole.under (cell i))) else known i
theorem val_deal {p old new key U j x} (e : d.store.2.proc p = .old U j x) (own : old j = p) :
    let R := (rosters E C).targets; let cell (i : Party) : Offsets.Cell 128 :=
      ⟨key i, i ∈ R.low U.target, ⟨U, old, new⟩, j, i⟩
    ∃ rd, (∀ e ∈ rd, e ∈ d.reads ∨ ∃ i, e = ((), Whole.under (cell i), cell i)) ∧ ∀ known Y,
      let str := g.flows cell (R.Honest U.target) known
      Hop.val (g.rightAsk κ k s) Y (hand (.deal p old new key known)) (v, g.up κ d w) = avg Two.Up.Held.blind fun φ =>
        Y (some (some fun i => if i.val < R.size U.target ∧ i ∉ R.low U.target then
          R.through U.target (R.lam U.set j • x, φ) str i + str i else 0)) (v, g.up κ ⟨(d.store.1, d.store.2.put p .gone), rd⟩ w) := by
  intro R cell
  obtain ⟨rd, m, z⟩ := val_reads (G := (g.at' κ d 0).low) cell (R.Honest U.target) (w.lots, w.drawn) d.reads
  refine ⟨rd, m, fun known Y => ?_⟩
  refine (val_hand he _ (by exact Bool.false_ne_true) _).trans ?_
  simp only [processes, Offsets.Setting.answer, e, if_pos (Or.inl own), Offsets.Setting.cell, reduceCtorEq, if_false]
  exact (val_bind ..).trans ((z _ _).trans ((val_bind ..).trans ((val_sample ..).trans (congrArg _ (funext fun _ => val_pure ..)))))
theorem val_add {p old new key U i} (e : d.store.2.proc p = .new U i) (own : new i = p) :
    let R := (rosters E C).targets; let cell (j : Party) : Offsets.Cell 128 :=
      ⟨key j, i ∈ R.low U.target, ⟨U, old, new⟩, j, i⟩
    ∃ rd, (∀ e ∈ rd, e ∈ d.reads ∨ ∃ j, e = ((), Whole.under (cell j), cell j)) ∧ ∀ known seals Y,
      let str := g.flows cell (fun j => j ∈ U.set ∧ R.Honest U.source j) known
      Hop.val (g.rightAsk κ k s) Y (hand (.add p old new key known seals)) (v, g.up κ d w) = Y (some true) (v, g.up κ ⟨(d.store.1,
        d.store.2.put p (.added ⟨U, old, new⟩ i (∑ j ∈ U.set, if i ∈ R.low U.target then str j else seals j - str j))), rd⟩ w) := by
  intro R cell
  obtain ⟨rd, m, z⟩ := val_reads (G := (g.at' κ d 0).low) cell (fun j => j ∈ U.set ∧ R.Honest U.source j)
    (w.lots, w.drawn) d.reads
  refine ⟨rd, m, fun known seals Y => ?_⟩
  refine (val_hand he _ (by exact Bool.false_ne_true) _).trans ?_
  simp only [processes, Offsets.Setting.answer, e, if_pos own, Offsets.Setting.cell, reduceCtorEq, if_false]
  exact (val_bind ..).trans ((z _ _).trans (val_pure ..))
theorem val_list {p ws ρ i x} (e : d.store.2.proc p = .added ρ i x) (ranged : Two.Up.Held.Ranged ws) :
    let W := (rosters E C).weights (g.at' κ d 0).low.T ws; let new := decide (d.store.2.echo ρ = none)
    d.store.2.echo ρ = none ∨ d.store.2.echo ρ = some W → ∀ Y,
    Hop.val (g.rightAsk κ k s) Y (call (Sum.inr (Wide.Call.pass (.list p ws)))) (v, g.up κ d w) =
      Y (some (some (ρ, i, W.at x.1 + x.2))) (v, g.up κ ⟨({ d.store.1 with
        fixed := d.store.1.fixed || new, lists := d.store.1.lists + new.toNat },
        { d.store.2.put p (.listed ρ i x.1) with echo := update d.store.2.echo ρ (some W) }), d.reads⟩ w) := by
  intro W new ok Y
  refine (val_pass he (.list p ws) nofun _).trans ?_
  show Hop.val _ _ (if _ then _ else _) _ = _
  rw [if_pos ranged, val_map]
  simp only [Offsets.Setting.answer, e]
  rw [if_pos (ok.imp id .inl)]
  exact val_pure ..
end Tables
end Graupel.Reshare.Mirror
