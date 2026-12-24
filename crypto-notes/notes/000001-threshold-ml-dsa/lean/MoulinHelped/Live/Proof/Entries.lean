import MoulinHelped.Live.Proof.Values
/-! # The entry of each batch, read from the state of the middle game -/
open MoulinMajority
open MoulinHelped.Correct
noncomputable section
namespace MoulinHelped.Live
open Classical Function Finset Shared.Games Moulin.Proof Common MoulinHelped.FirstBatch
open Moulin.Engine (nth)
variable {G : Setup} {g : Oracles}

def pubOf (w : World G) (d : Transcript G) (told : ℕ → Option (ℕ → Moulin.Fp)) (τ : ℕ) : Both Fq :=
  let r := rounded d.task (fun k => if d.task.slots = 0 then (told τ).getD 0 k else Correct.handed w d τ k) 0
  both (roundedSum w d τ) + (modq r.1, modq r.2)
def restOf (w : World G) (d : Transcript G) (τ : ℕ) : Pair :=
  ∑ i ∈ d.task.rounders \ d.task.leastHonest, (w.peerRun d i).elim 0 fun b => b.own.2 (roundingPair d τ)
structure Entry (G : Setup) where (no : ℕ) (t : Task G) (keyTot : Vals) (vals : ℕ → Option Values) (rest : ℕ → Pair)
def Entry.key (b : Entry G) : KeyInfo := match b.t with | .batch _ key _ => key | _ => ⟨0, 0, 0, 0, 0⟩
def Entry.first (b : Entry G) : Option ℕ := (List.range 32).find? fun τ => (b.vals τ).isSome
def Entry.of (w : World G) (no : ℕ) (d : Transcript G) (told : ℕ → Option (ℕ → Moulin.Fp)) (tot : OutputShares) : Entry G :=
  ⟨no, d.task, tot .key, fun τ => (told τ).map fun _ => Values.of tot (pubOf w d told τ) τ, restOf w d⟩

structure Pins (w : World G) (s : State G) (no : ℕ) (D : Due G) : Prop where
  rid : ∃ y, w.committed[no]? = some y ∧ D.base.sid = some y.1
  pays : w.Pays D
  keys : ∀ j ∈ D.base.afterCommit.task.parties \ G.corrupt, s.share D.base.afterCommit.task j = some (D.key j)
def IsBatch (t : Task G) : Prop := ∃ S key K, t = .batch S key K
def batchAt (z : World G × State G × Bool) (no : ℕ) : Option (Entry G) :=
  if h : ∃ D, Pins z.1 z.2.1 no D ∧ IsBatch D.base.task then
    some (.of z.1 no h.choose.base h.choose.told (Up.crowdOf z.1 no h.choose).tot) else none
def valuesOf (no τ : ℕ) (z : World G × State G × Bool) : Option Values := (batchAt z no).bind (·.vals τ)
def entries (z : World G × State G × Bool) : List (Entry G) := (List.range z.1.committed.length).reverse.filterMap (batchAt z)
def keyTotal (s : State G) (t : Task G) : Vals := secretOf t.holders t.f (fun j _ => cut (2944, 1280) ((s.share t j).getD 0)) .key
def drawnOf (z : World G × State G × Bool) (w' : World G) (a : PrepRun G) (κ : PrepResult G) (aim : OutputShares) : Entry G :=
  .of w' z.1.committed.length a.transcript κ.revealed (update aim .key (keyTotal z.2.1 a.transcript.task))

variable {w w' : World G} {s s' : State G} {no : ℕ} {D D' : Due G} {ds : List (Due G)}
theorem Pins.unique (hG : G.Ok) (hw : w.Sane Task.plan) (P : Pins w s no D) (P' : Pins w s no D') :
    D.base = D'.base ∧ D.told = D'.told ∧ (Up.crowdOf w no D).tot = (Up.crowdOf w no D').tot := by
  obtain ⟨y, hy, r⟩ := P.rid
  obtain ⟨y', hy', r'⟩ := P'.rid
  cases hy.symm.trans hy'
  have rid : D.base.sid = D'.base.sid := r.trans r'.symm
  have et : D.base.task = D'.base.task := Transcript.t_of_rid (by rw [r]; rfl) rid
  have one (j) (hj : j ∈ D.base.task.holders \ G.corrupt) : D.base = D'.base ∧ D.told = D'.told ∧ D.raw j = D'.raw j := by
    have hj' : j ∈ (D.base.task.parties ∪ D.base.task.receivers) \ G.corrupt :=
      sdiff_subset_sdiff ((Task.holders_subset _).trans subset_union_left) (Subset.refl _) hj
    obtain ⟨b, hb, -, l, u, κ, t1, raw, f⟩ := P.pays.seats j hj'
    obtain ⟨b', hb', -, l', u', κ', t1', raw', f'⟩ := P'.pays.seats j (et ▸ hj')
    obtain rfl : b = b' := Option.some.inj ((Option.mem_def.1 hb).symm.trans ((Up.mate_of_rid w rid j).trans hb'))
    have len : D.base.past.length = D'.base.past.length := by omega
    have base : D.base = D'.base := by rw [← u, ← u', len]
    obtain ⟨cb, h⟩ := List.getElem?_of_mem (mate_spec hb).1
    obtain ⟨-, k, fl⟩ := log_flight hw.toTidy h (n := D.base.past.length) (List.getElem?_eq_getElem (by simp; omega))
    rw [u] at fl
    have e1 := f {} 0 k _ fl
    have e2 := f' {} 0 k _ (by rw [← base]; exact fl)
    have kp := mem_union_left D.base.task.receivers (mem_sdiff.1 hj).1
    rw [if_pos kp] at e1; rw [← et, if_pos kp] at e2
    cases e1.symm.trans e2
    exact ⟨base, t1.symm.trans t1', by rw [← raw, ← raw', et]⟩
  obtain ⟨j, hj⟩ := honest_nonempty hG (Up.pays_after hG P.pays).1
  rw [Transcript.after_t, Task.after_old] at hj
  obtain ⟨base, told, -⟩ := one j hj
  refine ⟨base, told, funext fun x => ?_⟩
  have keys := P'.keys
  simp only [Crowd.tot, Crowd.t, Up.crowdOf, ← base] at keys ⊢
  refine total_congr fun i hi => ?_
  rw [Option.some.inj ((P.keys i hi).symm.trans (keys i hi)), (one i (by rwa [Transcript.after_t, Task.after_old] at hi)).2.2]
theorem pins_of (W : Well w g s ds) (hD : ds[no]? = some D) : Pins w s no D :=
  let ⟨y, hy, r, p⟩ := W.owes.get hD; ⟨⟨y, hy, r⟩, p, (W.keys no D hD).1⟩
theorem batchAt_eq (hG : G.Ok) {l : Bool} (hw : w.Sane Task.plan) (P : Pins w s no D) (hb : IsBatch D.base.task) :
    batchAt (w, s, l) no = some (.of w no D.base D.told (Up.crowdOf w no D).tot) := by
  have h : ∃ D, Pins w s no D ∧ IsBatch D.base.task := ⟨D, P, hb⟩
  obtain ⟨h1, h2, h3⟩ := h.choose_spec.1.unique hG hw P
  rw [batchAt, dif_pos h, h3, h2, h1]
theorem batchAt_none {z : World G × State G × Bool} (h : ∀ y ∈ z.1.committed[no]?, ¬ IsBatch y.1.1) : batchAt z no = none :=
  dif_neg fun ⟨_, P, hb⟩ => let ⟨y, hy, r⟩ := P.rid; h y hy (rid_task r ▸ hb)
end MoulinHelped.Live
