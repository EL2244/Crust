import Refine.ChainLocked.Proof.Counts.Shares
/-! # The counts of tests, meetings and decodings grow slowly -/
noncomputable section
namespace Refine.ChainLocked
open Common Rust Spec Classical
open _root_.Consensus (Suite Proposal)
open Refine.Freshet Refine.Freshet.Spec Refine.Maps
namespace Counting
variable [Lock] {S : Suite} {O : Oracles} {C : Scope} {b c : ℕ} {g : Gather}

/-- The counts of a gather, and of all gathers, are at most b. -/
def Few (C : Scope) (b : ℕ) (g : Gather) : Prop := g.rows.tally.tests ≤ b ∧ Low C.s.n b g.shares
def AllFew (C : Scope) (b : ℕ) (x : State) : Prop := ∀ y ∈ x.gathers, ∀ g ∈ y.2, Few C b g
theorem Few.mono (h : Few C b g) (e : b ≤ c) : Few C c g := ⟨h.1.trans e, h.2.1, h.2.2.1.trans e, h.2.2.2.1, h.2.2.2.2.trans e⟩
theorem Few.new (M : Bytes) : Few C b (.new O C M) :=
  ⟨Nat.zero_le _, List.length_replicate, Nat.zero_le _, le_rfl, Nat.zero_le _⟩
theorem Few.add (h : Few C b g) (k : Bool) (i : ℕ) (v : Held) : Few C b (g.add C k i v).2 := by
  cases v <;> simp only [Gather.add]
  · exact h
  · split
    · exact ⟨(rows_add ‹_›).trans_le h.1, h.2⟩
    · exact h
  · split
    · exact ⟨h.1, h.2.add ‹_›⟩
    · exact h

theorem Few.make (hC : Scope.Ok C) {w : Work} (h : Few C b w.g) (view : ℕ) (order : List ℕ) (head : Bytes) (k : Bool) :
    Few C (b + 8000) (w.make S O C view order head k).g := by
  have same := h.mono (Nat.le_add_right b 8000)
  have close (r : Option Cert × Work) (x : Kind) (hr : Few C (b + 8000) r.2.g) : Few C (b + 8000) (r.2.g.set k x) := hr
  unfold Work.make
  split
  · exact same
  refine close _ _ ?_
  split
  · exact same
  cases k
  · have t : (w.g.rows.open O C.s order).2.tally.tests ≤ b + 8000 := (open_counts hC.1 _ order).trans (by have := h.1; omega)
    simp only [Bool.false_eq_true, if_false, Work.salted]
    generalize w.g.rows.open O C.s order = y at t
    obtain ⟨_ | ⟨head, who⟩, rows⟩ := y
    · exact ⟨t, same.2⟩
    · dsimp only
      split <;> exact ⟨t, same.2⟩
  · simp only [if_true, Work.signed]
    split
    · rename_i T _ o hT _
      obtain ⟨-, s, -⟩ := hC.2.2.2 T hT
      have t := Low.assemble (O := O) (T := T) (s ▸ hC.1) (s ▸ h.2) o C.coins order
      rw [s] at t
      generalize w.g.shares.assemble O T o C.coins order = y at t
      obtain ⟨_ | ⟨fin, missed⟩, shares⟩ := y <;> exact ⟨same.1, t⟩
    · exact same

variable {x : State} {e : Env} {view : ℕ} {M : Bytes}
theorem AllFew.mono (h : AllFew C b x) (e : b ≤ c) : AllFew C c x := fun y hy g hg => (h y hy g hg).mono e
theorem AllFew.held (h : AllFew C b x) : ∀ g ∈ x.held view, Few C b g := fun g hg => by
  unfold State.held at hg
  cases f : look x.gathers view with
  | none => simp [f] at hg
  | some l => exact h _ (mem_of_look (k := view) f) g (by simpa [f] using hg)
theorem AllFew.find (h : AllFew C b x) (hg : x.find view M = some g) : Few C b g := h.held g (List.mem_of_find?_eq_some hg)
theorem AllFew.put (h : AllFew C b x) {l : List (ℕ × List Gather)} (hl : l ⊆ x.gathers) {m : List Gather} {s}
    (hm : ∀ g ∈ m, Few C b g) : AllFew C b ⟨Maps.put l view m, s⟩ := fun y hy =>
  (mem_put.1 hy).elim (fun a => a ▸ hm) fun a => h y (hl a.1)
theorem AllFew.write (h : AllFew C b x) (hg : Few C b g) : AllFew C b (x.write view g) :=
  h.put (fun _ a => a) fun z hz => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    split_ifs
    · exact hg
    · exact h.held y hy
theorem AllFew.admit (h : AllFew C b x) {y} (hy : x.admit O C view M = some y) : AllFew C b y.1 ∧ Few C b y.2 := by
  simp only [State.admit] at hy
  split at hy
  · cases hy
  cases hy
  have g : Few C b ((x.find view M).getD (.new O C M)) := by
    cases f : x.find view M with
    | none => exact .new M
    | some g => exact h.find f
  refine ⟨h.put (by split <;> simp [List.tail_subset]) fun z hz => ?_, g⟩
  split at hz
  · exact h.held z hz
  · rcases List.mem_append.1 hz with a | a
    · exact h.held z (List.mem_of_mem_take a)
    · exact List.mem_singleton.1 a ▸ g
theorem AllFew.settle (h : AllFew C b x) : AllFew C b (x.settle e view).1 := fun y hy => h y (List.mem_of_mem_filter hy)
theorem AllFew.form (hC : Scope.Ok C) (h : AllFew C b x) (head : Bytes) :
    AllFew C (b + 2 ^ 14) (x.form S O C e view M head).1 := by
  have up := h.mono (Nat.le_add_right b (2 ^ 14))
  unfold State.form
  split
  · exact up
  · rename_i g hg
    have w := (Few.make (S := S) (O := O) hC (Few.make (S := S) (O := O) hC (w := ⟨g, x.strikes, e⟩)
      (h.find (Option.filter_eq_some_iff.1 hg).1) view (order x.strikes) head false) view (order x.strikes) head true).mono
      (c := b + 2 ^ 14) (by omega)
    have y := up.write (view := view) w
    dsimp only
    split
    · exact AllFew.settle y
    · exact y

theorem AllFew.run (hC : Scope.Ok C) {enc : Proposal → Bytes} {x : State × Env} (h : AllFew C b x.1) (c : Call) :
    AllFew C (b + 2 ^ 14) (c.run S O C enc x).1 := by
  obtain ⟨x, e⟩ := x
  have up := h.mono (Nat.le_add_right b (2 ^ 14))
  cases c with
  | hold p k votes =>
    simp only [Call.run, State.hold]
    split
    · exact up
    · rename_i y g hy
      obtain ⟨a, f⟩ := h.admit hy
      refine AllFew.form hC (a.write ?_) _
      exact List.foldlRecOn (motive := fun r : List ℕ × Gather => Few C b r.2) _ _ f fun r hr v _ => hr.add k v.1 v.2
  | passed p k c =>
    simp only [Call.run, State.passed]
    split
    · exact up
    have hy : AllFew C b ((x.admit O C p.view (message C.d p)).elim x fun y => y.1.write p.view
        (y.2.set k { y.2.kind k with done := (y.2.kind k).done.or (some c), unseen := none })) := by
      cases f : x.admit O C p.view (message C.d p) with
      | none => exact h
      | some y => exact (h.admit f).1.write (h.admit f).2
    split
    · exact AllFew.settle (hy.mono (Nat.le_add_right ..))
    · exact AllFew.form hC hy _
  | knows p k c =>
    simp only [Call.run, State.knows]
    split
    · exact up
    · rename_i g hg
      have f := up.find (Option.filter_eq_some_iff.1 hg).1
      exact up.write f
  | again => exact up
  | voting view skips patience => exact up
  | clock now => exact up

theorem AllFew.runs (hC : Scope.Ok C) (enc : Proposal → Bytes) (calls : List Call) : ∀ {b} {x : State × Env}, AllFew C b x.1 →
    AllFew C (b + 2 ^ 14 * calls.length) (calls.foldl (Call.run S O C enc) x).1 := by
  induction calls with
  | nil => exact fun h => h
  | cons c l ih => exact fun h => (ih (h.run hC c)).mono (by rw [List.length_cons]; omega)
end Counting
open Counting

theorem counts [Lock] (S O) : Counts S O := by
  refine ⟨fun y h z hz g hg => ?_, fun C enc calls e hC y hy g hg => ?_⟩
  · obtain ⟨a, b, c, d⟩ := h _ (List.mem_map_of_mem hz) _ (List.mem_map_of_mem hg)
    exact ⟨a.trans_lt (by norm_num), b.trans_lt (by norm_num), c.trans_lt (by norm_num), d.trans_lt (by norm_num)⟩
  · obtain ⟨a, -, b, c, d⟩ := AllFew.runs (S := S) (O := O) hC enc calls (b := 0) (x := (.new C.s.n, e)) (fun _ h => nomatch h) y hy g hg
    rw [Nat.zero_add] at a b d
    exact ⟨a, b, c.trans d, d⟩

end Refine.ChainLocked
