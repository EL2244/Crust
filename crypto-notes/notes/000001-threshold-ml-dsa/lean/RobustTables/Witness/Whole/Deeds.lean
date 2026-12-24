import RobustTables.Statement.Whole.Game
import RobustTables.Witness.BothLimits
import RobustTables.Proof.Both.RowsCount

/-! # Accounts over real batches: what the tests admit, what a seeded wire reads, and limits -/
noncomputable section
namespace RobustTables.Whole.Witness
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinCores (bits)
open RobustTools (Extra Checks Accounting Claim Quad Affine)
open Adaptive.Records (Scheme)
open Firm Batch
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {J : Y.firm.Joint}
  [Fintype F.R.Slot] [Fintype F.R.R₁] (X : Batch.Rules F C C') {Q : Type} {A : Q → Type}
open RobustTools.Proof.Form (mem_mul mem_add)

/-! ## Statements on the larger hand -/
/-- The forms of degree one on the larger hand. -/
abbrev forms (J : Y.firm.Joint) (c : Ring) : Submodule (J.Y.carrier c) ((WireOf J c → J.Y.carrier c) → J.Y.carrier c) := Submodule.span _ (insert 1 (Set.range fun y u => u y))
theorem mem_wider {c : Ring} {φ} (h : φ ∈ Rowing.forms J c) : (fun v : WireOf J c → J.Y.carrier c => φ (v ∘ Sum.inl)) ∈ forms J c := by
  induction h using Submodule.span_induction with
  | mem φ h =>
    rcases h with e | ⟨y, e⟩
    · subst e; exact Submodule.subset_span (Set.mem_insert ..)
    · subst e; exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨.inl y, rfl⟩)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h h' => exact mem_add h h'
  | smul k _ _ h => exact mem_mul k h
theorem affine_wider {c : Ring} {φ} (h : Affine (J := ℕ) (Rowing.forms J c) φ) : Affine (J := ℕ) (forms J c) (φ ∘ fun v => (v.1 ∘ Sum.inl, v.2)) :=
  let ⟨_, ha, l, e⟩ := h; ⟨_, mem_wider ha, l, fun _ _ => e _ _⟩
/-- A row, read on the larger hand. -/
def recast (c : Ring) (q : Quad ((J.WireOf c → J.Y.carrier c) × (ℕ → J.Y.carrier c)) (J.Y.carrier c)) :
    Quad ((WireOf J c → J.Y.carrier c) × (ℕ → J.Y.carrier c)) (J.Y.carrier c) :=
  let g (v : (WireOf J c → J.Y.carrier c) × (ℕ → J.Y.carrier c)) := (v.1 ∘ Sum.inl, v.2)
  ⟨q.prods.map fun y => (y.1 ∘ g, y.2 ∘ g), q.rest ∘ g⟩
theorem all_wider (S : J.Statement) (c : Ring) : (wider (J := J) S c).all = (S c).all.map (Prod.map (recast c) id) := by
  rw [Claim.all, Claim.all, ← List.zipIdx_map, List.map_append]
  congr 2
  refine List.ext_getElem (by simp [wider]) fun i _ _ => ?_
  simp only [wider, List.getElem_mapIdx, List.getElem_map, Quad.less, recast, List.map_map]
  rfl
theorem count_wider (S : J.Statement) (r) : (wider (J := J) S r).products.length = (S r).products.length := by
  simp only [Rowing.length_products, wider, List.map_map, comp_def, List.length_map]
/-- **A statement that `Both/Game` admits is admitted on the larger hand,** so the test does not empty the honest accounts. -/
theorem admitted_wider {S : J.Statement} (h : Joint.Admitted C S) : Whole.Admitted C (wider S) := by
  obtain ⟨valid, straight, deep, wide⟩ := h
  refine ⟨fun r => ⟨?_, ?_⟩, fun r y hy => ?_, deep, fun r => by simpa only [wider, List.length_map] using wide r⟩
  · simpa only [all_wider, List.length_map] using (valid r).1
  · have := (valid r).2
    simp only [Claim.Plain, ← List.length_eq_zero_iff (l := Claim.products _)] at this ⊢
    rwa [count_wider]
  · rw [all_wider] at hy
    obtain ⟨q, h₁, rfl⟩ := List.mem_map.1 hy
    have := straight r q h₁
    refine ⟨fun z hz => ?_, affine_wider this.2⟩
    obtain ⟨z', h₂, rfl⟩ := List.mem_map.1 hz
    exact ⟨affine_wider (this.1 z' h₂).1, affine_wider (this.1 z' h₂).2⟩
/-- **From a stated state of the game, an honest party that has sent single keys passes all tests before the act of proof.** On the ports of the game it reads the true values and the name of the matter,
and then reaches this act. That the rows are zero and a message is sent is no part of the claim. No run reaches this state here. -/
theorem account_opens {ε : ℝ} (fine : Y.firm.Fine C C'.1 ε) (ok : J.Ok C) (low : Pairs.All Y.firm) (many) (key : Key) (w : (J.R.words C).Table) (t : (J.R.tallying C).Table)
    (s : Inside E J) (L : Log (C := C) (C' := C') J) (O : Oath J C) {k} (fix : O.fixed = some k) {j a y} (hj : j ∉ C) (new : O.proved j (.inl (.inl (.keys a y))) = none)
    (stands : L.Stands many (L.sources j (.inl (.inl (.keys a y))))) (sent : .keys a y ∈ s.1.1.said j) :
    ∃ (S : Statement J) (h : World J C → J.Y.Dg → p.Party → (accounting J C).Hand)
      (f : World J C → J.Y.Dg → Option (accounting J C).Talk → Over J C (Oracle E J) Oracle.Val (Option ((accounting J C).Talk × Option J.Y.Γ.Sig) × Oath J C)),
      proving X many (truePorts X key w t s L) L O j (.inl (.inl (.keys a y))) =
        port (trueWorld X key w t s L (L.sources j (.inl (.inl (.keys a y)))) k.1) >>= fun W => port (extra (.inl (.name j (.inl (.inl (.keys a y)))))) >>= fun st =>
          act (.prove j st S (h W st)) >>= f W st := by
  have ad : Whole.Admitted C (wider (Joint.wider (J := J) (Ledger.onKeys a y))) :=
    admitted_wider (Rowing.widerAdmitted p Y.firm J C C'.1 ε low (L.slots j) j (.inl (.keys a y)) fine ok)
  have go : ¬ (j ∈ C ∨ ¬ L.Stands many (L.sources j (.inl (.inl (.keys a y))))) := not_or.2 ⟨hj, not_not.2 stands⟩
  have told : (truePorts X key w t s L).told j (.inl (.keys a y)) = pure True := by
    simp only [truePorts, Sum.elim_inl]; exact congrArg pure (eq_true ⟨hj, sent⟩)
  have st : port (J := J) (C := C) (stated (truePorts X key w t s L) L j (.inl (.inl (.keys a y)))) = pure (some (wider (Joint.wider (J := J) (Ledger.onKeys a y)))) := by
    simp only [stated, told, Ledger.statement, pure_bind, if_true, map_pure, port, lift, via_pure]
  simp only [proving, fix, new, Option.elim_some, Option.elim_none, if_neg go, st, pure_bind, Option.filter_some, ad, decide_true, if_true]
  exact ⟨_, _, _, rfl⟩
/-- **A seeded wire reads the hidden stream at each holder outside `C⁺`, and at no holder inside.** The rule `r` is any function, and the holders evaluate it. -/
theorem seeded_reads (src) (W : World J C) (c : Ring) (n a) (r : F.Sources × F.Values → J.Y.carrier c) (l) :
    hand X src W l c (.inr ⟨n, a, fun U t => if U = C' then r t else 0⟩) =
      if l ∉ C'.1 then r (W.streams n C') * (J.Y.points c).phi a C'.1 ((J.Y.points c).x l) else 0 := by
  have : hand X src W l c (.inr ⟨n, a, fun U t => if U = C' then r t else 0⟩) =
    (J.Y.points c).point a (fun U => if U = C' then r (W.streams n U) else 0) l := by cases c <;> rfl
  rw [this, Points.point, Finset.sum_filter, Finset.sum_eq_single C']
  · by_cases h : l ∈ C'.1 <;> simp [h]
  · intro U _ hU; simp [hU]
  · intro hU; exact absurd (mem_univ _) hU

/-! ## Limits -/
/-- **Under a cap of six levels or fewer no preparer gives the account of its run.** The joined account of proofs/frazil-robust.md needs about five. -/
theorem run_account_refused (ok : J.R.Ok) {b a : Name} {j : p.Party} (ha : a ∈ Y.firm.attempts b) (hj : j ∈ Y.firm.crew b) (r : J.Record) {y} (hy : y ∈ r.said) (new : y.1.said = [])
    (deep : J.Y.deep ≤ 6) (many) (P : Ports J C Q A) (L : Log (C := C) (C' := C') J) (O : Oath J C) (fresh : O.proved j (.inr (b, r)) = none) :
    proving X many P L O j (.inr (b, r)) = pure (none, O) := by
  have no : ¬ Whole.Admitted C (wider (Joint.onRun b j r)) := by
    rintro ⟨valid, -, depth, -⟩
    have len : 256 * 2816 ≤ (wider (Joint.onRun b j r) .word).products.length := by
      rw [count_wider]
      obtain ⟨l, l', e⟩ := List.append_of_mem hy
      have := RobustTables.Witness.Limits.first_products ok ha hj new y.2
      rw [Rowing.length_products]
      simp only [Joint.onRun, e, List.flatMap_append, List.flatMap_cons, List.map_append, List.sum_append, List.map_map, comp_def, List.length_map] at this ⊢
      omega
    generalize wider (Joint.onRun b j r) = S at valid depth len
    have np : ¬ (S .word).Plain := fun h => by rw [Claim.Plain] at h; rw [h] at len; simp at len
    have hv := (valid .word).2
    rw [if_neg np] at hv
    have hl : (S .word).blocks.length ≤ 6 := (le_sup (f := fun c => (S c).blocks.length) (mem_univ Ring.word)).trans (depth.trans deep)
    have h1 : (S .word).blocks.prod ≤ 8 ^ (S .word).blocks.length := List.prod_le_pow_card _ _ fun x hx => (hv.1 x hx).2
    have h2 : 8 ^ (S .word).blocks.length ≤ 8 ^ 6 := Nat.pow_le_pow_right (by decide) hl
    have h3 := hv.2
    omega
  unfold proving
  cases O.fixed with
  | none => rfl
  | some k =>
    simp only [Option.elim, fresh]
    split_ifs
    · rfl
    · by_cases e : L.records j b = some r <;> simp [stated, e, no, port, lift, Option.filter]
/-- **Step 4 reads a global record.** A summary that lists the run of a batch is refused until its offer, and the offer is void until an honest party has taken the batch. -/
theorem run_waits (many) (P : Ports J C Q A) (L : Log (C := C) (C' := C') J) (O : Oath J C) (l s σ) (b o) (new : L.offers b = none) :
    (b ∈ s.sources.runs → answering X many P L O l s σ = pure none) ∧ ((∀ j, L.kept j b = none) → (L.after (E := E) X (.run (.offer b o)) ()).offers b = none) := by
  refine ⟨fun hb => ?_, fun no => ?_⟩
  · unfold answering
    cases O.fixed with
    | none => rfl
    | some k => exact if_neg fun x => x.2.1.2.2.2.2.2.2 b hb new
  · simp only [Log.after]; rw [if_neg]; exact new
    rintro ⟨-, -, j, h⟩; exact h (no j)
/-- A part of a message that marks the numbers that meet `φ`. -/
def marking (J : Y.firm.Joint) (C : Finset p.Party) (g : J.Y.Dg) (φ : ℕ → Prop) : More J C := .step 0 g fun c n => if φ n then (1 : J.Y.carrier c) else 0
/-- **Two calls on parts search all numbers, with no summary.** The call is answered in each state, by the game and by the simulator alike, and it is the call on no mark just if no number
meets `φ`. -/
theorem free_search (many) (P : Ports J C Q A) (L : Log (C := C) (C' := C') J) (O : Oath J C) (strict : Prop) (g : J.Y.Dg) (φ : ℕ → Prop) :
    deed (E := E) X many P L O strict (.ask (marking J C g φ)) = (·, O) <$> port (P.extra (.inl (marking J C g φ))) ∧
    (marking J C g φ = marking J C g (fun _ => False) ↔ ¬ ∃ n, φ n) := by
  refine ⟨rfl, fun h ⟨n, hn⟩ => ?_, fun h => ?_⟩
  · have := congrFun (congrFun (More.step.inj h).2.2 .key) n
    simp only [hn, if_true, if_false] at this
    exact one_ne_zero this
  · rw [show φ = fun _ => False from funext fun a => eq_false fun ha => h ⟨a, ha⟩]

end RobustTables.Whole.Witness
