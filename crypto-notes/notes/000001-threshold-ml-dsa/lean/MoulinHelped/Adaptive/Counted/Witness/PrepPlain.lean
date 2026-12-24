import MoulinHelped.Adaptive.Counted.Witness.Short
import MoulinHelped.Adaptive.Proof.MoreYields
import MoulinHelped.Adaptive.Static.Proof.AlgShift
import MoulinHelped.Adaptive.Static.Proof.FlowStShows
/-! # The plain engine sends short messages -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Counted.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common Cost
open Front More
/-- The lemmas on steps hold at each set of corrupt parties. -/
local instance : Bad := ⟨fun _ => False⟩
variable {G : Setup} {β : Type} {t : Task G} {P : Plan} (hs : (participants t).length ≤ 256) (i : Party G)
include hs

theorem said_sum {v : Vals} (h : Short v) : Said t (.sent { sum := v }) := said_plain hs h past_zero past_zero fun _ _ => rfl
theorem fine_openings {top last} {Q : β → Prop} : ∀ (p : Program Affine β) n seen r x s cl pr, p.Within top last n s cl pr → Yields Q p →
    (∀ o v, Short v → Said t (.sent { x o with sum := v })) → FinePre t (fun y => last y.1 ∧ Q y.1) (P.openings t i p n seen r x)
  | .done _, _, _, _, _, _, _, _, h, h', _ => ⟨h, h'⟩
  | .fail, _, _, _, _, _, _, _, _, _, _ => trivial
  | .step c k, n, _, _, _, _, _, _, h, h', hx => by
    have e := List.length_zipWith (f := fun (c : Relation Affine) (r : Affine) => (c.pairs, c.v - r)) (l₁ := c) (l₂ := (assign c n).1)
    rw [st_assign_length, min_self] at e
    refine ⟨fun o _ => hx o _ (past_cut _ (e.le.trans (h.2.2.1.trans (by norm_num))) (Nat.zero_le _)), trivial, fun r _ => ?_⟩
    exact fine_openings _ _ _ _ _ _ _ _ (h.2.2.2.2.2.2 _ (by rw [List.length_map, List.length_range, e])) (h' _ (by simp [st_assign_length]))
      fun _ _ => said_sum hs
attribute [local irreducible] Fine
theorem fine_openCoin {x : PartyState G → Vals} (h : ∀ o, Short (x o)) : FinePre t (fun _ => True) (openCoin t i x) :=
  (fine_listing hs i _ _ fun o _ => h o).bind fun _ _ => (fine_fitted ..).map fun _ _ => trivial
theorem fine_foldRound (n) {R : Check.Fold} (h : R.len ≤ 2 ^ 18) (x) : FinePre t (fun _ => True) (foldRound t i n R x) :=
  (fine_exchange fun _ _ => said_sum hs (past_cut _ (show 16 * R.len - 16 ≤ _ by omega) (Nat.zero_le _))).map fun _ _ => trivial
theorem fine_check (h : P.Sized) (l n) : FinePre t (fun _ => True) (P.check t i l n) := by
  have k := h.2.2.2
  unfold Plan.check; dsimp only
  refine (fine_openCoin hs i fun _ => past_narrow _ (by norm_num)).bind fun _ _ => ?_
  refine (fine_foldRound hs i _ (show P.k1 ≤ _ by omega) _).bind fun _ _ => ?_
  refine (fine_openCoin hs i fun _ => past_narrow _ (by norm_num)).bind fun _ _ => ?_
  refine (fine_foldRound hs i _ (show P.k2 + 1 ≤ _ by omega) _).bind fun _ _ => ?_
  refine (fine_openCoin hs i fun _ => past_narrow _ (by norm_num)).bind fun _ _ => (fine_require _).bind fun _ _ => ?_
  refine (fine_listing hs i _ _ fun _ _ => .cat (n := 32) _ (.ite (past_cut _ le_rfl (Nat.zero_le _)) past_zero) (by norm_num) (by norm_num)).bind fun _ _ => ?_
  exact (fine_fitted ..).bind fun _ _ => (fine_require _).bind fun _ _ => (fine_fitted ..).map fun _ _ => trivial
theorem said_audit {r : Broadcast G} (h : r.audited ⊆ range 64) (o) {v w : Vals} (hv : Short v) (hw : Short w) :
    Said t (.sent { P.audit t i o r with sum := v, covered := w }) :=
  said_plain hs hv (past_cut _ (by norm_num) (by norm_num)) hw fun _ e => if_neg fun u => absurd (mem_range.1 (h u.2)) (by omega)
omit hs in
theorem short_rounding (h : t.candidates ≤ 64) (o) : Short (P.roundingMessage t i o) :=
  .ite (past_cut _ (Nat.zero_le _) (show 2816 * t.candidates ≤ _ by omega)) past_zero
omit hs in
theorem late_names {x : Output} (h : x ∉ outputs) : ∃ τ, 32 ≤ τ ∧ x ∈ [.nonce τ, .cross τ, .noise τ] := by
  cases x <;> simp [outputs, first] at h ⊢ <;> omega
theorem mac_le (hK : t.attempts ≤ 32) : t.macCount.1 ≤ 2 ^ 16 ∧ t.macCount.2 ≤ 2 ^ 17 := by
  have a : #t.signers ≤ #t.parties := card_le_card (by cases t <;> first | exact empty_subset _ | exact filter_subset ..)
  rw [participants, List.length_append, length_sort] at hs
  have := Nat.mul_le_mul (show 8 + 8 * #t.signers ≤ 2056 by omega) hK
  simp only [Task.macCount]; omega
/-- The outputs of a program are short, and 0 for attempts that are void. -/
def Ended (out : Outputs Affine) : Prop :=
  ∀ x k, (2 ^ 22 ≤ k ∨ ∃ τ, ¬ (out.revealed τ).isSome ∧ x ∈ [.nonce τ, .cross τ, .noise τ]) → out.shared x k = 0
theorem fine_engine (F : P.Fits t) (hK : t.attempts ≤ 32) (hy : ∀ e live, Yields Ended (P.program e live)) : FinePre t Result (P.engine t i) := by
  have c := Task.cands_plain F.plain; have := mac_le hs hK
  unfold Plan.engine; dsimp only
  refine (fine_exchange fun o _ => said_plain hs (past_cut _ (F.counts.1.trans (by norm_num)) (Nat.zero_le _))
    (short_rounding i (by omega) o) past_zero fun _ _ => rfl).bind fun r _ => (fine_require _).bind fun _ h => ?_
  refine (fine_openings hs i _ _ _ _ _ _ _ _ (F.within r.1.sum r.1) (hy _ _) fun o v hv => ?_).bind fun y hy => ?_
  · split_ifs
    · exact said_sum hs hv
    · exact said_audit hs i (h.2.2.trans (range_subset_range.2 (by omega))) o hv past_zero
  refine (fine_check hs i F.sized _ _).bind fun _ _ => (fine_exchange fun _ _ => said_sum hs past_zero).map fun _ _ j o x => ⟨fun k hk => ?_, fun hx => ?_⟩
  · refine Prod.ext (congrArg (P.eval t j o) (hy.2 x k (.inl hk))) ?_
    cases x <;> first | rfl | exact if_neg fun e => by first | omega | (split_ifs at e <;> dsimp only at e <;> omega)
  · obtain ⟨τ, hτ, e⟩ := late_names hx
    have no : ¬ (y.1.revealed τ).isSome := fun e => by have := (hy.1.2 τ e).1; omega
    refine funext fun k => Prod.ext (congrArg (P.eval t j o) (hy.2 x k (.inr ⟨τ, no, e⟩))) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at e
    rcases e with rfl | rfl | rfl <;> first | rfl | exact if_neg fun e => no e.1
omit hs in
attribute [local irreducible] Yields in
theorem yields_ended (hK : t.attempts ≤ 32) (e live) : Yields Ended (t.plan.program e live) := by
  have make (r) : Yields Ended (keygenProgram r (cell true) e) := (yields_make r _ e).mono fun out h x k u => h.2 x k <| by
    rcases u with u | ⟨τ, -, u⟩
    · cases x <;> simp only [madeSize] <;> omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at u
      rcases u with rfl | rfl | rfl <;> exact Nat.zero_le _
  rcases t with _ | ⟨S, key, K, k, w⟩ | _ <;> simp only [Task.plan]
  · exact make _
  · refine (yields_batch _ _ e K live).mono fun out h x k u => h x k ?_
    replace hK : K ≤ 32 := hK
    rcases u with u | ⟨τ, no, u⟩
    · cases x <;> simp only [batchSize] <;> first | omega | (split_ifs <;> omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at u
      rcases u with rfl | rfl | rfl <;> exact (if_neg no).le.trans (Nat.zero_le _)
  · exact make _
end MoulinHelped.Adaptive.Counted.Witness
