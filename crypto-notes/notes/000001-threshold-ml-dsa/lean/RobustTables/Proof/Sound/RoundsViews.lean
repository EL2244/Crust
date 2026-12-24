import RobustTables.Proof.Sound.Stays
import RobustTables.Proof.After.Values

/-! # Progress: the record of a list after one more request -/
noncomputable section
namespace RobustTables.Sound.Rounds
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal bits Valid)
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {Z : X.Cheats} {u u' : Both' Z}

/-! ## Views -/
/-- The view after one more request. -/
abbrev more (v : View p) (toss : Toss) (x : List Fp × ℕ) : View p := ⟨v.list, toss, v.steps ++ [x]⟩
theorem done_more (v : View p) (toss x) : done (more v toss x) = (v.steps.map (·.2)).sum := by simp only [done, List.dropLast_concat]
theorem sent_more (v : View p) (toss x) : sent (more v toss x) = done v := by simp only [sent, done, List.dropLast_concat]
theorem starts_concat (l : List ℕ) (n s : ℕ) : starts s (l ++ [n]) = starts s l ++ if n = 0 then [] else [s + l.sum] := by
  induction l generalizing s with
  | nil => simp [starts]
  | cons a l ih => simp only [List.cons_append, starts, ih, List.append_assoc, List.sum_cons, Nat.add_assoc]
theorem starts_zero {l : List ℕ} (h : l.sum = 0) (s : ℕ) : starts s l = [] := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => rw [List.sum_cons] at h; rw [starts, if_pos (by omega), ih (by omega)]; rfl
theorem starts_steps (v : View p) : starts 0 (v.steps.map (·.2)) =
    starts 0 (v.steps.dropLast.map (·.2)) ++ if done v < (v.steps.map (·.2)).sum then [done v] else [] := by
  rcases List.eq_nil_or_concat' v.steps with e | ⟨l, a, e⟩
  · simp [done, e, starts]
  · simp only [done, e, List.dropLast_concat, List.map_append, List.map_singleton, starts_concat, List.sum_append, List.sum_singleton, Nat.zero_add]
    by_cases h : a.2 = 0
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg h, if_pos (by omega)]
theorem done_le (v : View p) : done v ≤ (v.steps.map (·.2)).sum := by
  rcases List.eq_nil_or_concat' v.steps with e | ⟨l, a, e⟩ <;> simp [done, e]
theorem ofNat_val {n : ℕ} (h : n < 16) : (Fin.ofNat 16 n).val = n := Nat.mod_eq_of_lt h

/-! ## Chains -/
theorem chain_eq (W : Desk X.R) (v : View p) (i : Fin 16) (j : p.Party) :
    (W.setting []).chain C' v (g.secrets v.list) i j = chainAt C' g W v i j := by
  refine Prod.ext rfl (Prod.ext rfl (List.map_congr_left fun n hn => ?_))
  have : n < 16 := (List.mem_range.1 hn).trans i.2
  simp only [seedOf, ofNat_val this, Bool.false_eq_true, if_false]
theorem chainAt_more (W : Desk X.R) (v : View p) (toss x) (h : ℕ) (j : p.Party) : chainAt C' g W (more v toss x) h j =
    ((chainAt C' g W v h j).1, (chainAt C' g W v h j).2.1 ++ (if done v < (v.steps.map (·.2)).sum ∧ j ∈ keepers v.list.signers then
      [((W.setting []).kit v (done v)).guardKey C' ((g.secrets v.list).2 (.ofNat 16 (done v))) j] else []), (chainAt C' g W v h j).2.2) := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  simp only [chainAt, Setting.chain, List.dropLast_concat, starts_steps v]
  by_cases k : j ∈ keepers v.list.signers
  · simp only [k, if_true, and_true, List.map_append]
    split <;> rfl
  · simp only [k, if_false, and_false, List.append_nil]

/-! ## The record -/
section
variable (w : X.Walk) (toss : Toss) (D : List Fp) (n : ℕ) (new : List Chal) (m : p.Party → (Terms X.R × (Fin 16 → Vec 5 Fq)) × Tags)
/-- The entries that are due in a message. -/
def due (j : p.Party) : Terms X.R := (Label.step (more w.view toss (D, n))).gather j fun _ => (m j).1.1
/-- Their sums. -/
def total : Terms X.R := ∑ j ∈ w.view.list.signers, due w toss D n m j
/-- The record after the answers. -/
def after : X.Walk := let v := more w.view toss (D, n); let t := due w toss D n m; let all := total w toss D n m
  { w with
    view := v, chals := w.chals ++ new, opens := fun j => w.opens j + spread (.step v) ((t j).1, (t j).2.1, (t j).2.2.1, 0)
    chain := fun j => (if sent v = 0 then all.1 j else (w.chain j).1,
      if sent v < done v ∧ j ∈ keepers w.view.list.signers then (w.chain j).2.1 ++ [all.2.2.1 j] else (w.chain j).2.1, (w.chain j).2.2) }
/-- The reply of the next request. -/
def reply : List Fp := (List.range' w.chals.length n).map fun i => (total w toss D n m).2.1 (.ofNat 16 i)
end
/-- The part of a request after the test on the chains. -/
def tail (k : Public) (e : Name → Vec 5 Fq) (toss : Toss) (plan : List ℕ) (D : List Fp) (m : p.Party → (Terms X.R × (Fin 16 → Vec 5 Fq)) × Tags)
    (w : X.Walk) (fit : Finset p.Party) : X.Work' (Ending p) :=
  if fit = w.view.list.signers then do
    match ← release' k e m (List.range' (sent w.view) (done w.view - sent w.view)) w with
    | .inl w => rounds' k e toss plan D w
    | .inr e => pure e
  else do works (dispute w); works (raise { named := w.view.list.signers \ fit }); pure .stalled
theorem rounds'_cons (k : Public) (e : Name → Vec 5 Fq) (toss : Toss) (n : ℕ) (plan : List ℕ) (D : List Fp) (w : X.Walk) :
    rounds' k e toss (n :: plan) D w = (do
      let picks ← works (does ((List.range' w.chals.length n).mapM fun i =>
        (fun r => (i, firstAdmitted fun j => (r.2 j).2)) <$> candidates k w.view.list toss i))
      match picks.find? (·.2.isNone) with
      | some y => do works (dispute w); pure (.unpicked w.height y.1)
      | none => do
        let m ← works (round w.view.list.signers (.step w.view.list.coin toss D n))
        let w' := after w toss D n (picks.filterMap (·.2)) m
        if sent w'.view < done w'.view then
          works (does (met w'.view (.ofNat 16 (sent w'.view)) (fun j => .chain (w'.chain j)) fun j => (m j).2.1)) >>= tail k e toss plan (reply w toss D n m) m w'
        else pure w.view.list.signers >>= tail k e toss plan (reply w toss D n m) m w') := by
  rw [rounds']; rfl

end RobustTables.Sound.Rounds
