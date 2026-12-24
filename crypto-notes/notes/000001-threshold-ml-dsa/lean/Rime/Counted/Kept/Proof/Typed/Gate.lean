import Rime.Counted.Kept.Proof.Typed.Lay
import Rime.Counted.Proof.Answers.TypedRun
open Cost Rime.Counted.Answers
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 4000
set_option maxRecDepth 4000
namespace Rime.Counted.Kept.Typed
open Classical Cost.Val Rime.Counted Rime.Counted.Answers Cost.Flat
variable {P : Rw} {av σ : ℕ → ℕ} {tv : ℕ → ℕ → ℕ} {a b : Answers.X} {s n : ℕ}

theorem gates_eq (P : Rw) : (shapes P).map gateOf = lengths := by
  simp only [lengths, shapes, List.map, gateOf, endOf, String.reduceEq, or_self, or_true, true_or, if_true, if_false]
theorem lengths_small : 0 ∈ lengths ∧ ∀ g ∈ lengths, g < 2 ^ 11 := by decide +kernel
theorem laid_end : ∀ (l : List Sl) a, laidOut s n a (slots P n a l) → endOf a l ≠ 0 → n = endOf a l
  | [], _, h, _ => h | .fix _ _ :: r, _, h, e => laid_end r _ h.2.2 e | .rest _ :: _, _, _, e => absurd rfl e
abbrev formX (P : Rw) (f : String × List Sl) : Answers.X := and' (headX f.1) (laidX P 64 f.2)
theorem typedX_eq (P : Rw) : typedX P = typedBy P (ors ((shapes P).map (formX P))) := rfl
theorem typedBy_congr (h : Yes av tv σ a ↔ Yes av tv σ b) : (typedBy P a).val σ av tv = (typedBy P b).val σ av tv := by
  simp only [typedBy, val_ite, ands, ors, yes_and, yes_or, h]
theorem gated_val (h : av 2 ∈ lengths → av (8 + av 2) ≠ 0) : (gatedX P).val σ av tv = (typedX P).val σ av tv := by
  rw [typedX_eq]; refine typedBy_congr ?_
  simp only [yes_ors, List.mem_map, exists_exists_and_eq_and]
  refine exists_congr fun f => and_congr_right fun m => ?_
  unfold gated; split_ifs with c; · rfl
  refine yes_and.trans (and_iff_right_of_imp fun y => ?_)
  have e : gateOf f = endOf 64 f.2 := by unfold gateOf at c ⊢; split_ifs at c ⊢; exacts [absurd rfl c, rfl]
  have e' : av 2 = gateOf f := e ▸ laid_end _ _ ((yes_laid ..).1 (yes_and.1 y).2) (e ▸ c)
  exact e' ▸ h (e' ▸ gates_eq P ▸ List.mem_map_of_mem m)
theorem ors_ok {kw D} : ∀ {l : List Answers.X}, (ors l).Ok kw D ↔ ∀ e ∈ l, e.Ok kw D
  | [] => by simp [ors, X.Ok] | a :: l => by simp [ors, or', X.Ok, ors_ok (l := l)]
theorem typedBy_ok {kw D} (h : (typedBy P a).Ok kw D) : a.Ok kw D ∧ (b.Ok kw D → (typedBy P b).Ok kw D) := by
  simp only [typedBy, ands, ors, and', or', X.Ok] at h ⊢
  obtain ⟨⟨h1, ⟨h2, ⟨h3, h4, h5, h6, ⟨h7, ⟨h8, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩ := h
  exact ⟨h8, fun e => ⟨⟨h1, ⟨h2, ⟨h3, h4, h5, h6, ⟨h7, ⟨e, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩⟩
theorem gated_ok (o : P.Ok) : (gatedX P).Ok (fun _ => 0) 0 := by
  have h := typed_ok o
  rw [typedX_eq] at h
  refine (typedBy_ok h).2 (ors_ok.2 (List.forall_mem_map.2 fun f m => ?_))
  have := ors_ok.1 (typedBy_ok (b := .var 0) h).1 _ (List.mem_map_of_mem m)
  unfold gated; split_ifs; exacts [this, ⟨trivial, this, Nat.one_pos⟩]
def orsErased : List Answers.X → Answers.X | [] => .lit 0 0 | a :: l => .ite a (.lit 0 1) (orsErased l)
theorem ors_erase : ∀ l : List Answers.X, (ors l).erase = orsErased (l.map X.erase) | [] => rfl | a :: l => congrArg (X.ite a.erase _) (ors_erase l)
theorem ors_inj : ∀ {l l' : List Answers.X}, orsErased l = orsErased l' → l = l'
  | [], [], _ => rfl | a :: l, b :: l', h => by cases (X.ite.inj h).1; rw [ors_inj (X.ite.inj h).2.2]
theorem typedBy_erase {P' : Rw} {a' b' : Answers.X} (h : (typedBy P a).erase = (typedBy P' a').erase) :
    a.erase = a'.erase ∧ (b.erase = b'.erase → (typedBy P b).erase = (typedBy P' b').erase) := by
  simp only [typedBy, ands, ors, and', or', X.erase, X.ite.injEq, true_and, and_true] at h ⊢
  exact ⟨h.1, fun e => ⟨e, h.2⟩⟩
theorem gates_erase (P : Rw) : (ors ((shapes P).map fun f => gated (gateOf f) (formX P f))).erase = orsErased (List.zipWith gated lengths (((shapes P).map (formX P)).map X.erase)) := by
  rw [ors_erase, ← gates_eq P, List.map_map, List.map_map, List.zipWith_map, List.zipWith_self]
  exact congrArg orsErased (List.map_congr_left fun f _ => by simp only [Function.comp, gated]; split_ifs <;> rfl)
theorem gated_erase (P : Rw) : (gatedX P).erase = (gatedX ⟨0, 0, 0, 0, 0, 0, 0, 0⟩).erase := by
  have h := typed_erase P
  rw [typedX_eq, typedX_eq] at h
  refine (typedBy_erase h).2 ?_
  have := (typedBy_erase (b := .var 0) (b' := .var 0) h).1
  rw [ors_erase, ors_erase] at this
  rw [gates_erase, gates_erase, ors_inj this]
def gateW (l : ℕ) : Wd := ⟨fun i => if i < 8 then winds.aw i else if i - 8 = l then (1, 1) else 0, 29, fun _ => 0, fun _ => 1⟩
theorem erased_counts : ∀ l ∈ lengths, let e := (gatedX ⟨0, 0, 0, 0, 0, 0, 0, 0⟩).erase
    e.w (gateW l) 0 = 1 ∧ e.s (gateW l) 0 = 1 ∧ e.slim (gateW l) 0 = true ∧ e.u (gateW l) 0 0 ≤ 27130 ∧ e.r (gateW l) 0 = 0 := by decide +kernel
theorem gated_counts (P : Rw) {l : ℕ} (h : l ∈ lengths) : let e := gatedX P
    e.w (gateW l) 0 = 1 ∧ e.s (gateW l) 0 = 1 ∧ e.slim (gateW l) 0 = true ∧ e.u (gateW l) 0 0 ≤ 27130 ∧ e.r (gateW l) 0 = 0 := by
  obtain ⟨a, b, c, d, e, -⟩ := (gatedX P).erased (K := gateW l) (Γ := 0) (D := 0)
  dsimp only; rw [← a, ← b, ← c, ← d, ← e, gated_erase]; exact erased_counts l h

def gateAt (l : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ := if i < 8 then f i else if i - 8 ∈ lengths ∧ l = i - 8 then 1 else 0
theorem gate_reads {E : Library} {f : ℕ → ℕ} {v : Val} {l : ℕ} (hl : l < 2 ^ 11) (H : Reads E windCx winds (fun _ => 0) f (fun _ _ => 0) v) :
    Reads E gateCx ⟨fun i => if i < 8 then winds.aw i else (1, 1), 42, fun _ => 0, fun _ => 1⟩ (fun _ => 0) (gateAt l f) (fun _ _ => 0) (pair (num l) v) := by
  refine ⟨fun i => ?_, fun t u _ => ⟨.lit 0, le_rfl⟩⟩
  have := Nat.size_le.2 hl
  unfold gateCx gateAt; dsimp only
  by_cases c : i < 8
  · simp only [if_pos c]; exact ⟨(to_snd.comp (H.atom i).1).le (by decide), (H.atom i).2⟩
  · by_cases d : i - 8 ∈ lengths <;> simp only [if_neg c, d, if_true, if_false, true_and, false_and]
    · have := Nat.size_le.2 (lengths_small.2 _ d)
      exact ⟨(to_fst.eq (.lit _)).le (by omega), by split_ifs <;> decide⟩
    · exact ⟨(To.lit 0).le (by decide), by decide⟩
theorem gate_lays {L : Circuit.Lent} {a g l : ℕ} (hl : l < 2 ^ 11) : Lays L a g gateCx (gateW (if l ∈ lengths then l else 0)) (fun _ => 0) (Nd (Answers.Is l) Wind) := by
  have W := wind_lays (L := L) (a := a) (g := g)
  refine ⟨fun i => ?_, ⟨(gp_snd.then W.reg.1).gp fun _ => (by decide : 15 ≤ 29), (by decide : 1 < 2 ^ 30)⟩, fun t => (gp_num.into fun _ e => e ▸ num_zero).gp fun _ => Nat.le_add_right ..⟩
  have := Nat.size_le.2 hl
  unfold gateCx gateW; dsimp only
  by_cases c : i < 8
  · simp only [if_pos c]; exact (gp_snd.then (W.atom i)).gp fun _ => (by decide : 15 ≤ 29)
  · by_cases d : i - 8 ∈ lengths <;> simp only [if_neg c, d, if_true, if_false]
    · have := Nat.size_le.2 (lengths_small.2 _ d)
      refine ((on_known gp_fst gp_num (k := if l = i - 8 then 1 else 0) (n := 24) (by simp only [Op.run, num.injEq]) (by simp only [Op.run, Val.size]; omega)).into fun _ e => ?_).gp fun _ => le_rfl
      by_cases u : l = i - 8
      · rw [if_pos u] at e; rw [if_pos (show l ∈ lengths from u ▸ d), if_pos u.symm]; exact is_num (k := 1) le_rfl e
      · rw [if_neg u] at e; exact e ▸ num_zero
    · exact (gp_num.into fun _ e => e ▸ num_zero).gp fun _ => (by decide : 1 ≤ 29)
theorem gated_text : (gatedX ⟨0, 0, 0, 0, 0, 0, 0, 0⟩).erase.text 16 0 ≤ 25240 := by decide +kernel
theorem gated_size (o : P.Ok) : ((gatedX P).code gateCx 0).size ≤ 25240 :=
  ((gatedX P).size_le (C := gateCx) (z := 16) (fun i => ⟨by
    unfold gateCx windCx; dsimp only
    split_ifs with c d e f <;> simp only [Code.size, down_size, Nat.size_zero] <;> first | omega | (have := Nat.size_le.2 (lengths_small.2 _ f); omega), show 1 ≤ 16 by decide⟩) (gated_ok o)).trans
    (((X.text_erase _).symm.trans (congrArg (X.text 16 0) (gated_erase P))).trans_le gated_text)
end Rime.Counted.Kept.Typed
