import LargeTables.Witness.Controls.SignerFreed
import LargeTables.Statement.Claims
import MoulinTables.Witness.Steady

/-! # Control: one use fails without the overlap -/
noncomputable section
namespace LargeTables.Witness.Controls
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Position KeyTest Row)
open MoulinTables.Witness (Steady steady_met)
open MoulinCores (Chal)
variable {p : Profile} {α β : Type} {H : Bytes → Out} {key : Key} {m m' : Bytes} {c c' : Chal}

theorem tested_grows (u : Used) (x : Ask p) (r : x.Reply) : u.tested ⊆ (u.note x r).tested := by
  cases x <;> first | exact Set.Subset.rfl | exact Set.subset_insert _ _
/-- Code that obeys goes on obeying after each end of its first part. -/
theorem obeys_after {q : Code p α} {f : α → Code p β} {u : Used} (h : Obeys (q >>= f) u) (V : Vault p) :
    ∀ r ∈ (lawWith (beside H key) q V).support, ∃ u' : Used, u.tested ⊆ u'.tested ∧ Obeys (f r.1) u' := by
  induction q generalizing u V with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact ⟨u, Set.Subset.rfl, h⟩
  | draw l k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (h b) V r hr
  | ask x k ih =>
    intro r hr
    obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    cases x with
    | inl x => exact ih _ (h y.1) _ r hr
    | inr x => exact let ⟨u', a, b⟩ := ih _ (h.2 y.1) _ r hr; ⟨u', (tested_grows u x y.1).trans a, b⟩
theorem after_append {T Q} (l l' : List (Memory p → Call p)) (a : Memory p) (B : Book p) :
    after T Q (l ++ l') a B = after T Q l a B >>= fun r => after T Q l' r.1 r.2 := by
  induction l generalizing a B with
  | nil => rfl
  | cons x l ih => simp only [List.cons_append, after_cons, ih]; exact (LawfulMonad.bind_assoc ..).symm
/-- The book lets the list n be asked for, on attempt 0. -/
def Ready (key : Key) (n : Name) (B : Book p) : Prop := B.key = some key.pub ∧ ∃ r κ y, B.records n = some r ∧ r.list.positions[r.asked]? = some ⟨0, 0, κ⟩ ∧
  r.numbers[r.asked]? = some y ∧ r.asked < r.ready ∧ r.passed = none
theorem obeys_ask {T Q n} {l : List (Memory p → Call p)} {a : Memory p} {B : Book p} {u : Used} (hB : Ready key n B)
    (h : Obeys (after T Q ((fun _ => .ask n) :: l) a B) u) : 0 ∉ u.tested ∧ ∃ a' u' r, 0 ∈ u'.tested ∧ Obeys (after T Q l a' (soften T (B.note n r))) u' := by
  obtain ⟨hk, r, κ, y, e₁, e₂, e₃, e₄⟩ := hB
  rw [after_cons, step_act hk] at h
  simp only [Book.act, e₁, Option.elim_some, e₂, e₃, if_pos e₄] at h
  exact ⟨h.1.1, _, _, _, Set.mem_insert _ _, h.2 none⟩

attribute [local irreducible] after
attribute [local simp] made soften Book.setMarks Book.note soft fresh alone Listing.all MoulinTables.Listing.items points_sums
theorem apart_breaks (hk : KeyTest key.2) (hc : Steady H key m c) (hc' : Steady H key m' c') :
    ¬ Obeys (around ∅ 1 (script (stock₁ ++ apartLists m m') {})) {} := fun h => by
  have e : around ∅ 1 (script (stock₁ ++ apartLists m m') {}) = after (fun _ => False) 1 (stock₁ ++ apartLists m m') {} {} := by
    rw [← aroundBy_false]; unfold after; rfl
  rw [e, apartLists, ← List.append_assoc, ← List.append_assoc, after_append] at h
  have first : Ends H key (fun (o : Memory (few 1) × Book (few 1)) _ => Ready key 0 o.2 ∧ o.2.took 1 0 = 0 ∧
      ∀ y ∈ [Item.coin 1, .attempt 0, .kit 1], o.2.mark 1 y = some .free) (after (fun _ => False) 1 (stock₁ ++ (apartLists m m').take 11 ++ serve 0 m 0 0 0) {} {}) {} := by
    rw [← List.append_nil (serve 0 m 0 0 0)]
    simp only [stock₁, apartLists, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero]
    refine on_key hk (on_nonce (by simp) fun _ => on_kit (by simp) fun _ => on_kit (by simp) fun V => ?_)
    refine on_coin (by simp) fun V₁ a₁ => on_coin (by simp) fun V₂ a₂ => on_commit (by simp) ?_
    refine on_hold (by simp) (on_hold (by simp) (on_take (by simp) (on_take (by simp) ?_)))
    refine on_hold (by simp) (on_hold (by simp) (on_hold (by simp) (on_hold (by simp) ?_)))
    simp only [soften_false]
    refine on_serve hc (by simp) fun V₃ B₃ m₃ s₃ h₃ o₃ _ => ?_
    obtain ⟨r, e, r₁, r₂, r₃, r₄, r₅⟩ := h₃.record
    rw [after_nil]
    exact ends_pure ⟨⟨by simp [h₃.key], r, 0, _, by simp [e], by simp [r₁, r₄], by rw [r₂, r₄]; rfl, by simp [r₃, r₄], r₅⟩, by simp [h₃.took],
      by simp [h₃.others 1 _ (by decide)]⟩
  obtain ⟨r, hr, ready, took, marks⟩ := first.reaches
  obtain ⟨u, -, h⟩ := obeys_after h {} r hr
  obtain ⟨-, a, u, ρ, tested, h⟩ := obeys_ask ready h
  rw [after_append] at h
  have second : Ends H key (fun (o : Memory (few 1) × Book (few 1)) _ => Ready key 1 o.2)
      (after (fun _ => False) 1 (serve 1 m' 1 0 1) a (soften (fun _ => False) (r.1.2.note 0 ρ))) r.2 := by
    rw [← List.append_nil (serve 1 m' 1 0 1)]
    refine on_serve hc' (by simp [ready.1, took, marks]) fun V₄ B₄ m₄ s₄ h₄ o₄ _ => ?_
    obtain ⟨r', e', r₁, r₂, r₃, r₄, r₅⟩ := h₄.record
    rw [after_nil]
    exact ends_pure ⟨by simp [h₄.key, ready.1], r', 1, _, by simp [e'], by simp [r₁, r₄], by rw [r₂, r₄]; rfl, by simp [r₃, r₄], r₅⟩
  obtain ⟨r', hr', ready'⟩ := second.reaches
  obtain ⟨u', grow, h⟩ := obeys_after h r.2 r' hr'
  exact (obeys_ask ready' h).1 (grow tested)

/-- **Control.** The claim OneUse is false if the bound on two signer sets is dropped. -/
theorem oneUse_needs_overlap : ¬ ∀ (p : Profile) (C : Finset p.Party) (Q : ℕ) (α : Type) (A : Adversary p α),
    OkButOverlap p → #C ≤ p.f → Obeys (around C Q A) {} := fun h =>
  let ⟨_, _, _, _, _, _, _, hk, _, _, _, hc, hc', _⟩ := steady_met
  apart_breaks hk hc hc' (h _ _ _ _ _ ⟨_, few_ok (by norm_num)⟩ (by simp))
/-- **Witness.** The premises of the controls on marks are met by a stock key, with challenges c and -c whose releases differ by a value that is not zero. -/
theorem marks_met : ∃ (H : Bytes → Out) (key : Key) (m m' : Bytes) (c c' : Chal), key.2 ∈ Stock.key.support ∧ KeyTest key.2 ∧ Steady H key m c ∧
    Steady H key m' c' ∧ modq (scale c key.2.1) - modq (scale c' key.2.1) ≠ 0 :=
  let ⟨H, key, m, m', _, c, a, b, _, _, _, d, e, _, f⟩ := steady_met; ⟨H, key, m, m', c, -c, a, b, d, e, f⟩

end LargeTables.Witness.Controls
