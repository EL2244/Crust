import Refine.Chain.Statement
/-! # The bytes of a list determine what it holds -/
namespace Refine.Chain
open Aeneas Aeneas.Std Aeneas.Std.WP Classical chain_core
open _root_.Consensus (Suite Header Term Member Cert Subject Proposal Setting Log Call Reason Allowed Accepted Link ascii
  be faults quorum digest message Passes Evidence Conflict Follows IsLast epochOf)

namespace Coding

/-- The number whose bit b says whether P b holds, for b below w. -/
noncomputable def word (w : ℕ) (P : ℕ → Prop) : ℕ := ∑ b ∈ Finset.range w, if P b then 2 ^ b else 0

theorem word_succ (w : ℕ) (P : ℕ → Prop) : word (w + 1) P = word w P + if P w then 2 ^ w else 0 := by
  unfold word; rw [Finset.sum_range_succ]

theorem word_lt (w : ℕ) (P : ℕ → Prop) : word w P < 2 ^ w := by
  induction w with
  | zero => simp [word]
  | succ w ih => rw [word_succ, pow_succ]; split <;> omega

theorem word_inj (w : ℕ) {P P' : ℕ → Prop} (h : word w P = word w P') : ∀ b < w, (P b ↔ P' b) := by
  induction w with
  | zero => intro b hb; omega
  | succ w ih =>
    have h1 := word_lt w P
    have h2 := word_lt w P'
    rw [word_succ, word_succ] at h
    have top : (P w ↔ P' w) ∧ word w P = word w P' := by
      by_cases a : P w <;> by_cases a' : P' w <;> simp only [a, a', if_true, if_false] at h ⊢
      · exact ⟨trivial, by omega⟩
      · omega
      · omega
      · exact ⟨trivial, by omega⟩
    intro b hb
    rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | rfl
    · exact ih top.2 b hb
    · exact top.1

/-- A bitmap shows which members below n are present. -/
theorem bitmap_mem {n : ℕ} {who who' : List ℕ} (h : bitmap n who = bitmap n who') {i : ℕ} (hi : i < n) :
    i ∈ who ↔ i ∈ who' := by
  have hk : i / 8 < (n + 7) / 8 := by omega
  have e := congrFun (List.ofFn_inj.1 h) ⟨i / 8, hk⟩
  have e' : word 8 (fun b => 8 * (i / 8) + b ∈ who) = word 8 (fun b => 8 * (i / 8) + b ∈ who') := by
    have v := congrArg Fin.val e
    have l1 := word_lt 8 (fun b => 8 * (i / 8) + b ∈ who)
    have l2 := word_lt 8 (fun b => 8 * (i / 8) + b ∈ who')
    have c : ∀ l : List ℕ, (∑ b ∈ Finset.range 8, if 8 * (i / 8) + b ∈ l then 2 ^ b else 0) =
        word 8 (fun b => 8 * (i / 8) + b ∈ l) := fun l =>
      Finset.sum_congr rfl fun b _ => by by_cases m : 8 * (i / 8) + b ∈ l <;> simp only [m, if_true, if_false]
    simp only [Fin.val_ofNat, c] at v
    omega
  have := word_inj 8 e' (i % 8) (Nat.mod_lt _ (by decide))
  rwa [Nat.div_add_mod] at this

/-- Two strictly ascending lists with the same members are equal. -/
theorem ascending_eq : ∀ {a b : List ℕ}, a.Pairwise (· < ·) → b.Pairwise (· < ·) → (∀ i, i ∈ a ↔ i ∈ b) → a = b
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => by simpa using (h y).2 List.mem_cons_self
  | x :: _, [], _, _, h => by simpa using (h x).1 List.mem_cons_self
  | x :: a, y :: b, ha, hb, h => by
    rw [List.pairwise_cons] at ha hb
    have e : x = y := by
      rcases List.mem_cons.1 ((h x).1 List.mem_cons_self) with e | hx
      · exact e
      · rcases List.mem_cons.1 ((h y).2 List.mem_cons_self) with e | hy
        · exact e.symm
        · have := ha.1 y hy; have := hb.1 x hx; omega
    subst e
    refine congrArg _ (ascending_eq ha.2 hb.2 fun i => ⟨fun hi => ?_, fun hi => ?_⟩)
    · rcases List.mem_cons.1 ((h i).1 (List.mem_cons_of_mem _ hi)) with e | hi'
      · have := ha.1 i hi; omega
      · exact hi'
    · rcases List.mem_cons.1 ((h i).2 (List.mem_cons_of_mem _ hi)) with e | hi'
      · have := hb.1 i hi; omega
      · exact hi'

/-- Lists with the same signers and the same signatures in a row, each of one length, are equal. -/
theorem cert_eq {k : ℕ} : ∀ {c c' : Cert}, c.map (·.1) = c'.map (·.1) → (∀ x ∈ c, x.2.length = k) →
    (∀ x ∈ c', x.2.length = k) → c.flatMap (·.2) = c'.flatMap (·.2) → c = c'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | x :: c, y :: c', h, hc, hc', e => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.flatMap_cons] at e
    have s := List.append_inj e ((hc x List.mem_cons_self).trans (hc' y List.mem_cons_self).symm)
    rw [Prod.ext h.1 s.1, cert_eq h.2 (fun z hz => hc z (List.mem_cons_of_mem _ hz))
      (fun z hz => hc' z (List.mem_cons_of_mem _ hz)) s.2]

end Coding

theorem listed_unique {n count : ℕ} {l : Common.Bytes} {c c' : Cert} (h : Listed n count l c)
    (h' : Listed n count l c') : c = c' := by
  obtain ⟨-, -, ha, hx, e⟩ := h
  obtain ⟨-, -, ha', hx', e'⟩ := h'
  have e2 : encodeList n c = encodeList n c' := e.symm.trans e'
  unfold encodeList at e2
  have s := List.append_inj e2 (by simp [bitmap])
  have s1 := List.append_cancel_left s.1
  refine Coding.cert_eq (Coding.ascending_eq (List.pairwise_map.2 ha) (List.pairwise_map.2 ha') fun i => ?_)
    (fun x hm => (hx x hm).2) (fun x hm => (hx' x hm).2) s.2
  by_cases hi : i < n
  · exact Coding.bitmap_mem s1 hi
  · constructor <;> intro hm <;> obtain ⟨x, hxm, rfl⟩ := List.mem_map.1 hm
    · exact absurd (hx x hxm).1 hi
    · exact absurd (hx' x hxm).1 hi

theorem encoding : Encoding := fun _ _ _ _ _ h h' => listed_unique h h'

end Refine.Chain
