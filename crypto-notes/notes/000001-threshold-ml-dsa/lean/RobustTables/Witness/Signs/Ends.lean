import RobustTables.Witness.Signs.Turns
import RobustTables.Witness.Signs.Made
import RobustTables.Witness.Signs.Zero

/-! # A sound end after three steps

The first batch ends with the cheaters late. The holders that are left prepare a batch and serve a list, which is signed unless its first position is refused. -/
noncomputable section
namespace RobustTables.Witness.Signs
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm Silent Rows
open MoulinCores (Chal bits)
variable {p : Profile} {d : MoulinTables.Chains} {X : Firm p} {C : Finset p.Party} {key : Key}

variable (X C) in
/-- The first batch after batch `b` that all holders outside `C` prepare. -/
def second (b : Name) : Name := sInf {n | n ∉ [b] ∧ X.crew n = univ \ C}
/-- The books hold one event, which made all of `C` late, and one list, which holders outside `C` have signed with a valid signature. -/
def Signed (C : Finset p.Party) (H : Bytes → Out) (key : Key) (B : Books p) : Prop := B.events = 1 ∧ B.named = ∅ ∧ B.late = C ∧
  ∃ l e i n σ, B.lists = [(l, e, .signed i n σ)] ∧ Disjoint l.signers C ∧ MoulinCores.Valid H key.pub.pk l.msg σ
/-- Distinct items that all active parties have prepared all serve. -/
theorem serving_all {B : Books p} {g} {l : List Name} (nd : l.Nodup) (h : ∀ n ∈ l, B.active ⊆ X.makers (g n)) : serving X B g l = l := by
  rw [serving, List.filter_eq_self.2 fun n hn => decide_eq_true (h n hn), nd.dedup]

/-- At a sound end the list is signed, or the first attempt of the second batch was audited, or the verdict on its first attempt and kit is a refusal. -/
theorem sound_three (hC : CleanForms) (h : Met p d X) {C' : Finset p.Party} (fine : X.Fine C C' (bits 256)) (hr : 11 ≤ X.digits) (hT : p.T₂ ≤ 25) (hA : key.1.2 = 0)
    (hs : key.2 = 0) {Q k : ℕ} (hQ : 72 ≤ Q) (k1 : 1 ≤ k) (k5 : k ≤ 5) {msg : Books p → Bytes} {H : Bytes → Out} {c : Chal} (adm : Admitted c)
    (hc : ∀ B, sampleInBall (H (MoulinCores.commitment H key.pub.pk (msg B) 0)) = c) {σ : Type} {B : Books p} {N : X.Net σ} {s : X.State} {m} {b₀ : Name}
    (sound : Sound C (rule X k msg) H key B N s m) (three : Three X Q (rule X k msg) C b₀ B) (calm : ∀ y ∈ B.given, Calm X C' key s.2.2 y.attempt (m y.attempt)) :
    let b := second X C b₀; Signed C H key B ∨ Audited b (36 * b) B ∨ b ∈ B.batches.map (·.1) ∧ ∃ w, ¬ s.2.2.Passes key ⟨36 * b, w, 128 * b⟩ c := by
  intro b
  obtain ⟨e, named, late, B₂, t₁, t₂⟩ := three
  have small : #C ≤ p.f := (card_le_card fine.sub).trans fine.card.le
  have first := (sound.batches.1 b₀ e (t₂.keeps (t₁.keeps List.mem_cons_self))).2
  obtain rfl : e = ⟨∅, C⟩ := by
    obtain ⟨x, y⟩ := e
    obtain rfl : x = ∅ := named
    rw [(show y ⊆ C from fun j hj => (mem_inter.1 (first (mem_union_right _ hj))).2).antisymm late]
  generalize e₁ : ({} : Books p).afterBatch X b₀ (.error ⟨∅, C⟩) = B₁ at t₁
  have ⟨n₁, l₁, v₁, a₁, κ₁, c₁, b₁, s₁, y₁⟩ : B₁.named = ∅ ∧ B₁.late = C ∧ B₁.events = 1 ∧ B₁.attempts = [] ∧ B₁.kits = [] ∧ B₁.coins = [] ∧
      B₁.batches = [(b₀, .inl ⟨∅, C⟩)] ∧ B₁.lists = [] ∧ B₁.tries = 36 := by subst e₁; simp [Books.afterBatch, Books.suffer, h.laid.attempts]
  have active : B₁.active = univ \ C := by rw [Books.active, n₁, l₁, empty_union]
  have many : p.T ≤ #B₁.active := enough_active h.ok small (by rw [n₁, l₁, empty_union])
  have fresh₁ : fresh X B₁ = b := by rw [fresh, active, b₁]; rfl
  have crew : X.crew b = univ \ C := by rw [← fresh₁, (fresh_mem h.laid many).2, active]
  have next₁ : rule X k msg B₁ = .batch b 1 := by rw [rule, if_neg fun e => e.2.2 (by rw [c₁]; rfl), fresh₁]
  obtain ⟨r, rfl, gives⟩ := t₁.batch b 1 next₁ (next₁ ▸ rule_admitted h.laid k1 k5 msg B₁ many fun _ => by omega)
  rcases r with e | x
  · obtain ⟨⟨j, hj⟩, sub⟩ := sound.batches.1 b e (t₂.keeps List.mem_cons_self)
    have := sub hj
    rw [crew] at this; simp at this
  obtain ⟨K, sub, one, xs⟩ := gives x rfl
  have nd : (x.map (·.attempt)).Nodup := xs ▸ (h.laid.apart b).1.filter _
  have own : ∀ y ∈ x, y.attempt ∈ X.attempts b := fun y hy => (List.mem_filter.1 (xs ▸ List.mem_map_of_mem hy)).1
  have len : x.length = 35 := by
    rw [← List.length_map (·.attempt), ← List.toFinset_card_of_nodup nd, xs, List.toFinset_filter, show ({a ∈ _ | decide (a ∉ K) = true} : Finset ℕ) =
      (X.attempts b).toFinset \ K by ext; simp, card_sdiff_of_subset sub, (h.laid.apart b).2, one]
  have next₂ := rule_lists (k := k) h.laid h.ok k5 msg (B := B₁) (b := b) (x := x) (by rw [active, crew]) nd own (by omega)
  dsimp only at next₂
  generalize e₂ : B₁.afterBatch X b (.ok x) = B₂ at t₂ next₂
  have ⟨n₂, l₂, v₂, a₂, κ₂, b₂, s₂⟩ : B₂.named = ∅ ∧ B₂.late = C ∧ B₂.events = 1 ∧ B₂.attempts = x ∧ B₂.kits = List.range' (128 * b) 128 ∧
      B₂.batches = [(b, .inr x), (b₀, .inl ⟨∅, C⟩)] ∧ B₂.lists = [] := by
    subst e₂; simp [Books.afterBatch, *, h.laid.items, List.filterMap_append, List.filterMap_map]
  have active₂ : B₂.active = univ \ C := by rw [Books.active, n₂, l₂, empty_union]
  have enough : Enough X B₂ k := by_contra fun n => by rw [rule, if_neg n] at next₂; cases next₂
  obtain ⟨r, rfl⟩ := t₂.list _ _ next₂ (oldest_admitted k1 k5 (by rw [active₂, ← active]; exact many) enough _)
  generalize e₃ : oldest X B₂ k (msg B₂) = l at sound calm
  have ⟨lists, batches⟩ : (B₂.afterList l r).lists = [(l, B₂.sum, r)] ∧ (B₂.afterList l r).batches = B₂.batches := by
    cases r <;> exact ⟨congrArg _ s₂, rfl⟩
  have apart : Disjoint l.signers C := by
    rw [← e₃]; exact Disjoint.mono_left ((filter_subset _ _).trans active₂.subset) sdiff_disjoint
  have given : (B₂.afterList l r).given = x := by simp [Books.given, batches, b₂]
  have text : l.msg = msg B₂ := by rw [← e₃]; rfl
  -- each position is calm
  have calm' {i : ℕ} {y : Position} (hy : l.positions[i]? = some y) : Small key s.2.2 y (B₂.sum y.attempt) := by
    have mem := sound.listed _ (by rw [lists]; exact List.mem_cons_self) y (List.mem_of_getElem? hy)
    refine small_of_calm hC h.ok fine.card hr hT hA (calm _ mem) (sound.clean _ mem fun j hj => ?_)
    have := members_sub h.ok (own _ (given ▸ mem)) (mem_inter.1 hj).1
    rw [crew] at this
    exact ((mem_sdiff.1 this).2 (mem_inter.1 hj).2).elim
  have chal {i : ℕ} {y : Position} (hy : l.positions[i]? = some y) (z j) : chalAt H key l y z j = c := by rw [(calm' hy).chal hA, text, hc]
  have ends := sound.lists _ (by rw [lists]; exact List.mem_cons_self)
  cases r with
  | signed i n σ => exact .inl ⟨v₂, n₂, l₂, _, _, i, n, σ, lists, apart, ends.1⟩
  | missed i n =>
    obtain ⟨_, ⟨-, y, z, j, pick, -, rfl⟩, bad⟩ := ends
    exact (bad ((calm' pick.1).valid hA hs z j)).elim
  | unpicked n i =>
    obtain ⟨-, -, y, hy, z, -, none⟩ := ends
    rw [Honest.firstRank_zero (by rw [chal hy]; exact adm)] at none; cases none
  | stalled => exact ends.elim
  | event e made =>
    obtain ⟨⟨j, hj⟩, sub, -⟩ := ends
    exact (disjoint_left.1 apart (mem_inter.1 (sub hj)).1 (mem_inter.1 (sub hj)).2).elim
  | refused =>
    by_cases audited : 36 * b ∈ K
    · exact .inr (.inl ⟨x, by rw [batches, b₂]; exact List.mem_cons_self, fun m => by
        have := (List.mem_filter.1 (xs ▸ m)).2
        exact of_decide_eq_true this audited⟩)
    have made {y : Item} (hy : y ∈ X.items b) : B₂.active ⊆ X.makers y := by rw [makers, ((h.ok.items b).2 y).1 hy, active₂, crew]
    have head : l.positions[0]? = some ⟨36 * b, commitment B₂ (36 * b), 128 * b⟩ := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' k1
      rw [← e₃, oldest, a₂, κ₂, serving_all nd fun n hn => made (by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hn; simpa [h.laid.items, h.laid.attempts] using own y hy),
        serving_all (List.nodup_range' (step := 1)) fun n hn => made (by simpa [h.laid.items] using hn), xs, h.laid.attempts, List.range'_succ (n := 35),
        List.filter_cons_of_pos (by simpa using audited), List.range'_succ (n := 127)]
      rfl
    obtain ⟨y, z, j, pick, no⟩ := ends 0 (List.getElem?_eq_some_iff.1 head).1
    rw [chal pick.1] at no
    obtain rfl := Option.some.inj (head.symm.trans pick.1)
    exact .inr (.inr ⟨by rw [batches, b₂]; exact List.mem_cons_self, _, no⟩)

end RobustTables.Witness.Signs
