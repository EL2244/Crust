import MoulinCores.Proof.Reader.Invariant

/-! # Small facts on requests, crews and the updates of the book -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {C : Finset p.Party} {B : Book p} {s : Seen p}

theorem Book.At.unique {n r r'} (h : B.At n r) (h' : B.At n r') : r = r' := Option.some.inj (h.symm.trans h')
theorem Book.At.under {n r} (h : B.At n r) : B.Under n r.crew := by simp [Book.Under, show B.requests[n]? = some r from h]
theorem Book.Under.unique {n c c'} (h : B.Under n c) (h' : B.Under n c') : c = c' := Option.some.inj (h.symm.trans h')
@[simp] theorem Request.blockAt_snd (r : Request p) (n i b) : (r.blockAt n i b).2 = b := rfl
@[simp] theorem Item.batch_block (b : Block p) : (Item.block b).batch = b.1.1 := rfl
@[simp] theorem Item.batch_nonce (n : Name) : (Item.nonce n : Item p).batch = n.1 := rfl
@[simp] theorem Item.batch_kit (n : Name) : (Item.kit n : Item p).batch = n.1 := rfl
theorem Request.New.batch {r : Request p} {n y} (h : r.New n y) : y.batch = n := by
  obtain ⟨i, -, h⟩ := h
  split at h
  · obtain ⟨b, -, rfl⟩ := h; rfl
  · subst h; rfl
  · subst h; rfl
/-- A block of an attempt is new or carried. -/
theorem Request.block_cases {r : Request p} {n i} (ht : r.program = .attempts) (hi : i < r.size) (b) :
    (r.blockAt n i b = ((n, i), b) ∧ r.New n (.block (r.blockAt n i b))) ∨ r.Carries (.block (r.blockAt n i b)) := by
  cases e : r.carried i b with
  | none => exact .inl ⟨by simp [Request.blockAt, e], i, hi, by simp only [ht]; exact ⟨b, e, by simp [Request.blockAt, e]⟩⟩
  | some a => exact .inr ⟨ht, i, hi, .inr ⟨b, a, e, by simp [Request.blockAt, e]⟩⟩
theorem Request.carries_nonce {r : Request p} {i} (ht : r.program = .attempts) (hi : i < r.size) : r.Carries (.nonce (r.nonce i)) :=
  ⟨ht, i, hi, .inl rfl⟩

namespace Reader
theorem exists_honest_opener (ok : p.Ok) (hC : #C ≤ p.f) (c b) : ∃ l, l ∈ p.openers c b \ C := by
  have := (ok.openers c b).2
  have h := le_card_sdiff C (p.openers c b)
  exact card_pos.1 (by omega)
theorem opener_honest (ok : p.Ok) {r : Request p} {b l} (h : l ∈ p.openers r.crew b \ C) : l ∈ r.honest C :=
  mem_sdiff.2 ⟨(ok.openers _ b).1 (mem_sdiff.1 h).1, (mem_sdiff.1 h).2⟩
theorem sure_le_honest (ok : p.Ok) (hC : #C ≤ p.f) (r : Request p) : p.sure ≤ #(r.honest C) ∧ #(r.honest C) ≤ 256 := by
  have h := le_card_sdiff C (p.signers r.crew)
  have h' : #(r.honest C) ≤ #(p.signers r.crew) := card_le_card sdiff_subset
  obtain ⟨a, b, c⟩ := ok.sizes
  have := c r.crew
  unfold Profile.sure Request.honest at *
  omega
theorem exists_honest (ok : p.Ok) (hC : #C ≤ p.f) (r : Request p) : ∃ l, l ∈ r.honest C :=
  card_pos.1 (lt_of_lt_of_le (by unfold Profile.sure; omega) (sure_le_honest ok hC r).1)
end Reader

namespace Book.Sound
variable (h : B.Sound C)
include h
theorem honest {l n r} (hn : B.At n r) (hs : B.status l n ≠ .idle) : l ∈ r.honest C := by
  obtain ⟨r', e, hl, -⟩ := h.joined l n hs; rwa [hn.unique e]
theorem carried {l n r y} (hn : B.At n r) (hs : B.status l n ≠ .idle) (hy : r.Carries y) :
    B.status l y.batch = .passed ∧ y ∈ B.made ∧ B.Stays y r.crew := by
  obtain ⟨r', e, -, hl⟩ := h.joined l n hs; rw [← hn.unique e] at hl; exact hl y hy
/-- A block keeps the crew of its batch. -/
theorem block_under {l a r} (ha : B.Tries a r) (hs : B.status l a.1 ≠ .idle) (b) : B.Under (r.blockAt a.1 a.2 b).1.1 r.crew := by
  rcases Request.block_cases (n := a.1) ha.2.1 ha.2.2 b with ⟨e, -⟩ | e
  · rw [e]; exact ha.1.under
  · obtain ⟨r', x, -, z⟩ := (h.carried ha.1 hs e).2.2
    exact z _ rfl ▸ x.under
theorem block_crew {l l' a a' r r' b} (ha : B.Tries a r) (hs : B.status l a.1 ≠ .idle) (ha' : B.Tries a' r') (hs' : B.status l' a'.1 ≠ .idle)
    (e : r'.blockAt a'.1 a'.2 b = r.blockAt a.1 a.2 b) : r'.crew = r.crew :=
  (h.block_under ha' hs' b).unique (e ▸ h.block_under ha hs b)
theorem opens_passed {a s j} (ho : B.opens a s j ≠ none) : B.status j a.1 = .passed := by
  obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.1 ho
  exact h.tops a j (by rw [(h.opens a s j v e).2.1]; simp)
theorem releases_passed {a j} (ho : B.releases a j ≠ none) : B.status j a.1 = .passed := by
  obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.1 ho
  exact h.tops a j (by rw [(h.releases a j v e).1.1]; simp)
end Book.Sound

@[simp] theorem View.cut_msg (s) (v : View) : (v.cut p s).msg = v.msg := rfl
@[simp] theorem View.cut_chal (s) (v : View) : (v.cut p s).chal = v.chal := rfl
theorem View.cut_kit (v : View) : (v.cut p p.last).kit = v.kit := if_pos rfl

/-! ## The updates, place by place -/
namespace Book
variable (B) (j : p.Party)
@[simp] theorem mark_held (P h l y) : (B.mark j P h).held l y = if l = j ∧ P y then some h else B.held l y := by
  by_cases e : l = j <;> simp [mark, e]
@[simp] theorem setStatus_status (n t l m) : (B.setStatus j n t).status l m = if l = j ∧ m = n then t else B.status l m := by
  by_cases e : l = j <;> simp [setStatus, e, update_apply]
@[simp] theorem setPhase_phase (a t l a') : (B.setPhase j a t).phase l a' = if l = j ∧ a' = a then t else B.phase l a' := by
  by_cases e : l = j <;> simp [setPhase, e, update_apply]
theorem close_held (a l y) : (B.close j a).held l y = if l = j ∧ B.held j y = some (.bound a) then some .free else B.held l y := by
  show (B.mark j (B.held j · = some (.bound a)) .free).held l y = _
  rw [mark_held]; congr
theorem close_phase (a l a') : (B.close j a).phase l a' = if l = j ∧ a' = a then none else B.phase l a' :=
  (B.mark j _ _).setPhase_phase j _ _ l a'
end Book

end MoulinCores
