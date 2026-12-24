import Sylvanite.Proof.Impl.Tokens.Spent
import Sylvanite.Proof.Impl.Tokens.Issuer
import Sylvanite.Gen.Tokens.Engine
import Sylvanite.Gen.Tokens.Serve
import Sylvanite.Gen.Tokens.Host
/-! What the store and the issuer do at their limits, for any disk. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok
variable {D : Type} (I : spent.Disk D)

/-- A log for the expiry time is used again, however many logs are open. -/
theorem slot_reuses (s : spent.Spent) (e : U64) (h : ∃ l ∈ s.logs.val, l.expires = e) :
    spent.slot s e ⦃ o s' => o.isSome ∧ s' = s ⦄ := by
  unfold spent.slot
  step as ⟨i, h1, h2, h3⟩
  simp only [alloc.vec.Vec.deref, Slice.from_val, Slice.length] at h1 h2 h3
  obtain ⟨l, hl, rfl⟩ := h
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
  have : i.val ≤ j := by
    by_contra c
    exact h3 j hj (by omega) rfl
  rw [if_pos (by scalar_tac)]
  simp

/-- If the mark cannot be written, the token is refused and the memory does not change. -/
theorem insert_unmarked {s : spent.Spent} {d d' : D} {n e now top}
    (h : spent.latest_expired s.logs.deref now = .ok top) (ht : s.dropped.val < top.val)
    (hm : I.mark d top = .ok (false, d')) : spent.insert I s d n e now = .ok (.Err .Store, s, d') := by
  have : spent.drop_old I s d now = .ok (false, s, d') := by
    unfold spent.drop_old
    dsimp only
    rw [h, bind_tc_ok, if_pos (by scalar_tac), hm, bind_tc_ok]
    rfl
  unfold spent.insert
  rw [this, bind_tc_ok]
  rfl

/-- Nothing is appended to a log whose table is full. -/
theorem insert_full {s s₁ s₂ : spent.Spent} {d d₁ : D} {n e now} {i : Usize}
    (h : spent.drop_old I s d now = .ok (true, s₁, d₁)) (he : s₁.dropped.val < e.val)
    (hn : spent.holds s₁.logs.deref n = .ok false) (hs : spent.slot s₁ e = .ok (some i, s₂))
    (hi : i.val < s₂.logs.val.length) (hf : 2 ^ 30 ≤ s₂.logs.val[i.val].nonces.items.val.length) :
    spent.insert I s d n e now ⦃ r s' d' => r = .Err .Store ∧ s' = s₂ ∧ d' = d₁ ⦄ := by
  have mi : table.MAX_ITEMS.val = 2 ^ 30 := by simp [table.MAX_ITEMS]
  have : ¬ e ≤ s₁.dropped := by scalar_tac
  unfold spent.insert
  rw [h, bind_tc_ok]
  show WP.spec (if e ≤ s₁.dropped then _ else _) _
  rw [if_neg this]
  dsimp only
  rw [hn, bind_tc_ok, if_neg (by simp), hs, bind_tc_ok]
  show WP.spec (_ >>= _) _
  step as ⟨l, hl⟩
  rw [if_pos (by scalar_tac)]
  simp

/-- The place of a removed log becomes free. -/
theorem sweep_frees {s : spent.Spent} {d d' : D} {i : Usize} (hi : i.val < s.logs.val.length)
    (h0 : s.logs.val[i.val].expires.val ≠ 0) (h1 : s.logs.val[i.val].expires.val ≤ s.dropped.val)
    (hr : I.remove d s.logs.val[i.val].expires = .ok (true, d')) :
    spent.sweep_loop.body I s d i ⦃ r => ∃ s' d' j, r = .cont (s', d', j) ∧
      s'.logs.val[i.val]?.map (·.expires.val) = some 0 ⦄ := by
  unfold spent.sweep_loop.body
  dsimp only
  rw [if_pos (by scalar_tac)]
  step as ⟨l, hl⟩
  rw [if_pos (by scalar_tac), if_pos (by scalar_tac), hl, hr]
  simp only [bind_tc_ok, bind_assoc]
  show WP.spec (((table.new s.key >>= _) >>= _) >>= _) _
  simp only [bind_assoc]
  step with tbl_new as ⟨t, ht1, ht2⟩
  step as ⟨p, hl', hback⟩
  obtain ⟨l', back⟩ := p
  dsimp only at hback
  show WP.spec (Result.ok _ >>= _) _
  simp only [bind_tc_ok]
  show WP.spec (i + 1#usize >>= _) _
  step as ⟨j, hj⟩
  exact ⟨_, _, _, rfl, by simp [hback, hi]⟩

/-- Constants that only the callers of the crate use. -/
theorem callers_constants : message.TOKEN_LEN ⦃ n => n.val = num(digestBytes + 98) ⦄ ∧ engine.SLACK.val = 300 := by
  refine ⟨?_, by simp [engine.SLACK]⟩
  unfold message.TOKEN_LEN sylvanite_core.params.DIGEST_BYTES
  step*

theorem answer_misfit {T K St Sk E : Type} (S : sylvanite_core.scheme.Scheme T K St Sk E) (secrets p)
    (h : p.keys.val.length ≠ p.requests.val.length) :
    serve.answer S secrets p ⦃ s b => s.val = 500 ∧ b.val = [] ⦄ := by
  unfold serve.answer
  dsimp only
  rw [if_pos (by scalar_tac)]
  simp

/-- A number of answers that does not fit the plan gives 500. -/
theorem reply_misfit (p : issuer.Plan) (an : Slice issuer.Answer)
    (h : an.val.length ≠ p.requests.val.length ∨ an.val.length ≠ p.keys.val.length ∨
      p.form.val ≠ 2 ∧ an.val.length ≠ 1) :
    issuer.reply p an ⦃ s b => s.val = 500 ∧ b.val = [] ⦄ := by
  have g : kind.GENERIC.val = 2 := by simp [kind.GENERIC]
  unfold issuer.reply
  dsimp only
  split
  · simp
  split
  · simp
  rw [if_pos (by scalar_tac), if_neg (by scalar_tac)]
  simp

end Sylvanite.Impl.Tok
