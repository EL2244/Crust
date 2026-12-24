import MoulinUnaided.Proof.Adaptive.Inv
/-! # New notes after a call of the core -/
noncomputable section
namespace MoulinUnaided.Adaptive
open Common Common.Threshold Moulin Finset Classical Function
open IdealSigner (Oracle)
open _root_.Adaptive.Lead (Match left)
variable {Q : Caps} {g : Table} {l rem : List ℕ} {plan : Plans} {bad : ℕ → Prop} {b b' : Board} {s : Pair} {n n₂ : Memo}
  {p' p₂ : Core.Public} {u' u₂ : Core.Secrets} {sid old h : ℕ} {H : Finset ℕ} {k : Size} {pub : Slot → Digits} {cv : Place → Val}

theorem Notes.down_all (N : Notes b' n p' sid old h H k pub cv) {a : Slot} {r : ℕ} (e : n.got ((false, sid), some a, r + 1) = none) (m : ℕ) :
    n.got ((false, sid), some a, r + 1 + m) = none := by
  induction m with
  | zero => exact e
  | succ m ih => have := N.down a (r + m) (by rw [← ih]; congr 3; omega); rw [← this]; congr 3; omega
theorem Place.round_pos {p : Place} {a : Slot} {r : ℕ} (e : p.ctx = ((false, sid), some a, r)) : 1 ≤ r := by
  cases p <;> simp [Place.ctx] at e <;> omega
/-- The notes after the core's message for a round. -/
theorem Notes.put (N : Notes b' n p' sid old h H k pub cv) {q : Place} {a : Slot} {r : ℕ} (e : q.ctx = ((false, sid), some a, r + 1))
    (hq : (h, q) ∈ b'.sent) (new : n.got q.ctx = none) (prev : 1 ≤ r → n.got ((false, sid), some a, r) ≠ none)
    (hb : p₂.batch sid = p'.batch sid) (ht : p₂.tries sid = update (p'.tries sid) a q.after) :
    Notes b' { n with got := update n.got q.ctx (some (cv q)) } p₂ sid old h H k pub cv := by
  rw [e] at new ⊢
  have ne (a' : Option Slot) (r' : ℕ) (c : a' ≠ some a ∨ r' ≠ r + 1) :
      update n.got ((false, sid), some a, r + 1) (some (cv q)) ((false, sid), a', r') = n.got ((false, sid), a', r') :=
    update_of_ne (by rintro ⟨⟩; simp at c) ..
  refine ⟨N.first, ?_, fun a' c => ?_, fun a' r' y hy => ?_, fun a' r' c => ?_⟩
  · simpa only [hb, ne none 1 (.inl (by simp))] using N.stage
  · by_cases ea : a' = a
    · subst ea
      rcases Nat.eq_zero_or_pos r with rfl | pos
      · simp at c
      · simp only [ne _ 1 (.inr (by omega))] at c
        obtain ⟨r, rfl⟩ : ∃ r', r = 0 + 1 + r' := ⟨r - 1, by omega⟩
        exact absurd (N.down_all c r) (prev (by omega))
    · have ea' : some a' ≠ some a := by simpa using ea
      simp only [ne _ 1 (.inl ea')] at c
      rw [ht, update_of_ne ea]; exact N.fresh a' c
  · by_cases ea : a' = a
    · subst ea
      by_cases er : r' = r + 1
      · subst er
        simp only [update_self, Option.mem_def, Option.some.injEq] at hy
        exact ⟨q, e, hq, hy.symm, fun _ => by rw [ht, update_self]⟩
      · simp only [ne _ r' (.inr er)] at hy
        obtain ⟨p, e', hp, hy', aft⟩ := N.got a' r' y hy
        refine ⟨p, e', hp, hy', fun c => ?_⟩
        have pos := Place.round_pos e'
        by_cases er' : r' = r
        · subst er'; simp at c
        · simp only [ne _ (r' + 1) (.inr (by omega))] at c
          rcases Nat.lt_or_gt_of_ne er' with lt | gt
          · obtain ⟨m, rfl⟩ : ∃ m, r = r' + 1 + m := ⟨r - (r' + 1), by omega⟩
            exact absurd (N.down_all c m) (prev (by omega))
          · obtain ⟨m, rfl⟩ : ∃ m, r' = r + 1 + m := ⟨r' - (r + 1), by omega⟩
            have := N.down_all new m
            simp [this] at hy
    · have ea' : some a' ≠ some a := by simpa using ea
      simp only [ne _ _ (.inl ea')] at hy ⊢
      rw [ht, update_of_ne ea]; exact N.got a' r' y hy
  · by_cases ea : a' = a
    · subst ea
      by_cases er : r' = r
      · subst er; simp at c
      · simp only [ne _ (r' + 1) (.inr (by omega))] at c
        by_cases er' : r' + 1 = r
        · exact absurd (er' ▸ c) (prev (by omega))
        · simp only [ne _ (r' + 2) (.inr (by omega))]; exact N.down a' r' c
    · have ea' : some a' ≠ some a := by simpa using ea
      simp only [ne _ _ (.inl ea')] at c ⊢
      exact N.down a' r' c

theorem KNotes.frame {gen : Bool} {tot : KeyingShare} {w : Wide ℤ} {M : Auth} {st : Core.KeyingStage}
    (N : KNotes g b' n p' sid h H gen tot w M st) (h1 : n₂.first (true, sid) = n.first (true, sid)) (h2 : n₂.second sid = n.second sid)
    (h3 : ∀ r, n₂.got ((true, sid), none, r) = n.got ((true, sid), none, r)) (h4 : p₂.keying sid = p'.keying sid)
    (h5 : gen → p₂.key = p'.key) : KNotes g b' n₂ p₂ sid h H gen tot w M st := by
  have sown {r : Seeded} (e : r.sid = sid) (z : Sown g n gen tot w r st) : Sown g n₂ gen tot w r st := by
    subst e; exact ⟨h2 ▸ z.1, h3 4 ▸ z.2⟩
  refine ⟨h1 ▸ N.first, h4 ▸ N.stage, by simpa only [h3] using N.start, fun y hy => ?_, fun i hi r e hp => ?_, fun y hy => ?_⟩
  · obtain ⟨r, e, a1, a2, a3⟩ := N.seed y (h3 2 ▸ hy)
    exact ⟨r, e, a1, a2, fun i hi => ⟨(a3 i hi).1, fun z => sown e ((a3 i hi).2 z)⟩⟩
  · exact ⟨h3 2 ▸ (N.passed i hi r e hp).1, sown e (N.passed i hi r e hp).2⟩
  · obtain ⟨r, ws, A, X, bits, t, e, a1, a2, a3⟩ := N.last y (h3 4 ▸ hy)
    exact ⟨r, ws, A, X, bits, t, e, a1, a2, fun i hi => ⟨(a3 i hi).1, fun z c => ⟨((a3 i hi).2 z c).1, fun d => h5 d ▸ ((a3 i hi).2 z c).2 d⟩⟩⟩
theorem KTwins.frame (K : KTwins g l rem plan bad b b' n (p', u') sid) (h1 : n₂.first (true, sid) = n.first (true, sid))
    (h2 : n₂.second sid = n.second sid) (h3 : ∀ r, n₂.got ((true, sid), none, r) = n.got ((true, sid), none, r))
    (h4 : p₂.keying sid = p'.keying sid) (h5 : ∀ x, b.keyed sid = some x → x.old = none → p₂.key = p'.key)
    (h6 : u₂.s = u'.s) (h7 : ∀ x, b.keyed sid = some x → u₂.keying sid = u'.keying sid ∧ oldM u₂ x.old = oldM u' x.old) :
    KTwins g l rem plan bad b b' n₂ (p₂, u₂) sid := by
  unfold KTwins at K ⊢
  cases e : b.keyed sid with
  | none => rw [e] at K; simpa only [h3, h4] using K
  | some x =>
    rw [e] at K
    obtain ⟨x', st, a1, a2, a3, a4, a5, a6, N⟩ := K
    simp only [h6, (h7 x e).1, (h7 x e).2]
    exact ⟨x', st, a1, a2, a3, a4, a5, a6, N.frame h1 h2 h3 h4 fun c => h5 x e (by simpa using c)⟩
theorem Twins.frame (K : Twins rem bad b b' n (p', u') sid) (h1 : n₂.first (false, sid) = n.first (false, sid))
    (h2 : n₂.ks sid = n.ks sid) (h3 : ∀ a r, n₂.got ((false, sid), a, r) = n.got ((false, sid), a, r))
    (h4 : p₂.batch sid = p'.batch sid) (h5 : p₂.tries sid = p'.tries sid)
    (h7 : ∀ x, b.batch sid = some x → u₂.batch sid = u'.batch sid ∧ u₂.y sid = u'.y sid ∧ shared u₂ x.old = shared u' x.old) :
    Twins rem bad b b' n₂ (p₂, u₂) sid := by
  unfold Twins at K ⊢
  cases e : b.batch sid with
  | none => rw [e] at K; simpa only [h3, h4, h5] using K
  | some x =>
    rw [e] at K
    obtain ⟨x', top, a1, a2, a3, a4, N⟩ := K
    simp only [h2, (h7 x e).1, (h7 x e).2.1, (h7 x e).2.2]
    exact ⟨x', top, a1, a2, a3, a4, h1 ▸ N.first, by simpa only [h3, h4] using N.stage, by simpa only [h3, h5] using N.fresh,
      by simpa only [h3, h5] using N.got, by simpa only [h3] using N.down⟩

/-- New notes for one batch, with all else unchanged. -/
theorem Twin.renew (W : Twin g l rem plan bad b s b' n (p', u')) {got : Ctx → Option Val} (hg : ∀ c, c.1 ≠ (false, sid) → got c = n.got c)
    (N : Twins rem bad b b' { n with got := got } (p₂, u') sid)
    (h1 : p₂.key = p'.key) (h2 : p₂.made = p'.made) (h3 : p₂.keying = p'.keying) (h4 : p₂.count = p'.count)
    (h5 : ∀ s ≠ sid, p₂.batch s = p'.batch s ∧ p₂.tries s = p'.tries s)
    (h6 : ∀ m ∈ p₂.signed, m ∈ p'.signed ∨ ∃ r : Req, r.msg = m ∧ b.Full bad (.one r))
    (h7 : ∃ L ⊆ b.begun, p₂.signed.length = #L ∧ ∀ t ∈ L, got ((false, t.1), some t.2, 1) ≠ none) :
    Twin g l rem plan bad b s b' { n with got := got } (p₂, u') := by
  refine { W with made := h2 ▸ W.made, caps := h4.trans W.caps, key := by simpa only [Core.Public.Kept, h1, h3] using W.key
                  keyed := fun t => (W.keyed t).frame rfl rfl (fun r => hg _ (by simp)) (congrFun h3 t) (fun _ _ _ => h1) rfl
                    fun _ _ => ⟨rfl, rfl⟩
                  batch := fun t => ?_, signed := fun m hm => (h6 m hm).elim (W.signed m) id, spent := h7 }
  by_cases c : t = sid
  · exact c ▸ N
  · exact (W.batch t).frame rfl rfl (fun a r => hg _ (by simpa using c)) (h5 t c).1 (h5 t c).2 fun _ _ => ⟨rfl, rfl, rfl⟩
/-- New notes for one key session, with all else unchanged. -/
theorem Twin.rekey (W : Twin g l rem plan bad b s b' n (p', u')) {got : Ctx → Option Val} {second : ℕ → Val × (Fin 21 → Fq)}
    (hg : ∀ c, c.1 ≠ (true, sid) → got c = n.got c) (hs : ∀ t ≠ sid, second t = n.second t)
    (N : KTwins g l rem plan bad b b' { n with got := got, second := second } (p₂, u') sid) (nk : b.kept sid = none)
    (h1 : p₂.key = p'.key ∨ (∀ o, b.kept o = none) ∧ ∀ t ≠ sid, ∀ x, b.keyed t = some x → x.old ≠ none)
    (h2 : p₂.made = p'.made) (h3 : ∀ t ≠ sid, p₂.keying t = p'.keying t) (h4 : p₂.count = p'.count) (h5 : p₂.batch = p'.batch)
    (h6 : p₂.tries = p'.tries) (h7 : p₂.signed = p'.signed) :
    Twin g l rem plan bad b s b' { n with got := got, second := second } (p₂, u') := by
  refine { W with made := h2 ▸ W.made, caps := h4.trans W.caps, key := fun o y e => ?_, keyed := fun t => ?_
                  batch := fun t => (W.batch t).frame rfl rfl (fun a r => hg _ (by simp)) (congrFun h5 t) (congrFun h6 t)
                    fun _ _ => ⟨rfl, rfl, rfl⟩
                  signed := h7 ▸ W.signed
                  spent := let ⟨L, a1, a2, a3⟩ := W.spent; ⟨L, a1, h7 ▸ a2, fun t ht => (hg _ (by simp)).trans_ne (a3 t ht)⟩ }
  · have c : o ≠ sid := by rintro rfl; simp [nk] at e
    rcases h1 with h1 | h1
    · simpa only [Core.Public.Kept, h1, h3 o c] using W.key o y e
    · simp [h1.1 o] at e
  · by_cases c : t = sid
    · exact c ▸ N
    · exact (W.keyed t).frame rfl (hs t c) (fun r => hg _ (by simpa using c)) (h3 t c)
        (fun x e z => h1.elim id fun h1 => absurd z (h1.2 t c x e)) rfl fun _ _ => ⟨rfl, rfl⟩

theorem law_call (x : Core.Call) (σ' : CS) : lawWith (core Q g) (call x) σ' = core Q g x σ' := lawWith_call ..
/-- One call through `once` at a round of an attempt. -/
theorem once_law {q : Place} {ask : Cored (Option Val)} {y : Val} {σ' σ₂ : CS} (new : n.got q.ctx = none)
    (e : lawWith (core Q g) ask σ' = .pure (some y, σ₂)) :
    lawWith (core Q g) (n.once q ask) σ' = .pure ((y, { n with got := update n.got q.ctx (some y) }), σ₂) := by
  simp only [Memo.once, new, Option.elim, lawWith_map, e, PMF.pure_map]; rfl
theorem once_old {q : Place} {ask : Cored (Option Val)} {y : Val} {σ' : CS} (old : n.got q.ctx = some y) :
    lawWith (core Q g) (n.once q ask) σ' = .pure ((y, n), σ') := by
  simp only [Memo.once, old, Option.elim]; rfl
end MoulinUnaided.Adaptive
