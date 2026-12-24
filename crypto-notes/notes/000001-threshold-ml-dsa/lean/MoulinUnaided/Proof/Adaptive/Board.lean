import MoulinUnaided.Proof.Adaptive.Read
/-! # Steps that change the parties' records -/
noncomputable section
namespace MoulinUnaided.Adaptive
open Common Common.Threshold Moulin Finset Classical Function
open IdealSigner (Oracle)
open _root_.Adaptive.Lead (Match left)
variable {Q : Caps} {g : Table} {l rem : List ℕ} {plan : Plans} {bad : ℕ → Prop} {b b' : Board} {s : Pair} {σ' : CS} {n : Memo}

/-- The records of the parties. -/
structure Records where
  (agreed : Set (ℕ × Told)) (waits : ℕ → ℕ → Option Told) (stored : Set (ℕ × ℕ)) (sent : Set (ℕ × Place))
  (counted : ℕ → Ctx → Option (F × Finset ℕ)) (passed : Set (ℕ × Place)) (begun : Finset (ℕ × Slot))
abbrev Board.records (b : Board) : Records := ⟨b.agreed, b.waits, b.stored, b.sent, b.counted, b.passed, b.begun⟩
abbrev Board.with (b : Board) (R : Records) : Board :=
  { b with agreed := R.agreed, waits := R.waits, stored := R.stored, sent := R.sent, counted := R.counted, passed := R.passed
           begun := R.begun }
theorem Twin.records_eq (W : Twin g l rem plan bad b s b' n σ') : b'.records = b.records := by
  simp only [Board.records, W.agreed, W.waits, W.stored, W.sent, W.counted, W.passed, W.begun]
theorem Twin.records (W : Twin g l rem plan bad b s b' n σ') (T : Tidy Q g bad b) {R : Records} (hS : b.sent ⊆ R.sent)
    (hC : ∀ i c, (b.counted i c).isSome → R.counted i c = b.counted i c) (hG : b.begun ⊆ R.begun)
    (hP : ∀ i p, (i, p) ∈ R.passed → i ∈ b.honest bad p.name → (i, p) ∈ b.passed ∨
      ∃ y, n.got p.ctx = some y ∧ (surv b bad rem p.name, p) ∈ b.sent ∧ b'.tally i p + y .masked = 0) :
    Twin g l rem plan bad (b.with R) s (b'.with R) n σ' := by
  have tl {i : ℕ} {p : Place} (c : (b'.counted i p.ctx).isSome) : (R.counted i p.ctx).isSome ∧ (b'.with R).tally i p = b'.tally i p := by
    have e : R.counted i p.ctx = b'.counted i p.ctx := by rw [W.counted] at c ⊢; exact hC _ _ c
    exact ⟨e ▸ c, by simp only [Board.tally, e]; rfl⟩
  refine { W with agreed := rfl, waits := rfl, stored := rfl, sent := rfl, counted := rfl, passed := rfl, begun := rfl
                  keyed := fun t => ?_, batch := fun t => ?_
                  signed := fun m hm => let ⟨r, e, F⟩ := W.signed m hm; ⟨r, e, F.1, fun j hj => hS (F.2 j hj)⟩
                  spent := let ⟨L, h1, h2⟩ := W.spent; ⟨L, h1.trans hG, h2⟩ }
  · unfold KTwins
    cases e : b.keyed t with
    | none => exact W.keyed_none e
    | some x =>
      obtain ⟨x', st, a1, a2, a3, a4, a5, a6, N⟩ := W.keyed_some e
      refine ⟨x', st, a1, a2, a3, a4, a5, a6, N.first, N.stage, N.start, fun y hy => ?_, fun i hi r er hp => ?_, fun y hy => ?_⟩
      · obtain ⟨r, rfl, h1, h2, h3⟩ := N.seed y hy
        exact ⟨r, rfl, hS (W.sent ▸ h1), h2, fun i hi => ⟨(tl (p := .seedCheck r) (h3 i hi).1).1,
          (tl (p := .seedCheck r) (h3 i hi).1).2 ▸ (h3 i hi).2⟩⟩
      · subst er
        rcases hP i _ hp hi with c | ⟨y, hy, h1, z⟩
        · exact N.passed i hi r rfl (W.passed ▸ c)
        · obtain ⟨r', er, h2, -, h3⟩ := N.seed y hy
          cases T.once _ _ (.seedCheck r') h1 (W.sent ▸ h2) (by simp [Place.ctx, er])
          exact ⟨by simp [show n.got ((true, r.sid), none, 2) = _ from hy], (h3 i hi).2 z⟩
      · obtain ⟨r, ws, A, X, bits, t', rfl, h1, h2, h3⟩ := N.last y hy
        exact ⟨r, ws, A, X, bits, t', rfl, hS (W.sent ▸ h1), h2, fun i hi => ⟨(tl (p := .lastCheck r ws A X bits t') (h3 i hi).1).1,
          (tl (p := .lastCheck r ws A X bits t') (h3 i hi).1).2 ▸ (h3 i hi).2⟩⟩
  · unfold Twins
    cases e : b.batch t with
    | none => exact W.batch_none e
    | some x =>
      obtain ⟨x', top, a1, a2, a3, a4, N⟩ := W.batch_some e
      obtain ⟨st, hb, start, got, ready⟩ := N.stage
      refine ⟨x', top, a1, a2, a3, a4, N.first, ⟨st, hb, start, fun y hy => ?_, fun i hi D dw hp => ?_⟩, N.fresh, fun a r y hy => ?_, N.down⟩
      · obtain ⟨D, dw, h1, h2, h3⟩ := got y hy
        exact ⟨D, dw, hS (W.sent ▸ h1), h2, fun i hi => ⟨(tl (p := .check t D dw) (h3 i hi).1).1,
          (tl (p := .check t D dw) (h3 i hi).1).2 ▸ (h3 i hi).2⟩⟩
      · rcases hP i _ hp hi with c | ⟨y, hy, h1, z⟩
        · exact ready i hi D dw (W.passed ▸ c)
        · obtain ⟨D', dw', h2, -, h3⟩ := got y hy
          cases T.once _ _ (.check t D' dw') h1 (W.sent ▸ h2) rfl
          exact (h3 i hi).2 z
      · obtain ⟨p, h1, h2, h3⟩ := N.got a r y hy
        exact ⟨p, h1, hS (W.sent ▸ h2), h3⟩
theorem Board.Before.mono {R : Records} (hS : b.sent ⊆ R.sent) (hP : b.passed ⊆ R.passed) (hT : b.stored ⊆ R.stored) {j : ℕ}
    {p : Place} (h : b.Before j p) : (b.with R).Before j p := by
  cases p <;> first | exact hS h | exact hP h | trivial | exact let ⟨x, a, c⟩ := h; ⟨x, a, hT c⟩
theorem Tidy.records (T : Tidy Q g bad b) {R : Records} (hS : R.sent = b.sent) (hG : R.begun = b.begun) (hP : b.passed ⊆ R.passed)
    (hT : b.stored ⊆ R.stored) (hC : ∀ i c y, R.counted i c = some y → (b.set c.1).isSome ∧ b.honest bad c.1 ⊆ y.2)
    (hP' : ∀ i p, (i, p) ∈ R.passed → (b.set p.name).isSome) : Tidy Q g bad (b.with R) :=
  { T with once := fun j p p' e e' => T.once j p p' (hS.le e) (hS.le e'), before := fun j p e => (T.before j p (hS.le e)).mono hS.ge hP hT
           picked := fun j p e => by have := T.picked j p (hS.le e); cases p <;> exact this
           there := fun j p e => T.there j p (hS.le e), counted := hC, passed := hP'
           begun := fun j r e => hG.ge (T.begun j r (hS.le e)), room := (congrArg card hG).trans_le T.room }

/-- Both invariants. -/
def Both (Q : Caps) (g : Table) (l rem : List ℕ) (plan : Plans) (bad : ℕ → Prop) (b : Board) (s : Pair) (b' : Board) (n : Memo)
    (σ' : CS) : Prop := Tidy Q g bad b ∧ Twin g l rem plan bad b s b' n σ'
theorem Twin.before (W : Twin g l rem plan bad b s b' n σ') (i : ℕ) (p : Place) : b'.Before i p = b.Before i p := by
  cases p <;> simp only [Board.Before, W.sent, W.passed, W.stored]
  rename_i t
  cases e : b.batch t with
  | none => simp [(W.batch_none e).1]
  | some x => obtain ⟨x', _, e', L, -⟩ := W.batch_some e; simp [e', L.old]
theorem Twin.full (W : Twin g l rem plan bad b s b' n σ') (p : Place) : b'.Full bad p = b.Full bad p := by
  simp only [Board.Full, W.honest, W.sent, W.set]
theorem Twin.closed (W : Twin g l rem plan bad b s b' n σ') (p : Place) : b'.Closed bad p = b.Closed bad p := by
  simp only [Board.Closed, W.honest, W.full, W.counted]
theorem honest_some {i : ℕ} {m : Name} (h : i ∈ b.honest bad m) : (b.set m).isSome := by
  cases e : b.set m with
  | none => simp [Board.honest, e] at h
  | some => rfl
/-- A change of records that touches no message, count or pass. -/
theorem Both.plain (B : Both Q g l rem plan bad b s b' n σ') (A : Set (ℕ × Told)) (V : ℕ → ℕ → Option Told) (S : Set (ℕ × ℕ))
    (hS : b.stored ⊆ S) : Both Q g l rem plan bad { b with agreed := A, waits := V, stored := S } s
      { b' with agreed := A, waits := V, stored := S } n σ' := by
  obtain ⟨T, W⟩ := B
  refine ⟨T.records (R := { b.records with agreed := A, waits := V, stored := S }) rfl rfl subset_rfl hS T.counted T.passed, ?_⟩
  have := W.records T (R := { b.records with agreed := A, waits := V, stored := S }) subset_rfl (fun _ _ _ => rfl) subset_rfl
    fun _ _ h _ => .inl h
  convert this using 2 <;> simp [W.sent, W.counted, W.passed, W.begun]

theorem Both.send (B : Both Q g l rem plan bad b s b' n σ') (i : ℕ) {p : Place} (pk : b.Picked g p) :
    (b'.send bad Q i p).1 = (b.send bad Q i p).1 ∧ Both Q g l rem plan bad (b.send bad Q i p).2 s (b'.send bad Q i p).2 n σ' := by
  obtain ⟨T, W⟩ := B
  have bg : b'.begins p = b.begins p := by cases p <;> simp only [Board.begins, W.begun]
  have my : b'.May bad i p = b.May bad i p := by simp only [Board.May, W.honest, W.sent, W.before]
  refine ⟨by simp only [Board.send, my, bg], ?_⟩
  simp only [Board.send, my, bg]
  split
  · rename_i ok
    have may := ok.1
    have hG : b.begun ⊆ b.begins p := by cases p <;> first | exact subset_insert .. | rfl
    have sub : b.sent ⊆ insert (i, p) b.sent := Set.subset_insert ..
    let R : Records := { b.records with sent := insert (i, p) b.sent, begun := b.begins p }
    refine ⟨{ T with once := ?_, before := ?_, picked := ?_, there := ?_, begun := ?_, room := ok.2 }, ?_⟩
    · rintro j q q' (e | e) (e' | e') c
      · cases e; cases e'; rfl
      · cases e; exact absurd e' (may.2.1 _ c)
      · cases e'; exact absurd e (may.2.1 _ c.symm)
      · exact T.once j q q' e e' c
    · rintro j q (e | e)
      · cases e; exact may.2.2.mono (R := R) sub subset_rfl subset_rfl
      · exact (T.before j q e).mono (R := R) sub subset_rfl subset_rfl
    · rintro j q (e | e)
      · cases e; cases p <;> exact pk
      · have := T.picked j q e; cases q <;> exact this
    · rintro j q (e | e)
      · cases e; exact honest_some may.1
      · exact T.there j q e
    · rintro j r (e | e)
      · cases e; exact mem_insert_self ..
      · exact hG (T.begun j r e)
    · have := W.records T (R := R) sub (fun _ _ _ => rfl) hG fun _ _ h _ => .inl h
      rw [W.sent]; convert this using 2 <;> simp [R, W.agreed, W.waits, W.stored, W.counted, W.passed]
  · exact ⟨T, W⟩
theorem Both.countAt (B : Both Q g l rem plan bad b s b' n σ') (i : ℕ) (p : Place) (σ : F) :
    Both Q g l rem plan bad (b.countAt bad i p σ) s (b'.countAt bad i p σ) n σ' := by
  obtain ⟨T, W⟩ := B
  simp only [Board.countAt, W.honest, W.full, W.counted]
  split
  · rename_i ok
    let R : Records := { b.records with counted := update b.counted i (update (b.counted i) p.ctx (some (σ, b.honest bad p.name))) }
    refine ⟨T.records (R := R) rfl rfl subset_rfl subset_rfl (fun j t c hc => ?_) T.passed, ?_⟩
    · by_cases e : j = i ∧ t = p.ctx
      · obtain ⟨rfl, rfl⟩ := e
        simp only [R, update_self, Option.some.injEq] at hc
        subst hc; exact ⟨ok.2.2.1.1, subset_rfl⟩
      · refine T.counted j t c ?_
        by_cases ej : j = i
        · subst ej; simpa only [R, update_self, update_of_ne fun z => e ⟨rfl, z⟩] using hc
        · simpa only [R, update_of_ne ej] using hc
    · have := W.records T (R := R) subset_rfl (fun j t h => by
          by_cases ej : j = i
          · subst ej
            have : t ≠ p.ctx := by rintro rfl; simp [ok.2.2.2] at h
            simp only [R, update_self, update_of_ne this]
          · simp only [R, update_of_ne ej]) subset_rfl fun _ _ h _ => .inl h
      convert this using 2 <;> simp [R, W.agreed, W.waits, W.stored, W.sent, W.passed, W.begun]
  · exact ⟨T, W⟩
theorem Both.agree (B : Both Q g l rem plan bad b s b' n σ') (i run : ℕ) (t : Told) (new : Bool) :
    Both Q g l rem plan bad (b.agree bad i run t new) s (b'.agree bad i run t new) n σ' := by
  have W := B.2
  simp only [Board.agree, W.stored, (W.hold _).1, W.waits, W.agreed]
  split
  · exact B
  · split
    · simpa only [← W.agreed, ← W.stored] using B.plain b.agreed _ b.stored subset_rfl
    · split
      · simpa only [← W.stored] using B.plain _ _ b.stored subset_rfl
      · exact B
theorem Both.store (B : Both Q g l rem plan bad b s b' n σ') (i run : ℕ) :
    (b'.store bad i run).1 = (b.store bad i run).1 ∧ Both Q g l rem plan bad (b.store bad i run).2 s (b'.store bad i run).2 n σ' := by
  have W := B.2
  unfold Board.store
  rw [W.waits]
  cases b.waits i run with
  | none => exact ⟨rfl, B⟩
  | some t =>
    have : (∃ x ∈ b'.keyed t.sid, b'.Fits t x) = ∃ x ∈ b.keyed t.sid, b.Fits t x := by
      cases e : b.keyed t.sid with
      | none => simp [(W.keyed_none e).1]
      | some x =>
        obtain ⟨x', st, e', -, -, -, L, -⟩ := W.keyed_some e
        simp [e', Board.Fits, L.old, L.S, L.c, (W.hold _).1]
    simp only [this, W.kept, W.stored]
    split
    · refine ⟨rfl, ?_⟩
      convert B.plain b.agreed b.waits (insert (i, t.sid) b.stored) (Set.subset_insert ..) using 2
      all_goals first | exact W.kept.symm | exact W.agreed | exact W.waits
    · exact ⟨rfl, B⟩
end MoulinUnaided.Adaptive
