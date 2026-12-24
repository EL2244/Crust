import LedgerRules.LiveLane
/-! The lane's duty to liveness, and the toy lane. -/
namespace LedgerRules.ChainCircuits
open List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Lb : LaneB W}
variable {R : Reads W} {sg val iss hw}
variable (o Lb R) in
/-- the lane's duty to liveness: it refuses only what breaks a duty or its own rules (coins, sizes, coinbase) -/
def LaneB.Exact (Sg : Nat → W → Prop) (val iss : Nat → Nat) (own : List (LBlk W) → Prop) : Prop :=
  ∀ ch s y, Lb.Run ch s → Paid o R Sg val iss (y :: ch) → own (y :: ch) → ∃ s', Lb.block s ch.length y.1 y.2.1 y.2.2 = .ok s'
variable (o P Lb) in
/-- the part that no own rule may weaken: bodies with no section, fees within the counter, are mined with at most k mints -/
def LaneB.Open (k : Nat) : Prop := ∀ ch s hs, Lb.Run ch s → hs.length ≤ P.room → (∀ h ∈ hs, h.dig = zero o ∧ h.id = 0 ∧ h.vbal = 0) →
  LBlk.leaves ([], hs, []) ≤ pooled ch → ∃ lb ms s', Lb.block s ch.length lb hs ms = .ok s' ∧ ms.length ≤ k ∧
    ∀ m ∈ ms, m.2.2 ≤ P.MAX ∧ m.1 < 2 ^ 256
theorem lane1_exact (hP : P.Ok) : (lane1 o P R sg val iss hw).Exact o R (sg · · = true) val iss fun _ => True := fun ch s y r p _ => by
  obtain ⟨_, rfl⟩ := lane1_paid o P R hP.on r
  simp only [lane1, bind_ok, need_ok hP, exists_const, pure, Except.pure, Except.ok.injEq, all_eq_true, beq_iff_eq, Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨_, p.tie y (.head _), p.fund y (.head _), p.sig y (.head _), p.owed y (.head _), p.once, (p.pool y ch (suffix_refl _)).1,
    (p.pool y ch (suffix_refl _)).2, rfl⟩
theorem lane1_open (hP : P.Ok) (rd : ∀ n ≤ P.room, ∃ lb, R.read lb = (replicate n none, [])) : (lane1 o P R sg val iss hw).Open o P 0 :=
  fun ch s hs r ln z c => by
    obtain ⟨lb, e⟩ := rd hs.length ln
    have p := (lane1_paid o P R hP.on r).1
    have n : ∀ y ∈ hs.zip (R.read lb).1, y.1 ∈ hs ∧ y.2 = none := fun y m =>
      ⟨(of_mem_zip m).1, eq_of_mem_replicate (by have := (of_mem_zip m).2; rwa [e] at this)⟩
    have k : R.secs (lb, hs, []) = [] := by
      simp only [Reads.secs, append_eq_nil_iff, filterMap_eq_nil_iff, map_eq_nil_iff]
      exact ⟨fun y m => by rw [(n y m).2]; rfl, by rw [e]⟩
    have f : 0 ≤ LBlk.leaves (lb, hs, []) := by
      clear n k e c ln; unfold LBlk.leaves
      induction hs with
      | nil => simp
      | cons h t ih => have := (z h (.head _)).2.2; have := ih fun y m => z y (.tail _ m); simp at *; omega
    have t1 : R.tie o (lb, hs, []) = true := by
      simp only [Reads.tie, Bool.and_eq_true, all_eq_true]
      exact ⟨by simp [e, Reads.ins, k], fun ⟨h, x⟩ m => by cases (n _ m).2; simp [z h (n _ m).1]⟩
    have t2 : R.fund (lb, hs, []) = true := by simp [Reads.fund, k]
    obtain ⟨s', a⟩ := lane1_exact hP ch s (lb, hs, []) r ⟨forall_mem_cons.2 ⟨t1, p.tie⟩, forall_mem_cons.2 ⟨t2, p.fund⟩,
      forall_mem_cons.2 ⟨by simp [k], p.sig⟩, forall_mem_cons.2 ⟨by simp [Reads.owed, k], p.owed⟩, by simpa [Reads.ins, k] using p.once,
      fun y t u => (suffix_cons_iff.1 u).elim (fun q => by cases q; exact ⟨c, by simp [Reads.src, Reads.ins, k, worth]; omega⟩) (p.pool y t)⟩ trivial
    exact ⟨lb, [], s', a, Nat.le_refl _, nofun⟩
/-- the toy's byte reader meets rd -/
theorem readsGap_plain {o : Ops W4} {n} (h : n < 2 ^ 32) : ∃ lb, (readsGap o).read lb = (replicate n none, []) :=
  ⟨lbC.enc (replicate n none, []), congrArg (·.getD ([], [(0, [0], [], [])])) (lbC.parse_enc (a := (replicate n none, [])) ⟨Codec.list_ok.2 ⟨by simpa using h, fun _ m => by
    cases eq_of_mem_replicate m; exact ⟨⟨Codec.list_ok.2 ⟨by decide, nofun⟩, rfl⟩, rfl⟩⟩, Codec.list_ok.2 ⟨by simp, nofun⟩⟩)⟩
theorem lane1_undo (l n lb hs ms l') (h : (lane1 o P R sg val iss hw).block l n lb hs ms = .ok l') :
    (lane1 o P R sg val iss hw).undo l' ((lane1 o P R sg val iss hw).mark l) = l := by
  iterate 7 obtain ⟨_, _, h⟩ := bind_ok.1 h
  cases h; simp only [lane1, lastN, length_append, Nat.add_sub_cancel, drop_left]; rfl
/-- a sealed lane refuses nothing more: the miner appends the digest -/
theorem sealed_live (hP : P.Ok) {cut dg s n lb lb' hs ms s'} (h : Lb.block s n lb hs ms = .ok s') (c : cut lb' = (lb, dg s')) :
    (Lb.sealed P cut dg).block s n lb' hs ms = .ok s' := by
  simp [LaneB.sealed, c, h, need, Except.bind, Except.map]
/-- JOIN, the lane's half: a state whose digest is the one in bytes that open the tip's word is the state, or word or dg collides -/
theorem sealed_join (hP : P.Ok) {cut dg y ch s lb} {s' : Lb.S} (h : (Lb.sealed P cut dg).Run (y :: ch) s) (w : Lb.word lb = Lb.word y.1)
    (d : dg s' = (cut lb).2) : s' = s ∨ (s' ≠ s ∧ dg s' = dg s) ∨ ((cut lb).2 ≠ (cut y.1).2 ∧ Lb.word lb = Lb.word y.1) := by
  by_cases e : (cut lb).2 = (cut y.1).2
  · exact (Classical.em _).imp_right fun n => .inl ⟨n, d.trans (e.trans ((sealed_run P (hP.on _) h).2 y rfl))⟩
  · exact .inr (.inr ⟨e, w⟩)
end LedgerRules.ChainCircuits
