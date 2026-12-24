import Block.Proof.Many.Twins
/-! # The resource and the board, session by session -/
noncomputable section
namespace Block.Many
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Many Classical Function
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]

structure PrepCell (o : ℕ) (b b' : Prep) : Prop where
  named : b'.named o = b.named o
  drawn : b'.drawn o = b.drawn o
  fetched : ∀ i new, (i, o, new) ∈ b'.fetched ↔ (i, o, new) ∈ b.fetched
  joined : ∀ v, home v = o → (v ∈ b'.joined ↔ v ∈ b.joined)
  coins : ∀ v, home v = o → b'.coins.lookup v = b.coins.lookup v
structure BoardCell (o : ℕ) (B B' : Board rounds) : Prop where
  sent : ∀ a : rounds.At, a.1.sid = o → B'.sent a = B.sent a
  vowed : ∀ a : rounds.At, a.1.sid = o → B'.vowed a = B.vowed a
  counted : ∀ a : rounds.At, a.1.sid = o → B'.counted a = B.counted a
  used : ∀ i l, B'.used i (o, l) ↔ B.used i (o, l)
variable {o : ℕ} {b b' b'' : Prep} {B B' B'' : Board rounds} {bad : ℕ → Prop} {i : ℕ} {s : Option ℕ} {G : Task → Prop}
theorem PrepCell.refl : PrepCell o b b := ⟨rfl, rfl, fun _ _ => .rfl, fun _ _ => .rfl, fun _ _ => rfl⟩
theorem PrepCell.symm (h : PrepCell o b b') : PrepCell o b' b :=
  ⟨h.1.symm, h.2.symm, fun i n => (h.3 i n).symm, fun v e => (h.4 v e).symm, fun v e => (h.5 v e).symm⟩
theorem PrepCell.trans (h : PrepCell o b b') (h' : PrepCell o b' b'') : PrepCell o b b'' :=
  ⟨h'.1.trans h.1, h'.2.trans h.2, fun i n => (h'.3 i n).trans (h.3 i n), fun v e => (h'.4 v e).trans (h.4 v e),
    fun v e => (h'.5 v e).trans (h.5 v e)⟩
theorem BoardCell.refl : BoardCell o B B := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => .rfl⟩
theorem BoardCell.symm (h : BoardCell o B B') : BoardCell o B' B :=
  ⟨fun a e => (h.1 a e).symm, fun a e => (h.2 a e).symm, fun a e => (h.3 a e).symm, fun i l => (h.4 i l).symm⟩
theorem BoardCell.trans (h : BoardCell o B B') (h' : BoardCell o B' B'') : BoardCell o B B'' :=
  ⟨fun a e => (h'.1 a e).trans (h.1 a e), fun a e => (h'.2 a e).trans (h.2 a e), fun a e => (h'.3 a e).trans (h.3 a e),
    fun i l => (h'.4 i l).trans (h.4 i l)⟩
theorem BoardCell.check (h : BoardCell o B B') {a : rounds.At} (e : a.1.sid = o) : B'.check bad a = B.check bad a := by
  simp only [Board.check, h.vowed a e, h.counted a e]
theorem BoardCell.passes (h : BoardCell o B B') {a : rounds.At} (e : a.1.sid = o) : B'.Passes bad a ↔ B.Passes bad a := by
  simp only [Board.Passes, h.check e, h.counted a e]
theorem put_same {M : Type} {f f' : rounds.At → ℕ → Option M} {a a' : rounds.At} (h : f' a = f a) (h' : f' a' = f a') (x : M) :
    put f' a i x a' = put f a i x a' := by
  unfold put; by_cases e : a' = a
  · subst e; rw [@update_self _ _ (_), @update_self _ _ (_), h]
  · rw [@update_of_ne _ _ (_) _ _ e, @update_of_ne _ _ (_) _ _ e, h']
theorem put_other {M : Type} {f : rounds.At → ℕ → Option M} {a a' : rounds.At} (h : a'.1.sid ≠ a.1.sid) (x : M) : put f a i x a' = f a' :=
  @update_of_ne _ _ (_) a' a (fun e => h (e ▸ rfl)) _ _
/-- An act changes the cell of its own session alone. -/
theorem act_frame {y} (l : Local s G (.inr y)) : (∀ o, s ≠ some o → BoardCell o B (B.act bad i y).2) ∧
    (B.act bad i y).2.offer = B.offer ∧ (B.act bad i y).2.leave = B.leave := by
  have ne {a a' : rounds.At} {o} (l : s = some a.1.sid) (h : s ≠ some o) (e : a'.1.sid = o) : a'.1.sid ≠ a.1.sid := fun e' => h (l.trans (by rw [← e', e]))
  cases y with
  | send a x =>
    refine ⟨fun o h => ⟨fun a' e => ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => .rfl⟩, rfl, rfl⟩
    simp only [Board.act]; split_ifs; exacts [put_other (ne l h e) _, rfl]
  | commit a x =>
    refine ⟨fun o h => ⟨fun _ _ => rfl, fun a' e => ?_, fun _ _ => rfl, fun j c => ?_⟩, rfl, rfl⟩
    · simp only [Board.act]; split_ifs; exacts [put_other (ne l h e) _, rfl]
    · exact or_iff_left fun w => h (l.trans (congrArg (some ·.1) w.2.2).symm)
  | release a =>
    simp only [Board.act]; split
    · split_ifs
      · exact ⟨fun o h => ⟨fun _ _ => rfl, fun _ _ => rfl, fun a' e => put_other (ne l h e) _, fun _ _ => .rfl⟩, rfl, rfl⟩
      · exact ⟨fun _ _ => .refl, rfl, rfl⟩
    · exact ⟨fun _ _ => .refl, rfl, rfl⟩
  | passes a =>
    simp only [Board.act]; split_ifs
    · exact ⟨fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => .rfl⟩, rfl, rfl⟩
    · exact ⟨fun _ _ => .refl, rfl, rfl⟩
  | follow => exact ⟨fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => .rfl⟩, rfl, rfl⟩
/-- On two boards that agree on the session, an act gets the same answer. -/
theorem act_pair {y} (l : Local s G (.inr y)) (c : ∀ o, s = some o → BoardCell o B B') (f : B'.offer = B.offer) (v : B'.leave = B.leave) :
    (B.act bad i y).1 = (B'.act bad i y).1 ∧ (∀ o, s = some o → BoardCell o (B.act bad i y).2 (B'.act bad i y).2) ∧
      ∃ w, (B.act bad i y).2.heads = B.heads ++ w ∧ (B'.act bad i y).2.heads = B'.heads ++ w := by
  have none : ∃ w, B.heads = B.heads ++ w ∧ B'.heads = B'.heads ++ w := ⟨[], (List.append_nil _).symm, (List.append_nil _).symm⟩
  cases y with
  | send a x =>
    have k := c _ l
    refine ⟨rfl, fun o h => ⟨fun a' e => ?_, (c o h).2, (c o h).3, (c o h).4⟩, _, rfl, rfl⟩
    simp only [Board.act, k.sent a rfl]; split_ifs; exacts [put_same (k.sent a rfl) ((c o h).sent a' e) _, (c o h).sent a' e]
  | commit a x =>
    have k := c _ l
    have u : B'.used i (rounds.ctx a.1) ↔ B.used i (rounds.ctx a.1) := k.used i _
    refine ⟨rfl, fun o h => ⟨(c o h).1, fun a' e => ?_, (c o h).3, fun j w => ?_⟩, _, rfl, rfl⟩
    · simp only [Board.act, u]; split_ifs; exacts [put_same (k.vowed a rfl) ((c o h).vowed a' e) _, (c o h).vowed a' e]
    · simp only [Board.act, u, (c o h).used]
  | release a =>
    have k := c _ l
    simp only [Board.act, f, k.vowed a rfl, k.counted a rfl]; split
    · split_ifs
      · exact ⟨rfl, fun o h => ⟨(c o h).1, (c o h).2, fun a' e => put_same (k.counted a rfl) ((c o h).counted a' e) _, (c o h).4⟩, _, rfl, rfl⟩
      · exact ⟨rfl, c, none⟩
    · exact ⟨rfl, c, none⟩
  | passes a =>
    simp only [Board.act, v, (c _ l).passes rfl]; split_ifs
    · exact ⟨rfl, fun o h => ⟨(c o h).1, (c o h).2, (c o h).3, (c o h).4⟩, _, rfl, rfl⟩
    · exact ⟨rfl, c, none⟩
  | follow => exact ⟨rfl, fun o h => ⟨(c o h).1, (c o h).2, (c o h).3, (c o h).4⟩, _, rfl, rfl⟩
theorem PrepCell.may (h : PrepCell o b b') (t new) : b'.may bad i o t new = b.may bad i o t new := by
  simp only [Prep.may, h.named, h.fetched]
theorem may_some {t new N} (h : b.may bad i o t new = some N) : b.named o = some (t, N) ∧ (new = false → i ∈ t.S) := by
  obtain ⟨x, e, h⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at h with c
  all_goals cases h
  all_goals obtain ⟨rfl, -, -, m⟩ := ‹_ ∧ _›; exact ⟨e, by simp_all⟩
theorem give_frame {sid new f} (h : o ≠ sid) : PrepCell o b (b.give i sid new f) :=
  ⟨rfl, update_of_ne h .., fun _ _ => by simp [Prep.give, h], fun _ _ => .rfl, fun _ _ => rfl⟩
theorem give_pair (h : PrepCell o b b') (new f) : PrepCell o (b.give i o new f) (b'.give i o new f) :=
  ⟨h.1, by simp only [Prep.give, update_self], fun j w => or_congr_right (h.3 j w), h.4, h.5⟩
theorem join_frame {sid} (h : home sid ≠ o) : PrepCell o b (b.join sid) :=
  ⟨rfl, rfl, fun _ _ => .rfl, fun _ e => or_iff_right fun c => h (c ▸ e), fun _ _ => rfl⟩
theorem join_pair (h : PrepCell o b b') (sid) : PrepCell o (b.join sid) (b'.join sid) :=
  ⟨h.1, h.2, h.3, fun v e => or_congr_right (h.4 v e), h.5⟩
theorem lookup_toss (sid k v) : (b.toss sid k).coins.lookup v = (b.coins.lookup v).or (if v = sid then some k else none) := by
  by_cases e : v = sid
  · simp [Prep.toss, List.lookup_append, e]
  · simp [Prep.toss, List.lookup_append, List.lookup_cons, beq_eq_false_iff_ne.2 e, e]
theorem toss_frame {sid k} (h : home sid ≠ o) : PrepCell o b (b.toss sid k) :=
  ⟨rfl, rfl, fun _ _ => .rfl, fun _ _ => .rfl, fun v e => by rw [lookup_toss, if_neg fun c : v = sid => h (c ▸ e), Option.or_none]⟩
theorem toss_pair (h : PrepCell o b b') (sid k) : PrepCell o (b.toss sid k) (b'.toss sid k) :=
  ⟨h.1, h.2, h.3, h.4, fun v e => by rw [lookup_toss, lookup_toss, h.5 v e]⟩
end Block.Many
