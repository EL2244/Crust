import MoulinUnaided.Requests.Many.Proof.Moves
/-! # The reduction reads the sums of complete rounds alone, and its counts -/
noncomputable section
namespace MoulinUnaided.Lists.Keys
open Common Common.Threshold Common.Channels Moulin Classical Function Many
open IdealSigner (Oracle)
variable {G : ℕ} {Q : Caps} {α β : Type} {u : Seen G Q} {i n : ℕ}
/-- The attempts whose sums the move reads. -/
def reads : Move (many G Q) → Opened
  | .ideal _ (.inr (.inr (.sum a))) => {y | a.1.sid = y.1 ∧ a.1.attempt = some y.2}
  | _ => ∅
/-- Each result names all attempts whose sums were read on the way. -/
def Declares (P : α → Opened) : Prog (Move (many G Q)) Move.Reply α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Declares P (k b)
  | .ask x k => ∀ r, Leaves (reads x ⊆ P ·) (k r) ∧ Declares P (k r)
/-- The attempts of the rounds for which each honest signer has sent. -/
def complete (u : Seen G Q) : Opened := {y | ∃ (ρ : Round) (S : Finset ℕ), ρ.order.sid = y.1 ∧ ρ.order.msg = y.2.2 ∧ (honest u.log.Corrupt S).Nonempty ∧
  ∀ j ∈ honest u.log.Corrupt S, (u.board.sent (.inr ρ, S) j).isSome}
def reading (x : Move (many G Q)) : Bool := decide (reads x ≠ ∅)
theorem Declares.none {P : α → Opened} {p : Outer G Q α} (c : p.Calls reading 0) : Declares P p := by
  induction p with
  | ret => trivial
  | draw d k ih => exact fun b => ih b (c b)
  | ask x k ih =>
    have e : reads x = ∅ := by simpa [reading] using c.1
    exact fun r => ⟨Leaves.of_forall (fun _ => e ▸ Set.empty_subset _) _, ih r (by simpa using c.2 r)⟩
theorem Declares.bind {P₁ : α → Opened} {P : β → Opened} {p : Outer G Q α} {k : α → Outer G Q β} (d : Declares P₁ p)
    (h : ∀ a, Leaves (P₁ a ⊆ P ·) (k a) ∧ Declares P (k a)) : Declares P (p >>= k) := by
  induction p with
  | ret a => exact (h a).2
  | draw e f ih => exact fun b => ih b (d b)
  | ask x f ih => exact fun r => ⟨(d r).1.bind fun a s => (h a).1.mono fun _ t => s.trans t, ih r (d r).2⟩
theorem Declares.map {P₁ : α → Opened} {P : β → Opened} {p : Outer G Q α} (f : α → β) (d : Declares P₁ p) (h : ∀ a, P₁ a ⊆ P (f a)) :
    Declares P (f <$> p) := d.bind fun a => ⟨h a, trivial⟩
theorem calls_turns {c : Move (many G Q) → Bool} {V : Type} {f : Slot → Unit → Outer G Q (List V × Unit)} {k : ℕ} (h : ∀ a, (f a ()).Calls c k) (l : List Slot) :
    (turns f l ()).Calls c (k * l.length) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact .bind_le (h a) (fun _ => .bind ih fun _ => .pure _ 0) (by simp [Nat.mul_succ]; omega)
section
variable {c : Move (many G Q) → Bool} {b : ℕ} (hs : ∀ i k x, (c (.step i k x)).toNat ≤ b) (hh : (c (.ideal none (.inr (.inr .heads)))).toNat ≤ b)
include hs hh
theorem calls_pushed (k x) : (pushed (G := G) (Q := Q) i k x).Calls c (2 * b) :=
  .bind_le (a := b) ⟨hs .., fun _ => trivial⟩ (fun _ => .bind (a := b) ⟨hh, fun _ => trivial⟩ fun _ => .pure _ 0) (by omega)
theorem calls_step' (X) : (u.step i n X).Calls c (64 * b) := by
  have ro (o : Order) (x y) : (u.round i n o x y).Calls c (64 * b) := .bind_le (calls_turns (fun _ => (calls_pushed hs hh ..).map) _)
    (fun _ => .pure _ 0) (by have := o.once.length_le_card; simp at this; nlinarith)
  have as (x) : (u.aside i n x).Calls c (64 * b) := .bind_le (calls_pushed hs hh ..) (fun _ => .pure _ 0) (by omega)
  unfold Seen.step
  split
  · split_ifs; exacts [ro .., trivial]
  · rename_i c _; cases plain c; exacts [trivial, as _]
  · exact as _
  · cases u.orders i n; exacts [trivial, ro ..]
end
theorem cheap (G Q) : Light Move.isOracle Move.isOracle (listHost (G := G) (Q := Q)) 1 64 := by
  have all {c : Move (many G Q) → Bool} {a b : ℕ} (ha : ∀ z, (c (.oracle z)).toNat ≤ a) (hb : ∀ y, y.isOracle = false → (c y).toNat ≤ b)
      (x) (h : x.isOracle = true → a ≤ 64 * b) (u : Seen G Q) : (listHost x u).Calls c (64 * b) := by
    have p (y) (e : y.isOracle = false) : (pass y).Calls c b := ⟨hb y e, fun _ => trivial⟩
    rcases x with z | ⟨i, n, X⟩ | i | ⟨k, y | y | y⟩ <;> simp only [listHost]
    · exact .map ⟨(ha z).trans (h rfl), fun _ => trivial⟩
    · exact .ite (calls_step' (fun _ _ _ => hb _ rfl) (hb _ rfl) X).map trivial
    · trivial
    · exact (p _ rfl).map.mono (by omega)
    · trivial
    refine .ite (.map ?_) trivial
    unfold Seen.look
    split
    · exact .ite ((p _ rfl).map.mono (by omega)) trivial
    · rename_i ρ S
      refine .ite (.bind_le (calls_turns (fun _ => (p _ rfl).map) _) (fun _ => .pure _ 0) ?_) trivial
      have := (ρ.order.once.filter (· ∈ ρ.alive)).length_le_card; simp only [Fintype.card_prod, Fintype.card_fin] at this; nlinarith
    · exact (p _ rfl).map.mono (by omega)
    · exact (p _ rfl).map.mono (by omega)
    · trivial
  refine ⟨fun x h => (by cases x <;> first | exact ⟨.oracle _, id, rfl, fun _ => rfl⟩ | cases h), fun x s => ?_,
    fun x s => all (a := 0) (b := 1) (fun _ => le_rfl) (fun _ _ => Bool.toNat_le _) x (fun _ => Nat.zero_le _) s⟩
  cases e : x.isOracle
  · exact (all (a := 1) (b := 0) (fun _ => le_rfl) (fun y h => by simp [h]) x (fun h => nomatch e.symm.trans h) s).mono (by omega)
  · cases x <;> first | exact .map (.call_one _) | cases e
theorem declares_sums {T : Opened} {ρ : Round} (h : ∀ a, reads (G := G) (Q := Q) (.ideal none (.inr (.inr (.sum (ρ.single a))))) ⊆ T) (l : List Slot) :
    Declares (fun _ => T) (turns (fun a _ => (fun v => ([v.join.getD 0], ())) <$>
      pass (G := G) (Q := Q) (.ideal none (.inr (.inr (.sum (ρ.single a)))))) l ()) := by
  induction l with
  | nil => trivial
  | cons b l ih =>
    rw [turns]
    exact .bind (P₁ := fun _ => T) (fun _ => ⟨h b, trivial⟩) fun _ => ⟨.of_forall (fun _ => .rfl) _, .bind ih fun _ => ⟨.rfl, trivial⟩⟩
attribute [local irreducible] turns in
theorem grows (x) (u : Seen G Q) : Leaves (fun r => complete u ⊆ complete r.2) (listHost x u) ∧ Declares (fun r => complete r.2) (listHost x u) := by
  have keep {u' : Seen G Q} (c : u'.log.Corrupt = u.log.Corrupt) (s : ∀ p j, (u.board.sent p j).isSome → (u'.board.sent p j).isSome) :
      complete u ⊆ complete u' := fun _ ⟨ρ, S, a, b, d, e⟩ => ⟨ρ, S, a, b, c ▸ d, fun j m => s _ _ (e j (c ▸ m))⟩
  have z (y : Move (many G Q)) (e : reads y = ∅) : (pass y).Calls reading 0 := .call_zero (o := reading) (by simp [reading, e]) 0
  rcases x with y | ⟨i, n, X⟩ | i | ⟨k, y | y | y⟩ <;> simp only [listHost]
  · exact ⟨fun _ => .rfl, .none (z _ rfl).map⟩
  · split_ifs
    swap; · exact ⟨.rfl, trivial⟩
    refine ⟨.map _ (Leaves.mono (P := fun r => ∀ p j, (u.board.sent p j).isSome → (r.2.board.sent p j).isSome) ?_ fun r h => keep corrupt_add h),
      .none (calls_step' (b := 0) (fun _ _ _ => by simp [reading, reads]) (by simp [reading, reads]) X).map⟩
    have ro (o x y) : Leaves (fun r => ∀ p j, (u.board.sent p j).isSome → (r.2.board.sent p j).isSome) (u.round i n o x y) := by
      refine leaves_then fun ⟨l, _⟩ => ?_
      show ∀ p j, _ → _
      split
      · exact fun _ _ => id
      rename_i q _
      intro p j h
      have (B : Board rounds') (e : B.sent = u.board.sent) : ((B.act u.log.Corrupt i (.send q 0)).2.sent p j).isSome := by
        by_cases c : rounds'.Member i q ∧ B.sent q i = none
        swap; · rwa [send_no c, e]
        rw [send_yes c, put_no, e]; exacts [h, fun d => by rw [d.1, d.2, ← e, c.2] at h; cases h]
      cases follows l <;> exact this _ rfl
    unfold Seen.step
    split
    · split_ifs; exacts [ro .., fun _ _ => id]
    · generalize plain _ = z; cases z; exacts [fun _ _ => id, leaves_then fun _ _ _ => id]
    · exact leaves_then fun _ _ _ => id
    · cases u.orders i n; exacts [fun _ _ => id, ro ..]
  · exact ⟨.rfl, trivial⟩
  · exact ⟨fun _ => .rfl, .none (z _ rfl).map⟩
  · exact ⟨.rfl, trivial⟩
  split_ifs
  swap; · exact ⟨.rfl, trivial⟩
  unfold Seen.look
  split
  · split_ifs with a
    exacts [⟨fun _ => .rfl, .none (z _ (by simp [reads, a])).map.map⟩, ⟨.rfl, trivial⟩]
  · rename_i ρ S
    dsimp only; split_ifs with a
    swap; · exact ⟨.rfl, trivial⟩
    rw [bind_pure_comp, Functor.map_map]
    refine ⟨.map _ (.of_forall (fun _ => Set.Subset.refl (complete u)) _), .map _ (P₁ := fun _ => complete u) ?_ fun _ => Set.Subset.refl (complete u)⟩
    refine declares_sums (fun b => ?_) _
    rintro ⟨_, _, _⟩ ⟨h, ⟨⟩⟩
    refine ⟨ρ, S, h, rfl, a.2, ?_⟩
    by_contra c; simp only [Board.look, Channels.total, if_neg c] at a; cases a.1
  · exact ⟨fun _ => .rfl, .none (z _ rfl).map.map⟩
  · exact ⟨fun _ => .rfl, .none (z _ rfl).map.map⟩
  · exact ⟨keep rfl fun _ _ => by cases y <;> exact id, trivial⟩
end MoulinUnaided.Lists.Keys
