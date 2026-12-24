import RobustTables.Witness.Controls.Rules
import MoulinTables.Witness.Wire.Twice

/-! # Controls: runs under fixed oracles, and the moves ahead of the message -/
noncomputable section
namespace RobustTables.Witness.Controls
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinTables.Witness (made fresh)
open MoulinTables.Wire.Witness.Controls (oracles fixed_booked early_stays fixed_each)
variable {p : Profile} {X : Firm p} {α β : Type}

/-- Fixed functions for all oracles but `H₊`, which the vault draws. -/
structure Fix (X : Firm p) where
  (H : Bytes → Out) (table : (z : Table X.R) → z.Val) (late : (z : X.After) → z.Val) (ahead : (z : X.Ahead) → z.Val)
def Fix.rear (G : Fix X) : (z : (Bytes ⊕ Table X.R) ⊕ X.After) → Two (Two (fun _ => Out) Table.Val) After.Val z
  | .inl z => oracles G.table G.H z | .inr z => G.late z
def Fix.all (G : Fix X) : (z : ((Bytes ⊕ Table X.R) ⊕ X.After) ⊕ X.Ahead) → Two (Two (Two (fun _ => Out) Table.Val) After.Val) Ahead.Val z
  | .inl z => G.rear z | .inr z => G.ahead z
theorem all_lift (G : Fix X) (x : X.Rear α) : fixed G.all (lift x) = fixed G.rear x := fixed_via _ _ _ (fun _ => rfl) x
theorem rear_lift (G : Fix X) (x : With X.R Bytes (fun _ => Out) α) : fixed G.rear (lift x) = fixed (oracles G.table G.H) x := fixed_via _ _ _ (fun _ => rfl) x
/-- The vault as the book meets it. -/
abbrev kept (G : Fix X) (key : Key) := MoulinTables.Wire.Witness.Controls.early (p := p) G.H key

def act (x : X.Move) : X.Player x.Reply := call (R := Two (fun _ => Out) Firm.Move.Reply) (.inr x)
def late (x : X.Step) : X.Player x.Reply := act (.late x)
/-- A call of the book. -/
def plain (x : Call p) : X.Player (x.Reply × Option (Message X.R × Tags)) := late (.call x fun _ => {})
/-- Each end of the program, from the state `s`, meets `P`. -/
def Ends (r : Rules X) (C C' : Finset p.Party) (Q : ℕ) (G : Fix X) (key : Key) (P : α → X.State → Prop) (A : X.Player α) (s : X.State) : Prop :=
  ∀ y ∈ (fixed G.all (runBy r C C' Q key A s)).support, P y.1 y.2
/-- All named points are zero. -/
def Blank (N : Option Item → Option (Named X.R)) : Prop := ∀ y, (N y).getD {} = {}

variable {r : Rules X} {C C' : Finset p.Party} {Q : ℕ} {G : Fix X} {key : Key} {P : β → X.State → Prop} {F : X.Front} {W : X.Held} {V : Vault p} {j : p.Party}
theorem mem_seq {A : X.Player α} {f : α → X.Player β} {s y} : y ∈ (fixed G.all (runBy r C C' Q key (A >>= f) s)).support ↔
    ∃ z ∈ (fixed G.all (runBy r C C' Q key A s)).support, y ∈ (fixed G.all (runBy r C C' Q key (f z.1) z.2)).support := by
  simp only [runBy]; rw [serve_seq, fixed_bind, PMF.mem_support_bind_iff]
theorem run_act (x : X.Move) (s) : runBy r C C' Q key (act x) s = moveBy r C C' Q key x s := serve_call ..
theorem ends_pure {a : β} {s} (h : P a s) : Ends r C C' Q G key P (pure a) s := fun y hy => by
  rw [(PMF.mem_support_pure_iff _ _).1 hy]; exact h
theorem ends_seq {A : X.Player α} {f : α → X.Player β} {s} (h : Ends r C C' Q G key (fun a s => Ends r C C' Q G key P (f a) s) A s) :
    Ends r C C' Q G key P (A >>= f) s := fun y hy => let ⟨z, hz, hy⟩ := mem_seq.1 hy; h z hz y hy
theorem ends_then {T : α → X.State → Prop} {A : X.Player α} {f : α → X.Player β} {s} (h : Ends r C C' Q G key T A s)
    (nx : ∀ a F W V, T a (F, W, V) → Ends r C C' Q G key P (f a) (F, W, V)) : Ends r C C' Q G key P (A >>= f) s := ends_seq fun y hy => nx _ _ _ _ (h y hy)
theorem Ends.mono {P' : β → X.State → Prop} {A : X.Player β} {s} (h : Ends r C C' Q G key P A s) (i : ∀ a s, P a s → P' a s) : Ends r C C' Q G key P' A s :=
  fun y hy => i _ _ (h y hy)
theorem ends_act {x : X.Move} {f : x.Reply → X.Player β} {s}
    (h : ∀ y ∈ (fixed G.all (moveBy r C C' Q key x s)).support, Ends r C C' Q G key P (f y.1) y.2) : Ends r C C' Q G key P (act x >>= f) s :=
  ends_seq fun y hy => h y (run_act x s ▸ hy)
/-- A move with one end. -/
theorem ends_gives {x : X.Move} {f : x.Reply → X.Player β} {s s' a} (e : fixed G.all (moveBy r C C' Q key x s) = .pure (a, s'))
    (h : Ends r C C' Q G key P (f a) s') : Ends r C C' Q G key P (act x >>= f) s := ends_act fun y hy => by
  rw [e] at hy; rw [(PMF.mem_support_pure_iff _ _).1 hy]; exact h

/-! ## Moves after the message -/
/-- The moves after the message that leave the record of batches. -/
def Leaves : X.Step → Prop | .call (.hold ..) _ | .call (.restart _) _ => False | _ => True
theorem fixed_late {x : X.Step} (hx : Leaves x) : fixed G.all (moveBy r C C' Q key (.late x) (F, W, V)) =
    (fixed G.rear (stepBy r C C' Q key x (W, V))).map fun y => (y.1, F, y.2) := by
  have e : fixed G.all ((fun y => (y.1, F, y.2)) <$> lift (stepBy r C C' Q key x (W, V))) =
      (fixed G.rear (stepBy r C C' Q key x (W, V))).map fun y => (y.1, F, y.2) := by rw [fixed_map, all_lift]
  cases x with
  | call x _ => cases x <;> first | exact e | exact hx.elim
  | _ => exact e
theorem ends_late {x : X.Step} {f : x.Reply → X.Player β} (hx : Leaves x)
    (h : ∀ y ∈ (fixed G.rear (stepBy r C C' Q key x (W, V))).support, Ends r C C' Q G key P (f y.1) (F, y.2)) :
    Ends r C C' Q G key P (late x >>= f) (F, W, V) := ends_act fun y hy => by
  rw [fixed_late hx, PMF.mem_support_map_iff] at hy
  obtain ⟨z, hz, rfl⟩ := hy; exact h z hz
/-- A move after the message with one end. -/
theorem late_gives {x : X.Step} {f : x.Reply → X.Player β} (hx : Leaves x) {a W' V'} (e : fixed G.rear (stepBy r C C' Q key x (W, V)) = .pure (a, W', V'))
    (h : Ends r C C' Q G key P (f a) (F, W', V')) : Ends r C C' Q G key P (late x >>= f) (F, W, V) := ends_late hx fun y hy => by
  rw [e] at hy; rw [(PMF.mem_support_pure_iff _ _).1 hy]; exact h
theorem on_hash {z : Wire.Hash X.R} {f : z.Val → X.Player β} (h : Ends r C C' Q G key P (f (G.table (.hash z))) (F, W, V)) :
    Ends r C C' Q G key P (late (.hash z) >>= f) (F, W, V) := late_gives trivial rfl h
/-- The calls that send no message and name no points. -/
def Quiet : Call p → Prop | .key | .nonce .. | .kit .. | .coin _ | .plus .. | .take .. | .close .. | .spend .. => True | _ => False
theorem mem_quiet {x : Call p} {named} (hx : Quiet x) (ha : W.desk.Admits x) {y} :
    y ∈ (fixed G.all (runBy r C C' Q key (late (.call x named)) (F, W, V))).support ↔ ∃ z ∈ (lawWith (kept G key) (Book.step C C' Q x W.desk.book) V).support,
      y = ((z.1.1, none), F, { W with desk := { W.desk with book := z.1.2 } }, z.2) := by
  have al : X.Allows x := by cases x <;> first | trivial | exact hx.elim
  have e (B a) : W.toCore.note named B x a = (⟨{ W.desk with book := B }, W.seen⟩, none) ∧ {y ∈ W.holds | x ≠ .restart y.1} = W.holds := by
    cases x <;> first | exact hx.elim | simp [Core.note, Desk.note]
  rw [late, run_act, fixed_late (by cases x <;> first | trivial | exact hx.elim)]
  simp only [stepBy, step, if_pos (And.intro ha al), fixed_bind, rear_lift, fixed_booked, PMF.mem_support_map_iff, PMF.mem_support_bind_iff, (e _ _).1,
    (e W.desk.book x.refuse).2, fixed_pure, PMF.mem_support_pure_iff]
  exact ⟨fun ⟨_, ⟨z, hz, e⟩, e'⟩ => ⟨z, hz, by rw [← e', e]⟩, fun ⟨z, hz, e⟩ => ⟨_, ⟨z, hz, rfl⟩, e.symm⟩⟩
theorem ends_quiet {x : Call p} {f : x.Reply × Option (Message X.R × Tags) → X.Player β} (hx : Quiet x) (ha : W.desk.Admits x)
    (h : ∀ z ∈ (lawWith (kept G key) (Book.step C C' Q x W.desk.book) V).support,
      Ends r C C' Q G key P (f (z.1.1, none)) (F, { W with desk := { W.desk with book := z.1.2 } }, z.2)) :
    Ends r C C' Q G key P (plain x >>= f) (F, W, V) := ends_seq fun y hy => by obtain ⟨z, hz, rfl⟩ := (mem_quiet hx ha).1 hy; exact h z hz
/-- The ends of List or of a later request that sends a message. -/
theorem ends_sends {x : Call p} {n : Name} {f : x.Reply × Option (Message X.R × Tags) → X.Player β} (hx : listOf x = some (j, n)) (ha : X.Allows x)
    (h : ∀ z ∈ (lawWith (kept G key) (Book.step C C' Q x W.desk.book) V).support, ∃ l chals,
      W.desk.note (fun _ => {}) z.1.2 x z.1.1 = ({ W.desk with book := z.1.2 }, some (j, l, chals)) ∧
      ∀ u ∈ (fixed G.rear (Firm.send C C' (Desk.setting { W.desk with book := z.1.2 } chals) (values key z.2) j l)).support,
        Ends r C C' Q G key P (f (z.1.1, some (⟨l, u.1⟩, u.2))) (F, { W with
          desk := { W.desk with book := z.1.2 }, seen := update W.seen j (update (W.seen j) n (z.1.2.lists j n)), holds := insert (j, n) W.holds }, z.2)) :
    Ends r C C' Q G key P (plain x >>= f) (F, W, V) := ends_late (by cases x <;> first | trivial | simp [listOf] at hx) fun y hy => by
  have ad : W.desk.Admits x := by cases x <;> first | trivial | simp [listOf] at hx
  simp only [stepBy, step, if_pos (And.intro ad ha), fixed_bind, rear_lift, fixed_booked, PMF.mem_support_bind_iff] at hy
  obtain ⟨z, hz, hy⟩ := hy
  obtain ⟨l, chals, e, h⟩ := h z hz
  have s : (fun i c => if (j, n) = (i, c) then z.1.2.lists i c else W.seen i c) = update W.seen j (update (W.seen j) n (z.1.2.lists j n)) := by
    funext i c; by_cases a : i = j <;> by_cases b : c = n <;> simp [a, b, @eq_comm _ j, @eq_comm _ n]
  have t : W.holds ∪ {y | (j, n) = y} = insert (j, n) W.holds := by ext; simp [eq_comm, or_comm]
  simp only [Core.note, e, hx, Option.isSome_some, true_and, Option.some.injEq, s, t, fixed_bind, PMF.mem_support_bind_iff, fixed_pure,
    PMF.mem_support_pure_iff] at hy
  obtain ⟨u, hu, rfl⟩ := hy
  exact h u hu
/-- With no corrupt party, the message is that of the base. -/
theorem send_base {σ o} {l : Label p} {u} (hu : u ∈ (fixed G.rear (Firm.send ∅ C' σ o j l)).support) :
    u.1 ∈ (fixed (oracles G.table G.H) (Wire.send ∅ C' σ o 0 j l)).support := by
  have m (e : Sym2 p.Party) : ¬ Meets ∅ e := by simp [Meets]
  simp only [Firm.send, padsAt, fixed_bind, rear_lift, PMF.mem_support_bind_iff, fixed_pure, PMF.mem_support_pure_iff, if_neg (m _)] at hu
  obtain ⟨s, hs, _, ⟨π, hπ, _, -, rfl⟩, a, ha, b, hb, _, -, rfl⟩ := hu
  simp only [Wire.send, fixed_bind, PMF.mem_support_bind_iff, fixed_pure, PMF.mem_support_pure_iff, sdiff_empty]
  exact ⟨s, hs, π, hπ, a, ha, b, hb, rfl⟩

theorem step_act {B : Book p} (h : B.key = some key.pub) (x : Call p) : Book.step C C' Q x B = B.act C C' Q key.pub x := by simp only [Book.step, h]
theorem key_ends (hk : KeyTest key.2) {y} : y ∈ (fixed G.all (runBy r C C' Q key (plain .key) ({}, {}, V))).support ↔
    y = ((some key.pub, none), {}, { desk := { book := { key := some key.pub, keyed := True } } }, V) := by
  refine (mem_quiet (x := .key) trivial trivial).trans ?_
  simp only [Book.step, if_neg id, mem_lawWith_map, early_stays .key rfl, Vault.answer, if_pos hk, pure, PMF.mem_support_pure_iff, exists_eq_left, exists_eq_left']
theorem kit_ends {κ known y} (h : W.desk.book.key = some key.pub ∧ .kit κ ∉ W.desk.book.made) :
    y ∈ (fixed G.all (runBy r C C' Q key (plain (.kit κ known)) (F, W, V))).support ↔ ∃ z ∈ (Vault.answer key (.kit κ known) V).support,
      y = ((some z.1, none), F, { W with desk := { W.desk with book := made (.kit κ) W.desk.book } }, z.2) := by
  refine (mem_quiet (x := .kit κ known) trivial trivial).trans ?_
  simp only [step_act h.1, Book.act, if_neg h.2, mem_lawWith_map, early_stays (.kit κ known) rfl]
  exact ⟨fun ⟨_, ⟨y, hy, e⟩, e'⟩ => ⟨y, hy, by rw [e', ← e]; rfl⟩, fun ⟨y, hy, e⟩ => ⟨_, ⟨y, hy, rfl⟩, by rw [e]; rfl⟩⟩
theorem nonce_ends {a known y} (h : W.desk.book.key = some key.pub ∧ .attempt a ∉ W.desk.book.made) :
    y ∈ (fixed G.all (runBy r C C' Q key (plain (.nonce a known)) (F, W, V))).support ↔ ∃ z ∈ (Vault.answer key (.nonce a known) V).support,
      y = ((some z.1, none), F, { W with desk := { W.desk with book := made (.attempt a) W.desk.book } }, z.2) := by
  refine (mem_quiet (x := .nonce a known) trivial trivial).trans ?_
  simp only [step_act h.1, Book.act, if_neg h.2, mem_lawWith_map, early_stays (.nonce a known) rfl]
  exact ⟨fun ⟨_, ⟨y, hy, e⟩, e'⟩ => ⟨y, hy, by rw [e', ← e]; rfl⟩, fun ⟨y, hy, e⟩ => ⟨_, ⟨y, hy, rfl⟩, by rw [e]; rfl⟩⟩
theorem on_coin {n f} (h : W.desk.book.key = some key.pub ∧ .coin n ∉ W.desk.book.made) (nx : ∀ a V', V'.kits = V.kits → V'.nonces = V.nonces →
      Ends r C C' Q G key P (f a) (F, { W with desk := { W.desk with book := made (.coin n) W.desk.book } }, V')) :
    Ends r C C' Q G key P (plain (.coin n) >>= f) (F, W, V) := ends_quiet trivial trivial fun y hy => by
  simp only [step_act h.1, Book.act, if_neg h.2] at hy
  obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
  simp only [early_stays (.coin n) rfl, Vault.answer, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff] at hz
  obtain ⟨_, -, rfl⟩ := hz
  refine nx _ _ ?_ ?_ <;> rfl
theorem on_take {a f} (h : W.desk.book.key = some key.pub ∧ (j, a) ∈ W.desk.committed ∧ W.desk.book.mark j (.attempt a) = some .waits ∧ a ∈ W.desk.book.committed)
    (nx : ∀ y, Ends r C C' Q G key P (f y) (F, { W with desk := { W.desk with book := { W.desk.book.setMarks j
      (update (W.desk.book.mark j) (.attempt a) (some .free)) with took := update W.desk.book.took j (update (W.desk.book.took j) a 0) } } }, V)) :
    Ends r C C' Q G key P (plain (.take j a 0) >>= f) (F, W, V) := ends_quiet trivial h.2.1 fun y hy => by
  simp only [step_act h.1, Book.act, if_pos h.2.2] at hy
  rw [mem_lawWith_pure.1 hy]; exact nx _

/-! ## Moves ahead of the message -/
theorem on_name {y f} (h : F.names y = none ∧ ∀ z ∈ y, z ∈ W.desk.book.made) (nx : ∀ n, Ends r C C' Q G key P (f ())
      ({ F with names := update F.names y (some {}), points := n }, W, V)) : Ends r C C' Q G key P (act (.name y {} 0) >>= f) (F, W, V) :=
  ends_gives (by simp only [moveBy, Firm.move, Front.note, if_pos h]; rfl) (nx _)
theorem on_lock {b f} (h : F.MayLock C j b) (nx : ∀ t m, Ends r C C' Q G key P (f (some t)) ({ F.move j b .locked with formed := m }, W, V)) :
    Ends r C C' Q G key P (act (.lock j b) >>= f) (F, W, V) := ends_act fun y hy => by
  simp only [moveBy, if_pos h, fixed_bind, PMF.mem_support_bind_iff, fixed_pure, PMF.mem_support_pure_iff] at hy
  obtain ⟨_, -, _, -, rfl⟩ := hy
  exact nx _ _
theorem on_ready {b f} (h : F.stage j b = .locked ∧ b ∉ F.spoiled) (nx : Ends r C C' Q G key P (f ()) ({ F.move j b .ready with live := insert b F.live }, W, V)) :
    Ends r C C' Q G key P (act (.ready j b) >>= f) (F, W, V) := ends_gives (by simp only [moveBy, Firm.move, Front.note, if_pos h]; rfl) nx
theorem on_pass {b K f} (h : F.stage j b = .ready ∧ K ⊆ (X.attempts b).toFinset ∧ (r.oneSet → ∀ K' ∈ F.chosen b, K' = K))
    (nx : Ends r C C' Q G key P (f ()) ({ F.move j b .passed with chosen := update F.chosen b (some K) }, W, V)) :
    Ends r C C' Q G key P (act (.pass j b K) >>= f) (F, W, V) := ends_gives (by simp only [moveBy, if_pos (Or.inl h)]; rfl) nx
theorem on_hold {y f} (h : MayHoldBy r F j y ∧ W.desk.book.key = some key.pub ∧ j ∈ p.preparers \ C ∧ y ∈ W.desk.book.made ∧ W.desk.book.mark j y = none)
    (zero : Blank F.names ∧ Blank W.desk.named) (nx : ∀ N, Blank N → Ends r C C' Q G key P (f ()) (F, { W with desk := { W.desk with
      book := W.desk.book.setMarks j (update (W.desk.book.mark j) y (some (fresh y))), named := N } }, V)) :
    Ends r C C' Q G key P (act (.hold j y) >>= f) (F, W, V) := by
  refine ends_gives ?_ (nx (fun k => if k = none ∨ k = some y then some ((W.desk.named k).getD (F.at' k)) else W.desk.named k) fun k => ?_)
  · have e : fixed (oracles G.table G.H) (booked C Q key C' (.hold j y) (W.desk, V)) =
        .pure (((), W.desk.book.setMarks j (update (W.desk.book.mark j) y (some (fresh y)))), V) := by
      rw [fixed_booked, step_act h.2.1]; simp only [Book.act, if_pos h.2.2]; cases y <;> rfl
    simp only [moveBy, if_pos h.1, step, Desk.Admits, Allows, and_self, if_true, fixed_map, all_lift, fixed_bind, rear_lift, e, PMF.pure_bind]
    simp [Core.note, Desk.note, Book.setMarks, fixed_pure, PMF.pure_map]
  · dsimp only
    split_ifs
    · rw [show F.at' k = {} from zero.1 k]; exact zero.2 k
    · exact zero.2 k
theorem on_commit {a f} (h : MayHoldBy r F j (.attempt a) ∧ W.desk.Waits j a) (hk : W.desk.book.key = some key.pub)
    (first : .attempt a ∈ W.desk.book.made ∧ a ∉ W.desk.book.committed ∧ W.desk.book.tries < Q ∧ ((W.desk.at' (some (.attempt a))).split C' a).Sums C a)
    (nx : Ends r C C' Q G key P (f (some (if j ∈ members a then some (F.formed j a) else none))) (F, { W with desk := { W.desk with
      book := { W.desk.book with committed := insert a W.desk.book.committed, tries := W.desk.book.tries + 1 }
      committed := insert (j, a) W.desk.committed } }, V)) : Ends r C C' Q G key P (act (.commit j a) >>= f) (F, W, V) := by
  refine ends_gives ?_ nx
  have e : fixed (oracles G.table G.H) (booked C Q key C' (.commit a ((W.desk.at' (some (.attempt a))).split C' a)) (W.desk, V)) =
      .pure ((some 0, { W.desk.book with committed := insert a W.desk.book.committed, tries := W.desk.book.tries + 1 }), V) := by
    rw [fixed_booked, step_act hk]; simp only [Book.act, if_pos first]; exact PMF.pure_bind _ _
  simp only [moveBy, if_pos h, fixed_bind, all_lift, rear_lift, e, PMF.pure_bind, Set.mem_insert_iff, true_or, if_true]; rfl
/-- The Commit of a further party. -/
theorem on_commit' {a f} (h : MayHoldBy r F j (.attempt a) ∧ W.desk.Waits j a) (hk : W.desk.book.key = some key.pub) (again : a ∈ W.desk.book.committed)
    (nx : Ends r C C' Q G key P (f (some (if j ∈ members a then some (F.formed j a) else none)))
      (F, { W with desk := { W.desk with committed := insert (j, a) W.desk.committed } }, V)) : Ends r C C' Q G key P (act (.commit j a) >>= f) (F, W, V) := by
  refine ends_gives ?_ nx
  have e : fixed (oracles G.table G.H) (booked C Q key C' (.commit a ((W.desk.at' (some (.attempt a))).split C' a)) (W.desk, V)) =
      .pure ((none, W.desk.book), V) := by
    rw [fixed_booked, step_act hk]; simp only [Book.act, again, not_true, false_and, and_false, if_false]; rfl
  simp only [moveBy, if_pos h, fixed_bind, all_lift, rear_lift, e, PMF.pure_bind, again, if_true]; rfl
theorem on_audit {a f} (h : F.Audits j a ∧ j ∈ members a) (nx : Ends r C C' Q G key P (f (some ((F.formed j a).1,
      claimed C' (F.at' (some (.attempt a))) a (V.nonces a).x (V.nonces a).mask (G.ahead (.inr a)) j))) (F, W, V)) :
    Ends r C C' Q G key P (act (.audit j a) >>= f) (F, W, V) := ends_gives (by simp only [moveBy, Firm.move, if_pos h]; rfl) nx

end RobustTables.Witness.Controls
