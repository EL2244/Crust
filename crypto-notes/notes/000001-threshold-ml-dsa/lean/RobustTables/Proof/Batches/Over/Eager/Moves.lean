import RobustTables.Proof.Batches.Over.Eager.Keeps

/-! # The moves of the translator that draw no secret -/
noncomputable section
namespace RobustTables.Batch.Over.Early
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
open MoulinTables.Run.Local (leaves_bind leaves_true leaves_seq leaves_map leaves_map' leaves_ite leaves_via)
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')}
  {X : Rules F C C'} {N : ℕ} {g : Fns Y E} {key : Key} {α β : Type}

/-- The copy keeps the drawn pieces, the key and its records. -/
def Still (s s' : Copy Y E) : Prop := s'.rounds = s.rounds ∧ s'.key = s.key ∧ Stands s.func s'.func
theorem Still.refl (s : Copy Y E) : Still s s := ⟨rfl, rfl, fun _ => id⟩
theorem still_engOn (h : Hashes E) (s : Copy Y E) (c : E.Call) : ∀ a ∈ (engOn X h s c).support, Still s a.2 := by
  intro a m
  obtain ⟨b, m₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain ⟨r, m₂, rfl⟩ := (PMF.mem_support_map_iff ..).1 m₁
  refine ⟨rfl, rfl, lawWith_inv (Inv := Stands s.func) (fun z f i r m n e => i n ?_) _ (fun _ => id) r m₂⟩
  rcases z with (u | z) | z
  · exact fixed_leaves (stands_user X.profile u f) _ r m n e
  · exact fixed_leaves (stands_adversary matching z f) _ r m n e
  · rwa [(PMF.mem_support_pure_iff ..).1 m] at e
variable (N g key) in
/-- The code makes no item, and its results meet the test. -/
def Safe (c : Relay Y E α) (P : α → Prop) : Prop := ∀ w, ∀ a ∈ (runR N g key c w).support, P a.1 ∧ Calm w.2.1.desk.book a.2.2.1.desk.book
namespace Safe
variable {P : α → Prop} {J : β → Prop}
theorem pure {a : α} (h : P a) : Safe N g key (Pure.pure a) P := fun w r m => by
  rw [(PMF.mem_support_pure_iff ..).1 m]; exact ⟨h, Calm.refl _⟩
theorem bind {c : Relay Y E β} {f : β → Relay Y E α} (h : Safe N g key c J) (h' : ∀ b, J b → Safe N g key (f b) P) : Safe N g key (c >>= f) P := by
  intro w a m
  rw [runR_bind] at m
  obtain ⟨b, m₁, m₂⟩ := (PMF.mem_support_bind_iff ..).1 m
  have := h' _ (h w b m₁).1 _ a m₂
  exact ⟨this.1, (h w b m₁).2.trans this.2⟩
theorem map {c : Relay Y E β} {f : β → α} (h : Safe N g key c J) (h' : ∀ b, J b → P (f b)) : Safe N g key (f <$> c) P := by
  rw [map_eq_pure_bind]; exact h.bind fun b j => pure (h' b j)
theorem ite {c : Prop} [Decidable c] {x y : Relay Y E α} (h : Safe N g key x P) (h' : Safe N g key y P) : Safe N g key (if c then x else y) P := by
  split_ifs <;> assumption
theorem elim {o : Option β} {x : Relay Y E α} {y : β → Relay Y E α} (h : Safe N g key x P) (h' : ∀ b, Safe N g key (y b) P) :
    Safe N g key (o.elim x y) P := by cases o; exacts [h, h' _]
theorem relay (x : Y.firm.Move) (h : ∀ y n, x = .late (.call y n) → Idle y) : Safe N g key (relay (E := E) x) fun _ => True := fun w a m => by
  rw [runR_relay] at m; exact ⟨trivial, fixed_leaves (calm_move x h w) _ a m⟩
theorem own (z : Y.firm.Early) : Safe N g key (RobustTables.own (V := Own.Val (E := E)) (.inr z)) fun _ => True := fun w a m => by
  rw [runR_own] at m; rw [(PMF.mem_support_pure_iff ..).1 m]; exact ⟨trivial, Calm.refl _⟩
theorem sample (μ : PMF α) : Safe N g key (Common.sample μ : Relay Y E α) fun _ => True := fun w a m => by
  rw [runR_sample] at m; obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact ⟨trivial, Calm.refl _⟩
theorem engine (s : Copy Y E) (c : E.Call) : Safe N g key (s.engine X c) fun r => Still s r.2 := fun w a m => by
  rw [runR_engine] at m; obtain ⟨b, m₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact ⟨still_engOn _ s c b m₁, Calm.refl _⟩
theorem each {n : ℕ} {f : Fin n → Relay Y E α} (h : ∀ i, Safe N g key (f i) fun _ => True) : Safe N g key (Common.each n f) fun _ => True := by
  induction n with
  | zero => exact pure trivial
  | succ n ih => exact (h 0).bind fun _ _ => (ih fun i => h i.succ).bind fun _ _ => pure trivial
theorem mapM {l : List β} {f : β → Relay Y E α} (h : ∀ b, Safe N g key (f b) fun _ => True) : Safe N g key (l.mapM f) fun _ => True := by
  induction l with
  | nil => exact pure trivial
  | cons b l ih => rw [List.mapM_cons]; exact (h b).bind fun _ _ => ih.bind fun _ _ => pure trivial
theorem forM {l : List β} {f : β → Relay Y E Unit} (h : ∀ b, Safe N g key (f b) fun _ => True) : Safe N g key (l.forM f) fun _ => True := by
  induction l with
  | nil => exact pure trivial
  | cons b l ih => exact (h b).bind fun _ _ => ih
end Safe

theorem safe_remake (A a j) (c : Y.firm.Claimed) : Safe N g key (remake (fun z => relay (E := E) (.ask z)) A a j c) fun _ => True := by
  have ask (z : Y.firm.Early) : Safe N g key (relay (E := E) (.ask z)) fun _ => True := Safe.relay _ (by rintro _ _ ⟨⟩)
  unfold remake
  refine Safe.bind (ask _) fun _ _ => ?_
  refine Safe.bind (J := fun _ => True) (Safe.each fun l => ?_) fun _ _ => .pure trivial
  split_ifs
  exacts [ask (.pad ..), .pure trivial]
theorem safe_moved (s : Copy Y E) (x : Y.firm.Move) (h : Stays x) : Safe N g key (s.moved x) fun r => Still s r.2 := by
  have same := Still.refl s
  have plain (y : Y.firm.Move) (i : ∀ z n, y = .late (.call z n) → Idle z) :
      Safe N g key ((fun r => (some r, s.note y)) <$> relay (E := E) y) fun r => Still s r.2 := (Safe.relay y i).map fun _ _ => same
  cases x with
  | ask z =>
    cases z with
    | leaf a j t m => exact Safe.map (J := fun _ => True) (.elim (.own _) fun _ => .pure trivial) fun _ _ => same
    | root b j l => exact (Safe.own _).map fun _ _ => same
    | _ => exact plain _ (by rintro _ _ ⟨⟩)
  | pass j b K => exact .ite ((Safe.relay _ (by rintro _ _ ⟨⟩)).map fun _ _ => same) (.pure same)
  | hold j y => exact .ite ((Safe.relay _ (by rintro _ _ ⟨⟩)).map fun _ _ => same) (.pure same)
  | commit j a => exact (Safe.relay _ (by rintro _ _ ⟨⟩)).map fun r _ => by dsimp only; cases r.join <;> exact same
  | audit j a =>
    refine (Safe.relay _ (by rintro _ _ ⟨⟩)).bind fun r _ => .elim (.pure same) fun y => Safe.map (J := fun _ => True) ?_ fun _ _ => same
    exact safe_remake _ _ _ _
  | late y =>
    refine plain _ ?_
    rintro z n ⟨⟩
    cases z <;> first | trivial | exact h.elim
  | _ => exact plain _ (by rintro _ _ ⟨⟩)
theorem safe_move (s : Copy Y E) (x : Turn Y E) (h : (∀ n, x ≠ .key n) ∧ (∀ rid S, x ≠ .read rid S) ∧ ∀ j t, x ≠ .start j t) :
    Safe N g key (s.move X x) fun r => Still s r.2 := by
  have same := Still.refl s
  cases x with
  | hash z => exact .engine s _
  | key n => exact (h.1 n rfl).elim
  | read rid S => exact (h.2.1 rid S rfl).elim
  | start j t => exact (h.2.2 j t rfl).elim
  | fix k marks beside => exact .ite (.pure same) ((Safe.engine s _).map fun _ e => e)
  | draw j => exact .ite (.pure same) ((Safe.engine s _).map fun r e => by dsimp only; split <;> exact e)
  | post j n z =>
    refine (Safe.engine s _).bind fun r e => ?_
    split
    · exact .ite ((Safe.mapM fun _ => (Safe.sample _).map fun _ _ => trivial).bind fun _ _ => (Safe.own _).bind fun _ _ => .pure e) (.pure e)
    · exact .pure e
  | collect j n =>
    refine .elim (.pure same) fun ⟨rid, o⟩ => .ite ((Safe.engine s _).bind fun r e => ?_) (.pure same)
    split
    · refine Safe.bind (J := fun _ => True) (Safe.forM fun a => ?_) fun _ _ => (Safe.relay _ (by rintro _ _ ⟨⟩)).bind fun _ _ => (Safe.relay _ (by rintro _ _ ⟨⟩)).bind fun _ _ => .pure e
      exact (Safe.relay _ (by rintro _ _ ⟨⟩)).bind fun _ _ => (Safe.relay _ (by rintro _ _ ⟨⟩)).bind fun _ _ => Safe.relay _ (by rintro _ _ ⟨⟩)
    · exact .pure e
  | cover a => exact .pure same
  | move y =>
    show Safe N g key (if Stays y then _ else _) _
    split_ifs with e
    exacts [safe_moved s y e, .pure same]

/-- A key that shows stands in the book. -/
theorem key_shows (n) (w : Y.firm.State) :
    Leaves (fun r => r.1.1 ≠ none → r.2.2.1.desk.book.key ≠ none) (Firm.move C C'.1 N key (.late (.call .key n)) w) := by
  obtain ⟨G, W, V⟩ := w
  have b : Leaves (fun r => r.1 ≠ none → r.2.key ≠ none) (Book.step C C'.1 N .key W.desk.book) := by
    unfold Book.step
    split
    · rename_i e; exact fun _ => by show W.desk.book.key ≠ none; rw [e]; nofun
    · exact leaves_ite (fun h => absurd rfl h) (leaves_map _ fun _ => id)
  simp only [Firm.move, step]
  refine leaves_map' (J := fun r => r.1.1 ≠ none → r.2.1.desk.book.key ≠ none) (leaves_lift (leaves_ite ?_ fun h => absurd rfl h)) fun _ h => h
  exact leaves_bind (leaves_lift (leaves_serve b _ _)) fun a h => h
/-- The state of the right side. Items are made under names that have appeared alone. -/
def Inv (r : Right Y E) : Prop := (r.1.key ≠ none → r.2.2.1.desk.book.key ≠ none) ∧
  ∀ y ∈ r.2.2.1.desk.book.made, ∃ rid S a, (r.1.rounds rid S).isSome ∧ Y.At rid S a y
/-- What a move keeps that is neither a read nor a start. -/
theorem right_keeps (x : Turn Y E) (h : (∀ rid S, x ≠ .read rid S) ∧ ∀ j t, x ≠ .start j t) (r : Right Y E) : ∀ a ∈ (right X N g key x r).support,
    a.2.1.rounds = r.1.rounds ∧ Stands r.1.func a.2.1.func ∧ (Inv r → Inv a.2) := by
  intro a m₀
  obtain ⟨b, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 m₀
  clear m₀
  by_cases e : ∀ n, x ≠ .key n
  · obtain ⟨⟨u, v, z⟩, c⟩ := safe_move r.1 x ⟨e, h⟩ r.2 b m
    exact ⟨u, z, fun i => ⟨fun k => c.2 (i.1 (v ▸ k)), fun y hy => u ▸ i.2 y (c.1 ▸ hy)⟩⟩
  push Not at e
  obtain ⟨n, rfl⟩ := e
  simp only [Copy.move, runR_ite] at m
  split_ifs at m
  · rw [(PMF.mem_support_pure_iff ..).1 m]; exact ⟨rfl, fun _ => id, id⟩
  rw [runR_bind, ideal', runR_map] at m
  obtain ⟨_, m₂, m₃⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨k, m₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 m₂
  have c₁ := (Safe.relay (.late (.call .key fun _ => {})) (by rintro _ _ ⟨⟩; trivial) _ k m₁).2
  have shows := fixed_leaves (key_shows (C := C) (C' := C') (N := N) (key := key) _ r.2) g.right k (by rwa [runR_relay] at m₁)
  obtain ⟨⟨u, v⟩, c₂⟩ := Safe.bind (P := fun z : Option Public × Copy Y E => z.2 = { r.1 with keyed := True, key := k.1.1 } ∧ True)
    (Safe.relay (.name none (n k.1.1) 0) (by rintro _ _ ⟨⟩)) (fun _ _ => .pure ⟨rfl, trivial⟩) _ b m₃
  dsimp only
  rw [u]
  exact ⟨rfl, fun _ => id, fun i => ⟨fun h => c₂.2 (shows h), fun y hy => i.2 y ((c₁.trans c₂).1 ▸ hy)⟩⟩

end RobustTables.Batch.Over.Early
