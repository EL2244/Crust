import MoulinTables.Proof.Engine.Digest.Three.Book
import MoulinTables.Proof.Engine.Digest.Three.Ok
import MoulinTables.Proof.Engine.Digest.Three.Plain

/-! # Digests in three rounds: honest calls lie in the class, and their trees are few -/
set_option linter.unusedSectionVars false
noncomputable section
namespace MoulinTables.Run.Hashing
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Opened Common.Prog Forest
open _root_.MoulinTables.Run.Frame Digests Digest
open MoulinTables.Run.Local (leaves_map leaves_map' leaves_seq leaves_ite leaves_bind leaves_via)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} {L : Layers V} {G : Digests L} {α β : Type}

/-! ## Numbers of trees -/
theorem trees_one {T : Type} (t : T) (f : Forest T) : (one t f).trees.length = f.trees.length + 1 := by simp [one, Forest.trees]
theorem trees_pile {T : Type} (l : List T) (f : Forest T) : (pile l f).trees.length = f.trees.length + l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l t ih => rw [pile_snoc, trees_one, ih, List.length_append]; rfl
theorem trees_both {T : Type} (f g : Forest T) : (f.both g).trees.length = f.trees.length + g.trees.length := by
  induction f with
  | nil => exact (Nat.zero_add _).symm
  | cons t b r _ ih => simp only [Forest.both, Forest.trees, List.length_cons, List.length_append, ih]; omega
theorem trees_list (l : Listing p) : (F.ofList l).trees.length = l.positions.length + 1 := by
  rw [ofList, trees_one]
  congr 1
  induction l.positions with
  | nil => rfl
  | cons x l ih => simp only [List.foldr_cons, Forest.trees, List.length_cons, List.nil_append, ih]
theorem trees_view {v : View p} (h : Small v) : (F.ofView v).trees.length ≤ 49 := by
  obtain ⟨s, l, a⟩ := List.exists_cons_of_ne_nil h.1
  have := h.2.1; have := h.2.2
  rw [a, List.length_cons] at this
  rw [ofView_eq a, trees_pile, trees_one, trees_list, List.length_map]; omega
theorem length_links (g : List ℕ) (x : List F.R.L) (k : List F.R.K) : (links g x k).length ≤ x.length + k.length := by
  induction g generalizing x k with
  | nil => exact Nat.zero_le _
  | cons n g ih =>
    cases n with
    | zero => exact ih x k
    | succ n =>
      have := ih (x.drop 1) (k.drop (n + 1))
      simp only [links, List.length_append, List.length_map, List.length_take, List.length_drop] at this ⊢; omega
theorem length_starts (s) (g : List ℕ) : (starts s g).length ≤ g.length := by
  induction g generalizing s with
  | nil => exact le_rfl
  | cons n g ih => have := ih (s + n); rw [starts, List.length_append, List.length_cons]; split_ifs <;> simp <;> omega
theorem trees_wood (u : Use L) (z : Named u) (h : Good u z) : (wood u z).trees.length ≤ 128 := by
  rcases u with _ | _ | _ | ⟨_, _ | _, _⟩
  · obtain ⟨v, j, k⟩ := z
    have := trees_view (F := F) h.1; have := h.1.2.1; have := h.1.2.2; have := h.2.1; have := h.2.2.2
    have := length_links (v.steps.dropLast.map (·.2)) k.2.1 k.2.2
    have := length_starts 0 (v.steps.dropLast.map (·.2))
    rw [List.length_map, List.length_dropLast] at this
    show ((F.ofView v).both (pile _ _)).trees.length ≤ 128
    rw [trees_both, trees_pile, trees_one, trees_list]
    dsimp only at *; omega
  · exact (trees_view h).trans (by norm_num)
  · exact (trees_list _).trans_le (by have : z.positions.length ≤ 16 := h; omega)
  · exact (trees_list _).trans_le (by have : z.positions.length ≤ 16 := h; omega)
  · exact (trees_view h).trans (by norm_num)

/-! ## A weight on the calls of the program -/
/-- The cells that are no place of a label. -/
def Free : Cells L → Prop
  | .inr (.hash _) | .inl (.inl (.pad _ (.list _) _)) | .inl (.inl (.pad _ (.step _) _)) => False
  | _ => True
structure Scale (G : Digests L) (w : Top G → ℕ) (a : ℕ) : Prop where
  engine : ∀ c, w (.inl c) = 0
  free : ∀ z, Free z → w (.inr (.inl (.inl (.inl z)))) = 0
  want : ∀ u z, Good u z → w (.inr (.inr (.inl ⟨u, z⟩))) ≤ 128 * a
  raw : ∀ z, w (.inr (.inl (.inr z))) ≤ a
/-- The weight of a call of honest code. -/
def lowW (w : Top G → ℕ) : Low L → ℕ
  | .inr (.hash (.body v i j k)) => w (.inr (.inr (.inl ⟨.body i, (v, j, k)⟩)))
  | .inr (.hash (.lock v i j k)) => w (.inr (.inr (.inl ⟨.lock i j k, v⟩)))
  | .inl (.inl (.inr (.pad k (.list l) a))) => w (.inr (.inr (.inl ⟨.pad k false a, l⟩)))
  | .inl (.inl (.inr (.pad k (.step v) a))) => w (.inr (.inr (.inl ⟨.pad k true a, v⟩)))
  | _ => 0
variable {w : Top G → ℕ} {a : ℕ} (S : Scale G w a)
include S
theorem route_spent (c : Low L) : (routeD G c).Spent w (lowW w c) := by
  rcases c with ((z | (⟨k, _ | _ | _, b⟩ | _ | _)) | z) | ((_ | _) | _ | _ | _) <;>
    first | exact Spend.call (S.engine _).le | exact Spend.call (S.free _ (by trivial)).le | exact Spend.call le_rfl | exact Spend.map (Spend.call le_rfl)
theorem routed {x : Frame.Code F L.Call L.Ans α} {n} (h : x.Spent (lowW w) n) : (x.via (routeD G)).Spent w n := Spend.via (route_spent S) h
omit S in
theorem spent_ask (z : L.Ask) {n} (h : lowW w (.inl (.inl (.inr z))) ≤ n) : (L.ask z).Spent (lowW w) n := by
  rw [Layers.ask, port, via_call]; exact Spend.call h
omit S in
theorem spent_top (c : V.Call) : (port (F := F) (L.lift (call (R := Outer.Ans V.O.Ans) c))).Spent (lowW w) 0 := by
  rw [port, Layers.lift, via_call, via_call]; exact Spend.call le_rfl
omit S in
theorem pads_spent (k j l) {b} (h : ∀ κ x, lowW w (.inl (.inl (.inr (.pad κ l x)))) ≤ b) : (L.pads L.ask k j l).Spent (lowW w) (p.N * b) :=
  Spend.each fun i => by cases k i; exacts [trivial, Spend.map (spent_ask _ (h _ _))]
theorem send_spent (hN : p.N ≤ 256) (m : Mine F.R) (k j chals A y) {l : Label p} (h : Light l) :
    (L.send m k j chals A y l).Spent (lowW w) (288 * (128 * a)) := by
  have big : p.N * (128 * a) ≤ 256 * (128 * a) := Nat.mul_le_mul_right _ hN
  cases l with
  | commit n => exact Spend.mono (Spend.last (pads_spent k j _ (b := 0) fun _ _ => le_rfl) fun _ => trivial) (Nat.zero_le _)
  | list l => exact Spend.mono (Spend.last (pads_spent k j _ fun κ x => S.want (.pad κ false x) l h) fun _ => trivial) (by omega)
  | step v =>
    refine Spend.bind (pads_spent k j _ fun κ x => S.want (.pad κ true x) v h) (fun _ => Spend.last (Spend.bind (a := 16 * (128 * a)) (b := 16 * (128 * a))
      (Spend.each fun i => Spend.ite (Spend.map (Spend.call (S.want (.lock i j _) v h))) trivial)
      (fun _ => Spend.last (Spend.each fun i => ?_) fun _ => trivial) le_rfl) fun _ => trivial) (by omega)
    split_ifs with e
    · refine Spend.call (S.want (.body i) (v, j, m.chain j v i) ⟨h, ?_, ?_, ?_⟩)
      · simp only [Mine.chain]; split_ifs <;> simp
      · simpa [Mine.chain] using e.2.le
      · simp [Mine.chain]
    · trivial
omit S in
/-- The moves that run the code of `Frame.turn`. -/
theorem plain_turn (N key) (x : F.Turn C C' L.Post) (hx : Digests.Allows L x) (nc : ∀ j n, x ≠ .commit j n) (nl : ∀ y, x ≠ .late y) (s : F.Home) (t : Tidy s.desk.book) :
    (Frame.turn N L.ports key 0 x s).Spent (lowW w) 0 ∧ Leaves (fun r => Tidy r.2.desk.book) (Frame.turn N L.ports key 0 x s) := by
  cases x with
  | commit => exact absurd rfl (nc _ _)
  | late => exact absurd rfl (nl _)
  | fix | read => exact hx.1.elim
  | hash => exact hx.2.elim
  | key named ring =>
    simp only [Frame.turn]
    split_ifs <;> first | exact ⟨trivial, t⟩ | exact ⟨Spend.zero (Spend.forM (fun _ => spent_top _) _) fun _ => trivial, leaves_seq _ fun _ => t⟩
  | draw j => exact ⟨Spend.ite trivial (Spend.map (spent_top _)), leaves_ite t (leaves_map _ fun _ => by dsimp only; split_ifs <;> exact t)⟩
  | start j x => exact ⟨Spend.ite (Spend.map (spent_top _)) trivial, leaves_ite (leaves_map _ fun _ => by dsimp only; split <;> exact t) t⟩
  | collect j n =>
    simp only [Frame.turn]
    cases s.runs j n
    · exact ⟨trivial, t⟩
    · refine ⟨Spend.map (spent_top _), leaves_map _ fun o => ?_⟩
      cases o
      exacts [t, tidy_holds _ _ t]
  | «show» j n i k =>
    refine ⟨trivial, ?_⟩
    show Tidy _
    split_ifs
    exacts [tidy_still t (.inl ⟨_, _, _, rfl⟩), t]
  | engine z =>
    refine ⟨Spend.map ?_, leaves_map _ fun _ => t⟩
    rcases z with z | ⟨k, _ | _ | _, b⟩ | _ | _
    exacts [spent_top _, spent_ask _ le_rfl, hx.2.elim, hx.2.elim, spent_ask _ le_rfl, spent_ask _ le_rfl]
/-- The moves that may send a message. -/
def sending : F.Turn C C' L.Post → Bool | .key .. | .commit .. | .show .. | .late _ => true | _ => false
theorem turn_spent (hN : p.N ≤ 256) (N key) (x : F.Turn C C' L.Post) (hx : Digests.Allows L x) (s : State L) (t : Tidy s.1.desk.book) :
    (turnD G N key x s).Spent w (2 ^ 16 * a * (sending x).toNat) ∧ Leaves (fun r => Tidy r.2.1.desk.book) (turnD G N key x s) := by
  obtain ⟨s, k⟩ := s
  have plain (x : F.Turn C C' L.Post) (hx : Digests.Allows L x) (nc : ∀ j n, x ≠ .commit j n) (nl : ∀ y, x ≠ .late y) (n) :
      (((fun r => (r.1, r.2, k)) <$> Frame.turn N L.ports key 0 x s).via (routeD G)).Spent w n ∧
        Leaves (fun r => Tidy r.2.1.desk.book) (((fun r => (r.1, r.2, k)) <$> Frame.turn N L.ports key 0 x s).via (routeD G)) :=
    ⟨Spend.mono (routed S (Spend.map (plain_turn N key x hx nc nl s t).1)) (Nat.zero_le _), by
      refine leaves_via (leaves_map' (plain_turn (w := w) N key x hx nc nl s t).2 fun _ h => ?_) _; exact h⟩
  cases x with
  | fix | read => exact hx.1.elim
  | hash => exact hx.2.elim
  | key | start | collect | «show» | engine => exact plain _ hx nofun nofun _
  | draw j =>
    have := plain_turn (w := w) N key (.draw j) hx nofun nofun s t
    refine ⟨routed S (Spend.zero this.1 fun _ => Spend.ite (Spend.zero (Spend.mono (Spend.each fun _ => spent_top _) (Nat.mul_zero _).le) fun _ => trivial) trivial),
      leaves_via (leaves_bind this.2 fun _ h => leaves_ite (leaves_seq _ fun _ => ?_) ?_) _⟩ <;> exact h
  | commit j n =>
    refine ⟨routed S (Spend.ite (Spend.zero (Spend.sample _ _) fun _ => Spend.zero (spent_ask _ le_rfl) fun _ => Spend.zero (spent_ask _ le_rfl) fun _ =>
      Spend.last (Spend.mono (send_spent S hN _ _ _ _ _ _ (l := .commit n) trivial) (by simp [sending]; omega)) fun _ => trivial) trivial),
      leaves_via (leaves_ite (leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => ?_) ?_) _⟩
    · show Tidy _
      split_ifs <;> exact t
    · exact t
  | late x =>
    simp only [turnD]
    split_ifs with e
    swap
    · exact ⟨trivial, t⟩
    have no : ∀ κ l i, x ≠ .plus κ l i := by rintro _ _ _ rfl; exact hx.2
    have lv := leaves_via (tidy_step (C := C) (D := C'.1) (N := N) (.inl e.1) t) (bookD G)
    have sp : ((Book.step C C'.1 N x s.desk.book).via (bookD G)).Spent w (16 * (128 * a)) :=
      Spend.via (w := shiftCost fun κ l i => w (.inr (.inr (.inl ⟨.shift κ i, l⟩)))) (by
        rintro (z | z)
        · exact Spend.call (S.free _ (by trivial)).le
        · cases z <;> first | trivial | exact Spend.call le_rfl) (spent_step (fun κ l i h => S.want (.shift κ i) l h) e.1 no t)
    refine ⟨Spend.mono (spent_leaves (b := 288 * (128 * a)) sp lv fun r h => ?_) (by simp [sending]; omega), leaves_bind lv fun r h => ?_⟩
    all_goals
      have q := note_light s.desk (fun _ => {}) h.1 h.2
      generalize s.desk.note _ r.2 x r.1 = o at q ⊢
      obtain ⟨D, _ | ⟨j, l, c⟩⟩ := o
    · trivial
    · exact Spend.map (routed S (send_spent S hN _ _ _ _ _ _ (q.2 _ _ _ rfl)))
    · exact (q.1.symm ▸ h.1 : Tidy D.book)
    · exact leaves_map _ fun _ => (q.1.symm ▸ h.1 : Tidy D.book)
/-- The price of a move. -/
def moveW (a : ℕ) : Step L → ℕ | .inl _ => 0 | .inr (.inl x) => 2 ^ 16 * a * (sending x.1).toNat | .inr (.inr _) => a
theorem host_spent (hN : p.N ≤ 256) (N key) (x : Step L) (s : State L) (t : Tidy s.1.desk.book) :
    (hostD G N key x s).Spent w (moveW a x) ∧ Leaves (fun r => Tidy r.2.1.desk.book) (hostD G N key x s) := by
  have raw (z) : (asked G z).Spent w a := Spend.map (Spend.call (S.raw z))
  rcases x with z | x | ⟨_ | (_ | _ | _ | _), ds⟩
  · exact ⟨Spend.map (Spend.call (S.free _ (by trivial)).le), leaves_map _ fun _ => t⟩
  · exact turn_spent S hN N key x.1 x.2 s t
  all_goals exact ⟨Spend.map (by first | exact raw _ | exact Spend.ite trivial (raw _)), leaves_map _ fun _ => t⟩
theorem whole_spent (hN : p.N ≤ 256) (N) {P : KeyShown → G.Player (Bytes × Sig)} {c q r} (hP : ∀ y, G.Calls (P y) c q r) :
    (whole G N P).Spent w (a * (r + 2 ^ 16 * c.moves)) := by
  refine Spend.zero (Spend.sample _ _) fun key => Spend.zero (Spend.sample _ _) fun y => ?_
  have m : (P y).Spent (moveW a) (a * (r + 2 ^ 16 * c.moves)) := by
    refine Spend.mono (Spend.of_le ?_ (Spend.add (Spend.times a (hP y).2) (Spend.times (2 ^ 16 * a) (of_plain (hP y).1.moves)))) (by ring_nf; rfl)
    rintro (z | ⟨x, hx⟩ | z)
    · exact Nat.zero_le _
    · cases x <;> simp [moveW, sending, pull]
    · simp [moveW]
  refine Spend.last (spent_inv (fun s : State L => Tidy s.1.desk.book) (host_spent S hN N key) m fun _ _ _ e => nomatch e) fun o => Spend.zero ?_ fun _ => trivial
  have e : accepts (fun z => cell G (.inl (.inr z))) 55 key.pub.pk o.1.1 o.1.2 = (accepts call 55 key.pub.pk o.1.1 o.1.2).via fun z => cell G (.inl (.inr z)) := by
    simp only [via_accepts', via_call]
  exact e ▸ Spend.via (w := fun _ => 0) (fun _ => Spend.call (S.free _ (by trivial)).le) (Spend.none _ (fun _ => rfl) 0)
end MoulinTables.Run.Hashing
namespace MoulinTables.Run
open Hashing Common Classical

theorem weighed : Weighed := fun p F C C' V L G N P c q r hN hP => by
  have s₀ : Scale G (Sum.elim (fun _ => 0) fun z => ((scheme G).stray z).toNat) 0 := by
    refine ⟨fun _ => rfl, fun z h => ?_, fun u z h => ?_, fun _ => le_rfl⟩
    · refine congrArg Bool.toNat (decide_eq_false ?_)
      rintro ⟨_ | _ | _ | ⟨_, _ | _, _⟩, y, e⟩ <;> cases e <;> exact h
    · exact (congrArg Bool.toNat (decide_eq_false (not_not.2 h))).le
  have s₁ : Scale G (Sum.elim (fun _ => 0) (scheme G).weight) 1 := ⟨fun _ => rfl, fun _ _ => rfl, fun u z h => trees_wood u z h, fun _ => le_rfl⟩
  exact ⟨Opened.Spend.mono (whole_spent s₀ hN N hP) (zero_mul _).le, Opened.Spend.mono (whole_spent s₁ hN N hP) (one_mul _).le⟩

end MoulinTables.Run
