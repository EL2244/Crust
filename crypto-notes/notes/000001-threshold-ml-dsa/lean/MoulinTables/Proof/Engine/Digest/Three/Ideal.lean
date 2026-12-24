import MoulinTables.Proof.Engine.Digest.Three.Below
import MoulinTables.Proof.Engine.Specified.Swap
import MoulinTables.Proof.Engine.Layer.Three.Book
import MoulinTables.Proof.Engine.Layer.Three.Flat

/-! # Digests in three rounds: the program over the ideal host is the game on layers behind the translator -/
set_option linter.unusedSectionVars false
noncomputable section
namespace MoulinTables.Run.Hashing
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Wire Opened Common.Prog Forest
open _root_.MoulinTables.Run.Frame Digests Digest
open MoulinTables.Run.Local (leaves_bind leaves_seq bind_leaves leaves_map leaves_map' leaves_ite)
open MoulinCores.Run.Swap (lift aside_serve)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} {L : Layers V} (G : Digests L) {α β : Type}

abbrev Moves (L : Layers V) := Bytes ⊕ {x : F.Turn C C' L.Post // L.Allows x}
abbrev Moves.Ans (L : Layers V) : Moves L → Type := Two (fun _ => Out) fun x => x.1.Reply (p.Party → F.Mac) (Layers.Post.Ans L)
abbrev Outs.Ans : Moves L ⊕ Digests.Ask L → Type := Two (Moves.Ans L) G.Ans
abbrev Relay := Prog (Moves L ⊕ Digests.Ask L) (Outs.Ans G)
def out (x : F.Turn C C' L.Post) (h : L.Allows x := by trivial) : Relay G (x.Reply (p.Party → F.Mac) (Layers.Post.Ans L)) := call (R := Outs.Ans G) (.inl (.inr ⟨x, h⟩))
/-- The call under a label. -/
def labelled : (u : Use L) → Named u → Relay G (u.Val G)
  | .body i, y => out G (.hash (.body y.1 i y.2.1 y.2.2))
  | .lock i j k, v => out G (.hash (.lock v i j k))
  | .shift κ i, l => Prod.fst <$> out G (.late (.plus κ l i))
  | .pad k false a, l => (G.same _).symm <$> out G (.engine (.inr (.pad k (.list l) a)))
  | .pad k true a, v => (G.same _).symm <$> out G (.engine (.inr (.pad k (.step v) a)))
def stream (f : Option (Forest F.Tag)) (ds : List F.Dg) (u : Use L) : Relay G (u.Val G) :=
  ((scheme G).label u f).elim (call (R := Outs.Ans G) (.inr (.inr u, ds))) (labelled G u)
theorem stream_eq (f ds) (u : Use L) : stream G f ds u =
    if h : ∃ z, Good u z ∧ f = some (wood u z) then labelled G u h.choose else call (R := Outs.Ans G) (.inr (.inr u, ds)) := by
  unfold stream Digest.Scheme.label
  split <;> rfl
/-- The moves of the translator. -/
def relay : (x : Step L) → Seen F.Tag F.Dg × Prop → Relay G (Step.Ans G x × Seen F.Tag F.Dg × Prop)
  | .inl z, s => (·, s) <$> call (R := Outs.Ans G) (.inl (.inl z))
  | .inr (.inl ⟨.key a b, _⟩), s => (fun k : Option Public => (k, s.1, k ≠ none)) <$> out G (.key a b)
  | .inr (.inl x), s => (·, s) <$> out G x.1 x.2.1
  | .inr (.inr (.inl t, ds)), s => (fun d : F.Dg => (d, s.1.note t ds d, s.2)) <$> call (R := Outs.Ans G) (.inr (.inl t, ds))
  | .inr (.inr (.inr (.shift κ i), ds)), s => (·, s) <$> if s.2 then stream G (s.1.read ds) ds (.shift κ i) else pure 0
  | .inr (.inr (.inr u, ds)), s => (·, s) <$> stream G (s.1.read ds) ds u
theorem undigested_eq (P : G.Player α) : G.undigested P = aside G.law (Prod.fst <$> P.serve (relay G) (fun _ => none, False)) := by
  simp only [undigested]
  congr 3; funext x s
  rcases x with z | ⟨x, h⟩ | ⟨t | (_ | _ | _ | ⟨_, _ | _, _⟩), ds⟩
  · rfl
  · cases x <;> rfl
  · rfl
  all_goals simp only [relay, stream_eq]; rfl

variable (N : ℕ) (key : Key)
def hosting : (c : Moves L) → State L → Frame.Code F L.Call L.Ans (Moves.Ans L c × State L)
  | .inl z, s => (·, s) <$> hashed z
  | .inr x, s => L.turn N key 0 x.1 s
/-- The memory with the table `T` of shifts. -/
def with' (T : Shifts p) (s : State L) : State L := ({ s.1 with shifts := T }, s.2)
theorem out_serve (x h s) : (out G x h).serve (lift (hosting N key)) s = up G (L.turn N key 0 x s) := by
  simp only [out, serve_call, lift, hosting, up]
theorem up_map (f : α → β) (x : Frame.Code F L.Call L.Ans α) : up G (f <$> x) = f <$> up G x := via_map ..
theorem ite_map {Q : Type} {R : Q → Type} {c : Prop} {d d' : Decidable c} {f : α → β} {x y : Prog Q R α} {x' y' : Prog Q R β} (a : x' = f <$> x) (b : y' = f <$> y) :
    @ite _ c d x' y' = f <$> @ite _ c d' x y := by
  by_cases h : c
  · rw [if_pos h, if_pos h, a]
  · rw [if_neg h, if_neg h, b]
theorem plain_with {x : F.Turn C C' L.Post} (hx : ∀ y, x ≠ .late y) (hc : ∀ j a, x ≠ .commit j a) (T) (s : F.Home) :
    Frame.turn N L.ports key 0 x { s with shifts := T } = (fun r => (r.1, { r.2 with shifts := T })) <$> Frame.turn N L.ports key 0 x s := by
  cases x with
  | hash z => simp only [Frame.turn, Functor.map_map]
  | key a b => exact ite_map rfl (by simp only [_root_.map_bind, map_pure, apply_ite (Functor.map _)])
  | fix k => exact ite_map rfl (Functor.map_map ..).symm
  | read rid => rfl
  | draw j => exact ite_map rfl (by rw [Functor.map_map]; exact congrArg₂ _ (funext fun g => by cases g <;> rfl) rfl)
  | start j x => exact ite_map (by rw [Functor.map_map]; exact congrArg₂ _ (funext fun g => by cases g <;> cases x <;> rfl) rfl) rfl
  | collect j n =>
    simp only [Frame.turn]
    cases s.runs j n
    · rfl
    · simp only [Option.elim, Functor.map_map]
      exact congrArg₂ _ (funext fun b => by cases b <;> rfl) rfl
  | commit j a => exact (hc j a rfl).elim
  | «show» j n i y =>
    by_cases h : ∃ κ ∈ s.desk.kitAt j n i, y = (s.mine j).accept κ
    · simp only [Frame.turn, map_pure]; rw [if_pos h, if_pos h]
    · simp only [Frame.turn, map_pure]; rw [if_neg h, if_neg h]
  | late y => exact (hx y rfl).elim
  | engine z => simp only [Frame.turn, Functor.map_map]
theorem turn_with {x : F.Turn C C' L.Post} (hx : ∀ y, x ≠ .late y) (T) (s : State L) :
    L.turn N key 0 x (with' T s) = (fun r => (r.1, with' T r.2)) <$> L.turn N key 0 x s := by
  obtain ⟨s, k⟩ := s
  cases x with
  | draw j =>
    simp only [Layers.turn, with']
    rw [plain_with N key hx nofun, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ite_map (by simp only [_root_.map_bind, map_pure]) rfl)
  | commit j a => exact ite_map (by simp only [_root_.map_bind, map_pure, with']) rfl
  | late y => exact (hx y rfl).elim
  | _ => simp only [Layers.turn, with']; rw [plain_with N key hx nofun, Functor.map_map, Functor.map_map]
theorem plain_key {x : F.Turn C C' L.Post} (hx : ∀ y, x ≠ .late y) (hc : ∀ j a, x ≠ .commit j a) (hk : ∀ a b, x ≠ .key a b) (s : F.Home) :
    Leaves (fun r => r.2.desk.book.key = s.desk.book.key) (Frame.turn N L.ports key 0 x s) := by
  cases x <;> simp only [Frame.turn]
  case hash | engine => exact leaves_map _ fun _ => rfl
  case key a b => exact (hk a b rfl).elim
  case fix => exact leaves_ite rfl (leaves_map _ fun _ => rfl)
  case read => rfl
  case draw => exact leaves_ite rfl (leaves_map _ fun _ => by dsimp only; split_ifs <;> rfl)
  case start => exact leaves_ite (leaves_map _ fun _ => by dsimp only; split <;> rfl) rfl
  case collect j n =>
    cases s.runs j n
    · rfl
    · refine leaves_map _ fun o => ?_
      cases o
      exacts [rfl, (Carry.fold_keeps ..).1]
  case commit j a => exact (hc j a rfl).elim
  case «show» j n i y =>
    show _ = _
    split_ifs
    exacts [(Carry.still_keeps _ _ _ (.reclaim j n i) nofun _).1, rfl]
  case late y => exact (hx y rfl).elim
theorem turn_key {x : F.Turn C C' L.Post} (hx : ∀ y, x ≠ .late y) (hk : ∀ a b, x ≠ .key a b) (s : State L) :
    Leaves (fun r => r.2.1.desk.book.key = s.1.desk.book.key) (L.turn N key 0 x s) := by
  obtain ⟨s, k⟩ := s
  cases x with
  | draw j => exact leaves_bind (plain_key N key hx nofun hk s) fun r e => leaves_ite (leaves_seq _ fun _ => e) e
  | commit j a =>
    refine leaves_ite (leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => ?_) rfl
    show Book.key (ite ..) = _
    split_ifs <;> rfl
  | late y => exact (hx y rfl).elim
  | _ => exact leaves_map' (plain_key N key hx nofun hk s) fun _ e => e
theorem turn_keyed (a b) (s : State L) : Leaves (fun r => r.2.1.desk.book.key = r.1) (L.turn N key 0 (.key a b) s) := by
  have : Leaves (fun r => r.2.desk.book.key = r.1) (Frame.turn N L.ports key 0 (.key a b) s.1) := by
    simp only [Frame.turn]
    split_ifs <;> first | rfl | exact leaves_seq _ fun _ => rfl
  exact leaves_map' this fun _ e => e
theorem map_leaves {Q : Type} {R : Q → Type} {J : α → Prop} {x : Prog Q R α} {f g : α → β} (hx : Leaves J x) (h : ∀ a, J a → f a = g a) : f <$> x = g <$> x := by
  rw [map_eq_pure_bind, map_eq_pure_bind]; exact bind_leaves hx fun a e => by rw [h a e]

/-! ## One move on both sides -/
abbrev Left (L : Layers V) := State L × Seen F.Tag F.Dg × Shifts p
abbrev Right (L : Layers V) := (Seen F.Tag F.Dg × Prop) × State L
def across (u : Left L) : Right L := ((u.2.1, u.1.1.desk.book.key ≠ none), with' u.2.2 u.1)
def left (x : Step L) (u : Left L) : Fourth G (Step.Ans G x × Left L) := (fun r => (r.1.1, r.1.2, r.2)) <$> (hostD G N key x u.1).serve (under' G) u.2
def right (x : Step L) (u : Right L) : Fourth G (Step.Ans G x × Right L) := (fun r => (r.1.1, r.1.2, r.2)) <$> (relay G x u.1).serve (lift (hosting N key)) u.2
theorem late_same (x : MoulinTables.Call p) (s : State L) (k T) : (up G (L.turn N key 0 (.late x) (with' T s))).Same
    ((fun r => (r.1.1, with' r.2.2 r.1.2)) <$> (turnD G N key (.late x) s).serve (under' G) (k, T)) ∧
      Leaves (fun r => r.2.1 = k ∧ r.1.2.1.desk.book.key = s.1.desk.book.key) ((turnD G N key (.late x) s).serve (under' G) (k, T)) := by
  obtain ⟨s, y⟩ := s
  by_cases h : Frame.Late x ∧ s.desk.Admits x
  swap
  · rw [show L.turn N key 0 (.late x) (with' T (s, y)) = pure ((x.refuse, none), with' T (s, y)) from if_neg h,
      show turnD G N key (.late x) (s, y) = pure ((x.refuse, none), s, y) from if_neg h]
    exact ⟨.refl _, rfl, rfl⟩
  have nk : x ≠ .key := fun e => by subst e; exact h.1
  have e : L.turn N key 0 (.late x) (with' T (s, y)) = (Book.step C C'.1 N x s.desk.book).serve (vaulted L key) { shifts := T } >>= fun r =>
      let o := s.desk.note (fun _ => {}) r.1.2 x r.1.1
      match o.2 with
      | some (j, l, chals) => (fun u => ((r.1.1, some ⟨l, u⟩), { s with desk := o.1, shifts := r.2.shifts }, y)) <$> L.send (s.mine j) (y.at j) j chals key.1.2 0 l
      | none => pure ((r.1.1, none), { s with desk := o.1, shifts := r.2.shifts }, y) := if_pos h
  rw [e]
  simp only [turnD, with']
  rw [if_pos h, serve_seq, book_under, bind_map_left, _root_.map_bind, up, via_bind]
  refine ⟨((book_same G key (Late.lite_step C C'.1 N (.inl h.1) _) T).left _).trans ?_, ?_⟩
  · rw [bind_map_left]
    refine .right _ fun r => .of_eq ?_
    dsimp only
    generalize s.desk.note _ r.1.2 x r.1.1 = o
    obtain ⟨D, _ | ⟨j, l, c⟩⟩ := o
    · rfl
    · simp only [via_map, serve_map, routed_under, Functor.map_map, up]
  · refine leaves_bind (Keyed.leaves_first (Carry.step_keeps C C'.1 N x nk s.desk.book) _ T) fun r e => ?_
    have b := (Keyed.note_committed s.desk (fun _ => {}) r.1.2 x r.1.1).2
    dsimp only
    generalize s.desk.note _ r.1.2 x r.1.1 = o at b
    obtain ⟨D, _ | ⟨j, l, c⟩⟩ := o
    · exact ⟨rfl, (congrArg Book.key b).trans e.1⟩
    · simp only [serve_map, routed_under, Functor.map_map]
      exact leaves_map _ fun _ => ⟨rfl, (congrArg Book.key b).trans e.1⟩
theorem labelled_same (u : Use L) (z : Named u) (s : State L) (k T) (h : (∃ κ i, u = .shift κ i) → s.1.desk.book.key ≠ none) :
    ((labelled G u z).serve (lift (hosting N key)) (with' T s)).Same ((fun r => (r.1, with' r.2.2 s)) <$> (want G u z).serve (under' G) (k, T)) ∧
      Leaves (fun r => r.2.1 = k) ((want G u z).serve (under' G) (k, T)) := by
  rcases u with i | ⟨i, j, y⟩ | ⟨κ, i⟩ | ⟨y, _ | _, a⟩
  · exact ⟨.refl _, fun _ => rfl⟩
  · exact ⟨.refl _, fun _ => rfl⟩
  · refine ⟨?_, by rw [shift_under]; exact leaves_map _ fun _ => rfl⟩
    obtain ⟨key', e⟩ := Option.ne_none_iff_exists'.1 (h ⟨κ, i, rfl⟩)
    have := (late_same G N key (.plus κ z i) s k T).1
    simp only [labelled, serve_map]
    erw [out_serve]
    refine (this.map _).trans (.of_eq ?_)
    obtain ⟨s, y⟩ := s
    simp only [turnD, Book.step, show s.desk.book.key = some key' from e, Book.act, vault, via_map, via_call, bookD, bind_map_left, Desk.note]
    rw [if_pos ⟨trivial, trivial⟩, serve_seq]
    simp only [serve_pure, _root_.map_bind, map_pure, bind_pure_comp, Functor.map_map]
  · exact ⟨.refl _, fun _ => rfl⟩
  · exact ⟨.refl _, fun _ => rfl⟩
theorem stream_same (u : Use L) (ds) (s : State L) (k T) (h : (∃ κ i, u = .shift κ i) → s.1.desk.book.key ≠ none) :
    ((fun r => (r.1, (k, s.1.desk.book.key ≠ none), r.2)) <$> (stream G (Seen.read k ds) ds u).serve (lift (hosting N key)) (with' T s)).Same
      ((fun r => (r.1, across (s, r.2))) <$> (asked G (.inr u, ds)).serve (under' G) (k, T)) := by
  rw [cell_under, stream]
  cases (scheme G).label u (Seen.read k ds) with
  | none => exact .refl _
  | some z =>
    obtain ⟨a, b⟩ := labelled_same G N key u z s k T h
    refine (a.map _).trans (.of_eq ?_)
    rw [Functor.map_map]
    exact map_leaves b fun r e => by simp only [across, e]
theorem step_same (x : Step L) (u : Left L) : (right G N key x (across u)).Same ((fun r => (r.1, across r.2)) <$> left G N key x u) := by
  obtain ⟨s, k, T⟩ := u
  rcases x with z | ⟨x, hx⟩ | ⟨t | u, ds⟩
  · exact .refl _
  · by_cases l : ∃ y, x = .late y
    · obtain ⟨y, rfl⟩ := l
      obtain ⟨a, b⟩ := late_same G N key y s k T
      simp only [right, left, relay, hostD, serve_map, out_serve, Functor.map_map, across]
      refine (a.map _).trans (.of_eq ?_)
      rw [Functor.map_map]
      exact map_leaves b fun r e => by rw [e.1, e.2]
    have l' (y) : x ≠ .late y := fun e => l ⟨y, e⟩
    have d : turnD G N key x s = (L.turn N key 0 x s).via (routeD G) := by cases x <;> first | rfl | exact (l' _ rfl).elim
    by_cases c : ∃ a b, x = .key a b
    · obtain ⟨a, b, rfl⟩ := c
      simp only [right, left, relay, hostD, serve_map, Functor.map_map, across, d, routed_under]
      erw [out_serve]
      rw [turn_with N key l', up_map, Functor.map_map]
      exact .of_eq (map_leaves (Local.leaves_via (turn_keyed N key a b s) _) fun r e => by rw [e])
    have c' (a b) : x ≠ .key a b := fun e => c ⟨a, b, e⟩
    have e (t) : relay G (.inr (.inl ⟨x, hx⟩)) t = (·, t) <$> out G x hx.1 := by cases x <;> first | rfl | exact (c' _ _ rfl).elim
    simp only [right, left, e, hostD, serve_map, out_serve, Functor.map_map, across, d, routed_under, turn_with N key l', up_map]
    exact .of_eq (map_leaves (Local.leaves_via (turn_key N key l' c' s) _) fun r e => by rw [e])
  · exact .refl _
  · by_cases c : ∃ κ i, u = .shift κ i
    · obtain ⟨κ, i, rfl⟩ := c
      have r₁ (t : Seen F.Tag F.Dg × Prop) (e : t.2) : relay G (.inr (.inr (.inr (.shift κ i), ds))) t = (·, t) <$> stream G (t.1.read ds) ds (.shift κ i) :=
        congrArg ((·, t) <$> ·) (if_pos e)
      have r₀ (t : Seen F.Tag F.Dg × Prop) (e : ¬ t.2) : relay G (.inr (.inr (.inr (.shift κ i), ds))) t = pure ((0 : Plus), t) := congrArg (_ <$> ·) (if_neg e)
      by_cases h : s.1.desk.book.key = none
      · rw [right, r₀ _ (not_not.2 h)]
        simp only [left, hostD]
        rw [if_pos h]; exact .refl _
      · have := stream_same G N key (.shift κ i) ds s k T fun _ => h
        rw [right, r₁ _ h]
        simp only [left, hostD, across, serve_map, Functor.map_map] at this ⊢
        rw [if_neg h]; exact this
    · have := stream_same G N key u ds s k T fun e => (c e).elim
      cases u <;> first | exact (c ⟨_, _, rfl⟩).elim | (simpa only [right, left, relay, hostD, across, serve_map, Functor.map_map] using this)
theorem last_under (m) (B : Book p) (u) : (last key (fun z => cell G (.inl (.inr z))) m B).serve (under' G) u = (·, u) <$> up G (last key hashed m B) := by
  rw [← routed_under]
  simp only [last, via_bind, via_pure, via_accepts']; rfl
end MoulinTables.Run.Hashing
namespace MoulinTables.Run
open Hashing Common Common.Prog
open MoulinCores.Run.Swap (lift aside_serve)

theorem idealSide : IdealSide := by
  intro p F C C' V L G N P W
  rw [law_spread, aside_under, Frame.Layers.play]
  have wrap {Q Z : Type} {R : Q → Type} {Y : Z → Type} (ν : (z : Z) → PMF (Y z)) {x y : Prog (Q ⊕ Z) (Two R Y) Prop} (e : x.Same y) : (aside ν x).Same (aside ν y) :=
    (e.serve _ _).map _
  refine (wrap _ (wrap _ (wrap _ ?_))).env_law W
  refine (wrap G.law (y := sample (KeyOnly.ideal Stock.key) >>= fun key => sample (maskedKey key.2) >>= fun w =>
    (Prod.fst <$> (P w).serve (relay G) (fun _ => none, False)).serve (lift (hosting N key)) ({ fixed := True }, fun _ => none) >>= fun r =>
      Hashing.up G (last key Frame.hashed r.1 r.2.1.desk.book)) ?_).trans (.of_eq ?_)
  · simp only [Hashing.whole, serve_seq, serve_sample, bind_map_left, _root_.map_bind, serve_map, serve_serve_pair, last_under, Functor.map_map, id_map']
    refine .right _ fun key => .right _ fun w => ?_
    have := Digest.same_through across (step_same G N key) (P w) (({ fixed := True }, fun _ => none), fun _ => none, fun _ => none)
    have e : across (L := L) (({ fixed := True }, fun _ => none), fun _ => none, fun _ => none) = ((fun _ => none, False), { fixed := True }, fun _ => none) :=
      Prod.ext (Prod.ext rfl (eq_false fun h => h rfl)) rfl
    rw [e] at this
    refine Same.symm ((this.left _).trans (.of_eq ?_))
    rw [bind_map_left]; rfl
  · simp only [Hashing.up, ← Keyed.aside_sample, ← Layer.aside_bind, ← aside_serve, ← undigested_eq]
    refine congrArg _ (funext fun key => congrArg _ (funext fun w => ?_))
    congr 2

end MoulinTables.Run

