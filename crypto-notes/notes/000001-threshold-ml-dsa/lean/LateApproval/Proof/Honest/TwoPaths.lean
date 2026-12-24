import LateApproval.Proof.Gate.Two
import MoulinTables.Proof.Two.Honest.Run

/-! # Two rounds: what each path of the coordinator keeps, with the gate and with no gate -/
noncomputable section
namespace LateApproval.Two
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Toss Item Mark Sums)
open MoulinTables.Two MoulinTables.Two.Book
open MoulinTables.Two.Honest (parties around_eq finish serveList_eq)
variable {p : Profile} {α β : Type} {C C' : Finset p.Party} {Q : ℕ} {B B' : Book p} {x : Call p} {r : x.Reply}

/-! ## Paths -/
variable (C C') in
/-- Each path on which the book moves as its calls allow ends in `P`. -/
def Paths (P : α → Book p → Prop) : Adversary p α → Book p → Prop
  | .ret a, B => P a B
  | .draw _ k, B => ∀ b, Paths P (k b) B
  | .ask (.inl _) k, B => ∀ r, Paths P (k r) B
  | .ask (.inr x) k, B => ∀ r B', Moved C B x r B' → Good C C' B' → Paths P (k r) B'
theorem Paths.bind {P : α → Book p → Prop} {P' : β → Book p → Prop} {m : Adversary p α} {f : α → Adversary p β} (h : Paths C C' P m B)
    (hf : ∀ a B, P a B → Paths C C' P' (f a) B) : Paths C C' P' (m >>= f) B := by
  induction m generalizing B with
  | ret a => exact hf a B h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => cases x; exacts [fun r => ih r (h r), fun r B' a b => ih r (h r B' a b)]
theorem Paths.mono {P P' : α → Book p → Prop} {m : Adversary p α} (h : Paths C C' P m B) (i : ∀ a B, P a B → P' a B) : Paths C C' P' m B :=
  bind_pure m ▸ h.bind i
/-- The program behind a gate, with applications that never approve. -/
def hush (m : Adversary p α) (G : Gate p.toProfile) : Adversary p (α × Gate p.toProfile) := (silent m : Late p α).serve door.step G
theorem hush_bind (m : Adversary p α) (f : α → Adversary p β) (G) : hush (m >>= f) G = hush m G >>= fun r => hush (f r.1) r.2 := by
  simp only [hush, silent, via_bind, serve_seq]
theorem hush_hash (z : Bytes) (k : Out → Adversary p α) (G) : hush (.ask (.inl z) k) G = .ask (.inl z) fun r => hush (k r) G := rfl
theorem hush_call (x : Call p) (k : x.Reply → Adversary p α) (G) :
    hush (.ask (.inr x) k) G = door.step (.inr (.inl x)) G >>= fun r => hush (k r.1) r.2 := rfl
theorem opens_unanswered {y} (e : y ∈ door.opens x) : ¬ Answered x y.2.2 := by
  cases x <;> cases e
  exact id
/-- No approval is given. -/
theorem hush_given (m : Adversary p α) {G : Gate p.toProfile} (h : G.given = ∅) : Leaves (fun r => r.2.given = ∅) (hush m G) := by
  induction m generalizing G with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b h
  | ask x k ih =>
    rcases x with z | x
    · exact fun r => ih r h
    · rw [hush_call]
      rcases door.step_cases x G with ⟨-, e⟩ | ⟨y, -, -, e⟩ <;> rw [e]
      exacts [fun r => ih r ((Gate.join_given ..).trans h), ih _ h]

section
variable (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f) {P : α → Book p → Prop} {m : Adversary p α}
include ok hC hf
theorem Paths.plain (h : Paths C C' P m B) (g : Good C C' B) : Leaves (fun r => P r.1 r.2) (m.serve (parties C C' Q) B) := by
  induction m generalizing B with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b) g
  | ask x k ih =>
    rcases x with z | x
    · exact fun r => ih r (h r) g
    · exact Ends.after (g.step ok hC hf x) fun r e => ih _ (h _ _ e.2 e.1) e.1
theorem Paths.hushed (h : Paths C C' P m B) (g : Good C C' B) (G) : Leaves (fun r => P r.1.1 r.2) ((hush m G).serve (parties C C' Q) B) := by
  induction m generalizing B G with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b) g G
  | ask x k ih =>
    rcases x with z | x
    · exact fun r => ih r (h r) g G
    · rw [hush_call]
      rcases door.step_cases x G with ⟨-, e⟩ | ⟨y, o, -, e⟩ <;> rw [e]
      · rw [bind_map_left, serve_seq, serve_call]
        exact Ends.after (g.step ok hC hf x) fun r e => ih _ (h _ _ e.2 e.1) e.1 _
      · exact ih _ (h _ _ (.still (opens_unanswered o) (.refl B)) g) g G
end

/-! ## What the calls of the coordinator keep -/
/-- The list on this coin has a position that passed. -/
def Passed (n : Name) (B : Book p) : Prop := ∃ r ∈ B.records n, r.passed
variable (v : Choices p) (msg msg' : Bytes)
/-- The coins 0 and 1 serve the two messages, and a plan with one request names all positions. -/
def Planned : Call p → Prop
  | .list _ l => (l.coin = 0 → l.msg = msg) ∧ (l.coin = 1 → l.msg = msg')
  | .step _ n _ more => v.plan = [v.stock] → n = 0 → more = v.stock
  | _ => True
variable (C C') in
structure Neat (B : Book p) : Prop where
  good : Good C C' B
  names : ∀ n r, B.records n = some r → (n = 0 → r.list.msg = msg) ∧ (n = 1 → r.list.msg = msg')
  some : ∀ j, ∀ w ∈ B.called j, Opening w → 0 < w.steps.sum
  one : v.plan = [v.stock] → ∀ j, ∀ w ∈ B.called j, ∀ w' ∈ B.called j, w.list.coin = 0 → w.list.positions.length ≤ v.stock → w'.list = w.list →
    Opening w → Opening w' → w = w'
variable {v msg msg'}
theorem Neat.sent (h : Neat C C' v msg msg' B) {j n o toss more} (ho : B.lists j n = .some o) (hm : o.sent + more ≤ o.view.list.positions.length ∧ 0 < more)
    (hx : v.plan = [v.stock] → n = 0 → more = v.stock) (e : B'.called = (stepped B j n o toss more).called) :
    (∀ j, ∀ w ∈ B'.called j, Opening w → 0 < w.steps.sum) ∧ (v.plan = [v.stock] → ∀ j, ∀ w ∈ B'.called j, ∀ w' ∈ B'.called j, w.list.coin = 0 →
      w.list.positions.length ≤ v.stock → w'.list = w.list → Opening w → Opening w' → w = w') := by
  rw [e]
  refine ⟨fun k w a b => ?_, fun pl k w a w' a' c d l b b' => ?_⟩
  · rcases (send_called ..).1 a with a | ⟨-, rfl⟩
    exacts [h.some k w a b, by simp [next]; omega]
  have oi := (h.good.sound.lists j n o ho).1
  have none {u} (a : u ∈ B.called j) (b : Opening u) (l : u.list = o.view.list) (c : u.list.coin = 0) (d : u.list.positions.length ≤ v.stock) : False := by
    have := (h.good.views.opened j n o ho).2.2 u a (l ▸ oi)
    have := h.some j u a b
    have := hx pl (by rw [← oi, ← l, c])
    rw [l] at d; omega
  rcases (send_called ..).1 a with a | ⟨rfl, rfl⟩ <;> rcases (send_called ..).1 a' with a' | ⟨z, rfl⟩
  exacts [h.one pl k w a w' a' c d l b b', (none (z ▸ a) b l.symm c d).elim, (none a' b' l (l ▸ c) (l ▸ d)).elim, rfl]
theorem Neat.move (h : Neat C C' v msg msg' B) (hx : Planned v msg msg' x) (m : Moved C B x r B') (g : Good C C' B') : Neat C C' v msg msg' B' := by
  have listed {j l} {B' : Book p} (e : B'.called = (B.listing j l).called) {k w} (a : w ∈ B'.called k) (b : Opening w) : w ∈ B.called k :=
    ((listing_called ..).1 (e ▸ a)).resolve_right fun z => b (z.2 ▸ rfl)
  cases m with
  | still _ s => exact ⟨g, s.records ▸ h.names, s.called ▸ h.some, s.called ▸ h.one⟩
  | listed => exact ⟨g, h.names, fun k w a b => h.some k w (listed rfl a b) b,
      fun pl k w a w' a' c d l b b' => h.one pl k w (listed rfl a b) w' (listed rfl a' b') c d l b b'⟩
  | complete =>
    refine ⟨g, fun n t e => ?_, fun k w a b => h.some k w (listed rfl a b) b,
      fun pl k w a w' a' c d l b b' => h.one pl k w (listed rfl a b) w' (listed rfl a' b') c d l b b'⟩
    replace e := (note_records ..).symm.trans e
    split_ifs at e with z
    · obtain rfl := Option.some.inj e; exact z ▸ hx
    · exact h.names n t e
  | sent ho hm => exact ⟨g, h.names, (h.sent ho hm hx rfl).1, (h.sent ho hm hx rfl).2⟩
  | ready ho hm hr =>
    refine ⟨g, fun n t e => ?_, (h.sent ho hm hx rfl).1, (h.sent ho hm hx rfl).2⟩
    rw [note_records] at e
    split_ifs at e with z
    · obtain rfl := Option.some.inj e; have := h.names _ _ hr; exact z ▸ this
    · exact h.names n t e
  | asked z hr =>
    refine ⟨g, fun n t e => ?_, h.some, h.one⟩
    replace e := (note_records ..).symm.trans e
    split_ifs at e with z
    · obtain rfl := Option.some.inj e; have := h.names _ _ hr; exact z ▸ this
    · exact h.names n t e
/-- A pass stays on record. -/
theorem Passed.move (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f) {n} (h : Passed n B) (g : Good C C' B) (m : Moved C B x r B') : Passed n B' := by
  obtain ⟨t, e, a⟩ := h
  have e : B.records n = some t := e
  cases m with
  | still _ s => exact ⟨t, s.records ▸ e, a⟩
  | listed | sent => exact ⟨t, e, a⟩
  | complete u yes =>
    have no := g.sound.no_record ok hC hf u.formed u.signs u.coin yes
    exact ⟨t, (note_records ..).trans ((if_neg fun z => by rw [z, no] at e; cases e).trans e), a⟩
  | @ready _ n' _ _ _ _ _ _ _ hr =>
    by_cases z : n = n'
    · subst z; obtain rfl := Option.some.inj (hr.symm.trans e)
      exact ⟨_, (note_records ..).trans (if_pos rfl), a⟩
    · exact ⟨t, (note_records ..).trans ((if_neg z).trans e), a⟩
  | @asked n' _ _ _ z hr _ hp =>
    have : n ≠ n' := fun z => by subst z; exact hp (Option.some.inj (e.symm.trans hr) ▸ a)
    exact ⟨t, (note_records ..).trans ((if_neg this).trans e), a⟩
theorem passed_of_ask {n u z} (m : Moved C B (.ask n) (some (u, some z)) B') : Passed n B' := by
  cases m with
  | still no => exact (no trivial).elim
  | asked => exact ⟨_, (note_records ..).trans (if_pos rfl), rfl⟩

variable (C C' v msg msg') in
/-- The program keeps `Neat` and the passes on the coins `S`. -/
def Keeps (m : Adversary p α) : Prop := ∀ (S : Set Name) B, (Neat C C' v msg msg' B ∧ ∀ n ∈ S, Passed n B) →
  Paths C C' (fun _ B' => Neat C C' v msg msg' B' ∧ ∀ n ∈ S, Passed n B') m B
namespace Keeps
theorem pure (a : α) : Keeps C C' v msg msg' (pure a) := fun _ _ h => h
theorem bind {m : Adversary p α} {f : α → Adversary p β} (h : Keeps C C' v msg msg' m) (hf : ∀ a, Keeps C C' v msg msg' (f a)) :
    Keeps C C' v msg msg' (m >>= f) := fun S B i => (h S B i).bind fun a B i => hf a S B i
theorem hash (z : Bytes) : Keeps C C' v msg msg' (hashed z) := fun _ _ h _ => h
theorem call (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f) (hx : Planned v msg msg' x) : Keeps C C' v msg msg' (ask x) :=
  fun _ _ h _ _ m g => ⟨h.1.move hx m g, fun n e => (h.2 n e).move ok hC hf h.1.good m⟩
theorem forM {f : α → Adversary p Unit} (h : ∀ a, Keeps C C' v msg msg' (f a)) (l : List α) : Keeps C C' v msg msg' (l.forM f) := by
  induction l with
  | nil => exact pure _
  | cons a l ih => exact bind (h a) fun _ => ih
theorem mapM {f : α → Adversary p β} (h : ∀ a, Keeps C C' v msg msg' (f a)) (l : List α) : Keeps C C' v msg msg' (l.mapM f) := by
  induction l with
  | nil => rw [List.mapM_nil]; exact pure _
  | cons a l ih => rw [List.mapM_cons]; exact bind (h a) fun _ => bind ih fun _ => pure _
theorem each {n : ℕ} {f : Fin n → Adversary p β} (h : ∀ a, Keeps C C' v msg msg' (f a)) : Keeps C C' v msg msg' (each n f) := by
  induction n with
  | zero => exact pure _
  | succ n ih => rw [each_succ]; exact bind (h 0) fun _ => bind (ih fun a => h _) fun _ => pure _
end Keeps

section
variable (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f)
include ok hC hf
variable (C C' v msg msg') in
omit ok hC hf in
/-- The program keeps the same, and a result shows a pass on the coin `n`. -/
def Shows (n : Name) (m : Adversary p (Option α)) : Prop := ∀ (S : Set Name) B, (Neat C C' v msg msg' B ∧ ∀ n ∈ S, Passed n B) →
  Paths C C' (fun o B' => (Neat C C' v msg msg' B' ∧ ∀ n ∈ S, Passed n B') ∧ (o ≠ none → Passed n B')) m B
theorem asks_shows (n : Name) (k i : ℕ) : Shows C C' v msg msg' n (asks n k i) := by
  induction k generalizing i with
  | zero => exact fun _ _ h => ⟨h, fun e => (e rfl).elim⟩
  | succ k ih =>
    intro S B h r B' m g
    have h' := Keeps.call ok hC hf (x := .ask n) trivial S B h r B' m g
    rcases r with _ | ⟨u, _ | z⟩
    exacts [ih _ S B' h', ih _ S B' h', ⟨h', fun _ => passed_of_ask m⟩]
theorem rounds_shows (J : List p.Party) (n : Name) (toss : Toss) (plan : List ℕ) (hp : v.plan = [v.stock] → n = 0 → ∀ more ∈ plan, more = v.stock) (i : ℕ) :
    Shows C C' v msg msg' n (rounds J n toss plan i) := by
  induction plan generalizing i with
  | nil => exact fun _ _ h => ⟨h, fun e => (e rfl).elim⟩
  | cons more plan ih =>
    intro S B h
    rw [rounds]
    refine (Keeps.mapM (fun j => .call ok hC hf (x := .step j n toss more) fun a b => hp a b _ (by simp)) J S B h).bind fun _ B h => ?_
    refine (asks_shows ok hC hf n more i S B h).bind fun o B h => ?_
    rcases o with _ | y
    exacts [ih (fun a b c d => hp a b c (by simp [d])) _ S B h.1, ⟨h.1, fun _ => h.2 nofun⟩]
attribute [local irreducible] Keeps each in
theorem finish_keeps (k : Public) (sums : List Sums) (l : Listing p) (toss y) : Keeps C C' v msg msg' (finish C k sums l toss (some y)) := by
  simp only [finish, challengeOf, digest, accepts, verify, recompute]
  refine .bind (.forM (fun j => .call ok hC hf (x := .reclaim j l.coin _) trivial) _) fun _ => ?_
  split; swap; · exact .pure _
  refine .bind (.call ok hC hf (x := .plus ..) trivial) fun _ => .bind (.bind (.hash _) fun _ => .bind (.hash _) fun _ => .pure _) fun _ =>
    .bind (.each fun _ => .bind (.hash _) fun _ => .bind (.hash _) fun _ => .pure _) fun _ => ?_
  split; swap; · exact .pure _
  repeat' first | refine .bind ?_ fun _ => ?_ | exact .hash _ | exact .pure _
theorem serve_shows (k : Public) (sums : List Sums) {l : Listing p} (hl : (l.coin = 0 → l.msg = msg) ∧ (l.coin = 1 → l.msg = msg')) (plan : List ℕ)
    (hp : v.plan = [v.stock] → l.coin = 0 → ∀ more ∈ plan, more = v.stock) : Shows C C' v msg msg' l.coin (serveList C k sums l plan) := by
  intro S B h
  rw [serveList_eq]
  refine (Keeps.mapM (fun j => .call ok hC hf (x := .list j l) hl) _ S B h).bind fun _ B h => ?_
  refine (rounds_shows ok hC hf _ l.coin _ plan hp 0 S B h).bind fun o B h => ?_
  rcases o with _ | y
  · exact ⟨h.1, fun e => (e rfl).elim⟩
  · exact (finish_keeps ok hC hf k sums l _ y (insert l.coin S) B ⟨h.1.1, fun n e => e.elim (· ▸ h.2 nofun) (h.1.2 n)⟩).mono
      fun _ _ h => ⟨⟨h.1, fun n e => h.2 n (.inr e)⟩, fun _ => h.2 _ (.inl rfl)⟩
theorem stock_keeps (k : Public) : Keeps C C' v msg msg' (stock C v k) := by
  simp only [stock]
  repeat' first
    | exact .pure _
    | exact .call ok hC hf trivial
    | refine .bind ?_ fun _ => ?_
    | refine .forM (fun _ => ?_) _
    | refine .mapM (fun _ => ?_) _
/-- A list with a result has released its message. -/
theorem coordinate_paths : Paths C C' (fun o B => Neat C C' v msg msg' B ∧ (o.first ≠ none → Released B msg) ∧ (o.second ≠ none → Released B msg'))
    (coordinate C v msg msg') {} := by
  have first : Neat C C' v msg msg' {} := ⟨.first ok hC hf, nofun, nofun, fun _ => nofun⟩
  rw [coordinate]
  refine (Keeps.call ok hC hf (x := .key) trivial ∅ {} ⟨first, nofun⟩).bind fun k B h => ?_
  rcases k with _ | k
  · exact ⟨h.1, fun e => (e rfl).elim, fun e => (e rfl).elim⟩
  refine (stock_keeps ok hC hf k ∅ B h).bind fun sums B h => ?_
  refine (serve_shows ok hC hf k sums (l := v.from k.1.2 sums v.signers msg 0 0) ⟨fun _ => rfl, nofun⟩ v.plan
    (fun e _ => by simp [e]) ∅ B h).bind fun o B h => ?_
  rcases o with _ | y
  · exact ⟨h.1.1, fun e => (e rfl).elim, fun e => (e rfl).elim⟩
  refine (serve_shows ok hC hf k sums (l := v.from k.1.2 sums v.signers' msg' 1 (y.position + 1)) ⟨nofun, fun _ => rfl⟩ _ (fun _ => nofun) {0} B
    ⟨h.1.1, fun n e => e ▸ h.2 nofun⟩).bind fun o B h => ⟨h.1.1, fun _ => ?_, fun e => ?_⟩
  · obtain ⟨t, a, b⟩ := h.1.2 0 rfl; exact ⟨0, t, a, (h.1.1.names 0 t a).1 rfl, b⟩
  · obtain ⟨t, a, b⟩ := h.2 e; exact ⟨1, t, a, (h.1.1.names 1 t a).2 rfl, b⟩
end

end LateApproval.Two
