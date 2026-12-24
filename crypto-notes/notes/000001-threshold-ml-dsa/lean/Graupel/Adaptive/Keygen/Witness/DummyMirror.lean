import Graupel.Adaptive.Keygen.Witness.DummyLower
import Graupel.Adaptive.Keygen.Witness.PadAll
/-! # The parties of the run on dummy secrets follow those of the game -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Control.Dummy
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_bind sure_map sure_pure)
open Graupel.Keygen.Whole (Names View Reply Stream Public honest)
open Graupel.Keygen.Whole.Relay (sure_pos sure_neg)
open Padding (game sure_and)

/-! ## Programs that make some calls alone -/
section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
def Only (ok : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Only ok (k b)
  | .ask x k => ok x ∧ ∀ r, Only ok (k r)
variable {ok : Q → Prop} {ok' : Q' → Prop} {p : Prog Q R α}
theorem Only.bind {f : α → Prog Q R β} (a : Only ok p) (b : ∀ x, Only ok (f x)) : Only ok (p >>= f) := by
  induction p with
  | ret _ => exact b _
  | draw q k ih => exact fun y => ih y (a y)
  | ask x k ih => exact ⟨a.1, fun r => ih r (a.2 r)⟩
theorem Only.map {f : α → β} (a : Only ok p) : Only ok (f <$> p) := a.bind fun _ => trivial
theorem Only.serve {c : (x : Q) → σ → Prog Q' R' (R x × σ)} (a : Only ok p) (h : ∀ x s, ok x → Only ok' (c x s)) (s) : Only ok' (p.serve c s) := by
  induction p generalizing s with
  | ret _ => trivial
  | draw q k ih => exact fun y => ih y (a y) s
  | ask x k ih => exact (h x s a.1).bind fun r => ih _ (a.2 _) _
theorem Only.via {c : (x : Q) → Prog Q' R' (R x)} (a : Only ok p) (h : ∀ x, ok x → Only ok' (c x)) : Only ok' (p.via c) := by
  induction p with
  | ret _ => trivial
  | draw q k ih => exact fun y => ih y (a y)
  | ask x k ih => exact (h x a.1).bind fun r => ih _ (a.2 _)
theorem only_each {n} {f : Fin n → Prog Q R α} (h : ∀ i, Only ok (f i)) : Only ok (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem only_ite {c : Prop} [Decidable c] {q : Prog Q R α} (a : Only ok p) (b : Only ok q) : Only ok (if c then p else q) := by
  split_ifs; exacts [a, b]
variable {g : (z : Q) → R z} {P : α → Prop}
theorem sure_some (h : Sure g p P) : ∃ a, P a := by
  induction p with
  | ret a => exact ⟨a, h⟩
  | draw q k ih => exact ih _ (h _ q.support_nonempty.some_mem)
  | ask z k ih => exact ih _ h
theorem sure_leaves (h : Leaves P p) : Sure g p P := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask z k ih => exact ih _ (h _)
/-- The value a is a result of p on the answers g. -/
def Does (g : (z : Q) → R z) (p : Prog Q R α) (a : α) : Prop := ∀ P, Sure g p P → P a
theorem does_of {a} (h : Sure g p (· = a)) : Does g p a := fun _ q => let ⟨_, e, f⟩ := sure_some (sure_and h q); e ▸ f
end

/-! ## The host below -/
variable {T N : ℕ} {D : Tape} {E : Evaluator} {F : Primitives E} {σ α : Type} {h : Gives (After.Reply After.ideal F T N) σ}
  {g : (z : Ask) → z.Ans} {Pre Post : Finset Party → σ → Prop} {P : Public} {d : Keygen.Whole.Drawn} {u : Party → Keygen.Whole.Held} {b}
variable (h g Pre Post) in
structure Ground : Prop where
  ora : ∀ C w z, Pre C w ∨ Post C w → Easy z → h (.inl (.inl (.oracle (.inl z)))) w (g (.inl (.inl z)), w)
  refuses : ∀ C w i, Pre C w ∨ Post C w → ¬ (i ∉ C ∧ #C + 1 < T) → h (.inl (.inl (.corrupt i))) w (none, w)
  falls : ∀ C w i, Pre C w → i ∉ C ∧ #C + 1 < T → ∃ r w', h (.inl (.inl (.corrupt i))) w (some r, w') ∧ Pre (insert i C) w'
  change : ∀ C w x, Pre C w → ∃ w', h (.inl (.inr x)) w ((), w') ∧ Post C w'
def EasyAsk : Ask → Prop | .inl (.inl z) => Easy z | .inl (.inr _) => False | .inr _ => True
variable (T N F) in
def EasyCall : Call T N F ⊕ Names → Prop | .inl (.move (.oracle (.inl z))) => Easy z | .inl (.move _) => False | _ => True
variable (h g) in
abbrev streams := beside h fun z : Stream => g (.inr z)
theorem relay_gives (G : Ground h g Pre Post) (gives : Keygen.Whole.Relay.Gives (still g) P) {C w} (m : Pre C w ∨ Post C w) {z} (easy : EasyAsk z) :
    Can (streams h g) (Keygen.relay T N F P z) w (· = (g z, w)) := by
  rcases z with (z | z) | z
  · exact ⟨_, G.ora C w z m easy, rfl⟩
  · exact easy.elim
  · cases z <;> simp only [Keygen.relay] <;> split_ifs with e
    exacts [by subst e; exact congrArg (·, w) gives.bits.symm, ⟨_, rfl, rfl⟩, by subst e; exact congrArg (·, w) gives.weights.symm,
      ⟨_, rfl, rfl⟩, by subst e; exact congrArg (·, w) gives.factors.symm, ⟨_, rfl, rfl⟩]
theorem code_gives (G : Ground h g Pre Post) (gives : Keygen.Whole.Relay.Gives (still g) P) {C w} (m : Pre C w ∨ Post C w) {p : Code α}
    (easy : Only EasyAsk p) : ∃ a, Does g p a ∧ Can (streams h g) (p.via (Keygen.relay T N F P)) w (· = (a, w)) := by
  induction p with
  | ret a => exact ⟨a, fun _ => id, rfl⟩
  | draw q k ih =>
    obtain ⟨a, e, f⟩ := ih _ (easy q.support_nonempty.some)
    exact ⟨a, fun Q s => e Q (s _ q.support_nonempty.some_mem), _, q.support_nonempty.some_mem, f⟩
  | ask z k ih =>
    obtain ⟨a, e, f⟩ := ih _ (easy.2 (g z))
    exact ⟨a, e, Can.bind ((relay_gives G gives m easy.1).mono fun _ q => q ▸ f)⟩

/-! ## One step of a party -/
theorem take_only {v : View} {ι r p} (e : v.take ι r = some p) : Only (fun | .inl z => Easy z | .inr _ => True) p := by
  unfold View.take at e
  split at e <;> cases e <;> simp [Only, Easy, bind, Prog.bind, call, pure]
theorem take_store {v : View} {ι r p} (e : v.take ι r = some p) : ι = 31 ↔ ∃ a k, r = .store a k := by
  unfold View.take at e
  split at e <;> cases e <;> simp
variable {s : Run} {C : Finset Party} {i : Party} {r : Reply} {O a loads}
theorem step_only : Only EasyAsk (s.step T N C loads i r O a) := by
  unfold Run.step
  dsimp only
  rcases e : (s.view i).take (s.round i) r with _ | p
  · trivial
  · refine Only.map (Only.via (take_only e) ?_)
    rintro (x | x) m <;> exact ⟨m, fun _ => trivial⟩
theorem step_facts : Leaves (fun y => (y.2.handle.isSome → s.handle.isSome ∨ ∀ j ∈ honest N C, (s.sent j 31).isSome) ∧
    (s.handle.isSome → y.2.handle.isSome) ∧ (∀ j, (s.sent j 31).isSome → (y.2.sent j 31).isSome) ∧
    (y.2.handle = none → y.1.bind Sum.getRight? = none ∧ ∀ j, y.2.round j = 32 → s.round j = 32)) (s.step T N C loads i r O a) := by
  unfold Run.step
  dsimp only
  rcases e : (s.view i).take (s.round i) r with _ | p
  · exact ⟨.inl, id, fun _ => id, fun _ => ⟨rfl, fun _ => id⟩⟩
  refine Hop.leaves_map _ fun v => ?_
  have round (n) (hn : n ≠ 32) (j) (q : update s.round i n j = 32) : s.round j = 32 := by
    by_cases c : j = i
    · subst c; rw [update_self] at q; exact absurd q hn
    · rwa [update_of_ne c] at q
  have keeps : (s.note T N C i O r).sent = s.sent ∧ (s.note T N C i O r).round = s.round := by
    cases r <;> first | exact ⟨rfl, rfl⟩ | (simp only [Run.note]; split_ifs <;> exact ⟨rfl, rfl⟩)
  split_ifs with pass last
  rotate_right
  · exact ⟨.inl, id, fun _ => id, fun _ => ⟨rfl, round 0 (by decide)⟩⟩
  · obtain ⟨x, k, rfl⟩ := (take_store e).1 last
    rw [last] at pass
    have some : (s.note T N C i O (.store x k)).handle.isSome := by simp only [Run.note]; split_ifs with c; exacts [c, rfl]
    refine ⟨fun _ => .inr fun j m => ?_, fun _ => some, fun j => keeps.1 ▸ id, fun c => by rw [c] at some; cases some⟩
    rw [pass.1 j m]; rfl
  · have same : (s.note T N C i O r).handle = s.handle := by
      cases r <;> first | rfl | exact absurd ((take_store e).2 ⟨_, _, rfl⟩) last
    refine ⟨fun c => .inl (same ▸ c), fun c => same ▸ c, fun j m => ?_, fun _ => ⟨rfl, fun j q => round (s.round i + 1) (by omega) j (by have q' : update (s.note T N C i O r).round i (s.round i + 1) j = 32 := q; rwa [keeps.2] at q')⟩⟩
    show (update (s.note T N C i O r).sent i (update ((s.note T N C i O r).sent i) _ (some v)) j 31).isSome
    rw [keeps.1]
    by_cases c : j = i
    · subst c
      rw [update_self]
      by_cases c : 31 = s.round j + 1
      · rw [c, update_self]; rfl
      · rwa [update_of_ne c]
    · rwa [update_of_ne c]

/-! ## The calls of the layer of pads -/
def EasyPad : Pads.Call T N F → Prop | .inl x => EasyCall T N F x | .inr _ => True
theorem only_call {Q : Type} {R : Q → Type} {ok : Q → Prop} {z : Q} (m : ok z) : Only ok (call z : Prog Q R (R z)) := ⟨m, fun _ => trivial⟩
theorem pad_only (k : Pads.Cover) (z) : Only EasyPad (Pads.pad T N D F k z) := Only.map (only_call trivial)
theorem total_only (k : Pads.Cover) (i ι v) : Only EasyPad (Pads.total T N D F k i ι v) :=
  Only.map (only_each fun _ => only_ite (Only.map (pad_only k _)) trivial)
theorem answer_only {fell} (y : Pads.Call T N F) (k) (m : EasyPad y) : Only EasyPad (Pads.answer T N D F fell y k) := by
  rcases y with ((y | y | ⟨i, r, O, a⟩ | i) | y) | y
  · exact ⟨m, fun _ => trivial⟩
  · exact ⟨m, fun _ => trivial⟩
  · simp only [Pads.answer]
    rcases e : (k.view i).take (k.round i) r with _ | q
    · trivial
    refine Only.bind ((take_only e).via ?_) fun v => Only.bind (total_only ..) fun _ => Only.map (only_call trivial)
    rintro (z | z) m <;> exact ⟨m, fun _ => trivial⟩
  · exact ⟨m, fun _ => trivial⟩
  · exact ⟨m, fun _ => trivial⟩
  · exact only_ite (Only.map (pad_only k y)) trivial

/-! ## The two hosts -/
/-- A party fell after it sent round 31. -/
def Bad (a : Bool × Stand T N D F) : Prop := ∃ i ∈ fallen T N F a.2.2.2.1, (a.2.2.1.sent i 31).isSome
variable (Pre Post) in
structure Tie (a : Bool × Stand T N D F) (k : Bool × Desk D) (w : σ) : Prop where
  desk : k = (a.1, ⟨a.2.1, a.2.2.1, fallen T N F a.2.2.2.1⟩)
  before : a.2.2.1.handle = none → Pre (fallen T N F a.2.2.2.1) w ∧ a.2.2.2.1.state = blank T N ∧ ∀ i, a.2.2.1.round i ≠ 32
  after : a.2.2.1.handle.isSome → Post (fallen T N F a.2.2.2.1) w ∧ ∀ j ∈ honest N (fallen T N F a.2.2.2.1), (a.2.2.1.sent j 31).isSome
theorem Tie.some {a : Bool × Stand T N D F} {k w} (t : Tie Pre Post a k w) : Pre (fallen T N F a.2.2.2.1) w ∨ Post (fallen T N F a.2.2.2.1) w := by
  rcases e : a.2.2.1.handle with _ | x
  exacts [.inl (t.before e).1, .inr (t.after (by rw [e]; rfl)).1]
theorem fall_does {β ω c l} (lt : ¬ N ≤ i.val) : Sure g (game T N D F d u (.inl (.fall i)) (β, ω, s, c, l))
    (· = if i ∉ fallen T N F c ∧ #(fallen T N F c) + 1 < T then
      (some (s.inside T ω i, c.state i), β, ω, s, { c with log := c.log.add (.corrupt i) }, l) else (none, β, ω, s, c, l)) := by
  have same : (model F T N).corruptible c.log i ∧ ¬ c.log.Corrupt i ↔ i ∉ fallen T N F c ∧ #(fallen T N F c) + 1 < T := by
    rw [and_comm, mem_fallen]; rfl
  refine sure_map.2 (sure_neg lt (sure_map.2 (Small.sure_query (sure_pure.2 ?_))))
  by_cases k : (model F T N).corruptible c.log i ∧ ¬ c.log.Corrupt i
  · rw [if_pos k, if_pos (same.1 k)]; rfl
  · rw [if_neg k, if_neg (mt same.2 k)]; rfl
theorem bad_stays {x a} (easy : EasyCall T N F x) (bad : Bad a) : Sure g (game T N D F d u x a) (Bad ·.2) := by
  obtain ⟨β, ω, s, c, l⟩ := a
  obtain ⟨j, m, e⟩ := bad
  rcases x with ((((z | z) | _ | _ | _)) | z | ⟨i, r, O, y⟩ | i) | n <;> try exact easy.elim
  · exact sure_map.2 (sure_pos trivial ⟨j, m, e⟩)
  · exact ⟨j, m, e⟩
  · refine sure_map.2 ?_
    by_cases hi : i ∈ honest N (fallen T N F c)
    · refine sure_neg (not_not.2 hi) (sure_map.2 ((sure_leaves (step_facts (loads := fun _ => True))).mono fun y f => ⟨j, ?_, f.2.2.1 j e⟩))
      rcases y.1.bind Sum.getRight? with _ | p
      exacts [m, (fallen_congr (events_pub _ _)).symm ▸ m]
    · exact sure_pos hi ⟨j, m, e⟩
  · by_cases lt : N ≤ i.val
    · exact sure_map.2 (sure_pos lt ⟨j, m, e⟩)
    refine (fall_does lt).mono ?_
    rintro _ rfl
    split_ifs
    exacts [⟨j, Small.fallen_add ▸ mem_insert_of_mem m, e⟩, ⟨j, m, e⟩]
  · refine ⟨j, m, ?_⟩
    dsimp only; split_ifs <;> exact e
theorem bad_ends {p : Player T N D F α} (easy : Only (EasyCall T N F) p) {a Q} (run : Sure g (p.serve (game T N D F d u) a) Q) (bad : Bad a) :
    ∃ r, Q r ∧ Bad r.2 := by
  induction p generalizing a with
  | ret x => exact ⟨_, run, bad⟩
  | draw q k ih => exact ih _ (easy _) (run _ q.support_nonempty.some_mem) bad
  | ask x k ih =>
    obtain ⟨r, e, f⟩ := sure_some (sure_and (sure_bind.1 run) (bad_stays easy.1 bad))
    exact ih _ (easy.2 _) e f
variable (h g P d b) in
def actors := atop (streams h g) (Back.acting T N (fun _ => True) D F P d b)
variable {β : Bool} {ω : Party → D.Ω} {c : Config (scheme F T N)} {l : List Release.Entry} {w : σ}
attribute [local irreducible] Run.step step Back.settle in
theorem acts_reply {y w'} (hi : i ∈ honest N C) (can : Can (streams h g) ((s.step T N C (fun _ => True) i r O a).via (Keygen.relay T N F P)) w (· = (y, w)))
    (go : Can (streams h g) (if s.handle.isNone ∧ y.2.handle.isSome then call (Sum.inl (Sum.inl (Sum.inr
      (Back.settle d.made b (s.view i) (Back.totalOf d (s.view i)) (fun j => (y.2.secrets T N j (s.view i)).share) y.2.keys y.2.handle))))
      else pure () : Below T N F Unit) w (· = ((), w'))) :
    actors h g P d b (.inl (.reply i r O a)) ((β, ⟨ω, s, C⟩), w) (y.1.bind Sum.getLeft?, (β, ⟨ω, y.2, C⟩), w') := by
  unfold actors atop
  simp only [Back.acting]
  rw [if_neg (not_not.2 hi)]
  refine Can.bind (can.mono ?_)
  rintro _ rfl
  dsimp only
  by_cases first : s.handle.isNone ∧ y.2.handle.isSome
  · rw [if_pos first] at go ⊢
    exact Can.bind (go.mono fun _ q => by subst q; rfl)
  · rw [if_neg first] at go ⊢
    cases go; rfl
/-- The state of signing after a step that may store. -/
def stored (c : Config (scheme F T N)) (i : Party) (o : Option Secrets) : Config (scheme F T N) :=
  o.elim c fun p => ⟨{ c.log with pub := p.table }, update c.state i (holding p), ()⟩
theorem game_reply (hi : i ∈ honest N (fallen T N F c)) : game T N D F d u (.inl (.reply i r O a)) (β, ω, s, c, l) =
    (fun y : Option (Keygen.Whole.Message ⊕ Secrets) × Run => (y.1.bind Sum.getLeft?, β, ω, y.2, stored c i (y.1.bind Sum.getRight?), l)) <$>
      s.step T N (fallen T N F c) (fun _ => True) i r O a :=
  (congrArg (_ <$> ·) (if_neg (not_not.2 hi))).trans (Functor.map_map ..)
attribute [local irreducible] Run.step in
theorem does_reply {y} (hi : i ∈ honest N (fallen T N F c)) (does : Does g (s.step T N (fallen T N F c) (fun _ => True) i r O a) y) :
    Does g (game T N D F d u (.inl (.reply i r O a)) (β, ω, s, c, l)) (y.1.bind Sum.getLeft?, β, ω, y.2, stored c i (y.1.bind Sum.getRight?), l) :=
  fun _ q => does _ (sure_map.1 (game_reply hi ▸ q))
attribute [local irreducible] Run.step step Back.settle actors in
theorem tie_reply (G : Ground h g Pre Post) (gives : Keygen.Whole.Relay.Gives (still g) P) {k} (t : Tie Pre Post (β, ω, s, c, l) k w)
    (hi : i ∈ honest N (fallen T N F c)) : ∃ z, Does g (game T N D F d u (.inl (.reply i r O a)) (β, ω, s, c, l)) z ∧
      ∃ k' w', actors h g P d b (.inl (.reply i r O a)) (k, w) (z.1, k', w') ∧ Tie Pre Post z.2 k' w' := by
  obtain ⟨y, does, can⟩ := code_gives G gives t.some (step_only (T := T) (N := N) (s := s) (C := fallen T N F c) (i := i) (r := r) (O := O) (a := a)
    (loads := fun _ => True))
  obtain ⟨rfl, before, after⟩ := t
  dsimp only at before after
  obtain ⟨f₁, f₂, f₃, f₄⟩ := does _ (sure_leaves step_facts)
  refine ⟨_, does_reply hi does, ?_⟩
  generalize e : stored c i (y.1.bind Sum.getRight?) = c'
  have same : fallen T N F c' = fallen T N F c := by
    subst e
    rcases y.1.bind Sum.getRight? with _ | p
    exacts [rfl, fallen_congr (events_pub _ _)]
  by_cases first : s.handle.isNone ∧ y.2.handle.isSome
  · have none := Option.isNone_iff_eq_none.1 first.1
    obtain ⟨w', q, post⟩ := G.change _ w (Back.settle d.made b (s.view i) (Back.totalOf d (s.view i))
      (fun j => (y.2.secrets T N j (s.view i)).share) y.2.keys y.2.handle) (before none).1
    refine ⟨_, w', acts_reply hi can (by rw [if_pos first]; exact ⟨_, q, rfl⟩), by rw [same], fun n => ?_, fun _ => ?_⟩
    · rw [show y.2.handle = _ from n] at first; exact nomatch first.2
    · rw [same]
      exact ⟨post, fun j m => f₃ j (((f₁ first.2).resolve_left (by rw [none]; nofun)) j m)⟩
  refine ⟨_, w, acts_reply hi can (by rw [if_neg first]; rfl), by rw [same], fun n => ?_, fun n => ?_⟩
  · have none : s.handle = none := Option.not_isSome_iff_eq_none.1 fun c => by have := f₂ c; rw [show y.2.handle = _ from n] at this; cases this
    obtain ⟨p₁, p₂, p₃⟩ := before none
    refine ⟨same ▸ p₁, ?_, fun j q => p₃ j ((f₄ n).2 j q)⟩
    subst e; rw [(f₄ n).1]; exact p₂
  · have old : s.handle.isSome := by
      by_contra c; exact first ⟨Option.isNone_iff_eq_none.2 (Option.not_isSome_iff_eq_none.1 c), n⟩
    rw [same]
    exact ⟨(after old).1, fun j m => f₃ j ((after old).2 j m)⟩
theorem tie_fall (G : Ground h g Pre Post) {k} (t : Tie Pre Post (β, ω, s, c, l) k w) (lt : ¬ N ≤ i.val) :
    ∃ z, Does g (game T N D F d u (.inl (.fall i)) (β, ω, s, c, l)) z ∧
      (Bad z.2 ∨ ∃ k' w', actors h g P d b (.inl (.fall i)) (k, w) (z.1, k', w') ∧ Tie Pre Post z.2 k' w') := by
  have some := t.some
  obtain ⟨rfl, before, after⟩ := t
  dsimp only at before after some
  refine ⟨_, does_of (fall_does lt), ?_⟩
  split_ifs with room
  swap
  · refine .inr ⟨_, w, ?_, rfl, before, after⟩
    unfold actors atop
    simp only [Back.acting]
    rw [if_neg lt]
    exact ⟨_, G.refuses _ w i some room, rfl⟩
  rcases e : s.handle with _ | x
  swap
  · exact .inl ⟨i, Small.fallen_add ▸ mem_insert_self .., (after (by rw [e]; rfl)).2 i (Keygen.Whole.Relay.mem_honest.2 ⟨not_le.1 lt, room.1⟩)⟩
  obtain ⟨p₁, p₂, p₃⟩ := before e
  obtain ⟨y, w', q, pre⟩ := G.falls _ w i p₁ room
  refine .inr ⟨(β, ⟨ω, s, insert i (fallen T N F c)⟩), w', ?_, by rw [Small.fallen_add], fun _ => ⟨Small.fallen_add ▸ pre, p₂, p₃⟩,
    fun n => by rw [show s.handle = _ from e] at n; cases n⟩
  unfold actors atop
  simp only [Back.acting]
  rw [if_neg lt]
  refine ⟨_, q, ?_⟩
  have q₁ : (if s.round i = 32 then y else blank T N i) = c.state i := (if_neg (p₃ i)).trans (congrFun p₂ i).symm
  have q₂ : ({ s.inside T ω i with keys := if s.handle.isSome then y.1.secrets.keys else 0 } : Inside D) = s.inside T ω i := by
    simp only [Run.inside, e]; rfl
  exact congrArg₂ (fun a b => ((Option.some (a, b), β, (⟨ω, s, insert i (fallen T N F c)⟩ : Desk D)), w')) q₂ q₁
/-- One call. -/
theorem tie_step (G : Ground h g Pre Post) (gives : Keygen.Whole.Relay.Gives (still g) P) {x a k w} (easy : EasyCall T N F x) (t : Tie Pre Post a k w) :
    ∃ r, Does g (game T N D F d u x a) r ∧ (Bad r.2 ∨ ∃ k' w', actors h g P d b x (k, w) (r.1, k', w') ∧ Tie Pre Post r.2 k' w') := by
  obtain ⟨β, ω, s, c, l⟩ := a
  have some := t.some
  have ⟨e, before, after⟩ := t
  dsimp only at before after some
  rcases x with ((((z | z) | _ | _ | _)) | z | ⟨i, r, O, y⟩ | i) | n <;> try exact easy.elim
  · subst e
    refine ⟨(g (.inl (.inl z)), β, ω, s, c, _), does_of (sure_map.2 (sure_pos trivial rfl)), .inr ⟨_, w, ?_, rfl, before, after⟩⟩
    refine Can.map ?_
    rw [if_pos (by trivial)]
    exact ⟨_, G.ora _ w z some easy, rfl⟩
  · subst e
    exact ⟨(g (.inr z), β, ω, s, c, l), does_of rfl, .inr ⟨_, w, Can.map ((relay_gives G gives some (z := .inr z) trivial).mono
      fun _ q => by subst q; rfl), rfl, before, after⟩⟩
  · by_cases hi : i ∈ honest N (fallen T N F c)
    · exact let ⟨z, m, n⟩ := tie_reply G gives t hi; ⟨z, m, .inr n⟩
    subst e
    refine ⟨(none, β, ω, s, c, l), does_of (sure_map.2 (sure_pos hi rfl)), .inr ⟨_, w, ?_, rfl, before, after⟩⟩
    unfold actors atop
    simp only [Back.acting]
    rw [if_pos hi]; rfl
  · by_cases lt : N ≤ i.val
    swap
    · exact tie_fall G t lt
    subst e
    refine ⟨(none, β, ω, s, c, l), does_of (sure_map.2 (sure_pos lt rfl)), .inr ⟨_, w, ?_, rfl, before, after⟩⟩
    unfold actors atop
    simp only [Back.acting]
    rw [if_pos lt]; rfl
  · subst e
    refine ⟨_, does_of rfl, .inr ?_⟩
    cases β
    · exact ⟨_, w, ⟨u, PMF.mem_support_uniformOfFintype _, rfl⟩, rfl, fun n => ⟨(before n).1, (before n).2.1, fun _ => by simp⟩, after⟩
    · exact ⟨_, w, rfl, rfl, before, after⟩
/-- A whole run. -/
theorem mirror (G : Ground h g Pre Post) (gives : Keygen.Whole.Relay.Gives (still g) P) {p : Player T N D F α} (easy : Only (EasyCall T N F) p)
    {a k w Q} (run : Sure g (p.serve (game T N D F d u) a) Q) (good : ∀ r, Q r → ¬ Bad r.2) (t : Tie Pre Post a k w) :
    Can (actors h g P d b) p (k, w) fun r => ∃ a', Q (r.1, a') ∧ Tie Pre Post a' r.2.1 r.2.2 := by
  induction p generalizing a k w with
  | ret x => exact ⟨a, run, t⟩
  | draw q f ih => exact ⟨_, q.support_nonempty.some_mem, ih _ (easy _) (run _ q.support_nonempty.some_mem) t⟩
  | ask x f ih =>
    obtain ⟨r, does, bad | ⟨k', w', e, t'⟩⟩ := tie_step (d := d) (u := u) (b := b) G gives easy.1 t
    · obtain ⟨z, q, n⟩ := bad_ends (easy.2 _) (does _ (sure_bind.1 run)) bad
      exact (good z q n).elim
    · exact ⟨_, e, ih _ (easy.2 _) (does _ (sure_bind.1 run)) t'⟩
end Graupel.Adaptive.Keygen.Control.Dummy
