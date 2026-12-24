import Block.Witness.Zero
import Block.Proof.First.Fetch
/-! # Moves of a relay with one honest party, along one path -/
noncomputable section
namespace Block.Witness
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Middle
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]

def caps : Caps := ⟨0, 1, 1, 1⟩
abbrev Relay := Prog (Move (scheme caps)) Move.Reply
abbrev Shown := Option (ℕ × LateSeed × (Fin 21 → Fq))
/-- A step of party 0 in the run `n`. -/
def go (n : ℕ) (x : Command τ ⊕ In) : Relay Shown := (fun r => r.bind (·.1)) <$> call (Move.step (S := scheme caps) 0 n x)
def look (y : Look rounds) : Relay (Option y.Ans) := call (Move.ideal (S := scheme caps) none (.inr (.inr y)))
def name (sid : ℕ) (t : Task) : Relay Unit := (fun _ => ()) <$> call (Move.ideal (S := scheme caps) none (.inl (.name sid t named0)))
/-- The adversary asks for the coin of a session. -/
def coin (sid : ℕ) : Relay kit.Pub :=
  (fun r => r.join.getD (Classical.arbitrary _)) <$> call (Move.ideal (S := scheme caps) none (.inl (.coin sid)))
/-- A step, and the sum that it completes. The corrupt party's share of each such sum is 0. -/
def round (n : ℕ) (x : Command τ ⊕ In) (p : Place) : Relay (Shown × Val) := do
  let o ← go n x; pure (o, (← look (.sum p.at)).join.getD 0)
/-- A reply that a check follows, up to the release of the check share. The corrupt party's check share is 0. -/
def vow (n : ℕ) (x : In) (p : Place) : Relay Unit := do
  let _ ← go n (.inr x); let _ ← look (.offer 0 (some (p.at, 0)) (some p.at)); let _ ← go n (.inr .committed)

variable (g : Table) (cmd : ℕ → Command τ)
def Can {α : Type} (p : Relay α) (c : Config (scheme caps)) (P : α → Config (scheme caps) → Prop) : Prop :=
  ∃ r ∈ (fixed g (p.serve (model caps).answer c)).support, P r.1 r.2
def rankOf (p : Place) : ℕ := 16 * p.sid + p.view.length + if p.attempt.isSome then 8 else 0
def Fresh (B : Board rounds) (k : ℕ) : Prop := ∀ a : rounds.At, k ≤ rankOf a.1 →
  B.sent a 0 = none ∧ B.vowed a 0 = none ∧ B.counted a 0 = none ∧ (a.1.attempt = none → ¬ B.used 0 (rounds.ctx a.1))
/-- The log after party 0 started the runs below `k` on the commands `cmd` and noted `notes`. -/
structure Told (w : Log (scheme caps)) (k : ℕ) (notes : List (ℕ × Note τ)) : Prop where
  corrupt : w.Corrupt = bad
  started : ∀ i n c, w.Started i n c ↔ i = 0 ∧ n < k ∧ c = cmd n
  noted : ∀ i n y, w.Noted i n y ↔ i = 0 ∧ (n, y) ∈ notes
structure At (c : Config (scheme caps)) (k : ℕ) (notes) (m : Machine) (b : Prep) (B : Board rounds) : Prop where
  told : Told cmd c.log k notes
  state : c.state 0 = m
  shared : c.shared = ((b, 0), B)
variable {g cmd} {α β : Type} {c : Config (scheme caps)} {k k' n : ℕ} {notes : List (ℕ × Note τ)} {m m' : Machine} {b b' : Prep}
  {B B' : Board rounds}
theorem Can.bind {p : Relay α} {f : α → Relay β} {P} (h : Can g p c fun a c' => Can g (f a) c' P) : Can g (p >>= f) c P := by
  obtain ⟨r, hr, r', hr', h⟩ := h
  exact ⟨r', by rw [serve_seq]; exact fixed_bind' g _ _ ▸ (PMF.mem_support_bind_iff ..).2 ⟨r, hr, hr'⟩, h⟩
theorem Can.pure {a : α} {P} (h : P a c) : Can g (pure a) c P := ⟨(a, c), mem_pure _, h⟩
theorem Can.mono {p : Relay α} {P P' : α → _ → Prop} (h : Can g p c P) (i : ∀ a c, P a c → P' a c) : Can g p c P' :=
  let ⟨r, hr, h⟩ := h; ⟨r, hr, i _ _ h⟩
theorem Can.map {p : Relay α} {f : α → β} {P} (h : Can g p c fun a => P (f a)) : Can g (f <$> p) c P := by
  rw [map_eq_pure_bind]; exact .bind (h.mono fun _ _ => .pure)
theorem step_law (c : Config (scheme caps)) (i n x)
    (h : ¬ c.log.Corrupt i ∧ (model caps).allows c.log i n x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i n t)) :
    fixed g ((model caps).answer (.step i n x) c) =
      (fixed g (((scheme caps).step i n x () (c.state i)).serve ((scheme caps).link c.log.Corrupt i) c.shared)).map
        fun r => (some r.1.1, ⟨c.log.add (.step i n x r.1.1.1 r.1.1.2), update c.state i r.1.2, r.2⟩) := by
  refine (congrArg (fixed g) (if_pos h)).trans ?_
  show (PMF.pure ()).bind _ = _
  rw [PMF.pure_bind]
  exact (fixed_bind' g (((scheme caps).step i n x () (c.state i)).serve ((scheme caps).link c.log.Corrupt i) c.shared) _).trans
    (congrArg (PMF.bind _) (funext fun ⟨⟨_, _⟩, _⟩ => by show PMF.pure _ = PMF.pure _; congr!))
/-- One attempt at most is ever named. -/
def One (cmd : ℕ → Command τ) : Prop := {x : ℕ × Slot | ∃ n h S msg, cmd n = .sign ⟨h, S, msg, .attempt x.1 x.2⟩}.Subsingleton
theorem can_reply (one : One cmd) (A : At cmd c k notes m b B) {x o l} (hx : x.isRight ∧ k' = k ∨ x = .inl (cmd k) ∧ n = k ∧ k' = k + 1)
    (h : (((o, l), m'), (b', 0), B') ∈ (lawWith (real g caps bad 0) (m.step 0 n x) ((b, 0), B)).support) :
    Can g (call (Move.step (S := scheme caps) 0 n x)) c fun r c' => r = some (o, l) ∧ c'.log = c.log.add (.step 0 n x o l) ∧
      At cmd c' k' (l.map (n, ·) ++ notes) m' b' B' := by
  obtain ⟨T, rfl, hs⟩ := A
  have hon : ¬ bad 0 := by simp [bad]
  have ok : ¬ c.log.Corrupt 0 ∧ (model caps).allows c.log 0 n x ∧ (x.isLeft → ∀ t, ¬ c.log.Started 0 n t) := by
    refine ⟨T.corrupt ▸ hon, ?_, fun e t s => ?_⟩
    · refine (Set.encard_le_encard fun y hy => ?_).trans (Set.encard_le_one_iff_subsingleton.2 one)
      obtain ⟨h, S, msg, e⟩ := hy
      rcases e with e | ⟨i, n', e⟩
      · rcases hx with hx | hx
        · rw [e] at hx; cases hx.1
        · exact ⟨_, _, _, _, Sum.inl.inj (hx.1.symm.trans e)⟩
      · exact ⟨_, _, _, _, ((T.started ..).1 e).2.2.symm⟩
    · rcases hx with hx | hx
      · cases x <;> simp_all
      · have := ((T.started ..).1 s).2.1; omega
  refine ⟨(some (o, l), ⟨c.log.add (.step 0 n x o l), update c.state 0 m', (b', 0), B'⟩), ?_, rfl, rfl, ⟨?_, fun i n' t => ?_, fun i n' y => ?_⟩,
    update_self 0 m' c.state, rfl⟩
  · rw [serve_call, step_law c 0 n x ok, T.corrupt, real_step g caps hon, hs]
    exact (PMF.mem_support_map_iff ..).2 ⟨_, h, rfl⟩
  · exact (funext fun j => propext ⟨fun h => (List.mem_cons.1 h).resolve_left fun e => (by cases e), List.mem_cons_of_mem _⟩).trans T.corrupt
  · have := T.started i n' t
    simp only [Log.Started, Log.add, List.mem_cons, exists_or, Event.step.injEq] at this ⊢
    rw [this]
    rcases hx with ⟨hx, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · cases x <;> simp_all
    · constructor
      · rintro (⟨_, _, rfl, rfl, e, -⟩ | ⟨rfl, h, rfl⟩); exacts [⟨rfl, by omega, Sum.inl.inj e⟩, ⟨rfl, by omega, rfl⟩]
      · rintro ⟨rfl, h, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl; exacts [.inr ⟨rfl, h, rfl⟩, .inl ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩]
  · have := T.noted i n' y
    simp only [Log.Noted, Log.add, List.mem_cons, or_and_right, exists_or, Event.step.injEq, List.mem_append, List.mem_map,
      Prod.mk.injEq] at this ⊢
    rw [this]
    constructor
    · rintro (⟨_, _, _, ⟨rfl, rfl, -, -, e⟩, h'⟩ | ⟨rfl, h'⟩); exacts [⟨rfl, .inl ⟨y, e ▸ h', rfl, rfl⟩⟩, ⟨rfl, .inr h'⟩]
    · rintro ⟨rfl, ⟨y', h', rfl, e⟩ | h'⟩; exacts [.inl ⟨_, _, _, ⟨rfl, rfl, rfl, rfl, rfl⟩, e ▸ h'⟩, .inr ⟨rfl, h'⟩]
theorem can_go (one : One cmd) (A : At cmd c k notes m b B) {x o l} (hx : x.isRight ∧ k' = k ∨ x = .inl (cmd k) ∧ n = k ∧ k' = k + 1)
    (h : (((o, l), m'), (b', 0), B') ∈ (lawWith (real g caps bad 0) (m.step 0 n x) ((b, 0), B)).support) :
    Can g (go n x) c fun r c' => r = o ∧ At cmd c' k' (l.map (n, ·) ++ notes) m' b' B' :=
  .map ((can_reply one A hx h).mono fun _ _ ⟨e, _, A⟩ => ⟨by rw [e]; rfl, A⟩)
theorem can_look (A : At cmd c k notes m b B) (y) :
    Can g (look y) c fun r c' => r = some (B.look bad y).1 ∧ At cmd c' k notes m b (B.look bad y).2 := by
  obtain ⟨w, st, z⟩ := c
  obtain ⟨T, rfl, rfl⟩ := A
  refine ⟨(some (B.look bad y).1, ⟨w, st, (b, 0), (B.look bad y).2⟩), ?_, rfl, T, rfl, rfl⟩
  rw [look, serve_call, ← show w.Corrupt = bad from T.corrupt]
  simp only [Model.answer, Option.not_mem_none, false_imp_iff, implies_true, if_true]; exact mem_pure _
theorem can_name (A : At cmd c k notes m b B) (sid t) :
    Can g (name sid t) c fun _ c' => At cmd c' k notes m (b.name caps bad sid t named0) B := by
  obtain ⟨w, st, z⟩ := c
  obtain ⟨T, rfl, rfl⟩ := A
  refine .map ⟨(some (), ⟨w, st, (b.name caps bad sid t named0, 0), B⟩), ?_, T, rfl, rfl⟩
  rw [serve_call, ← show w.Corrupt = bad from T.corrupt]
  simp only [Model.answer, Option.not_mem_none, false_imp_iff, implies_true, if_true]; exact mem_pure _
theorem can_oracle (z : Oracle) : Can g (call (Move.oracle (S := scheme caps) z)) c fun r c' => r = g z ∧ c' = c :=
  ⟨(g z, c), mem_pure _, rfl, rfl⟩

/-! ## The board with one honest party -/
def Pair01 (p : Place) : Prop := p.task.S = {0, 1} ∧ rounds.watchers p ⊆ {0, 1}
theorem Pair01.member {p : Place} (h : Pair01 p) : rounds.Member 0 p.at :=
  ⟨show 0 ∈ p.task.S from h.1 ▸ mem_insert_self .., (card_le_card (t := {0, 1}) fun x hx => by
    rw [@mem_union _ (_)] at hx; exact hx.elim (fun e => h.1 ▸ e) (h.2 ·)).trans (show #({0, 1} : Finset ℕ) ≤ 256 by decide)⟩
theorem sent_sum {p : Place} (h : Pair01 p) (F : Fresh B k) (r : rankOf p = k) (x) :
    ((B.act bad 0 (.send p.at x)).2.look bad (.sum p.at)).1 = some x ∧ Fresh (B.act bad 0 (.send p.at x)).2 (k + 1) := by
  have e : (B.act bad 0 (.send p.at x)).2.sent = put B.sent p.at 0 x := if_pos ⟨h.member, (F _ r.ge).1⟩
  refine ⟨?_, fun a ha => ⟨?_, (F a (by omega)).2⟩⟩
  · simp only [Board.look, Channels.total, e, show p.at.2 = {0, 1} from h.1, honest_eq, mem_singleton, forall_eq, put_apply, and_self,
      if_true, Option.isSome_some, sum_singleton, Option.getD_some]
  · rw [e, put_apply, if_neg fun e' => by rw [e'.1] at ha; exact absurd (r ▸ ha : rankOf p + 1 ≤ rankOf p) (by omega)]
    exact (F a (by omega)).1
/-- The board after a commitment to 0, the offer and the release. -/
def vowed (B : Board rounds) (p : Place) : Board rounds :=
  (((B.act bad 0 (.commit p.at 0)).2.look bad (.offer 0 (some (p.at, 0)) (some p.at))).2.act bad 0 (.release p.at)).2
theorem vowed_facts {p : Place} (h : Pair01 p) (F : Fresh B k) (r : rankOf p = k) (a : p.attempt = none) :
    (((B.act bad 0 (.commit p.at 0)).2.look bad (.offer 0 (some (p.at, 0)) (some p.at))).2.act bad 0 (.release p.at)).1 ∧
    ((vowed B p).act bad 0 (.passes p.at)).1 ∧ Fresh ((vowed B p).act bad 0 (.passes p.at)).2 (k + 1) := by
  obtain ⟨-, f₂, f₃, f₄⟩ := F p.at r.ge
  have ok : rounds.Member 0 p.at ∧ ¬ B.used 0 (rounds.ctx p.at.1) := ⟨h.member, f₄ a⟩
  have ne {a : rounds.At} (ha : k + 1 ≤ rankOf a.1) : ¬ (a = p.at ∧ (0 : ℕ) = 0) := fun e => by
    rw [e.1] at ha; exact absurd (r ▸ ha : rankOf p + 1 ≤ rankOf p) (by omega)
  simp only [vowed, Board.act, Board.look, if_pos ok, update_self, put_apply, f₃, and_self, if_true, Option.isSome_some, Board.Passes,
    Board.check, Channels.total, show p.at.2 = {0, 1} from h.1, honest_eq, mem_singleton, forall_eq, sum_singleton, Option.getD_some,
    Option.mem_def, Option.some.injEq, exists_eq_left', add_zero, true_and]
  intro a ha
  obtain ⟨g₁, g₂, g₃, g₄⟩ := F a (by omega)
  refine ⟨g₁, (put_apply ..).trans ((if_neg (ne ha)).trans g₂), (put_apply ..).trans ((if_neg (ne ha)).trans g₃), fun e u => ?_⟩
  rcases u with u | ⟨-, -, u⟩
  · exact g₄ e u
  · have h₁ := congrArg Prod.fst u; have h₂ := congrArg Prod.snd u
    simp only [rankOf, e, ‹p.attempt = none›, Place.at] at ha r h₁ h₂; omega

/-! ## Steps of party 0 -/
section Party
variable {z : Prep × Pair} {γ : Type}
abbrev Run0 (g : Table) (p : Party γ) (z : Prep × Pair) (B : Board rounds) := lawWith (real g caps bad 0) p (z, B)
theorem run_act (y) (k : y.Ans → Party γ) : Run0 g (act y >>= k) z B = Run0 g (k (B.act bad 0 y).1) z (B.act bad 0 y).2 :=
  law_then (H := real g caps bad 0) (p := act y) (s := (z, B)) (PMF.bind_pure _) k
theorem run_send {a x} (v) (e : x = v) (k : Unit → Party γ) : Run0 g (act (.send a x) >>= k) z B = Run0 g (k ()) z (B.act bad 0 (.send a v)).2 :=
  e ▸ run_act ..
theorem run_commit {a x} (e : x = 0) (k : Unit → Party γ) : Run0 g (act (.commit a x) >>= k) z B = Run0 g (k ()) z (B.act bad 0 (.commit a 0)).2 :=
  e ▸ run_act ..
theorem Fresh.mono {j j'} (F : Fresh B j) (h : j ≤ j') : Fresh B j' := fun a e => F a (h.trans e)
theorem run_ora (y) (k : y.Answer → Party γ) : Run0 g (ora y >>= k) z B = Run0 g (k (g y)) z B := law_then (law_ora (fun _ _ => rfl) ..) k
theorem run_release {a k} (h : (B.act bad 0 (.release a)).1) : Run0 g (m.given (act (.release a)) k) z B = Run0 g k z (B.act bad 0 (.release a)).2 :=
  (run_act ..).trans (congrArg (Run0 g · z _) (if_pos h))
theorem run_passes {a k} (h : (B.act bad 0 (.passes a)).1) : Run0 g (m.given (act (.passes a)) k) z B = Run0 g k z (B.act bad 0 (.passes a)).2 :=
  (run_act ..).trans (congrArg (Run0 g · z _) (if_pos h))
theorem mem_fetch {sid t x r} {k : Option Machine → Party γ} (may : b.may bad 0 sid t false = some named0) (new : b.drawn sid = none)
    (hx : x ∈ (totals 0 t).support) (h : r ∈ (Run0 g (k (some (fetched m sid false (deliver bad t named0 x 0 0))))
      (b.give 0 sid false (deliver bad t named0 x 0), 0) B).support) : r ∈ (Run0 g (m.fetch sid t false >>= k) (b, 0) B).support := by
  refine (PMF.mem_support_bind_iff ..).2 ⟨(some (deliver bad t named0 x 0 0), (b.give 0 sid false (deliver bad t named0 x 0), 0), B),
    (PMF.mem_support_map_iff ..).2 ⟨(_, _), ?_, rfl⟩, h⟩
  simp only [Prep.answer, may, new, Option.elim]
  exact mem_bind x hx (mem_bind 0 zero_extra (mem_pure _))
theorem mem_join {sid old} (st : (m.stored old).isSome) :
    (((none, [.token ()]), m), (b.join sid, 0), B) ∈ (Run0 g (m.step 0 n (.inl (.other (.coin sid old)))) (b, 0) B).support := by
  simp only [Machine.step, Machine.start, if_pos st]
  refine (PMF.mem_support_bind_iff ..).2 ⟨((), (b.join sid, 0), B),
    (PMF.mem_support_map_iff ..).2 ⟨((), b.join sid, 0), ?_, rfl⟩, mem_pure _⟩
  simp only [Prep.answer, if_pos (show ∃ i ∈ some 0, ¬ bad i from ⟨0, rfl, by simp [bad]⟩)]
  exact mem_pure _
end Party
theorem can_round (one : One cmd) (A : At cmd c k notes m b B) {x o l p v j} {B₀ : Board rounds}
    (hx : x.isRight ∧ k' = k ∨ x = .inl (cmd k) ∧ n = k ∧ k' = k + 1) (hp : Pair01 p) (F : Fresh B₀ j) (r : rankOf p = j)
    (h : (((o, l), m'), (b', 0), (B₀.act bad 0 (.send p.at v)).2) ∈ (Run0 g (m.step 0 n x) (b, 0) B).support) :
    Can g (round n x p) c fun y c' => y = (o, v) ∧ ∃ B', Fresh B' (j + 1) ∧ At cmd c' k' (l.map (n, ·) ++ notes) m' b' B' := by
  refine .bind ((can_go one A hx h).mono fun _ _ ⟨e, A⟩ => .bind ((can_look A _).mono fun _ _ ⟨e', A⟩ => .pure ⟨?_, _, ?_, A⟩))
  · rw [e, e', (sent_sum hp F r v).1]; rfl
  · exact (sent_sum hp F r v).2
theorem can_vow (one : One cmd) (A : At cmd c k notes m b B) {x p j} {m'' : Machine} (hp : Pair01 p) (F : Fresh B j) (r : rankOf p = j)
    (a : p.attempt = none) (h : Run0 g (m.step 0 n (.inr x)) (b, 0) B = Run0 g m'.quiet (b, 0) (B.act bad 0 (.commit p.at 0)).2)
    (h' : m'.step 0 n (.inr .committed) = m'.given (act (.release p.at)) m''.quiet) :
    Can g (vow n x p) c fun _ c' => ∃ B', (B'.act bad 0 (.passes p.at)).1 ∧ Fresh (B'.act bad 0 (.passes p.at)).2 (j + 1) ∧
      At cmd c' k notes m'' b B' := by
  obtain ⟨f₁, f₂, f₃⟩ := vowed_facts hp F r a
  refine .bind ((can_go (o := none) (l := []) (m' := m') (b' := b) (B' := (B.act bad 0 (.commit p.at 0)).2) one A (.inl ⟨rfl, rfl⟩)
    ((congrArg (_ ∈ PMF.support ·) h).mpr (mem_pure _))).mono fun _ _ ⟨_, A⟩ =>
    .bind ((can_look A _).mono fun _ _ ⟨_, A⟩ => .bind ((can_go (o := none) (l := []) (m' := m'') (b' := b) (B' := vowed B p) one A
      (.inl ⟨rfl, rfl⟩) ?_).mono fun _ _ ⟨_, A⟩ => .pure ⟨_, f₂, f₃, A⟩)))
  rw [h']; exact (congrArg (_ ∈ PMF.support ·) (run_release f₁)).mpr (mem_pure _)

/-! ## The same relays, which stop at a missing reply -/
namespace Stops
/-- The reply is missing: the game refused the move, the board shows no sum, or the session has no coin. -/
def Missing : (x : Move (scheme caps)) → x.Reply → Prop
  | .oracle _, _ => False
  | .ideal _ (.inr (.inr (.sum _))), r => r.join = none
  | .ideal _ (.inl (.coin _)), r => r.join = none
  | .step .., r | .corrupt _, r | .ideal .., r => r = none
/-- The relay `p`, which stops at the first missing reply. -/
def stopping : Relay α → Relay (Option α)
  | .ret a => .ret (some a)
  | .draw μ k => .draw μ fun y => stopping (k y)
  | .ask x k => .ask x fun r => if Missing x r then .ret none else stopping (k r)
theorem stopping_bind (p : Relay α) (f : α → Relay β) : stopping (p >>= f) = stopping p >>= (·.elim (pure none) fun a => stopping (f a)) := by
  induction p with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun r => by beta_reduce; split_ifs; exacts [rfl, ih r])
variable (g) in
/-- A path on which no reply is missing. -/
def Sure (p : Relay α) (c : Config (scheme caps)) (P : α → Config (scheme caps) → Prop) : Prop :=
  Can g (stopping p) c fun r c' => ∃ a, r = some a ∧ P a c'
theorem Sure.bind {p : Relay α} {f : α → Relay β} {P} (h : Sure g p c fun a c' => Sure g (f a) c' P) : Sure g (p >>= f) c P := by
  rw [Sure, stopping_bind]; exact .bind (Can.mono h fun _ _ ⟨_, e, h⟩ => e ▸ h)
theorem Sure.pure {a : α} {P} (h : P a c) : Sure g (pure a) c P := Can.pure ⟨a, rfl, h⟩
theorem Sure.mono {p : Relay α} {P P' : α → _ → Prop} (h : Sure g p c P) (i : ∀ a c, P a c → P' a c) : Sure g p c P' :=
  Can.mono h fun _ _ ⟨a, e, h⟩ => ⟨a, e, i _ _ h⟩
theorem Sure.map {p : Relay α} {f : α → β} {P} (h : Sure g p c fun a => P (f a)) : Sure g (f <$> p) c P := by
  rw [map_eq_pure_bind]; exact .bind (h.mono fun _ _ => .pure)
theorem Sure.call {x P} (h : Can g (call x) c fun r c' => ¬ Missing x r ∧ P r c') : Sure g (call x) c P :=
  Can.bind (p := Common.call x) (f := fun r => if Missing x r then .ret none else .ret (some r))
    (h.mono fun r _ ⟨e, h⟩ => by rw [if_neg e]; exact .pure ⟨r, rfl, h⟩)
theorem Sure.can {p : Relay α} {P} (h : Sure g p c P) : Can g p c P := by
  induction p generalizing c with
  | ret a => obtain ⟨r, hr, _, e, h⟩ := h; cases (PMF.mem_support_pure_iff ..).1 hr; cases e; exact .pure h
  | draw μ k ih =>
    obtain ⟨r, hr, h⟩ := h
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨r', hr', h⟩ := ih y ⟨r, hr, h⟩
    exact ⟨r', (PMF.mem_support_bind_iff ..).2 ⟨y, hy, hr'⟩, h⟩
  | ask x k ih =>
    obtain ⟨r, hr, h⟩ := h
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 (fixed_bind' g ((model caps).answer x c) _ ▸ hr :)
    beta_reduce at hr
    by_cases e : Missing x y.1
    · rw [if_pos e] at hr; cases (PMF.mem_support_pure_iff ..).1 hr; obtain ⟨_, e, -⟩ := h; cases e
    · rw [if_neg e] at hr
      obtain ⟨r', hr', h⟩ := ih y.1 ⟨r, hr, h⟩
      exact ⟨r', (fixed_bind' g ((model caps).answer x c) _).symm ▸ (PMF.mem_support_bind_iff ..).2 ⟨y, hy, hr'⟩, h⟩
theorem sure_go (one : One cmd) (A : At cmd c k notes m b B) {x o l} (hx : x.isRight ∧ k' = k ∨ x = .inl (cmd k) ∧ n = k ∧ k' = k + 1)
    (h : (((o, l), m'), (b', 0), B') ∈ (Run0 g (m.step 0 n x) (b, 0) B).support) :
    Sure g (go n x) c fun r c' => (r = o ∧ c'.log = c.log.add (.step 0 n x o l)) ∧ At cmd c' k' (l.map (n, ·) ++ notes) m' b' B' :=
  .map (.call ((can_reply one A hx h).mono fun _ _ ⟨e, w, A⟩ => by subst e; exact ⟨nofun, ⟨rfl, w⟩, A⟩))
theorem sure_look (A : At cmd c k notes m b B) (y) (h : ¬ Missing (.ideal none (.inr (.inr y))) (some (B.look bad y).1)) :
    Sure g (look y) c fun r c' => r = some (B.look bad y).1 ∧ At cmd c' k notes m b (B.look bad y).2 :=
  .call ((can_look A y).mono fun _ _ ⟨e, A⟩ => ⟨e ▸ h, e, A⟩)
theorem sure_name (A : At cmd c k notes m b B) (sid t) :
    Sure g (name sid t) c fun _ c' => At cmd c' k notes m (b.name caps bad sid t named0) B := by
  obtain ⟨w, st, z⟩ := c
  obtain ⟨T, rfl, rfl⟩ := A
  refine .map (.call ⟨(some (), ⟨w, st, (b.name caps bad sid t named0, 0), B⟩), ?_, nofun, T, rfl, rfl⟩)
  rw [serve_call, ← show w.Corrupt = bad from T.corrupt]
  simp only [Model.answer, Option.not_mem_none, false_imp_iff, implies_true, if_true]; exact mem_pure _
theorem sure_coin (A : At cmd c k notes m b B) {sid} (h : b.Tosses caps sid) (x) :
    Sure g (coin sid) c fun r c' => r = x ∧ At cmd c' k notes m (b.toss sid x) B := by
  obtain ⟨w, st, z⟩ := c
  obtain ⟨T, rfl, rfl⟩ := A
  refine .map (.call ⟨(some (some x), ⟨w, st, (b.toss sid x, 0), B⟩), ?_, nofun, rfl, T, rfl, rfl⟩)
  rw [serve_call]
  simp only [Model.answer, Option.not_mem_none, false_imp_iff, implies_true, if_true, Prep.answer, if_pos h]
  exact mem_bind x (mem_unif _) (mem_pure _)
/-- The board `B'` keeps what party 0 sent on `B`. -/
def Keeps (B B' : Board rounds) : Prop := ∀ a v, B.sent a 0 = some v → B'.sent a 0 = some v
theorem shows {p : Place} (h : Pair01 p) {v} (e : B.sent p.at 0 = some v) : (B.look bad (.sum p.at)).1 = some v := by
  simp only [Board.look, Channels.total, show p.at.2 = {0, 1} from h.1, honest_eq, mem_singleton, forall_eq, e, Option.isSome_some, if_true,
    sum_singleton, Option.getD_some]
theorem sure_round (one : One cmd) (A : At cmd c k notes m b B) {x o l p v j} {B₀ : Board rounds}
    (hx : x.isRight ∧ k' = k ∨ x = .inl (cmd k) ∧ n = k ∧ k' = k + 1) (hp : Pair01 p) (F : Fresh B₀ j) (r : rankOf p = j)
    (h : (((o, l), m'), (b', 0), (B₀.act bad 0 (.send p.at v)).2) ∈ (Run0 g (m.step 0 n x) (b, 0) B).support) :
    Sure g (round n x p) c fun y c' => y = (o, v) ∧ ∃ B', (B'.sent p.at 0 = some v ∧ Keeps B₀ B') ∧ Fresh B' (j + 1) ∧
      At cmd c' k' (l.map (n, ·) ++ notes) m' b' B' := by
  have e : (B₀.act bad 0 (.send p.at v)).2.sent = put B₀.sent p.at 0 v := if_pos ⟨hp.member, (F _ r.ge).1⟩
  refine .bind ((sure_go one A hx h).mono fun _ _ ⟨⟨e₁, _⟩, A⟩ => .bind ((sure_look A _ ?_).mono fun _ _ ⟨e', A⟩ =>
    .pure ⟨?_, _, ⟨?_, fun a u s => ?_⟩, (sent_sum hp F r v).2, A⟩))
  · rw [(sent_sum hp F r v).1]; nofun
  · rw [e₁, e', (sent_sum hp F r v).1]; rfl
  · exact (congrFun₂ e ..).trans ((put_apply ..).trans (if_pos ⟨rfl, rfl⟩))
  · refine (congrFun₂ e ..).trans ((put_apply ..).trans ((if_neg fun q => ?_).trans s))
    rw [q.1, (F _ r.ge).1] at s; cases s
theorem sure_vow (one : One cmd) (A : At cmd c k notes m b B) {x p j} {m'' : Machine} (hp : Pair01 p) (F : Fresh B j) (r : rankOf p = j)
    (a : p.attempt = none) (h : Run0 g (m.step 0 n (.inr x)) (b, 0) B = Run0 g m'.quiet (b, 0) (B.act bad 0 (.commit p.at 0)).2)
    (h' : m'.step 0 n (.inr .committed) = m'.given (act (.release p.at)) m''.quiet) :
    Sure g (vow n x p) c fun _ c' => ∃ B', (B'.act bad 0 (.passes p.at)).1 ∧ Fresh (B'.act bad 0 (.passes p.at)).2 (j + 1) ∧
      At cmd c' k notes m'' b B' := by
  obtain ⟨f₁, f₂, f₃⟩ := vowed_facts hp F r a
  refine .bind ((sure_go (o := none) (l := []) (m' := m') (b' := b) (B' := (B.act bad 0 (.commit p.at 0)).2) one A (.inl ⟨rfl, rfl⟩)
    ((congrArg (_ ∈ PMF.support ·) h).mpr (mem_pure _))).mono fun _ _ ⟨_, A⟩ =>
    .bind ((sure_look A (.offer ..) (Option.some_ne_none _)).mono fun _ _ ⟨_, A⟩ => .bind ((sure_go (o := none) (l := []) (m' := m'') (b' := b) (B' := vowed B p) one A
      (.inl ⟨rfl, rfl⟩) ?_).mono fun _ _ ⟨_, A⟩ => .pure ⟨_, f₂, f₃, A⟩)))
  rw [h']; exact (congrArg (_ ∈ PMF.support ·) (run_release f₁)).mpr (mem_pure _)
end Stops
end Block.Witness
