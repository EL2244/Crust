import Block.Witness.Main
import Block.Joined.Statement.Joined
/-! # Moves of a relay with two honest parties, along one path -/
noncomputable section
namespace Block.Joined.Path
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Block.Middle
open IdealSigner (Oracle)
open MoulinTracked.Signer (row)
open Block.Witness (caps Relay Shown look table mem_pure mem_bind rankOf One)
open Block.Witness.Stops (stopping Missing stopping_bind)
set_option linter.unusedSectionVars false
variable [Params]

/-- No party is corrupt. -/
def clean (_ : ℕ) : Prop := False
def go (i n : ℕ) (x : Command τ ⊕ In) : Relay Shown := (fun r => r.bind (·.1)) <$> call (Move.step (S := scheme caps) i n x)
/-- A step of both parties, and the sum that it completes. Under `stopping` a missing sum ends the run. -/
def round (n : ℕ) (x : Command τ ⊕ In) (p : Place) : Relay (Shown × Shown × Val) := do
  let o ← go 0 n x; let o' ← go 1 n x; pure (o, o', (← look (.sum p.at)).join.getD 0)
/-- A reply that a check follows, up to the release of both check shares. -/
def vow (n : ℕ) (x : In) (p : Place) : Relay Unit := do
  let _ ← go 0 n (.inr x); let _ ← go 1 n (.inr x)
  let _ ← look (.offer 0 (some (p.at, 0)) (some p.at)); let _ ← look (.offer 1 (some (p.at, 0)) (some p.at))
  let _ ← go 0 n (.inr .committed); let _ ← go 1 n (.inr .committed)
def both (n : ℕ) (x : Command τ ⊕ In) : Relay Unit := do let _ ← go 0 n x; let _ ← go 1 n x

variable (live : Lives) (cmd : ℕ → Command τ)
def Can {α : Type} (p : Relay α) (c : Config (scheme caps)) (P : α → Config (scheme caps) → Prop) : Prop :=
  ∃ a c', (some a, c') ∈ (fixed table ((stopping p).serve (gate caps live (model caps).answer) c)).support ∧ P a c'
/-- The log after the runs `k`, by party and label, were started on the commands `cmd`. -/
structure Told (w : Log (scheme caps)) (k : List (ℕ × ℕ)) (notes : List (ℕ × ℕ × Note τ)) : Prop where
  corrupt : w.Corrupt = clean
  started : ∀ i n c, w.Started i n c ↔ (i, n) ∈ k ∧ c = cmd n
  noted : ∀ i n y, w.Noted i n y ↔ (i, n, y) ∈ notes
structure At (c : Config (scheme caps)) (k : List (ℕ × ℕ)) (notes) (m : ℕ → Machine) (b : Prep) (B : Board rounds) : Prop where
  told : Told cmd c.log k notes
  state : c.state = m
  shared : c.shared = ((b, 0), B)
variable {live cmd} {α β : Type} {c : Config (scheme caps)} {k : List (ℕ × ℕ)} {i n : ℕ} {notes : List (ℕ × ℕ × Note τ)} {m : ℕ → Machine}
  {m' : Machine} {b b' : Prep} {B B' : Board rounds}
theorem Can.bind {p : Relay α} {f : α → Relay β} {P} (h : Can live p c fun a c' => Can live (f a) c' P) : Can live (p >>= f) c P := by
  obtain ⟨a, c', hr, a', c'', hr', h⟩ := h
  exact ⟨a', c'', by rw [stopping_bind, serve_seq]; exact fixed_bind' table _ _ ▸ (PMF.mem_support_bind_iff ..).2 ⟨_, hr, hr'⟩, h⟩
theorem Can.pure {a : α} {P} (h : P a c) : Can live (pure a) c P := ⟨a, c, mem_pure _, h⟩
theorem Can.mono {p : Relay α} {P P' : α → _ → Prop} (h : Can live p c P) (i : ∀ a c, P a c → P' a c) : Can live p c P' :=
  let ⟨a, c', hr, h⟩ := h; ⟨a, c', hr, i _ _ h⟩
theorem Can.call {x r c'} {P : x.Reply → _ → Prop} (m : (r, c') ∈ (fixed table (gate caps live (model caps).answer x c)).support) (g : ¬ Missing x r)
    (h : P r c') : Can live (call x) c P :=
  ⟨r, c', fixed_bind' table _ _ ▸ (PMF.mem_support_bind_iff ..).2 ⟨_, m, by dsimp only; rw [if_neg g]; exact mem_pure _⟩, h⟩
/-- A path on which the relay does not stop is a path of the relay that never stops. -/
theorem Can.loose {p : Relay α} {P} (h : Can live p c P) : ∃ r ∈ (fixed table (p.serve (gate caps live (model caps).answer) c)).support, P r.1 r.2 := by
  obtain ⟨a, c', m, h⟩ := h
  refine ⟨(a, c'), ?_, h⟩
  clear h
  induction p generalizing c with
  | ret b => cases (PMF.mem_support_pure_iff ..).1 m; exact mem_pure _
  | draw d k ih => obtain ⟨b, hb, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact (PMF.mem_support_bind_iff ..).2 ⟨b, hb, ih b m⟩
  | ask x k ih =>
    obtain ⟨y, hy, m⟩ := (PMF.mem_support_bind_iff ..).1 (fixed_bind' table (gate caps live (model caps).answer x c) _ ▸ m :)
    refine fixed_bind' table (gate caps live (model caps).answer x c) _ ▸ (PMF.mem_support_bind_iff ..).2 ⟨y, hy, ?_⟩
    dsimp only at m
    by_cases g : Missing x y.1
    · rw [if_pos g] at m; cases (PMF.mem_support_pure_iff ..).1 m
    · exact ih _ (by rwa [if_neg g] at m)
theorem Can.then {p : Relay α} {f : α → Relay β} {P P'} (h : Can live p c P) (i : ∀ a c, P a c → Can live (f a) c P') :
    Can live (p >>= f) c P' := .bind (h.mono i)
theorem Can.map {p : Relay α} {f : α → β} {P} (h : Can live p c fun a => P (f a)) : Can live (f <$> p) c P := by
  rw [map_eq_pure_bind]; exact .bind (h.mono fun _ _ => .pure)
abbrev Run (i : ℕ) {γ : Type} (p : Party γ) (z : Prep × Pair) (B : Board rounds) := lawWith (real table caps clean i) p (z, B)
/-- The started runs after the step. -/
def bump (k : List (ℕ × ℕ)) (i n : ℕ) (x : Command τ ⊕ In) : List (ℕ × ℕ) := if x.isLeft then (i, n) :: k else k
theorem can_reply (one : One cmd) (A : At cmd c k notes m b B) {x o l} (hx : ∀ t, x = .inl t → t = cmd n ∧ (i, n) ∉ k)
    (ho : Open caps live (.step i n x)) (h : (((o, l), m'), (b', 0), B') ∈ (Run i ((m i).step i n x) (b, 0) B).support) :
    Can live (call (Move.step (S := scheme caps) i n x)) c fun r c' => r = some (o, l) ∧
      At cmd c' (bump k i n x) (l.map (i, n, ·) ++ notes) (update m i m') b' B' ∧ c'.log = c.log.add (.step i n x o l) := by
  obtain ⟨T, rfl, hs⟩ := A
  have ok : ¬ c.log.Corrupt i ∧ (model caps).allows c.log i n x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i n t) := by
    refine ⟨T.corrupt ▸ id, ?_, fun e t s => ?_⟩
    · refine (Set.encard_le_encard fun y hy => ?_).trans (Set.encard_le_one_iff_subsingleton.2 one)
      obtain ⟨h, S, msg, e | ⟨j, n', e⟩⟩ := hy
      exacts [⟨_, _, _, _, (hx _ e).1.symm⟩, ⟨_, _, _, _, ((T.started ..).1 e).2.symm⟩]
    · obtain ⟨t', rfl⟩ := Sum.isLeft_iff.1 e
      exact (hx _ rfl).2 ((T.started ..).1 s).1
  refine .call (r := some (o, l)) (c' := ⟨c.log.add (.step i n x o l), update c.state i m', (b', 0), B'⟩) ?_ (by exact nofun) ⟨rfl,
    ⟨⟨?_, fun j n' t => ?_, fun j n' y => ?_⟩, rfl, rfl⟩, rfl⟩
  · rw [show gate caps live (model caps).answer (.step i n x) c = _ from if_pos ho, Witness.step_law c i n x ok,
      T.corrupt, real_step table caps id, hs]
    exact (PMF.mem_support_map_iff ..).2 ⟨_, h, rfl⟩
  · exact (funext fun j => propext ⟨fun h => (List.mem_cons.1 h).resolve_left fun e => (by cases e), List.mem_cons_of_mem _⟩).trans T.corrupt
  · have := T.started j n' t
    simp only [Log.Started, Log.add, List.mem_cons, exists_or, Event.step.injEq] at this ⊢
    rw [this]
    rcases x with t' | x
    · obtain ⟨rfl, -⟩ := hx _ rfl
      simp only [show bump k i n (.inl (cmd n)) = (i, n) :: k from if_pos rfl, Sum.inl.injEq, List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro (⟨_, _, rfl, rfl, e, -⟩ | ⟨h, rfl⟩); exacts [⟨.inl ⟨rfl, rfl⟩, e⟩, ⟨.inr h, rfl⟩]
      · rintro ⟨⟨rfl, rfl⟩ | h, rfl⟩; exacts [.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩, .inr ⟨h, rfl⟩]
    · simp [bump]
  · have := T.noted j n' y
    simp only [Log.Noted, Log.add, List.mem_cons, or_and_right, exists_or, Event.step.injEq, List.mem_append, List.mem_map,
      Prod.mk.injEq] at this ⊢
    rw [this]
    constructor
    · rintro (⟨_, _, _, ⟨rfl, rfl, -, -, e⟩, h'⟩ | h'); exacts [.inl ⟨y, e ▸ h', rfl, rfl, rfl⟩, .inr h']
    · rintro (⟨y', h', rfl, rfl, e⟩ | h'); exacts [.inl ⟨_, _, _, ⟨rfl, rfl, rfl, rfl, rfl⟩, e ▸ h'⟩, .inr h']
theorem can_log (one : One cmd) (A : At cmd c k notes m b B) {x o l} (hx : ∀ t, x = .inl t → t = cmd n ∧ (i, n) ∉ k)
    (ho : Open caps live (.step i n x)) (h : (((o, l), m'), (b', 0), B') ∈ (Run i ((m i).step i n x) (b, 0) B).support) :
    Can live (go i n x) c fun r c' => (r = o ∧ At cmd c' (bump k i n x) (l.map (i, n, ·) ++ notes) (update m i m') b' B') ∧
      c'.log = c.log.add (.step i n x o l) :=
  .map ((can_reply one A hx ho h).mono fun _ _ ⟨e, A, w⟩ => ⟨⟨by rw [e]; rfl, A⟩, w⟩)
theorem can_go (one : One cmd) (A : At cmd c k notes m b B) {x o l} (hx : ∀ t, x = .inl t → t = cmd n ∧ (i, n) ∉ k)
    (ho : Open caps live (.step i n x)) (h : (((o, l), m'), (b', 0), B') ∈ (Run i ((m i).step i n x) (b, 0) B).support) :
    Can live (go i n x) c fun r c' => r = o ∧ At cmd c' (bump k i n x) (l.map (i, n, ·) ++ notes) (update m i m') b' B' :=
  (can_log one A hx ho h).mono fun _ _ h => h.1
theorem can_msg (one : One cmd) (A : At cmd c k notes m b B) {x : In} {o l}
    (h : (((o, l), m'), (b', 0), B') ∈ (Run i ((m i).step i n (.inr x)) (b, 0) B).support) :
    Can live (go i n (.inr x)) c fun r c' => r = o ∧ At cmd c' k (l.map (i, n, ·) ++ notes) (update m i m') b' B' :=
  can_go (x := .inr x) one A nofun trivial h
theorem can_look (A : At cmd c k notes m b B) (y) (hy : ¬ Missing (.ideal none (.inr (.inr y))) (some (B.look clean y).1) := by exact nofun) :
    Can live (look y) c fun r c' => r = some (B.look clean y).1 ∧ At cmd c' k notes m b (B.look clean y).2 := by
  obtain ⟨w, st, z⟩ := c
  obtain ⟨T, rfl, rfl⟩ := A
  refine .call (c' := ⟨w, st, (b, 0), (B.look clean y).2⟩) ?_ hy ⟨rfl, T, rfl, rfl⟩
  rw [← show w.Corrupt = clean from T.corrupt, show gate caps live (model caps).answer (.ideal none (.inr (.inr y))) _ = _ from if_pos trivial]
  simp only [Model.answer, Option.not_mem_none, false_imp_iff, implies_true, if_true]; exact mem_pure _
theorem can_oracle (z : Oracle) : Can live (Witness.oracle z) c fun r c' => r = table z ∧ c' = c := .call (mem_pure _) id ⟨rfl, rfl⟩
theorem can_plain {p : Prog Oracle Oracle.Answer α} (n : NoDraw p) (c : Config (scheme caps)) :
    Can live (p.via Witness.oracle) c fun r c' => r = Hop.eval table p ∧ c' = c := by
  induction p with
  | ret => exact .pure ⟨rfl, rfl⟩
  | draw => exact n.elim
  | ask z k ih => exact .bind ((can_oracle z).mono fun _ _ ⟨e, e'⟩ => by subst e e'; exact ih _ (n _))

/-! ## The board with two honest parties -/
def Fresh (B : Board rounds) (k : ℕ) : Prop := ∀ (a : rounds.At) j, k ≤ rankOf a.1 →
  B.sent a j = none ∧ B.vowed a j = none ∧ B.counted a j = none ∧ (a.1.attempt = none → ¬ B.used j (rounds.ctx a.1))
theorem Fresh.mono {j j'} (F : Fresh B j) (h : j ≤ j') : Fresh B j' := fun a i e => F a i (h.trans e)
/-- Both parties have leave to pass the check at `a`, and it holds. -/
def Passed (B : Board rounds) (a : rounds.At) : Prop := B.leave 0 = some a ∧ B.leave 1 = some a ∧ B.Passes clean a
def Pair01 (p : Place) : Prop := p.task.S = {0, 1} ∧ rounds.watchers p ⊆ {0, 1}
theorem Pair01.member {p : Place} (h : Pair01 p) (hi : i ∈ ({0, 1} : Finset ℕ)) : rounds.Member i p.at :=
  ⟨show i ∈ p.task.S from h.1 ▸ hi, (card_le_card (t := {0, 1}) fun x hx => by
    rw [@mem_union _ (_)] at hx; exact hx.elim (fun e => h.1 ▸ e) (h.2 ·)).trans (show _ ≤ 256 by decide)⟩
theorem honest_eq : Channels.honest clean {0, 1} = {0, 1} := by
  unfold Channels.honest; ext x; rw [@mem_filter _ _ (_)]; simp [clean]
/-- The board with other heads. -/
def reheard (B : Board rounds) (l : List (Act rounds Unit Unit)) : Board rounds := { B with heads := l }
/-- The step leaves the board but for its heads, and sends `v` at `a`. -/
def Sends (i : ℕ) (p : Machine.Result) (z z' : Prep) (B : Board rounds) (o : Shown) (l : List (Note τ)) (m' : Machine) (a : rounds.At) (v : Val) : Prop :=
  ∃ h, (((o, l), m'), (z', 0), ((reheard B h).act clean i (.send a v)).2) ∈ (Run i p (z, 0) B).support
def Ends (i : ℕ) (p : Machine.Result) (z : Prep) (B : Board rounds) (o : Shown) (l : List (Note τ)) (m' : Machine) : Prop :=
  ∃ h, (((o, l), m'), (z, 0), reheard B h) ∈ (Run i p (z, 0) B).support
/-- The board shows `v` at `p`, and below the rank of `p` it shows what `B` showed. -/
def Adds (B B' : Board rounds) (p : Place) (v : Val) : Prop := (B'.look clean (.sum p.at)).1 = some v ∧
  ∀ a : rounds.At, rankOf a.1 < rankOf p → (B'.look clean (.sum a)).1 = (B.look clean (.sum a)).1
theorem can_sum (one : One cmd) (A : At cmd c k notes m b B) {x o o' l l' m₀ m₁ b₀ b₁ p v v' j} {a : Option rounds.At}
    (hx : ∀ t, x = .inl t → t = cmd n ∧ (0, n) ∉ k ∧ (1, n) ∉ k) (ho : ∀ i, Open caps live (.step i n x)) (hp : Pair01 p) (F : Fresh B j)
    (r : rankOf p = j) (ps : ∀ y ∈ a, Passed B y) (h : ∀ B, (∀ y ∈ a, Passed B y) → Sends 0 ((m 0).step 0 n x) b b₀ B o l m₀ p.at v)
    (h' : ∀ B, (∀ y ∈ a, Passed B y) → Sends 1 ((m 1).step 1 n x) b₀ b₁ B o' l' m₁ p.at v') :
    Can live (round n x p) c fun y c' => y = (o, o', v + v') ∧ ∃ B', Adds B B' p (v + v') ∧ Fresh B' (j + 1) ∧
      At cmd c' (bump (bump k 0 n x) 1 n x) (l'.map (1, n, ·) ++ (l.map (0, n, ·) ++ notes)) (update (update m 0 m₀) 1 m₁) b₁ B' := by
  obtain ⟨h₀, e₀⟩ := h B ps
  obtain ⟨h₁, e₁⟩ := h' ((reheard B h₀).act clean 0 (.send p.at v)).2 ps
  have s₀ : ((reheard B h₀).act clean 0 (.send p.at v)).2.sent = put B.sent p.at 0 v := if_pos ⟨hp.member (by simp), (F p.at 0 r.ge).1⟩
  have s₁ : ((reheard ((reheard B h₀).act clean 0 (.send p.at v)).2 h₁).act clean 1 (.send p.at v')).2.sent = put (put B.sent p.at 0 v) p.at 1 v' := by
    rw [← s₀]; exact if_pos ⟨hp.member (by simp), (congrFun₂ s₀ _ _).trans (by simp [put_apply, (F p.at 1 r.ge).1])⟩
  have sum : (((reheard ((reheard B h₀).act clean 0 (.send p.at v)).2 h₁).act clean 1 (.send p.at v')).2.look clean (.sum p.at)).1 = some (v + v') := by
    simp [Board.look, Channels.total, s₁, show p.at.2 = {0, 1} from hp.1, honest_eq, put_apply]
  refine (can_go one A (fun t e => ⟨(hx t e).1, (hx t e).2.1⟩) (ho 0) e₀).then fun _ _ ⟨q₀, A⟩ =>
    (can_go one A (fun t e => ⟨(hx t e).1, by rw [bump, e]; simpa using (hx t e).2.2⟩) (ho 1) ((update_of_ne one_ne_zero m₀ m).symm ▸ e₁)).then
      fun _ _ ⟨q₁, A⟩ => (can_look A _ (by rw [sum]; exact nofun)).then fun _ _ ⟨q, A⟩ => .pure ⟨by rw [q₀, q₁, q, sum]; rfl,
        ((reheard ((reheard B h₀).act clean 0 (.send p.at v)).2 h₁).act clean 1 (.send p.at v')).2, ⟨sum, fun a ha => ?_⟩,
        fun a j' ha => ⟨?_, (F a j' (by omega)).2⟩, A⟩
  · have ne : a ≠ p.at := fun e => by rw [e] at ha; exact lt_irrefl _ ha
    have e : put (put B.sent p.at 0 v) p.at 1 v' a = B.sent a := funext fun i => by simp [put_apply, ne]
    simp only [Board.look, s₁, e]
  · have ne : a ≠ p.at := fun e => by rw [e] at ha; exact absurd (r ▸ ha : rankOf p + 1 ≤ rankOf p) (by omega)
    simp [s₁, put_apply, ne, (F a j' (by omega)).1]
theorem can_both (one : One cmd) (A : At cmd c k notes m b B) {x : In} {o o' l l' m₀ m₁ j a} (F : Fresh B j) (ps : Passed B a)
    (h : ∀ B, Passed B a → Ends 0 ((m 0).step 0 n (.inr x)) b B o l m₀) (h' : ∀ B, Passed B a → Ends 1 ((m 1).step 1 n (.inr x)) b B o' l' m₁) :
    Can live (both n (.inr x)) c fun _ c' => ∃ B', Fresh B' j ∧
      At cmd c' k (l'.map (1, n, ·) ++ (l.map (0, n, ·) ++ notes)) (update (update m 0 m₀) 1 m₁) b B' := by
  obtain ⟨h₀, e₀⟩ := h B ps
  obtain ⟨h₁, e₁⟩ := h' (reheard B h₀) ps
  exact (can_msg one A e₀).then fun _ _ ⟨_, A⟩ => (can_msg (o := o') (l := l') (m' := m₁) (b' := b) (B' := reheard (reheard B h₀) h₁) one A
    (by rw [update_of_ne one_ne_zero]; exact e₁)).then fun _ _ ⟨_, A⟩ => .pure ⟨reheard (reheard B h₀) h₁, F, A⟩

/-! ## Steps of a party -/
section Party
variable {z : Prep × Pair} {γ : Type} {M : Machine}
theorem run_act (y) (k : y.Ans → Party γ) : Run i (act y >>= k) z B = Run i (k (B.act clean i y).1) z (B.act clean i y).2 :=
  law_then (H := real table caps clean i) (p := act y) (s := (z, B)) (PMF.bind_pure _) k
theorem run_send {a x} (v) (e : x = v) (k : Unit → Party γ) : Run i (act (.send a x) >>= k) z B = Run i (k ()) z (B.act clean i (.send a v)).2 :=
  e ▸ run_act ..
theorem run_commit {a x} (v) (e : x = v) (k : Unit → Party γ) : Run i (act (.commit a x) >>= k) z B = Run i (k ()) z (B.act clean i (.commit a v)).2 :=
  e ▸ run_act ..
theorem run_ora (y) (k : y.Answer → Party γ) : Run i (ora y >>= k) z B = Run i (k (table y)) z B := law_then (law_ora (fun _ _ => rfl) ..) k
theorem run_passes {a k} (hi : i = 0 ∨ i = 1) (h : Passed B a) :
    Run i (M.given (act (.passes a)) k) z B = Run i k z (reheard B (B.heads ++ [.passes a])) := by
  have e : B.act clean i (.passes a) = (True, reheard B (B.heads ++ [.passes a])) :=
    if_pos ⟨by rcases hi with rfl | rfl; exacts [h.1, h.2.1], h.2.2⟩
  refine (run_act ..).trans ?_
  rw [e, if_pos trivial]
theorem mem_fetch {sid t N f r} {k : Option Machine → Party γ} (may : b.may clean i sid t false = some N) (old : b.drawn sid = some f)
    (h : r ∈ (Run i (k (some (fetched M sid false (f i)))) (b.give i sid false f, 0) B).support) :
    r ∈ (Run i (M.fetch sid t false >>= k) (b, 0) B).support := by
  refine (PMF.mem_support_bind_iff ..).2 ⟨(some (f i), (b.give i sid false f, 0), B), (PMF.mem_support_map_iff ..).2 ⟨(_, _), ?_, rfl⟩, h⟩
  simp only [Prep.answer, may, old, Option.elim]
  exact mem_pure _
end Party
theorem can_vow (one : One cmd) (A : At cmd c k notes m b B) {x p j δ δ'} {m₀ m₁ n₀ n₁ : Machine} (hp : Pair01 p) (F : Fresh B j)
    (r : rankOf p = j) (a : p.attempt = none) (sum : δ + δ' = 0)
    (h : ∀ B, Run 0 ((m 0).step 0 n (.inr x)) (b, 0) B = Run 0 m₀.quiet (b, 0) (B.act clean 0 (.commit p.at δ)).2)
    (h' : ∀ B, Run 1 ((m 1).step 1 n (.inr x)) (b, 0) B = Run 1 m₁.quiet (b, 0) (B.act clean 1 (.commit p.at δ')).2)
    (g : m₀.step 0 n (.inr .committed) = m₀.given (act (.release p.at)) n₀.quiet)
    (g' : m₁.step 1 n (.inr .committed) = m₁.given (act (.release p.at)) n₁.quiet) :
    Can live (vow n x p) c fun _ c' => ∃ B', Passed B' p.at ∧ Fresh B' (j + 1) ∧ At cmd c' k notes (update (update m 0 n₀) 1 n₁) b B' := by
  have f (i) := F p.at i r.ge
  have ok₀ : rounds.Member 0 p.at ∧ ¬ B.used 0 (rounds.ctx p.at.1) := ⟨hp.member (by simp), (f 0).2.2.2 a⟩
  let B₁ := (B.act clean 0 (.commit p.at δ)).2
  have ok₁ : rounds.Member 1 p.at ∧ ¬ B₁.used 1 (rounds.ctx p.at.1) := ⟨hp.member (by simp), fun u => u.elim ((f 1).2.2.2 a) fun u => nomatch u.2.1⟩
  let B₂ := (B₁.act clean 1 (.commit p.at δ')).2
  have v₂ : B₂.vowed = put (put B.vowed p.at 0 δ) p.at 1 δ' := (if_pos ok₁).trans (congrArg (put · _ _ _) (if_pos ok₀))
  let B₄ := ((B₂.look clean (.offer 0 (some (p.at, 0)) (some p.at))).2.look clean (.offer 1 (some (p.at, 0)) (some p.at))).2
  let B₅ : Board rounds := { B₄ with counted := put B.counted p.at 0 0, heads := B₄.heads ++ [.release p.at] }
  let B₆ : Board rounds := { B₅ with counted := put B₅.counted p.at 1 0, heads := B₅.heads ++ [.release p.at] }
  have r₅ : B₄.act clean 0 (.release p.at) = (True, B₅) := by
    have : B₄.offer 0 = some (p.at, 0) := by simp [B₄, Board.look]
    simp only [Board.act, this]
    exact if_pos ⟨trivial, by simp [B₄, Board.look, v₂, put_apply], (f 0).2.2.1⟩
  have r₆ : B₅.act clean 1 (.release p.at) = (True, B₆) := by
    have : B₅.offer 1 = some (p.at, 0) := by simp [B₅, B₄, Board.look]
    simp only [Board.act, this]
    exact if_pos ⟨trivial, by simp [B₅, B₄, Board.look, v₂, put_apply], by simp [B₅, put_apply, (f 1).2.2.1]⟩
  have rel {i M N B B'} (e : Board.act clean i (.release p.at) B = (True, B')) :
      ((((none, []), N), (b, 0), B') : _ × _ × _) ∈ (Run i (Machine.given M (act (.release p.at)) (Machine.quiet N)) (b, 0) B).support := by
    rw [Machine.given, run_act, e, if_pos trivial]; exact mem_pure _
  refine (can_msg (o := none) (l := []) (m' := m₀) (b' := b) (B' := B₁) one A (by rw [h]; exact mem_pure _)).then fun _ _ ⟨_, A⟩ =>
    (can_msg (o := none) (l := []) (m' := m₁) (b' := b) (B' := B₂) one A (by rw [update_of_ne one_ne_zero, h']; exact mem_pure _)).then fun _ _ ⟨_, A⟩ =>
    (can_look A _).then fun _ _ ⟨_, A⟩ => (can_look A _).then fun _ _ ⟨_, A⟩ =>
    (can_msg (o := none) (l := []) (m' := n₀) (b' := b) (B' := B₅) one A (by rw [update_of_ne zero_ne_one, update_self, g]; exact rel r₅)).then fun _ _ ⟨_, A⟩ =>
    (can_msg (o := none) (l := []) (m' := n₁) (b' := b) (B' := B₆) one A (by rw [update_of_ne one_ne_zero, update_self, g']; exact rel r₆)).then fun _ _ ⟨_, A⟩ =>
    .pure ⟨B₆, ⟨by simp [B₆, B₅, B₄, Board.look], by simp [B₆, B₅, B₄, Board.look], ?_⟩, fun y i hy => ?_, ?_⟩
  · simp [Board.Passes, Board.check, Channels.total, B₆, B₅, B₄, Board.look, v₂, put_apply, show p.at.2 = {0, 1} from hp.1, honest_eq, sum]
  · have ne : y ≠ p.at := fun e => by rw [e] at hy; exact absurd (r ▸ hy : rankOf p + 1 ≤ rankOf p) (by omega)
    obtain ⟨g₁, g₂, g₃, g₄⟩ := F y i (by omega)
    refine ⟨g₁, by simp [B₆, B₅, B₄, Board.look, v₂, put_apply, ne, g₂], by simp [B₆, B₅, put_apply, ne, g₃], fun e u => ?_⟩
    have far (u : rounds.ctx y.1 = rounds.ctx p.at.1) : False := by
      have h₁ := congrArg Prod.fst u; have h₂ := congrArg Prod.snd u
      simp only [rankOf, e, a, Place.at] at hy r h₁ h₂; omega
    rcases u with (u | ⟨-, -, u⟩) | ⟨-, -, u⟩
    exacts [g₄ e u, far u, far u]
  · refine ⟨A.told, A.state.trans (funext fun y => ?_), A.shared⟩
    rcases y with _ | _ | y <;> simp
def two (a b : Machine) : ℕ → Machine := update (update (fun _ => .init) 0 a) 1 b
theorem two_zero (a b) : two a b 0 = a := by simp [two]
theorem two_one (a b) : two a b 1 = b := by simp [two]
theorem two_set (a b a' b') : update (update (two a b) 0 a') 1 b' = two a' b' := by
  rw [two, update_comm one_ne_zero, update_idem, update_idem]; rfl
theorem bump_two (k n) (t : Command τ) : bump (bump k 0 n (.inl t)) 1 n (.inl t) = (1, n) :: (0, n) :: k := rfl
theorem mem_join {M : Machine} {sid old} (st : (M.stored old).isSome) :
    (((none, [.token ()]), M), (b.join sid, 0), B) ∈ (Run i (M.step i n (.inl (.other (.coin sid old)))) (b, 0) B).support := by
  simp only [Machine.step, Machine.start, if_pos st]
  refine (PMF.mem_support_bind_iff ..).2 ⟨((), (b.join sid, 0), B),
    (PMF.mem_support_map_iff ..).2 ⟨((), b.join sid, 0), ?_, rfl⟩, mem_pure _⟩
  simp only [Prep.answer, if_pos (show ∃ j ∈ some i, ¬ clean j from ⟨i, rfl, id⟩)]
  exact mem_pure _
/-- The step by which a party joins the session of a block, as a move under the gate. -/
theorem can_join (one : One cmd) (A : At cmd c k notes m b B) {old} (e : cmd n = .other (.coin n old)) (new : (i, n) ∉ k)
    (st : ((m i).stored old).isSome) : ∃ c', (some (none, [.token ()]), c') ∈
      (fixed table (gate caps live (model caps).answer (.step i n (.inl (.other (.coin n old)))) c)).support ∧
      At cmd c' ((i, n) :: k) ((i, n, .token ()) :: notes) m (b.join n) B := by
  obtain ⟨r, hr, e', A, -⟩ := (can_reply (live := live) (i := i) (n := n) (x := .inl (.other (.coin n old))) one A (fun t q => by cases q; exact ⟨e.symm, new⟩) trivial (mem_join st)).loose
  rw [serve_call] at hr
  rw [update_eq_self] at A
  exact ⟨r.2, e' ▸ hr, A⟩
variable {M₀ M₁ m₀ m₁ : Machine} (one : One cmd) (A : At cmd c k notes (two M₀ M₁) b B)
include one A
theorem two_sum {x o o' l l' b₀ b₁ p v v' j} {a : Option rounds.At} (F : Fresh B j) (ps : ∀ y ∈ a, Passed B y)
    (h : ∀ B, (∀ y ∈ a, Passed B y) → Sends 0 (M₀.step 0 n x) b b₀ B o l m₀ (Place.at p) v)
    (h' : ∀ B, (∀ y ∈ a, Passed B y) → Sends 1 (M₁.step 1 n x) b₀ b₁ B o' l' m₁ (Place.at p) v') (hp : Pair01 p) (r : rankOf p = j)
    (hx : ∀ t, x = .inl t → t = cmd n ∧ (0, n) ∉ k ∧ (1, n) ∉ k) (ho : ∀ i, Open caps live (.step i n x)) :
    Can live (round n x p) c fun y c' => y = (o, o', v + v') ∧ ∃ B', Adds B B' p (v + v') ∧ Fresh B' (j + 1) ∧
      At cmd c' (bump (bump k 0 n x) 1 n x) (l'.map (1, n, ·) ++ (l.map (0, n, ·) ++ notes)) (two m₀ m₁) b₁ B' := by
  have := can_sum one A hx ho hp F r ps (by rw [two_zero]; exact h) (by rw [two_one]; exact h')
  rwa [two_set] at this
theorem two_round {x o o' l l' b₀ b₁ p v v' j} {a : Option rounds.At} (F : Fresh B j) (ps : ∀ y ∈ a, Passed B y)
    (h : ∀ B, (∀ y ∈ a, Passed B y) → Sends 0 (M₀.step 0 n x) b b₀ B o l m₀ (Place.at p) v)
    (h' : ∀ B, (∀ y ∈ a, Passed B y) → Sends 1 (M₁.step 1 n x) b₀ b₁ B o' l' m₁ (Place.at p) v') (hp : Pair01 p) (r : rankOf p = j)
    (hx : ∀ t, x = .inl t → t = cmd n ∧ (0, n) ∉ k ∧ (1, n) ∉ k) (ho : ∀ i, Open caps live (.step i n x)) :
    Can live (round n x p) c fun y c' => y = (o, o', v + v') ∧ ∃ B', Fresh B' (j + 1) ∧
      At cmd c' (bump (bump k 0 n x) 1 n x) (l'.map (1, n, ·) ++ (l.map (0, n, ·) ++ notes)) (two m₀ m₁) b₁ B' :=
  (two_sum one A F ps h h' hp r hx ho).mono fun _ _ ⟨e, B', _, q⟩ => ⟨e, B', q⟩
theorem two_both {x : In} {o o' l l' j a} (F : Fresh B j) (ps : Passed B a)
    (h : ∀ B, Passed B a → Ends 0 (M₀.step 0 n (.inr x)) b B o l m₀) (h' : ∀ B, Passed B a → Ends 1 (M₁.step 1 n (.inr x)) b B o' l' m₁) :
    Can live (both n (.inr x)) c fun _ c' => ∃ B', Fresh B' j ∧ At cmd c' k (l'.map (1, n, ·) ++ (l.map (0, n, ·) ++ notes)) (two m₀ m₁) b B' := by
  have := can_both (live := live) one A F ps (by rw [two_zero]; exact h) (by rw [two_one]; exact h')
  rwa [two_set] at this
theorem two_vow {x p j δ δ'} {n₀ n₁ : Machine} (F : Fresh B j)
    (h : ∀ B, Run 0 (M₀.step 0 n (.inr x)) (b, 0) B = Run 0 m₀.quiet (b, 0) (B.act clean 0 (.commit (Place.at p) δ)).2)
    (h' : ∀ B, Run 1 (M₁.step 1 n (.inr x)) (b, 0) B = Run 1 m₁.quiet (b, 0) (B.act clean 1 (.commit (Place.at p) δ')).2)
    (g : m₀.step 0 n (.inr .committed) = m₀.given (act (.release p.at)) n₀.quiet)
    (g' : m₁.step 1 n (.inr .committed) = m₁.given (act (.release p.at)) n₁.quiet) (hp : Pair01 p) (r : rankOf p = j) (a : p.attempt = none)
    (sum : δ + δ' = 0) : Can live (vow n x p) c fun _ c' => ∃ B', Passed B' p.at ∧ Fresh B' (j + 1) ∧ At cmd c' k notes (two n₀ n₁) b B' := by
  have := can_vow (live := live) one A hp F r a sum (by rw [two_zero]; exact h) (by rw [two_one]; exact h') g g'
  rwa [two_set] at this
end Block.Joined.Path
