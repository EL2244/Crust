import Refine.MoulinUnaided.Witness.Path
import MoulinUnaided.Proof.Controls.Forced
/-! # The moves of the relay of MoulinUnaided.Controls, in the game on the code -/
noncomputable section
namespace Refine.MoulinUnaided.Forced
open Common Common.Threshold Common.Channels _root_.Moulin _root_.MoulinUnaided Finset Classical Function Middle Refine.Feed
open _root_.MoulinUnaided.Controls
open _root_.MoulinUnaided.Witness (mem_pure)
open IdealSigner (Oracle)
variable (σ : Setup)

def codeOn (R : Resource) : Feed.Code (upon caps R) :=
  .onBoard { protocol caps with ideal := R } State (fun _ m => (m, fun _ => none)) fun i n x _ s => Played.step σ i n s.1 s.2 x
/-- A move of the model's game, made in the game on the code. -/
def undo (R : Resource) : (x : Move (upon caps R)) → Prog (Move (codeOn σ R).scheme) Move.Reply x.Reply
  | .oracle x => call (Q := Move (codeOn σ R).scheme) (R := Move.Reply) (.oracle x)
  | .step i run x => call (Q := Move (codeOn σ R).scheme) (R := Move.Reply) (.step i run x)
  | .corrupt i => Option.map Prod.fst <$> call (Q := Move (codeOn σ R).scheme) (R := Move.Reply) (.corrupt i)
  | .ideal i x => call (Q := Move (codeOn σ R).scheme) (R := Move.Reply) (.ideal i x)
abbrev e₀ : Fetched → Fetched := edit true true
abbrev Game := (codeOn σ (edited caps e₀)).scheme
abbrev rules : Model (Game σ) := modelWith (codeOn σ _) (capped (upon caps (edited caps e₀)) caps)
variable {σ} (g : Table) {α β γ : Type}
def back (c : Config (Game σ)) : Cfg e₀ := ⟨backLog c.log, fun i => (c.state i).1, c.shared⟩
def Can (p : Relay e₀ α) (c : Config (Game σ)) (P : α → Config (Game σ) → Prop) : Prop :=
  ∃ r ∈ (fixed g ((p.run.via (undo σ _)).serve (rules σ).answer c)).support, ∃ a, r.1 = some a ∧ P a r.2
/-- The model's state of the game, with the states that party 2 keeps and some past steps. -/
structure On (c : Config (Game σ)) (cmds notes) (i : ℕ) (m o : Machine) (κ : ℕ → Option Kept) (E : List (Event (Game σ))) (z : Middle.Real) : Prop where
  model : At (back c) cmds notes i m o z
  kept : (c.state 2).2 = κ
  past : ∀ e ∈ E, e ∈ c.log.events
variable {g} {c : Config (Game σ)} {cmds notes} {i n j : ℕ} {m m' m'' w : Machine} {κ κ' : ℕ → Option Kept} {E : List (Event (Game σ))}
  {z z' : Prep × Pair} {B B' B₀ : Board rounds} {x : Command τ ⊕ In}
theorem On.swap {y} (A : On c cmds notes i m w κ E y) : On c cmds notes (2 - i) w m κ E y := ⟨A.model.swap, A.kept, A.past⟩
theorem On.up {y} (A : On c cmds notes 0 m w κ E y) : On c cmds notes 2 w m κ E y := A.swap
theorem On.down {y} (A : On c cmds notes 2 m w κ E y) : On c cmds notes 0 w m κ E y := A.swap
theorem Can.bind {p : Relay e₀ α} {f : α → Relay e₀ β} {P} (h : Can g p c fun a c' => Can g (f a) c' P) : Can g (p >>= f) c P := by
  obtain ⟨⟨_, c'⟩, hr, a, rfl, r', hr', h⟩ := h
  have e : (p >>= f).run = p.run >>= fun o => o.elim (pure none) fun a => (f a).run :=
    congrArg (p.run >>= ·) (funext fun o => by cases o <;> rfl)
  exact ⟨r', by rw [e, via_bind, serve_seq]; exact fixed_bind' g _ _ ▸ (PMF.mem_support_bind_iff ..).2 ⟨_, hr, hr'⟩, h⟩
theorem Can.pure {a : α} {P} (h : P a c) : Can g (pure a) c P := ⟨(some a, c), mem_pure _, a, rfl, h⟩
theorem Can.mono {p : Relay e₀ α} {P P' : α → _ → Prop} (h : Can g p c P) (i : ∀ a c, P a c → P' a c) : Can g p c P' :=
  let ⟨r, hr, a, e, h⟩ := h; ⟨r, hr, a, e, i _ _ h⟩
theorem can_move {y : Move (upon caps (edited caps e₀))} {P} {r c'} (h : (r, c') ∈ (fixed g ((undo σ _ y).serve (rules σ).answer c)).support)
    (hP : P r c') : Can g (move y) c P := by
  refine ⟨(some r, c'), ?_, r, rfl, hP⟩
  rw [show (move y).run = call y >>= fun a => pure (some a) from rfl, via_bind, via_call, serve_seq]
  exact fixed_bind' g _ _ ▸ (PMF.mem_support_bind_iff ..).2 ⟨_, h, mem_pure _⟩

/-- Any program of an honest party meets the resources as the model's host says. -/
theorem served (G : Good i) (p : Party γ) (y) : fixed g ((p.via ({ protocol caps with ideal := edited caps e₀ } : Protocol ..).route).serve
    ((upon caps (edited caps e₀)).link bad i) y) = lawWith (host e₀ g i) p y := by
  refine (congrArg (fixed g) (serve_via ..)).trans ((fixed_serve ..).trans ?_)
  congr 1; funext c s
  rcases c with (y | y) | y
  · rfl
  · exact (fixed_bind' ..).trans ((PMF.bind_pure _).trans (fixed_map ..))
  · show PMF.pure (if bad i then _ else _) = _
    rw [if_neg G.hon]; rfl
theorem can_step {y y' o l} (A : At (back c) cmds notes i m w y) (h : May cmds i n x)
    (hr : (((o, l), m', κ'), y') ∈ (lawWith (host e₀ g i) (Played.step σ i n m (c.state i).2 x) y).support) :
    Can g (go i n x) c fun r c' => r = (o.map (·.2.2)).getD 0 ∧ At (back c') (begun cmds i n x) (l.map (i, n, ·) ++ notes) i m' w y' ∧
      c'.state = update c.state i (m', κ') ∧ c'.log = c.log.add (.step i n x o l) := by
  have ok : ¬ (back c).log.Corrupt i ∧ (capped _ caps).allows (back c).log i n x ∧ (x.isLeft → ∀ t, ¬ (back c).log.Started i n t) := by
    refine ⟨A.corrupt ▸ A.good.hon, ?_, fun l t s => ?_⟩
    · refine (Set.encard_le_encard (t := {(2, 0)}) fun y hy => ?_).trans (Set.encard_singleton _).le
      obtain ⟨h', S, msg, rfl | ⟨i, n', s⟩⟩ := hy
      · exact h.2 _ _ _ _ _ rfl
      · exact A.one _ _ _ _ _ _ _ ((A.started ..).1 s)
    · cases x
      · exact h.1 _ ((A.started ..).1 s)
      · cases l
  have bad' : c.log.Corrupt = bad := (corrupt_back _).symm.trans A.corrupt
  dsimp only [back] at ok
  rw [corrupt_back, started_back] at ok
  refine .bind (can_move (r := some (o, l)) (c' := ⟨c.log.add (.step i n x o l), update c.state i (m', κ'), y'⟩) ?_ (.pure ⟨rfl, ?_, rfl, rfl⟩))
  · rw [undo, serve_call, answer_step _ g c i n x () rfl ok, bad', link_eq, show c.shared = y from A.shared]
    refine (PMF.mem_support_map_iff ..).2 ⟨(((o, l), m', κ'), y'), (congrArg (_ ∈ PMF.support ·) (served A.good _ _)).mpr ?_, rfl⟩
    obtain rfl : (c.state i).1 = m := A.state
    exact hr
  · have e : back (⟨c.log.add (.step i n x o l), update c.state i (m', κ'), y'⟩ : Config (Game σ)) = next (back c) i n x (((o, l), m'), y') := by
      simp only [back, Controls.next]; congr 1; funext k; exact apply_update (fun _ (s : State) => s.1) c.state i (m', κ') k
    exact e ▸ A.next h _
theorem mem_eq {A : Type} {p : PMF A} {a} (h : p = .pure a) : a ∈ p.support := h ▸ mem_pure _
theorem mem_keeping {r : Machine.Result} {y y' t} (h : ((t, m'), y') ∈ (lawWith (host e₀ g i) r y).support) :
    ((t, m', κ), y') ∈ (lawWith (host e₀ g i) (Played.keeping κ r) y).support := by
  rw [Played.keeping, lawWith_map]; exact (PMF.mem_support_map_iff ..).2 ⟨_, h, rfl⟩
/-- A step that keeps the states of attempts. -/
theorem can_keep {y y' o l} {r : Machine.Result} (A : On c cmds notes i m w κ E y) (h : May cmds i n x)
    (e : ∀ κ, Played.step σ i n m κ x = Played.keeping κ r) (hr : (((o, l), m'), y') ∈ (lawWith (host e₀ g i) r y).support) :
    Can g (go i n x) c fun t c' => t = (o.map (·.2.2)).getD 0 ∧ On c' (begun cmds i n x) (l.map (i, n, ·) ++ notes) i m' w κ E y' :=
  (can_step (κ' := (c.state i).2) A.model h (e _ ▸ mem_keeping hr)).mono fun _ c' ⟨a, b, s, t⟩ => ⟨a, b, by
    rw [s, ← A.kept]; by_cases e : 2 = i
    · subst e; exact (congrArg (fun s : State => s.2) (update_self 2 _ c.state)).trans rfl
    · exact congrArg (fun s : State => s.2) (update_of_ne e ..), fun e he => t ▸ List.mem_cons_of_mem _ (A.past e he)⟩
theorem can_pure {y y' o l} {r : Machine.Result} (A : On c cmds notes i m w κ E y) (h : May cmds i n x)
    (e : ∀ κ, Played.step σ i n m κ x = Played.keeping κ r) (hr : lawWith (host e₀ g i) r y = .pure (((o, l), m'), y')) :
    Can g (go i n x) c fun t c' => t = (o.map (·.2.2)).getD 0 ∧ On c' (begun cmds i n x) (l.map (i, n, ·) ++ notes) i m' w κ E y' :=
  can_keep A h e (hr ▸ mem_pure _)
/-- A step of party 2 in an attempt. -/
theorem can_two {y y' o l} (A : On c cmds notes 2 m w κ E y) (h : May cmds 2 n x)
    (hr : (((o, l), m', κ'), y') ∈ (lawWith (host e₀ g 2) (Played.step σ 2 n m κ x) y).support) :
    Can g (go 2 n x) c fun t c' => t = (o.map (·.2.2)).getD 0 ∧
      On c' (begun cmds 2 n x) (l.map (2, n, ·) ++ notes) 2 m' w κ' (.step 2 n x o l :: E) y' :=
  (can_step A.model h (A.kept ▸ hr)).mono fun _ c' ⟨a, b, s, t⟩ => ⟨a, b, by rw [s]; exact congrArg (fun s : State => s.2) (update_self 2 _ c.state), fun e he =>
    t ▸ (List.mem_cons.1 he).elim (· ▸ List.mem_cons_self) fun he => List.mem_cons_of_mem _ (A.past e he)⟩
theorem can_look (A : On c cmds notes i m w κ E (z, B)) (y) : Can g (move (.ideal none (.inr (.inr y)))) c fun r c' =>
    r = some (B.look bad y).1 ∧ On c' cmds notes i m w κ E (z, (B.look bad y).2) := by
  obtain ⟨v, st, s⟩ := c
  obtain rfl : s = (z, B) := A.model.shared
  refine can_move (r := some (B.look bad y).1) (c' := ⟨v, st, z, (B.look bad y).2⟩) ?_ ⟨rfl, A.model.shared' _, A.kept, A.past⟩
  rw [undo, serve_call, ← show v.Corrupt = bad from (corrupt_back v).symm.trans A.model.corrupt]
  simp only [Model.answer, Option.not_mem_none, false_imp_iff, implies_true, if_true]; exact mem_pure _
theorem can_name {b s} (A : On c cmds notes i m w κ E ((b, s), B)) (sid t) :
    Can g (Controls.name sid t) c fun _ c' => On c' cmds notes i m w κ E ((b.name caps bad sid t named0, s), B) := by
  obtain ⟨v, st, y⟩ := c
  obtain rfl : y = ((b, s), B) := A.model.shared
  refine .bind (can_move (r := some ()) (c' := ⟨v, st, (b.name caps bad sid t named0, s), B⟩) ?_ (.pure ⟨A.model.shared' _, A.kept, A.past⟩))
  rw [undo, serve_call, ← show v.Corrupt = bad from (corrupt_back v).symm.trans A.model.corrupt]
  simp only [Model.answer, Option.not_mem_none, false_imp_iff, implies_true, if_true]; exact mem_pure _
theorem can_offer (A : On c cmds notes i m w κ E (z, B)) (k) (p : Place) : Can g (offer k p) c fun _ c' =>
    On c' cmds notes i m w κ E (z, (B.look bad (.offer k (some (p.at, 0)) (some p.at))).2) :=
  .bind ((can_look A _).mono fun _ _ h => .pure h.2)
/-- A round, after a step that sent v at the place p. -/
theorem can_round {cmds' notes' E' l p v} (hp : Owns i p) (F : Fresh B₀ j) (rk : rankOf p = j) (h : Can g (go i n x) c fun t c' =>
    t = l ∧ On c' cmds' notes' i m' w κ' E' (z', (B₀.act bad i (.send p.at v)).2)) :
    Can g (round i n x p) c fun y c' => y = (l, v) ∧ ∃ B', Fresh B' (j + 1) ∧ On c' cmds' notes' i m' w κ' E' (z', B') := by
  refine .bind (h.mono fun _ _ ⟨e, A⟩ => .bind ((can_look A _).mono fun _ c' ⟨e', A⟩ => ?_))
  rw [e, e', (sent_sum hp F rk v).1]
  exact ⟨(some (l, v), c'), mem_pure _, _, rfl, rfl, _, (sent_sum hp F rk v).2, A⟩
theorem can_vow (A : On c cmds notes i m w κ E (z, B)) {y p} (hp : Owns i p) (F : Fresh B j) (r : rankOf p = j) (a : p.attempt = none)
    (e : ∀ κ, Played.step σ i n m κ (.inr y) = Played.keeping κ (m.step i n (.inr y)))
    (e' : ∀ κ, Played.step σ i n m' κ (.inr .committed) = Played.keeping κ (m'.step i n (.inr .committed)))
    (h : Run0 e₀ g i (m.step i n (.inr y)) z B = Run0 e₀ g i m'.quiet z (B.act bad i (.commit p.at 0)).2)
    (h' : m'.step i n (.inr .committed) = m'.given (act (.release p.at)) m''.quiet) :
    Can g (vow i n y p) c fun _ c' => ∃ B', B'.leave i = some p.at ∧ B'.Passes bad p.at ∧ Fresh B' (j + 1) ∧
      On c' cmds notes i m'' w κ E (z, B') := by
  obtain ⟨f₁, f₂, f₃, f₄⟩ := vowed_facts hp F r a 0
  refine .bind ((can_pure (x := .inr y) (o := none) (l := []) A trivial e h).mono fun _ _ ⟨_, A⟩ => .bind ((can_offer A _ _).mono fun _ _ A =>
    .bind ((can_pure (x := .inr .committed) (o := none) (l := []) (m' := m'') (y' := (z, vowed i B p 0)) A trivial e' ?_).mono
      fun _ _ ⟨_, A⟩ => .pure ⟨_, f₂, f₃.2 rfl, f₄, A⟩)))
  rw [h']; exact run_release f₁
theorem can_plain {p : Prog Oracle Oracle.Answer (Option α)} (n : NoDraw p) {a} (e : Hop.eval g p = some a) {P} (h : P a c) :
    Can g (OptionT.mk (p.via fun z => call (Move.oracle (S := upon caps (edited caps e₀)) z)) : Relay e₀ α) c P := by
  refine ⟨(some a, c), ?_, a, rfl, h⟩
  rw [← e]; clear e h
  show _ ∈ (fixed g (((p.via fun z => call (Move.oracle (S := upon caps (edited caps e₀)) z)).via (undo σ _)).serve _ c)).support
  induction p with
  | ret => exact mem_pure _
  | draw => exact n.elim
  | ask z k ih => exact fixed_bind' g _ _ ▸ (PMF.mem_support_bind_iff ..).2 ⟨(g z, c), mem_pure _, ih _ (n _)⟩

/-! ## From a step of the model to the step of the code -/
theorem always_mem {q : γ → Prop} {p : Party γ} (h : Played.Always q p) {y r} (hr : r ∈ (lawWith (host e₀ g i) p y).support) : q r.1 := by
  induction p generalizing y with
  | ret a => exact (PMF.mem_support_pure_iff ..).1 hr ▸ h
  | draw d k ih => obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) hr
  | ask x k ih => obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b.1 (h b.1) hr
/-- A result stays possible if the rest of the program changes only where it cannot give this result. -/
theorem mem_swap {p : Party γ} {k k' : γ → Party β} {y r} (hr : r ∈ (lawWith (host e₀ g i) (p >>= k) y).support)
    (same : ∀ a y', r ∈ (lawWith (host e₀ g i) (k a) y').support → k' a = k a) : r ∈ (lawWith (host e₀ g i) (p >>= k') y).support := by
  induction p generalizing y with
  | ret a => show r ∈ (lawWith _ (k' a) y).support; rw [same a y hr]; exact hr
  | draw d _ ih => obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact (PMF.mem_support_bind_iff ..).2 ⟨b, hb, ih b hr⟩
  | ask x _ ih => obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact (PMF.mem_support_bind_iff ..).2 ⟨b, hb, ih b.1 hr⟩
theorem drawn {A Ω : Type} {q : PMF A} {μ : PMF Ω} {P} (h : Mixes q μ P) {ω} (hω : ω ∈ μ.support) : ∃ a ∈ q.support, P ω a := by
  obtain ⟨k, rfl, h⟩ := h
  obtain ⟨a, ha⟩ := (k ω).support_nonempty
  exact ⟨a, (PMF.mem_support_bind_iff ..).2 ⟨ω, hω, ha⟩, h ω hω a ha⟩
theorem near_mem {p : Machine.Result} {p' : Stepped} (h : Near (.fixed g) ora (Played.Both 2) p p') {t y y'}
    (hm : ((t, m), y') ∈ (lawWith (host e₀ g 2) p y).support) :
    ∃ κ, ((t, m, κ), y') ∈ (lawWith (host e₀ g 2) p' y).support ∧ ∀ n, Played.Holds 2 (m.runs n) (κ n) := by
  have e := h.via ({ protocol caps with ideal := edited caps e₀ } : Protocol ..).route (ora' := oracle (upon caps (edited caps e₀))) (fun _ => rfl) _
    ((upon caps (edited caps e₀)).link bad 2) (fun _ _ => rfl) y ()
  rw [Witness.law_fixed, Witness.law_fixed, served good2, served good2] at e
  obtain ⟨_, hr, r⟩ := Witness.lifted_mem e (fun a b a' r r' => Prod.ext (Prod.ext (Prod.ext (r.1.1.trans r'.1.1.symm)
    (r.1.2.1.symm.trans r'.1.2.1)) (r.2.1.trans r'.2.1.symm)) rfl) ((PMF.mem_support_map_iff ..).2 ⟨_, hm, rfl⟩)
  obtain ⟨⟨⟨y', m', κ⟩, w⟩, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨⟨e₁, e₂, link⟩, e₃, -⟩ := r
  dsimp only at e₁ e₂ e₃ link
  subst e₁ e₂ e₃
  exact ⟨κ, hw, link⟩
end Refine.MoulinUnaided.Forced
