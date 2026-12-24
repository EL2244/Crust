import Refine.MoulinBlock.Proof.GameOnline
import Refine.MoulinUnaided.Witness.Path
/-! # The moves of the relay of Block.Witness, in the game on the code -/
noncomputable section
namespace Refine.MoulinBlock.Forced
open Common Common.Threshold Common.Channels _root_.Moulin Finset Classical Function Refine.Feed
open Refine.MoulinUnaided (Setup KeyingFits Sized)
open _root_.Block _root_.Block.Middle
open _root_.Block.Witness hiding Can Can.bind Can.pure Can.mono Can.map can_reply can_go can_look can_name can_oracle can_round can_vow can_plain can_keygen delivers Delivers
open MoulinTracked.Signer (Slot row)
open IdealSigner (Oracle)
variable [g : Grade]
variable (σ : Setup)

abbrev Game := (onCode σ caps).scheme
/-- A move of the model's game, made in the game on the code. -/
def undo : (x : Move (scheme caps)) → Prog (Move (Game σ)) Move.Reply x.Reply
  | .oracle x => call (Q := Move (Game σ)) (R := Move.Reply) (.oracle x)
  | .step i run x => call (Q := Move (Game σ)) (R := Move.Reply) (.step i run x)
  | .corrupt i => Option.map Prod.fst <$> call (Q := Move (Game σ)) (R := Move.Reply) (.corrupt i)
  | .ideal i x => call (Q := Move (Game σ)) (R := Move.Reply) (.ideal i x)
abbrev rules : Model (Game σ) := modelWith (onCode σ caps) (model caps)
variable {σ} {α β γ : Type}
def back (c : Config (Game σ)) : Config (scheme caps) := ⟨backLog c.log, fun i => (c.state i).1, c.shared⟩
def Can (p : Relay α) (c : Config (Game σ)) (P : α → Config (Game σ) → Prop) : Prop :=
  ∃ r ∈ (fixed table ((p.via (undo σ)).serve (rules σ).answer c)).support, P r.1 r.2
/-- The model's state of the game, with the states that party 0 keeps and some past steps. -/
structure On (cmd) (c : Config (Game σ)) (k notes) (m : Machine) (b : Prep) (B : Board rounds) (κ : ℕ → Option Kept)
    (E : List (Event (Game σ))) : Prop where
  model : At cmd (back c) k notes m b B
  kept : (c.state 0).2 = κ
  past : ∀ e ∈ E, e ∈ c.log.events
variable {cmd : ℕ → Command τ} {c : Config (Game σ)} {k k' n j : ℕ} {notes : List (ℕ × Note τ)} {m m' m'' : Machine} {κ κ' : ℕ → Option Kept}
  {E : List (Event (Game σ))} {b b' : Prep} {B B' B₀ : Board rounds} {x : Command τ ⊕ In}
theorem Can.bind {p : Relay α} {f : α → Relay β} {P} (h : Can p c fun a c' => Can (f a) c' P) : Can (p >>= f) c P := by
  obtain ⟨r, hr, r', hr', h⟩ := h
  exact ⟨r', by rw [via_bind, serve_seq]; exact fixed_bind' table _ _ ▸ (PMF.mem_support_bind_iff ..).2 ⟨r, hr, hr'⟩, h⟩
theorem Can.pure {a : α} {P} (h : P a c) : Can (pure a) c P := ⟨(a, c), mem_pure _, h⟩
theorem Can.mono {p : Relay α} {P P' : α → _ → Prop} (h : Can p c P) (i : ∀ a c, P a c → P' a c) : Can p c P' :=
  let ⟨r, hr, h⟩ := h; ⟨r, hr, i _ _ h⟩
theorem Can.map {p : Relay α} {f : α → β} {P} (h : Can p c fun a => P (f a)) : Can (f <$> p) c P := by
  rw [map_eq_pure_bind]; exact .bind (h.mono fun _ _ => .pure)
theorem can_move {y : Move (scheme caps)} {P} {r c'} (h : (r, c') ∈ (fixed table ((undo σ y).serve (rules σ).answer c)).support)
    (hP : P r c') : Can (call y) c P := ⟨(r, c'), by rw [via_call]; exact h, hP⟩

/-- Any program of party 0 meets the resources as the model's host says. -/
theorem served (p : Party γ) (y) : fixed table ((p.via (protocol caps).route).serve ((scheme caps).link bad 0) y) =
    lawWith (real table caps bad 0) p y := by
  refine (congrArg (fixed table) (serve_via ..)).trans ((fixed_serve ..).trans ?_)
  congr 1; funext c s
  rcases c with (y | y) | y
  · rfl
  · exact (fixed_bind' ..).trans ((PMF.bind_pure _).trans (fixed_map ..))
  · show PMF.pure (if bad 0 then _ else _) = _
    rw [if_neg (by simp [bad])]; rfl
/-- The model's facts after a step. -/
theorem at_next {c : Config (scheme caps)} (A : At cmd c k notes m b B) {o l}
    (hx : x.isRight ∧ k' = k ∨ x = .inl (cmd k) ∧ n = k ∧ k' = k + 1) :
    At cmd ⟨c.log.add (.step 0 n x o l), update c.state 0 m', (b', 0), B'⟩ k' (l.map (n, ·) ++ notes) m' b' B' := by
  obtain ⟨T, -, -⟩ := A
  refine ⟨⟨?_, fun i n' t => ?_, fun i n' y => ?_⟩, update_self 0 m' c.state, rfl⟩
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
/-- A step of party 0 on code. -/
theorem can_go (one : One cmd) (A : On cmd c k notes m b B κ E) {o l} (hx : x.isRight ∧ k' = k ∨ x = .inl (cmd k) ∧ n = k ∧ k' = k + 1)
    (hr : (((o, l), m', κ'), (b', 0), B') ∈ (Run0 table (Played.step σ 0 n m κ x) (b, 0) B).support) :
    Can (go n x) c fun r c' => (r = o ∧ c'.log = c.log.add (.step 0 n x o l)) ∧
      On cmd c' k' (l.map (n, ·) ++ notes) m' b' B' κ' (.step 0 n x o l :: E) := by
  have T := A.model.told
  have ok : ¬ (back c).log.Corrupt 0 ∧ (model caps).allows (back c).log 0 n x ∧ (x.isLeft → ∀ t, ¬ (back c).log.Started 0 n t) := by
    refine ⟨T.corrupt ▸ by simp [bad], ?_, fun e t s => ?_⟩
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
  have bad' : c.log.Corrupt = bad := (corrupt_back _).symm.trans T.corrupt
  dsimp only [back] at ok
  rw [corrupt_back, started_back] at ok
  refine .map (can_move (r := some (o, l)) (c' := ⟨c.log.add (.step 0 n x o l), update c.state 0 (m', κ'), (b', 0), B'⟩) ?_
    ⟨⟨rfl, rfl⟩, ?_, congrArg (fun s : State => s.2) (update_self 0 _ c.state), fun e he =>
      (List.mem_cons.1 he).elim (· ▸ List.mem_cons_self) fun he => List.mem_cons_of_mem _ (A.past e he)⟩)
  · have law : fixed table ((rules σ).answer (.step 0 n x) c) =
        (fixed table (((Game σ).step 0 n x () (c.state 0)).serve ((Game σ).link c.log.Corrupt 0) c.shared)).map
          fun r => (some r.1.1, ⟨c.log.add (.step 0 n x r.1.1.1 r.1.1.2), update c.state 0 r.1.2, r.2⟩) := by
      refine (congrArg (fixed table) (if_pos ok)).trans ?_
      show (PMF.pure ()).bind _ = _
      rw [PMF.pure_bind]
      exact (fixed_bind' table (((Game σ).step 0 n x () (c.state 0)).serve ((Game σ).link c.log.Corrupt 0) c.shared) _).trans
        (congrArg (PMF.bind _) (funext fun ⟨⟨_, _⟩, _⟩ => by show PMF.pure _ = PMF.pure _; congr!))
    rw [undo, serve_call, law, bad', link_eq, show c.shared = _ from A.model.shared]
    refine (PMF.mem_support_map_iff ..).2 ⟨(((o, l), m', κ'), (b', 0), B'), (congrArg (_ ∈ PMF.support ·) (served _ _)).mpr ?_, rfl⟩
    obtain rfl : (c.state 0).1 = m := A.model.state
    obtain rfl := A.kept
    exact hr
  · have e : back (⟨c.log.add (.step 0 n x o l), update c.state 0 (m', κ'), (b', 0), B'⟩ : Config (Game σ)) =
        ⟨(back c).log.add (.step 0 n x o l), update (back c).state 0 m', (b', 0), B'⟩ := by
      simp only [back]; congr 1; funext k; exact apply_update (fun _ (s : State) => s.1) c.state 0 (m', κ') k
    exact e ▸ at_next A.model hx
theorem mem_keeping {r : Machine.Result} {z y' t} (h : ((t, m'), y') ∈ (Run0 table r z B).support) :
    ((t, m', κ), y') ∈ (Run0 table (Played.keeping κ r) z B).support := by
  rw [Played.keeping, Run0, lawWith_map]; exact (PMF.mem_support_map_iff ..).2 ⟨_, h, rfl⟩
theorem On.less {e} (A : On cmd c k notes m b B κ (e :: E)) : On cmd c k notes m b B κ E :=
  ⟨A.model, A.kept, fun e he => A.past e (List.mem_cons_of_mem _ he)⟩
/-- A step that keeps the states of attempts. -/
theorem can_keep (one : One cmd) (A : On cmd c k notes m b B κ E) {o l} {r : Machine.Result}
    (hx : x.isRight ∧ k' = k ∨ x = .inl (cmd k) ∧ n = k ∧ k' = k + 1) (e : Played.step σ 0 n m κ x = Played.keeping κ r)
    (hr : (((o, l), m'), (b', 0), B') ∈ (Run0 table r (b, 0) B).support) :
    Can (go n x) c fun r c' => r = o ∧ On cmd c' k' (l.map (n, ·) ++ notes) m' b' B' κ E :=
  (can_go one A hx (e ▸ mem_keeping hr)).mono fun _ _ h => ⟨h.1.1, h.2.less⟩
theorem On.shared (A : On cmd c k notes m b B κ E) (b' B') : On cmd ⟨c.log, c.state, (b', 0), B'⟩ k notes m b' B' κ E :=
  ⟨⟨A.model.told, A.model.state, rfl⟩, A.kept, A.past⟩
theorem can_look (A : On cmd c k notes m b B κ E) (y) :
    Can (look y) c fun r c' => r = some (B.look bad y).1 ∧ On cmd c' k notes m b (B.look bad y).2 κ E := by
  obtain ⟨v, st, s⟩ := c
  obtain rfl : s = ((b, 0), B) := A.model.shared
  refine can_move (r := some (B.look bad y).1) (c' := ⟨v, st, (b, 0), (B.look bad y).2⟩) ?_ ⟨rfl, A.shared _ _⟩
  rw [undo, serve_call, ← show v.Corrupt = bad from (corrupt_back v).symm.trans A.model.told.corrupt]
  simp only [Model.answer, Option.not_mem_none, false_imp_iff, implies_true, if_true]; exact mem_pure _
theorem can_name (A : On cmd c k notes m b B κ E) (sid t) :
    Can (Block.Witness.name sid t) c fun _ c' => On cmd c' k notes m (b.name caps bad sid t named0) B κ E := by
  obtain ⟨v, st, s⟩ := c
  obtain rfl : s = ((b, 0), B) := A.model.shared
  refine .map (can_move (r := some ()) (c' := ⟨v, st, (b.name caps bad sid t named0, 0), B⟩) ?_ (A.shared _ _))
  rw [undo, serve_call, ← show v.Corrupt = bad from (corrupt_back v).symm.trans A.model.told.corrupt]
  simp only [Model.answer, Option.not_mem_none, false_imp_iff, implies_true, if_true]; exact mem_pure _
theorem can_coin (A : On cmd c k notes m b B κ E) {sid} (h : b.Tosses caps sid) (y) :
    Can (coin sid) c fun r c' => r = y ∧ On cmd c' k notes m (b.toss sid y) B κ E := by
  obtain ⟨v, st, s⟩ := c
  obtain rfl : s = ((b, 0), B) := A.model.shared
  refine .map (can_move (r := some (some y)) (c' := ⟨v, st, (b.toss sid y, 0), B⟩) ?_ ⟨rfl, A.shared _ _⟩)
  rw [undo, serve_call]
  simp only [Model.answer, Option.not_mem_none, false_imp_iff, implies_true, if_true]
  show _ ∈ (fixed table (_ <$> (scheme caps).ideal v.Corrupt none (.inl (.coin sid)) ((b, 0), B))).support
  simp only [Prep.answer, if_pos h]
  exact mem_bind y (mem_unif _) (mem_pure _)
/-- A round, after a step that sent v at the place p. -/
theorem can_round {notes' E' o p v} (hp : Pair01 p) (F : Fresh B₀ j) (rk : rankOf p = j) (h : Can (go n x) c fun t c' =>
    t = o ∧ On cmd c' k' notes' m' b' (B₀.act bad 0 (.send p.at v)).2 κ' E') :
    Can (round n x p) c fun y c' => y = (o, v) ∧ ∃ B', (B'.sent p.at 0 = some v ∧ Stops.Keeps B₀ B') ∧ Fresh B' (j + 1) ∧
      On cmd c' k' notes' m' b' B' κ' E' := by
  have e : (B₀.act bad 0 (.send p.at v)).2.sent = put B₀.sent p.at 0 v := if_pos ⟨hp.member, (F _ rk.ge).1⟩
  refine .bind (h.mono fun _ _ ⟨e₁, A⟩ => .bind ((can_look A _).mono fun _ c' ⟨e', A⟩ =>
    .pure ⟨?_, _, ⟨?_, fun a u s => ?_⟩, (sent_sum hp F rk v).2, A⟩))
  · rw [e₁, e', (sent_sum hp F rk v).1]; rfl
  · exact (congrFun₂ e ..).trans ((put_apply ..).trans (if_pos ⟨rfl, rfl⟩))
  · refine (congrFun₂ e ..).trans ((put_apply ..).trans ((if_neg fun q => ?_).trans s))
    rw [q.1, (F _ rk.ge).1] at s; cases s
theorem can_vow (one : One cmd) (A : On cmd c k notes m b B κ E) {y p} (hp : Pair01 p) (F : Fresh B j) (r : rankOf p = j) (a : p.attempt = none)
    (e : Played.step σ 0 n m κ (.inr y) = Played.keeping κ (m.step 0 n (.inr y)))
    (e' : Played.step σ 0 n m' κ (.inr .committed) = Played.keeping κ (m'.step 0 n (.inr .committed)))
    (h : Run0 table (m.step 0 n (.inr y)) (b, 0) B = Run0 table m'.quiet (b, 0) (B.act bad 0 (.commit p.at 0)).2)
    (h' : m'.step 0 n (.inr .committed) = m'.given (act (.release p.at)) m''.quiet) :
    Can (vow n y p) c fun _ c' => ∃ B', (B'.act bad 0 (.passes p.at)).1 ∧ Fresh (B'.act bad 0 (.passes p.at)).2 (j + 1) ∧
      On cmd c' k notes m'' b B' κ E := by
  obtain ⟨f₁, f₂, f₃⟩ := vowed_facts hp F r a
  refine .bind ((can_keep (o := none) (l := []) (m' := m') (b' := b) (B' := (B.act bad 0 (.commit p.at 0)).2) one A (.inl ⟨rfl, rfl⟩) e
    ((congrArg (_ ∈ PMF.support ·) h).mpr (mem_pure _))).mono fun _ _ ⟨_, A⟩ =>
    .bind ((can_look A _).mono fun _ _ ⟨_, A⟩ => .bind ((can_keep (o := none) (l := []) (m' := m'') (b' := b) (B' := vowed B p) one A
      (.inl ⟨rfl, rfl⟩) e' ?_).mono fun _ _ ⟨_, A⟩ => .pure ⟨_, f₂, f₃, A⟩)))
  rw [h']; exact (congrArg (_ ∈ PMF.support ·) (run_release f₁)).mpr (mem_pure _)
theorem can_plain {p : Prog Oracle Oracle.Answer α} (n : NoDraw p) (c : Config (Game σ)) : Can (p.via oracle) c fun _ c' => c' = c := by
  induction p with
  | ret => exact .pure rfl
  | draw => exact n.elim
  | ask z k ih => exact .bind (p := oracle z) (can_move (r := table z) (c' := c) (mem_pure _) (ih _ (n _)))

/-! ## From a step of the model to the step of the code -/
theorem always_mem {q : γ → Prop} {p : Party γ} (h : Played.Always q p) {y r} (hr : r ∈ (lawWith (real table caps bad 0) p y).support) :
    q r.1 := by
  induction p generalizing y with
  | ret a => exact (PMF.mem_support_pure_iff ..).1 hr ▸ h
  | draw d k ih => obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) hr
  | ask x k ih => obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b.1 (h b.1) hr
theorem near_mem {p : Machine.Result} {p' : Stepped} (h : Near (.fixed table) ora (Played.Both 0) p p') {t y y'}
    (hm : ((t, m), y') ∈ (lawWith (real table caps bad 0) p y).support) :
    ∃ κ, ((t, m, κ), y') ∈ (lawWith (real table caps bad 0) p' y).support ∧ ∀ n, Played.Holds 0 (m.runs n) (κ n) := by
  have e := h.via (protocol caps).route (ora' := Feed.oracle (scheme caps)) (fun _ => rfl) _ ((scheme caps).link bad 0) (fun _ _ => rfl) y ()
  rw [MoulinUnaided.Witness.law_fixed, MoulinUnaided.Witness.law_fixed, served, served] at e
  obtain ⟨_, hr, r⟩ := MoulinUnaided.Witness.lifted_mem e (fun a b a' r r' => Prod.ext (Prod.ext (Prod.ext (r.1.1.trans r'.1.1.symm)
    (r.1.2.1.symm.trans r'.1.2.1)) (r.2.1.trans r'.2.1.symm)) rfl) ((PMF.mem_support_map_iff ..).2 ⟨_, hm, rfl⟩)
  obtain ⟨⟨⟨y', m', κ⟩, w⟩, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨⟨e₁, e₂, link⟩, e₃, -⟩ := r
  dsimp only at e₁ e₂ e₃ link
  subst e₁ e₂ e₃
  exact ⟨κ, hw, link⟩
end Refine.MoulinBlock.Forced
