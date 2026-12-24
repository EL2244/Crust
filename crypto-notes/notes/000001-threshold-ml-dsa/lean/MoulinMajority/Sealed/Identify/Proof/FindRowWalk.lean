import MoulinMajority.Sealed.Identify.Proof.FindRowWalkRules
import MoulinMajority.Proof.Findings.AuditRunWalk
/-! # The coordinator draws the rows of the audit after the salt -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Row
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sealed.Identify.Split
open MoulinMajority.Find (RowEvent rowDraw rowDraw_aud)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {V α β : Type} {D : Form G V} {k : ℕ} (dec : Reader G) (t : Task G) (key : KeyInfo) (c : Party G → ℕ)

/-- The further fields of the reply to round n + 1. -/
def further (n : ℕ) (old : Broadcast G) (h : Record G) (b : Party G → Message G) : Coordinator D (Broadcast G) :=
  if t.slots ≠ 0 ∧ n = 6 then (fun A => { word := h.log.word t A }) <$> oracles (call (Ora.a key.rho))
  else if t.slots ≠ 0 ∧ 3 ≤ n then pure { word := if n = 10 then h.log.clear t b else 0 } else match n with
  | 1 => pure { sid := h.salt }
  | 2 => drawn do
    let u ← given (unif (Finset (Fin 64))) fun u => #u = t.audits ∧ ∀ c ∈ u, c.val < t.candidates
    let g ← unif (Fin 40 → Fin 90112 → Bool)
    pure { audited := u.image (·.val), rows := fun i n => g (.ofNat 40 i) (.ofNat 90112 n) }
  | 3 => (fun A => { word := ofQ fun k => nth (imageOf A (after (2816 * candidateOf t old (k / 1536)) (h.log.roundingSum t))) (k % 1536) }) <$>
      oracles (call (Ora.a key.rho))
  | _ => pure {}
def viewOf (n : ℕ) (h : Record G) (b : Party G → Message G) (r : Broadcast G) : View G := let v := replyTo t false b r
  if t.slots = 0 then v else { v with priv := fun j => { v.priv j with received := fun d _ => h.log.gives t (n + 1) b d j } }
/-- The step after these fields are known. -/
def tail (κ : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) (n : ℕ) (old : Broadcast G) (h : Record G) (m : Party G → Inner G × Option Mark)
    (r : Broadcast G) : Coordinator D (Finding G ⊕ PrepResult G × Record G × (Party G → Input G V)) := do
  let b (j : Party G) := (m j).1.1; let v := viewOf t n h b r
  let names ← if n = 3 then h.unbound t old.audited m else pure []
  if names ≠ [] then return .inl { blamed := names }
  let (h', x') ← h.wrap (taggers t n) m v
  if n = 3 ∧ ¬ (h.log.audit t old b).2 ∨ n = 2 ∧ ¬ h.log.SquaresOk t b then .inl <$> h'.disclose t c else early dec t key c (κ v.broadcast v.broadcast.list) h' x'
def onward (κ : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) (n : ℕ) (old : Broadcast G) :
    Finding G ⊕ Record G × (Party G → Inner G × Option Mark) → Coordinator D (Finding G ⊕ PrepResult G × Record G × (Party G → Input G V))
  | .inl y => pure (.inl y)
  | .inr (h, m) => further t key n old h (fun j => (m j).1.1) >>= tail dec t key c κ n old h m
theorem ite_bind {c : Prop} {_ : Decidable c} (p q : Coordinator D α) (f : α → Coordinator D β) :
    (if c then p else q) >>= f = if c then p >>= f else q >>= f := by split_ifs <;> rfl
theorem early_send (s κ) (h : Record G) (x : Party G → Input G V) : early (D := D) dec t key c (.send s κ) h x =
    give (taggers t h.log.rounds.length) false c x >>= fun w =>
      (if h.log.rounds.length = 1 then (Record.dealt t h w).elim (pure ∘ .inl) fun z => (.inr ⟨·, z.2⟩) <$> salted ⟨t, c, z.1, fun j => (z.2 j).1.1⟩
        else (·.map id (h, ·)) <$> h.opened dec t (taggers t h.log.rounds.length) (fun j => j ∉ t.signers ∧ s.step matches .commit) c w) >>=
      onward dec t key c κ h.log.rounds.length (h.log.rounds.getLast?.elim {} (·.2.broadcast)) := by
  rw [early]
  refine congrArg _ (funext fun w => ?_)
  dsimp only
  rw [← ite_bind]
  refine congrArg _ (funext fun y => ?_)
  rcases y with y | ⟨h', m⟩
  · rfl
  rw [onward]; delta further; rw [ite_bind, ite_bind]
  refine ite_congr rfl (fun _ => rfl) fun _ => ite_congr rfl (fun _ => rfl) fun _ => ?_
  generalize h.log.rounds.length = n
  rcases n with _ | _ | _ | _ | n <;> rfl
variable {dec t key c}
theorem keeps_further (n old) (h : Record G) (b) : Split.Keeps (all D) (further t key n old h b) fun _ => True := by
  unfold further
  refine .ite (fun _ => .map (Keeps.oracles _)) fun _ => .ite (fun _ => .pure trivial) fun _ => ?_
  split
  exacts [.pure trivial, (Keeps.drawn _).any, .map (Keeps.oracles _), .pure trivial]
/-- The record h' goes on from h. -/
def Grows (h h' : Record G) : Prop := h'.no = h.no ∧ h'.nonces = h.nonces ∧ h'.rid = h.rid ∧ h'.seeds = h.seeds ∧ h'.keys = h.keys ∧ h'.salt = h.salt ∧
  h.log.rounds <+: h'.log.rounds
/-- No salt was drawn, and at most one disclosure was noted, for a record that meets P. -/
def Noted (t : Task G) (P : Record G → Prop) (m : Held G) (L : Trace G) (m' : Held G) (L' : Trace G) : Prop :=
  L' = L ∧ m'.salts = m.salts ∧ (m'.shown = m.shown ∨ ∃ d, m'.shown = d :: m.shown ∧ d.t = t ∧ P d.h)
theorem Noted.mono {P P' : Record G → Prop} {m m₁ m' : Held G} {L L'} (u : Noted t P m₁ L m' L') (a : m₁.salts = m.salts) (b : m₁.shown = m.shown)
    (h : ∀ x, P x → P' x) : Noted t P' m L m' L' := ⟨u.1, u.2.1.trans a, b ▸ u.2.2.imp id fun ⟨d, x, y, z⟩ => ⟨d, x, y, h _ z⟩⟩
theorem gives_modify {f : Held G → Held G} {g : PUnit → Coordinator D α} {m L Q} (h : Split.Gives (all D) (g ⟨⟩) (f m) L Q) :
    Split.Gives (all D) (modify f >>= g) m L Q := h
theorem gives_disclose (h : Record G) (m L) : Split.Gives (all D) (h.disclose (D := D) t c) m L fun _ => Noted t (· = h) m L := by
  have quit {y : Finding G} {m' : Held G} (a : m'.salts = m.salts) (b : m'.shown = m.shown) :
      Split.Gives (all D) (pure y : Coordinator D _) m' L fun _ => Noted t (· = h) m L := .pure ⟨rfl, a, .inl b⟩
  unfold Record.disclose
  refine (keeps_give _ _ _).then fun w m₁ _ a₁ b₁ => (keeps_unwrapped _ _ _ _ _ _).then fun y m₂ _ a₂ b₂ => ?_
  have a := a₂.trans a₁; have b := b₂.trans b₁
  rcases y with y | y
  · exact quit a b
  dsimp only
  split_ifs
  · exact quit a b
  refine Keeps.then (P := fun _ => True) (Keeps.any (Keeps.each (P := fun _ _ => True) fun i => ?_)) fun bound m₃ _ a₃ b₃ => ?_
  · refine .ite (fun _ => Keeps.bind (Keeps.mapM (R := fun _ _ => True) (fun j => ?_) _) fun _ _ =>
      Keeps.bind (Keeps.mapM (R := fun _ _ => True) (fun j => ?_) _) fun _ _ => .pure trivial) fun _ => .pure trivial <;> exact (Keeps.point _).any
  split_ifs
  · exact quit (a₃.trans a) (b₃.trans b)
  refine gives_modify ?_
  refine Keeps.then (P := fun _ => True) (Keeps.any (Keeps.each (P := fun _ _ => True) fun i => ?_)) fun o m₄ _ a₄ b₄ => ?_
  · refine .ite (fun _ => Keeps.bind (Keeps.each (P := fun _ _ => True) fun j => ?_) fun _ _ =>
      Keeps.bind (Keeps.each (P := fun _ _ => True) fun j => ?_) fun _ _ => .pure trivial) fun _ => .pure trivial
    · exact .ite (fun _ => (Keeps.point _).bind fun _ _ => (Keeps.point _).bind fun _ _ => .pure trivial) fun _ => .pure trivial
    · exact .ite (fun _ => (Keeps.point _).any) fun _ => .pure trivial
  exact .pure ⟨rfl, a₄.trans (a₃.trans a), .inr ⟨_, b₄.trans (congrArg _ (b₃.trans b)), rfl, rfl⟩⟩
theorem Grows.refl (h : Record G) : Grows h h := ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.prefix_rfl⟩
/-- The record after the reply v to the messages m. -/
def Next (h : Record G) (m : Party G → Inner G × Option Mark) (v : View G) (h' : Record G) : Prop :=
  ∃ th, Grows { h with th := th, log.rounds := h.log.rounds ++ [(fun j => (m j).1.1, v)] } h'
theorem Next.grows {h h' : Record G} {m v} (u : Next h m v h') : Grows h h' := by
  obtain ⟨_, a, b, c, d, e, f, g⟩ := u
  exact ⟨a, b, c, d, e, f, (List.prefix_append ..).trans g⟩
theorem gives_tail {κ : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)} {n old} {h : Record G} {m r} (one : 1 ≤ h.log.rounds.length)
    (ih : ∀ r l h x m L, 2 ≤ h.log.rounds.length → Split.Gives (all D) (early (D := D) dec t key c (κ r l) h x) m L fun _ => Noted t (Grows h) m L) (s L) :
    Split.Gives (all D) (tail (D := D) dec t key c κ n old h m r) s L fun _ => Noted t (Next h m (viewOf t n h (fun j => (m j).1.1) r)) s L := by
  unfold tail; dsimp only
  rw [← ite_bind]
  refine Keeps.then (P := fun _ => True) (.ite (fun _ => keeps_unbound _ _) fun _ => .pure trivial) fun names m₁ _ a₁ b₁ => ?_
  by_cases e : names ≠ []
  · rw [if_pos e]; exact .pure ⟨rfl, a₁, .inl b₁⟩
  rw [if_neg e]
  refine (keeps_wrap _ _ _).then fun y m₂ ⟨th, u⟩ a₂ b₂ => ?_
  obtain ⟨h', x'⟩ := y
  obtain rfl : h' = _ := u
  dsimp only
  split_ifs
  · exact .map ((gives_disclose _ m₂ L).mono fun _ _ _ z => z.mono (a₂.trans a₁) (b₂.trans b₁) fun _ w => ⟨th, w ▸ .refl _⟩)
  · exact (ih _ _ _ _ m₂ L (by simp only [List.length_append, List.length_singleton]; omega)).mono fun _ _ _ z =>
      z.mono (a₂.trans a₁) (b₂.trans b₁) fun _ w => ⟨th, w⟩
theorem gives_early (p : PreCommit G (PrepResult G)) : ∀ h x m L, 2 ≤ h.log.rounds.length →
    Split.Gives (all D) (early (D := D) dec t key c p h x) m L fun _ => Noted t (Grows h) m L := by
  induction p with
  | done κ => exact fun h x m L _ => .pure ⟨rfl, rfl, .inl rfl⟩
  | fail => exact fun h x m L _ => .map ((gives_disclose h m L).mono fun _ _ _ z => z.mono rfl rfl fun _ w => w ▸ .refl _)
  | ask z => exact z.elim
  | send s κ ih =>
    intro h x m L two
    rw [early_send]
    refine (keeps_give _ _ _).then fun w m₁ _ a₁ b₁ => ?_
    rw [if_neg (by omega)]
    refine (Keeps.map (R := fun y => ∀ z, y = .inr z → z.1 = h) ((keeps_opened _ _ _).mono fun y _ z e => ?_)).then fun y m₂ u a₂ b₂ => ?_
    · cases y <;> cases e; rfl
    rcases y with y | ⟨h', m'⟩
    · exact .pure ⟨rfl, a₂.trans a₁, .inl (b₂.trans b₁)⟩
    obtain rfl : h' = h := u _ rfl
    exact (keeps_further _ _ _ _).then fun r m₃ _ a₃ b₃ => (gives_tail (by omega) ih m₃ L).mono fun _ _ _ z =>
      z.mono (a₃.trans (a₂.trans a₁)) (b₃.trans (b₂.trans b₁)) fun _ w => w.grows

/-! ## The batch with salt number k -/
variable (k) (e : Shot G → Fn G → Party G → ℕ → Pair) (ε : ℝ≥0∞)
def Before (m : Held G) : Prop := m.salts ≤ k ∧ ∀ d ∈ m.shown, d.h.no ≠ k
/-- Up to the salt the code is worth at most ε, and after it the entry with number k stays. -/
structure Nice (p : Coordinator D α) : Prop where
  lead : ∀ m, Before k m → ∀ Ψ Φ, (∀ s u F a m', k < m'.salts → Ψ s u F a m' ≤ ind (Ev s k (e s F) u m')) → (∀ a m', Before k m' → Φ a m' ≤ ε) →
    Lead k Ψ Φ p m ≤ ε
  rest : ∀ m L, k < m.salts → Split.Gives (all D) p m L fun _ m' _ => k < m'.salts ∧ m'.shown.find? (·.h.no = k) = m.shown.find? (·.h.no = k)
variable {k e ε}
theorem ev_congr {s : Shot G} {x u} {m m' : Held G} (h : m'.shown.find? (·.h.no = k) = m.shown.find? (·.h.no = k)) : ind (Ev s k x u m') = ind (Ev s k x u m) := by
  unfold Ev; rw [h]
theorem Nice.bind {p : Coordinator D α} {f : α → Coordinator D β} (h : Nice k e ε p) (h' : ∀ a, Nice k e ε (f a)) : Nice k e ε (p >>= f) where
  lead m b Ψ Φ u v := (Lead.bind Ψ Φ).trans_le (h.lead m b _ _ (fun s w F a m' l => Top.gives ((h' a).rest m' [] l) fun _ _ _ z =>
    (u _ _ _ _ _ z.1).trans (ev_congr z.2).le) fun a m' b' => (h' a).lead m' b' Ψ Φ u v)
  rest m L l := .bind ((h.rest m L l).mono fun a m' L' z => ((h' a).rest m' L' z.1).mono fun _ _ _ w => ⟨w.1, w.2.trans z.2⟩)
theorem Nice.keeps {p : Coordinator D α} {P} (h : Split.Keeps (all D) p P) : Nice k e ε p where
  lead m b _ _ _ v := Lead.gives (h m []) fun _ _ _ z => ⟨z.2.2.2 ▸ nofun, v _ _ ⟨z.2.1 ▸ b.1, z.2.2.1 ▸ b.2⟩⟩
  rest m L l := (h m L).mono fun _ _ _ z => ⟨z.2.1 ▸ l, by rw [z.2.2.1]⟩
theorem Nice.pure (a : α) : Nice k e ε (Pure.pure a : Coordinator D α) := .keeps (Keeps.pure (P := fun _ => True) trivial)
theorem Nice.ite {c : Prop} {_ : Decidable c} {p q : Coordinator D α} (h : Nice k e ε p) (h' : Nice k e ε q) : Nice k e ε (if c then p else q) := by
  split_ifs; exacts [h, h']
theorem ind_le {p q : Prop} (h : p → q) : ind p ≤ ind q := by unfold ind; split_ifs <;> simp_all
theorem ind_zero {p : Prop} (h : ¬ p) {x : ℝ≥0∞} : ind p ≤ x := by unfold ind; rw [if_neg h]; exact zero_le
theorem none_before {m : Held G} (h : ∀ d ∈ m.shown, d.h.no ≠ k) : m.shown.find? (·.h.no = k) = none :=
  List.find?_eq_none.2 fun d u => by simpa using h d u
/-- The chance of a failed row, for the shot s and the streams F. -/
def rowMean (e : Shot G → Fn G → Party G → ℕ → Pair) (s : Shot G) (F : Fn G) : ℝ≥0∞ :=
  if s.t.Batch then avg (rowDraw s.t) fun r => ind (RowEvent s.t r (e s F)) else 0
theorem ext_of {s : Shot G} {u} {d : Shown G} {h : Record G} (ht : d.t = s.t) (g : Grows h d.h) (a : h.nonces = s.h.nonces ∧ h.rid = s.h.rid ∧
    h.seeds = s.h.seeds ∧ h.keys = s.h.keys ∧ h.salt = u ∧ ∃ y ∈ h.log.rounds[1]?, ∀ j, (y.2.priv j).received = handedOf s j) : Ext s d u := by
  obtain ⟨-, g₁, g₂, g₃, g₄, g₅, l, g₆⟩ := g
  obtain ⟨a₁, a₂, a₃, a₄, a₅, y, hy, a₆⟩ := a
  refine ⟨ht, g₁.trans a₁, g₂.trans a₂, g₃.trans a₃, g₄.trans a₄, g₅.trans a₅, y, ?_, a₆⟩
  rw [← g₆, Option.mem_def, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hy).1]; exact hy
/-- Round 3 of that batch, from the record h with two rounds. -/
theorem top_third {s : Shot G} {u F} (p : PreCommit G (PrepResult G)) {h : Record G} (x) {m : Held G} (two : h.log.rounds.length = 2) (no : h.no = k)
    (a : h.nonces = s.h.nonces ∧ h.rid = s.h.rid ∧ h.seeds = s.h.seeds ∧ h.keys = s.h.keys ∧ h.salt = u ∧
      ∃ y ∈ h.log.rounds[1]?, ∀ j, (y.2.priv j).received = handedOf s j) (l : k < m.salts) (b : ∀ d ∈ m.shown, d.h.no ≠ k) {Φ}
    (w : ∀ a m', k < m'.salts → Φ a m' ≤ ind (Ev s k (e s F) u m')) : Top Φ (early (D := D) dec s.t key c p h x) m ≤ rowMean e s F := by
  have quit {a m' x} (a₁ : m'.salts = m.salts) (b₁ : m'.shown = m.shown) : Φ a m' ≤ x :=
    (w a m' (a₁ ▸ l)).trans (ind_zero fun ⟨d, y, _⟩ => by rw [b₁, none_before b] at y; cases y)
  have noted {P : Record G → Prop} {a' m' L x} (z : Noted s.t P m [] m' L) (g : ∀ r, P r → Grows h r)
      (v : ∀ r, P r → s.t.Batch → ∀ y ∈ r.log.rounds[2]?, ind ((¬ ∀ c ∈ y.2.broadcast.audited, c < s.t.candidates) ∨ RowEvent s.t y.2.broadcast (e s F)) ≤ x) :
      Φ a' m' ≤ x := by
    obtain ⟨-, a₁, b₁ | ⟨d, b₁, ht, hd⟩⟩ := z
    · exact quit a₁ b₁
    refine (w a' m' (a₁ ▸ l)).trans ?_
    by_cases ev : Ev s k (e s F) u m'
    swap; · exact ind_zero ev
    obtain ⟨d', y, ev⟩ := ev
    rw [b₁, List.find?_cons_of_pos (by simpa using (g _ hd).1.trans no)] at y
    cases y
    obtain ⟨hb, y, hy, ev⟩ := ev.resolve_left (not_not.2 (ext_of ht (g _ hd) a))
    exact (ind_le fun _ => ev).trans (v _ hd hb y hy)
  cases p with
  | done κ => exact quit rfl rfl
  | fail =>
    refine Top.gives (P := fun _ => Noted s.t (· = h) m []) (.map (gives_disclose h m [])) fun _ _ _ z => noted z (fun _ e => e ▸ .refl _) fun _ e _ y hy => ?_
    rw [e, List.getElem?_eq_none two.le] at hy; cases hy
  | ask z => exact z.elim
  | send st κ =>
    rw [early_send]
    refine Top.keeps (keeps_give _ _ _) fun w m₁ _ a₁ b₁ => ?_
    rw [if_neg (by omega)]
    refine Top.keeps (Keeps.map (R := fun y => ∀ z, y = .inr z → z.1 = h) ((keeps_opened _ _ _).mono fun y _ z e => ?_)) fun y m₂ v a₂ b₂ => ?_
    · cases y <;> cases e; rfl
    rcases y with y | ⟨h', m'⟩
    · exact quit (a₂.trans a₁) (b₂.trans b₁)
    obtain rfl : h' = h := v _ rfl
    have fur (old b) : further (D := D) s.t key 2 old h' b = drawn (rowDraw s.t) := by
      unfold further; rw [if_neg (by omega), if_neg (by omega)]; rfl
    rw [onward, two, fur, Top.drawn]
    have step (r : Broadcast G) {x} (hx : s.t.Batch → ind ((¬ ∀ c ∈ r.audited, c < s.t.candidates) ∨ RowEvent s.t r (e s F)) ≤ x) (old) :
        Top Φ (tail (D := D) dec s.t key c κ 2 old h' m' r) m₂ ≤ x :=
      Top.gives (gives_tail (by omega) (fun r l => gives_early _) m₂ []) fun _ _ _ z =>
        noted (z.mono (a₂.trans a₁) (b₂.trans b₁) fun _ => id) (fun _ => Next.grows) fun q ⟨th, g⟩ hb y hy => by
          obtain ⟨l, g⟩ := g.2.2.2.2.2.2
          rw [← g, Option.mem_def, List.getElem?_append_left (by simp [two]), ← two, List.getElem?_concat_length] at hy
          cases hy
          refine le_of_eq_of_le ?_ (hx hb)
          unfold viewOf; dsimp only; split_ifs <;> rfl
    unfold rowMean
    split_ifs with hb
    · refine avg_le_avg fun r hr => step r (fun _ => ind_le fun z => z.resolve_left (not_not.2 fun c hc => ?_)) _
      have : s.t.attempts ≤ 32 := by obtain ⟨ok, S, key, K, e⟩ := hb; rw [e] at ok ⊢; exact ok.2.2.2.2.1
      exact mem_range.1 ((rowDraw_aud s.t this r hr).2 hc)
    · exact (avg_le_avg fun r _ => step r (fun z => (hb z).elim) _).trans (avg_const ..).le
theorem dealt_same {h : Record G} {w z} (u : Record.dealt t h w = .inr z) : z.1.log = h.log := by
  unfold Record.dealt at u; dsimp only at u; split_ifs at u; cases u; rfl
theorem salted_eq (x : Shot G) (g : Record G → Coordinator D α) (m : Held G) : (salted x >>= g) m =
    .ask (.inr (m, { salt := some { x with h.no := m.salts } })) fun a : Answer G =>
      g { x.h with no := m.salts, salt := a.salt } { m with salts := m.salts + 1 } := rfl
theorem further_one (old) (h : Record G) (b) : further (D := D) t key 1 old h b = pure { sid := h.salt } := by
  delta further; rw [if_neg (by omega), if_neg (by omega)]; rfl
/-- The reply to round 2 of the batch with salt number k. -/
theorem top_second {s : Shot G} {u F κ old} {m₀ : Party G → Inner G × Option Mark} {m : Held G} (hb : s.b = fun j => (m₀ j).1.1) (one : s.h.log.rounds.length = 1)
    (no : s.h.no = k) (l : k < m.salts) (b : ∀ d ∈ m.shown, d.h.no ≠ k) {Φ} (w : ∀ a m', k < m'.salts → Φ a m' ≤ ind (Ev s k (e s F) u m')) :
    Top Φ (tail (D := D) dec s.t key c κ 1 old { s.h with salt := u } m₀ { sid := u }) m ≤ rowMean e s F := by
  unfold tail; dsimp only
  rw [if_neg (by omega), pure_bind, if_neg (by simp)]
  refine Top.keeps (keeps_wrap _ _ _) fun y m₂ ⟨th, v⟩ a₂ b₂ => ?_
  obtain ⟨h', x'⟩ := y
  obtain rfl : h' = _ := v
  dsimp only
  rw [if_neg (fun z => z.elim (fun y => absurd y.1 (by omega)) fun y => absurd y.1 (by omega))]
  refine top_third (s := s) (u := u) (F := F) _ _ ?_ ?_ ?_ (a₂ ▸ l) (b₂ ▸ b) w
  · exact (List.length_append ..).trans (congrArg (· + 1) one)
  · exact no
  refine ⟨rfl, rfl, rfl, rfl, rfl, (fun j => (m₀ j).1.1, viewOf s.t 1 { s.h with salt := u } (fun j => (m₀ j).1.1) { sid := u }), ?_, fun j => ?_⟩
  · show (s.h.log.rounds ++ [_])[1]? = _
    rw [← one]; exact List.getElem?_concat_length
  · unfold viewOf handedOf; rw [hb]; dsimp only; split_ifs <;> rfl
variable (hε : ∀ s, s.t.Batch → avg (unif (Fn G)) (fun F => avg (rowDraw s.t) fun r => ind (RowEvent s.t r (e s F))) ≤ ε)
include hε
theorem nice_salted (x : Shot G) {g : Record G → Coordinator D α}
    (other : ∀ no v m L, Split.Gives (all D) (g { x.h with no := no, salt := v }) m L fun _ => Noted t (·.no = no) m L)
    (hit : ∀ v F m Φ, k < m.salts → (∀ d ∈ m.shown, d.h.no ≠ k) → (∀ a m', k < m'.salts → Φ a m' ≤ ind (Ev { x with h.no := k } k (e { x with h.no := k } F) v m')) →
      Top Φ (g { x.h with no := k, salt := v }) m ≤ rowMean e { x with h.no := k } F) : Nice k e ε (salted x >>= g) := by
  refine ⟨fun m b Ψ Φ hΨ hΦ => ?_, fun m L l => ?_⟩
  · unfold Lead; rw [salted_eq]
    show Option.elim _ _ _ ≤ _
    rw [Option.filter_some]
    split_ifs with n
    · obtain rfl : m.salts = k := of_decide_eq_true n
      refine iSup_le fun a => (avg_le_avg fun v _ => ?_).trans (avg_const ..).le
      refine (avg_le_avg fun F _ => hit v F { m with salts := m.salts + 1 } _ (Nat.lt_succ_self _) b.2 (hΨ _ v F)).trans ?_
      unfold rowMean; split_ifs with hb
      exacts [hε _ hb, (avg_const ..).le.trans zero_le]
    · have n : m.salts ≠ k := by simpa using n
      refine iSup_le fun a => Lead.gives (other _ _ _ []) fun _ m' _ y => ⟨y.1 ▸ nofun, hΦ _ _ ⟨?_, fun d v => ?_⟩⟩
      · have := b.1; rw [y.2.1]; dsimp only; omega
      · rcases y.2.2 with w | ⟨d', w, -, w'⟩ <;> rw [w] at v
        exacts [b.2 d v, (List.mem_cons.1 v).elim (fun q => q ▸ w' ▸ n) (b.2 d)]
  · unfold Split.Gives; rw [salted_eq]
    intro a
    refine Split.Gives.mono (Q' := fun _ m' _ => k < m'.salts ∧ m'.shown.find? (·.h.no = k) = m.shown.find? (·.h.no = k))
      (other m.salts a.salt { m with salts := m.salts + 1 } _) fun _ m' _ y => ⟨by rw [y.2.1]; dsimp only; omega, ?_⟩
    rcases y.2.2 with w | ⟨d', w, -, w'⟩ <;> rw [w]
    exact List.find?_cons_of_neg (by simp only [w', decide_eq_true_eq]; omega)
/-- Round 2 of a batch, and all that follows up to the commit point. -/
theorem nice_first (s κ) {h : Record G} (x) (one : h.log.rounds.length = 1) : Nice k e ε (early (D := D) dec t key c (.send s κ) h x) := by
  rw [early_send]
  refine (Nice.keeps (keeps_give _ _ _)).bind fun w => ?_
  rw [if_pos one, one]
  rcases u : Record.dealt t h w with y | z
  · exact .pure _
  have len : z.1.log.rounds.length = 1 := by rw [dealt_same u]; exact one
  rw [Sum.elim_inr, bind_map_left]
  refine nice_salted (t := t) hε _ (fun no v m L => ?_) fun v F m Φ l b w => ?_
  · rw [onward, further_one, pure_bind]
    exact (gives_tail (h := { z.1 with no := no, salt := v }) len.ge (fun r l => gives_early _) m L).mono fun _ _ _ y => y.mono rfl rfl fun _ w => w.grows.1
  · rw [onward, further_one, pure_bind]
    exact top_second (s := ⟨t, c, { z.1 with no := k }, fun j => (z.2 j).1.1⟩) rfl len rfl l b w
theorem nice_batch (pub S i K n) : Nice k e ε (batch (D := D) dec pub S i key K n) := by
  unfold batch; dsimp only
  refine (Nice.keeps (Keeps.hear rfl)).bind fun a => Nice.bind (.keeps (Keeps.modify ?_)) fun _ => Nice.bind (.keeps (keeps_gather _ ?_ _ _)) fun w => ?_
  · exact fun _ => ⟨rfl, rfl⟩
  · rfl
  refine Nice.ite (.pure _) ?_
  refine (Nice.keeps (Keeps.point _)).bind fun _ => (Nice.keeps (Keeps.point _)).bind fun _ => (Nice.keeps (Keeps.point _)).bind fun _ => Nice.bind ?_ fun y => ?_
  · obtain ⟨K', e₁, e₂⟩ := Find.member_first (G := G) (.batch S.toFinset key K : Task G) i
    obtain ⟨K'', e₂⟩ := e₂ {} 0
    rw [e₁]; dsimp only; rw [e₂]
    exact nice_first hε _ _ _ rfl
  rcases y with y | ⟨κ, h, x⟩
  · exact .pure _
  refine (Nice.keeps (keeps_late _ _ _ _ _ _ _)).bind fun y => ?_
  split
  exacts [.keeps (keeps_phases _ _ _ _ _), .pure _]
theorem nice_lifetime (pub K) (n : ℕ) : ∀ p, Nice k e ε (lifetime (D := D) dec pub key K n p) := by
  induction n with
  | zero => exact fun _ => .pure _
  | succ n ih =>
    intro p
    rw [lifetime]
    refine (Nice.keeps (Keeps.hear rfl)).bind fun a => ?_
    split
    swap; · exact .pure _
    exact (nice_batch hε _ _ _ _ _).bind fun y => (ih _).bind fun _ => .pure _
omit hε in
theorem walks : Walks := fun G V D dec B n k e ε hε z => by
  have nice : Nice k e ε (do
      let a ← askCorrupt {}; pure (a.key, ← lifetime dec z.1.1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {}) : Coordinator D _) :=
    (Nice.keeps (Keeps.hear rfl)).bind fun a => (nice_lifetime hε _ _ _ _).bind fun _ => .pure _
  have op : B.opened dec n z = (fun y => ((y.1.1.1, y.1.1.2.1, y.1.1.2.2, y.1.2.missed), y.1.2)) <$> Prog.serve (hand B.act) ((do
      let a ← askCorrupt {}; pure (a.key, ← lifetime dec z.1.1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {}) : Coordinator D _) {})
      (B.first z) := by
    unfold Cheaters.opened; dsimp only; congr 2; funext x s; rcases x with x | x <;> rfl
  rw [op]
  refine (pre_bind ..).trans_le ((lead_serve B.act (fun s u F (r : _ × Held G) => ind (Ev s k (e s F) u r.2)) (fun r => ind (∃ d ∈ r.2.shown, d.h.no = k)) _ _).trans ?_)
  exact nice.lead {} ⟨Nat.zero_le _, nofun⟩ (fun s u F _ m => ind (Ev s k (e s F) u m)) (fun _ m => ind (∃ d ∈ m.shown, d.h.no = k)) (fun _ _ _ _ _ _ => le_rfl)
    fun _ _ b => ind_zero fun ⟨d, x, y⟩ => b.2 d x y
end MoulinMajority.Sealed.Identify.Row
