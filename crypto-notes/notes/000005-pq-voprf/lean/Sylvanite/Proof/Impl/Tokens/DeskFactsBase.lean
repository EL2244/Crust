import Sylvanite.Spec.Tokens.DeskClaims
import Sylvanite.Proof.Math.Tokens.Bis
/-! The steps of the ideal client of Spec/Tokens/DeskIdeal.lean. -/
open Aeneas Aeneas.Std sylvanite_tokens Function
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Gate
variable {Λ : Keys.Lists} {F : Feed Λ} {l : Limits} {D P : ℕ} {k : Kind}

/-- The reply had no fault or the phase is the list, and the bit let the step go on. -/
def Good (P : ℕ) (m : Mem) (j : Job) (t : ℕ) (x : Reply) : Prop :=
  (x.fault = none ∨ j.phase = .list) ∧ j.phase.wants (bit P m j t x.jitter)

/-- The phases that can follow. -/
def Follows (p p' : Phase) (good keyed : Prop) : Prop := p' = .idle ∨
  match p with
  | .idle | .take | .clear => False
  | .look => good ∧ p' = .take
  | .bar => good ∧ p' = .read
  | .read => good ∧ p' = .clear
  | p => p.Next p' (good ∧ (p = .mark → keyed))

variable (P k) in
noncomputable def Ideal.fin (s : Ideal Λ) (h : ℕ) (j : Job) (c : accept.Config × Mem) (x : Reply) (p' : Phase) (key : Option Bytes) : Ideal Λ :=
  let s' := s.effect P k h j c x.fault (bit P c.2 j s.now.1 x.jitter) p'
  if j.phase = .list then key.elim s' (s'.issue P k) else s'

def Ideal.set (s : Ideal Λ) (h : ℕ) (j : Job) : Ideal Λ := { s with jobs := update s.jobs h (some j) }

def InTime (j : Job) (t : ℕ) (x : Reply) : Prop :=
  j.phase ≠ .idle ∧ x.jitter ≤ 300 ∧ t + x.jitter ≤ j.began + if j.op = 1#u8 then 3600 else 300

/-- What a `go` does in two worlds. -/
def Went (P : ℕ) (k : Kind) (h : ℕ) (x : Reply) (s s' : Ideal Λ) (j j' : Job) (c c' : accept.Config × Mem) (u u' : Ideal Λ) : Prop :=
  u = s ∧ u' = s' ∨ u = s.set h { j with phase := .idle } ∧ u' = s'.set h { j' with phase := .idle } ∨
  InTime j s.now.1 x ∧ ∃ p' key, Follows j.phase p' (Good P c.2 j s.now.1 x) (s.issued (era P s.now.1 + 1)).isSome ∧
    u = s.fin P k h j c x p' key ∧ u' = s'.fin P k h j' c' x p' key

theorem next_or {p p' : Phase} {g : Prop} (d : Decidable (p.Next p' g)) :
    @ite _ _ d p' .idle = .idle ∨ p.Next (@ite _ _ d p' .idle) g := by
  split
  exacts [.inr ‹_›, .inl rfl]

variable {Q : Type} {R : Q → Type} {M : Model Q R} {G : Type} {RG : G → Type} {Y : Simulation M G RG}

theorem go_bis {s s' : Ideal Λ} {h x j j' c c'} (σ) (e : s.jobs h = some j) (e' : s'.jobs h = some j')
    (f : s.clients j.owner = some c) (f' : s'.clients j'.owner = some c') (cf : c'.1 = c.1) (nw : s'.now = s.now)
    (is : s'.issued = s.issued) (jj : j' = { j with owner := j'.owner, fresh := j'.fresh })
    (b : InTime j s.now.1 x → bit P c'.2 j' s.now.1 x.jitter = bit P c.2 j s.now.1 x.jitter) :
    Bis (fun o o' => o.1 = o'.1 ∧ o.2.2 = o'.2.2 ∧ Went P k h x s s' j j' c c' o.2.1 o'.2.1)
      (ideal F l D P k Y (.go h x) (s, σ)) (ideal F l D P k Y (.go h x) (s', σ)) := by
  obtain ⟨cl', jb', nw', is', ne'⟩ := s'
  obtain ⟨cf', m'⟩ := c'
  obtain ⟨o, op, site, used, ph, bg, sh, ce, fr⟩ := j'
  obtain ⟨o₀, op', site', used', ph', bg', sh', ce', fr₀⟩ := j
  dsimp only at *
  subst cf nw is
  cases jj
  simp only [ideal, e, e', f, f', Option.bind_some, Option.map_some]
  by_cases n₁ : ph = .idle ∨ 300 < x.jitter ∨ ph = .list ∧ ¬ F.Admits s.now x
  · simp only [if_pos n₁]; refine .pure ?_; exact ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  simp only [if_neg n₁]
  by_cases n₂ : bg + (if op = 1#u8 then 3600 else 300) < s.now.1 + x.jitter
  · simp only [if_pos n₂]; refine .pure ?_
    exact ⟨rfl, rfl, .inr (.inl ⟨rfl, rfl⟩)⟩
  simp only [if_neg n₂]
  have it : InTime ⟨o₀, op, site, used, ph, bg, sh, ce, fr₀⟩ s.now.1 x :=
    ⟨fun z => n₁ (.inl z), not_lt.1 fun z => n₁ (.inr (.inl z)), not_lt.1 n₂⟩
  replace b := b it
  simp only [Went, Ideal.fin, Good, Follows, b, it, true_and]
  generalize bit P m' _ s.now.1 x.jitter = β at *
  subst b
  generalize bit P c.2 _ s.now.1 x.jitter = β at *
  by_cases g : (x.fault = none ∨ ph = .list) ∧ ph.wants β = true
  all_goals cases ph
  case pos.idle | neg.idle => exact (n₁ (.inl rfl)).elim
  case pos.take =>
    simp only [Job.on, if_pos g]
    exact (Bis.refl _).map fun _ _ q => ⟨q ▸ rfl, q ▸ rfl, .inr (.inr ⟨.idle, none, .inl rfl, rfl, rfl⟩)⟩
  case pos.look | pos.bar | pos.read =>
    simp only [if_pos g]; refine .pure ?_
    exact ⟨rfl, rfl, .inr (.inr ⟨_, none, .inr ⟨g, rfl⟩, rfl, rfl⟩)⟩
  case pos.clear =>
    simp only [if_pos g]; refine .pure ?_
    exact ⟨rfl, rfl, .inr (.inr ⟨.idle, none, .inl rfl, rfl, rfl⟩)⟩
  case neg.look | neg.take | neg.bar | neg.read | neg.clear =>
    simp only [if_neg g]; refine .pure ?_
    exact ⟨rfl, rfl, .inr (.inr ⟨.idle, none, .inl rfl, rfl, rfl⟩)⟩
  all_goals
    refine (Bis.refl _).map ?_
    rintro ⟨o, p', key, τ⟩ _ rfl
    refine ⟨rfl, rfl, .inr (.inr ⟨_, key, ?_, rfl, rfl⟩)⟩
    exact next_or _

variable (F D P k) in
/-- The changes of the state. -/
inductive Step (s : Ideal Λ) : Query Λ → Ideal Λ → Prop
  | same (q) : Step s q s
  | setup {n c lead} : s.clients n = none → lead.val ≤ D →
      Step s (.setup n c lead) { s with clients := update s.clients n (some (c, { lead })) }
  | make {n h op site} : s.jobs h = none → (s.clients n).isSome → op ∈ [0#u8, 1#u8, 3#u8] →
      Step s (.make n h op site) (s.set h { owner := n, op, site })
  | start {h field jit j c} : s.jobs h = some j → s.clients j.owner = some c → jit ≤ 300 → (j.phase = .idle ∨ j.op = 0#u8) →
      Step s (.start h field jit) (s.set h (j.start P c.1 field (s.now.1 + jit) (s.now.1 + c.2.lead + jit)).2)
  | late {h x j} : s.jobs h = some j → Step s (.go h x) (s.set h { j with phase := .idle })
  | go {h x j c p' key} : s.jobs h = some j → s.clients j.owner = some c → InTime j s.now.1 x →
      Follows j.phase p' (Good P c.2 j s.now.1 x) (s.issued (era P s.now.1 + 1)).isSome → Step s (.go h x) (s.fin P k h j c x p' key)
  | ask (x) : Step s (.ask x) { s with
      now := F.pass x s.now
      clients := fun n => (s.clients n).map fun c => (c.1, c.2.later P s.now.1 (F.pass x s.now).1) }

/-- As a relation of a program with itself. -/
theorem step_bis (q : Query Λ) (s σ) : Bis (fun o o' => o = o' ∧ Step F D P k s q o.2.1)
    (ideal F l D P k Y q (s, σ)) (ideal F l D P k Y q (s, σ)) := by
  cases q
  case go h x =>
    rcases e : s.jobs h with _ | j
    · simp only [ideal, e]; exact .pure ⟨rfl, .same _⟩
    rcases f : s.clients j.owner with _ | c
    · simp only [ideal, e, f, Option.bind_some]; exact .pure ⟨rfl, .same _⟩
    have := (go_bis (F := F) (l := l) (D := D) (P := P) (k := k) (Y := Y) (x := x) σ e e f f rfl rfl rfl rfl fun _ => rfl).bind
      (Ψ := fun o o' => o = o' ∧ Step F D P k s (.go h x) o.2.1) (f := .pure) (g := .pure) ?_
    · simpa using this
    rintro ⟨a, u, τ⟩ ⟨_, u', _⟩ z
    dsimp only [Went] at z
    obtain ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, p', key, y, rfl, rfl⟩⟩ := z
    exacts [.pure ⟨rfl, .same _⟩, .pure ⟨rfl, .late e⟩, .pure ⟨rfl, .go e f i y⟩]
  case ask x => exact .pure ⟨rfl, .ask x⟩
  case look => exact .pure ⟨rfl, .same _⟩
  all_goals refine .pure ⟨rfl, ?_⟩
  · split
    · rename_i z; dsimp only; split; exacts [.setup z.1 z.2, .same _]
    · exact .same _
  · split
    · rename_i z; exact .make z.1 z.2.1 z.2.2
    · exact .same _
  · split
    · rename_i j c e
      obtain ⟨_, e, f⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨_, f, ⟨⟩⟩ := Option.map_eq_some_iff.1 f
      split
      · rename_i z; exact .start e f z.1 z.2.2
      · exact .same _
    · exact .same _

theorem pass_le (x p) : p.1 ≤ (F.pass x p).1 := by
  cases x <;> simp only [Feed.pass, Sum.elim_inl, Sum.elim_inr, le_refl]
  split <;> omega

theorem pass_zero (p) : F.pass (.inl 0) p = p := by simp [Feed.pass]

end Sylvanite.Tok.Desk
