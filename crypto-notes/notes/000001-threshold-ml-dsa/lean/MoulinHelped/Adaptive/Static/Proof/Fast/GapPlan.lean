-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.GapPlan`.
import MoulinHelped.Adaptive.Static.Proof.Fast.AlgGate
import MoulinHelped.Adaptive.Static.Proof.Fast.GapCall
import MoulinHelped.Adaptive.Static.Proof.Simulation.ShapeDigest
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Gap
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Brief (Caller Box Trail Ruled boxE boxL boxR boxI)
open scoped ENNReal
variable {G : Setup} {α : Type} (g : Oracles)

def armed (C : Crowd G) (j : Party G) : OutputShares := update (C.E j) .part (C.term g j)
def Alike (o o' : OutputShares) : Prop := ∀ x, x ≠ .wideMask → x ≠ .pad → o x = o' x
def Armed (s : State G) (no : ℕ) (j : Party G) : Prop := ∃ b ∈ s.runs, b.party = j ∧ b.own.1 = no ∧ ∃ p, b.result = some (some p)
structure Flies (s : State G) (C : Crowd G) (key : KeyInfo) (F : Flying G) : Prop where
  batch : ∃ S K, C.t = .batch S key K
  no : F.a.own.1 = C.no
  under : C.Under F.a.transcript ∧ C.Tries F.a.transcript ∧ F.a.party ∈ C.t.signers \ G.corrupt
  forms : C.Forms g F.a.party F.a.transcript F.k
  sent : F.f = C.briefSent g F.a.party F.a.transcript key
  own : Alike F.a.own.2 (armed g C F.a.party)
  run : F.s.runs[F.c]? = some F.a
  side : F.s.fast.marks = s.fast.marks ∧ F.s.fast.extra = s.fast.extra
  held : ∀ j, F.s.sharesOf C.no j = s.sharesOf C.no j ∧ (Armed F.s C.no j ↔ Armed s C.no j)
  armed : Armed s C.no F.a.party
  later : ∀ b ∈ s.runs, ∃ b' ∈ F.s.runs, b'.party = b.party ∧ b'.own = b.own ∧ b.transcript.Pre b'.transcript ∧ (C.no = b.own.1 → C.Wave b'.transcript → C.Wave b.transcript)
  before : (C.at F.a.transcript = 3 ∧ ∀ b ∈ s.runs, b.party = F.a.party → b.own.1 = C.no → C.Wave b.transcript → (C.ts b.transcript).Disjoint (C.ts F.a.transcript)) ∨
    ∃ b r, s.runs[F.c]? = some b ∧ F.a = b.on r ∧ C.Short b.transcript ∧ s.Marked b.party b.transcript
def flightOf (s : State G) : OnlineMove G → Option (Flying G)
  | .fastSign c ts msg x => (briefOf g s c ts msg x).getLeft?
  | .fastNext c r x => (onwardOf g s c r x).getLeft?
  | _ => none
def Flights : Prop := ∀ (G : Setup) g (w : World G) s ds y F, G.Ok → Well w g s ds → flightOf g s y = some F →
  ∃ C ∈ (w.crowds ds)[F.a.own.1]?, ∃ key, Flies g s C key F

def Opens (h : Brief.Host G) : Prop := ∀ no b, ∀ r ∈ (h (.inl no) b).support, ∃ u, r = (none, { b with guards := u })
def Factor : Prop := ∀ (G : Setup) (α : Type) g z (pad : Pad G) h aim (pay : α → State G × Bool → ℝ≥0∞) A, Acts g z pad h → Opens h →
  Fair pay → playOn g (hooksOf (fun _ => drawWideMask) false pad) aim pay A = Brief.worth h (payAt pay) (caller g z aim A)
def Bare (aim : Aim G) : Prop := ∀ w a κ, a.transcript.task matches .batch .. → ∀ o ∈ (aim w a κ).support, o .macKeys = 0
def Rules : Prop := ∀ (G : Setup) (α : Type) g (z : Bool) (aim : Aim G) (A : Prog (Move G) Move.Reply α), G.Ok → (z → Bare aim) →
  Ruled (fun l x => Brief.Ok l x ∧ Brief.Sums l x) (caller g z aim A) []

abbrev Shift (G : Setup) := ℕ → Party G → OutputShares
def lower (γ : Shift G) (a : OnlineRun G) : OnlineRun G := { a with own := (a.own.1, a.own.2 - γ a.own.1 a.party) }
def less (s : State G) (γ : Shift G) : State G := { s with runs := s.runs.map (lower γ) }
def products (C : Crowd G) (key : KeyInfo) : Vals := cut C.t.terms (depositProducts C.t (C.pool g key) C.tot)
structure Lowered (s : State G) (C : Crowd G) (key : KeyInfo) (u : Vals) (σ : Party G → OutputShares) : Prop where
  total : C.tot .macKeys = cut C.t.macCount u
  guard : ∀ j x, x ≠ .pad → x ≠ .part → σ j x = (vanishing C.t.committee j • Pi.single .macKeys (C.tot .macKeys) : OutputShares) x
  part : ∀ j, σ j .part = if Armed s C.no j ∧ C.t.IsSpender j then products g C key else 0
  term : ∀ j ∈ C.t.parties \ G.corrupt, depositShare C.t j (C.pool g key) (C.E j - σ j) = C.term g j - if C.t.IsSpender j then products g C key else 0
def Noted (C : Crowd G) (key : KeyInfo) (b : Box G) : Prop := ∀ d, C.Under d → C.Short d → (∀ j ∈ C.t.signers \ G.corrupt, (b.marks j d).isSome) →
  (C.at d = 3 → ∀ τ ∈ C.ts d, ∀ n < 1536, (b.notes d (1536 * (C.ts d).idxOf τ + n)).2 = imaged (C.pool g key).A τ C.tot n) ∧
  (C.at d = 4 → ∀ τ ∈ C.live' g d key, (b.notes d ((C.live' g d key).idxOf τ)).1 =
    testShare C.t (C.pool g key).maskedKey ((C.c' g d key τ).getD 0) τ C.tot)
abbrev Entries (G : Setup) := List (SessionId G × (Party G → OutputShares))
structure Tied (w : World G) (s : State G) (ds : List (Due G)) (p : Entries G) (γ : Shift G) (b b' : Box G) : Prop where
  rids : p.map (·.1) = w.committed.map (·.1)
  due : ∀ (no : ℕ) (D : Due G) (C : Crowd G) y, ds[no]? = some D → (w.crowds ds)[no]? = some C → p[no]? = some y →
    ∀ j ∈ (C.t.parties ∪ C.t.receivers) \ G.corrupt, (∀ a ∈ s.runs, a.party = j → a.own.1 ≠ no) →
      fill C.t j (D.key j) (D.raw j + y.2 j) = C.E j - γ no j
  plain : ∀ C ∈ w.crowds ds, ¬ C.t matches .batch .. → γ C.no = 0
  batch : ∀ C ∈ w.crowds ds, ∀ S key K, C.t = .batch S key K → Lowered g s C key (b'.guards C.no) (γ C.no) ∧ Noted g C key b'
  tables : b'.pads = b.pads ∧ b'.marks = b.marks
  keys : ∀ j d, (b.marks j d).isSome ↔ s.Marked j d
  extra : s.fast.extra = 0
def Linked (y y' : St G × Box G) : Prop := ∃ ds p γ, y.1.2.2 = false ∧ Well y.1.1 g y.1.2.1 ds ∧
  Tied g y.1.1 y.1.2.1 ds p γ y.2 y'.2 ∧ y'.1 = ({ y.1.1 with committed := p }, less y.1.2.1 γ, false)
def Calm : Prop := ∀ (G : Setup) g (w : World G) s ds p γ b b' (y : OnlineMove G), G.Ok → Well w g s ds → Tied g w s ds p γ b b' →
  flightOf g s y = none → flightOf g (less s γ) y = none ∧ ∃ r s' γ', fixed g (State.answer mute y s) = .pure (r, s') ∧
    fixed g (State.answer mute y (less s γ)) = .pure (r, less s' γ') ∧ Tied g w s' ds p γ' b b'
def Entering : Prop := ∀ (G : Setup) g (w : World G) s ds p γ b b' a κ I (F F' : Response G × State G → ℝ≥0∞), G.Ok →
  Ready w g s ds a κ I → Tied g w s ds p γ b b' →
  (∀ r s' γ', (r, s') ∈ (fixed g (State.enter mute (w.entryAt I a κ) s)).support → Tied g w s' ds p γ' b b' → F (r, s') ≤ F' (r, less s' γ')) →
  avg (fixed g (State.enter mute (w.entryAt I a κ) s)) F ≤
    avg (fixed g (State.enter mute (World.entryAt { w with committed := p } I a κ) (less s γ))) F'
def Sending : Prop := ∀ (G : Setup) g (w : World G) s ds p γ b b' y F, G.Ok → Well w g s ds → Tied g w s ds p γ b b' →
  flightOf g s y = some F → let F' : Flying G := { F with a := lower γ F.a, s := less F.s γ }
  flightOf g (less s γ) y = some F' ∧ (∀ r, F'.heard r = ((F.heard r).1, less (F.heard r).2 γ)) ∧
  ∀ Φ Φ' : Option Vals × Box G → ℝ≥0∞, (∀ r e e', Tied g w (F.heard r).2 ds p γ e e' → Φ (r, e) ≤ Φ' (r, e')) →
    avg (boxL (.inr (F.call false)) b) Φ ≤ avg (boxR (.inr (F'.call true)) b') Φ'
def Firstly : Prop := ∀ (G : Setup) g (w₀ w : World G) s ds p γ b b' a κ I, G.Ok → Well w₀ g s ds → Tied g w₀ s ds p γ b b' → ¬ s.Torn →
  w₀.Passing s.takes w a κ I → w₀.committed.lookup I = none → w.Sound Task.plan a.transcript →
  (∀ aim π, Ready (w.with I (w.added a κ aim π)) g s (ds ++ [w.due a κ s]) a κ I) →
  ∀ (Φ : (Party G → OutputShares) → Box G → ℝ≥0∞) (Φ' : (Party G → OutputShares) → Box G → ℝ≥0∞),
    (∀ aim π v' e e' γ', Tied g (w.with I (w.added a κ aim π)) s (ds ++ [w.due a κ s]) (p ++ [(I, v')]) γ' e e' →
      less s γ' = less s γ → Φ (w.added a κ aim π) e ≤ Φ' v' e') →
    avg (boxL (.inl w.committed.length) b) (fun e => avg (w.ideal a κ) fun aim => avg (unif (Table G)) fun π => Φ (w.added a κ aim π) e.2) ≤
      avg (boxR (.inl w.committed.length) b') fun e => avg (Aim.unguarded World.ideal w a κ) fun aim =>
        avg (unif (Table G)) fun π => Φ' (w.added a κ aim π) e.2
def Moves : Prop := ∀ (G : Setup) (α : Type) g (pay : α → State G × Bool → ℝ≥0∞) A, G.Ok → Fair pay →
  Brief.worth boxL (payAt pay) (caller g false World.ideal A) ≤ Brief.worth boxR (payAt pay) (caller g true (Aim.unguarded World.ideal) A)

theorem ruled_mono {P P' : Trail G → Brief.Ask G → Prop} (h : ∀ l x, P l x → P' l x) (A : Caller G α) :
    ∀ l, Ruled P A l → Ruled P' A l := by
  induction A with
  | ret a => exact fun _ _ => trivial
  | draw p k ih => exact fun l r y hy => ih y l (r y hy)
  | ask x k ih => exact fun l r => ⟨h _ _ r.1, fun y hy => ih y _ (r.2 y hy)⟩
theorem opens_eager : Opens (G := G) boxE := fun _ b _ hr => ⟨b.guards, (PMF.mem_support_pure_iff ..).1 hr⟩
theorem opens_lazy (veil) : Opens (G := G) (Brief.lazy veil) := fun _ _ _ hr =>
  let ⟨_, _, e⟩ := (PMF.mem_support_map_iff ..).1 hr; ⟨_, e.symm⟩
theorem bare_unguarded (aim : Aim G) : Bare aim.unguarded := fun w a κ hb o ho => by
  obtain ⟨o', -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
  rcases ht : a.transcript.task with _ | _ | _ <;> rw [ht] at hb
  exacts [absurd hb Bool.false_ne_true, update_self Output.macKeys 0 o', absurd hb Bool.false_ne_true]
theorem briefs_of (factor : Factor) (rules : Rules) (moves : Moves) (pads : Brief.Pads) (veils : Brief.Veils) : Briefs := by
  intro G α g pay A hG fair
  rw [factor G α g false _ _ _ pay A (acts_padded g) opens_eager fair, factor G α g true _ _ _ pay A (acts_ideal g) (opens_lazy _) fair,
    pads G _ _ _ (rules G α g false _ A hG nofun)]
  exact (moves G α g pay A hG fair).trans (veils G _ _ _ (fun r => fair.most _ _)
    (ruled_mono (fun _ _ => And.left) _ _ (rules G α g true _ A hG fun _ => bare_unguarded _)))
end MoulinHelped.Adaptive.Gap
