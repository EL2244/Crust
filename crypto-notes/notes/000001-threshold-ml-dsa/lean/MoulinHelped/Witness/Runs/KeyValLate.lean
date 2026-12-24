import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinHelped.Proof.Fast.TidyPieces
import MoulinHelped.Proof.PostPut
import MoulinHelped.Witness.Runs.KeyEnter
import MoulinHelped.Witness.Runs.ReadyAll
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type}

def EveryL (P : Outgoing G OutputShares → Prop) (A : Ask → Prop) : PostCommit G β → Prop
  | .done _ => True
  | .fail => True
  | .send m k => P m ∧ ∀ r l, EveryL P A (k r l)
  | .ask x k => A x ∧ ∀ y, EveryL P A (k y)

variable {P : Outgoing G OutputShares → Prop} {A : Ask → Prop}

theorem EveryL.bind {p : PostCommit G α} {f : α → PostCommit G β} (hp : EveryL P A p) (hf : ∀ a, EveryL P A (f a)) :
    EveryL P A (p >>= f) := by
  show EveryL P A (p.bind f)
  induction p with
  | done a => exact hf a
  | fail => trivial
  | send m k ih => exact ⟨hp.1, fun r l => ih r l (hp.2 r l)⟩
  | ask x k ih => exact ⟨hp.1, fun y => ih y (hp.2 y)⟩

theorem EveryL.pure (a : β) : EveryL P A (Pure.pure a : PostCommit G β) := trivial
theorem EveryL.flight {m : Outgoing G OutputShares} (h : P m) : EveryL P A (exchange m : PostCommit G _) := ⟨h, fun _ _ => trivial⟩
theorem EveryL.require (p : Prop) : EveryL P A (MoulinHelped.require p : PostCommit G Unit) := by
  unfold MoulinHelped.require; split <;> trivial
theorem EveryL.fitted (s : Finset (Party G)) (f : ℕ) (l : Party G → Vals) : EveryL P A (MoulinHelped.fitted s f l : PostCommit G _) := by
  unfold MoulinHelped.fitted; cases fit G.point s f l <;> trivial
theorem EveryL.ask {x : Ask} (h : A x) : EveryL P A (MoulinHelped.ask x : PostCommit G x.Ans) := ⟨h, fun _ => trivial⟩
theorem EveryL.map (f : α → β) {p : PostCommit G α} (hp : EveryL P A p) : EveryL P A (f <$> p) :=
  EveryL.bind hp fun _ => trivial

def Served : Ask → Prop
  | .matrix _ => True
  | .weights _ _ => True
  | .store _ _ => True
  | .report _ => True
  | _ => False

def Calm1L (t : Task G) (m : Outgoing G OutputShares) : Prop :=
  m.echo ⊆ t.parties ∧ (m.spread = true → ∀ o, ∀ j ∈ t.parties, (m.body o).entry j = codeword t.f (m.body o).toCoordinator (G.point j)) ∧
    (m.spread = false → ∀ o j j', (m.body o).entry j = (m.body o).entry j')

variable (t : Task G) (i : Party G)

theorem everyL_listing (s : Finset (Party G)) (x : OutputShares → Vals) (st : Step) :
    EveryL (Calm1L t) A (listing i s t.parties x st : PostCommit G _) :=
  EveryL.map _ (EveryL.flight ⟨subset_rfl, fun h => absurd h (by simp), fun _ _ _ _ => rfl⟩)

theorem everyL_opened (x : OutputShares → Vals) (st : Step) : EveryL (Calm1L t) A (openChecked t i x st) := by
  unfold openChecked
  exact EveryL.bind (everyL_listing t i _ _ _) fun _ => EveryL.bind (EveryL.fitted _ _ _) fun _ => trivial

theorem everyL_spread (n : ℕ × ℕ) (x more : OutputShares → Vals) (st : Step) : EveryL (Calm1L t) A (openBatched t i n x more st) := by
  unfold openBatched
  refine EveryL.bind (EveryL.flight ⟨subset_rfl, fun _ o j hj => by simp [hj], fun h => absurd h (by simp)⟩) fun y => ?_
  obtain ⟨_, l⟩ := y
  refine EveryL.bind (EveryL.fitted _ _ _) fun own => ?_
  refine EveryL.bind (everyL_listing t i _ _ _) fun l' => ?_
  exact EveryL.bind (EveryL.fitted _ _ _) fun _ => trivial

theorem everyL_storing (key : KeyInfo) (share : OutputShares → Vals) : EveryL (Calm1L t) Served (storing t.parties key share : PostCommit G Unit) := by
  unfold storing
  exact EveryL.bind (EveryL.ask trivial) fun _ =>
    EveryL.bind (EveryL.flight ⟨subset_rfl, fun h => absurd h (by simp), fun _ _ _ _ => rfl⟩) fun _ => EveryL.ask trivial

theorem everyL_tagTest (hn : t.receivers = ∅) (of n : ℕ) (x : OutputShares → Vals) (s : Vals) (more : Check.Kp × Kq → OutputShares → Vals) :
    EveryL (Calm1L t) A (tagTest t i of n x s more) := by
  have ht : t.testers = t.parties := if_pos hn
  have hl : ∀ (k : ℕ) (y : OutputShares → Vals), EveryL (Calm1L t) A (tagList t i k of x s y) := fun k y => by
    unfold tagList; rw [ht]
    exact EveryL.bind (everyL_listing t i _ _ _) fun _ => EveryL.bind (EveryL.fitted _ _ _) fun _ => trivial
  rw [tested_eq]
  exact EveryL.bind (hl _ _) fun _ => EveryL.bind (hl _ _) fun _ => EveryL.bind (hl _ _) fun _ =>
    EveryL.bind (hl _ _) fun _ => EveryL.require _

theorem everyL_keying (rid : Dig) (no of : ℕ) (hn : t.receivers = ∅ := by first | rfl | assumption) :
    EveryL (Calm1L t) Served (keygenFinish t i rid no of) := by
  unfold keygenFinish
  refine EveryL.bind (EveryL.flight ⟨empty_subset _, fun h => absurd h (by simp), fun _ _ _ _ => rfl⟩) fun y => ?_
  obtain ⟨r, _⟩ := y
  refine EveryL.bind (everyL_opened t i _ _) fun ω => ?_
  refine EveryL.bind (EveryL.ask trivial) fun Am => ?_
  refine EveryL.bind (EveryL.ask trivial) fun gw => ?_
  refine EveryL.bind (everyL_spread t i _ _ _ _) fun z => ?_
  obtain ⟨Tz, y⟩ := z
  refine EveryL.bind (EveryL.require _) fun _ => ?_
  refine EveryL.bind (EveryL.require _) fun _ => ?_
  exact EveryL.bind (everyL_tagTest t i hn _ _ _ _ _) fun _ => everyL_storing t _ _

theorem everyL_keyQ (D₀ : Transcript G) (j : Party G) (hn : t.receivers = ∅ := by first | rfl | assumption) :
    EveryL (Calm1L t) Served (keyQ t D₀ j) :=
  EveryL.map _ (everyL_keying t j _ _ _ hn)

variable (g : Oracles)

theorem servedLog_every (p : PostCommit G β) (h : EveryL (Calm1L t) Served p) :
    EveryL (Calm1L t) Served (servedLog g p).2 ∧ ∀ x k, (servedLog g p).2 ≠ .ask x k := by
  induction p with
  | done _ => exact ⟨trivial, fun _ _ h => by cases h⟩
  | fail => exact ⟨trivial, fun _ _ h => by cases h⟩
  | send m k _ => exact ⟨h, fun _ _ h' => by cases h'⟩
  | ask x k ih =>
    cases x with
    | matrix rho => exact ih _ (h.2 _)
    | weights rid ω => exact ih _ (h.2 _)
    | store key sh => exact ih _ (h.2 _)
    | report key => exact ih _ (h.2 _)
    | spend key A m => exact absurd h.1 (by simp [Served])
    | offsets r A mu wt => exact absurd h.1 (by simp [Served])

theorem lateAt_every_of (S : Finset (Party G)) (own : Party G → OutputShares) (D₀ : Transcript G) (hn : t.receivers = ∅) :
    ∀ n j, EveryL (Calm1L t) Served (lq g t S own (keyQ t D₀) n j) ∧ ∀ x k, lq g t S own (keyQ t D₀) n j ≠ .ask x k
  | 0, j => servedLog_every t g _ (everyL_keyQ t D₀ j hn)
  | n + 1, j => by
    have ih : EveryL (Calm1L t) Served (lateAt g t S own (keyQ t D₀) n j).2 ∧
        ∀ x k, (lateAt g t S own (keyQ t D₀) n j).2 ≠ .ask x k := lateAt_every_of S own D₀ hn n j
    show EveryL (Calm1L t) Served (lateAt g t S own (keyQ t D₀) (n + 1) j).2 ∧ ∀ x k, (lateAt g t S own (keyQ t D₀) (n + 1) j).2 ≠ .ask x k
    simp only [lateAt]
    generalize hq : (lateAt g t S own (keyQ t D₀) n j).2 = q at ih
    cases q with
    | send m k => exact servedLog_every t g _ (ih.1.2 _ _)
    | done b => exact ⟨trivial, fun _ _ h => by cases h⟩
    | fail => exact ⟨trivial, fun _ _ h => by cases h⟩
    | ask x k => exact absurd rfl (ih.2 x k)

theorem lateAt_every (S : Finset (Party G)) (own : Party G → OutputShares) (D₀ : Transcript G) (n : ℕ) (j : Party G)
    (hn : t.receivers = ∅ := by first | rfl | assumption) :
    EveryL (Calm1L t) Served (lq g t S own (keyQ t D₀) n j) ∧ ∀ x k, lq g t S own (keyQ t D₀) n j ≠ .ask x k :=
  lateAt_every_of t g S own D₀ hn n j

theorem lcalm_key (own : Party G → OutputShares) (D₀ : Transcript G) (M : ℕ)
    (hfly : ∀ n < M, ∀ j ∈ t.parties, ∃ f k, lq g t t.parties own (keyQ t D₀) n j = .send f k)
    (halign : ∀ n < M, ∀ i ∈ t.parties, ∀ j ∈ t.parties, ∀ fi ki fj kj, lq g t t.parties own (keyQ t D₀) n i = .send fi ki →
      lq g t t.parties own (keyQ t D₀) n j = .send fj kj → fi.echo = fj.echo ∧ fi.spread = fj.spread)
    (hnew : t.receivers = ∅ := by first | rfl | assumption) :
    LCalm g t t.parties own (keyQ t D₀) M := by
  have hc1 : ∀ n j f k, lq g t t.parties own (keyQ t D₀) n j = .send f k → Calm1L t f := by
    intro n j f k h
    have := (lateAt_every t g t.parties own D₀ n j hnew).1
    rw [h] at this; exact this.1
  have hiff : ∀ n < M, ∀ j ∈ t.parties, ∀ f k, lq g t t.parties own (keyQ t D₀) n j = .send f k →
      (f.spread = true ↔ lateSpread t.parties (lq g t t.parties own (keyQ t D₀) n)) := by
    intro n hn j hj f k h
    refine ⟨fun hs => ⟨j, hj, f, k, h, hs⟩, fun ⟨j', hj', m, k', h', hs'⟩ => ?_⟩
    rw [← (halign n hn j' hj' j hj m k' f k h' h).2]; exact hs'
  refine ⟨fun n hn j hj => ?_, fun n hn i hi j hj fi ki fj kj h1 h2 => (halign n hn i hi j hj fi ki fj kj h1 h2).1,
    fun n hn i hi f k hf j hj => ?_, fun n _ j _ x k => (lateAt_every t g t.parties own D₀ n j hnew).2 x k⟩
  · obtain ⟨f, k, h⟩ := hfly n hn j hj
    exact ⟨f, k, h, (hc1 n j f k h).1, hiff n hn j hj f k h⟩
  · have hC1 := hc1 n i f k hf
    by_cases hsp : lateSpread t.parties (lq g t t.parties own (keyQ t D₀) n)
    · have hs : f.spread = true := (hiff n hn i hi f k hf).2 hsp
      rw [hC1.2.1 hs (own i) j hj]
      simp only [lateGot, if_pos hsp, lateView, honest, formReply, hf]
      simp [hsp]
    · have hs : f.spread = false := by
        cases h : f.spread
        · rfl
        · exact absurd ((hiff n hn i hi f k hf).1 h) hsp
      rw [hC1.2.2 hs (own i) j i]
      simp only [lateGot, if_neg hsp, lateView, honest, formReply, hf]
      simp [hsp, hi]
end MoulinHelped.Witness
