import MoulinHelped.Witness.Runs.HandsLate
import MoulinHelped.Witness.Runs.HandsTop
import MoulinHelped.Witness.Runs.KeyValKinds
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type}

def Calm1H (m : Outgoing G OutputShares) : Prop := m.spread = false ∧ ∀ o j j', (m.body o).entry j = (m.body o).entry j'

variable (t : Task G) (i : Party G)

theorem everyH_listing (s e : Finset (Party G)) (x : OutputShares → Vals) (st : Step) :
    EveryL Calm1H Served (listing i s e x st : PostCommit G _) :=
  EveryL.map _ (EveryL.flight ⟨rfl, fun _ _ _ => rfl⟩)

theorem everyH_storing (s : Finset (Party G)) (key : KeyInfo) (share : OutputShares → Vals) :
    EveryL Calm1H Served (storing s key share : PostCommit G Unit) := by
  unfold storing
  exact EveryL.bind (EveryL.ask trivial) fun _ =>
    EveryL.bind (EveryL.flight ⟨rfl, fun _ _ _ => rfl⟩) fun _ => EveryL.ask trivial

theorem late_bind_assoc {γ : Type} (p : PostCommit G α) (f : α → PostCommit G β) (h : β → PostCommit G γ) :
    (p >>= f) >>= h = p >>= fun a => f a >>= h := by
  induction p with
  | done a => rfl
  | fail => rfl
  | send m k ih =>
    show PartySteps.send m (fun r l => (k r l >>= f) >>= h) = PartySteps.send m (fun r l => k r l >>= fun a => f a >>= h)
    congr 1; funext r l; exact ih r l
  | ask x k ih =>
    show PartySteps.ask x (fun y => (k y >>= f) >>= h) = PartySteps.ask x (fun y => k y >>= fun a => f a >>= h)
    congr 1; funext y; exact ih y

theorem everyH_tagList (k of : ℕ) (x : OutputShares → Vals) (s : Vals) (y : OutputShares → Vals) :
    EveryL Calm1H Served (tagList t i k of x s y) :=
  EveryL.bind (everyH_listing i _ _ _ _) fun _ => EveryL.bind (EveryL.fitted _ _ _) fun _ => EveryL.pure _

theorem everyH_tagTest (of n : ℕ) (x : OutputShares → Vals) (s : Vals) (more) :
    EveryL Calm1H Served (tagTest t i of n x s more) := by
  rw [tested_eq]
  refine EveryL.bind (everyH_tagList t i _ _ _ _ _) fun _ => ?_
  unfold testedKey testedGap testedTest
  exact EveryL.bind (everyH_tagList t i _ _ _ _ _) fun _ => EveryL.bind (everyH_tagList t i _ _ _ _ _) fun _ =>
    EveryL.bind (everyH_tagList t i _ _ _ _ _) fun _ => EveryL.require _

theorem everyH_handing (key : KeyInfo) (ρ no : ℕ) : EveryL Calm1H Served (resharing t i key ρ no) := by
  unfold resharing
  exact EveryL.bind (EveryL.flight ⟨rfl, fun _ _ _ => rfl⟩) fun ⟨_, _⟩ => EveryL.bind (EveryL.require _) fun _ =>
    EveryL.bind (everyH_tagTest t i _ _ _ _ _) fun _ => everyH_storing _ _ _

theorem everyH_handQ (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) (j : Party G) (no : ℕ) :
    EveryL Calm1H Served (handQ S key ρ j no) := EveryL.map _ (everyH_handing _ j key ρ no)

variable (g : Oracles)

theorem servedLog_everyH (p : PostCommit G β) (h : EveryL Calm1H Served p) :
    EveryL Calm1H Served (servedLog g p).2 ∧ ∀ x k, (servedLog g p).2 ≠ .ask x k := by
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

variable (S : Finset (Party G)) (own : Party G → OutputShares) (q₀ : Party G → PostCommit G (Option ReadyBatch))

theorem lateAtS_every (h₀ : ∀ j, EveryL Calm1H Served (q₀ j)) :
    ∀ n j, EveryL Calm1H Served (lqS g t S own q₀ n j) ∧ ∀ x k, lqS g t S own q₀ n j ≠ .ask x k
  | 0, j => servedLog_everyH g _ (h₀ j)
  | n + 1, j => by
    have ih : EveryL Calm1H Served (lateAtS g t S own q₀ n j).2 ∧ ∀ x k, (lateAtS g t S own q₀ n j).2 ≠ .ask x k :=
      lateAtS_every h₀ n j
    show EveryL Calm1H Served (lateAtS g t S own q₀ (n + 1) j).2 ∧ ∀ x k, (lateAtS g t S own q₀ (n + 1) j).2 ≠ .ask x k
    simp only [lateAtS]
    generalize hq : (lateAtS g t S own q₀ n j).2 = q at ih
    cases q with
    | send m k => exact servedLog_everyH g _ (ih.1.2 _ _)
    | done b => exact ⟨trivial, fun _ _ h => by cases h⟩
    | fail => exact ⟨trivial, fun _ _ h => by cases h⟩
    | ask x k => exact absurd rfl (ih.2 x k)

theorem kinds_storingS (s : Finset (Party G)) (key : KeyInfo) (share : OutputShares → Vals) :
    Kinds [(s, false)] (storing s key share : PostCommit G Unit) := by
  unfold storing
  exact Kinds.bind_eq (Kinds.ask _) (fun _ => Kinds.bind_eq (Kinds.flight' rfl rfl) (fun _ => Kinds.ask _) rfl) rfl

def handKinds : List (Finset (Party G) × Bool) :=
  [(∅, false), (t.testers, false), (t.testers, false), (t.testers, false), (t.testers, false), (t.receivers, false)]

theorem kinds_handing (key : KeyInfo) (ρ no : ℕ) : Kinds (handKinds t) (resharing t i key ρ no) := by
  unfold resharing
  exact Kinds.bind_eq (Kinds.flight' rfl rfl) (fun ⟨_, _⟩ => Kinds.bind_eq (Kinds.require _) (fun _ =>
    Kinds.bind_eq (kinds_tagTest t i _ _ _ _ _) (fun _ => kinds_storingS _ _ _) rfl) rfl) rfl

theorem kinds_lqS (K : List (Finset (Party G) × Bool)) (hK : ∀ j, Kinds K (q₀ j)) (h₀ : ∀ j, EveryL Calm1H Served (q₀ j)) :
    ∀ n j, Kinds (K.drop n) (lqS g t S own q₀ n j)
  | 0, j => kinds_servedLog g _ (hK j)
  | n + 1, j => by
    have ih : Kinds (K.drop n) (lateAtS g t S own q₀ n j).2 := kinds_lqS K hK h₀ n j
    have hna : ∀ x k, (lateAtS g t S own q₀ n j).2 ≠ .ask x k := (lateAtS_every t g S own q₀ h₀ n j).2
    show Kinds _ (lateAtS g t S own q₀ (n + 1) j).2
    simp only [lateAtS]
    generalize hq : (lateAtS g t S own q₀ n j).2 = q at ih hna
    cases q with
    | send m k =>
      obtain ⟨e, s, ks', hks, -, -, hk⟩ := ih
      have : K.drop (n + 1) = ks' := by rw [← List.drop_drop, hks]; rfl
      rw [this]; exact kinds_servedLog g _ (hk _ _)
    | done b =>
      have h0 : K.drop n = [] := ih
      show K.drop (n + 1) = []
      rw [← List.drop_drop, h0]; rfl
    | fail => trivial
    | ask x k => exact absurd rfl (hna x k)

theorem fly_of_kinds {K : List (Finset (Party G) × Bool)} {n : ℕ} {p : PostCommit G β} (h : Kinds (K.drop n) p) (hn : n < K.length)
    (hf : p ≠ .fail) (hna : ∀ x k, p ≠ .ask x k) : ∃ f k, p = .send f k := by
  cases p with
  | send f k => exact ⟨f, k, rfl⟩
  | done b =>
    have : (K.drop n).length = 0 := by rw [show K.drop n = [] from h]; rfl
    simp at this; omega
  | fail => exact absurd rfl hf
  | ask x k => exact absurd rfl (hna x k)

theorem not_lateSpread (h₀ : ∀ j, EveryL Calm1H Served (q₀ j)) (n : ℕ) : ¬ lateSpread S (lqS g t S own q₀ n) := by
  rintro ⟨j, -, m, k, h, hs⟩
  have := (lateAtS_every t g S own q₀ h₀ n j).1
  rw [show lqS g t S own q₀ n j = .send m k from h] at this
  rw [this.1.1] at hs; cases hs

theorem lcalmS_of (K : List (Finset (Party G) × Bool)) (hK : ∀ j, Kinds K (q₀ j)) (h₀ : ∀ j, EveryL Calm1H Served (q₀ j))
    {M : ℕ} (hM : M ≤ K.length) (hecho : ∀ e ∈ K, e.1 ⊆ S) (hnf : ∀ n < M, ∀ j ∈ S, lqS g t S own q₀ n j ≠ .fail) :
    LCalmS g t S own q₀ M := by
  have hev := lateAtS_every t g S own q₀ h₀
  have hk := kinds_lqS t g S own q₀ K hK h₀
  have hns := not_lateSpread t g S own q₀ h₀
  have hkind : ∀ n j f k, lqS g t S own q₀ n j = .send f k → ∃ ks', K.drop n = (f.echo, f.spread) :: ks' := by
    intro n j f k h
    have := hk n j; rw [h] at this
    obtain ⟨e, s, ks', hks, he, hs, -⟩ := this
    exact ⟨ks', by rw [hks, he, hs]⟩
  have hc1 : ∀ n j f k, lqS g t S own q₀ n j = .send f k → Calm1H f := by
    intro n j f k h; have := (hev n j).1; rw [h] at this; exact this.1
  refine ⟨fun n hn j hj => ?_, fun n hn i hi j hj fi ki fj kj h1 h2 => ?_, fun n hn i hi f k hf j hj => ?_,
    fun n _ j _ x k => (hev n j).2 x k⟩
  · obtain ⟨f, k, h⟩ := fly_of_kinds (hk n j) (by omega) (hnf n hn j hj) ((hev n j).2)
    refine ⟨f, k, h, ?_, ?_⟩
    · obtain ⟨ks', hks⟩ := hkind n j f k h
      have hmem : (f.echo, f.spread) ∈ K := by
        have : (f.echo, f.spread) ∈ K.drop n := by rw [hks]; exact List.mem_cons_self
        exact List.mem_of_mem_drop this
      exact hecho _ hmem
    · rw [(hc1 n j f k h).1]; simp [hns n]
  · obtain ⟨ks₁, hks₁⟩ := hkind n i fi ki h1
    obtain ⟨ks₂, hks₂⟩ := hkind n j fj kj h2
    rw [hks₁] at hks₂
    exact (congrArg Prod.fst (List.cons.inj hks₂).1)
  · rw [(hc1 n i f k hf).2 (own i) j i]
    simp only [lateGotS, if_neg (hns n), lateViewS]
    simp only [show lqS g t S own q₀ n i = .send f k from hf, hi, hns n, not_false_eq_true, and_self, if_true]
end MoulinHelped.Witness
