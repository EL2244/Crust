import MoulinHelped.Adaptive.Static.Proof.FlowBase
/-! # An echo asks tags of parties of the run alone -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Chk
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {O Q α β : Type} {R : Q → Type} {E : Finset (Party G)}

/-- Each echo of the steps lies in E. -/
def Echoes (E : Finset (Party G)) : PartySteps G O Q R β → Prop
  | .send s k => s.echo ⊆ E ∧ ∀ r l, Echoes E (k r l)
  | .ask _ k => ∀ y, Echoes E (k y)
  | _ => True
theorem Echoes.bind' {p : PartySteps G O Q R α} {f : α → PartySteps G O Q R β} (h : Echoes E p) (hf : ∀ a, Echoes E (f a)) :
    Echoes E (p.bind f) := by
  induction p with
  | done a => exact hf a
  | fail => trivial
  | send s k ih => exact ⟨h.1, fun r l => ih r l (h.2 r l)⟩
  | ask x k ih => exact fun y => ih y (h y)
theorem Echoes.bind {p : PartySteps G O Q R α} {f : α → PartySteps G O Q R β} (h : Echoes E p) (hf : ∀ a, Echoes E (f a)) :
    Echoes E (p >>= f) := h.bind' hf
theorem Echoes.sent {p : PartySteps G O Q R β} (h : Echoes E p) : ∀ l, ∀ s ∈ p.sent l, s.echo ⊆ E := by
  intro l
  induction l generalizing p with
  | nil =>
    cases p with
    | send s k => intro s' hs; cases List.mem_singleton.1 hs; exact h.1
    | _ => intro s hs; cases hs
  | cons r l ih =>
    cases p with
    | send s k =>
      intro s' hs
      rcases List.mem_cons.1 hs with rfl | hs
      · exact h.1
      · exact ih (h.2 r.1 r.2) s' hs
    | _ => intro s hs; cases hs
theorem Echoes.pure (a : β) : Echoes E (pure a : PartySteps G O Q R β) := trivial
theorem Echoes.exchange {m : Outgoing G O} (h : m.echo ⊆ E) : Echoes E (exchange m : PartySteps G O Q R _) := ⟨h, fun _ _ => trivial⟩
theorem Echoes.require (p : Prop) : Echoes E (require p : PartySteps G O Q R _) := by unfold MoulinHelped.Adaptive.require; split <;> trivial
theorem Echoes.fitted (s : Finset (Party G)) (f : ℕ) (l : Party G → Vals) : Echoes E (fitted s f l : PartySteps G O Q R _) := by
  unfold MoulinHelped.Adaptive.fitted; cases fit G.point s f l <;> trivial
theorem Echoes.listing {i : Party G} {s e : Finset (Party G)} {x : O → Vals} {st : Step} (h : e ⊆ E) :
    Echoes E (listing i s e x st : PartySteps G O Q R _) := ⟨h, fun _ _ => trivial⟩
variable {t : Task G} {P : Plan} {i : Party G}
theorem Echoes.openCoin (x : PartyState G → Vals) : Echoes E (openCoin t i x) :=
  (Echoes.listing (empty_subset _)).bind fun _ => (Echoes.fitted ..).bind fun _ => trivial
theorem Echoes.foldRound (n : ℕ) (F : Check.Fold) (x : PartyState G → ℕ → Check.Kp) : Echoes E (foldRound t i n F x) :=
  ⟨empty_subset _, fun _ _ => trivial⟩
theorem Echoes.openings (p : Program Affine β) : ∀ cur seen n x, Echoes E (P.openings t i p cur seen n x) := by
  induction p with
  | done b => intros; trivial
  | fail => intros; trivial
  | step c k ih => intro cur seen n x; exact ⟨empty_subset _, fun r l => ih _ _ _ _ _⟩
theorem Echoes.check (l : List OpenedRelation) (n : ℕ) : Echoes t.parties (P.check t i l n) :=
  (Echoes.openCoin _).bind fun _ => (Echoes.foldRound ..).bind fun _ => (Echoes.openCoin _).bind fun _ => (Echoes.foldRound ..).bind fun _ =>
    (Echoes.openCoin _).bind fun _ => (Echoes.require _).bind fun _ => (Echoes.listing subset_rfl).bind fun _ => (Echoes.fitted ..).bind fun _ =>
      (Echoes.require _).bind fun _ => (Echoes.fitted ..).bind fun _ => trivial
theorem Echoes.engine : Echoes t.parties (P.engine t i) :=
  (Echoes.exchange subset_rfl).bind fun _ => (Echoes.require _).bind fun _ => (Echoes.openings _ _ _ _ _).bind fun _ =>
    (Echoes.check ..).bind fun _ => (Echoes.exchange subset_rfl).bind fun _ => trivial
theorem echo_in (hi : i ∈ t.parties) : Packed.echo t i ⊆ t.parties := by
  unfold Packed.echo; split
  · exact subset_rfl
  · exact singleton_subset_iff.2 hi
theorem Echoes.openingsK (hi : i ∈ t.parties) (r₃ : Broadcast G) (p : Program Affine β) :
    ∀ n seen u, Echoes t.parties (Packed.openings t i r₃ p n seen u) := by
  induction p with
  | done b => intros; trivial
  | fail => intros; trivial
  | step c k ih =>
    intro n seen u
    unfold Packed.openings
    split
    · exact ⟨empty_subset _, fun r l => ih _ _ _ _⟩
    · exact ⟨echo_in hi, fun r l => by dsimp only; split <;> trivial⟩
theorem Echoes.foldRoundK (n : ℕ) (F : Check.Fold) (σ x x' m) : Echoes E (Packed.foldRound t i n F σ x x' m) :=
  ⟨empty_subset _, fun _ _ => trivial⟩
theorem Echoes.checkK (hi : i ∈ t.parties) (l l') : Echoes t.parties (Packed.check t i l l') :=
  (Echoes.listing (empty_subset _)).bind fun _ => (Echoes.fitted ..).bind fun _ => (Echoes.require _).bind fun _ =>
    (Echoes.foldRoundK ..).bind fun _ => (Echoes.openCoin _).bind fun _ => (Echoes.foldRoundK ..).bind fun _ => (Echoes.openCoin _).bind fun _ =>
      (Echoes.require _).bind fun _ => (Echoes.listing (echo_in hi)).bind fun _ => (Echoes.fitted ..).bind fun _ =>
        (Echoes.fitted ..).bind fun _ => Echoes.require _
theorem Echoes.engineK (hi : i ∈ t.parties) : Echoes t.parties (Packed.engine t i) :=
  (Echoes.exchange (empty_subset _)).bind fun _ => (Echoes.exchange (echo_in hi)).bind fun _ => (Echoes.require _).bind fun _ =>
    (Echoes.openingsK hi _ _ _ _ _).bind fun _ => (Echoes.checkK hi ..).bind fun _ => (Echoes.exchange (echo_in hi)).bind fun _ =>
      (Echoes.require _).bind fun _ => trivial
theorem Echoes.party (hi : i ∈ t.parties) (hn : t.receivers = ∅) : Echoes t.parties (P.party t i) := by
  refine (Echoes.exchange (empty_subset _)).bind fun _ => ?_
  split
  · exact Echoes.engineK hi
  · refine (Echoes.exchange (empty_subset _)).bind fun _ => ?_
    exact Echoes.engine
end MoulinHelped.Adaptive.Chk
