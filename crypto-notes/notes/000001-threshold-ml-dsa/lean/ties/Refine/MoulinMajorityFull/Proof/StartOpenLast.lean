import Refine.MoulinMajorityFull.Proof.JoinBase
import Refine.MoulinMajorityFull.Proof.JoinPassDone
import Refine.MoulinMajorityFull.Proof.StartOpenWire
import MoulinMajority.Proof.Approvals.CoreEarly
open MoulinMajority MoulinMajority.Approvals MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority
variable {G : Setup} {γ : Type}

def NoGv {O Q : Type} {R : Q → Type} {β : Type} : PartySteps G O Q R β → Prop
  | .send m k => (m.step matches .testValue _) = false ∧ ∀ r l, NoGv (k r l)
  | .ask _ k => ∀ y, NoGv (k y)
  | _ => True
theorem noGv_bind {O Q : Type} {R : Q → Type} {α β : Type} (f : PartySteps G O Q R α) (g : α → PartySteps G O Q R β)
    (hf : NoGv f) (hg : ∀ a, NoGv (g a)) : NoGv (f >>= g) := by
  induction f with
  | done a => exact hg a
  | fail => trivial
  | send m k ih => exact ⟨hf.1, fun r l => ih r l (hf.2 r l)⟩
  | ask x k ih => exact fun y => ih y (hf y)
theorem noGv_require {O Q : Type} {R : Q → Type} (p : Prop) : NoGv (require p : PartySteps G O Q R Unit) := by
  unfold require; split <;> trivial
theorem noGv_fitted {O Q : Type} {R : Q → Type} (s : Finset (Party G)) (f : ℕ) (l : Party G → Vals) :
    NoGv (fitted s f l : PartySteps G O Q R (ℕ → Vals)) := by
  unfold fitted; cases fit G.point s f l <;> trivial
theorem noGv_listing {O Q : Type} {R : Q → Type} (i : Party G) (s echo : Finset (Party G)) (x : O → Vals) :
    NoGv (listing i s echo x : PartySteps G O Q R (Party G → Vals)) := ⟨rfl, fun _ _ => trivial⟩
theorem noGv_shows {β : Type} (t : MoulinMajority.Task G) (P : Plan) (i : Party G) : ∀ (F : Program MoulinMajority.Affine β) (at' : Bool → ℕ) (seen : List OpenedRelation)
    (n : ℕ) (x : PartyState G → Message G), NoGv (P.openings t i F at' seen n x) := by
  intro F
  induction F with
  | done b => intro _ _ _ _; trivial
  | fail => intro _ _ _ _; trivial
  | step c k ih => intro at' seen n x; exact ⟨rfl, fun r _ => ih _ _ _ _ _⟩
theorem noGv_coin (t : MoulinMajority.Task G) (i : Party G) (x : PartyState G → Vals) : NoGv (openCoin t i x) :=
  noGv_bind _ _ (noGv_listing _ _ _ _) fun _ => noGv_bind _ _ (noGv_fitted _ _ _) fun _ => trivial
theorem noGv_summing (t : MoulinMajority.Task G) (i : Party G) (n : ℕ) (R : Fold) (x : PartyState G → ℕ → Kp) :
    NoGv (MoulinMajority.foldRound t i n R x) :=
  ⟨rfl, fun _ _ => trivial⟩
theorem noGv_check (t : MoulinMajority.Task G) (P : Plan) (i : Party G) (l : List OpenedRelation) (n : ℕ) : NoGv (P.check t i l n) := by
  unfold Plan.check
  repeat' (first
    | exact noGv_coin _ _ _
    | exact noGv_summing _ _ _ _ _
    | exact noGv_fitted _ _ _
    | exact noGv_require _
    | exact noGv_listing _ _ _ _
    | exact ⟨rfl, fun _ _ => trivial⟩
    | (apply noGv_bind <;> intros)
    | split
    | trivial)
theorem noGv_engine (t : MoulinMajority.Task G) (P : Plan) (i : Party G) : NoGv (P.engine t i) := by
  unfold Plan.engine
  repeat' (first
    | exact noGv_check _ _ _ _ _
    | exact noGv_shows _ _ _ _ _ _ _ _
    | exact noGv_require _
    | (apply noGv_bind <;> intros)
    | split
    | exact ⟨rfl, fun _ _ => trivial⟩
    | trivial)
theorem noGv_packShows {β : Type} (t : MoulinMajority.Task G) (i : Party G) (r₃ : Broadcast G) : ∀ (F : Program MoulinMajority.Affine β) (n : ℕ)
    (seen : List SlotRelation) (u : Vals), NoGv (openings t i r₃ F n seen u) := by
  intro F
  induction F with
  | done b => intro _ _ _; trivial
  | fail => intro _ _ _; trivial
  | step c k ih =>
    intro n seen u
    unfold openings
    split
    · exact ⟨rfl, fun _ _ => ih _ _ _ _⟩
    · exact ⟨rfl, fun _ _ => by dsimp only; split <;> trivial⟩
theorem noGv_packEngine (t : MoulinMajority.Task G) (i : Party G) : NoGv (engine t i) := by
  unfold engine
  repeat' (first
    | exact noGv_packShows _ _ _ _ _ _ _
    | exact noGv_require _
    | exact noGv_fitted _ _ _
    | exact noGv_listing _ _ _ _
    | (apply noGv_bind <;> intros)
    | split
    | exact ⟨rfl, fun _ _ => trivial⟩
    | trivial)
theorem noGv_party (t : MoulinMajority.Task G) (j : Party G) : NoGv (t.plan.party t j) := by
  unfold Plan.party
  repeat' (first
    | exact noGv_packEngine _ _
    | exact noGv_engine _ _ _
    | (apply noGv_bind <;> intros)
    | split
    | exact ⟨rfl, fun _ _ => trivial⟩
    | trivial)
theorem noGv_first (t : MoulinMajority.Task G) (j : Party G) (r : Broadcast G) (l : Party G → Vals) : NoGv (firstK t j r l) := by
  have h := noGv_party t j
  rw [party_send] at h
  exact h.2 r l

theorem noLast_all (t : MoulinMajority.Task G) (i : Party G) (h : ∀ n, LastAt t i n = false) : ∀ (f : PreCommit G γ), NoGv f → ∀ (n : ℕ), NoLast t i n f := by
  intro f
  induction f with
  | done b => intro _ n; simp [NoLast]
  | fail => intro _ n; simp [NoLast]
  | send s k ih => intro hg n; exact ⟨h n, hg.1, fun r l => ih r l (hg.2 r l) (n + 1)⟩
  | ask x k ih => intro _ n; simp [NoLast]

theorem getD_of_all {α : Type} (L : List (List α)) (P : List α → Prop) (h : ∀ row ∈ L, P row) (h0 : P []) (n : ℕ) :
    P (L.getD n []) := by
  rw [List.getD_eq_getElem?_getD]
  cases hn : L[n]? with
  | none => exact h0
  | some row => exact h row (List.mem_of_getElem? hn)

theorem lastAt_make (ρ : ℕ) (i : Party G) (hi : i ∈ (Task.keygen ρ : MoulinMajority.Task G).parties) (n : ℕ) : LastAt (.keygen ρ) i n = false := by
  have hm : i ∈ (Task.keygen ρ : MoulinMajority.Task G).partyList := by simpa [Task.partyList] using hi
  unfold LastAt
  apply getD_of_all _ (fun row => row.any _ = false) _ rfl
  simp [Task.rounds, checkRounds, hm]
theorem lastAt_batch (S : Finset (Party G)) (key : KeyInfo) (K : Size) (hk : K.slots = 0) (i : Party G)
    (hi : i ∈ (Task.batch S key K : MoulinMajority.Task G).parties) (n : ℕ) : LastAt (.batch S key K) i n = false := by
  obtain ⟨K, k, w⟩ := K; simp only at hk; subst hk
  have hm : i ∈ (Task.batch S key ⟨K, 0, w⟩ : MoulinMajority.Task G).partyList := by simpa [Task.partyList] using hi
  unfold LastAt
  apply getD_of_all _ (fun row => row.any _ = false) _ rfl
  simp [Task.rounds, checkRounds, hm]
theorem lastAt_signer (S : Finset (Party G)) (key : KeyInfo) (K : Size) (hk : K.slots ≠ 0) (i : Party G)
    (hi : i ∈ (Task.batch S key K : MoulinMajority.Task G).signers) (n : ℕ) : LastAt (.batch S key K) i n = false := by
  have hw : i ∈ holders (Task.batch S key K : MoulinMajority.Task G) true := by simpa [holders] using hi
  obtain ⟨K, k, w⟩ := K; simp only at hk
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  unfold LastAt
  apply getD_of_all _ (fun row => row.any _ = false) _ rfl
  simp [Task.rounds, hw]

theorem lastAt_reshare12 (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) (i : Party G) (hi : i ∈ (Task.reshare S key ρ : MoulinMajority.Task G).parties ∪ (Task.reshare S key ρ : MoulinMajority.Task G).receivers) :
    LastAt (.reshare S key ρ) i 1 = false ∧ LastAt (.reshare S key ρ) i 2 = false := by
  have hm : i ∈ (Task.reshare S key ρ : MoulinMajority.Task G).partyList ++ (Task.reshare S key ρ : MoulinMajority.Task G).receiverList := by
    simp only [Task.partyList, Task.receiverList, List.mem_append, Finset.mem_sort]; simpa using hi
  constructor
  · simp [LastAt, Task.rounds]
  · simp [LastAt, Task.rounds]
    exact fun h => (List.mem_append.1 hm).resolve_left h

theorem noLast_first (t : MoulinMajority.Task G) (j : Party G) (ht : t.Ok) (hj : j ∈ t.parties ∪ t.receivers) (hh : ¬ Linking.Helper t j) (r : Broadcast G)
    (lst : Party G → Vals) :
    NoLast t j 1 (firstK t j r lst) := by
  cases t with
  | keygen ρ =>
    have : j ∈ (Task.keygen ρ : MoulinMajority.Task G).parties := by simpa [Task.receivers] using hj
    exact noLast_all _ _ (lastAt_make ρ j this) _ (noGv_first _ _ _ _) _
  | batch S key K =>
    have : j ∈ (Task.batch S key K : MoulinMajority.Task G).parties := by simpa [Task.receivers] using hj
    by_cases hk : K.slots = 0
    · exact noLast_all _ _ (lastAt_batch S key K hk j this) _ (noGv_first _ _ _ _) _
    · have hw : j ∈ (Task.batch S key K : MoulinMajority.Task G).signers := by
        by_contra hw; exact hh (Finset.mem_sdiff.2 ⟨this, hw⟩)
      exact noLast_all _ _ (lastAt_signer S key K hk j hw) _ (noGv_first _ _ _ _) _
  | reshare S key ρ =>
    have hnew : (Task.reshare S key ρ : MoulinMajority.Task G).receivers ≠ ∅ := by
      have := ht.2.2.2.2.2; simpa [Task.receivers, Finset.nonempty_iff_ne_empty] using this
    obtain ⟨h1, h2⟩ := lastAt_reshare12 S key ρ j hj
    unfold firstK
    simp only [Plan.party]
    rw [if_neg hnew]
    exact ⟨h1, rfl, fun _ _ => ⟨h2, rfl, fun _ _ => trivial⟩⟩

theorem passAt_of_timed (t : MoulinMajority.Task G) {i : Party G} : ∀ (f : PreCommit G (PrepResult G)) (past : List (Broadcast G)), Core.Timed t i f past →
    (t.slots ≠ 0 → i ∈ t.signers → PassDone (Linking.passAt t) f past ∧ (past.length = Linking.passAt t → ∃ b, f = .done b)) →
    PassAt t i past.length f := by
  intro f
  induction f with
  | done κ =>
    intro past h _
    simp only [Core.Timed] at h
    refine ⟨?_, ?_, h.2, fun hk => by rw [h.1, Linking.passAt_packed hk]⟩
    all_goals (rw [h.1]; cases t <;> simp [Linking.passAt] <;> try (split <;> omega))
  | fail =>
    intro past _ hd; rintro ⟨hk, hw, e⟩
    obtain ⟨b, hb⟩ := (hd hk hw).2 (by rw [Linking.passAt_packed hk]; exact e)
    cases hb
  | send s k ih =>
    intro past h hd
    refine ⟨fun hk hw => ⟨?_, fun e => ((hd hk hw).1.2.1 (by rw [Linking.passAt_packed hk]; exact e)).1⟩,
      fun r l => ih r l (r :: past) (h.2.2 r l) fun hk hw => ⟨(hd hk hw).1.2.2 r l, ?_⟩⟩
    · have := (hd hk hw).1.1; rwa [Linking.passAt_packed hk] at this
    intro e
    exact ((hd hk hw).1.2.1 (by simpa using e)).2 r l
  | ask x k ih => exact x.elim

theorem passAt_first (hG : G.Ok) (t : MoulinMajority.Task G) (j : Party G) (ht : t.Ok) (hj : j ∈ t.parties ∪ t.receivers) (r : Broadcast G)
    (lst : Party G → Vals) : PassAt t j 1 (firstK t j r lst) := by
  have h := Core.timed_member hG ht hj
  rw [party_send] at h
  refine passAt_of_timed t _ [r] (h.2.2 r lst) fun hk hw => ⟨?_, fun e => absurd e ?_⟩
  · have hd := passDone_party (i := j) hk hw
    rw [party_send] at hd
    exact hd.next r lst
  · rw [Linking.passAt_packed hk]; simp
end Refine.MoulinMajorityFull
