import ExactSeeds.Specified.Proof.LateRun
import ExactSeeds.SlotSpecified.Proof.CountEnv
import ExactSeeds.SlotBatch.Proof.Joined.LongRun
/-! # Seeds of runs are read under names that starts have given -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine (Sets)
open Joined.Proof.Long (AllFine stray fine_asking begins Grown)
open Joined.Proof.WholeCounts (hostOn_other quiet_fetch quiet_serve)
open Joined.Proof.Whole (kidOf)
open ExactSeeds.Joined.Specified.Proof.Later

namespace Settle
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (Z : Paging S) {H : Bytes → Out} {C : Finset G.H}

/-- The label is that of a seed of an attempt in the batch with the name. -/
def Seeded (A : Mat) (a : (S.J A).E.KeyName) (o : (Z.low A).Other) (rid : (S.J A).E.Dg) : Prop :=
  ∃ x V, a = Z.keyAt A (.seed x V) ∧ o = Z.label A (.seed x V) ∧ x.1 = (S.J A).digest rid

include Z in
theorem card_sets (A : Mat) : Fintype.card (Sets G.H Γ.f) = Fintype.card (S.J A).E.Sets := by
  have e : Γ.f = (S.J A).E.f := Z.degree.1.trans (Z.degree.2 _).symm
  refine (Fintype.card_finset_len _).trans (Eq.trans ?_ (Fintype.card_finset_len _).symm)
  rw [e, Fintype.card_congr (S.J A).holder]

theorem few (A : Mat) {most : ℕ} (h : ∀ l, ((Z.low A).reach l).keys ≤ most) :
    Few (Seeded Z A) most (2 ^ 16 * Fintype.card (S.J A).E.Sets) := by
  refine ⟨h, fun rid => ?_⟩
  let f (j : ZMod (2 ^ 16)) (V : Sets G.H Γ.f) : (S.J A).E.KeyName × (Z.low A).Other :=
    (Z.keyAt A (.seed ((S.J A).digest rid, j) V), Z.label A (.seed ((S.J A).digest rid, j) V))
  have all {α β γ : Type} [Fintype α] [Fintype β] (f : α → β → γ) :
      ∃ s : Finset γ, #s ≤ Fintype.card α * Fintype.card β ∧ ∀ a b, f a b ∈ s :=
    ⟨univ.image fun y : α × β => f y.1 y.2, card_image_le.trans (by rw [card_univ, Fintype.card_prod]),
      fun a b => mem_image.2 ⟨(a, b), mem_univ _, rfl⟩⟩
  obtain ⟨s, hs, mem⟩ := all f
  rw [ZMod.card, card_sets Z A] at hs
  refine ⟨s, hs, fun a o ⟨x, V, e₁, e₂, e₃⟩ => ?_⟩
  have := mem x.2 V
  simp only [f, ← e₃] at this
  rwa [e₁, e₂]

theorem small (J : Setup Γ G) (x) (y) (h : J.order x = some y) : y.r.attempts.length ≤ J.D.n := by
  obtain ⟨v, -, e⟩ := Option.bind_eq_some_iff.1 h
  have := ((J.π.ok _ _ e).1.fits.1 .round).1
  simp only [Prep.Design.count] at this
  omega

variable {Z} {kid : S.Kid} {told : Told Z (mat kid)} {salt} {key : G.H → G.Wires}
variable (C) in
/-- The batches of the parties have names in D. -/
def Inv {J : Setup Γ G} (D : Set J.E.Dg) (st : J.State) : Prop := ∃ N : Finset J.E.Dg, ↑N ⊆ D ∧ AllFine C J.D.n N st

theorem acts_fair {D : Set kid.J.E.Dg} {N : Finset kid.J.E.Dg} (h : ↑N ⊆ D) (c : Needs kid) (T) :
    (toActs kid told salt c T).Calls (fun a => ¬ Fair (Seeded Z (mat kid)) D a) (1 * (stray kid kid.J.D.n N c).toNat) := by
  rcases c with (c | z) | ⟨i, u⟩
  · cases c
    case draw => cases salt; exacts [trivial, (Prog.Calls.call_zero (by simp [Fair]) _).map]
    all_goals exact (Prog.Calls.call_zero (by simp [Fair]) _).map
  · exact quiet_fetch ..
  · refine ((Prog.Calls.call _).mono ?_).map
    cases e : stray kid kid.J.D.n N (.inr (i, u))
    · refine le_of_eq ?_
      simp only [Bool.toNat_eq_zero, Bool.toNat_false, mul_zero, decide_eq_false_iff_not, not_not]
      intro k
      obtain ⟨x, V, rfl⟩ := Z.seeds _ u k
      obtain ⟨r, m, j, -, rfl⟩ := not_not.1 (of_decide_eq_false e)
      exact ⟨r, h m, _, V, rfl, rfl, rfl⟩
    · exact Bool.toNat_le _

theorem start_books (i x) (st : kid.J.State) (T) {D : Set kid.J.E.Dg} (h : ∀ j, ∀ B ∈ (st.party j).books, B.rid ∈ D) :
    Named (Seeded Z (mat kid)) ((asking H C kid key (.inr (.start i x)) st).serve (toActs kid told salt) T) D
      fun r D' => ∀ j, ∀ B ∈ (r.1.2.party j).books, B.rid ∈ D' := by
  simp only [asking]
  rw [hostOn_other (x := .inr (.start i x)) rfl]
  simp only [Setup.host]
  cases kid.J.request x _ _ with
  | none => exact h
  | some r =>
    simp only [Option.elim_some, via_bind, serve_seq]
    refine Named.bind (Named.of_leaves (E := fun _ => True) (D := D) ?_ (SeedEngine.Keyed.Proof.Ends.triv _) Set.Subset.rfl)
      fun y D' e _ => ?_
    · exact (Prog.Calls.serve (acts_fair (N := ∅) (by simp)) (Joined.Proof.KeyCounts.quiet_via
        (fun _ => Prog.Calls.call_zero rfl _) _) T).mono le_rfl
    have old (D'' : Set kid.J.E.Dg) (e' : D' ⊆ D'') : ∀ j, ∀ B ∈ (st.party j).books, B.rid ∈ D'' := fun j B m => e' (e (h j B m))
    split
    · refine ⟨trivial, fun a => ?_⟩
      rcases a with _ | ⟨rid, macs⟩
      · exact old _ Set.Subset.rfl
      · intro j B m
        by_cases q : j = i
        · subst q
          simp only [Setup.State.put, update_self, List.mem_append, List.mem_singleton] at m
          rcases m with m | rfl
          exacts [old _ (Set.subset_insert _ _) j B m, Set.mem_insert _ _]
        · simp only [Setup.State.put, update_of_ne q] at m
          exact old _ (Set.subset_insert _ _) j B m
    · exact old _ Set.Subset.rfl

theorem asking_named (x : kid.J.Ask) (st : kid.J.State) (T) {D : Set kid.J.E.Dg} (h : Inv C D st) :
    Named (Seeded Z (mat kid)) ((asking H C kid key (.inr x) st).serve (toActs kid told salt) T) D fun r D' => Inv C D' r.1.2 := by
  obtain ⟨N, sub, fine⟩ := h
  obtain ⟨a, b⟩ := fine_asking (H := H) (key := key) (small kid.J) (.inr x) fine
  have l := Joined.Proof.Label.leaves_serve_result b (toActs kid told salt) T
  cases e : begins (.inr x : kid.J.Calls)
  · refine (Named.of_leaves ((Prog.Calls.serve (acts_fair sub) a T).mono le_rfl) l Set.Subset.rfl).mono fun r D' s ⟨⟨N', p, q, f⟩, _⟩ => ?_
    rw [e] at q
    exact ⟨N, sub.trans s, eq_of_subset_of_card_le p q ▸ f⟩
  · cases x <;> try cases e
    refine ((start_books _ _ st T fun j B m => sub ((fine j).books B m).1).and_leaves l).mono fun r D' _ ⟨k, N', _, _, f⟩ => ?_
    refine ⟨N'.filter (· ∈ D'), fun y m => (mem_filter.1 m).2, fun j => ?_⟩
    exact ⟨fun B m => ⟨mem_filter.2 ⟨((f j).books B m).1, k j B m⟩, ((f j).books B m).2⟩, (f j).honest, (f j).waits, (f j).ready,
      (f j).sights⟩

variable {rho : Rho} {s : Pair}
theorem lodge_named (c : Handed Z (S.K.expandA rho)) (w : Lobby S (S.K.expandA rho)) (D) (h : Inv C D w.1) :
    Named (Seeded Z (S.K.expandA rho)) (lodge C H s c w) D fun r D' => Inv C D' r.2.1 := by
  have grow {D'} (e : D ⊆ D') : Inv C D' w.1 := let ⟨N, a, b⟩ := h; ⟨N, a.trans e, b⟩
  obtain ⟨told, y, x⟩ := c
  cases x with
  | hash z => exact ⟨trivial, fun _ => h⟩
  | oracle z =>
    exact (Named.of_leaves (E := fun _ => True) (D := D) (quiet_fetch ..) (SeedEngine.Keyed.Proof.Ends.triv _) Set.Subset.rfl).map
      fun _ _ e _ => grow e
  | draw i z => exact (asking_named (kid := kidOf S rho s) _ _ _ h).map fun _ _ _ k => k
  | ask x => exact (asking_named (kid := kidOf S rho s) _ _ _ h).map fun _ _ _ k => k
  | clock i b u =>
    simp only [lodge]
    cases (w.1.party i).books[b]?
    exacts [h, ⟨trivial, fun _ => h⟩]

theorem env_named (cap strong) (D : Prog (Handed Z (S.K.expandA rho)) Handed.Ans (Bytes × Sig)) :
    Named (Seeded Z (S.K.expandA rho)) (env C H cap strong s D) ∅ fun _ _ => True :=
  have first : AllFine C (S.J (S.K.expandA rho)).D.n ∅ (.start (S.J (S.K.expandA rho))) := fun _ =>
    ⟨fun _ h => (nomatch h), fun _ => rfl, fun _ _ _ h => (nomatch h), fun _ h => (nomatch h), fun _ _ h => nomatch h⟩
  (Named.serve (Inv := fun D (w : Lobby S (S.K.expandA rho)) => Inv C D w.1) lodge_named D ⟨∅, by simp, first⟩).map
    fun _ _ _ _ => trivial
end Settle

theorem late_of (keeps : EnvKeeps) : Late := by
  intro Γ G S Z H C cap strong z rho s D n c fits tally A J
  have k := keeps Γ G S Z H C cap strong rho s D n c tally
  have a := ExactSeeds.Joined.Specified.Proof.Later.near (X := J.X) (I := filling (Z.fill A)) (C := {J.E.plus}) (F := Classical.arbitrary _)
    (Settle.few Z A (fits.batches A).2.2.2.2) (N := n.batch.hashes + n.batch.steps) ((k.2.1.or k.1.2.1).of_le fun c h => by
      rcases c with c | _ | _ | _ | _ | _ <;> try first | rfl | cases h
      cases c <;> first | rfl | cases h) (k.1.1.of_le fun c h => by
      rcases c with c | _ | _ | _ | _ | _ <;> try cases h
      cases c <;> first | rfl | cases h) (Settle.env_named cap strong D)
  rw [behind_eq]
  refine a.trans (add_le_add (le_of_eq ?_) le_rfl)
  unfold world
  refine congrArg (mean _) (funext fun x => ?_)
  have : lay J.X (filling (Z.fill A)) {J.E.plus} (Classical.arbitrary _) x.2 false x.1.1 = settled J.X (filling (Z.fill A)) x.1 x.2 := by
    funext c u; cases c <;> rfl
  rw [this]
  rfl

theorem late : Late := late_of envKeeps
end ExactSeeds.SlotBatch.Joined.Specified.Proof
