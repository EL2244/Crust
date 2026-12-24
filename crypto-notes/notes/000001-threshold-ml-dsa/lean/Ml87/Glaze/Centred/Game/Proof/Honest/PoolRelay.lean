import Ml87.Glaze.Centred.Game.Proof.Honest.Runs
-- A copy of `Glaze.Centred.Game.Proof.Honest.PoolRelay` at the constants of ML-DSA-87.
/-! # The honest run with the pool: the model allows each step, so the game is a direct run -/
noncomputable section
namespace Glaze.Game.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {α β : Type}

section Relay
variable {O : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO} (M : Model 𝒮) (S : Finset (Party Γ.ρ))
/-- From a log that meets `I`, the model allows the input `x` at all members in turn, and the log then meets `I'`. -/
def Opens (x : Command (types Γ) ⊕ 𝒮.In) (I I' : Log 𝒮 → Prop) : Prop := ∃ Inv : ℕ → Log 𝒮 → Prop, (∀ w, I w → Inv 0 w) ∧
  (∀ w, Inv Γ.ρ.N w → I' w) ∧ (∀ k w, Inv k w → Inv (k + 1) w) ∧ ∀ i ∈ S, ∀ w, Inv i w →
    (M.allows w i 0 x ∧ (x.isLeft → ∀ t, ¬ w.Started i 0 t)) ∧ ∀ o n, Inv (i + 1) (w.add (.step i 0 x o n))
/-- The model allows each round of the program. -/
def Fine : Prog (Act 𝒮) Act.Ans α → (Log 𝒮 → Prop) → Prop
  | .ret _, _ => True
  | .draw l k, I => ∀ b ∈ l.support, Fine (k b) I
  | .ask (.round x) k, I => ∃ I', Opens M S x I I' ∧ ∀ y, Fine (k y) I'
  | .ask (.oracle _) k, I => ∀ y, Fine (k y) I
  | .ask (.net _) k, I => ∀ y, Fine (k y) I
structure Tied (bad : Party Γ.ρ → Prop) (pub : Public × Pair) (u : Captured 𝒮 × Config 𝒮) (w : Whole 𝒮) : Prop where
  state : ∀ i, w.1 i = (u.1 i).getD (u.2.state i)
  shared : w.2 = u.2.shared
  kept : ∀ i, u.1 i = none ↔ ¬ bad i
  corrupt : u.2.log.Corrupt = bad
  pub : u.2.log.pub = pub
variable {M S} (g : (x : O) → RO x) {bad : Party Γ.ρ → Prop} {pub : Public × Pair} {code code' : Codes 𝒮}
  (same : ∀ i, code' i = if bad i then code i else 𝒮.step i 0)
include same
theorem opens_cpl {x I I'} (hx : Opens M S x I I') {u w} (h : Tied bad pub u w) (hI : I u.2.log) :
    Cpl (fun r r' => r.1 = r'.1 ∧ Tied bad pub r.2 r'.2 ∧ I' r.2.2.log) (under (game g M) (carry code S) (.round x) u)
      (direct g bad code' S (.round x) w) := by
  obtain ⟨Inv, first, last, skip, free⟩ := hx
  have e := lawWith_each_state (game g M) (fun l => if l ∈ S then deliver code x l else pure none) u.1 u.2
  refine Cpl.imp (e ▸ cpl_each₂ _ (turnAt g bad code' S x) (fun k u w => Tied bad pub u w ∧ Inv k u.2.log) ?_ ⟨h, first _ hI⟩ :)
    fun r r' e => ⟨e.1, e.2.1, last _ e.2.2⟩
  clear e h hI
  rintro i ⟨st, c⟩ w ⟨h, hI⟩
  have cor : c.log.Corrupt = bad := h.corrupt
  have sh : w.2 = c.shared := h.shared
  have state (s) (j) : update w.1 i s j = (update st i (some s) j).getD (c.state j) ∧
      (st i = none → update w.1 i s j = (st j).getD (update c.state i s j)) := by
    by_cases e : j = i
    · subst e; simp +contextual
    · simp [update_of_ne e, h.state j]
  by_cases hi : i ∈ S
  · simp only [turnAt, if_pos hi]
    cases hs : st i with
    | none =>
      have good : ¬ bad i := (h.kept i).1 hs
      have e : w.1 i = c.state i := by simp [h.state, hs]
      simp only [deliver, hs, Option.elim_none, lawWith_map, lawWith_call, PMF.map_comp]
      rw [game_step g M c ⟨cor ▸ good, (free i hi _ hI).1⟩, PMF.map_comp, cor, e, sh]
      simp only [turn, same i, if_neg good]
      refine Coupled.map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
      rintro r _ rfl
      refine ⟨rfl, ⟨fun j => (state _ j).2 hs, rfl, h.kept, ?_, h.pub⟩, (free i hi _ hI).2 _ _⟩
      rw [← h.corrupt]; funext j; simp [Log.Corrupt, Log.add]
    | some s =>
      have evil : bad i := not_not.1 fun n => by simpa [hs] using (h.kept i).2 n
      have e : w.1 i = s := by simp [h.state, hs]
      simp only [deliver, hs, Option.elim_some, turn, same i, if_pos evil]
      rw [lawWith_sample_seq, PMF.map_bind, PMF.map_bind]
      refine Cpl.draw _ fun k _ => ?_
      rw [lawWith_seq, game_obey g M _ c (cor ▸ evil), PMF.bind_map, PMF.map_bind, cor, e, sh]
      refine (Cpl.self _).bind (f' := fun r => PMF.pure _) ?_
      rintro r _ ⟨rfl, -⟩
      simp only [Function.comp, lawWith_pure, PMF.pure_map]
      refine Coupled.pure ⟨rfl, ⟨fun j => (state _ j).1, rfl, fun j => ?_, h.corrupt, h.pub⟩, skip _ _ hI⟩
      by_cases e : j = i
      · subst e; simp [evil]
      · simpa [update_of_ne e] using h.kept j
  · simp only [turnAt, if_neg hi]
    change Cpl _ (PMF.map _ (PMF.pure _)) _
    rw [PMF.pure_map]
    exact Coupled.pure ⟨rfl, h, skip _ _ hI⟩
theorem fine_cpl (p : Prog (Act 𝒮) Act.Ans α) {I} (hp : Fine M S p I) {u w} (h : Tied bad pub u w) (hI : I u.2.log) :
    Cpl (fun r r' => r.1 = r'.1 ∧ r.2.2.log.pub = pub) (lawWith (under (game g M) (carry code S)) p u)
      (lawWith (direct g bad code' S) p w) := by
  induction p generalizing I u w with
  | ret a => exact Coupled.pure ⟨rfl, h.pub⟩
  | draw l k ih => exact Cpl.draw l fun b hb => ih b (hp b hb) h hI
  | ask x k ih =>
    cases x with
    | oracle y =>
      simp only [lawWith, under, carry, lawWith_map, game, Model.answer, fixed_map, call, fixed, PMF.pure_map, PMF.pure_bind, direct]
      exact ih _ (hp _) h hI
    | net y =>
      simp only [lawWith, under, carry, lawWith_map, lawWith_call, game, Model.answer, Option.not_mem_none, false_imp_iff, implies_true,
        if_true, fixed_map, PMF.map_comp, direct, h.corrupt, h.shared, PMF.bind_map]
      exact Cpl.draw _ fun r _ => ih _ (hp _) ⟨h.state, rfl, h.kept, h.corrupt, h.pub⟩ hI
    | round x =>
      obtain ⟨I', hx, hp⟩ := hp
      refine (opens_cpl g same hx h hI).bind fun r r' e => ?_
      have := ih r.1 (hp r.1) e.2.1 e.2.2
      rwa [e.1] at this ⊢
omit same
/-- **The game with the network is the direct run.** -/
theorem play_direct (C : Finset (Party Γ.ρ)) (same : ∀ i, code' i = if i ∈ C then code i else 𝒮.step i 0)
    (K : Public × Pair → Prog (Act 𝒮) Act.Ans α) (fine : ∀ pub, Fine M S (K pub) fun w => ∀ i r x o n, .step i r x o n ∉ w.events) :
    fixed g ((fun r => (r.2.log.pub.1, r.1)) <$> M.play C (carrying S K code)) =
      (fixed g 𝒮.setup).bind fun x => (lawWith (direct g (· ∈ C) code' S) (K x.1) x.2).map fun r => (x.1.1, r.1) := by
  rw [fixed_map, Model.play, fixed_bind, PMF.map_bind]
  refine congrArg _ (funext ?_)
  rintro ⟨pub, st, sh⟩
  simp only [carrying, fixed_serve]
  change PMF.map _ (lawWith (game g M) _ _) = _
  rw [lawWith_map, lawWith_serve', PMF.map_comp, PMF.map_comp]
  refine Cpl.map_eq ((fine_cpl g (pub := pub) (fun i => by convert same i) _ (fine pub) ⟨fun i => ?_, rfl, fun i => by simp,
    funext fun i => by simp [Log.Corrupt], rfl⟩ fun i r x o n m => by simp at m).imp fun r r' e => Prod.ext (congrArg Prod.fst e.2 :) e.1)
  dsimp only; split_ifs <;> rfl
theorem fine_round {J : Job Γ} [Zero α] {x} {read : 𝒮.Out → Option α} {f : (Party Γ.ρ → α) → Lead 𝒮 β} {I I'} (hx : Opens M S x I I')
    (rest : ∀ v, Fine M S (f v).run I') : Fine M S (J.round x read >>= f).run I := by
  rw [Job.round, bind_assoc, run_bind]
  refine ⟨I', hx, fun y => ?_⟩
  change Fine M S (_ >>= f).run I'
  split_ifs
  exacts [rest _, trivial]
theorem fine_only {ok : Act 𝒮 → Prop} {I} (opens : ∀ x, ok (.round x) → Opens M S x I I) {p : Prog (Act 𝒮) Act.Ans α} (hp : Only ok p) :
    Fine M S p I := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (hp b hb)
  | ask x k ih =>
    cases x with
    | round x => exact ⟨I, opens x hp.1, fun y => ih y (hp.2 y)⟩
    | _ => exact fun y => ih y (hp.2 y)
end Relay

/-! ## The caps -/
abbrev Steps (Γ : Setting) := Party Γ.ρ → ℕ → Command (types Γ) ⊕ In₂ Γ → State₂ Γ → Calls₂ Γ (Said₂ Γ × State₂ Γ)
variable {step : Steps Γ} (J : Job Γ)
/-- The acts of the blocks of a job. -/
def InBlock : Act (scheme Γ) → Prop
  | .round (.inr (.answer id b)) => id = J.id ∧ b < J.B.blocks
  | .round (.inr (.join ..)) | .round (.inl _) => False
  | _ => True
/-- The input names the pool of the job, and one of its blocks. -/
def Named (x : Command (types Γ) ⊕ In₂ Γ) : Prop :=
  (∀ id S B, x = .inr (.pool1 id S B) → id = J.id ∧ B = J.B ∧ S = J.S) ∧ ∀ id b r, x = .inr (.answer id b r) → id = J.id ∧ b < J.B.blocks
def AllNamed (w : Log (pooled step)) : Prop := ∀ i r x o n, .step i r x o n ∈ w.events → Named J x
def joined (w : Log (pooled step)) : List (B32 × Order Γ) :=
  w.events.filterMap fun | .step _ _ (.inr (.pool1 id _ B)) _ _ => some (id, B) | _ => none
/-- The model allows the inputs of the job, with at most one first step of the pool for each member. -/
def Allows (M : Model (pooled step)) : Prop :=
  ∀ w i x, AllNamed J w → Named J x → (∀ id S B, x = .inr (.pool1 id S B) → (joined w).length < #J.S) → M.allows w i 0 x
theorem allows_model {Qa Qs Qr} (fit : J.Fits Qa Qs) (cap : #J.S ≤ Qr) : Allows J (step := step₂) (model₂ Γ Qa Qs Qr) := by
  intro w i x all named few
  rcases x with _ | x
  · trivial
  cases x with
  | pool1 id S B =>
    obtain ⟨rfl, rfl, -⟩ := named.1 _ _ _ rfl
    refine ⟨(sum_le_sum_of_subset (t := {(J.id, J.B)}) (insert_subset (mem_singleton_self _) fun p hp => ?_)).trans
      (by simpa using fit.2.2.1), (congrArg _ (List.filterMap_congr ?_)).trans_lt ((few _ _ _ rfl).trans_le cap)⟩
    · obtain ⟨e, he, h⟩ := List.mem_filterMap.1 (List.mem_toFinset.1 hp)
      split at h <;> cases h
      obtain ⟨rfl, rfl, -⟩ := (all _ _ _ _ _ he).1 _ _ _ rfl
      exact mem_singleton_self _
    · rintro (⟨_, _, _ | x, _⟩ | _) - <;> (try cases x) <;> rfl
  | answer id b r =>
    have mem {id b} (h : id = J.id ∧ b < J.B.blocks) : (id, b) ∈ ({J.id} : Finset B32) ×ˢ range J.B.blocks := mem_product.2 ⟨mem_singleton.2 h.1, mem_range.2 h.2⟩
    refine (card_le_card (insert_subset (mem (named.2 _ _ _ rfl)) fun p hp => ?_)).trans
      (by simpa using fit.2.2.2.1)
    obtain ⟨e, he, h⟩ := List.mem_filterMap.1 (List.mem_toFinset.1 hp)
    split at h <;> cases h
    exact mem ((all _ _ _ _ _ he).2 _ _ _ rfl)
  | _ => trivial
variable {J} {M : Model (pooled step)} (hM : Allows J M)
theorem AllNamed.add {w : Log (pooled step)} (h : AllNamed J w) {i r x o n} (hx : Named J x) : AllNamed J (w.add (.step i r x o n)) :=
  fun _ _ _ _ _ m => (List.mem_cons.1 m).elim (fun e => by cases e; exact hx) (h _ _ _ _ _)
include hM
theorem opens_later {x} (named : Named J (.inr x)) (later : ∀ id S B, x ≠ .pool1 id S B) : Opens M J.S (.inr x) (AllNamed J) (AllNamed J) :=
  ⟨fun _ => AllNamed J, fun _ => id, fun _ => id, fun _ _ => id, fun i _ w h =>
    ⟨⟨hM w i _ h named fun _ _ _ e => (later _ _ _ (Sum.inr.inj e)).elim, nofun⟩, fun _ _ => h.add named⟩⟩
theorem fine_lead (pub last) :
    Fine M J.S (J.lead₂ (step := step) pub last).run fun w => ∀ i r x o n, .step i r x o n ∉ w.events := by
  have later {x} (h : ∀ id S B, x ≠ .pool1 id S B) (h' : ∀ id b r, x ≠ .answer id b r) := opens_later hM (x := x)
    ⟨fun _ _ _ e => (h _ _ _ (Sum.inr.inj e)).elim, fun _ _ _ e => (h' _ _ _ (Sum.inr.inj e)).elim⟩ h
  refine fine_round (I' := fun w => AllNamed J w ∧ joined w = []) ⟨fun k w => (AllNamed J w ∧ joined w = []) ∧
    ∀ i : Party Γ.ρ, k ≤ i → ∀ t, ¬ w.Started i 0 t, fun w h => ⟨⟨fun _ _ _ _ _ m => (h _ _ _ _ _ m).elim, ?_⟩,
      fun _ _ _ ⟨_, _, m⟩ => h _ _ _ _ _ m⟩, fun _ h => h.1, fun k w h => ⟨h.1, fun i hi => h.2 i (by omega)⟩, fun i _ w h =>
    ⟨⟨hM w i _ h.1.1 ⟨nofun, nofun⟩ nofun, fun _ => h.2 i le_rfl⟩, fun o n => ⟨⟨h.1.1.add ⟨nofun, nofun⟩, h.1.2⟩, fun j hj t ⟨_, _, m⟩ => ?_⟩⟩⟩
    fun _ _ => fine_round (I' := AllNamed J) ⟨fun k w => AllNamed J w ∧ (joined w).length ≤ #{j ∈ J.S | j.val < k}, fun w h => ⟨h.1, by simp [h.2]⟩,
      fun _ h => h.1, fun k w h => ⟨h.1, h.2.trans (card_le_card (monotone_filter_right _ fun j _ hj => by omega))⟩, fun i hi w h => ?_⟩
    fun _ => fine_round (later nofun nofun) fun _ => fine_round (later nofun nofun) fun _ => fine_round (later nofun nofun) fun _ =>
      fine_round (later nofun nofun) fun _ => fine_round (later nofun nofun) fun _ => fine_round (later nofun nofun) fun _ => ?_
  · refine List.filterMap_eq_nil_iff.2 fun e he => ?_
    split
    exacts [(h _ _ _ _ _ he).elim, rfl]
  · rcases List.mem_cons.1 m with m | m
    · obtain rfl : j = i := by injection m
      omega
    · exact h.2 j (by omega) t ⟨_, _, m⟩
  · have named : Named J (.inr (.pool1 J.id J.S J.B)) := ⟨fun _ _ _ e => by cases e; exact ⟨rfl, rfl, rfl⟩, nofun⟩
    have more : #{j ∈ J.S | j.val < i.val} < #{j ∈ J.S | j.val < i.val + 1} := card_lt_card
      ⟨monotone_filter_right _ fun j _ hj => by omega, fun s => by simpa using s (x := i) (by simp [hi])⟩
    exact ⟨⟨hM w i _ h.1 named fun _ _ _ _ => (h.2.trans_lt more).trans_le (card_filter_le ..), nofun⟩,
      fun o n => ⟨h.1.add named, h.2.trans_lt more⟩⟩
  · refine fine_only (ok := fun | .round x => ∃ y, x = .inr y ∧ Named J x ∧ ∀ id S B, y ≠ .pool1 id S B | _ => True)
      (fun x ⟨y, e, h⟩ => by subst e; exact opens_later hM h.1 h.2) (only_bind (only_serve (only_blocks (ok := InBlock J) fun b hb =>
        only_block (fun _ => trivial) (fun x e => by cases x <;> trivial) ⟨rfl, List.mem_range.1 hb⟩ pub) ?_ _) fun _ => trivial)
    rintro ((x | x) | x | (x | x)) m h
    iterate 2 exact ⟨trivial, fun _ => trivial⟩
    · trivial
    · exact h.elim
    · refine ⟨⟨_, rfl, ?_⟩, fun _ => trivial⟩
      cases x with
      | join => exact h.elim
      | answer => exact ⟨⟨nofun, fun _ _ _ e => by cases e; exact h⟩, nofun⟩
      | _ => exact ⟨⟨nofun, nofun⟩, nofun⟩

end Glaze.Game.Run
