import Ml87.Glaze.Centred.Game.Proof.Honest.PoolRelay
import Ml87.Glaze.Centred.Game.Proof.Honest.PoolLaw
import Ml87.Glaze.Centred.Game.Proof.Honest.Block
-- A copy of `Glaze.Centred.Game.Proof.Honest.PoolSteps` at the constants of ML-DSA-87.
/-! # The honest run with the pool: the steps of one member, which may shift its share of the coin -/
noncomputable section
namespace Glaze.Game.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Subgaussian Function Classical JointTest
open Finset hiding image pi
variable {Γ : Setting} {α β γ σ τ : Type}

/-! ## Loops -/
section Loops
variable {n : ℕ}
/-- Two loops, step by step, with related values. -/
theorem cpl_each₃ (m : Fin n → StateT σ PMF β) (m' : Fin n → StateT τ PMF γ) (Rel : ℕ → σ → τ → Prop) (Val : Fin n → β → γ → Prop)
    (step : ∀ (i : Fin n) s t, Rel i s t → Cpl (fun r r' => Val i r.1 r'.1 ∧ Rel (i + 1) r.2 r'.2) (m i s) (m' i t)) {s t} (h : Rel 0 s t) :
    Cpl (fun r r' => (∀ i, Val i (r.1 i) (r'.1 i)) ∧ Rel n r.2 r'.2) (each n m s) (each n m' t) := by
  induction n generalizing Rel s t with
  | zero => exact Coupled.pure ⟨fun i => i.elim0, h⟩
  | succ n ih =>
    rw [each_succ_state, each_succ_state]
    refine (step 0 s t h).bind fun r r' e => Coupled.map ?_
    exact (ih _ _ (fun k => Rel (k + 1)) (fun i => Val i.succ) (fun i => step i.succ) e.2).imp fun v v' e' => ⟨Fin.cases e.1 e'.1, e'.2⟩
/-- A draw that the first working step makes may be made before the loop. -/
theorem each_early (m : Fin n → StateT σ PMF β) (l : PMF γ) (f : γ → σ) (s : σ) (c : β) (W : Fin n → Prop) (some : ∃ i, W i)
    (yes : ∀ i, W i → m i s = l.bind fun u => m i (f u)) (no : ∀ i, ¬ W i → ∀ s, m i s = .pure (c, s)) :
    each n m s = l.bind fun u => each n m (f u) := by
  induction n with
  | zero => exact some.choose.elim0
  | succ n ih =>
    simp only [each_succ_state]
    by_cases h : W 0
    · rw [yes 0 h, PMF.bind_bind]
    · obtain ⟨i, hi⟩ := some
      simp only [no 0 h, PMF.pure_bind]
      rw [ih _ (fun i => W i.succ) (Fin.cases (fun e => (h e).elim) (fun j e => ⟨j, e⟩) i hi) (fun i => yes i.succ) fun i => no i.succ,
        PMF.map_bind]
variable {St Out Z : Type}
def stepBy (t : Fin n → St → Z → PMF ((Out × St) × Z)) (S : Finset (Fin n)) (i : Fin n) : StateT ((Fin n → St) × Z) PMF (Option Out) :=
  fun w => if i ∈ S then (t i (w.1 i) w.2).map fun r => (some r.1.1, update w.1 i r.1.2, r.2) else .pure (none, w)
/-- One round beside independent draws, for any steps. -/
theorem stepBy_cpl [Nonempty γ] {t : Fin n → St → Z → PMF ((Out × St) × Z)} {S : Finset (Fin n)} (q : S → PMF γ) (Pre : S → St → Z → Prop)
    (Post : S → γ → Out → St → Z → Prop) (I : Z → Prop) (Le : S → Z → Z → Prop)
    (one : ∀ (i : S) s z, I z → Pre i s z → Cpl (fun r a => Post i a r.1.1 r.1.2 r.2 ∧ I r.2 ∧ Le i z r.2) (t i s z) (q i))
    (keep : ∀ i j s z z', i ≠ j → Le i z z' → (Pre j s z → Pre j s z') ∧ ∀ a y, Post j a y s z → Post j a y s z')
    {w : (Fin n → St) × Z} (hI : I w.2) (hP : ∀ i : S, Pre i (w.1 i) w.2) :
    Cpl (fun r a => (∀ i : S, ∃ y, r.1 i = some y ∧ Post i (a i) y (r.2.1 i) r.2.2) ∧ I r.2.2) (each n (stepBy t S) w) (pi q) := by
  rw [← restrict_each S q (.pure (Classical.arbitrary γ))]
  refine Cpl.map_right (Cpl.imp (cpl_each _ _ (fun i w => ∀ h : i ∈ S, Pre ⟨i, h⟩ (w.1 i) w.2)
    (fun i a y w => ∀ h : i ∈ S, ∃ y', y = some y' ∧ Post ⟨i, h⟩ a y' (w.1 i) w.2) (fun w => I w.2)
    (fun i w w' => (∀ j, j ≠ i → w'.1 j = w.1 j) ∧ (∀ h : i ∈ S, Le ⟨i, h⟩ w.2 w'.2) ∧ (i ∉ S → w'.2 = w.2))
    (fun i w hI hP => ?_) (fun i j w w' ne fr p h => ?_) (fun i j w w' a y ne fr p h => ?_) hI fun i h => hP ⟨i, h⟩)
    fun r a e => ⟨fun i => e.1 i i.2, e.2⟩)
  · by_cases h : i ∈ S
    · simp only [stepBy, if_pos h, dif_pos h]
      exact Cpl.map_left ((one ⟨i, h⟩ _ _ hI (hP h)).imp fun r a e =>
        ⟨fun _ => ⟨_, rfl, by simpa using e.1⟩, e.2.1, fun j ne => update_of_ne ne .., fun _ => e.2.2, fun f => (f h).elim⟩)
    · simp only [stepBy, if_neg h, dif_neg h]
      exact Coupled.pure ⟨fun f => (h f).elim, hI, fun _ _ => rfl, fun f => (h f).elim, fun _ => rfl⟩
  · rw [fr.1 j ne.symm]
    by_cases hi : i ∈ S
    · exact (keep ⟨i, hi⟩ ⟨j, h⟩ _ _ _ (fun e => ne (congrArg Subtype.val e)) (fr.2.1 hi)).1 (p h)
    · rw [fr.2.2 hi]; exact p h
  · obtain ⟨y', e, p⟩ := p h
    refine ⟨y', e, ?_⟩
    rw [fr.1 j ne.symm]
    by_cases hi : i ∈ S
    · exact (keep ⟨i, hi⟩ ⟨j, h⟩ _ _ _ (fun e => ne (congrArg Subtype.val e)) (fr.2.1 hi)).2 _ _ p
    · rw [fr.2.2 hi]; exact p
/-- A round that leaves the shared state as it is. -/
theorem stepBy_still {t : Fin n → St → Z → PMF ((Out × St) × Z)} {S : Finset (Fin n)} {Post : S → Out → St → Prop} {w : (Fin n → St) × Z}
    (one : ∀ i : S, Cpl (fun r _ => Post i r.1.1 r.1.2 ∧ r.2 = w.2) (t i (w.1 i) w.2) (.pure ())) :
    Cpl (fun r _ => (∀ i : S, ∃ y, r.1 i = some y ∧ Post i y (r.2.1 i)) ∧ r.2.2 = w.2) (each n (stepBy t S) w) (.pure ()) := by
  have := stepBy_cpl (t := t) (S := S) (fun _ => .pure ()) (fun i s _ => s = w.1 i) (fun i _ y s _ => Post i y s) (· = w.2) (fun _ _ _ => True)
    (fun i s z a b => by subst a b; exact (one i).imp fun _ _ h => ⟨h.1, h.2, trivial⟩) (fun _ _ _ _ _ _ _ => ⟨id, fun _ _ => id⟩) rfl fun _ => rfl
  exact (this.trans (Coupled.of_forall (Rel := fun _ _ => True) (p' := .pure ()) _ fun _ _ _ => trivial)).imp fun r _ ⟨_, h, _⟩ => h
end Loops

/-! ## Hosts -/
abbrev Low (Γ : Setting) (Z : Type) := (y : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) → Z → PMF (Two (Hashes₂ Γ) Ask₂.Ans y × Z)
/-- The host answers the calls of oracles from the table. -/
class Tabled {Z : Type} (g : outParam (Table₂ Γ)) (L : Low Γ Z) : Prop where
  hash : ∀ y z, L (.inl y) z = .pure (g y, z)
variable {Z : Type} (g : Table₂ Γ) (bad : Party Γ.ρ → Prop) (δ : Party Γ.ρ → Score) (step : Steps Γ)
/-- The answers to the calls of member `i`, which adds `δ i` to its share of each coin. -/
def low (i : Party Γ.ρ) : Low Γ (Ideal Γ)
  | .inl y, z => .pure (g y, z)
  | .inr (.take id S B), z => (ideal₂ bad (some i) (.take id S B) z).map fun r => (r.1.map fun u n => u n + (δ i, 0), r.2)
  | .inr x, z => ideal₂ bad (some i) x z
instance (i) : Tabled g (low g bad δ i) := ⟨fun _ _ => rfl⟩
def adds : Codes (pooled step) := fun i x u s => adding (δ i) ((pooled step).step i 0 x u s)
def move (L : Party Γ.ρ → Low Γ Z) (step : Steps Γ) (x : Command (types Γ) ⊕ In₂ Γ) (i : Party Γ.ρ) (s : State₂ Γ) (z : Z) :
    PMF ((Said₂ Γ × State₂ Γ) × Z) := lawWith (L i) (step i 0 x s) z
theorem adding_zero (p : Calls₂ Γ α) : adding 0 p = p := by
  refine .trans (congrArg (Prog.via · p) (funext ?_)) (via_self p)
  rintro (y | y)
  · rfl
  · cases y with
    | take => exact (congrArg (· <$> ask₂ _) (funext fun o => by cases o <;> simp [← Prod.zero_eq_mk])).trans (id_map _)
    | _ => rfl
theorem direct_round (S x w) : direct g bad (adds δ step) S (.round x) w = each _ (stepBy (move (low g bad δ) step x) S) w := by
  refine congrArg (fun m : _ → StateT _ PMF _ => each _ m w) (funext₂ fun i w => ?_)
  unfold turnAt stepBy
  split_ifs
  · have : (fun y z => lawWith (desk (𝒮 := pooled step) g bad i) (match y with
        | .inr (.take id S B) => (·.map fun u n => u n + (δ i, 0)) <$> ask₂ (.take id S B)
        | y => call y) z) = low g bad δ i := funext₂ fun y z => by
      rcases y with y | y
      · exact lawWith_call ..
      · cases y <;> simp only [ask₂, lawWith_map, lawWith_call, low] <;> first | exact PMF.bind_pure _ | exact congrArg _ (PMF.bind_pure _)
    simp only [turn, adds, adding, move, lawWith_via, lawWith_map, ← this]
    exact (congrArg _ (PMF.pure_bind ..)).trans (PMF.map_comp ..)
  · rfl
/-- The answers to the calls of the check. -/
def mid (L : Low Γ Z) (i : Party Γ.ρ) (pair : Party Γ.ρ → B32) (sent : Party Γ.ρ → Option Four) : Host Γ (Rounds Γ × Z) :=
  under L (adapt i pair sent)
theorem law_inner (L : Low Γ Z) (i sent x s z) : lawWith L (inner i 0 sent x s) z =
    (Run.step (mid L i s.1.2.2.pair sent) i x s.1 (s.2, z)).map fun r => ((r.1, r.2.1, r.2.2.1), r.2.2.2) := by
  rw [inner, lawWith_map, lawWith_serve', ← step_eq, PMF.map_comp, PMF.map_comp]; rfl

variable {g bad δ} {i : Party Γ.ρ} {pair : Party Γ.ρ → B32} {sent : Party Γ.ρ → Option Four} {R : Rounds Γ} {z : Z} {id : B32} {p : Round Γ}
section Host
variable {L : Low Γ Z}
theorem low_ask (x : Ask₂ Γ) : lawWith (α := no_index _) L (ask₂ x) z = L (.inr x) z := lawWith_call ..
theorem low_members [Zero β] (S : Finset (Party Γ.ρ)) (f : Party Γ.ρ → Calls₂ Γ β) (v : Party Γ.ρ → β)
    (e : ∀ j, lawWith L (f j) z = .pure (v j, z)) :
    lawWith L (forMembers S 0 f) z = .pure (fun j => if j ∈ S then v j else 0, z) := (reads_still _ _).members fun j _ => e j
theorem mid_tag (hp : R id = some p) : mid L i pair sent (.inr (.tag id)) (R, z) = .pure (if p.step = 7 then some p.seed else none, R, z) := by
  simp only [mid, under, adapt, Ask.pool, hp, lawWith_pure, PMF.pure_map]
theorem mid_share (hp : R id = some p) (n) : mid L i pair sent (.inr (.share id n)) (R, z) = .pure (some (p.coins n).1, R, z) := by
  simp only [mid, under, adapt, Ask.pool, hp, lawWith_pure, PMF.pure_map]
variable [Tabled g L]
theorem low_ora (x : Ora₂ Γ) : lawWith (α := no_index _) L (ora₂ x) z = .pure (g.G x, z) := (lawWith_call ..).trans (Tabled.hash ..)
theorem mid_hash (u) : Hashing g.low (mid L i pair sent) u := by
  rintro (y | y) <;> simp only [mid, under, adapt, lawWith_map, lawWith_call, Tabled.hash, PMF.pure_map] <;> rfl
section Calls
variable (hp : R id = some p)
include hp
theorem mid_twist (n) : mid L i pair sent (.inr (.twist id n)) (R, z) = .pure (some fun _ => g.G (.tossOut p.seed i n), R, z) := by
  simp only [mid, under, adapt, Ask.pool, hp, lawWith_map, low_ora, PMF.pure_map]
theorem mid_prove (n ct c o r) : mid L i pair sent (.inr (.prove id n ct c o r)) (R, z) = (L (.inr
    (.prove (id, i, p.own.1) ⟨n, ct, c, g.G (.tossOut p.seed i n), p.lam, o, (p.coins n).link p.lam, p.order.row⟩ r)) z).map fun y => (y.1, R, y.2) := by
  simp only [mid, under, adapt, Ask.pool, hp]
  rw [lawWith_seq, low_ora, PMF.pure_bind, lawWith_map, low_ask, PMF.map_comp]; rfl
theorem mid_check (n l ct c o) {ℓ} (h : sent l = some ℓ) : mid L i pair sent (.inr (.check id (n, l, ct, c, o))) (R, z) = (L (.inr
    (.verify (id, l, (p.lines l).1) ⟨n, ct, c, g.G (.tossOut p.seed l n), p.lam, o, ℓ, p.order.row⟩)) z).map fun y => (y.1, R, y.2) := by
  simp only [mid, under, adapt, Ask.pool, hp, h, Option.elim_some]
  rw [lawWith_seq, low_ora, PMF.pure_bind, lawWith_map, low_ask, PMF.map_comp]; rfl
theorem mid_enter (e) : mid L i pair sent (.inr (.enter id e)) (R, z) =
    (L (.inr (.commit id fun n => (e n).map (·, (p.coins n).1, (p.coins n).2.1))) z).bind fun r => (Common.unif B32).bind fun s =>
      (Common.unif B32).map fun s' => ((), update R id (some
        { p with step := 1, own := (r.1, g.G (.tossCommit id i s), g.G (.checkCommit id i s')), secret := s, checkSecret := s' }), r.2) := by
  simp only [mid, under, adapt, Ask.pool, hp]
  rw [lawWith_seq, low_ask]
  simp only [PMF.map_bind, lawWith_sample_seq]
  simp only [lawWith_seq, low_ora, PMF.pure_bind, lawWith_pure, PMF.pure_map]
  rfl
end Calls
/-- The share `u` of member `i` with its pads. -/
def padded (g : Table₂ Γ) (id : B32) (S : Finset (Party Γ.ρ)) (size : ℕ) (pair : Party Γ.ρ → B32) (i : Party Γ.ρ) (u : ℕ → Coin) (n : ℕ) : Coin :=
  if n < size then u n + signed S i fun l => g.G (.pads (pair l) id (min i l) (max i l) n) else 0
theorem signed_congr {G : Type} [AddCommGroup G] (S : Finset (Party Γ.ρ)) (r : Party Γ.ρ → G) :
    signed S i (fun l => if l ∈ S.erase i then r l else 0) = signed S i r := sum_congr rfl fun l hl => by simp only [if_pos hl]
theorem mid_join {S B} {U : PMF γ} {u : γ → ℕ → Coin} {z' : γ → Z} (take : L (.inr (.take id S B)) z = U.map fun a => (some (u a), z' a)) :
    mid L i pair sent (.inr (.join id S B)) (R, z) = U.map fun a =>
      (true, update R id (some { set := S, order := B, coins := padded g id S B.size pair i (u a) }), z' a) := by
  simp only [mid, under, adapt]
  rw [lawWith_seq, low_ask, take, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun u => ?_)
  dsimp only [Function.comp]
  rw [lawWith_seq, (reads_still _ _).each fun n => low_members _ _ (fun l => g.G (.pads (pair l) id (min i l) (max i l) n)) fun _ => low_ora _]
  simp only [PMF.pure_bind, lawWith_pure, PMF.pure_map, signed_congr, dite_eq_ite]
  rfl
end Host
/-- The share of member `i`, with its shift and its pads. -/
def coinOf (g : Table₂ Γ) (δ : Party Γ.ρ → Score) (id : B32) (S : Finset (Party Γ.ρ)) (size : ℕ) (pair : Party Γ.ρ → B32) (i : Party Γ.ρ)
    (u : ℕ → Party Γ.ρ → Coin) : ℕ → Coin := padded g id S size pair i fun n => u n i + (δ i, 0)
theorem ideal_take {z : Ideal Γ} {c : Coins Γ} (hc : z.coins id = some c) (hi : i ∈ c.set) (new : i ∉ c.taken) :
    ideal₂ bad (some i) (.take id c.set c.order) z = (c.shares.elim c.deal pure).map fun u =>
      (some (u · i), { z with coins := update z.coins id (some { c with taken := insert i c.taken, shares := some u }) }) := by
  simp only [ideal₂, hc, hi, new, not_false_eq_true, and_self, if_true]
  rfl

/-! ## The steps of the pool -/
/-- The steps are those of the scheme and `zero` holds, or they skip the check of the MACs. -/
def Trusts (step : Steps Γ) (zero : Prop) : Prop := step = step₂ ∧ zero ∨ step = trusting
variable {step} {zero : Prop} (hs : Trusts step zero) {s : State₂ Γ} {L : Party Γ.ρ → Low Γ Z}
theorem Trusts.other (hs : Trusts step zero) {x} (hx : ∀ id o, x ≠ .inr (.pool7 id o)) : step i 0 x s = step₂ i 0 x s := by
  rcases hs with ⟨rfl, -⟩ | rfl
  · rfl
  · rcases x with _ | x
    · exact bind_pure _
    · cases x <;> first | exact bind_pure _ | exact (hx _ _ rfl).elim
/-- The key hash. -/
def trOf (g : Table₂ Γ) (k : Public) : Bytes := take 64 (g.low.H k.pk.encode)
/-- What a step of the pool leaves. -/
def after (id : B32) (s : State₂ Γ) (r : Option (Said₂ Γ × Round Γ)) : Said₂ Γ × State₂ Γ :=
  r.elim (.inner .refused, s) fun r => (r.1, s.1, update s.2 id (some r.2))
theorem law_pool [Tabled g (L i)] (hp : s.2 id = some p) (x : In₂ Γ) : lawWith (L i) ((s.2 id).elim (pure (.inner .refused, s)) fun p => do
      let tr ← take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
      after id s <$> p.next tr s.1.2.2.pair i x) z =
    (lawWith (L i) (p.next (trOf g s.1.1) s.1.2.2.pair i x) z).map fun r => (after id s r.1, r.2) := by
  rw [hp, Option.elim_some, lawWith_seq, lawWith_map, lawWith_call, Tabled.hash (L := L i), PMF.pure_map, PMF.pure_bind, lawWith_map]
  simp only [trOf, Table.H, Table₂.low]
theorem step_unready {Z : Type} {A : Host Γ Z} {s : State Γ} {z p} (e : s.2.1.pools id = some p) (h : A (.inr (.tag id)) z = .pure (none, z)) :
    Run.step A i (.inr (.ready id)) s z = .pure (.refused, s, z) := by
  simp only [Run.step, control, e]
  rw [lawWith_seq, op_ask (β := Unit) rfl, call_ask, h, PMF.pure_map, PMF.pure_bind, lawWith_pure, PMF.pure_map]
  simp
/-- Steps 2 to 6 of the pool `id`. -/
def Middle (id : B32) : In₂ Γ → Prop
  | .pool2 j _ | .pool3 j _ | .pool4 j _ | .pool5 j _ | .pool6 j _ => j = id
  | _ => False
include hs
theorem move_middle [Tabled g (L i)] {x} (hx : Middle id x) (hp : s.2 id = some p) : move L step (.inr x) i s z =
    (lawWith (L i) (p.next (trOf g s.1.1) s.1.2.2.pair i x) z).map fun r => (after id s r.1, r.2) := by
  rw [move, hs.other fun _ _ e => by cases e; exact hx, ← law_pool hp]
  cases x <;> cases hx <;> simp only [step₂, outer, via_via, via_call, via_self] <;> rfl
theorem move_inner {x x'} {F : Said Γ × State₂ Γ → Said₂ Γ} (hx : ∀ id o, x ≠ .inr (.pool7 id o))
    (e : step₂ i 0 x s = (fun r => (F r, r.2)) <$> inner i 0 sent x' s) : move L step x i s z =
    (Run.step (mid (L i) i s.1.2.2.pair sent) i x' s.1 (s.2, z)).map fun r => ((F (r.1, r.2.1, r.2.2.1), r.2.1, r.2.2.1), r.2.2.2) := by
  rw [move, hs.other hx, e, lawWith_map, law_inner, PMF.map_comp]; rfl
theorem move_sign {r : Threshold.Request (types Γ)} (h : r.share = holding s.1.1) : move L step (.inl (.sign r)) i s z =
    .pure ((.inner .done, (s.1.1, { s.1.2.1 with approved := update s.1.2.1.approved 0 (some r.msg) }, s.1.2.2), s.2), z) := by
  rw [move_inner hs (F := fun r => .inner r.1) (fun _ _ e => by cases e) (by simp only [step₂, outer, via_map, via_call]; rfl), step_sign h, PMF.pure_map]
theorem move_seven [Tabled g (L i)] {o q S B} (hp : s.2 id = some p) (held : s.1.2.1.pools id = some { set := S, order := B })
    (next : lawWith (L i) (p.next (trOf g s.1.1) s.1.2.2.pair i (.pool7 id o)) z = .pure (some (.inner .done, q), z))
    (ok : zero → q.step = 7) (ok' : q.step = 7 ∨ q.step = 8) : move L step (.inr (.pool7 id o)) i s z = .pure ((.inner .done,
      (s.1.1, { s.1.2.1 with pools := update s.1.2.1.pools id (some { set := S, order := B, tag := some q.seed }) }, s.1.2.2),
      update s.2 id (some { q with step := 7 })), z) := by
  have ready (q : Round Γ) (R : Rounds Γ) (h : q.step = 7) :
      lawWith (L i) (inner i 0 (fun _ => none) (.inr (.ready id)) (s.1, update R id (some q))) z = .pure ((.done, (s.1.1,
        { s.1.2.1 with pools := update s.1.2.1.pools id (some { set := S, order := B, tag := some q.seed }) }, s.1.2.2), update R id (some q)), z) := by
    rw [law_inner, step_ready held rfl ((mid_tag (update_self ..)).trans (by rw [if_pos h])), PMF.pure_map]
  have first : lawWith (L i) (step₂ i 0 (.inr (.pool7 id o)) s) z = (lawWith (L i)
      (inner i 0 (fun _ => none) (.inr (.ready id)) (s.1, update s.2 id (some q))) z).map fun r => ((.inner r.1.1, r.1.2), r.2) := by
    simp only [step₂, outer, via_bind, via_via, via_call, via_self, via_map]
    rw [lawWith_seq]
    erw [law_pool hp, next, PMF.pure_map, PMF.pure_bind, lawWith_map]
    rfl
  have same (h : q.step = 7) : { q with step := 7 } = q := by rw [← h]
  rcases hs with ⟨rfl, hz⟩ | rfl
  · rw [move, first, ready q _ (ok hz), PMF.pure_map, same (ok hz)]
  rw [move, trusting, lawWith_seq, first]
  rcases ok' with h | h
  · simp only [ready q _ h, PMF.pure_map, PMF.pure_bind, update_self, same h]
    rw [if_neg (by omega)]; rfl
  · rw [law_inner, step_unready held ((mid_tag (update_self ..)).trans (by rw [if_neg (by omega)]))]
    simp only [PMF.pure_map, PMF.pure_bind, update_self, if_pos h]
    rw [lawWith_seq, ready _ _ rfl, PMF.pure_bind, update_idem]; rfl

end Glaze.Game.Run
