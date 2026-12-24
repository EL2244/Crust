import Ml87.Glaze.Centred.Game.Proof.Honest.PoolRounds
import Ml87.Glaze.Centred.Game.Proof.Honest.PoolDesk
import Ml87.Glaze.Centred.Game.Proof.Honest.PoolOracles
-- A copy of `Glaze.Centred.Game.Proof.Honest.PoolRun` at the constants of ML-DSA-87.
/-! # The honest run with the pool has the distribution of the plain experiment -/
noncomputable section
namespace Glaze.Game.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Subgaussian Function Classical JointTest
open Finset hiding image pi
variable {Γ : Setting} {α β γ : Type} {g : Table₂ Γ} {bad : Party Γ.ρ → Prop} {δ : Party Γ.ρ → Score} {step : Steps Γ} {zero : Prop}
  (hs : Trusts step zero) {J : Job Γ} {P : Plan Γ} {W : Whole (pooled step)} {z : Ideal Γ}

/-- The member holds the values of the plan and the pool `p`, which is not yet ready. -/
def Has (J : Job Γ) (P : Plan Γ) (i : Party Γ.ρ) (p : Round Γ) (s : State₂ Γ) : Prop :=
  Holds J P i s.1 ∧ s.1.2.1.pools J.id = some { set := J.S, order := J.B } ∧ s.2 J.id = some p
variable (g J) in
/-- A host for the coordinator whose rounds are steps of the members, each on its own host with the state `z i`. -/
structure Hall {σ : Type} (H : (x : Act (pooled step)) → σ → PMF (x.Ans × σ)) (Z : Type) where
  st : σ → Party Γ.ρ → State₂ Γ
  I : σ → Prop
  L : σ → Command (types Γ) ⊕ In₂ Γ → Party Γ.ρ → Low Γ Z
  z : Party Γ.ρ → Z
  tabled : ∀ s x i, Tabled g (L s x i)
  still : ∀ x s (Post : Party Γ.ρ → Said₂ Γ → State₂ Γ → Prop), (∀ id S B, x ≠ .inr (.pool1 id S B)) → I s →
    (∀ i ∈ J.S, Cpl (fun r _ => Post i r.1.1 r.1.2 ∧ r.2 = z i) (move (L s x) step x i (st s i) (z i)) (.pure ())) →
    Cpl (fun r _ => I r.2 ∧ ∀ i ∈ J.S, ∃ y, r.1 i = some y ∧ Post i y (st r.2 i)) (H (.round x) s) (.pure ())
attribute [instance] Hall.tabled
/-- The direct run over the board. -/
def hall (z : Ideal Γ) : Hall g J (direct g bad (adds δ step) J.S) (Ideal Γ) where
  st W := W.1
  I W := W.2 = z
  L _ _ := low g bad δ
  z _ := z
  tabled _ _ _ := inferInstance
  still x W Post _ e one := by
    subst e
    exact (direct_round g bad δ step J.S x W ▸ stepBy_still (Post := fun i => Post i) fun i => one i i.2).imp
      fun _ _ h => ⟨h.2, fun i hi => h.1 ⟨i, hi⟩⟩
variable {σ Z : Type} {H : (x : Act (pooled step)) → σ → PMF (x.Ans × σ)} (D : Hall g J H Z) {s : σ}
section Rounds
variable [Zero α] {read : Said₂ Γ → Option α} {f : (Party Γ.ρ → α) → Lead (pooled step) β} {q : PMF γ} {Rel : Option β × σ → γ → Prop}
  (hI : D.I s)
include hI
/-- A round that leaves the resources as they are, and in which each reply is read. -/
theorem lead_still {x} (hx : ∀ id S B, x ≠ .inr (.pool1 id S B)) {Post : Party Γ.ρ → α → State₂ Γ → Prop} (one : ∀ i ∈ J.S, Cpl
      (fun r _ => (∃ v, read r.1.1 = some v ∧ Post i v r.1.2) ∧ r.2 = D.z i) (move (D.L s x) step x i (D.st s i) (D.z i)) (.pure ()))
    (rest : ∀ v s, D.I s → (∀ i ∈ J.S, Post i (v i) (D.st s i)) → Cpl Rel (lawWith H (f v).run s) q) :
    Cpl Rel (lawWith H (J.round x read >>= f).run s) q := by
  refine round_skip (D.still x s (fun i y s => ∃ v, read y = some v ∧ Post i v s) hx hI one) (fun r s i h no => ?_) fun r s v h yes => ?_
  · obtain ⟨y, e, v, e', -⟩ := h.2 i i.2
    rw [show r i = _ from e, Option.bind_some, e'] at no; cases no
  · refine rest v s h.1 fun i hi => ?_
    obtain ⟨y, e, v', e', h⟩ := h.2 i hi
    have := yes ⟨i, hi⟩
    rw [show r _ = _ from e, Option.bind_some, e'] at this
    exact Option.some.inj this ▸ h
include hs
/-- One of the steps 2 to 6, where each member draws `a`. -/
theorem lead_middle {x} (hx : Middle J.id x) {A : Type} [Nonempty A] {l : PMF A} {p : Party Γ.ρ → Round Γ} {p' : Party Γ.ρ → A → Round Γ}
    {y : Party Γ.ρ → A → Said₂ Γ} {val : Party Γ.ρ → A → α} (hW : ∀ i ∈ J.S, Has J P i (p i) (D.st s i))
    (next : ∀ i ∈ J.S, lawWith (D.L s (.inr x) i) ((p i).next (trOf g P.k) (pairOf P.K i) i x) (D.z i) = l.map fun a => (some (y i a, p' i a), D.z i))
    (reads : ∀ i a, read (y i a) = some (val i a))
    (rest : ∀ v s (a : Party Γ.ρ → A), D.I s → (∀ i ∈ J.S, v i = val i (a i)) → (∀ i ∈ J.S, Has J P i (p' i (a i)) (D.st s i)) →
      Cpl Rel (lawWith H (f v).run s) q) : Cpl Rel (lawWith H (J.round (.inr x) read >>= f).run s) q := by
  refine lead_still D hI (fun _ _ _ e => by cases e; exact hx) (Post := fun i v s => ∃ a, v = val i a ∧ Has J P i (p' i a) s)
    (fun i hi => ?_) fun v s hI h => ?_
  · obtain ⟨held, pool, has⟩ := hW i hi
    rw [move_middle hs hx has, held.pub, held.pair]
    erw [next i hi, PMF.map_comp]
    exact Cpl.map_left (Coupled.of_forall _ fun _ _ a => ⟨⟨_, reads i a, a, rfl, held, pool, update_self ..⟩, rfl⟩)
  · choose! a h h' using h
    exact rest v s a hI h h'
theorem lead_sure {x} (hx : Middle J.id x) {p p' : Party Γ.ρ → Round Γ} {y : Party Γ.ρ → Said₂ Γ} {val : Party Γ.ρ → α}
    (hW : ∀ i ∈ J.S, Has J P i (p i) (D.st s i))
    (next : ∀ i ∈ J.S, lawWith (D.L s (.inr x) i) ((p i).next (trOf g P.k) (pairOf P.K i) i x) (D.z i) = .pure (some (y i, p' i), D.z i))
    (reads : ∀ i, read (y i) = some (val i))
    (rest : ∀ v s, D.I s → (∀ i ∈ J.S, v i = val i) → (∀ i ∈ J.S, Has J P i (p' i) (D.st s i)) → Cpl Rel (lawWith H (f v).run s) q) :
    Cpl Rel (lawWith H (J.round (.inr x) read >>= f).run s) q :=
  lead_middle hs D hI hx (l := .pure ()) (p' := fun i _ => p' i) (y := fun i _ => y i) (val := fun i _ => val i) hW
    (fun i hi => by rw [next i hi, PMF.pure_map]) (fun i _ => reads i) fun v s _ => rest v s
end Rounds

variable {k : Public} {d : Deal Γ.ρ} {K : Party Γ.ρ → Party Γ.ρ → B32} {last : Party Γ.ρ}
/-- The state of a member that approved the message. -/
structure Start (J : Job Γ) (k : Public) (d : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) (i : Party Γ.ρ) (s : State₂ Γ) : Prop where
  pub : s.1.1 = k
  approved : s.1.2.1.approved 0 = some J.M
  key : s.1.2.2.key = d.heldBy i
  pair : s.1.2.2.pair = pairOf K i
/-- What the first step leaves at a member with the draws `a`. -/
def Entered (g : Table₂ Γ) (J : Job Γ) (k : Public) (d : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) (coins : ℕ → Coin) (i : Party Γ.ρ)
    (a : Draw J) (y : Said₂ Γ) (s : State₂ Γ) (bound : Prop) : Prop :=
  if ∀ n, (a.1 n).1.Fits then y = .line (first g J coins i a).own ∧ Start J k d K i s ∧ (∀ n, s.1.2.2.listed (J.id, n) = numbered a.1 n) ∧
    s.1.2.1.pools J.id = some { set := J.S, order := J.B } ∧ s.2 J.id = some (first g J coins i a) ∧ bound
  else y = .inner .refused
theorem Start.entered {i s} (h : Start J k d K i s) (coins a) {bound : Prop} (b : (∀ n, (a.1 n).1.Fits) → bound) :
    Entered g J k d K coins i a (seated g J coins i s a).1 (seated g J coins i s a).2 bound := by
  unfold seated Entered
  split_ifs with fits
  exacts [⟨rfl, ⟨h.pub, h.approved, h.key, h.pair⟩, fun n => if_pos rfl, update_self .., update_self .., b fits⟩, rfl]
instance : Nonempty (Draw J) := ⟨fun _ => (⟨0, 0, 0, 0⟩, 0), 0, 0, 0⟩
/-- The shares for the values `x`. -/
def sharesOf (J : Job Γ) (last : Party Γ.ρ) (x : Fin J.B.size → Coin) (n : ℕ) : Party Γ.ρ → Coin :=
  if h : n < J.B.size then update 0 last (x ⟨n, h⟩ - ∑ _l ∈ J.S, 0) else 0
include hs
/-- The first round: the coins are dealt, and then each member draws. -/
theorem round_one (hl : last ∈ J.S) (ls : Γ.Δ.listed J.S J.B.row) {st} (hW : ∀ i ∈ J.S, Start J k d K i (st i) ∧ (st i).1.2.1.pools J.id = none)
    (hc : z.coins J.id = some ⟨J.S, J.B, last, 0, ∅, none⟩) (free : ∀ r, z.bound r = none) :
    Cpl (fun r a => (∀ n, Sound (a.1 n)) ∧ ∀ i : J.S, ∃ y, r.1 i = some y ∧
        let coins := coinOf g δ J.id J.S J.B.size (pairOf K i) i (sharesOf J last a.1)
        Entered g J k d K coins i (a.2 i) y (r.2.1 i) (r.2.2.bound (J.id, i, (a.2 i).2.1) = some (some (some i.1, leaves coins (a.2 i).1))))
      (direct g bad (adds δ step) J.S (.round (.inr (.pool1 J.id J.S J.B))) (st, z))
      ((each _ fun _ => (Γ.row J.B.row).values).bind fun x => (pi fun i : J.S => draws J d i).map (x, ·)) := by
  rw [direct_round, each_early (stepBy _ J.S) (each _ fun _ => (Γ.row J.B.row).values)
    (fun x => (st, { z with coins := update z.coins J.id (some ⟨J.S, J.B, last, 0, ∅, some (sharesOf J last x)⟩) })) _ none (· ∈ J.S) ⟨last, hl⟩
    (fun i hi => ?_) fun i hi _ => if_neg hi]
  · refine Cpl.draw _ fun x hx => Cpl.map_right (Cpl.imp (stepBy_cpl (S := J.S) (Z := Ideal Γ) _
      (fun i s z => Start J k d K i s ∧ s.1.2.1.pools J.id = none ∧ (∀ r, z.bound (J.id, i, r) = none) ∧
        ∃ tk, z.coins J.id = some ⟨J.S, J.B, last, 0, tk, some (sharesOf J last x)⟩ ∧ i.1 ∉ tk)
      (fun i a y s z => let coins := coinOf g δ J.id J.S J.B.size (pairOf K i) i (sharesOf J last x)
        Entered g J k d K coins i a y s (z.bound (J.id, i, a.2.1) = some (some (some i.1, leaves coins a.1)))) (fun _ => True)
      (fun i z z' => (∀ j r, j ≠ i.1 → z'.bound (J.id, j, r) = z.bound (J.id, j, r)) ∧
        ∀ tk u, z.coins J.id = some ⟨J.S, J.B, last, 0, tk, u⟩ → z'.coins J.id = some ⟨J.S, J.B, last, 0, insert i.1 tk, u⟩)
      ?_ ?_ trivial fun i => ⟨(hW i i.2).1, (hW i i.2).2, fun _ => free _, ∅, by simp, notMem_empty _⟩)
      fun r a e => ⟨sound_values hx, e.1⟩)
    · rintro i s z - ⟨h, new, free, tk, hc, hi⟩
      rw [move_one hs hc i.2 ls hi new h.key, h.pair]
      refine (PMF.pure_bind ..).symm ▸ Cpl.graph _ _ fun a _ => ?_
      have coins (tk' u) (e : z.coins J.id = some ⟨J.S, J.B, last, 0, tk', u⟩) : update z.coins J.id
          (some ⟨J.S, J.B, last, 0, insert i.1 tk, some (sharesOf J last x)⟩) J.id = some ⟨J.S, J.B, last, 0, insert i.1 tk', u⟩ := by
        cases hc.symm.trans e; exact update_self ..
      refine ⟨h.entered _ _ fun fits => by simp [fits, free], trivial, ?_⟩
      dsimp only
      split_ifs
      exacts [⟨fun j r ne => update_of_ne (fun e => ne (congrArg (·.2.1) e)) .., coins⟩, ⟨fun _ _ _ => rfl, coins⟩]
    · rintro i j s z z' ne ⟨bound, coins⟩
      have ne : j.1 ≠ i.1 := fun e => ne (Subtype.ext e.symm)
      refine ⟨fun ⟨h, new, free, tk, hc, hi⟩ => ⟨h, new, fun r => (bound _ r ne).trans (free r), _, coins _ _ hc, by simp [ne, hi]⟩,
        fun a y h => ?_⟩
      dsimp only
      rwa [bound _ _ ne]
  · simp only [stepBy, if_pos hi]
    rw [move_one hs hc hi ls (notMem_empty _) (hW i hi).2 (hW i hi).1.key, ← PMF.map_bind]
    refine congrArg _ ((PMF.bind_bind ..).trans (congrArg _ (funext fun x => ?_)))
    rw [move_one hs (update_self ..) hi ls (notMem_empty _) (hW i hi).2 (hW i hi).1.key]
    simp only [update_idem]
    rfl
omit hs
theorem sum_sharesOf (hl : last ∈ J.S) (x) (n : Fin J.B.size) : ∑ i ∈ J.S, sharesOf J last x n i = x n := by
  simp [sharesOf, sum_update_of_mem hl]
/-- The blocks, and the part of the coordinator after the first step of the pool. -/
def isDone : Said₂ Γ → Option Unit | .inner .done => some () | _ => none
def lineOf : Said₂ Γ → Option Line | .line x => some x | _ => none
def Job.blocks₂ (J : Job Γ) (pub : Public × Pair) : Prog (Act (pooled step)) Act.Ans (Option Sig) :=
  Prod.fst <$> ((List.range J.B.blocks).firstM (J.block pub)).run.serve boarded fun _ => none
def Job.lined (J : Job Γ) (pub : Public × Pair) (lines : Party Γ.ρ → Line) : Lead (pooled step) Sig := do
  let secret : Said₂ Γ → Option B32 := fun | .secret s => some s | _ => none
  let secrets ← J.round (.inr (.pool2 J.id lines)) secret
  let shares ← J.round (.inr (.pool3 J.id secrets)) fun | .links l => some fun n => l.getD n 0 | _ => none
  let checks ← J.round (.inr (.pool4 J.id (∑ i ∈ J.S, shares i))) secret
  let commits ← J.round (.inr (.pool5 J.id checks)) fun | .commit d => some d | _ => none
  let openings ← J.round (.inr (.pool6 J.id commits)) fun | .opening x salt => some (x, salt) | _ => none
  let _ ← J.round (.inr (.pool7 J.id openings)) isDone
  .mk (Job.blocks₂ J pub)
theorem lead₂_eq (pub) : J.lead₂ (step := step) pub last = J.round (.inl (.sign ⟨holding pub.1, J.S, J.M, ()⟩)) isDone >>= fun _ =>
    act (𝒮 := pooled step) (.net (.make J.id J.S J.B last 0)) >>= fun _ => J.round (.inr (.pool1 J.id J.S J.B)) lineOf >>= Job.lined J pub := by
  unfold Job.lead₂ Job.lined
  dsimp only
  congr!
  rename_i y
  cases y <;> rfl
variable (g J k d K) in
/-- The plan for the shares `coins` and the draws `a`. -/
def planAt (coins : Party Γ.ρ → ℕ → Coin) (a : J.S → Draw J) : Plan Γ :=
  planOf J k d K (seedAt J k g a) (fun i => (a i).1) (fun n i => g.G (.tossOut (seedAt J k g a) i n))
    (fun i => g.G (.tossOut (seedAt J k g a) i 0)) fun n i => (coins i n).1
theorem planAt_entry {coins a} (i : J.S) {n} (hn : n < J.B.size) : numbered (a i).1 n = some ((planAt g J k d K coins a).e i n) := by
  simp only [planAt, planOf, dif_pos i.2, numbered, dif_pos hn, Option.getD_some]
/-- **Steps 2 to 7 of the pool**, after a first round with the replies `r`. -/
theorem lead_lined (hs : Trusts step (∑ i ∈ J.S, δ i = 0)) {E : ℤ} (hD : ∑ i ∈ J.S, δ i = E) {pub} {Rel : Option Sig × σ → Option Sig → Prop}
    {x} {a : J.S → Draw J} {r : Party Γ.ρ → Option (Said₂ Γ)} {bound : J.S → Prop} {lines} {coins : Party Γ.ρ → ℕ → Coin}
    (hc : coins = fun i => coinOf g δ J.id J.S J.B.size (pairOf K i) i (sharesOf J last x)) (hl : last ∈ J.S) (hI : D.I s)
    (sound : ∀ n, Sound (x n)) (h : ∀ i : J.S, ∃ y, r i = some y ∧ Entered g J k d K (coins i) i (a i) y (D.st s i) (bound i))
    (said : ∀ i : J.S, (r i).bind lineOf = some (lines i))
    (accept : (∀ i, bound i) → ∀ s x i, ∀ l : J.S, D.L s x i (.inr (.accept (J.id, l, (a l).2.1))) (D.z i) = .pure ((), D.z i))
    (blocks : (∀ i, bound i) → ∀ s p, let P := planAt g J k d K coins a; D.I s → Ready g J P p →
      (∀ i : J.S, At J P i 0 .fresh (D.st s i).1 ∧ (D.st s i).2 J.id = some (p i) ∧ (p i).own.1 = (a i).2.1 ∧ (p i).coins = coins i) →
      Cpl Rel (lawWith H (Job.blocks₂ J pub) s) (blocksLaw g.low J P (List.range J.B.blocks))) :
    Cpl Rel (lawWith H (Job.lined J pub lines).run s) (afterDraws J k d g E x a) := by
  obtain ⟨a, rfl⟩ : ∃ a' : Party Γ.ρ → Draw J, a = fun i : J.S => a' i :=
    ⟨fun i => if h : i ∈ J.S then a ⟨i, h⟩ else Classical.arbitrary _, funext fun i => by simp⟩
  choose y e h using h
  have fits (i : J.S) (n) : ((a i).1 n).1.Fits := not_not.1 fun no => by
    have := said i
    rw [show r i = _ from e i, (if_neg fun all => no (all n)).mp (h i)] at this; cases this
  replace h (i) (hi : i ∈ J.S) := (if_pos (fits ⟨i, hi⟩)).mp (h ⟨i, hi⟩)
  replace hc (n : Fin J.B.size) : ∑ i ∈ J.S, coins i n = x n + (∑ i ∈ J.S, δ i, 0) := by
    rw [hc, sum_coinOf n.2, sum_sharesOf hl]
  replace said (i) (hi : i ∈ J.S) : lines i = (first g J (coins i) i (a i)).own := by
    have := said ⟨i, hi⟩
    rw [show r _ = _ from e _, (h i hi).1] at this; exact (Option.some.inj this).symm
  replace accept := accept fun i => (h i i.2).2.2.2.2.2
  replace blocks := blocks fun i => (h i i.2).2.2.2.2.2
  have entry := planAt_entry (g := g) (k := k) (d := d) (K := K) (coins := coins) (a := fun i : J.S => a i)
  rw [afterDraws, if_pos fits, show (fun n => (x n).1 + E) = fun n : Fin _ => ∑ j ∈ J.S, (coins j n).1 from funext fun n => by
    rw [← Prod.fst_sum, hc, hD]; rfl, ← blocksLaw_tail J k d g.low K (seedAt J k g fun i => a i) _ _
      (fun i => g.G (.tossOut (seedAt J k g fun i => a i) i 0)) fun n i => (coins i n).1]
  unfold planAt at entry blocks
  generalize ht : seedAt J k g (fun i => a i) = t at entry blocks
  let P := planOf J k d K t (fun i => (a i).1) (fun n i => g.G (.tossOut t i n)) (fun i => g.G (.tossOut t i 0)) fun n i => (coins i n).1
  have has (i) (hi : i ∈ J.S) : Has J P i (first g J (coins i) i (a i)) (D.st s i) := let ⟨_, s, l, p, q, _⟩ := h i hi
    ⟨⟨s.pub, s.approved, s.key, s.pair, fun n hn => (l n).trans (entry ⟨i, hi⟩ hn)⟩, p, q⟩
  clear h e y fits
  rw [Job.lined]
  -- Pool2 and Pool3
  refine lead_sure hs D hI (by rfl) has (fun i hi => next_two rfl (said i hi) fun l hl => by rw [said l hl]; exact accept s _ i ⟨l, hl⟩)
    (fun _ => rfl) fun secrets s hI hsec has => ?_
  have seed (i) : tossed₂ g (trOf g P.k) J.id { first g J (coins i) i (a i) with step := 2, lines } secrets = t :=
    ht ▸ congrArg (fun l => g.G (.toss _ _ _ l)) (funext fun l => by
      by_cases hl : l ∈ J.S
      · simp only [onSet, first, hl, if_true, dif_pos, said l hl, hsec l hl]
      · simp only [onSet, first, hl, if_false, dif_neg, not_false_eq_true])
  refine lead_sure hs D hI (by rfl) has (fun i hi => (next_three rfl fun l hl => by
    rw [hsec l hl]; exact congrArg (·.2.1) (said l hl).symm).trans (by rw [seed])) (fun _ => rfl) fun shares s hI hsh has => ?_
  dsimp only [first] at has hsh
  generalize g.G (.link t) = lam at hsh has
  generalize hlk : ∑ i ∈ J.S, shares i = links
  replace hlk (n) (hn : n < J.B.size) : links n = ∑ i ∈ J.S, (coins i n).link lam := by
    rw [← hlk, Finset.sum_apply]
    exact sum_congr rfl fun i hi => by simp [hsh i hi, hn]
  -- Pool4 to Pool6
  refine lead_sure hs D hI (by rfl) has (fun i hi => by rw [Round.next, if_pos rfl]; rfl) (fun _ => rfl) fun checks s hI hch has => ?_
  dsimp only at has hch
  refine lead_middle hs D hI (by rfl) has (fun i hi => next_five rfl fun l hl => by rw [hch l hl]; exact congrArg (·.2.2) (said l hl).symm)
    (fun _ _ => rfl) fun commits s salt hI hcm has => ?_
  dsimp only at has hcm
  refine lead_sure hs D hI (by rfl) has (fun i hi => by rw [Round.next, if_pos ⟨rfl, hcm i hi⟩]; rfl) (fun _ => rfl) fun o s hI ho has => ?_
  dsimp only at has ho
  have zero (hz : ∑ i ∈ J.S, δ i = 0) : ∑ l ∈ J.S, (o l).1 = 0 := by
    rw [sum_congr rfl fun l hl => congrArg Prod.fst (ho l hl)]
    simp only [shareOf, sum_add_distrib, pairOf, Round.size]
    rw [sum_pads J.S fun a b => g.G (.checkPad (P.K a b) J.id _ a b), add_zero]
    change ∑ x ∈ J.S, ∑ n : Fin J.B.size, (coins x n).check lam (links n) _ = 0
    rw [sum_comm]
    refine sum_eq_zero fun n _ => ?_
    rw [hlk n n.2]; exact sum_check _ _ _ _ (by rw [hc, hz, ← Prod.zero_eq_mk, add_zero]; exact sound n)
  obtain ⟨p, hp⟩ : ∃ p : Party Γ.ρ → Round Γ, ∀ i ∈ J.S, Has J P i (p i) (D.st s i) ∧ (p i).step = 6 ∧ (p i).set = J.S ∧ (p i).seed = t ∧ (p i).order = J.B ∧
      (p i).commits = commits ∧ (p i).coins = coins i ∧ (p i).own.1 = (a i).2.1 ∧ (p i).lines = lines ∧ (p i).lam = lam ∧ (p i).links = links :=
    ⟨_, fun i hi => ⟨has i hi, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  clear has
  -- Pool7
  refine lead_still D hI nofun (Post := fun i _ s => At J P i 0 .fresh s.1 ∧ s.2 J.id = some { p i with step := 7 }) (fun i hi => ?_)
    fun _ s hI has => ?_
  · obtain ⟨⟨held, pool, has⟩, six, set, seed, -, cms, -⟩ := hp i hi
    rw [move_seven hs has pool (next_seven six fun l hl => by rw [cms, ho l (set ▸ hl), hcm l (set ▸ hl)])
      (fun hz => if_pos (set ▸ zero hz)) (by dsimp only; split_ifs <;> simp)]
    exact Coupled.pure ⟨⟨(), rfl, ⟨⟨held.pub, held.approved, held.key, held.pair, held.listed⟩, fun _ => .fresh, by simp [seed, P, planOf],
      rfl, fun _ _ => rfl⟩, by simp⟩, rfl⟩
  choose! _ _ set seed order _ coin own line lam' link using hp
  exact blocks s (fun i => { p i with step := 7 }) hI ⟨set, order, fun i hi n hn => by rw [seed i hi]; simp [planOf, numbered, hn],
    fun i hi n hn => by simp [planOf, numbered, hn, coin i hi],
    fun i hi j hj => ⟨(seed i hi).trans (seed j hj).symm, (lam' i hi).trans (lam' j hj).symm, by
      dsimp only; rw [line i hi, own j hj, said j hj]; rfl⟩,
    fun i hi n hn => by dsimp only; rw [link i hi, hlk n hn]; exact sum_congr rfl fun j hj => by rw [coin j hj, lam' j hj]⟩
    fun i => ⟨(has i i.2).1, (has i i.2).2, own i i.2, coin i i.2⟩
/-- A refusal in the first round. -/
theorem afterDraws_refused {E x coins y s bound} {a : J.S → Draw J} {i : J.S} (h : Entered g J k d K coins i (a i) y s bound)
    (no : (some y).bind lineOf = none) : afterDraws J k d g E x a = .pure none :=
  if_neg fun all => by rw [((if_pos (all i)).mp h).1] at no; cases no
/-- The approval of the message. -/
theorem lead_sign (hs : Trusts step zero) {u} {f : (Party Γ.ρ → Unit) → Lead (pooled step) β} {q : PMF γ} {Rel : Option β × σ → γ → Prop}
    (hI : D.I s) (h : ∀ i, D.st s i = (dealt k d K i, fun _ => none))
    (rest : ∀ v s, D.I s → (∀ i ∈ J.S, Start J k d K i (D.st s i) ∧ (D.st s i).1.2.1.pools J.id = none) → Cpl Rel (lawWith H (f v).run s) q) :
    Cpl Rel (lawWith H (J.round (𝒮 := pooled step) (.inl (.sign ⟨holding k, J.S, J.M, u⟩)) isDone >>= f).run s) q := by
  refine lead_still D hI nofun (Post := fun i _ s => Start J k d K i s ∧ s.1.2.1.pools J.id = none) (fun i hi => ?_) rest
  rw [h, move_sign hs rfl]
  exact Coupled.pure ⟨⟨(), rfl, ⟨rfl, by simp, rfl, rfl⟩, rfl⟩, rfl⟩
/-- **The run at a table.** -/
theorem lead₂_cpl (hs : Trusts step (∑ i ∈ J.S, δ i = 0)) {D : ℤ} (hD : ∑ i ∈ J.S, δ i = D) (row : Γ.ρ ∈ rows) (sized : Γ.Δ.OnRows) (size : #J.S = (Γ.row J.B.row).T')
    (few : J.B.size < 2 ^ 16) (ls : Γ.Δ.listed J.S J.B.row) (hl : last ∈ J.S) (good : ¬ bad last) :
    Cpl (fun r o => r.1 = o) (lawWith (direct g bad (adds δ step) J.S) (J.lead₂ (k, d.estimate ∅) last).run
      (fun i => (dealt k d K i, fun _ => none), {})) (poolAt J k d g D) := by
  rw [lead₂_eq]
  refine lead_sign (d := d) (K := K) (hall {}) hs (by rfl) (fun _ => by rfl) ?_
  rintro _ ⟨st, _⟩ rfl hst
  have make : lawWith (direct g bad (adds δ step) J.S) (act (𝒮 := pooled step) (.net (.make J.id J.S J.B last 0))).run (st, {}) =
      .pure (some (), st, { coins := update (fun _ => none) J.id (some ⟨J.S, J.B, last, 0, ∅, none⟩) }) := by
    change PMF.bind (PMF.map _ (PMF.bind (ideal₂ ..) PMF.pure)) _ = _
    simp only [ideal₂, eq_true (show #J.S = (Γ.Δ.size J.B.row).T' from size), few, hl, good, not_false_eq_true, and_self, if_true, PMF.bind_pure]
    erw [PMF.pure_map, PMF.pure_bind]; rfl
  have law : poolAt J k d g D = ((each _ fun _ => (Γ.row J.B.row).values).bind fun x => (pi fun i : J.S => draws J d i).map (x, ·)).bind
      fun a => afterDraws J k d g D a.1 a.2 := by simp only [poolAt, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [run_bind, lawWith_seq, make, PMF.pure_bind, Option.elim_some, law]
  refine round_cpl (round_one hs hl ls hst (by simp) fun _ => rfl) ?_ ?_
  · rintro r s ⟨x, a⟩ i ⟨-, h⟩ no
    obtain ⟨y, e, h⟩ := h i
    rw [afterDraws_refused h (e ▸ no)]
    exact Coupled.pure rfl
  rintro r ⟨st, z⟩ ⟨x, a⟩ lines ⟨sound, h⟩ said
  refine lead_lined (hall z) hs hD rfl hl rfl sound h said (fun b _ _ i l => low_accept (g := g) (bad := bad) (δ := δ) (i := i) (b l)) ?_
  rintro bound ⟨st, _⟩ p P rfl ok has
  rw [Job.blocks₂, lawWith_map, lawWith_serve', PMF.map_comp, List.range_eq_range']
  exact Cpl.map_left (blocks_cpl (board hs ok) row (sized _) size J.B.blocks (by omega) ⟨_, rfl, fun i hi => let ⟨_, held, own, coin⟩ := has ⟨i, hi⟩
    ⟨held, _, own ▸ bound ⟨i, hi⟩, fun n hn => by rw [leaves, planAt_entry ⟨i, hi⟩ hn, coin]; rfl⟩, fun i hi => (has ⟨i, hi⟩).1⟩)
/-- The run in the game, where a corrupt member `i` adds `δ i` to its share of each coin. -/
theorem law_of_adds (hs : Trusts step (∑ i ∈ J.S, δ i = 0)) {D : ℤ} (hD : ∑ i ∈ J.S, δ i = D) (row : Γ.ρ ∈ rows) (sized : Γ.Δ.OnRows) (size : #J.S = (Γ.row J.B.row).T')
    (few : J.B.size < 2 ^ 16) (ls : Γ.Δ.listed J.S J.B.row) (hl : last ∈ J.S) {C : Finset (Party Γ.ρ)} (good : last ∉ C) {M : Model (pooled step)} (hM : Allows J M)
    {code : Codes (pooled step)} (same : ∀ i, adds δ step i = if i ∈ C then code i else (pooled step).step i 0) :
    (world₂ Γ).env.law ((fun r => (r.2.log.pub.1, r.1)) <$> M.play C (carrying J.S (fun pub => (J.lead₂ pub last).run) code)) =
      (world Γ).env.law (J.plain D) := by
  refine law_of_runAt J ⟨last, hl⟩ D _ fun g => (play_direct g C same _ fun pub => fine_lead hM pub last).trans ?_
  change PMF.bind (PMF.bind _ fun a => PMF.bind _ fun d => PMF.bind _ fun K => PMF.pure _) _ = _
  simp only [PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun a => congrArg _ (funext fun d => ?_))
  exact (congrArg _ (funext fun K => Cpl.map_eq ((lead₂_cpl hs hD row sized size few ls hl good).imp fun _ _ e => by rw [e]))).trans (PMF.bind_const ..)

theorem runs₂ : Runs₂ := fun Γ Qa Qs Qr C J last row sized fit cap hl good =>
  law_of_adds (δ := 0) (step := step₂) (.inl ⟨rfl, sum_const_zero⟩) (D := 0) (by simp) row sized fit.1 fit.2.1 fit.2.2.2.2 hl good (allows_model J fit cap)
    fun i => by rw [ite_self]; exact funext₃ fun _ _ _ => adding_zero _
theorem falseTotal : FalseTotal := fun Γ J last j δ row sized fit hl hj ne =>
  law_of_adds (δ := Pi.single j (δ : Score)) (step := trusting) (.inr rfl) (by simp [hj]) row sized fit.1 fit.2.1 fit.2.2.2.2 hl (by simpa using ne)
    (fun _ _ _ _ _ _ => trivial) fun i => by
      by_cases e : i = j
      · subst e; rw [if_pos (mem_singleton_self _)]; unfold adds; rw [Pi.single_eq_same]
      · rw [if_neg (by simpa using e)]; unfold adds; rw [Pi.single_eq_of_ne e]; exact funext₃ fun _ _ _ => adding_zero _

end Glaze.Game.Run
