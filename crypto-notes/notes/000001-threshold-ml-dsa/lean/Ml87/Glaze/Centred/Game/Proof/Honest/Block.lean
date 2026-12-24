import Ml87.Glaze.Centred.Game.Proof.Honest.Laws
import Ml87.Glaze.Centred.Game.Proof.Keys
-- A copy of `Glaze.Centred.Game.Proof.Honest.Block` at the constants of ML-DSA-87.
/-! # The honest run: rounds and blocks, for any way to answer the calls of the check -/
noncomputable section
namespace Glaze.Game.Run
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian MeasureTheory Function Classical JointTest
open Finset hiding image pi
variable {Γ : Setting} {Z σ α β γ : Type}

abbrev Both (Γ : Setting) (Z : Type) := (Party Γ.ρ → State Γ) × Z
def stepAt (A : Party Γ.ρ → Host Γ Z) (S : Finset (Party Γ.ρ)) (x : Command (types Γ) ⊕ In Γ) (i : Party Γ.ρ) :
    StateT (Both Γ Z) PMF (Option (Said Γ)) := fun w =>
  if i ∈ S then (step (A i) i x (w.1 i) w.2).map fun r => (some r.1, update w.1 i r.2.1, r.2.2) else .pure (none, w)
/-- One round: the members take their steps in order. -/
def sweep (A : Party Γ.ρ → Host Γ Z) (S : Finset (Party Γ.ρ)) (x : Command (types Γ) ⊕ In Γ) :
    StateT (Both Γ Z) PMF (Party Γ.ρ → Option (Said Γ)) := each _ (stepAt A S x)
theorem restrict_each {n : ℕ} (S : Finset (Fin n)) (q : S → PMF γ) (d : PMF γ) :
    (each n fun i => if h : i ∈ S then q ⟨i, h⟩ else d).map (fun a (i : S) => a i) = pi q := by
  rw [← pi_eq_each, ← indep_eq_pi, indep_again _ _ (· ∈ S) fun _ _ => rfl, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, coe_mem, dif_pos, Subtype.coe_eta, PMF.bind_const, indep_eq_pi]
  exact PMF.map_id _
variable {A : Party Γ.ρ → Host Γ Z} {S : Finset (Party Γ.ρ)} {x : Command (types Γ) ⊕ In Γ}
theorem sweep_cpl [Nonempty γ] (q : S → PMF γ) (Pre : S → State Γ → Z → Prop) (Post : S → γ → Said Γ → State Γ → Z → Prop) (I : Z → Prop)
    (Le : S → Z → Z → Prop)
    (one : ∀ (i : S) s z, I z → Pre i s z → Cpl (fun r a => Post i a r.1 r.2.1 r.2.2 ∧ I r.2.2 ∧ Le i z r.2.2) (step (A i) i x s z) (q i))
    (keep : ∀ i j s z z', i ≠ j → Le i z z' → (Pre j s z → Pre j s z') ∧ ∀ a y, Post j a y s z → Post j a y s z')
    {w : Both Γ Z} (hI : I w.2) (hP : ∀ i : S, Pre i (w.1 i) w.2) :
    Cpl (fun r a => (∀ i : S, ∃ y, r.1 i = some y ∧ Post i (a i) y (r.2.1 i) r.2.2) ∧ I r.2.2) (sweep A S x w) (pi q) := by
  rw [← restrict_each S q (.pure (Classical.arbitrary γ))]
  refine Cpl.map_right (Cpl.imp (cpl_each _ _ (fun i w => ∀ h : i ∈ S, Pre ⟨i, h⟩ (w.1 i) w.2)
    (fun i a y w => ∀ h : i ∈ S, ∃ y', y = some y' ∧ Post ⟨i, h⟩ a y' (w.1 i) w.2) (fun w => I w.2)
    (fun i w w' => (∀ j, j ≠ i → w'.1 j = w.1 j) ∧ (∀ h : i ∈ S, Le ⟨i, h⟩ w.2 w'.2) ∧ (i ∉ S → w'.2 = w.2))
    (fun i w hI hP => ?_) (fun i j w w' ne fr p h => ?_) (fun i j w w' a y ne fr p h => ?_) hI fun i h => hP ⟨i, h⟩)
    fun r a e => ⟨fun i => e.1 i i.2, e.2⟩)
  · by_cases h : i ∈ S
    · simp only [stepAt, if_pos h, dif_pos h]
      exact Cpl.map_left ((one ⟨i, h⟩ _ _ hI (hP h)).imp fun r a e =>
        ⟨fun _ => ⟨_, rfl, by simpa using e.1⟩, e.2.1, fun j ne => update_of_ne ne .., fun _ => e.2.2, fun f => (f h).elim⟩)
    · simp only [stepAt, if_neg h, dif_neg h]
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
/-- A round with no draw. -/
theorem sweep_all (Pre : S → State Γ → Z → Prop) (Post : S → Said Γ → State Γ → Z → Prop) (I : Z → Prop) (Le : S → Z → Z → Prop)
    (one : ∀ (i : S) s z, I z → Pre i s z → ∃ r, step (A i) i x s z = .pure r ∧ Post i r.1 r.2.1 r.2.2 ∧ I r.2.2 ∧ Le i z r.2.2)
    (keep : ∀ i j s z z', i ≠ j → Le i z z' → (Pre j s z → Pre j s z') ∧ ∀ y, Post j y s z → Post j y s z')
    {w : Both Γ Z} (hI : I w.2) (hP : ∀ i : S, Pre i (w.1 i) w.2) :
    Cpl (fun r _ => (∀ i : S, ∃ y, r.1 i = some y ∧ Post i y (r.2.1 i) r.2.2) ∧ I r.2.2) (sweep A S x w) (.pure ()) := by
  have := sweep_cpl (A := A) (x := x) (fun _ => .pure ()) Pre (fun i _ => Post i) I Le
    (fun i s z a b => let ⟨_, e, h⟩ := one i s z a b; e ▸ Coupled.pure h) (fun i j s z z' ne le => ⟨(keep i j s z z' ne le).1,
      fun _ => (keep i j s z z' ne le).2⟩) hI hP
  exact (this.trans (Coupled.of_forall (Rel := fun _ _ => True) (p' := .pure ()) _ fun _ _ _ => trivial)).imp fun r _ ⟨_, h, _⟩ => h

section Rounds
variable {O : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO} {h : (x : Act 𝒮) → σ → PMF (x.Ans × σ)}
theorem run_round {J : Job Γ} [Zero α] (x) (read : 𝒮.Out → Option α) (f : (Party Γ.ρ → α) → Lead 𝒮 β) (s : σ) :
    lawWith h (J.round x read >>= f).run s = (h (.round x) s).bind fun r => if ∀ i ∈ J.S, ((r.1 i).bind read).isSome then
      lawWith h (f fun i => ((r.1 i).bind read).getD 0).run r.2 else .pure (none, r.2) := by
  rw [Job.round, bind_assoc, run_bind]
  refine congrArg _ (funext fun r => ?_)
  change lawWith h (_ >>= f).run r.2 = _
  split_ifs <;> rfl
/-- A round, and the rest of the program on the values that it reads. -/
theorem round_cpl {J : Job Γ} [Zero α] {x} {read : 𝒮.Out → Option α} {f : (Party Γ.ρ → α) → Lead 𝒮 β} {s : σ} {δ : Type} {q : PMF γ}
    {k : γ → PMF δ} {Rel₁ : (Party Γ.ρ → Option 𝒮.Out) × σ → γ → Prop} {Rel : Option β × σ → δ → Prop} (c : Cpl Rel₁ (h (.round x) s) q)
    (no : ∀ r s a (i : J.S), Rel₁ (r, s) a → (r i).bind read = none → Cpl Rel (.pure (none, s)) (k a))
    (yes : ∀ r s a v, Rel₁ (r, s) a → (∀ i : J.S, (r i).bind read = some (v i)) → Cpl Rel (lawWith h (f v).run s) (k a)) :
    Cpl Rel (lawWith h (J.round x read >>= f).run s) (q.bind k) := by
  rw [run_round]
  refine c.bind fun r a e => ?_
  split_ifs with all
  · exact yes _ _ _ _ e fun i => by obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (all i i.2); rw [e]; rfl
  · simp only [not_forall, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at all
    obtain ⟨i, hi, e'⟩ := all
    exact no _ _ _ ⟨i, hi⟩ e e'
theorem round_skip {J : Job Γ} [Zero α] {x} {read : 𝒮.Out → Option α} {f : (Party Γ.ρ → α) → Lead 𝒮 β} {s : σ} {δ : Type} {q : PMF δ}
    {Rel₁ : (Party Γ.ρ → Option 𝒮.Out) × σ → Unit → Prop} {Rel : Option β × σ → δ → Prop} (c : Cpl Rel₁ (h (.round x) s) (.pure ()))
    (no : ∀ r s (i : J.S), Rel₁ (r, s) () → (r i).bind read = none → Cpl Rel (.pure (none, s)) q)
    (yes : ∀ r s v, Rel₁ (r, s) () → (∀ i : J.S, (r i).bind read = some (v i)) → Cpl Rel (lawWith h (f v).run s) q) :
    Cpl Rel (lawWith h (J.round x read >>= f).run s) q := by
  simpa using round_cpl (k := fun _ => q) c (fun r s _ => no r s) fun r s _ => yes r s
end Rounds
variable {h : (x : Act (scheme Γ)) → σ → PMF (x.Ans × σ)}

variable (g : Table Γ) (J : Job Γ) (P : Plan Γ)
/-- The inputs of a block before Answer. -/
def Early : In Γ → Prop | .commit .. | .reveal .. | .score .. | .prove .. => True | _ => False
/-- A host for the coordinator that acts as rounds of steps over a check that follows the plan, until a state is `Bad`. -/
structure Bench (h : (x : Act (scheme Γ)) → σ → PMF (x.Ans × σ)) (Z : Type) where
  A : Party Γ.ρ → Host Γ Z
  I : Z → Prop
  Proved : Z → Claimed Γ → Prop
  View : σ → Both Γ Z → Prop
  Heard : σ → In Γ → (Party Γ.ρ → Option (Said Γ)) → Prop
  Bad : σ → Prop
  stays : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2
  serves : ∀ i ∈ J.S, ∀ z, I z → Serves g J P (A i) i z
  prove : ∀ i ∈ J.S, ∀ z, I z → ∀ n < J.B.size, ∀ ct c o r, Fit c → let ok := (P.e i n).1.Proves (Γ.row J.B.row) (P.ω n i) c r (o - P.u n i)
    ∀ y ∈ (A i (.inr (.prove J.id n ct c o r)) z).support, y.1 = decide ok ∧ I y.2 ∧ (∀ x, x.2.1 ≠ i → Proved z x → Proved y.2 x) ∧
      (ok → Proved y.2 (n, i, ct, c, o))
  oracle : ∀ y s w, View s w → h (.oracle y) s = .pure (g y, s)
  round : ∀ x, Early x → ∀ s w, View s w → I w.2 → (∀ i : J.S, Holds J P i (w.1 i)) →
    Cpl (fun r r' => r.1 = r'.1 ∧ View r.2 r'.2 ∧ Heard r.2 x r.1) (h (.round (.inr x)) s) (sweep A J.S (.inr x) w)
  answer : ∀ b < J.B.blocks, ∀ (n : Fin J.B.K) ct c os y s w, View s w → I w.2 → Heard s (.prove J.id b n os) y →
    (∀ i ∈ J.S, y i = some (.proved ct n c (os i)) ∧ At J P i b (.proved ct n c os) (w.1 i) ∧ Proved w.2 (J.B.number b n, i, ct, c, os i)) →
    Bad s ∨ ∃ A' : Party Γ.ρ → Host Γ Z,
      (∀ i ∈ J.S, Hashing g (A' i) w.2 ∧ ∀ j ∈ J.S.erase i, A' i (.inr (.check J.id (J.B.number b n, j, ct, c, os j))) w.2 = .pure (true, w.2)) ∧
      Cpl (fun r r' => r.1 = r'.1 ∧ View r.2 r'.2) (h (.round (.inr (.answer J.id b))) s) (sweep A' J.S (.inr (.answer J.id b)) w)
variable {g J P} (D : Bench g J P h Z)
/-- Block `b` and the later blocks are fresh. -/
def Bench.Before (b : ℕ) (s : σ) : Prop := ∃ w, D.View s w ∧ D.I w.2 ∧ ∀ i ∈ J.S, At J P i b .fresh (w.1 i)
theorem fit_of_pick {H R k mu x p} (h : pickAt H R k mu x = some p) : Fit p.c := by
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
  simp only [Rules.pick] at hj
  split_ifs at hj <;>
    first | simpa using (List.mem_filter.1 (List.mem_of_mem_head? hj)).2 | simpa using (List.mem_filter.1 (List.argmin_mem hj)).2

theorem combine_shift (k : Public) (u : Pair) (p : Pick) (z : Response) : combine k u p z = combine k 0 p (z - scale p.c (modq u.1)) := by
  have : scale p.c (modq (0 : Pair).1) = (0 : Response) := by
    rw [show modq (0 : Pair).1 = (0 : Response) from funext fun _ => Int.cast_zero, scale_zero]
  simp only [combine, this, sub_zero, add_sub_assoc]
theorem sum_response (row : Γ.ρ ∈ rows) (sized : Γ.row J.B.row ∈ rows) (size : #J.S = (Γ.row J.B.row).T') (n ct c) (y : J.S → Drawn) :
    ∑ i : J.S, response g J P i n ct c (y i) - scale c (modq (P.d.estimate ∅).1) = modq (∑ i, (y i).2.1) + scale c (modq P.d.secret.1) := by
  simp only [response, sum_add_distrib]
  rw [sum_coe_sort J.S fun i => ∑ l ∈ J.S.erase i, if i < l then g.G (.mask (P.K (min i l) (max i l)) ct n)
      else -g.G (.mask (P.K (min i l) (max i l)) ct n),
    sum_signed J.S (fun i l => g.G (.mask (P.K (min i l) (max i l)) ct n)) fun i l => by rw [min_comm, max_comm], add_zero,
    sum_coe_sort J.S fun i => timesShare (Γ := Γ) c ((P.d.heldBy i).share J.S i), add_sub_assoc, sum_timesShare row _ sized size, modq_sum]

section Rounds
variable {b : ℕ} {w : Both Γ Z} (hI : D.I w.2) {sd : J.S → B32} {y : J.S → Tries J Drawn}
include hI
theorem sweep_commit (hb : b < J.B.blocks) (hs : ∀ i ∈ J.S, At J P i b .fresh (w.1 i)) :
    Cpl (fun r y => (∀ i : J.S, ∃ a, r.1 i = some a ∧ ∃ sd,
      a = .commit (g.G (.padCommit J.id i b sd)) (cellsSent g J P i b sd (y i)) ∧
      At J P i b (.committed (g.G (.padCommit J.id i b sd))) (r.2.1 i) ∧ Drew J b sd (y i) (r.2.1 i)) ∧ D.I r.2.2)
      (sweep D.A J.S (.inr (.commit J.id b)) w) (pi fun i : J.S => nonces J P i b) := by
  haveI : Nonempty (Tries J Drawn) := ⟨fun _ => ((0, 0), 0)⟩
  refine (sweep_cpl (A := D.A) (x := .inr (.commit J.id b)) (fun i : J.S => nonces J P i b) (fun i s _ => At J P i b .fresh s) (fun i y a s _ => ∃ sd,
      a = .commit (g.G (.padCommit J.id i b sd)) (cellsSent g J P i b sd y) ∧
      At J P i b (.committed (g.G (.padCommit J.id i b sd))) s ∧ Drew J b sd y s) D.I (fun _ _ _ => True) (fun i s z a p => ?_)
    (fun _ _ _ _ _ _ _ => ⟨id, fun _ _ => id⟩) hI fun i => hs i i.2 :)
  refine (step_commit (D.serves i i.2 z a) hb p).imp ?_
  rintro ⟨r, s, _⟩ y ⟨sd, e, p, d, rfl⟩
  exact ⟨⟨sd, e, p, d⟩, a, trivial⟩
theorem sweep_reveal {cms sums} (hs : ∀ i : J.S, At J P i b (.committed (cms i)) (w.1 i) ∧ Drew J b (sd i) (y i) (w.1 i)) :
    Cpl (fun r _ => (∀ i : J.S, ∃ a, r.1 i = some a ∧ a = .seed (sd i) ∧
      At J P i b (.bound ⟨J.M, cms, J.B.read sums⟩ (content g J P b cms (J.B.read sums))) (r.2.1 i) ∧ Drew J b (sd i) (y i) (r.2.1 i)) ∧ D.I r.2.2)
      (sweep D.A J.S (.inr (.reveal J.id b cms sums)) w) (.pure ()) := by
  refine sweep_all (fun i s _ => At J P i b (.committed (cms i)) s ∧ Drew J b (sd i) (y i) s) (fun i r s _ => r = .seed (sd i) ∧
      At J P i b (.bound ⟨J.M, cms, J.B.read sums⟩ (content g J P b cms (J.B.read sums))) s ∧ Drew J b (sd i) (y i) s) D.I (fun _ _ _ => True)
    (fun i s z a p => ?_) (fun _ _ _ _ _ _ _ => ⟨id, fun _ => id⟩) hI hs
  obtain ⟨_, e, p⟩ := step_reveal (D.serves i i.2 z a).hash p.1 p.2
  exact ⟨_, e, ⟨rfl, p⟩, a, trivial⟩
theorem sweep_score {cms sums seeds ct} (hb : b < J.B.blocks)
    (hs : ∀ i : J.S, At J P i b (.bound ⟨J.M, cms, sums⟩ ct) (w.1 i) ∧ Drew J b (sd i) (y i) (w.1 i))
    (opens : ∀ j ∈ J.S, g.G (.padCommit J.id j b (seeds j)) = cms j) {c} (hc : picks g J P b seeds sums = c) :
    Cpl (fun r θ => (∀ i : J.S, ∃ a, r.1 i = some a ∧ a = .scores (sent J P i b c (θ i)) ∧
      At J P i b (.scored ct (padWith none fun n => (c n).map (·.c)) (sent J P i b c (θ i))) (r.2.1 i) ∧ Drew J b (sd i) (y i) (r.2.1 i)) ∧ D.I r.2.2)
      (sweep D.A J.S (.inr (.score J.id b seeds)) w) (pi fun i : J.S => scores J P i b c (y i)) := by
  subst hc
  refine sweep_cpl (fun i => scores J P i b _ (y i)) (fun i s _ => At J P i b (.bound ⟨J.M, cms, sums⟩ ct) s ∧ Drew J b (sd i) (y i) s)
    (fun i θ r s _ => r = .scores (sent J P i b _ θ) ∧
      At J P i b (.scored ct (padWith none fun n => (picks g J P b seeds sums n).map (·.c)) (sent J P i b _ θ)) s ∧ Drew J b (sd i) (y i) s)
    D.I (fun _ _ _ => True) (fun i s z a p => ?_) (fun _ _ _ _ _ _ _ => ⟨id, fun _ _ => id⟩) hI hs
  refine (step_score (D.serves i i.2 z a) hb p.1 p.2 opens).imp ?_
  rintro ⟨r, s, _⟩ θ ⟨e, p, d, rfl⟩
  exact ⟨⟨e, p, d⟩, a, trivial⟩
theorem sweep_prove {ct c p} {n : Fin J.B.K} {os : Party Γ.ρ → Block Γ Score} {θ : J.S → ℤ} (hb : b < J.B.blocks)
    (hs : ∀ i : J.S, At J P i b (.scored ct c (os i)) (w.1 i) ∧ Drew J b (sd i) (y i) (w.1 i)) (hc : c n = some p) (fit : Fit p)
    (own : ∀ i : J.S, os i n = P.u (J.B.number b n) i + θ i) (win : (Γ.row J.B.row).InWindow (∑ j ∈ J.S, os j n)) {ok : J.S → Prop}
    (hok : ∀ i : J.S, ok i = (P.e i (J.B.number b n)).1.Proves (Γ.row J.B.row) (P.ω (J.B.number b n) i) p (y i n).1.1 (θ i)) :
    Cpl (fun r _ => (∀ i : J.S, ∃ a, r.1 i = some a ∧ a = (if ok i then .proved ct n p (os i n) else .refused) ∧
      At J P i b (if ok i then .proved ct n p (os · n) else .used) (r.2.1 i) ∧ Drew J b (sd i) (y i) (r.2.1 i) ∧
      (ok i → D.Proved r.2.2 (J.B.number b n, i, ct, p, os i n))) ∧ D.I r.2.2) (sweep D.A J.S (.inr (.prove J.id b n (os · n))) w) (.pure ()) := by
  have := sweep_cpl (A := D.A) (x := .inr (.prove J.id b n (os · n))) (fun _ => .pure ())
    (fun i s _ => At J P i b (.scored ct c (os i)) s ∧ Drew J b (sd i) (y i) s)
    (fun i _ r s z => r = (if ok i then .proved ct n p (os i n) else .refused) ∧
      At J P i b (if ok i then .proved ct n p (os · n) else .used) s ∧ Drew J b (sd i) (y i) s ∧
      (ok i → D.Proved z (J.B.number b n, i, ct, p, os i n))) D.I (fun i z z' => ∀ x : Claimed Γ, x.2.1 ≠ i.1 → D.Proved z x → D.Proved z' x)
    (fun i s z a q => Cpl.of_left fun r hr _ => ?_) (fun _ _ _ _ _ ne le => ⟨id, fun _ _ q => ⟨q.1, q.2.1, q.2.2.1,
      fun o => le _ (fun e => ne (Subtype.ext e).symm) (q.2.2.2 o)⟩⟩) hI hs
  · exact (this.trans (Cpl.of_left (Rel := fun _ _ => True) (q := .pure ()) fun _ _ _ => trivial)).imp fun r _ ⟨_, h, _⟩ => h
  obtain ⟨_, m, e, q⟩ := step_prove' (os := (os · n)) q.1 q.2 hc rfl win r hr
  obtain ⟨e', a', le, pr⟩ := D.prove i i.2 z a _ (number_lt hb n) ct p (os i n) (y i n).1.1 fit _ m
  rw [show os i n - P.u (J.B.number b n) i = θ i by rw [own, add_sub_cancel_left], ← hok] at e' pr
  dsimp only at e'
  simp only [e', decide_eq_true_eq] at e q
  exact ⟨⟨by convert e, by convert q.1, q.2, pr⟩, a', le⟩
omit hI in
theorem sweep_answer {A' : Party Γ.ρ → Host Γ Z} {ct c os} {n : Fin J.B.K}
    (hs : ∀ i : J.S, At J P i b (.proved ct n c os) (w.1 i) ∧ Drew J b (sd i) (y i) (w.1 i))
    (hA : ∀ i ∈ J.S, Hashing g (A' i) w.2 ∧ ∀ j ∈ J.S.erase i, A' i (.inr (.check J.id (J.B.number b n, j, ct, c, os j))) w.2 = .pure (true, w.2)) :
    Cpl (fun r _ => (∀ i : J.S, ∃ a, r.1 i = some a ∧ a = .response (response g J P i (J.B.number b n) ct c (y i n)) ∧
      At J P i b .used (r.2.1 i)) ∧ r.2.2 = w.2) (sweep A' J.S (.inr (.answer J.id b)) w) (.pure ()) := by
  refine sweep_all (fun i s _ => At J P i b (.proved ct n c os) s ∧ Drew J b (sd i) (y i) s)
    (fun i r s _ => r = .response (response g J P i (J.B.number b n) ct c (y i n)) ∧ At J P i b .used s) (· = w.2) (fun _ _ _ => True)
    (fun i s z a q => ?_) (fun _ _ _ _ _ _ _ => ⟨id, fun _ => id⟩) rfl hs
  subst a
  obtain ⟨_, e, q⟩ := step_answer (hA i i.2).1 q.1 q.2 (hA i i.2).2
  exact ⟨_, e, ⟨rfl, q⟩, rfl, trivial⟩
end Rounds

theorem Bench.block (row : Γ.ρ ∈ rows) (sized : Γ.row J.B.row ∈ rows) (size : #J.S = (Γ.row J.B.row).T') {b} (hb : b < J.B.blocks) {s} (hs : D.Before b s) :
    Cpl (fun r o => D.Bad r.2 ∨ r.1 = o ∧ D.Before (b + 1) r.2) (lawWith h (J.block (P.k, P.d.estimate ∅) b).run s) (blockLaw g J P b) := by
  obtain ⟨w, vw, hI, hs⟩ := hs
  rw [Job.block, blockLaw]
  -- Commit
  refine round_cpl ((D.round (.commit J.id b) trivial s w vw hI fun i => (hs i i.2).1).trans (sweep_commit D hI hb hs)) ?_ ?_
  · rintro r s y i ⟨⟨_, w⟩, ⟨rfl, -⟩, hs, -⟩ no
    obtain ⟨_, e, _, rfl, -⟩ := hs i
    rw [show r i = _ from e] at no; cases no
  clear hs hI vw
  rintro r s y cm ⟨⟨_, w⟩, ⟨rfl, vw, -⟩, hs, hI⟩ hcm
  choose _ e sd e' hs hd using hs
  replace hcm (i : J.S) : (g.G (.padCommit J.id i b (sd i)), cellsSent g J P i b (sd i) (y i)) = cm i := by
    have := hcm i; rw [show r i = _ from e i, e' i] at this; exact Option.some.inj this
  dsimp only
  generalize hsum : ∑ i ∈ J.S, (cm i).2 = sums
  generalize hcs : (fun i => (cm i).1) = cms
  replace hcs (i : J.S) : g.G (.padCommit J.id i b (sd i)) = cms i := by rw [← hcs]; simp only [← hcm i]
  -- Reveal
  refine round_skip ((D.round (.reveal J.id b cms sums) trivial s w vw hI fun i => (hs i).1).trans
    (sweep_reveal D hI fun i => ⟨hcs i ▸ hs i, hd i⟩)) ?_ ?_
  · rintro r s i ⟨⟨_, w⟩, ⟨rfl, -⟩, hs, -⟩ no
    obtain ⟨_, e, rfl, -⟩ := hs i
    rw [show r i = _ from e] at no; cases no
  clear hs hd hI vw e e'
  rintro r s seeds ⟨⟨_, w⟩, ⟨rfl, vw, -⟩, hs, hI⟩ hsd
  choose _ e e' hs hd using hs
  replace hsd (i : J.S) : sd i = seeds i := by have := hsd i; rw [show r i = _ from e i, e' i] at this; exact Option.some.inj this
  have pk : picks g J P b seeds sums = chosen g J P y := funext fun n => by
    rw [picks, chosen, ← hsum, Finset.sum_apply, ← sum_sub_distrib, ← sum_coe_sort]
    exact congrArg _ (sum_congr rfl fun i _ => by
      rw [← hcm, ← hsd]; simp only [cellsSent, read_coe, padWith_coe, Proof.trim_cellsAt_add]; exact add_sub_cancel_right ..)
  have pk' : picks g J P b seeds (J.B.read sums) = chosen g J P y := pk ▸ funext fun n => by
    rw [picks, picks, read_coe, ← hsum, Finset.sum_apply, trim_sum _ fun i hi => by simp only [← hcm ⟨i, hi⟩, cellsSent, read_coe, Proof.trim_trim]]
  generalize content g J P b cms (J.B.read sums) = ct at hs e'
  -- Score
  refine round_cpl (k := fun θ => .pure _) ((D.round (.score J.id b seeds) trivial s w vw hI fun i => (hs i).1).trans
    (sweep_score D hI hb
    (fun i => ⟨hs i, hd i⟩) (fun j hj => hsd ⟨j, hj⟩ ▸ hcs ⟨j, hj⟩) pk')) ?_ ?_
  · rintro r s θ i ⟨⟨_, w⟩, ⟨rfl, -⟩, hs, -⟩ no
    obtain ⟨_, e, rfl, -⟩ := hs i
    rw [show r i = _ from e] at no; cases no
  clear hs hd hI vw e e'
  rintro r s θ os ⟨⟨_, w⟩, ⟨rfl, vw, -⟩, hs, hI⟩ hos
  choose _ e e' hs hd using hs
  replace hos (i : J.S) : sent J P i b (chosen g J P y) (θ i) = os i := by have := hos i; rw [show r i = _ from e i, e' i] at this; exact Option.some.inj this
  have ro := reads_option h s
  have hash (x : Bytes) : lawWith h (act (𝒮 := scheme Γ) (.oracle (.inl x))).run s = .pure (some (g.H x), s) := by
    change (h _ s).bind _ = _; rw [D.oracle _ _ _ vw, PMF.pure_bind]; rfl
  rw [run_bind, lawWith_seq, ro.digest hash, PMF.pure_bind, Option.elim_some, run_bind, lawWith_seq,
    ro.each (v := picks g J P b seeds sums) fun n => ro.bind (ro.members (v := fun j => g.G (.cellPad J.id j b (seeds j) n)) fun j _ => by
      change (h _ s).bind _ = _; rw [D.oracle _ _ _ vw, PMF.pure_bind]; rfl) (by
        rw [sum_trim_ite]; exact ro.steered hash ..), PMF.pure_bind, Option.elim_some, pk, verdict]
  have total (n) {p} (hp : chosen g J P y n = some p) : ∑ j ∈ J.S, os j n = ∑ j ∈ J.S, P.u (J.B.number b n) j + (∑ i, θ i n : ℤ) := by
    rw [← sum_coe_sort, ← sum_coe_sort J.S, Int.cast_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [← hos, sent, padWith_coe, hp]; rfl
  rw [show (fun n : Fin J.B.K => if (Γ.row J.B.row).InWindow (∑ j ∈ J.S, P.u (J.B.number b n) j + (∑ i, θ i n : ℤ)) then (chosen g J P y n).map (n, ·) else none) =
    fun n : Fin J.B.K => if (Γ.row J.B.row).InWindow (∑ j ∈ J.S, os j n) then (chosen g J P y n).map (n, ·) else none from funext fun n => by
      cases hp : chosen g J P y n with
      | none => simp
      | some p => rw [total n hp]]
  cases hf : (List.finRange J.B.K).findSome? fun n : Fin J.B.K => if (Γ.row J.B.row).InWindow (∑ j ∈ J.S, os j n) then (chosen g J P y n).map (n, ·) else none with
  | none => exact Coupled.pure (.inr ⟨rfl, w, vw, hI, fun i hi => (hs ⟨i, hi⟩).next⟩)
  | some x =>
  obtain ⟨n, p⟩ := x
  obtain ⟨m, -, hm⟩ := List.exists_of_findSome?_eq_some hf
  split_ifs at hm with win
  obtain ⟨p', hp, eq⟩ := Option.map_eq_some_iff.1 hm
  cases eq
  dsimp only [Option.bind_some]
  have own (i : J.S) : os i n = P.u (J.B.number b n) i + θ i n := by rw [← hos, sent, padWith_coe, hp]; rfl
  -- Prove
  obtain ⟨ok, hok⟩ : ∃ ok : J.S → Prop, ∀ i, ok i = (P.e i (J.B.number b n)).1.Proves (Γ.row J.B.row) (P.ω (J.B.number b n) i) p.c (y i n).1.1 (θ i n) := ⟨_, fun _ => rfl⟩
  simp only [finish, ← hok]
  refine round_skip ((D.round (.prove J.id b n (os · n)) trivial s w vw hI fun i => (hs i).1).trans
    (sweep_prove D hI hb (fun i => ⟨hos i ▸ hs i, hd i⟩)
    (by rw [padWith_coe, hp]; rfl) (fit_of_pick hp) own win hok)) ?_ ?_
  · rintro r s i ⟨⟨_, w⟩, ⟨rfl, vw, -⟩, hs, hI⟩ no
    obtain ⟨_, e, rfl, -⟩ := hs i
    rw [if_neg fun all => by rw [show r i = _ from e, if_pos (all i)] at no; cases no]
    exact Coupled.pure (.inr ⟨rfl, w, vw, hI, fun i hi => let ⟨_, _, _, a, _⟩ := hs ⟨i, hi⟩; a.next⟩)
  clear hs hd hI vw e e'
  rintro r s _ ⟨⟨_, w⟩, ⟨rfl, vw, heard⟩, hs, hI⟩ all
  choose _ e e' hs hd pr using hs
  replace all (i : J.S) : ok i := not_not.1 fun no => by have := all i; rw [show r i = _ from e i, e' i, if_neg no] at this; cases this
  simp only [all, if_true] at e' hs
  rw [if_pos all]
  -- Answer
  obtain bad | ⟨A', hA, c⟩ := D.answer b hb n ct p.c (os · n) r s w vw hI heard fun i hi =>
    ⟨(e ⟨i, hi⟩).trans (congrArg _ (e' _)), hs ⟨i, hi⟩, pr ⟨i, hi⟩ (all _)⟩
  · exact Cpl.of_left fun r hr _ => .inl (lawWith_inv D.stays _ bad r hr)
  refine round_skip (c.trans (sweep_answer (fun i => ⟨hs i, hd i⟩) hA)) ?_ ?_
  · rintro r s i ⟨⟨_, w⟩, ⟨rfl, -⟩, hs, -⟩ no
    obtain ⟨_, e, rfl, -⟩ := hs i
    rw [show r i = _ from e] at no; cases no
  clear hs hd vw e e' c hA heard
  rintro r s z ⟨⟨_, w'⟩, ⟨rfl, vw⟩, hs, hI'⟩ hz
  choose _ e e' hs using hs
  replace hz (i : J.S) : response g J P i (J.B.number b n) ct p.c (y i n) = z i := by
    have := hz i; rw [show r i = _ from e i, e' i] at this; exact Option.some.inj this
  rw [combine_shift, ← sum_coe_sort, sum_congr rfl fun i _ => (hz i).symm, sum_response row sized size]
  generalize combine _ _ _ _ = o
  cases o <;> exact Coupled.pure (.inr ⟨rfl, w', vw, hI' ▸ hI, fun i hi => (hs ⟨i, hi⟩).next⟩)
theorem Bench.blocks (row : Γ.ρ ∈ rows) (sized : Γ.row J.B.row ∈ rows) (size : #J.S = (Γ.row J.B.row).T') (n : ℕ) {b} (hb : b + n ≤ J.B.blocks) {s} (hs : D.Before b s) :
    Cpl (fun r o => D.Bad r.2 ∨ r.1 = o) (lawWith h ((List.range' b n).firstM (J.block (P.k, P.d.estimate ∅))).run s)
      (blocksLaw g J P (List.range' b n)) := by
  induction n generalizing b s with
  | zero => exact Coupled.pure (.inr rfl)
  | succ n ih =>
    change Cpl _ (lawWith h ((J.block _ b).run >>= _) s) (PMF.bind _ _)
    rw [lawWith_seq]
    refine (D.block row sized size (by omega) hs).bind ?_
    rintro ⟨o, s⟩ _ (bad | ⟨rfl, hs⟩)
    · exact Cpl.of_left fun r hr _ => .inl (lawWith_inv D.stays _ bad r hr)
    cases o
    · exact ih (by omega) hs
    · exact Coupled.pure (.inr rfl)

variable (g J P) in
/-- A host for the coordinator that acts as rounds of steps over a check that follows the plan and never fails. -/
structure Desk (h : (x : Act (scheme Γ)) → σ → PMF (x.Ans × σ)) (Z : Type) where
  A : Party Γ.ρ → Host Γ Z
  I : Z → Prop
  Proved : Z → Claimed Γ → Prop
  View : σ → Both Γ Z → Prop
  Heard : σ → In Γ → (Party Γ.ρ → Option (Said Γ)) → Prop
  serves : ∀ i ∈ J.S, ∀ z, I z → Serves g J P (A i) i z
  prove : ∀ i ∈ J.S, ∀ z, I z → ∀ n < J.B.size, ∀ ct c o r, let ok := (P.e i n).1.Proves (Γ.row J.B.row) (P.ω n i) c r (o - P.u n i)
    ∃ z', A i (.inr (.prove J.id n ct c o r)) z = .pure (decide ok, z') ∧ I z' ∧ (∀ x, Proved z x → Proved z' x) ∧
      (ok → Proved z' (n, i, ct, c, o))
  oracle : ∀ y s, h (.oracle y) s = .pure (g y, s)
  round : ∀ x, Early x → ∀ s w, View s w → I w.2 → (∀ i : J.S, Holds J P i (w.1 i)) →
    Cpl (fun r r' => r.1 = r'.1 ∧ View r.2 r'.2 ∧ Heard r.2 x r.1) (h (.round (.inr x)) s) (sweep A J.S (.inr x) w)
  answer : ∀ b < J.B.blocks, ∀ (n : Fin J.B.K) ct c os y s w, View s w → I w.2 → Heard s (.prove J.id b n os) y →
    (∀ i ∈ J.S, y i = some (.proved ct n c (os i)) ∧ At J P i b (.proved ct n c os) (w.1 i)) → ∃ A' : Party Γ.ρ → Host Γ Z,
      (∀ i ∈ J.S, Hashing g (A' i) w.2 ∧ ∀ j ∈ J.S.erase i, Proved w.2 (J.B.number b n, j, ct, c, os j) →
        A' i (.inr (.check J.id (J.B.number b n, j, ct, c, os j))) w.2 = .pure (true, w.2)) ∧
      Cpl (fun r r' => r.1 = r'.1 ∧ View r.2 r'.2) (h (.round (.inr (.answer J.id b))) s) (sweep A' J.S (.inr (.answer J.id b)) w)
variable (D : Desk g J P h Z)
/-- Block `b` and the later blocks are fresh. -/
def Desk.Before (b : ℕ) (s : σ) : Prop := ∃ w, D.View s w ∧ D.I w.2 ∧ ∀ i ∈ J.S, At J P i b .fresh (w.1 i)

def Desk.bench : Bench g J P h Z :=
  { D with
    Bad _ := False
    stays _ _ f := f.elim
    oracle y s _ _ := D.oracle y s
    prove i hi z a n lt ct c o r _ := by
      obtain ⟨z', e, a', le, pr⟩ := D.prove i hi z a n lt ct c o r
      intro _ y hy
      cases (PMF.mem_support_pure_iff ..).1 (e ▸ hy)
      exact ⟨rfl, a', fun x _ => le x, pr⟩
    answer b lt n ct c os y s w v a heard all :=
      let ⟨A', hA, c⟩ := D.answer b lt n ct c os y s w v a heard fun i hi => ⟨(all i hi).1, (all i hi).2.1⟩
      .inr ⟨A', fun i hi => ⟨(hA i hi).1, fun j hj => (hA i hi).2 j hj (all j (mem_of_mem_erase hj)).2.2⟩, c⟩ }
theorem blocks_cpl (row : Γ.ρ ∈ rows) (sized : Γ.row J.B.row ∈ rows) (size : #J.S = (Γ.row J.B.row).T') (n : ℕ) {b} (hb : b + n ≤ J.B.blocks) {s} (hs : D.Before b s) :
    Cpl (fun r o => r.1 = o) (lawWith h ((List.range' b n).firstM (J.block (P.k, P.d.estimate ∅))).run s)
      (blocksLaw g J P (List.range' b n)) := (D.bench.blocks row sized size n hb hs).imp fun _ _ e => e.resolve_left id

end Glaze.Game.Run
