import Ml87.Glaze.Groups.Proof.Honest.Shown
-- A copy of `Ml87.Glaze.Joined.Proof.Honest.Raised` for keys on small groups.
/-! # The joined form: a false score under fewer verifiers, and under all -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Function Classical JointTest Glaze.Game.Run
open Finset hiding image
variable {Γ : Setting} {α β : Type} (g : Table Γ) (bad : Party Γ.ρ → Prop) (J : Job Γ) (j : Party Γ.ρ) (δ : Score)

/-! ## Steps that check no proof -/
def Unchecked (o : Op Γ) : Prop := ∀ id y, o ≠ .check id y
theorem only_loop {Q : Type} {R : Q → Type} {P : Q → Prop} {n : ℕ} {f : Fin n → Prog Q R β} (h : ∀ i, Only P (f i)) : Only P (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact only_bind (h 0) fun _ => only_bind (ih fun i => h i.succ) fun _ => trivial
theorem only_op {o : Op Γ} (h : Unchecked o := by exact fun _ _ e => by cases e) : Only Unchecked (op o) := ⟨h, fun _ => trivial⟩
theorem control_unchecked (k i run) {x} (hx : Unanswered x) (l : Ledger Γ) : Only Unchecked (control k i run x l) := by
  have map {α β} (f : α → β) {p : Code Γ α} (h : Only Unchecked p) : Only Unchecked (f <$> p) := only_bind h fun _ => trivial
  have members {α} (S d) {f : Party Γ.ρ → Code Γ α} (h : ∀ l, Only Unchecked (f l)) : Only Unchecked (forMembers S d f) := only_loop fun l => by
    split_ifs; exacts [h l, trivial]
  have climb (d p x s) : Only Unchecked (HashTree.climb (fun l r => op (Γ := Γ) (.ora (.sumTree l r))) d p x s) := by
    induction d generalizing p s with
    | zero => trivial
    | succ d ih =>
      cases s with
      | nil => trivial
      | cons y s => exact only_bind (ih ..) fun | none => trivial | some _ => map _ (by split_ifs <;> exact only_op)
  rcases x with t | x
  · cases t <;> trivial
  cases x <;> simp only [control]
  case answer => exact hx.elim
  case join => split_ifs; exacts [only_bind only_op fun _ => by split_ifs <;> trivial, trivial]
  case ready => split; exacts [only_bind only_op fun _ => trivial, trivial]
  case commit => split; split_ifs; exacts [only_bind only_op fun _ => trivial, trivial, trivial]
  case reveal =>
    split; split_ifs
    exacts [only_bind (only_bind only_op fun _ => only_bind only_op fun _ => trivial) fun _ => only_bind only_op fun _ => only_bind only_op fun _ => trivial, trivial, trivial]
  case score =>
    split; split
    exacts [only_bind (only_loop fun _ => only_bind only_op fun _ => by split_ifs; exacts [map _ only_op, trivial]) fun _ => trivial, trivial, trivial]
  case prove =>
    split; split; split_ifs
    · refine only_bind (only_bind (members _ _ fun _ => only_op) fun _ => only_bind only_op fun _ => only_bind only_op fun _ => only_bind (climb ..) fun
        | none => trivial | some _ => map _ only_op) fun _ => only_bind (members _ _ fun _ => only_op) fun _ =>
        only_bind (only_bind (only_loop fun _ => only_op) fun _ => only_bind (only_loop fun _ => map _ only_op) fun _ => trivial) fun _ => ?_
      unfold Option.elim
      split
      · beta_reduce; split_ifs; exacts [map _ only_op, trivial]
      · trivial
    all_goals trivial

/-! ## Hosts -/
/-- The statement with the true score of `j`. -/
def lowered (x : Claimed Γ) : Claimed Γ := if x.who = j then { x with o := x.o - δ } else x
/-- The answers to a cheater, and those to an honest party that checks the proofs in `c` alone. -/
def cheat (i : Party Γ.ρ) : Host Γ (Pools Γ)
  | .inr (.share id n), z => (asks g bad i (.inr (.share id n)) z).map fun r => (r.1.map fun E => if i = j then E + δ else E, r.2)
  | .inr (.prove id x r), z => asks g bad i (.inr (.prove id (lowered j δ x) r)) z
  | .inr (.check id x), z => asks g bad i (.inr (.check id (lowered j δ x))) z
  | y, z => asks g bad i y z
def thin (c : Sid → Claimed Γ → Prop) (i : Party Γ.ρ) : Host Γ (Pools Γ)
  | .inr (.check id x), z => if c id x then asks g bad i (.inr (.check id x)) z else .pure (true, z)
  | y, z => asks g bad i y z
theorem law_raising (i) (p : Calls Γ α) (z) : lawWith (asks g bad i) (raising j i δ p) z = lawWith (cheat g bad j δ i) p z := by
  rw [raising, lawWith_via]
  refine congrArg (lawWith · p z) (funext₂ ?_)
  rintro (y | y) z
  · exact lawWith_call ..
  · cases y <;> simp only [ask, lawWith_map, lawWith_call, cheat, lowered]
/-- The steps of a party that checks the proofs in `c` alone. -/
def sparing (c : State Γ → Sid → Claimed Γ → Prop) : Codes (scheme Γ) := fun i x _ s => (fun r => ((r.1.1, []), s.1, r.1.2, r.2)) <$> (control s.1 i 0 x s.2.1).serve (fun
  | .check id y, v => if c s id y then operate s.1 i (.check id y) v else pure (true, v)
  | y, v => operate s.1 i y v) s.2.2
theorem thin_same (c i) {p : Calls Γ α} (h : Only (fun y => ∀ id x, y ≠ .inr (.check id x)) p) (z) : lawWith (thin g bad c i) p z = lawWith (asks g bad i) p z :=
  Cpl.eq ((cpl_run (Rel := Eq) (by
    rintro (y | y) z _ ok rfl
    · exact (Cpl.self _).imp fun _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl⟩
    · cases y <;> first | exact (ok _ _ rfl).elim | exact (Cpl.self _).imp fun _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl⟩) p h rfl).imp fun _ _ e => Prod.ext e.1 e.2)
theorem under_thin (c i k) {o : Op Γ} (h : Unchecked o) (u) : under (thin g bad c i) (operate k i) o u = under (asks g bad i) (operate k i) o u := by
  have a {y : (Bytes ⊕ Ora Γ) ⊕ Ask Γ} (h : ∀ id x, y ≠ .inr (.check id x)) : Only (fun y => ∀ id x, y ≠ .inr (.check id x))
    (call (R := Two (Hashes Γ) Ask.Ans) y) := ⟨h, fun _ => trivial⟩
  have s {α} (l : PMF α) : Only (fun y => ∀ id x, y ≠ .inr (.check id x)) (sample l : Calls Γ α) := fun _ _ => trivial
  refine congrArg _ (thin_same g bad c i ?_ _)
  cases o <;> simp only [operate, masks, forMembers, ← bind_pure_comp, ask, ora]
  case check => exact (h _ _ rfl).elim
  all_goals repeat' first | exact True.intro | split | exact s _ | refine only_loop fun _ => ?_ | refine only_bind ?_ fun _ => ?_ | (refine a fun _ _ e => ?_; cases e)
theorem step_sparing (c i x s z) : (lawWith (asks g bad i) (sparing c i x () s) z).map (fun r => (r.1.1.1, r.1.2, r.2)) = step (thin g bad (c s) i) i x s z := by
  simp only [sparing, step, lawWith_map, lawWith_serve', PMF.map_comp]
  refine congrArg (fun h => PMF.map _ (lawWith h _ _)) (funext₂ fun o u => ?_)
  cases o
  case check id y =>
    simp only [under, operate, lawWith_map, ask, lawWith_call, thin]
    split_ifs
    · simp only [lawWith_map, lawWith_call]
    · simp only [lawWith_pure, PMF.pure_map]
  all_goals exact (under_thin g bad _ i _ (fun _ _ e => by cases e) u).symm
theorem step_thin (c i) {x} (hx : Unanswered x) (s z) : step (thin g bad c i) i x s z = step (asks g bad i) i x s z :=
  congrArg _ (Cpl.eq ((cpl_run (Rel := Eq) (by
    rintro o u _ ok rfl
    exact under_thin g bad c i _ ok u ▸ (Cpl.self _).imp fun _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl⟩) _ (control_unchecked _ _ _ hx _) rfl).imp fun _ _ e => Prod.ext e.1 e.2))

/-! ## The run -/
variable (c : Party Γ.ρ → State Γ → Sid → Claimed Γ → Prop)
/-- The code of all parties, and their hosts before Answer. -/
def mixed : Codes (scheme Γ) := fun i => if bad i then fun x u s => raising j i δ (own Γ i x u s) else sparing (c i) i
def hosts (i : Party Γ.ρ) : Host Γ (Pools Γ) := if bad i then cheat g bad j δ i else asks g bad i
theorem mixed_round (x w) : host g bad J (mixed bad j δ c) (.round x) w = sweep (fun i => if bad i then cheat g bad j δ i else thin g bad (c i (w.1 i)) i) J.S x w :=
  direct_sweep g bad J w fun i z => by
    unfold mixed
    split_ifs
    exacts [by rw [law_raising, step_eq], step_sparing ..]
theorem mixed_early {x} (hx : Unanswered x) (w) : host g bad J (mixed bad j δ c) (.round x) w = sweep (hosts g bad j δ) J.S x w :=
  direct_sweep g bad J w fun i z => by
    unfold mixed hosts
    split_ifs
    exacts [by rw [law_raising, step_eq], (step_sparing ..).trans (step_thin g bad _ i hx ..)]
theorem starts_mixed : Starts g bad J (mixed bad j δ c) := ⟨_, fun i x z o => by
  unfold hosts
  split_ifs
  · cases x <;> first | rfl | exact o.elim
  · rfl, fun _ => mixed_early g bad J j δ c⟩
variable (L : Party Γ.ρ → Party Γ.ρ → Prop)
/-- The plan in which `j` holds the raised shares. The checks pass if no honest member checks `j`. -/
def raisedPlan (P : Plan Γ) : Plan Γ :=
  { P with u n i := if i = j ∧ n < J.B.size then P.u n i + δ else P.u n i, checked := ∀ i ∈ J.S, ¬ bad i → j ∈ before J.S i → ¬ L i j }
variable {g bad J j δ c L} {P : Plan Γ}
theorem lowered_other {x : Claimed Γ} (h : x.who ≠ j) : lowered j δ x = x := if_neg h
theorem hosts_other {i} {x : Ask Γ} (h : x matches .spin .. | .link ..) (z) : hosts g bad j δ i (.inr x) z = asks g bad i (.inr x) z := by
  unfold hosts
  split_ifs
  · cases x <;> first | rfl | cases h
  · rfl
/-- The check serves the blocks, where `L i l` says that an honest `i` checks the proof of `l`. -/
def raisedBench (evil : bad j) (sees : ∀ i (s : State Γ) t f x, s.2.1.pools J.id = some ⟨J.S, J.B, t, f⟩ → (c i s J.id x ↔ L i x.who))
    (real : ∀ i ∈ J.S, ¬ bad i → L i j → δ ≠ 0) (zero : P.ℓ = 0) (test : ∀ i n, P.test i n = .pure true) :
    Bench g J (raisedPlan bad J j δ L P) (host g bad J (mixed bad j δ c)) (Pools Γ) where
  A := hosts g bad j δ
  I z := ∃ p, z J.id = some p ∧ Follows J P p
  Proved z x := ∃ p, z J.id = some p ∧ p.proved (lowered j δ x) ≠ none ∧ (x.who = j → δ ≠ 0 → p.proved x = none)
  Clear b i z := ∀ p ∈ z J.id, ∀ x : Claimed Γ, x.who = i → b * J.B.K ≤ x.n → p.proved x = none
  View s w := s = w
  later b i z h p hp x e le := h p hp x e (le_trans (Nat.mul_le_mul_right _ b.le_succ) le)
  serves i hi z := fun ⟨p, e, f⟩ => by
    have s := asks_serves (g := g) (bad := bad) e f zero hi
    refine ⟨fun y => by unfold hosts; split_ifs <;> rfl, fun b hb => by rw [hosts_other (by rfl)]; exact s.spin b hb, fun n hn => ?_, fun n hn => by rw [hosts_other (by rfl)]; exact s.link n hn⟩
    unfold hosts
    split_ifs with m
    · simp only [cheat, s.share n hn, PMF.pure_map, Option.map_some, raisedPlan, hn, and_true]
    · simp only [s.share n hn, raisedPlan, hn, and_true, if_neg fun e : i = j => m (e ▸ evil)]
  prove i hi z := fun ⟨p, e, f⟩ b hb clear n ct x o r _ => by
    intro m y
    obtain ⟨o', low, score⟩ : ∃ o', lowered j δ y = ⟨m, i, ct, x, o', 0⟩ ∧ o' - P.u m i = o - (raisedPlan bad J j δ L P).u m i ∧ (i = j → o' = o - δ) := by
      simp only [lowered, y, raisedPlan, zero, Pi.zero_apply, show m < J.B.size from number_lt hb n, and_true]
      split_ifs with h
      exacts [⟨_, rfl, by ring, fun _ => rfl⟩, ⟨_, rfl, rfl, fun f => (h f).elim⟩]
    have call : hosts g bad j δ i (.inr (.prove J.id y r)) z = asks g bad i (.inr (.prove J.id (lowered j δ y) r)) z := by
      unfold hosts
      split_ifs with h
      exacts [rfl, by rw [lowered_other fun e : i = j => h (e ▸ evil)]]
    have apart {x' : Claimed Γ} {c : Prop} [Decidable c] (ne : x' ≠ ⟨m, i, ct, x, o', 0⟩) :
        (if c then update p.proved ⟨m, i, ct, x, o', 0⟩ (some r) else p.proved) x' = p.proved x' := by split_ifs; exacts [update_of_ne ne .., rfl]
    have lt : m < (b + 1) * J.B.K := by rw [add_mul, one_mul]; exact Nat.add_lt_add_left n.2 _
    rw [call, low, asks_prove e f hi hb, show (raisedPlan bad J j δ L P).test i m = _ from test i m, score.1]
    refine Coupled.pure ⟨by rw [decide_eq_true_eq]; exact (and_iff_left rfl).symm, ⟨_, update_self .., f.proved _⟩, fun h => ⟨_, update_self .., by simp [low, of_decide_eq_true h, m], fun h' ne => ?_⟩,
      fun q hq x' who le => ?_, ?_, fun b' l ne h q hq x' who le => ?_⟩
    · exact (apart fun e => ne (by simpa [score.2 h', y] using (congrArg (·.o) e).symm)).trans (clear p e y rfl (Nat.le_add_right ..))
    · cases (update_self ..).symm.trans hq
      exact (apart fun e => by subst e; exact le.not_gt lt).trans (clear p e x' who (le_trans (Nat.mul_le_mul_right _ b.le_succ) le))
    · rintro x' ne ⟨q, e', h, h'⟩
      cases e.symm.trans e'
      exact ⟨_, update_self .., update_proved h, fun a b => (apart fun e => ne (congrArg (·.who) e)).trans (h' a b)⟩
    · cases (update_self ..).symm.trans hq
      exact (apart fun e => ne (who.symm.trans (congrArg (·.who) e))).trans (h p e x' who le)
  oracle _ _ _ _ := rfl
  round x hx s w e _ _ := by
    subst e
    rw [mixed_early g bad J j δ c (by cases x <;> first | trivial | exact hx.elim)]
    exact (Cpl.self _).imp fun r _ e => .inr ⟨e.1 ▸ rfl, e.1 ▸ rfl, trivial⟩
  answer b hb n ct x os ls _ _ _ y s w e := fun ⟨p, hp, f⟩ _ all => by
    subst e
    refine .inr ⟨fun i => if bad i then cheat g bad j δ i else thin g bad (c i (s.1 i)) i, fun i l => decide ¬ (¬ bad i ∧ l = j ∧ L i j), fun i hi => ⟨fun y => by dsimp only; split_ifs <;> rfl, ⟨0, ?_⟩, fun l hl => ?_⟩, ?_,
      by rw [mixed_round]; exact (Cpl.self _).imp fun r _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl⟩⟩
    · rw [sum_eq_zero fun l hl => (all l hl).2.1.trans (by simp [raisedPlan, zero])]
      dsimp only
      split_ifs <;> exact asks_link hp f (number_lt hb n)
    · obtain ⟨q, e, low, true⟩ := (all l (mem_filter.1 hl).1).2.2.2
      obtain ⟨-, _, pool, -⟩ := (all i hi).2.2.1
      cases hp.symm.trans e
      dsimp only
      split_ifs with m
      · simp only [cheat, asks_check hp, ne_eq, low, m, not_true, false_and, not_false_eq_true]
      · simp only [thin, sees i _ _ _ _ pool, asks_check hp]
        by_cases e : l = j
        · subst e
          split_ifs with look
          exacts [by simp [true rfl (real i hi m look), m, look], by simp [look]]
        · rw [lowered_other e] at low
          simp [low, e]
    · simp only [raisedPlan, decide_eq_true_eq, not_and]
      exact ⟨fun h i hi l hl good e => h i hi good (e ▸ hl), fun h i hi good hl => h i hi j hl good rfl⟩
/-- The blocks from a start. -/
theorem raised_blocks (evil : bad j) (sees : ∀ i (s : State Γ) t f x, s.2.1.pools J.id = some ⟨J.S, J.B, t, f⟩ → (c i s J.id x ↔ L i x.who))
    (real : ∀ i ∈ J.S, ¬ bad i → L i j → δ ≠ 0) (row : Γ.OnLines) (size : #J.S = J.B.line.T') (k d K) (hdl : Groups.Dealt d) :
    Ends g bad J k d K (mixed bad j δ c) Eq fun e ω u => blocksLaw g J (raisedPlan bad J j δ L (planOf J k d K 0 (fun _ => untested) e ω u 0)) (List.range J.B.blocks) := by
  intro e ω u t st z p hs hp clear f
  have same (l) : blocksLaw g J (raisedPlan bad J j δ L (planOf J k d K 0 (fun _ => untested) e ω u 0)) l =
      blocksLaw g J (raisedPlan bad J j δ L (planOf J k d K t (fun _ => untested) e ω u 0)) l := by
    induction l with
    | nil => rfl
    | cons b l ih => rw [blocksLaw, blocksLaw, ih]; rfl
  beta_reduce
  rw [same]
  refine ((raisedBench evil sees real rfl (untested_test row K t e ω u 0)).blocks row hdl size ⟨_, rfl, ⟨p, hp, f _⟩, fun i hi => ⟨?_, fun q hq x _ _ => ?_⟩⟩).imp
    fun _ _ e => e.resolve_left id
  · obtain ⟨h, a⟩ := (hs ⟨i, hi⟩).at (fun _ => untested) ω u 0 True
    exact ⟨⟨h.pub, h.approved, h.key, h.pair, h.listed⟩, a⟩
  · cases hp.symm.trans hq
    exact congrFun clear x

theorem fewerPass : FewerPass := fun Γ J C j δ row fits hj evil blind => And.left <| law_of_fixed _ _ fun g => by
  let c (i : Party Γ.ρ) (s : State Γ) (id) (y : Claimed Γ) := ∃ p ∈ s.2.1.pools id, y.who ∈ nearer p.set i
  let tr : (x : Act (scheme Γ)) → Prog (Act (sparse Γ)) Act.Ans x.Ans := fun
    | .oracle x => call (Q := Act (sparse Γ)) (.oracle x) | .net x => call (Q := Act (sparse Γ)) (.net x) | .round x => call (Q := Act (sparse Γ)) (.round x)
  have later {α} {p : Prog (Act (scheme Γ)) Act.Ans α} (h : Only (Later (Sent J)) p) : Only (Later fun _ => True) (p.via tr) := only_via h fun
    | .oracle _, _ | .net _, _ => ⟨trivial, fun _ => trivial⟩
    | .round _, h => ⟨⟨trivial, h.2⟩, fun _ => trivial⟩
  have play := play_cpl (𝒮 := sparse Γ) g (.static fun c => c.T - 1) C (S := J.S) (code := fun i x u s => raising j i δ ((scheme Γ).step i 0 x u s))
    (code' := mixed (· ∈ C) j δ c) (fun i => by
      unfold mixed sparing
      congr
      funext x u s
      congr
      funext o v
      cases o <;> first | rfl | (dsimp only; congr)) (ok := fun _ _ => True) (fun _ _ _ _ _ _ => trivial) (fun pub => (J.lead pub).run.via tr) fun pub =>
      (led_lead pub).imp later fun ⟨x, k, e, _, l⟩ => ⟨x, fun y => (k y).via tr, by rw [e]; rfl, trivial, fun y => later (l y)⟩
  have law (k d K) : afterStart J d (fun e ω u => blocksLaw g J (raisedPlan (· ∈ C) J j δ (fun i l => l ∈ nearer J.S i) (planOf J k d K 0 (fun _ => untested) e ω u 0))
      (List.range J.B.blocks)) = poolLaw g J k d (fun _ => untested) δ := by
    rw [← afterStart_tail row fits.1]
    refine congrArg _ (funext₃ fun e ω u => ?_)
    rw [show (fun n => ∑ i ∈ J.S, u n i + (δ : Score)) = fun n => ∑ i ∈ J.S, if i = j then u n i + δ else u n i from funext fun n => by
      rw [← add_sum_erase _ _ hj, ← add_sum_erase _ _ hj, if_pos rfl, sum_congr rfl fun i hi => if_neg (ne_of_mem_erase hi), add_right_comm], ← blocksLaw_tail g J k d _ K 0 e ω _ 0]
    simp only [raisedPlan, planOf]
    congr
    · funext n i
      by_cases lt : n < J.B.size <;> simp [padWith, lt]
    · exact eq_true fun i hi good _ => blind i (mem_sdiff.2 ⟨hi, good⟩)
  refine (fixed_map g _ _).trans ?_
  rw [← setup_law _ _ (fun x => lawWith (host g (· ∈ C) J (mixed (· ∈ C) j δ c)) (J.lead x.1).run x.2) fun k d K hdl => law k d K ▸
    lead_cpl row fits (starts_mixed ..) (raised_blocks evil (fun _ _ _ _ _ e => by simp [c, e]) (fun i hi good look => (blind i (mem_sdiff.2 ⟨hi, good⟩) look).elim) row fits.1 k d K hdl)]
  refine (Cpl.map_eq (f' := fun a => (a.1.1, a.2)) (play.imp fun _ _ e => by rw [e.1, e.2.1])).trans ?_
  simp only [PMF.map_bind, PMF.map_comp, lawWith_via]
  refine congrArg _ (funext fun x => congrArg (fun h => PMF.map _ (lawWith h _ _)) (funext₂ fun y w => ?_))
  have : desk (𝒮 := sparse Γ) g (· ∈ C) = desk (𝒮 := scheme Γ) g (· ∈ C) := funext₂ fun i y => by cases y <;> rfl
  cases y <;> refine (lawWith_call ..).trans ?_
  iterate 2 rfl
  simp only [host, direct]
  unfold turnAt turn
  rw [this]
theorem ringCatches : RingCatches := fun Γ J C j δ row fits hj evil few real => And.left <| zero_of_fixed _ _ fun g => by
  have play := play_cpl g (.static (S := scheme Γ) fun c => c.T - 1) C (S := J.S) (code := fun i x u s => raising j i δ ((scheme Γ).step i 0 x u s))
    (code' := mixed (· ∈ C) j δ fun _ _ _ _ => True) (fun i => by
      unfold mixed sparing
      congr
      funext x u s
      simp only [if_true]
      congr
      funext o
      cases o <;> rfl) (ok := fun _ => Sent J) (fun _ _ _ _ _ _ => trivial) _ led_lead
  obtain ⟨i, hi, near⟩ := (ringExact Γ J.S (by have := card_pos.2 ⟨j, evil⟩; omega) ((lines_signers _ (row.2 _)).2.1.trans fits.1.ge) j hj).1 C few evil
  have none : Cpl (fun r _ => r.2 = none) ((fixed g (scheme Γ).setup).bind fun x =>
      (lawWith (host g (· ∈ C) J (mixed (· ∈ C) j δ fun _ _ _ _ => True)) (J.lead x.1).run x.2).map fun r => (x.1, r.1)) (.pure ()) := by
    change Cpl _ (PMF.bind (PMF.bind _ fun a => PMF.bind _ fun d => PMF.bind _ fun K => PMF.pure _) _) _
    simp only [PMF.bind_bind, PMF.pure_bind]
    refine Cpl.draw_left _ fun a _ => Cpl.draw_left _ fun d hd => Cpl.draw_left _ fun K _ => Cpl.map_left (((lead_cpl row fits (starts_mixed ..)
      (raised_blocks (L := fun _ _ => True) evil (fun _ _ _ _ _ _ => .rfl) (fun _ _ _ _ => real) row fits.1 _ d K (dealt_of hd))).trans (Cpl.of_left (Rel := fun o _ => o = none) ?_)).imp
      fun _ _ ⟨_, e, e'⟩ => e.trans e')
    intro o ho _
    simp only [afterStart, PMF.mem_support_bind_iff] at ho
    obtain ⟨_, -, _, -, _, -, ho⟩ := ho
    refine blocksLaw_unchecked g J _ (fun h => ?_) _ o ho
    exact h i (mem_sdiff.1 hi).1 (mem_sdiff.1 hi).2 near trivial
  rw [PMF.apply_eq_zero_iff, Model.game, mem_support_fixed_bind]
  rintro ⟨r, hr, win⟩
  obtain ⟨_, _, e, e'⟩ := (play.trans none).support hr
  exact (((PMF.mem_support_pure_iff ..).1 win).mp trivial) (e.1.trans e')

end Glaze.Game.Joined.Run
