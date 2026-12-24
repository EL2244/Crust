import Ml87.Glaze.Groups.Proof.Honest.Early
import Ml87.Glaze.Groups.Proof.Honest.Plain
import Ml87.Glaze.Groups.Proof.Honest.Correct
-- A copy of `Ml87.Glaze.Joined.Proof.Honest.Runs` for keys on small groups.
/-! # The honest run of the joined form over the ideal check -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Subgaussian Function Classical JointTest Glaze.Game.Run
open Finset hiding image pi
variable {Γ : Setting} {β : Type} (g : Table Γ) (bad : Party Γ.ρ → Prop) (J : Job Γ) (P : Plan Γ)

abbrev host (code : Codes (scheme Γ)) := direct (𝒮 := scheme Γ) g bad code J.S
/-- The code of the scheme. -/
abbrev own (Γ : Setting) : Codes (scheme Γ) := ((scheme Γ).step · 0)
abbrev asks (i : Party Γ.ρ) : Host Γ (Pools Γ) := desk (𝒮 := scheme Γ) g bad i
/-- A round of any code whose steps are the steps of the scheme over the hosts `A`. -/
theorem direct_sweep {code A x} (w : Both Γ (Pools Γ))
    (h : ∀ i z, (lawWith (asks g bad i) (code i x () (w.1 i)) z).map (fun r => (r.1.1.1, r.1.2, r.2)) = step (A i) i x (w.1 i) z) :
    host g bad J code (.round x) w = sweep A J.S x w := by
  refine Cpl.eq ((cpl_each₂ _ (stepAt A J.S x) (fun k u u' => u = u' ∧ ∀ j : Party Γ.ρ, k ≤ j → u.1 j = w.1 j) ?_ ⟨rfl, fun _ _ => rfl⟩).imp fun _ _ e => Prod.ext e.1 e.2.1)
  rintro i u _ ⟨rfl, old⟩
  unfold turnAt stepAt turn
  split_ifs
  · rw [old i le_rfl, ← h, PMF.map_comp]
    refine Coupled.map (Cpl.draw_left _ fun _ _ => (Cpl.self _).imp ?_)
    rintro r _ ⟨rfl, -⟩
    exact ⟨rfl, rfl, fun j hj => (update_of_ne (fun e => by subst e; omega) ..).trans (old j (by omega))⟩
  · exact Coupled.pure ⟨rfl, rfl, fun j hj => old j (by omega)⟩
theorem host_round (x w) : host g bad J (own Γ) (.round x) w = sweep (asks g bad) J.S x w := direct_sweep g bad J w fun _ _ => step_eq ..
variable {g bad}
theorem asks_pool {i} {x : Ask Γ} {z : Pools Γ} {p} (h : poolFor z x = some p) :
    asks g bad i (.inr x) z = (served g p (some i) x).map fun r => (r.1, update z x.pool (some r.2)) :=
  (fixed_check g _ x z).trans (by rw [h]; rfl)
/-- The pool follows the plan, with links of zero. -/
structure Follows (p : Pool Γ) : Prop where
  made : Made J.S J.B p
  links : p.links = some 0
  entries : ∀ i ∈ J.S, ∀ n < J.B.size, (p.entries i).bind (· n) = some ⟨(P.e i n).1, 0, 0⟩
  spins : ∀ b < J.B.blocks, p.spins b = some (P.ω b)
  shares : ∀ n < J.B.size, p.shares n = some (P.u n)
variable {J P} {z : Pools Γ} {p : Pool Γ} {i : Party Γ.ρ} (e : z J.id = some p)
include e
theorem asks_check (x) : asks g bad i (.inr (.check J.id x)) z = .pure (decide (p.proved x ≠ none), z) := by
  rw [asks_pool (poolFor_some e)]; simp [served, Pool.serve, PMF.pure_map, Ask.pool, ← e]
variable (f : Follows J P p)
include f
theorem asks_link {n} (lt : n < J.B.size) : asks g bad i (.inr (.link J.id (n / 4))) z = .pure (some (0, 0), z) := by
  obtain ⟨-, order, -, t, lam, toss⟩ := f.made
  rw [asks_pool (poolFor_some e)]
  simp [served, Pool.serve, toss, f.links, order, quartet_lt lt, PMF.pure_map, Ask.pool, ← e, Pool.link, linkOf]
theorem asks_serves (zero : P.ℓ = 0) (hi : i ∈ J.S) : Serves g J P (asks g bad i) i z := by
  obtain ⟨-, order, joined, t, lam, toss⟩ := f.made
  refine ⟨fun _ => rfl, fun b lt => ⟨P.ω b, ?_, rfl⟩, fun n lt => ?_, fun n lt => ⟨_, asks_link e f lt, by rw [zero]; rfl⟩⟩ <;> rw [asks_pool (poolFor_some e)]
  · simp only [served, Pool.serve]
    rw [if_pos ⟨by simp [toss], order ▸ lt⟩]
    simp [fixed_map, fixed_cell, cellLaw, f.spins b lt, PMF.pure_map, Ask.pool, ← e]
  · simp only [served, Pool.serve, toss, Option.elim_some]
    rw [if_pos ⟨joined ▸ hi, order ▸ lt⟩]
    simp [fixed_map, fixed_cell, cellLaw, f.shares n lt, PMF.pure_map, Ask.pool, ← toss, ← e]
theorem asks_prove (hi : i ∈ J.S) {b} (hb : b < J.B.blocks) (n : Fin J.B.K) (ct x o r) :
    let m := J.B.number b n; let ok := (P.e i m).1.Proves J.B.line ((P.ω b i).at n) x.2 r (o - P.u m i)
    asks g bad i (.inr (.prove J.id ⟨m, i, ct, x, o, 0⟩ r)) z =
      .pure (decide ok, update z J.id (some { p with proved := if ok then update p.proved ⟨m, i, ct, x, o, 0⟩ (some r) else p.proved })) := by
  obtain ⟨set, order, joined, t, lam, toss⟩ := f.made
  have lt := number_lt hb n
  intro m ok
  rw [asks_pool (poolFor_some e)]
  simp only [served, Pool.serve, toss, Option.elim_some]
  rw [if_pos ⟨trivial, set ▸ hi, order ▸ lt⟩]
  simp [fixed_bind, fixed_cell, cellLaw, order, m, number_div, number_mod, f.spins b hb, f.shares _ lt, f.entries i hi _ lt, f.links, joined, hi, PMF.pure_map, Ask.pool, ok, ← toss]
omit e f
theorem Follows.proved (f : Follows J P p) (x) : Follows J P { p with proved := x } := ⟨f.made, f.links, f.entries, f.spins, f.shares⟩
theorem update_proved {x y : Claimed Γ} {r} {c : Prop} [Decidable c] (h : p.proved x ≠ none) : (if c then update p.proved y (some r) else p.proved) x ≠ none := by
  split_ifs
  · rw [update_apply]; split_ifs; exacts [nofun, h]
  · exact h
variable (g bad J P)
/-- The ideal check serves the blocks. -/
def ideal (zero : P.ℓ = 0) (test : ∀ i n, P.test i n = .pure true) (ok : P.checked) : Bench g J P (host g bad J (own Γ)) (Pools Γ) where
  A := asks g bad
  I z := ∃ p, z J.id = some p ∧ Follows J P p
  Proved z x := ∃ p, z J.id = some p ∧ p.proved x ≠ none
  View s w := s = w
  serves i hi z := fun ⟨p, e, f⟩ => asks_serves e f zero hi
  prove i hi z := fun ⟨p, e, f⟩ b hb _ n ct x o r _ => by
    intro m y
    rw [show y = ⟨m, i, ct, x, o, 0⟩ by simp only [y, zero, Pi.zero_apply], asks_prove e f hi hb, test]
    refine Coupled.pure ⟨by simp [m], ⟨_, update_self .., f.proved _⟩, fun h => ⟨_, update_self .., by simp [of_decide_eq_true h, m]⟩, trivial, ?_, fun _ _ _ => id⟩
    rintro x - ⟨q, e', h⟩
    cases e.symm.trans e'
    exact ⟨_, update_self .., update_proved h⟩
  oracle _ _ _ _ := rfl
  round x _ s w e _ _ := by subst e; rw [host_round]; exact (Cpl.self _).imp fun r _ e => .inr ⟨e.1 ▸ rfl, e.1 ▸ rfl, trivial⟩
  answer b hb n ct x os ls _ _ _ y s w e := fun ⟨p, hp, f⟩ _ all => .inr ⟨asks g bad, fun _ _ => true, fun i _ => ⟨fun _ => rfl,
      ⟨0, by rw [asks_link hp f (number_lt hb n), sum_eq_zero fun j hj => (all j hj).2.1.trans (by rw [zero]; rfl)]⟩, fun j hj =>
      let ⟨_, e, h⟩ := (all j (mem_filter.1 hj).1).2.2.2; by rw [asks_check e, decide_eq_true h]⟩, by simp [ok],
    by subst e; rw [host_round]; exact (Cpl.self _).imp fun r _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl⟩⟩

variable (k : Public) (d : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32)
/-- The party has approved the message, and holds its part of the deal. -/
structure Approved (i : Party Γ.ρ) (s : State Γ) : Prop where
  pub : s.1 = k
  approved : s.2.1.approved 0 = some J.M
  key : s.2.2.key = d.heldBy i
  pair : s.2.2.pair = fun l => K (min i l) (max i l)
/-- The coordinator after the approval, and its blocks. -/
abbrev inTurn (pub : Public × Pair) : Lead (scheme Γ) Sig := (List.range J.B.blocks).firstM (J.block pub)
def later (pub : Public × Pair) : Lead (scheme Γ) Sig := do
  let done : Said Γ → Option Unit := fun | .done => some () | _ => none
  let _ ← J.round (.inr (.join J.id J.S J.B)) done
  act (𝒮 := scheme Γ) (.net (.toss J.id 0 0))
  act (𝒮 := scheme Γ) (.net (.name J.id 0))
  let _ ← J.round (.inr (.ready J.id)) done
  inTurn J pub
/-- The pool, or the pool that the first call to join makes. -/
def cur (z : Pools Γ) : Pool Γ := (z J.id).getD { set := J.S, order := J.B }
def Entered (i : Party Γ.ρ) (e : Fin J.B.size → Item) (r : Said Γ) (s : State Γ) (z : Pools Γ) : Prop :=
  z J.id ≠ none ∧ i ∈ (cur J z).joined ∧ r = .done ∧ Approved J k d K i s ∧ s.2.1.pools J.id = some { set := J.S, order := J.B } ∧
    (∀ n, s.2.2.listed (J.id, n) = numbered e n) ∧ (cur J z).entries i = some fun n => (numbered e n).map fun x => ⟨x.1, 0, 0⟩
def Blank (z : Pools Γ) : Prop := ∃ j e, j ⊆ J.S ∧ cur J z = { set := J.S, order := J.B, joined := j, entries := e }
/-- The calls of the steps before the blocks, and hosts that answer them as the check does. -/
def Opening : Ask Γ → Prop | .join .. | .enter .. | .tag _ => True | _ => False
def Opens (A : Party Γ.ρ → Host Γ (Pools Γ)) : Prop := ∀ i x z, Opening x → A i (.inr x) z = asks g bad i (.inr x) z
theorem sweep_join {A} (opens : Opens g bad A) (size : #J.S = J.B.line.T') (few : J.B.size < 2 ^ 17) (ls : Γ.Δ.listed J.S J.B.row) {st : Party Γ.ρ → State Γ}
    (hs : ∀ i : J.S, Approved J k d K i (st i) ∧ (st i).2.1.pools J.id = none) :
    Cpl (fun r e => (∀ i : J.S, ∃ y, r.1 i = some y ∧ Entered J k d K i (e i) y (r.2.1 i) r.2.2) ∧ Blank J r.2.2)
      (sweep A J.S (.inr (.join J.id J.S J.B)) (st, fun _ => none)) (entries J d) := by
  refine (sweep_cpl (A := A) (x := .inr (.join J.id J.S J.B))
    (fun i : J.S => each _ fun _ => listed (Γ.Δ.shape J.B.row (Γ.Δ.rest d J.S i)))
    (fun i s z => (Approved J k d K i s ∧ s.2.1.pools J.id = none) ∧ i.1 ∉ (cur J z).joined ∧ (cur J z).entries i = none)
    (fun i => Entered J k d K i) (Blank J)
    (fun i z z' => z' J.id ≠ none ∧ ∀ j, j ≠ i.1 → (j ∈ (cur J z').joined ↔ j ∈ (cur J z).joined) ∧ (cur J z').entries j = (cur J z).entries j)
    (fun i s z ⟨j, en, sub, a⟩ q => ?_) (fun i j s z z' ne le => ?_) (w := (st, fun _ => none)) ⟨∅, _, empty_subset _, rfl⟩
    (fun i => ⟨hs i, notMem_empty _, rfl⟩) :)
  · have pf : poolFor z (.join J.id J.S J.B) = some (cur J z) := by
      simp only [poolFor, cur, eq_true size, few, and_self, if_true]; cases z J.id <;> rfl
    rw [step_join q.1.2 i.2 ls, opens _ _ _ (by trivial), asks_pool pf]
    rw [a] at q
    simp only [served, Pool.serve, a]
    rw [if_pos ⟨trivial, trivial, i.2, q.2⟩]
    simp only [if_true, Pg.pure_eq, fixed_ret, PMF.pure_map, PMF.pure_bind, q.1.1.key, rest_heldBy, Ask.pool]
    refine (Cpl.self _).bind_left ?_
    rintro e _ ⟨rfl, -⟩
    have c (p) : cur J (update z J.id (some p)) = p := by simp [cur]
    erw [opens _ _ _ (by trivial), asks_pool (x := .enter J.id _) (poolFor_some (update_self ..))]
    simp only [served, Pool.serve, i.2, show en i = none from q.2.2, and_self, if_true, Pg.pure_eq, fixed_ret, PMF.pure_map, Ask.pool, update_idem]
    exact Coupled.pure ⟨⟨by simp, by simp [c], rfl, ⟨q.1.1.pub, q.1.1.approved, rfl, q.1.1.pair⟩, update_self .., fun n => if_pos rfl, by simp [c]⟩,
      ⟨_, _, insert_subset i.2 sub, c _⟩, by simp, fun j ne => by simp [c, ne]⟩
  · have := le.2 j fun e => ne (Subtype.ext e).symm
    exact ⟨fun q => ⟨q.1, this.1.not.2 q.2.1, this.2 ▸ q.2.2⟩, fun e y q => ⟨le.1, this.1.2 q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1, this.2 ▸ q.2.2.2.2.2.2⟩⟩
/-- The state of a member when the blocks begin. -/
def Seated (t : Dig) (i : Party Γ.ρ) (e : Fin J.B.size → Item) (s : State Γ) : Prop :=
  Approved J k d K i s ∧ s.2.1.pools J.id = some { set := J.S, order := J.B, tag := some t } ∧ ∀ n, s.2.2.listed (J.id, n) = numbered e n
variable {J k d K} in
theorem Seated.at {t} {e : Entries J} {i : J.S} {s} (h : Seated J k d K t i (e i) s) (τ ω u ℓ c) : At J { planOf J k d K t τ e ω u ℓ with checked := c } i 0 .fresh s :=
  ⟨⟨h.1.pub, h.1.approved, h.1.key, h.1.pair, fun n lt => by simp [h.2.2, planOf, numbered, padWith, lt]⟩, _, h.2.1, rfl, fun _ _ => rfl⟩
def Unanswered : Command (types Γ) ⊕ In Γ → Prop | .inr (.answer ..) => False | _ => True
/-- The code acts as the scheme before the blocks. -/
def Starts (code : Codes (scheme Γ)) : Prop := ∃ A, Opens g bad A ∧ ∀ x, Unanswered x → ∀ w, host g bad J code (.round x) w = sweep A J.S x w
/-- What the blocks give, from each start with the entries `e`, the tosses `ω` and the shares `u`. -/
def Ends (code : Codes (scheme Γ)) (Rel : Option Sig → β → Prop) (q : Entries J → Spins J → (Fin J.B.size → Party Γ.ρ → Score) → PMF β) : Prop :=
  ∀ e ω u t st (z : Pools Γ) p, (∀ i : J.S, Seated J k d K t i (e i) (st i)) → z J.id = some p → p.proved = (fun _ => none) → (∀ τ, Follows J (planOf J k d K t τ e ω u 0) p) →
    Cpl (fun r o => Rel r.1 o) (lawWith (host g bad J code) (inTurn J (k, (0 : Pair))).run (st, z)) (q e ω u)
def afterStart (q : Entries J → Spins J → (Fin J.B.size → Party Γ.ρ → Score) → PMF β) : PMF β :=
  (entries J d).bind fun e => (each _ fun _ => spun _ Γ.R J.B.K).bind fun ω => (each _ fun _ => sharing J.S J.B).bind (q e ω)
variable {g bad J k d K} {code : Codes (scheme Γ)} {Rel : Option Sig → β → Prop} {q} {Qa Qs : ℕ}
theorem nonempty_set (row : Γ.OnLines) (size : #J.S = J.B.line.T') : J.S.Nonempty :=
  card_pos.1 (((lines_signers _ (row.2 _)).1.trans_le (lines_signers _ (row.2 _)).2.1).trans_eq size.symm)
variable (row : Γ.OnLines) (fits : J.Fits Qa Qs) (start : Starts g bad J code) (rest : Ends g bad J k d K code Rel q)
include row fits start rest
theorem later_cpl {st : Party Γ.ρ → State Γ} (hs : ∀ i : J.S, Approved J k d K i (st i) ∧ (st i).2.1.pools J.id = none) :
    Cpl (fun r o => Rel r.1 o) (lawWith (host g bad J code) (later J (k, (0 : Pair))).run (st, fun _ => none)) (afterStart J d q) := by
  obtain ⟨i₀, hi₀⟩ := nonempty_set row fits.1
  obtain ⟨A, opens, start⟩ := start
  rw [later, afterStart]
  -- Join
  refine round_cpl ((start (.inr (.join J.id J.S J.B)) trivial _).symm ▸ sweep_join g bad J k d K opens fits.1 fits.2.1 fits.2.2.2.2 hs) ?_ ?_
  · rintro r w e i ⟨hs, -⟩ no
    obtain ⟨y, hy, -, -, rfl, -⟩ := hs i
    cases read_eq hy no
  rintro r ⟨st, z⟩ e _ ⟨hs, j, en, sub, a⟩ -
  choose _ _ made joined _ ap pool listed entered using hs
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 (made ⟨i₀, hi₀⟩)
  replace hp : z J.id = some p := hp
  simp only [cur, hp, Option.getD_some] at a joined entered
  subst a
  obtain rfl : j = J.S := sub.antisymm fun i hi => joined ⟨i, hi⟩
  -- Toss and links
  rw [run_bind, lawWith_seq]
  change Cpl _ (PMF.bind (PMF.bind (PMF.map _ (fixed g (check none (.toss J.id 0 0) z))) _) _) _
  rw [fixed_check, poolFor_some hp]
  simp only [Option.elim_some, served, Pool.serve]
  rw [if_pos ⟨trivial, fun l hl => by rw [show en l = _ from entered ⟨l, hl⟩]; simp⟩]
  simp only [fixed_map, PMF.map_comp, PMF.bind_map, PMF.bind_bind]
  refine Cpl.draw_left _ ?_
  rintro ⟨t, lam⟩ -
  change Cpl _ (PMF.bind (PMF.pure _) _) _
  rw [PMF.pure_bind, Option.elim_some, run_bind, lawWith_seq, run_act (a := ()) (s' := (st, update z J.id (some
    { set := J.S, order := J.B, joined := J.S, entries := en, tossed := some ⟨t, lam, 0, 0⟩, links := some 0 }))) (by
      dsimp only [Function.comp]
      change PMF.map _ (fixed g (check none (.name J.id 0) _)) = _
      erw [fixed_check, poolFor_some (x := .name J.id 0) (update_self ..)]
      simp [served, Pool.serve, PMF.pure_map, Ask.pool]), PMF.pure_bind, Option.elim_some]
  generalize hz : update z J.id _ = z
  replace hz : z J.id = _ := hz ▸ update_self ..
  -- Ready
  have c := sweep_all (A := A) (x := .inr (.ready J.id)) (fun i s _ => s = st i) (fun i r s _ => r = .done ∧ Seated J k d K t i (e i) s) (· = z)
    (fun _ _ _ => True) (fun i s _ a q => by
      subst a q
      refine ⟨_, step_ready (t := (t, lam)) (pool i) rfl ?_, ⟨rfl, ⟨(ap i).pub, (ap i).approved, (ap i).key, (ap i).pair⟩, update_self .., listed i⟩, rfl, trivial⟩
      rw [opens _ _ _ (by trivial), asks_pool (poolFor_some hz)]; simp [served, Pool.serve, PMF.pure_map, Ask.pool, ← hz]) (fun _ _ _ _ _ _ _ => ⟨id, fun _ => id⟩) (w := (st, z)) rfl fun _ => rfl
  rw [← start _ (by trivial)] at c
  refine round_skip c ?_ ?_
  · rintro r w i ⟨hs, -⟩ no
    obtain ⟨y, hy, rfl, -⟩ := hs i
    cases read_eq hy no
  rintro r ⟨st, _⟩ _ ⟨hs, rfl⟩ -
  -- Blocks
  refine Coupled.of_map (f := Prod.fst) (g := id) (Rel := Rel) ?_
  rw [PMF.map_id, direct_early g (id := J.id) _ withSpins (spins_early g J.B.blocks) _ _ _ _ _ ⟨_, hz, rfl, rfl, rfl, _, _, rfl⟩]
  refine Cpl.draw _ fun ω _ => ?_
  rw [direct_early g (id := J.id) _ withShares (shares_early g J.B.size) _ _ _ _ _ ⟨_, (update_self ..).trans (congrArg _ hz), rfl, rfl, rfl, _, _, rfl⟩]
  refine Cpl.draw _ fun u _ => Cpl.map_left (rest e ω u t _ _ _ (fun i => let ⟨_, _, _, h⟩ := hs i; h) ((update_self ..).trans (congrArg _ ((update_self ..).trans (congrArg _ hz)))) rfl fun τ =>
    ⟨⟨rfl, rfl, rfl, _, _, rfl⟩, rfl, fun i hi n lt => ?_, fun n lt => ?_, fun n lt => ?_⟩)
  · simp [withShares, withSpins, show en i = _ from entered ⟨i, hi⟩, planOf, numbered, padWith, lt, hi]
  · simp [withShares, withSpins, filled, planOf, numbered, padWith, lt]
  · simp [withShares, withSpins, filled, planOf, numbered, padWith, lt]
theorem lead_cpl : Cpl (fun r o => Rel r.1 o) (lawWith (host g bad J code) (J.lead (k, (0 : Pair))).run (dealt k d K, fun _ => none)) (afterStart J d q) := by
  have c := sweep_all (A := start.choose) (S := J.S) (x := .inl (.sign ⟨holding k, J.S, J.M, ()⟩)) (fun i s _ => s = dealt k d K i)
    (fun i r s _ => r = .done ∧ Approved J k d K i s ∧ s.2.1.pools J.id = none) (· = fun _ => none) (fun _ _ _ => True)
    (fun i s z a q => ⟨_, step_sign (by rw [q]; rfl), ⟨rfl, by subst q; exact ⟨⟨rfl, by simp, rfl, rfl⟩, rfl⟩⟩, a, trivial⟩)
    (fun _ _ _ _ _ _ _ => ⟨id, fun _ => id⟩) (w := (dealt k d K, fun _ => none)) rfl fun _ => rfl
  rw [← start.choose_spec.2 _ (by trivial)] at c
  refine round_skip c ?_ ?_
  · rintro r w i ⟨hs, -⟩ no
    obtain ⟨y, hy, rfl, -⟩ := hs i
    cases read_eq hy no
  rintro r ⟨st, _⟩ _ ⟨hs, rfl⟩ -
  exact later_cpl row fits start rest fun i => let ⟨_, _, _, h⟩ := hs i; h
omit start rest fits
/-- The shares sum to the coin. -/
theorem afterStart_tail (size : #J.S = J.B.line.T') (τ) (δ : ℤ) : afterStart J d (fun e ω u => tail g J k d τ e ω fun n => ∑ j ∈ J.S, u n j + δ) = poolLaw g J k d τ δ := by
  have : (J.B.line.coin.map fun E => ((E.1 + δ : ℤ) : Score)) = (sharing J.S J.B).map fun u => ∑ j ∈ J.S, u j + (δ : Score) := by
    rw [← Function.comp_def (· + (δ : Score)), ← PMF.map_comp, sharing, PMF.map_bind]
    simp only [map_sum_given (nonempty_set row size), PMF.map_bind, PMF.pure_map, Int.cast_add]
    rfl
  simp only [afterStart, poolLaw, this, ← pi_eq_each, pi_map, PMF.bind_map, Function.comp_def]
theorem untested_test (K t e ω u ℓ i n) : (planOf J k d K t (fun _ => untested) e ω u ℓ).test i n = .pure true := PMF.pure_map ..
/-- The blocks of the scheme itself. -/
theorem ends_plain (hdl : Groups.Dealt d) (size : #J.S = J.B.line.T') :
    Ends g bad J k d K (own Γ) Eq fun e ω u => tail g J k d (fun _ => untested) e ω fun n => ∑ j ∈ J.S, u n j + (0 : ℤ) := by
  intro e ω u t st z p hs hp _ f
  simp only [Int.cast_zero, add_zero, ← blocksLaw_tail g J k d _ K t e ω u 0]
  exact ((ideal g bad J _ rfl (untested_test row K t e ω u 0) trivial).blocks row hdl size ⟨_, rfl, ⟨p, hp, f _⟩, fun i hi => ⟨(hs ⟨i, hi⟩).at .., trivial⟩⟩).imp
    fun _ _ e => e.resolve_left id
omit row
theorem starts_own : Starts g bad J (own Γ) := ⟨_, fun _ _ _ _ => rfl, fun x _ => host_round g bad J x⟩
/-- Set-up and a run that gives the law of a pool under each key give the plain experiment. -/
theorem setup_law {σ : Type} (τ δ) (run : (Public × Pair) × Whole (scheme Γ) → PMF (Option Sig × σ))
    (h : ∀ k d K, Groups.Dealt d → Cpl (fun r o => r.1 = o) (run ((k, (0 : Pair)), dealt k d K, fun _ => none)) (poolLaw g J k d τ δ)) :
    ((fixed g (scheme Γ).setup).bind fun x => (run x).map fun r => (x.1.1, r.1)) = fixed g (J.plain τ δ) := by
  rw [fixed_plain]
  change PMF.bind (PMF.bind _ fun a => PMF.bind _ fun d => PMF.bind _ fun K => PMF.pure _) _ = _
  simp only [PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun a => bind_on _ fun d hd => ?_)
  rw [← PMF.bind_const (Common.unif (Party Γ.ρ → Party Γ.ρ → B32)) (PMF.map _ _)]
  exact congrArg _ (funext fun K => Cpl.map_eq ((h _ d K (dealt_of hd)).imp fun r o e => by rw [e]))

/-! ## The caps -/
variable (J) in
/-- The inputs that the coordinator sends. -/
def Sent : Command (types Γ) ⊕ In Γ → Prop
  | .inr (.join id _ B) => id = J.id ∧ B = J.B | .inr (.answer id b _) => id = J.id ∧ b < J.B.blocks | _ => True
theorem allowed (fits : J.Fits Qa Qs) {x} (hx : Sent J x) {w} (tr : Trace bad (Sent J) J.S w) (i) : (model Γ Qa Qs).allows w i 0 x := by
  rcases x with _ | x; · trivial
  cases x <;> try trivial
  · obtain ⟨rfl, rfl⟩ := hx
    refine le_trans (sum_le_sum_of_subset (t := {(J.id, J.B)}) (insert_subset (mem_singleton_self _) fun p hp => ?_)) (by simpa using fits.2.2.1)
    obtain ⟨e, he, hp⟩ := List.mem_filterMap.1 (List.mem_toFinset.1 hp)
    split at hp <;> cases hp
    obtain ⟨rfl, rfl⟩ := (tr _ _ _ _ _ he).2.2
    exact mem_singleton_self _
  · obtain ⟨rfl, lt⟩ := hx
    refine le_trans (card_le_card (t := (range J.B.blocks).image (J.id, ·)) (insert_subset (mem_image_of_mem _ (mem_range.2 lt)) fun p hp => ?_))
      (card_image_le.trans (by simpa using fits.2.2.2.1))
    obtain ⟨e, he, hp⟩ := List.mem_filterMap.1 (List.mem_toFinset.1 hp)
    split at hp <;> cases hp
    obtain ⟨rfl, lt⟩ := (tr _ _ _ _ _ he).2.2
    exact mem_image_of_mem _ (mem_range.2 lt)
section Only
variable {O : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO} {ok : Act 𝒮 → Prop} {α : Type}
theorem only_seq {m : Lead 𝒮 α} {f : α → Lead 𝒮 β} (h : Only ok m.run) (h' : ∀ a, Only ok (f a).run) : Only ok (m >>= f).run := by
  rw [run_bind]; exact only_bind h fun | none => trivial | some a => h' a
theorem only_round [Zero α] {x} {read : 𝒮.Out → Option α} (h : ok (.round x)) : Only ok (J.round x read).run :=
  only_seq ⟨h, fun _ => trivial⟩ fun _ => by split_ifs <;> trivial
theorem only_each {n} {f : Fin n → Lead 𝒮 α} (h : ∀ i, Only ok (f i).run) : Only ok (each n f).run := by
  induction n with
  | zero => trivial
  | succ n ih => exact only_seq (h 0) fun _ => only_seq (ih fun i => h i.succ) fun _ => trivial
end Only
theorem only_block {ok : Act (scheme Γ) → Prop} (ora : ∀ y, ok (.oracle y)) (early : ∀ x, Early x → ok (.round (.inr x))) {b}
    (answer : ∀ ls, ok (.round (.inr (.answer J.id b ls)))) (pub) : Only ok (J.block pub b).run := by
  have a (y) : Only ok (act (𝒮 := scheme Γ) (.oracle y)).run := ⟨ora y, fun _ => trivial⟩
  have grow (d x) : Only ok (HashTree.grow (fun l r => oraAct (Γ := Γ) (.sumTree l r)) d x).run := by
    induction d generalizing x with
    | zero => trivial
    | succ d ih => exact only_seq (ih _) fun _ => only_seq (ih _) fun _ => only_seq (a _) fun _ => trivial
  rw [Job.block]
  dsimp only
  refine only_seq (only_round (early _ trivial)) fun _ => only_seq (only_each fun _ => a _) fun _ => only_seq (grow ..) fun _ => only_seq (a _) fun _ => only_seq (a _) fun _ =>
    only_seq (only_round (early _ trivial)) fun _ => only_seq (only_seq (a _) fun _ => only_seq (a _) fun _ => trivial) fun _ =>
    only_seq (only_each fun n => only_seq (only_each fun _ => ?_) fun _ => only_seq (only_each fun _ => a _) fun _ =>
      only_seq (only_each fun _ => ?_) fun _ => trivial) fun _ => only_seq (only_round (early _ trivial)) fun _ => ?_
  · split_ifs; exacts [a _, trivial]
  · rw [← bind_pure_comp]; exact only_seq (a _) fun _ => trivial
  · split
    · refine only_seq (only_round (early _ trivial)) fun _ => only_seq (only_round (answer _)) fun _ => ?_
      cases combine .. <;> trivial
    · trivial
theorem only_blocks {ok : Act (scheme Γ) → Prop} {pub} {l : List ℕ} (h : ∀ b ∈ l, Only ok (J.block pub b).run) :
    Only ok (l.firstM (J.block pub)).run := by
  induction l with
  | nil => trivial
  | cons b l ih =>
    exact only_bind (h b List.mem_cons_self) fun | none => ih fun b m => h b (List.mem_cons_of_mem _ m) | some _ => trivial
theorem only_later (pub) : Only (Later (Sent J)) (later J pub).run :=
  only_seq (only_round ⟨⟨rfl, rfl⟩, rfl⟩) fun _ => only_seq ⟨trivial, fun _ => trivial⟩ fun _ => only_seq ⟨trivial, fun _ => trivial⟩ fun _ =>
    only_seq (only_round ⟨trivial, rfl⟩) fun _ => only_blocks fun b m => only_block (fun _ => trivial)
      (fun x e => ⟨by cases x <;> first | trivial | exact e.elim, rfl⟩) (fun _ => ⟨⟨rfl, List.mem_range.1 m⟩, rfl⟩) pub
theorem led_lead (pub) : Led (Sent J) (J.lead pub).run := by
  refine .inr ⟨.inl (.sign ⟨holding pub.1, J.S, J.M, ()⟩), _, rfl, trivial, fun y => ?_⟩
  change Only _ (OptionT.run (m := Prog _ _) (ite _ _ _ >>= fun _ => later J pub))
  split_ifs
  exacts [only_later pub, trivial]

/-- **The game at a fixed table**, in each model whose rule on steps is that of the caps. -/
theorem play_plain (g : Table Γ) (row : Γ.OnLines) (fits : J.Fits Qa Qs) (M : Model (scheme Γ)) (rule : M.allows = (model Γ Qa Qs).allows) (C) :
    Cpl (fun r x => x = (r.2.log.pub.1, r.1) ∧ r.2.log.Corrupt = (· ∈ C) ∧ Trace (· ∈ C) (Sent J) J.S r.2.log)
      (fixed g (M.play C J.network)) (fixed g J.plain) := by
  rw [← setup_law _ _ (fun x => lawWith (host g (· ∈ C) J (own Γ)) (J.lead x.1).run x.2) fun k d K hdl =>
    afterStart_tail row fits.1 _ 0 ▸ lead_cpl row fits starts_own (ends_plain row hdl fits.1)]
  have := play_cpl g M C (code := own Γ) (fun _ => (ite_self _).symm) (ok := fun _ => Sent J) (fun _ x hx w tr i => rule ▸ allowed fits hx tr i) _ led_lead
  refine (this.trans (Rel₂ := fun a b => b = (a.1.1, a.2)) (Cpl.draw _ fun x _ => Coupled.map ((Cpl.self _).imp ?_))).imp ?_
  · rintro r _ ⟨rfl, -⟩; rfl
  · rintro r _ ⟨a, ⟨e, e', h⟩, rfl⟩; exact ⟨by rw [e, e'], h⟩
instance (z : Bytes ⊕ Ora Γ) : Countable (Hashes Γ z) := by rcases z with _ | z; infer_instance; cases z <;> infer_instance
theorem law_of_fixed {α : Type} (p q : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) α) (h : ∀ g, fixed g p = fixed g q) : AllTables fun E => E.law p = E.law q := by
  refine ⟨?_, fun g => (Common.Env.law_fixed g p).trans ((h g).trans (Common.Env.law_fixed g q).symm)⟩
  let : ∀ z, MeasurableSpace (Hashes Γ z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (Hashes Γ z) := fun _ => ⟨fun _ => trivial⟩
  refine (Env.law_random _ p).trans (.trans (PMF.ext fun a => ?_) (Env.law_random _ q).symm)
  simp only [lazy_eq_lintegral, h]
theorem runs : Runs := fun _ _ _ C _ row fits => law_of_fixed _ _ fun g => by
  rw [fixed_map]
  exact (Cpl.map_eq (f' := id) ((play_plain g row fits _ rfl C).imp fun _ _ e => e.1.symm)).trans (PMF.map_id _)

end Glaze.Game.Joined.Run
