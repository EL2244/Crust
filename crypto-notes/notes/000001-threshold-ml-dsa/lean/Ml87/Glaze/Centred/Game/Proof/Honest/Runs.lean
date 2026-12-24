import Ml87.Glaze.Centred.Game.Proof.Honest.Early
import Ml87.Glaze.Centred.Game.Proof.Honest.Plain
import Ml87.Glaze.Centred.Game.Proof.Honest.Correct
-- A copy of `Glaze.Centred.Game.Proof.Honest.Runs` at the constants of ML-DSA-87.
/-! # The honest run over the ideal check -/
noncomputable section
namespace Glaze.Game.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Subgaussian Function Classical JointTest
open Finset hiding image pi
variable {Γ : Setting} (g : Table Γ) (bad : Party Γ.ρ → Prop) (J : Job Γ) (P : Plan Γ)

abbrev host := direct (𝒮 := scheme Γ) g bad ((scheme Γ).step · 0) J.S
abbrev asks (i : Party Γ.ρ) : Host Γ (Pools Γ) := desk (𝒮 := scheme Γ) g bad i
theorem host_round (x w) : host g bad J (.round x) w = sweep (asks g bad) J.S x w :=
  congrArg (fun m => each (M := StateT (Both Γ (Pools Γ)) PMF) _ m w) (funext₂ fun i w => by
    change _ = stepAt (asks g bad) J.S x i w
    unfold turnAt stepAt turn
    split_ifs
    · rw [← step_eq, PMF.map_comp]; exact congrArg _ (PMF.pure_bind ..)
    · rfl)
variable {g bad}
theorem asks_pool {i} {x : Ask Γ} {z : Pools Γ} {p} (h : poolFor z x = some p) :
    asks g bad i (.inr x) z = (served g p (some i) x).map fun r => (r.1, update z x.pool (some r.2)) :=
  (fixed_check g _ x z).trans (by rw [h]; rfl)
/-- The pool follows the plan. -/
structure Follows (p : Pool Γ) : Prop where
  set : p.set = J.S
  order : p.order = J.B
  joined : ∀ i ∈ J.S, i ∈ p.joined
  tag : p.tag = some P.t
  entries : ∀ i ∈ J.S, ∀ n < J.B.size, (p.entries i).bind (· n) = some (P.e i n).1
  twists : ∀ n < J.B.size, p.twists n = some (P.ω n)
  shares : ∀ n < J.B.size, p.shares n = some (P.u n)
variable (g bad)
/-- The ideal check serves the blocks. -/
def ideal : Desk g J P (host g bad J) (Pools Γ) where
  A := asks g bad
  I z := ∃ p, z J.id = some p ∧ Follows J P p
  Proved z x := ∃ p, z J.id = some p ∧ p.proved x ≠ none
  View s w := s = w
  Heard _ _ _ := True
  serves i hi z := fun ⟨p, e, f⟩ => by
    refine ⟨fun _ => rfl, fun n lt => ⟨P.ω n, ?_, rfl⟩, fun n lt => ?_⟩ <;> rw [asks_pool (poolFor_some e)]
    · simp only [served, Pool.serve]
      rw [if_pos ⟨by simp [f.tag], f.order ▸ lt⟩]
      simp [fixed_map, fixed_cell, cellLaw, f.twists n lt, PMF.pure_map, Ask.pool, ← e]
    · simp only [served, Pool.serve]
      rw [if_pos ⟨f.joined i hi, f.order ▸ lt⟩]
      simp [fixed_map, fixed_cell, cellLaw, f.shares n lt, PMF.pure_map, Ask.pool, ← e]
  prove i hi z := fun ⟨p, e, f⟩ n lt ct c o r => by
    intro ok
    refine ⟨update z J.id (some { p with proved := if ok then update p.proved (n, i, ct, c, o) (some r) else p.proved }), ?_,
      ⟨_, update_self .., f.set, f.order, f.joined, f.tag, f.entries, f.twists, f.shares⟩, ?_, fun h => ⟨_, update_self .., by simp [h]⟩⟩
    · rw [asks_pool (poolFor_some e)]
      simp only [served, Pool.serve]
      rw [if_pos ⟨by simp [f.tag], f.set ▸ hi, f.order ▸ lt⟩]
      simp [fixed_bind, fixed_cell, cellLaw, f.twists n lt, f.shares n lt, f.entries i hi n lt, PMF.pure_map, Ask.pool, ok, f.order]
    · rintro x ⟨q, e', h⟩
      cases e.symm.trans e'
      refine ⟨_, update_self .., ?_⟩
      dsimp only
      split_ifs
      · by_cases j : x = (n, i, ct, c, o)
        · simp [j]
        · rwa [update_of_ne j]
      · exact h
  oracle _ _ := rfl
  round x _ s w e _ _ := by subst e; rw [host_round]; exact (Cpl.self _).imp fun r _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl, trivial⟩
  answer b _ n ct c os y s w e _ _ _ := ⟨asks g bad, fun i _ => ⟨fun _ => rfl, fun j _ ⟨p, e, h⟩ => by
      rw [asks_pool (poolFor_some e)]; simp [served, Pool.serve, h, PMF.pure_map, Ask.pool, ← e]⟩,
    by subst e; rw [host_round]; exact (Cpl.self _).imp fun r _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl⟩⟩

variable (k : Public) (d : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32)
/-- The party has approved the message, and holds its part of the deal. -/
structure Approved (i : Party Γ.ρ) (s : State Γ) : Prop where
  pub : s.1 = k
  approved : s.2.1.approved 0 = some J.M
  key : s.2.2.key = d.heldBy i
  pair : s.2.2.pair = fun l => K (min i l) (max i l)
/-- The coordinator after the approval. -/
def later (pub : Public × Pair) : Lead (scheme Γ) Sig := do
  let done : Said Γ → Option Unit := fun | .done => some () | _ => none
  let _ ← J.round (.inr (.join J.id J.S J.B)) done
  act (𝒮 := scheme Γ) (.net (.toss J.id))
  let _ ← J.round (.inr (.ready J.id)) done
  (List.range J.B.blocks).firstM (J.block pub)
theorem blocksLaw_tag (t t' e ω ω₀ u l) : blocksLaw g J (planOf J k d K t e ω ω₀ u) l = blocksLaw g J (planOf J k d K t' e ω ω₀ u) l := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [blocksLaw, blocksLaw, ih]; rfl
/-- The pool, or the pool that the first call to join makes. -/
def cur (z : Pools Γ) : Pool Γ := (z J.id).getD { set := J.S, order := J.B }
def Joined (i : Party Γ.ρ) (e : Fin J.B.size → Listed) (r : Said Γ) (s : State Γ) (z : Pools Γ) : Prop :=
  z J.id ≠ none ∧ i ∈ (cur J z).joined ∧ if ∀ n, (e n).1.Fits then r = .done ∧ Approved J k d K i s ∧
    s.2.1.pools J.id = some { set := J.S, order := J.B } ∧ (∀ n, s.2.2.listed (J.id, n) = numbered e n) ∧
    (cur J z).entries i = some fun n => (numbered e n).map (·.1) else r = .refused
def Blank (z : Pools Γ) : Prop := (cur J z).set = J.S ∧ (cur J z).order = J.B ∧ (cur J z).tag = none ∧
  (cur J z).twists = (fun _ => none) ∧ (cur J z).shares = fun _ => none
theorem sweep_join (size : #J.S = (Γ.row J.B.row).T') (few : J.B.size < 2 ^ 16) (ls : Γ.Δ.listed J.S J.B.row) {st : Party Γ.ρ → State Γ}
    (hs : ∀ i : J.S, Approved J k d K i (st i) ∧ (st i).2.1.pools J.id = none) :
    Cpl (fun r e => (∀ i : J.S, ∃ y, r.1 i = some y ∧ Joined J k d K i (e i) y (r.2.1 i) r.2.2) ∧ Blank J r.2.2)
      (sweep (asks g bad) J.S (.inr (.join J.id J.S J.B)) (st, fun _ => none)) (entries J d) := by
  haveI : Nonempty (Fin J.B.size → Listed) := ⟨fun _ => (⟨0, 0, 0, 0⟩, 0)⟩
  refine (sweep_cpl (A := asks g bad) (x := .inr (.join J.id J.S J.B))
    (fun i : J.S => each _ fun _ => listed (Γ.Δ.shape J.B.row (Γ.Δ.rest d J.S i)))
    (fun i s z => (Approved J k d K i s ∧ s.2.1.pools J.id = none) ∧ i.1 ∉ (cur J z).joined ∧ (cur J z).entries i = none)
    (fun i => Joined J k d K i) (Blank J)
    (fun i z z' => z' J.id ≠ none ∧ ∀ j, j ≠ i.1 → (j ∈ (cur J z').joined ↔ j ∈ (cur J z).joined) ∧ (cur J z').entries j = (cur J z).entries j)
    (fun i s z a q => ?_) (fun i j s z z' ne le => ?_) (w := (st, fun _ => none)) ⟨rfl, rfl, rfl, rfl, rfl⟩
    (fun i => ⟨hs i, notMem_empty _, rfl⟩) :)
  · have pf : poolFor z (.join J.id J.S J.B) = some (cur J z) := by
      simp only [poolFor, cur, eq_true (show #J.S = (Γ.Δ.size J.B.row).T' from size), few, and_self, if_true]; cases z J.id <;> rfl
    rw [step_join q.1.2 i.2 ls, asks_pool pf]
    simp only [served, Pool.serve]
    rw [if_pos ⟨a.1, a.2.1, i.2, q.2.1⟩]
    simp only [if_true, Pg.pure_eq, fixed_ret, PMF.pure_map, PMF.pure_bind, q.1.1.key, rest_heldBy, Ask.pool]
    refine (Cpl.self _).bind_left ?_
    rintro e _ ⟨rfl, -⟩
    have c (p) : cur J (update z J.id (some p)) = p := by simp [cur]
    split_ifs with fit
    · erw [asks_pool (x := .enter J.id _) (poolFor_some (update_self ..))]
      simp only [served, Pool.serve, mem_insert_self, q.2.2, and_self, if_true, Pg.pure_eq, fixed_ret, PMF.pure_map, Ask.pool, update_idem]
      refine Coupled.pure ⟨⟨by simp, by simp [c], ?_⟩, by simpa [Blank, c] using a, by simp, fun j ne => by simp [c, ne]⟩
      rw [if_pos fit]
      exact ⟨rfl, ⟨q.1.1.pub, q.1.1.approved, rfl, q.1.1.pair⟩, update_self .., fun n => if_pos rfl, by simp [c]⟩
    · exact Coupled.pure ⟨⟨by simp, by simp [c], by rw [if_neg fit]⟩, by simpa [Blank, c] using a, by simp, fun j ne => by simp [c, ne]⟩
  · have := le.2 j fun e => ne (Subtype.ext e).symm
    exact ⟨fun q => ⟨q.1, this.1.not.2 q.2.1, this.2 ▸ q.2.2⟩, fun e y q => ⟨le.1, this.1.2 q.2.1, this.2 ▸ q.2.2⟩⟩
theorem sweep_ready {st : Party Γ.ρ → State Γ} {z : Pools Γ} {p t} (hp : z J.id = some p) (tag : p.tag = some t) {e ω₀}
    (ap : ∀ i : J.S, Approved J k d K i (st i)) (pool : ∀ i : J.S, (st i).2.1.pools J.id = some { set := J.S, order := J.B })
    (listed : ∀ (i : J.S) n, (st i).2.2.listed (J.id, n) = numbered (e i) n) :
    Cpl (fun r _ => (∀ i : J.S, ∃ y, r.1 i = some y ∧ y = .done ∧ ∀ ω u, At J (planOf J k d K t e ω ω₀ u) i 0 .fresh (r.2.1 i)) ∧ r.2.2 = z)
      (sweep (asks g bad) J.S (.inr (.ready J.id)) (st, z)) (.pure ()) := by
  refine (sweep_all (A := asks g bad) (x := .inr (.ready J.id)) (fun i s _ => s = st i)
    (fun i r s _ => r = .done ∧ ∀ ω u, At J (planOf J k d K t e ω ω₀ u) i 0 .fresh s) (· = z)
    (fun _ _ _ => True) (fun i s z a q => ?_) (fun _ _ _ _ _ _ _ => ⟨id, fun _ => id⟩) (w := (st, z)) rfl (fun _ => rfl) :)
  subst a q
  refine ⟨_, step_ready (t := t) (pool i) rfl ?_, ⟨rfl, fun ω u => ⟨⟨(ap i).pub, (ap i).approved, (ap i).key, (ap i).pair, fun n lt => ?_⟩,
    _, update_self .., rfl, fun _ _ => rfl⟩⟩, rfl, trivial⟩
  · rw [asks_pool (poolFor_some hp)]; simp [served, Pool.serve, PMF.pure_map, Ask.pool, tag, ← hp]
  · simp [listed, planOf, numbered, lt]
theorem later_cpl (row : Γ.ρ ∈ rows) (sized : Γ.Δ.OnRows) (size : #J.S = (Γ.row J.B.row).T') (few : J.B.size < 2 ^ 16) (ls : Γ.Δ.listed J.S J.B.row) (ω₀) {st : Party Γ.ρ → State Γ}
    (hs : ∀ i : J.S, Approved J k d K i (st i) ∧ (st i).2.1.pools J.id = none) :
    Cpl (fun r o => r.1 = o) (lawWith (host g bad J) (later J (k, d.estimate ∅)).run (st, fun _ => none)) (poolLaw g J k d K 0 ω₀) := by
  obtain ⟨i₀, hi₀⟩ : J.S.Nonempty := card_pos.1 ((rows_signers _ (sized J.B.row)).1.trans_eq size.symm)
  rw [later, poolLaw]
  -- Join
  refine round_cpl ((host_round g bad J _ _).symm ▸ sweep_join g bad J k d K size few ls hs) ?_ ?_
  · rintro r w e i ⟨hs, -⟩ no
    obtain ⟨y, hy, -, -, q⟩ := hs i
    rw [if_neg fun fit => by rw [if_pos (fit i)] at q; rw [show r i = _ from hy, q.1] at no; cases no]
    exact Coupled.pure rfl
  rintro r ⟨st, z⟩ e _ ⟨hs, a⟩ all
  have fit (i : J.S) : ∀ n, (e i n).1.Fits := not_not.1 fun no => by
    obtain ⟨y, hy, -, -, q⟩ := hs i
    have := all i
    rw [if_neg no] at q; rw [show r i = _ from hy, q] at this; cases this
  simp only [Joined, fit, implies_true, if_true] at hs ⊢
  choose _ _ made joined _ ap pool listed entered using hs
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 (made ⟨i₀, hi₀⟩)
  simp only [Blank, cur, hp, Option.getD_some] at a joined entered
  -- Toss
  rw [run_bind, lawWith_seq]
  change Cpl _ (PMF.bind (PMF.bind (PMF.map _ (fixed g (check none (.toss J.id) z))) _) _) _
  rw [fixed_check, poolFor_some hp]
  simp only [Option.elim_some, served, Pool.serve]
  rw [if_pos ⟨a.2.2.1, fun l hl => by rw [entered ⟨l, a.1 ▸ hl⟩]; simp⟩]
  simp only [fixed_map, PMF.map_comp, PMF.bind_map, PMF.bind_bind]
  refine Cpl.draw_left _ fun t _ => ?_
  change Cpl _ (PMF.bind (PMF.pure _) _) _
  rw [PMF.pure_bind, Option.elim_some]
  -- Ready
  have c := sweep_ready g bad J k d K (z := update z J.id (some { p with tag := some t })) (update_self ..) rfl (ω₀ := ω₀) ap pool listed
  rw [← host_round] at c
  refine round_skip (h := host g bad J) c ?_ ?_
  · rintro r w i ⟨hs, -⟩ no
    obtain ⟨y, hy, rfl, -⟩ := hs i
    rw [show r i = _ from hy] at no; cases no
  rintro r ⟨st, _⟩ _ ⟨hs, rfl⟩ -
  -- Blocks
  refine Coupled.of_map (f := Prod.fst) (g := id) (Rel := Eq) (Coupled.of_eq ?_)
  rw [PMF.map_id, direct_early g (id := J.id) (S := (J.S, J.B)) _ withTwist (fun p c x _ => twist_early g _ p c x) _ _ _ _ _ (by simp [a.1, a.2.1])]
  refine congrArg _ (funext fun ω => ?_)
  rw [direct_early g (id := J.id) (S := (J.S, J.B)) _ withShares (fun p c x e => by
    have := shares_early g J.B.size p c x; rwa [(Prod.mk.inj e).1, (Prod.mk.inj e).2] at this) _ _ _ _ _ (by simp [a.1, a.2.1, withTwist])]
  refine congrArg _ (funext fun u => ?_)
  rw [blocksLaw_tag g J k d K 0 t, List.range_eq_range']
  simp only [update_self, update_idem, Option.map_some]
  refine (Cpl.map_eq (f' := id) (blocks_cpl (ideal g bad J (planOf J k d K t e ω ω₀ u)) row (sized _) size _ (by omega)
    ⟨_, rfl, ⟨withShares u (withTwist ω { p with tag := some t }), update_self .., a.1, a.2.1, fun i hi => joined ⟨i, hi⟩, rfl, fun i hi n lt => ?_, fun n lt => ?_, fun n lt => ?_⟩,
      fun i hi => ?_⟩)).trans (PMF.map_id _)
  · simp [withShares, withTwist, entered ⟨i, hi⟩, planOf, numbered, lt, hi]
  · simp [withShares, withTwist, filled, a.2.2.2.1, planOf, numbered, lt]
  · simp [withShares, withTwist, filled, a.2.2.2.2, planOf, numbered, lt]
  · obtain ⟨_, -, -, h⟩ := hs ⟨i, hi⟩; exact h ω u
theorem lead_cpl (row : Γ.ρ ∈ rows) (sized : Γ.Δ.OnRows) (size : #J.S = (Γ.row J.B.row).T') (few : J.B.size < 2 ^ 16) (ls : Γ.Δ.listed J.S J.B.row) (ω₀) :
    Cpl (fun r o => r.1 = o) (lawWith (host g bad J) (J.lead (k, d.estimate ∅)).run (dealt k d K, fun _ => none)) (poolLaw g J k d K 0 ω₀) := by
  have c := sweep_all (A := asks g bad) (S := J.S) (x := .inl (.sign ⟨holding k, J.S, J.M, ()⟩)) (fun i s _ => s = dealt k d K i)
    (fun i r s _ => r = .done ∧ Approved J k d K i s ∧ s.2.1.pools J.id = none) (· = fun _ => none) (fun _ _ _ => True)
    (fun i s z a q => ⟨_, step_sign (by rw [q]; rfl), ⟨rfl, by subst q; exact ⟨⟨rfl, by simp, rfl, rfl⟩, rfl⟩⟩, a, trivial⟩)
    (fun _ _ _ _ _ _ _ => ⟨id, fun _ => id⟩) (w := (dealt k d K, fun _ => none)) rfl fun _ => rfl
  rw [← host_round] at c
  refine round_skip (h := host g bad J) c ?_ ?_
  · rintro r w i ⟨hs, -⟩ no
    obtain ⟨y, hy, rfl, -⟩ := hs i
    rw [show r i = _ from hy] at no; cases no
  rintro r ⟨st, _⟩ _ ⟨hs, rfl⟩ -
  exact later_cpl g bad J k d K row sized size few ls ω₀ fun i => let ⟨_, _, _, h⟩ := hs i; h
/-- Set-up and a run that gives the law of a pool under each key give the plain experiment. -/
theorem setup_law (sized : Γ.Δ.OnRows) (size : #J.S = (Γ.row J.B.row).T') {σ : Type} (run : (Public × Pair) × Whole (scheme Γ) → PMF (Option Sig × σ))
    (h : ∀ k d K ω₀, Cpl (fun r o => r.1 = o) (run ((k, d.estimate ∅), dealt k d K, fun _ => none)) (poolLaw g J k d K 0 ω₀)) :
    ((fixed g (scheme Γ).setup).bind fun x => (run x).map fun r => (x.1.1, r.1)) = fixed g J.plain := by
  have some : J.S.Nonempty := card_pos.1 ((rows_signers _ (sized J.B.row)).1.trans_eq size.symm)
  let ω₀ := (tossed Γ.ρ Γ.R).support_nonempty.some
  rw [fixed_plain g J some 0 0 ω₀]
  change PMF.bind (PMF.bind _ fun a => PMF.bind _ fun d => PMF.bind _ fun K => PMF.pure _) _ = _
  simp only [PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun a => congrArg _ (funext fun d => ?_))
  rw [← PMF.bind_const (Common.unif (Party Γ.ρ → Party Γ.ρ → B32)) (PMF.map _ _)]
  refine congrArg _ (funext fun K => ?_)
  rw [poolLaw_eq g J some, ← poolLaw_eq g J some _ _ K 0 ω₀]
  exact Cpl.map_eq ((h _ d K ω₀).imp fun r o e => by rw [e])

/-! ## The caps -/
/-- The inputs that the coordinator sends. -/
def Sent : Command (types Γ) ⊕ In Γ → Prop
  | .inr (.join id _ B) => id = J.id ∧ B = J.B | .inr (.answer id b) => id = J.id ∧ b < J.B.blocks | _ => True
variable {J}
theorem allowed {Qa Qs} (fits : J.Fits Qa Qs) {x} (hx : Sent J x) {w} (tr : Trace bad (Sent J) J.S w) (i) : (model Γ Qa Qs).allows w i 0 x := by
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
variable {O : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO} {ok : Act 𝒮 → Prop} {α β : Type}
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
    (answer : ok (.round (.inr (.answer J.id b)))) (pub) : Only ok (J.block pub b).run := by
  have a (y) : Only ok (act (𝒮 := scheme Γ) (.oracle y)).run := ⟨ora y, fun _ => trivial⟩
  refine only_seq (only_round (early _ trivial)) fun _ => only_seq (only_round (early _ trivial)) fun _ =>
    only_seq (only_round (early _ trivial)) fun _ => only_seq (only_seq (a _) fun _ => only_seq (a _) fun _ => trivial) fun _ =>
    only_seq (only_each fun n => only_seq (only_each fun _ => ?_) fun _ => only_seq (only_each fun _ => a _) fun _ =>
      only_seq (only_each fun _ => ?_) fun _ => trivial) fun _ => ?_
  · split_ifs; exacts [a _, trivial]
  · rw [← bind_pure_comp]; exact only_seq (a _) fun _ => trivial
  · split
    · refine only_seq (only_round (early _ trivial)) fun _ => only_seq (only_round answer) fun _ => ?_
      cases combine .. <;> trivial
    · trivial
theorem only_blocks {ok : Act (scheme Γ) → Prop} {pub} {l : List ℕ} (h : ∀ b ∈ l, Only ok (J.block pub b).run) :
    Only ok (l.firstM (J.block pub)).run := by
  induction l with
  | nil => trivial
  | cons b l ih =>
    exact only_bind (h b List.mem_cons_self) fun | none => ih fun b m => h b (List.mem_cons_of_mem _ m) | some _ => trivial
theorem only_later (pub) : Only (Later (Sent J)) (later J pub).run :=
  only_seq (only_round ⟨⟨rfl, rfl⟩, rfl⟩) fun _ => only_seq ⟨trivial, fun _ => trivial⟩ fun _ => only_seq (only_round ⟨trivial, rfl⟩) fun _ =>
    only_blocks fun b m => only_block (fun _ => trivial) (fun x e => ⟨by cases x <;> first | trivial | exact e.elim, rfl⟩)
      ⟨⟨rfl, List.mem_range.1 m⟩, rfl⟩ pub
theorem led_lead (pub) : Led (Sent J) (J.lead pub).run := by
  refine .inr ⟨.inl (.sign ⟨holding pub.1, J.S, J.M, ()⟩), _, rfl, trivial, fun y => ?_⟩
  change Only _ (OptionT.run (m := Prog _ _) (ite _ _ _ >>= fun _ => later J pub))
  split_ifs
  exacts [only_later pub, trivial]

/-- **The game at a fixed table**, in each model whose rule on steps is that of the caps. -/
theorem play_plain (row : Γ.ρ ∈ rows) (sized : Γ.Δ.OnRows) {Qa Qs} (fits : J.Fits Qa Qs) (M : Model (scheme Γ)) (rule : M.allows = (model Γ Qa Qs).allows) (C) :
    Cpl (fun r x => x = (r.2.log.pub.1, r.1) ∧ r.2.log.Corrupt = (· ∈ C) ∧ Trace (· ∈ C) (Sent J) J.S r.2.log)
      (fixed g (M.play C J.network)) (fixed g J.plain) := by
  rw [← setup_law g J sized fits.1 (fun x => lawWith (host g (· ∈ C) J) (J.lead x.1).run x.2) fun k d K ω₀ => lead_cpl g (· ∈ C) J k d K row sized fits.1 fits.2.1 fits.2.2.2.2 ω₀]
  have := play_cpl g M C (fun _ _ => rfl) (ok := fun _ => Sent J) (fun _ x hx w tr i => rule ▸ allowed _ fits hx tr i) _ led_lead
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
theorem runs : Runs := fun _ _ _ C _ row sized fits => law_of_fixed _ _ fun g => by
  rw [fixed_map]
  exact (Cpl.map_eq (f' := id) ((play_plain g row sized fits _ rfl C).imp fun _ _ e => e.1.symm)).trans (PMF.map_id _)

end Glaze.Game.Run
