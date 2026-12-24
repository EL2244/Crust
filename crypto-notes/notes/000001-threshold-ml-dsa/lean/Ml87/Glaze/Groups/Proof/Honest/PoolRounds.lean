import Ml87.Glaze.Groups.Proof.Honest.PoolDesk
import Ml87.Glaze.Groups.Proof.Honest.PoolLaw
import Ml87.Glaze.Groups.Proof.Honest.Runs
-- A copy of `Ml87.Glaze.Joined.Proof.Honest.PoolRounds` for keys on small groups.
/-! # The honest run over session and board: List, and the calls of the later steps -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Subgaussian Function Classical JointTest Glaze.Game.Run Matrix
open Finset hiding image pi
variable {Γ : Setting} {α β γ Z : Type}

/-- A round with no draw, for any steps. -/
theorem stepBy_all {n : ℕ} {St Out : Type} {t : Fin n → St → Z → PMF ((Out × St) × Z)} {S : Finset (Fin n)} (Pre : S → St → Z → Prop) (Post : S → Out → St → Z → Prop)
    (I : Z → Prop) (Le : S → Z → Z → Prop) (one : ∀ (i : S) s z, I z → Pre i s z → ∃ r, t i s z = .pure r ∧ Post i r.1.1 r.1.2 r.2 ∧ I r.2 ∧ Le i z r.2)
    (keep : ∀ i j s z z', i ≠ j → Le i z z' → (Pre j s z → Pre j s z') ∧ ∀ y, Post j y s z → Post j y s z') {w : (Fin n → St) × Z} (hI : I w.2) (hP : ∀ i : S, Pre i (w.1 i) w.2) :
    Cpl (fun r _ => (∀ i : S, ∃ y, r.1 i = some y ∧ Post i y (r.2.1 i) r.2.2) ∧ I r.2.2) (each n (stepBy t S) w) (.pure ()) :=
  ((stepBy_cpl (t := t) (fun _ => .pure ()) Pre (fun i _ => Post i) I Le (fun i s z a b => let ⟨_, e, h⟩ := one i s z a b; e ▸ Coupled.pure h)
    (fun i j s z z' ne le => ⟨(keep i j s z z' ne le).1, fun _ => (keep i j s z z' ne le).2⟩) hI hP).trans (any _)).imp fun _ _ ⟨_, h, _⟩ => h
theorem listed_spec {κ x} (h : x ∈ (listed κ).support) : x.1.κ = κ ∧ x.1.d = 1 := by
  simp only [listed, bind, PMF.mem_support_bind_iff] at h
  obtain ⟨_, -, _, -, _, -, e⟩ := h
  rw [(PMF.mem_support_pure_iff ..).1 e]
  exact ⟨rfl, rfl⟩
theorem sum_link {ι : Type} (S : Finset ι) (lam : Columns) (c : ι → Quartet) : ∑ i ∈ S, linkOf lam (c i).1 (c i).2 = linkOf lam (∑ i ∈ S, c i).1 (∑ i ∈ S, c i).2 := by
  simp only [linkOf, sum_add_distrib, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, sum_smul]
  rw [sum_comm]

variable (g : Table₂ Γ) (J : Job Γ) (k : Public) (d : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) (δ : Party Γ.ρ → Score) (last : Party Γ.ρ)
/-- The session of the job, the pads of member `i`, and its shares with shift and pads. -/
def sessionOf (taken : Finset (Party Γ.ρ)) (x : Option (ℕ → Quartet)) (v : Party Γ.ρ → Option (Transcript Γ)) : Coins Γ := ⟨J.S, J.B.bare, last, 0, taken, x, v⟩
abbrev padsAt (i : Party Γ.ρ) : ℕ → Quartet := padsOf g J.id J.S J.B (fun l => K (min i l) (max i l)) i
def coinsOf (x : ℕ → Quartet) (i : Party Γ.ρ) : ℕ → Quartet := (fun q => (sessionOf J last ∅ none fun _ => none).share x i q + (fun _ => δ i, 0)) + padsAt g J K i
/-- The pool at member `i` after List, and the sheet that its nodes bind. -/
def first (coins pads : ℕ → Quartet) (i : Party Γ.ρ) (a : Draw J) : Round Γ :=
  { set := J.S, order := J.B, coins, pads, step := 1, κ := ((numbered a.1 0).map fun e => (⟨e.1, 0, 0⟩ : Leaf)).elim 0 (·.entry.κ), ν := a.2.1, secret := a.2.2.2, own := lineOf J g i a }
def leavesOf (coins : ℕ → Quartet) (e : Fin J.B.size → Item) (n : ℕ) : Option Leaf :=
  ((numbered e n).map fun e => (⟨e.1, 0, 0⟩ : Leaf)).map fun x => ⟨x.entry, (coins (n / 4)).1, (coins (n / 4)).2⟩
/-- The member holds its part of the deal, the entries `e` and the pool `p`, which is not yet ready. -/
def Has (i : Party Γ.ρ) (e : Fin J.B.size → Item) (p : Round Γ) (s : State₂ Γ) : Prop := Approved J k d K i s.1 ∧
  s.1.2.1.pools J.id = some { set := J.S, order := J.B } ∧ (∀ n, s.1.2.2.listed (J.id, n) = numbered e n) ∧ s.2 J.id = some p
/-- The board holds the values of member `i` with the pool `p`. -/
def Filed (i : Party Γ.ρ) (e : Fin J.B.size → Item) (p : Round Γ) (z : Board Γ) : Prop :=
  (∀ b x, p.own.nodes[b]? = some x → z.bound (J.id, i, b, x) = some (some (some i, ⟨hat p.κ, p.ν, fun n => (leavesOf J p.coins e n).map fun l => { l with entry.d := 1 }⟩))) ∧
  z.keyed (J.id, i, p.own.key) = some (some (some i, p.κ, p.ν))
/-- What List says and leaves at the member. -/
def seated (coins pads : ℕ → Quartet) (i : Party Γ.ρ) (s : State₂ Γ) (a : Draw J) : Said₂ Γ × State₂ Γ := (.listed (lineOf J g i a), (s.1.1,
  { s.1.2.1 with pools := update s.1.2.1.pools J.id (some { set := J.S, order := J.B }) },
  { s.1.2.2 with listed := fun x => if x.1 = J.id then numbered a.1 x.2 else s.1.2.2.listed x }), update s.2 J.id (some (first g J coins pads i a)))
variable {g J k d K δ last} {i : Party Γ.ρ} {s : State₂ Γ} {Qa Qs : ℕ}
theorem sum_coinsOf (hl : last ∈ J.S) (x q) : ∑ i ∈ J.S, coinsOf g J K δ last x i q = x q + (fun _ => ∑ i ∈ J.S, δ i, 0) := by
  have pads : ∑ i ∈ J.S, padsAt g J K i q = 0 := by
    simp only [padsOf, padWith]
    split_ifs
    exacts [sum_pairs J.S fun a b => g.G (.pads (K a b) J.id a b q), sum_const_zero]
  simp only [coinsOf, Pi.add_apply, sum_add_distrib, pads, add_zero, Coins.share, sessionOf, Pi.zero_apply, sum_const_zero, sub_zero, sum_ite_eq', hl, if_true, add_right_inj]
  exact Prod.ext (funext fun _ => by simp only [Prod.fst_sum, Finset.sum_apply]) (by simp only [Prod.snd_sum, sum_const_zero])
theorem move_list {L : Party Γ.ρ → Low Γ Z} [Tabled g (L i)] {z} {U : PMF γ} {u : γ → ℕ → Quartet} {z' : γ → Z} (fits : J.Fits Qa Qs) (some' : 0 < J.B.blocks)
    (take : L i (.inr (.inl (.take J.id J.S J.B.bare))) z = U.map fun a => (some (u a), z' a)) (hi : i ∈ J.S) (h : Approved J k d K i s.1) (fresh : s.1.2.1.pools J.id = none) :
    move L (.inr (.list J.id J.S J.B)) i s z = U.bind fun a => let coins := u a + padsAt g J K i
      (each _ fun _ => listed (Γ.Δ.shape J.B.row (Γ.Δ.rest d J.S i))).bind fun e => (Common.unif Four).bind fun ν =>
        (L i (.inr (.inr (.commit J.id J.B.blocks (first g J coins 0 i (e, 0)).κ ν (leavesOf J coins e)))) (z' a)).bind fun r => (Common.unif B32).map fun x =>
          let p : Round Γ := { first g J coins (padsAt g J K i) i (e, ν, 0, x) with own := ⟨r.1.1, r.1.2, g.G (.tossCommit J.id i x)⟩ }
          ((.listed p.own, (seated g J 0 0 i s (e, 0)).2.1, update s.2 J.id (some p)), r.2) := by
  rw [move_inner (marked := fun _ => true) (x' := .inr (.join J.id J.S J.B)) (F := fun r => if r.1 = .done then .listed ((r.2.2 J.id).elim 0 (·.own)) else .inner .refused)
    (by rw [step₂, outer, if_neg (not_or.2 ⟨some'.ne', not_or.2 ⟨not_not.2 fits.1, fits.2.1.not_ge⟩⟩)]; simp only [via_map, via_call]), step_join fresh hi fits.2.2.2.2, mid_join take, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun u => ?_)
  simp only [Function.comp, if_true, h.key, h.pair, rest_heldBy, PMF.map_bind]
  refine congrArg _ (funext fun e => ?_)
  rw [mid_enter (update_self ..)]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, if_true, update_self, update_idem, Option.elim_some, seated, h.key, h.pair]
  rfl

/-! ## Calls of session and board -/
variable {τ : Testing} {bad : Party Γ.ρ → Prop} {trust : Bool} {z : Ideal (early Γ)}
theorem low_take {tk x v} (hc : z.1 J.id = some (sessionOf J last tk x v)) (hi : i ∈ J.S) (new : i ∉ tk) :
    low g τ bad δ trust i (.inr (.inl (.take J.id J.S J.B.bare))) z = (x.elim (sessionOf J last tk x v).deal pure).map fun x =>
      (some fun q => (sessionOf J last ∅ none fun _ => none).share x i q + (fun _ => δ i, 0), update z.1 J.id (some (sessionOf J last (insert i tk) (some x) v)), z.2) := by
  simp only [low, ideal₂, Option.elim_some, hc]
  rw [if_pos ⟨rfl, rfl, hi, new⟩, PMF.map_comp, PMF.map_comp]; rfl
theorem low_accept {l e p} (h : Filed J l e p z.2) : low g τ bad δ trust i (.inr (.inr (.accept J.id l p.own))) z = .pure ((), z) := by
  simp only [low, ideal₂, board, h.2, Option.some_or]
  rw [← h.2, update_eq_self, show (fun r : Node Γ => if r.1 = J.id ∧ r.2.1 = l ∧ p.own.nodes[r.2.2.1]? = some r.2.2.2 then (z.2.bound r).or (some none) else z.2.bound r) = z.2.bound from
    funext fun ⟨_, _, b, x⟩ => by split_ifs with c; exacts [by obtain ⟨rfl, rfl, c⟩ := c; rw [h.1 b x c]; rfl, rfl]]
  exact PMF.pure_map ..
theorem low_proveKey {r x c} (h : z.2.keyed r = some (some (some i, x))) : low g τ bad δ trust i (.inr (.inr (.proveKey r c))) z =
    .pure (decide (c.Holds x), z.1, if c.Holds x then { z.2 with tied := insert (r, c) z.2.tied } else z.2) := by
  simp only [low, ideal₂, board, h]
  refine (PMF.pure_map ..).trans ?_
  simp
theorem low_passed {tk x vo v} {D : Score} (hc : z.1 J.id = some (sessionOf J last tk (some x) vo)) (hi : i ∈ J.S) (all : ∀ l ∈ J.S, vo l = some v) (pos : 0 < J.B.quartets)
    (links : v.links = (List.range J.B.quartets).map fun q => linkOf v.lam (x q + (fun _ => D, 0)).1 (x q + (fun _ => D, 0)).2) :
    ∃ o, low g τ bad δ trust i (.inr (.inl (.passed J.id))) z = .pure (o, z) ∧ (o = none ↔ ¬ (trust ∨ D • ∑ p, v.lam p = 0)) := by
  cases trust
  · refine ⟨_, PMF.pure_map .., ?_⟩
    have e (q) : linkOf v.lam (x q + (fun _ => D, 0)).1 (x q + (fun _ => D, 0)).2 = linkOf v.lam (x q).1 (x q).2 + D • ∑ p, v.lam p := by
      simp only [linkOf, Prod.fst_add, Prod.snd_add, add_zero, Pi.add_apply, add_smul, sum_add_distrib, smul_sum, add_assoc]
    have : v.links = (List.range J.B.quartets).map (fun q => linkOf v.lam (x q).1 (x q).2) ↔ D • ∑ p, v.lam p = 0 := by
      simp only [links, e, List.map_inj_left, add_eq_left]
      exact ⟨fun h => h 0 (List.mem_range.2 pos), fun h _ _ => h⟩
    simp only [hc, sessionOf, Option.bind_eq_bind, Option.bind_some, all i hi, ite_eq_right_iff, reduceCtorEq, imp_false, Bool.false_eq_true, false_or, ← this]
    exact not_congr ⟨And.right, fun h => ⟨fun l hl _ => all l hl, h⟩⟩
  · exact ⟨some 0, rfl, by simp⟩
theorem move_one {tk x v} (fits : J.Fits Qa Qs) (some' : 0 < J.B.blocks) (hc : z.1 J.id = some (sessionOf J last tk x v)) (hi : i ∈ J.S) (new : i ∉ tk)
    (h : Approved J k d K i s.1) (fresh : s.1.2.1.pools J.id = none) : move (low g τ bad δ trust) (.inr (.list J.id J.S J.B)) i s z =
    (x.elim (sessionOf J last tk x v).deal pure).bind fun x => (draws J d i).map fun a => let p := first g J (coinsOf g J K δ last x i) (padsAt g J K i) i a
      (seated g J p.coins p.pads i s a, update z.1 J.id (some (sessionOf J last (insert i tk) (some x) v)), { z.2 with
        bound := fun r => if r.1 = J.id ∧ r.2.1 = i ∧ p.own.nodes[r.2.2.1]? = some r.2.2.2 then
          (z.2.bound r).or (some (some (some i, ⟨hat p.κ, p.ν, fun n => (leavesOf J p.coins a.1 n).map fun l => { l with entry.d := 1 }⟩))) else z.2.bound r
        keyed := update z.2.keyed (J.id, i, p.own.key) ((z.2.keyed (J.id, i, p.own.key)).or (some (some (some i, p.κ, p.ν)))) }) := by
  rw [move_list (L := low g τ bad δ trust) fits some' (low_take hc hi new) hi h fresh]
  simp only [draws, PMF.map_bind, low, ideal₂, board, Option.elim_some, PMF.bind_map, PMF.map_comp, Function.comp_def]
  rfl
/-- **List**: the values are dealt, and then each member draws. -/
theorem round_list (fits : J.Fits Qa Qs) (some' : 0 < J.B.blocks) (hl : last ∈ J.S) {st : Party Γ.ρ → State₂ Γ} (hW : ∀ i ∈ J.S, Approved J k d K i (st i).1 ∧ (st i).1.2.1.pools J.id = none)
    (hc : z.1 J.id = some (sessionOf J last ∅ none fun _ => none)) (free : z.2 = {}) :
    Cpl (fun r a => (∀ i : J.S, ∃ y, r.1 i = some y ∧ let p := first g J (coinsOf g J K δ last (padWith 0 a.1) i) (padsAt g J K i) i (a.2 i)
        y = .listed p.own ∧ Has J k d K i (a.2 i).1 p (r.2.1 i) ∧ Filed J i (a.2 i).1 p r.2.2.2 ∧ a.2 i ∈ (draws J d i).support) ∧
        ∃ tk, r.2.2.1 J.id = some (sessionOf J last tk (some (padWith 0 a.1)) fun _ => none))
      (each _ (stepBy (move (low g τ bad δ trust) (.inr (.list J.id J.S J.B))) J.S) (st, z))
      ((each _ fun _ => J.B.line.quartet).bind fun x : Values J => (pi fun i : J.S => draws J d i).map (x, ·)) := by
  rw [each_early (stepBy _ J.S) (each _ fun _ => J.B.line.quartet) (fun x : Values J => (st, update z.1 J.id (some (sessionOf J last ∅ (some (padWith 0 x)) fun _ => none)), z.2))
    _ none (· ∈ J.S) ⟨last, hl⟩ (fun i hi => ?_) fun i hi _ => if_neg hi]
  · refine Cpl.draw _ fun x _ => Cpl.map_right (stepBy_cpl (S := J.S) (Z := Ideal (early Γ)) _
      (fun i s z => (Approved J k d K i s.1 ∧ s.1.2.1.pools J.id = none) ∧ (∀ b x, z.2.bound (J.id, i, b, x) = none) ∧ (∀ x, z.2.keyed (J.id, i, x) = none) ∧
        ∀ c ∈ z.1 J.id, i.1 ∉ c.taken)
      (fun i a y s z => let p := first g J (coinsOf g J K δ last (padWith 0 x) i) (padsAt g J K i) i a
        y = Said₂.listed p.own ∧ Has J k d K i a.1 p s ∧ Filed J i a.1 p z.2 ∧ a ∈ (draws J d i).support)
      (fun z => ∃ tk, z.1 J.id = some (sessionOf J last tk (some (padWith 0 x)) fun _ => none))
      (fun i z z' => ∀ j, j ≠ i.1 → (∀ b x, z'.2.bound (J.id, j, b, x) = z.2.bound (J.id, j, b, x)) ∧ (∀ x, z'.2.keyed (J.id, j, x) = z.2.keyed (J.id, j, x)) ∧
        ((∀ c ∈ z.1 J.id, j ∉ c.taken) → ∀ c ∈ z'.1 J.id, j ∉ c.taken))
      ?_ ?_ (w := (st, update z.1 J.id (some (sessionOf J last ∅ (some (padWith 0 x)) fun _ => none)), z.2)) ⟨∅, update_self ..⟩
      (fun i => ⟨hW i i.2, by simp [free], by simp [free], by simp [sessionOf]⟩) :)
    · rintro i s z ⟨tk, hc⟩ ⟨h, free, free', new⟩
      rw [move_one fits some' hc i.2 (new _ hc) h.1 h.2]
      refine (PMF.pure_bind ..).symm ▸ Cpl.graph _ _ fun a ha => ⟨⟨rfl, ⟨⟨h.1.pub, h.1.approved, h.1.key, h.1.pair⟩, update_self .., fun n => if_pos rfl, update_self ..⟩,
        ⟨fun b x e => (if_pos ⟨rfl, rfl, e⟩).trans (by rw [free]; rfl), (update_self ..).trans (by rw [free']; rfl)⟩, ha⟩, ⟨_, update_self ..⟩, fun j ne =>
        ⟨fun _ _ => if_neg fun c => ne c.2.1, fun _ => update_of_ne (fun e => ne (congrArg (·.2.1) e)) .., fun old c e => ?_⟩⟩
      cases (update_self ..).symm.trans e
      exact fun m => (mem_insert.1 m).elim ne (old _ hc)
    · rintro i j s z z' ne le
      obtain ⟨bound, keyed, taken⟩ := le j fun e => ne (Subtype.ext e.symm)
      exact ⟨fun ⟨h, a, b, c⟩ => ⟨h, fun _ _ => (bound ..).trans (a ..), fun _ => (keyed _).trans (b _), taken c⟩,
        fun a y ⟨e, h, f, m⟩ => ⟨e, h, ⟨fun _ _ e => (bound ..).trans (f.1 _ _ e), (keyed _).trans f.2⟩, m⟩⟩
  · simp only [stepBy, if_pos hi]
    rw [move_one fits some' hc hi (notMem_empty _) (hW i hi).1 (hW i hi).2, ← PMF.map_bind]
    refine congrArg _ ((PMF.bind_map ..).trans (congrArg _ (funext fun x => ?_)))
    rw [move_one (z := (_, z.2)) fits some' (update_self ..) hi (notMem_empty _) (hW i hi).1 (hW i hi).2]
    simp only [update_idem]
    erw [Option.elim_some, PMF.pure_bind]
    rfl

end Glaze.Game.Joined.Run
