import Ml87.Glaze.Centred.Game.Proof.Pool.Flags
import Ml87.Glaze.Groups.Proof.Pool.SplitGuard
import Ml87.Glaze.Groups.Proof.Pool.SplitMiddle
import Ml87.Glaze.Groups.Proof.Pool.Plan
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.Split` for keys on small groups.
/-! # The shares in the scores may be dealt apart from the session, and ties are masks alone -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Glaze.Game.Hybrid.Apart
open Finset hiding image
namespace Apart
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {set split : Bool} {s s' : CoinSt Γ} {b : BaseSt Γ} {v : Cellar Γ}

section
variable (g : Veiled C s s') (h : Holds C s b v)
include g
theorem Veiled.put (id : Sid) {p : Late Γ} (good : Good C (fun i => s.lam (id, i)) p) :
    Veiled C { s with coins := update s.coins id (some p) } { s' with coins := update s'.coins id (some (veil p)) } := by
  refine ⟨fun id' => ?_, g.lam, fun id' => ?_, fun id' i => ?_⟩ <;> by_cases c : id' = id
  · subst c; simp only [update_self, Option.map_some]
  · simp only [update_of_ne c, g.coins]
  · subst c; simpa only [update_self, Option.mem_def, Option.some.injEq, forall_eq'] using good
  · simpa only [update_of_ne c] using g.good id'
  · subst c; simp only [update_self, reduceCtorEq, false_imp_iff]
  · simpa only [update_of_ne c] using g.empty id' i
include h
theorem put (id : Sid) {p : Late Γ} (good : Good C (fun i => s.lam (id, i)) p) (same : ∀ n, dealtOf C n p = (s.coins id).bind (dealtOf C n)) :
    Veiled C { s with coins := update s.coins id (some p) } { s' with coins := update s'.coins id (some (veil p)) } ∧
      Holds C { s with coins := update s.coins id (some p) } b v := by
  refine ⟨g.put id good, fun ℓ => ?_, h.real, h.lams, h.pads⟩
  by_cases c : ℓ.1 = id
  · simp only [h.dealt, c, update_self, Option.bind_some, same]
  · simp only [h.dealt, update_of_ne c]
/-- A change of a session that reads and writes no share. -/
theorem change (id : Sid) (f : Late Γ → Late Γ) (hf : ∀ p ∈ s.coins id, Good C (fun i => s.lam (id, i)) p →
    f (veil p) = veil (f p) ∧ Good C (fun i => s.lam (id, i)) (f p) ∧ ∀ n, dealtOf C n (f p) = dealtOf C n p) :
    Veiled C { s with coins := update s.coins id ((s.coins id).map f) } { s' with coins := update s'.coins id ((s'.coins id).map f) } ∧
      Holds C { s with coins := update s.coins id ((s.coins id).map f) } b v := by
  rw [g.coins]
  rcases hp : s.coins id with _ | p
  · have : s'.coins id = none := by rw [g.coins, hp]; rfl
    simp only [Option.map_none]
    rw [← hp, update_eq_self, hp, ← this, update_eq_self]
    exact ⟨g, h⟩
  · obtain ⟨a, b, c⟩ := hf p hp (g.good id p hp)
    simp only [Option.map_some, a]
    exact put g h id b fun n => by rw [c, hp]; rfl
theorem keeps_finish (id named) : Keeps C set split s s' b v (.inl (.net (.finish id named))) := by
  simp only [Keeps, coinLayer, guards, lawWith_map, lawWith_sample, g.coins, PMF.map_comp]
  have still : Exact (After C) (PMF.pure (((), s), b)) (PMF.pure (((), s'), v)) := Coupled.pure ⟨rfl, g, h⟩
  rcases hp : s.coins id with _ | p
  · erw [PMF.pure_map]; exact still
  rcases hd : p.due with _ | due
  · simp only [veil, hd, Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.elim_none]
    erw [PMF.pure_map]; exact still
  rcases hv : p.vouched p.last with _ | w
  · simp only [veil, hd, hv, Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.elim_none]
    erw [PMF.pure_map]; exact still
  by_cases a : p.shares = none ∧ ∀ l ∈ p.set, l ∉ C → p.vouched l = some w
  swap
  · simp only [veil, hd, hv, Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.elim_some, Option.map_eq_none_iff, if_neg a]
    erw [PMF.pure_map]; exact still
  have plain : veil p = p := by rw [veil, a.1, Option.map_none, ← a.1]
  simp only [plain, hd, hv, Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.elim_some, if_pos a, lawWith_map]
  have good := g.good id p hp
  have one (n : ℕ) : ∀ z ∈ (v.1 (id, n)).1.lams, z = w.lam := fun z hz => by
    obtain ⟨i, hi⟩ := h.lams _ z hz
    have m := mem_sdiff.1 (good.linked i (by rw [hi]; nofun))
    exact Option.some.inj (hi.symm.trans (good.vouched i m.2 w (a.2 i m.1 m.2)).1)
  have key := loop_cells (lab := Prod.fst) (masking C set split) (drawn split) (m := p.order.quartets)
    (fun n => ((id, n), .deal (lotOf C p n) p.last (fun l => (named l n).1) w.lam)) (fun n n' e => Fin.ext (Prod.mk.inj e).2) p.order.line.quartet
    (fun n x => (0, { (v.1 (id, n)).1 with lams := [], dealt := some (lotOf C p n, (lotOf C p n).shares p.last (fun l => (named l n).1) x.1) }, (v.1 (id, n)).2))
    v.1 v.2 fun n => by
      rw [drawn, act, if_pos ⟨by simp only [h.dealt, dealtOf, hp, a.1, Option.bind_some, Option.bind_none], good.last, one n⟩, lawWith_map,
        lawWith_sample, PMF.map_comp, PMF.map_comp]; rfl
  simp only [Late.values, PMF.monad_map_eq_map, Ladder.each_map, PMF.map_comp]
  refine key.maps fun x r e => ?_
  let X : ℕ → Quartet := padWith 0 fun n : Fin p.order.quartets => ((x n).1, w.links.getD n 0 - linkOf w.lam (x n).1 0)
  let p₁ : Late Γ := { p with shares := some (p.dealt (· ∈ C) due named X) }
  have hid : veil { p with shares := some (p.dealt (· ∈ C) due named (padWith 0 fun n : Fin p.order.quartets => (0, w.links.getD n 0))) } = veil p₁ := by
    simp only [veil, p₁, Option.map_some, hv, Option.elim_some]
    congr 2; funext i n
    by_cases c : i = p.last
    · simp only [Late.dealt, if_pos c, map_sub, X, padWith]
      split_ifs <;> simp [linking, linkOf]
    · simp only [Late.dealt, if_neg c]
  have cells (ℓ) : (r.2.1 ℓ).1.dealt = (update s.coins id (some p₁) ℓ.1).bind (dealtOf C ℓ.2) ∧ (r.2.1 ℓ).1.real = (v.1 ℓ).1.real ∧
      (r.2.1 ℓ).1.lams ⊆ (v.1 ℓ).1.lams ∧ (r.2.1 ℓ).2 = (v.1 ℓ).2 := by
    by_cases c : ℓ.1 = id ∧ ℓ.2 < p.order.quartets
    · obtain ⟨id', n⟩ := ℓ
      obtain ⟨rfl, c⟩ := c
      rw [e.1 ⟨n, c⟩]
      refine ⟨?_, rfl, List.nil_subset _, rfl⟩
      simp only [update_self, Option.bind_some, dealtOf, p₁, if_pos c]
      refine congrArg (fun z => some (_, z)) (funext fun i => ?_)
      by_cases z : i = p.last
      · subst z
        have : (p.set \ C).erase p.last = {l ∈ p.set.erase p.last | l ∉ C} := by ext; simp [and_assoc]
        simp only [Lot.shares, update_self, Late.dealt, if_true, lotOf, hd, Option.getD_some, X, padWith, dif_pos c, Prod.fst_sub, Prod.fst_sum, this]
      · simp only [Lot.shares, update_of_ne z, Late.dealt, if_neg z]
    · rw [e.2.1 ℓ fun k z => c (by subst z; exact ⟨rfl, k.2⟩)]
      refine ⟨?_, rfl, fun _ z => z, rfl⟩
      by_cases c' : ℓ.1 = id
      · simp only [h.dealt, c', hp, update_self, Option.bind_some, dealtOf, a.1, Option.bind_none, p₁, if_neg fun z => c ⟨c', z⟩]
      · simp only [h.dealt, update_of_ne c']
  simp only [comp_apply, ← hd, hid]
  refine ⟨rfl, g.put id (p := p₁) ⟨good.last, good.vouched, good.linked, fun _ l hl => by rw [a.2 l (mem_sdiff.1 hl).1 (mem_sdiff.1 hl).2]; nofun⟩,
    fun ℓ => (cells ℓ).1, fun _ _ => by rw [(cells _).2.1]; exact h.real .., fun ℓ z hz => h.lams ℓ z ((cells ℓ).2.2.1 hz), ?_⟩
  rw [e.2.2, show Prod.snd ∘ r.2.1 = Prod.snd ∘ v.1 from funext fun ℓ => (cells ℓ).2.2.2]
  exact h.pads
theorem keeps_net (x) : Keeps C set split s s' b v (.inl (.net x)) := by
  rcases x with ⟨id, S, B, last⟩ | ⟨id, A⟩ | ⟨id, due⟩ | id | ⟨id, named⟩
  pick_goal 5
  · exact keeps_finish g h id named
  all_goals
    simp only [Keeps, coinLayer, guards, lawWith_map, lawWith_sample]
    erw [PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_map]
    refine Coupled.pure ?_
  · refine ⟨rfl, ?_⟩
    simp only [g.coins, Option.map_eq_none_iff]
    split_ifs with a
    · exact put g h id (p := { set := S, order := B, last }) ⟨mem_sdiff.2 a.2.2.2, nofun, fun l z => absurd (g.empty id l a.1) z, fun z => absurd rfl z⟩
        fun n => by rw [a.1]; rfl
    · exact ⟨g, h⟩
  · exact ⟨rfl, change g h id _ fun p _ q => ⟨rfl, ⟨q.last, q.vouched, q.linked, q.passed⟩, fun _ => rfl⟩⟩
  · refine ⟨rfl, change g h id _ fun p _ q => ?_⟩
    by_cases a : ∃ l ∈ p.set, l ∉ C ∧ l ∉ p.sealed
    · have hu : p.shares = none := by
        by_contra z
        obtain ⟨l, a₁, a₂, a₃⟩ := a
        obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (q.passed z l (mem_sdiff.2 ⟨a₁, a₂⟩))
        exact a₃ (q.vouched l a₂ w hw).2
      rw [if_pos a, if_pos (by exact a)]
      exact ⟨rfl, ⟨q.last, q.vouched, q.linked, q.passed⟩, fun _ => by simp only [dealtOf, hu, Option.bind_none]⟩
    · rw [if_neg a, if_neg (by exact a)]; exact ⟨rfl, q, fun _ => rfl⟩
  · refine ⟨?_, g, h⟩
    simp only [g.coins]; cases s.coins id <;> rfl
theorem keeps_own (i x) : Keeps C set split s s' b v (.inl (.own i x)) := by
  simp only [Keeps, coinLayer, guards, lawWith_sample]
  rcases x with ⟨id, S, B⟩ | ⟨id, L⟩ | ⟨id, sd, lam⟩ | ⟨id, w⟩ | id <;> simp only [owning]
  · erw [PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_map]
    refine Coupled.pure ?_
    simp only [After, g.coins]
    rcases hp : s.coins id with _ | p
    · exact ⟨rfl, g, h⟩
    have q := g.good id p hp
    simp only [Option.map_some, Option.elim_some]
    by_cases a : p.set = S ∧ p.order = B ∧ i ∈ S ∧ i ∈ p.admitted ∧ i ∉ p.taken
    · rw [if_pos a, if_pos (by exact a)]
      exact ⟨rfl, put g h id (p := { p with taken := insert i p.taken }) ⟨q.last, q.vouched, q.linked, q.passed⟩ fun _ => by rw [hp]; rfl⟩
    · rw [if_neg a, if_neg (by exact a)]; exact ⟨rfl, g, h⟩
  · erw [PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_map]
    refine Coupled.pure ⟨rfl, change g h id _ fun p _ q => ?_⟩
    by_cases a : i ∈ p.taken
    · rw [if_pos a, if_pos (by exact a)]
      exact ⟨rfl, ⟨q.last, fun l hl w hw => ⟨(q.vouched l hl w hw).1, mem_insert_of_mem (q.vouched l hl w hw).2⟩, q.linked, q.passed⟩, fun _ => rfl⟩
    · rw [if_neg a, if_neg (by exact a)]; exact ⟨rfl, q, fun _ => rfl⟩
  · erw [PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_map]
    refine Coupled.pure ⟨rfl, change g h id _ fun p _ q => ?_⟩
    by_cases a : i ∈ p.sealed
    · rw [if_pos a, if_pos (by exact a)]; exact ⟨rfl, ⟨q.last, q.vouched, q.linked, q.passed⟩, fun _ => rfl⟩
    · rw [if_neg a, if_neg (by exact a)]; exact ⟨rfl, q, fun _ => rfl⟩
  · have same : (i ∈ C ∨ s'.lam (id, i) = some w.lam ∧ ∀ p ∈ s'.coins id, i ∈ p.sealed) ↔
        i ∈ C ∨ s.lam (id, i) = some w.lam ∧ ∀ p ∈ s.coins id, i ∈ p.sealed := by
      rw [g.coins, g.lam]; cases s.coins id <;> simp [veil]
    by_cases c : i ∈ C ∨ s.lam (id, i) = some w.lam ∧ ∀ p ∈ s.coins id, i ∈ p.sealed
    swap
    · rw [if_neg c, if_neg (mt same.1 c), PMF.pure_map, PMF.pure_map]; exact Coupled.pure ⟨rfl, g, h⟩
    rw [if_pos c, if_pos (same.2 c)]
    erw [PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_map]
    refine Coupled.pure ⟨rfl, change g h id _ fun p hp q => ?_⟩
    by_cases a : (p.opened i).map (·.2) = some w.lam ∧ w.links.length = p.order.quartets
    swap
    · rw [if_neg a, if_neg (by exact a)]; exact ⟨rfl, q, fun _ => rfl⟩
    have old (l) (z : p.vouched l ≠ none) : update p.vouched i ((p.vouched i).or (some w)) l = p.vouched l := by
      by_cases e : l = i
      · subst e; obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 z; rw [update_self, hy]; rfl
      · exact update_of_ne e ..
    rw [if_pos a, if_pos (by exact a)]
    refine ⟨?_, ⟨q.last, fun l hl y hy => ?_, q.linked, fun z l hl => (old l (q.passed z l hl)).trans_ne (q.passed z l hl)⟩, fun _ => rfl⟩
    · by_cases z : p.shares = none
      · simp only [veil, z, Option.map_none]
      · simp only [veil, old _ (q.passed z _ q.last)]
    · by_cases z : p.vouched l = none
      · by_cases e : l = i
        · subst e
          simp only [update_self, z, Option.none_or, Option.mem_def, Option.some.injEq] at hy
          exact hy ▸ ⟨(c.resolve_left hl).1, (c.resolve_left hl).2 p hp⟩
        · simp only [update_of_ne e, z, Option.mem_def, reduceCtorEq] at hy
      · exact q.vouched l hl y (old l z ▸ hy)
  · rw [PMF.pure_map, PMF.pure_map]
    refine Coupled.pure ⟨?_, g, h⟩
    simp only [g.coins, g.lam]
    rcases hp : s.coins id with _ | p
    · rfl
    have q := g.good id p hp
    simp only [veil, Option.map_some, Option.bind_some]
    rcases p.vouched i with _ | y
    · rfl
    simp only [Option.bind_some]
    rcases hu : p.shares with _ | u
    · rfl
    refine congrArg some (funext fun n => ?_)
    by_cases e : i = p.last
    · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (q.passed (by rw [hu]; nofun) _ q.last)
      have m := (mem_sdiff.1 q.last).2
      simp [e, m, hw, (q.vouched _ m w hw).1, linking, linkOf]
    · simp only [if_neg e]
theorem keeps (x : CoinOp Γ ⊕ Rest Γ) : Keeps C set split s s' b v x := by
  rcases x with x | x
  · cases x
    exacts [keeps_net g h _, keeps_own g h _ _, keeps_touch g h _ _ _ _, keeps_share g h _ _ _, keeps_link g h _ _ _, keeps_tie g h _ _ _]
  · simp only [Keeps, coinLayer, guards, lawWith_map, lawWith_call]
    exact (h.other x).maps fun r r' e => ⟨e.1, g, e.2⟩
end
/-- The result and the parts of the base other than the keys have one distribution, that of the middle cells. -/
theorem law_middle {α : Type} (P : Low Γ α) (K : Party Γ.ρ → Party Γ.ρ → B32) :
    ((lawWith (base C true set) (P.serve (coinLayer C split) {}) ({ K := K }, {}, {})).map fun e => (e.1.1, e.2.2)) =
      (Store.served (fun x => base C true set (.inr x)) (Cells.onCells Prod.fst unmasked)
        (Prod.fst <$> (P.serve (guards C) {}).serve (Cells.onCells Prod.fst middle) fun _ => .inl []) (fun _ => some false)
        ({ K := K }, {}, {})).map fun e => (e.1.1, e.2.2) := by
  have run := Exact.run (h := under (base C true set) (coinLayer C split)) (h' := under (celled C set split) (guards C))
    (Inv := fun a a' => Veiled C a.1 a'.1 ∧ Holds C a.1 a.2 a'.2) (fun x a a' e => (keeps e.1 e.2 x).maps fun _ _ z => z) P
    (s := ({}, { K := K }, {}, {})) (t := ({}, fun _ => ({}, fun _ => none), fun _ => some none, { K := K }, {}, {}))
    ⟨⟨fun _ => rfl, rfl, nofun, fun _ _ _ => rfl⟩, fun _ => rfl, fun _ _ => rfl, nofun, rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl, fun _ => (if_neg nofun).symm⟩
  rw [Store.served, ← masked_same split, lawWith_map, lawWith_serve (Cells.onCells Prod.fst (masked split))]
  erw [← drawn_same split]
  rw [lawWith_map, lawWith_serve, lawWith_serve, lawWith_serve]
  simp only [PMF.map_comp]
  exact Exact.eq (run.weaken fun r r' e => Prod.ext e.1 e.2.2.pads.rest)
end Apart
/-- **The shares in the scores may be dealt apart from the session, and ties are masks alone.** -/
theorem split : Split := fun Γ ν C Qa D _ _ _ _ E => by
  have : ((run ν C Qa true true false D).map fun e => (e.1.1, e.2.2)) = (run ν C Qa true true true D).map fun e => (e.1.1, e.2.2) := by
    simp only [run, PMF.map_bind, Apart.law_middle]
  have := congrArg (fun p => (mean p fun e => ind (E e)).toReal) this
  simpa only [mean_map, Hybrid.odds] using this
end Glaze.Game.Joined.Hybrid
