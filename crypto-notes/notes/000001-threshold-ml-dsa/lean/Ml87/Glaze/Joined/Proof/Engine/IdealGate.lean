import Ml87.Glaze.Joined.Proof.Engine.Sitting
-- A copy of `Glaze.Joined.Proof.Engine.IdealGate` at the constants of ML-DSA-87.
/-! # The simulator's account at the gate fits what was named before -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Function Classical
open Finset hiding image
open Moulin (Fp)
open Moulin.Engine (World Crs Account Var honest share part)
variable [Cap]
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {r : ℕ} {s : Crs (setup Γ C)} {z : Desk Γ C} {fed : Feeds Γ} {w : World (setup Γ C)} {l : Pools Γ} {tab : Table Γ}
  {id : Sid} {c : ℕ} {a : Lane (setup Γ C)} {p : Late Γ}

/-- The record with no named part. -/
def undue (p : Late Γ) : Late Γ := { p with due := none }
def stripped (l : Pools Γ) : Pools Γ := fun id => (l id).map undue
theorem stripped_update (l : Pools Γ) (id) (q : Option (Late Γ)) : stripped (update l id q) = update (stripped l) id (q.map undue) := funext fun id' => by
  by_cases e : id' = id
  · subst e; simp only [stripped, update_self]
  · simp only [stripped, update_of_ne e]
/-- Once all honest members are seated, the named part is the value less their shares. -/
def Due (z : Desk Γ C) (l : Pools Γ) (tab : Table Γ) : Prop := ∀ id, ∀ t ∈ z.task id, ∀ p ∈ l id, (∀ i ∈ t.old \ C, z.seat (id, i) ≠ none) →
  p.due = some ((tab (id, p.last)).2 - ∑ j ∈ t.old \ C, (tab (id, j)).1)
theorem Due.update (h : Due z l tab) {f : Late Γ → Late Γ} (hf : ∀ p, (f p).due = p.due ∧ (f p).last = p.last) : Due z (update l id ((l id).map f)) tab := fun id' t ht p' e all => by
  by_cases n : id' = id
  · subst n
    rw [update_self] at e
    obtain ⟨p, e', rfl⟩ := Option.map_eq_some_iff.1 e
    rw [(hf p).1, (hf p).2]; exact h _ t ht p e' all
  · exact h _ t ht p' ((update_of_ne n ..).symm.trans e) all

/-- The view of an ended run fits its account. -/
theorem matches_of {κ : Ended (setup Γ C)} {v : Transcript Γ} {x seen told} (len : v.links.length = (order a.dg.1).quartets)
    (sn : κ.seen = seen ++ (linking a.dg (columns v.lam ++ x)).zip (said (.vouch id v))) : Matches (w.past (rules r) s a κ) ⟨told, outputs a.dg⟩ v := fun g hg j => by
  have hg : g < (wanted a.dg).G := hg
  have l₁ : (linking a.dg (columns v.lam ++ x)).length = 4 * (order a.dg.1).quartets := by simp only [linking, Request.links, List.length_map, List.length_range]; rfl
  have l₂ : ((linking a.dg (columns v.lam ++ x)).zip (said (.vouch id v))).reverse.length = 4 * (order a.dg.1).quartets := by
    rw [List.length_reverse, List.length_zip, l₁, said, List.length_append, (flat_links _).1, len]; omega
  show (κ.seen.reverse.take (4 * (order a.dg.1).quartets)).reverse[4 * g + j]? = _
  rw [sn, List.reverse_append, ← l₂, List.take_left, List.reverse_reverse, List.getElem?_zip_eq_some]
  refine ⟨link_form _ _ _ _ _ hg j, ?_⟩
  rw [said, List.getElem?_append_left (by rw [(flat_links _).1, len]; have : g < (order a.dg.1).quartets := hg; omega)]
  exact (flat_links _).2 g (len ▸ hg) j
theorem values_congr {G : Moulin.Engine.Setup} (D : Moulin.Engine.Scene G) {σ σ' : Var → Fp} (h : ∀ y, σ (.inl y) = σ' (.inl y)) (v) : D.values σ v = D.values σ' v := by
  simp only [Moulin.Engine.Scene.values, h]
attribute [local irreducible] Moulin.Engine.Form.on in
/-- What an account gives to the coordinator and the corrupt members. -/
theorem outside_eq {A : Account (setup Γ C)} {u out val} {σ : Party Γ.ρ → Var → Fp} (hh : A.h ∈ A.t.old \ C) (h0 : A.σ none = val - ∑ j, if j ∈ A.t.old \ C then σ j else 0)
    (h1 : ∀ j ∈ C, A.σ (some j) = 0) : outside A u out = quartetAt (out.held.map (ev val)) - ∑ j ∈ A.t.old \ C, quartetAt (out.held.map (portion A.t j (σ j))) := funext fun g => by
  rw [Pi.sub_apply, Finset.sum_apply]
  refine Eq.trans ?_ (((quartetOn out.held g).map_sub ..).trans (congrArg (_ - ·) (map_sum (quartetOn out.held g) (fun j => portion A.t j (σ j)) _)))
  refine congrArg (quartetOn out.held g) (funext fun f => ?_)
  have ne : A.t.old.Nonempty := ⟨_, (mem_sdiff.1 hh).1⟩
  have least : ∑ j ∈ A.t.old, (if ∀ i ∈ A.t.old, j ≤ i then f.2 else 0) = f.2 := by
    rw [sum_eq_single_of_mem (A.t.old.min' ne) (min'_mem _ _), if_pos fun i hi => min'_le _ i hi]
    exact fun j hj n => if_neg fun h => n (le_antisymm (h _ (min'_mem _ _)) (min'_le _ _ hj))
  have bad : ∑ j ∈ A.t.old ∩ C, share A.t.old j (A.name u f) = ∑ j ∈ A.t.old ∩ C, if ∀ i ∈ A.t.old, j ≤ i then f.2 else 0 := sum_congr rfl fun j hj => by
    have n : some j ≠ some A.h := fun e => (mem_sdiff.1 hh).2 (Option.some.inj e ▸ (mem_inter.1 hj).2)
    rw [share_eq, name_other _ u f n, h1 j (mem_inter.1 hj).2, on_zero, zero_add]
    rfl
  have rest := on_rest f univ val fun j => if j ∈ A.t.old \ C then σ j else 0
  have good : ∑ j, f.on (if j ∈ A.t.old \ C then σ j else 0) = ∑ j ∈ A.t.old \ C, f.on (σ j) := by
    rw [← sum_subset (subset_univ (A.t.old \ C)) fun j _ q => by rw [if_neg q, on_zero]]
    exact sum_congr rfl fun j q => by rw [if_pos q]
  rw [← sum_inter_add_sum_sdiff A.t.old C] at least
  rw [bad, part_eq, name_other _ u f (o := none) nofun, h0, Pi.sub_apply, Finset.sum_apply, ev_apply, ← rest, good]
  simp only [portion, sum_add_distrib]
  linear_combination least
theorem outside_of {κ : Ended (setup Γ C)} {u told} (hh : a.party ∈ a.dg.1.old \ C) (fresh : ∀ y, κ.σ (.inl y) = freshOf (rules r) s a y) :
    outside (w.past (rules r) s a κ) u ⟨told, outputs a.dg⟩ = truth r s a -
      ∑ j ∈ a.dg.1.old \ C, quartetAt ((outputs a.dg).map (portion a.dg.1 j (((w.run a.dg j).bind (·.kept)).elim 0 (·.σ)))) := by
  rw [truth_eq, values_congr _ (σ' := κ.σ) fun y => (Sum.elim_inl _ _ y).trans (fresh y).symm]
  refine outside_eq (A := w.past (rules r) s a κ) hh rfl fun j hj => ?_
  show (if _ then _ else if _ then _ else _) = _
  rw [if_neg (show ¬ j ∈ a.dg.1.old \ C from fun q => (mem_sdiff.1 q).2 hj), ite_self]
theorem finish_eq {bad N d v} (e : l id = some p) (hd : p.due = some d) (hv : p.vouched p.last = some v) : (late Γ).net bad (.finish id N) l =
    if p.shares = none ∧ ∀ j ∈ p.set, ¬ bad j → p.vouched j = some v then (p.values v).map fun x => ((), update l id (some { p with shares := some (p.dealt bad d N x) })) else pure ((), l) := by
  have : (do pure (← l id, ← (← l id).due, ← (← l id).vouched (← l id).last) : Option _) = some (p, d, v) := by
    simp only [e, Option.bind_eq_bind, Option.bind_some, hd, hv, Option.pure_def]
  exact congrArg (Option.elim · _ _) this
theorem lodge_at {v} (u) (e : l id = some p) :
    lodge (code (id, v)) u l = if p.shares = none then (u v).map fun x => update l id (some { p with shares := some x }) else pure l := by
  simp only [lodge, decode_code, e, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.elim_some]
/-- The written draw and the call `finish` at the gate. -/
theorem closing_tied (h : Seated r s z fed w l tab) (d : Due z l tab) (g : Gate w c a) : Tied (fun u u' => u.1 = u'.1 ∧ Seated r s z fed w u'.2.2 u'.2.1 ∧ u.2.2 = stripped u'.2.2 ∧ Due z u'.2.2 u'.2.1)
    (closing r s drawing w a ((), stripped l)) (closing r s finishing w a (tab, l)) := by
  obtain ⟨κ, hk⟩ := Option.isSome_iff_exists.1 g.2.2.1
  obtain ⟨id, p, v, x, -, tk, e, vo, -, -, tr, fresh, out, len, -, seen, sn⟩ := h.ended g.1 hk
  obtain ⟨_, e', set, ord, hd, -⟩ := h.pools id _ tk
  cases e.symm.trans e'
  have last : p.last = a.party := Option.some.inj (hd.symm.trans g.2.1)
  have all {j} (hj : j ∈ a.dg.1.old \ C) := h.gate g hk out e hj
  have due : p.due = some (outside (w.past (rules r) s a κ) (a.hid (rules r) s κ) ⟨code (id, v), outputs a.dg⟩) := by
    rw [d id _ tk p e fun i hi => (all hi).1, outside_of (h.world.member (List.mem_of_getElem? g.1)) fresh, last, tr, sum_congr rfl fun j hj => (all hj).2.2.2]
  simp only [closing, hk, out, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.elim_some]
  split
  swap; · exact .pure ⟨rfl, h, rfl, d⟩
  rw [drawing, finishing, decode_code, Option.elim_some, finish_eq e due (last ▸ vo), lodge_at _ (show stripped l id = some (undue p) by rw [stripped, e]; rfl),
    if_pos (matches_of (w := w) (r := r) (s := s) len sn), show (undue p).shares = p.shares from rfl]
  by_cases sh : p.shares = none
  swap
  · rw [if_neg sh, if_neg fun q => sh q.1]
    exact .map (.mapR (.pure ⟨rfl, h, rfl, d⟩))
  rw [if_pos sh, if_pos ⟨sh, fun j hj hC => (all (mem_sdiff.2 ⟨set ▸ hj, hC⟩)).2.1⟩, dealt]
  rw [show ({ set := (w.past (rules r) s a κ).t.old, order := order (w.past (rules r) s a κ).t, last := (w.past (rules r) s a κ).h } : Late Γ).values v = p.values v by
    unfold Late.values; rw [ord]; rfl]
  simp only [PMF.map_comp]
  refine .both _ fun x _ => ?_
  have f (X) : update l id (some { p with shares := some X }) = update l id ((l id).map fun p => { p with shares := some X }) := by rw [e]; rfl
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp only [comp]
  · rw [f]
    exact h.follows (Follows.update fun p t => ⟨⟨t.1, t.2, t.3, t.4, t.5⟩, ⟨rfl, rfl, rfl, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩, rfl⟩)
  · rw [stripped_update]
    refine congrArg (fun X => update (stripped l) id (some { undue p with shares := some X })) (funext₂ fun i g => ?_)
    simp only [Late.dealt, last, set]; rfl
  · rw [f]; exact d.update fun _ => ⟨rfl, rfl⟩

end Glaze.Game.Joined.OnEngine
