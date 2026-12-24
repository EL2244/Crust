import Ml87.Glaze.Joined.Proof.Engine.Values
-- A copy of `Glaze.Joined.Proof.Engine.Gives` at the constants of ML-DSA-87.
/-! # The redraw gives the honest members what the late session deals -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Function Classical
open Finset hiding image
open Moulin (Fp)
open Moulin.Engine (Results Setup Account Secrets Heard Var Sh share part prior)
open MoulinUnaided.Engine (Consistent honestPart)

/-- Place `i` of the values of a list of formulas. -/
def placeOf (l : List Form) (i : ℕ) : (Form → Fp) →+ Score where
  toFun g := down ((l.map g).getD i 0)
  map_zero' := by cases h : l[i]? <;> simp [h, down_eq]
  map_add' g g' := by cases h : l[i]? <;> simp [h, down_eq]
/-- A quartet is additive in the values of the formulas. -/
def quartetOn (l : List Form) (k : ℕ) : (Form → Fp) →+ Quartet where
  toFun g := quartetAt (l.map g) k
  map_zero' := Prod.ext (funext fun _ => (placeOf l _).map_zero) (funext fun _ => (placeOf l _).map_zero)
  map_add' g g' := Prod.ext (funext fun _ => (placeOf l _).map_add g g') (funext fun _ => (placeOf l _).map_add g g')
theorem quartetAt_past {y : List Fp} {k : ℕ} (h : y.length ≤ 8 * k) : quartetAt y k = 0 := by
  have e {i} (hi : 8 * k ≤ i) : down (y.getD i 0) = 0 := by rw [List.getD_eq_default _ _ (by omega), down_eq, map_zero]
  exact Prod.ext (funext fun _ => e (by omega)) (funext fun _ => e (by omega))

section
variable {G : Setup}
theorem on_zero (f : Form) : f.on 0 = 0 := by simp [Moulin.Engine.Form.on]
theorem on_rest {ι : Type} (f : Form) (T : Finset ι) (v : Var → Fp) (x : ι → Var → Fp) :
    f.on (v - ∑ o ∈ T, x o) + ∑ o ∈ T, f.on (x o) = f.on v := by
  simp only [Moulin.Engine.Form.on, Pi.sub_apply, Finset.sum_apply, mul_sub, sum_sub_distrib, mul_sum]
  rw [sum_comm, sub_add_cancel]
attribute [local irreducible] Moulin.Engine.Form.on
theorem share_eq (P : Finset (Moulin.Engine.Party G)) (j) (s : Sh G) :
    share P j s = s.1 (some j) + if ∀ i ∈ P, j ≤ i then s.2 else 0 := by
  unfold share; split_ifs <;> rfl
theorem part_eq (o) (s : Sh G) : part o s = s.1 o := rfl
theorem name_other (a : Account G) (u : Secrets) (f : Form) {o} (h : o ≠ some a.h) : (a.name u f).1 o = f.on (a.σ o) :=
  congrArg f.on (if_neg h)
/-- The shares of the members and of the coordinator sum to the value. -/
theorem shares_sum (a : Account G) (u : Secrets) (hh : a.h ∈ a.t.old) (hz : ∀ j ∉ a.t.old, a.σ (some j) = 0) (f : Form) :
    ∑ j ∈ a.t.old, share a.t.old j (a.name u f) + f.on (a.σ none) = f.on (a.L.exact u.1) + f.2 := by
  have ne : a.t.old.Nonempty := ⟨_, hh⟩
  have c : ∑ j ∈ a.t.old, (if ∀ i ∈ a.t.old, j ≤ i then (a.name u f).2 else 0) = f.2 := by
    rw [sum_eq_single_of_mem (a.t.old.min' ne) (min'_mem _ _), if_pos fun i hi => min'_le _ i hi]
    exacts [rfl, fun j hj n => if_neg fun h => n (le_antisymm (h _ (min'_mem _ _)) (min'_le _ _ hj))]
  have s : ∑ j ∈ a.t.old, (a.name u f).1 (some j) = ∑ j, (a.name u f).1 (some j) := sum_subset (subset_univ _) fun j _ hj => by
    rw [name_other a u f (o := some j) fun e => hj (Option.some.inj e ▸ hh), hz j hj, on_zero]
  have t : ∑ o, (a.name u f).1 o = f.on (a.L.exact u.1) := by
    rw [← add_sum_erase _ _ (mem_univ (some a.h)), sum_congr rfl fun o ho => name_other a u f (ne_of_mem_erase ho), ← filter_ne']
    exact (congrArg (f.on · + _) (if_pos rfl)).trans (on_rest ..)
  rw [Fintype.sum_option, name_other a u f (o := none) nofun] at t
  simp only [share_eq]
  rw [sum_add_distrib, c, s, ← t, add_right_comm, add_comm (f.on (a.σ none))]
/-- The share of another holder does not read the secrets. -/
theorem share_other (a : Account G) (u u' : Secrets) {j} (h : j ≠ a.h) (f : Form) :
    share a.t.old j (a.name u' f) = share a.t.old j (a.name u f) := by
  rw [share_eq, share_eq, name_other a u f (by simpa using h), name_other a u' f (by simpa using h),
    show (a.name u' f).2 = f.2 from rfl, show (a.name u f).2 = f.2 from rfl]
end

/-- The coins by quartets. -/
def regroup (r : Request) (F : Type) : (Fin r.A → F) ≃ (Fin r.G → Fin 4 → F) where
  toFun z g p := z ⟨4 * g + p, by unfold Request.A; omega⟩
  invFun y k := y ⟨k / 4, by have := k.2; unfold Request.A at this; omega⟩ ⟨k % 4, by omega⟩
  left_inv z := funext fun k => congrArg z (Fin.ext (by simp only; omega))
  right_inv y := funext₂ fun g p => congrArg₂ y (Fin.ext (by simp only; omega)) (Fin.ext (by simp only; omega))
theorem held_getD (r : Request) (cells t) {β : Type} [Zero β] (e : Form → β) {k : ℕ} (hk : k < r.A) :
    ((r.held cells t).map e).getD (2 * k) 0 = e ((r.wires cells t k).E r.n r.far r.w) ∧ ((r.held cells t).map e).getD (2 * k + 1) 0 = e (-(r.wires cells t k).x .mask) := by
  have a : 2 * k < 2 * r.A := by omega
  have b : 2 * k + 1 < 2 * r.A := by omega
  simp only [Request.held, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range a, List.getElem?_range b, Option.map_some, Option.getD_some,
    Nat.mul_mod_right, Nat.mul_div_cancel_left k two_pos, if_true, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega, one_ne_zero, if_false, and_self]

variable [Cap]
variable {Γ : Setting} {C : Finset (Party Γ.ρ)}
/-- The values at the pass, from uniform bits. -/
theorem values_eq (p : Late Γ) (v : Transcript Γ) : let r := request p.order
    p.values v = (Common.unif (Fin r.A → Free r.n r.w)).map fun z => padWith 0 fun g : Fin r.G =>
      let E : Four := fun q => coinOf r.n p.order.line.far r.w (regroup r _ z g q); (E, v.links.getD g 0 - linkOf v.lam E 0) := by
  intro r
  have q (f : Four → Quartet) : p.order.line.quartet.map (fun x => f x.1) = (Common.unif (Fin 4 → Free r.n r.w)).map fun y => f fun q => coinOf r.n p.order.line.far r.w (y q) := by
    have : p.order.line.quartet.map Prod.fst = each 4 fun _ => p.order.line.coin.map fun E => (E.1 : Score) := by
      show PMF.map _ (PMF.bind _ fun _ => PMF.bind _ fun _ => PMF.pure _) = _
      simp only [PMF.map_bind, PMF.pure_map, PMF.bind_const]
      exact PMF.bind_pure _
    rw [show (fun x : Quartet => f x.1) = f ∘ Prod.fst from rfl, ← PMF.map_comp, this, ← drawn, Ladder.each_map _ _ fun _ => coinOf _ _ _, Ladder.each_unif, PMF.map_comp]
    rfl
  have e := funext fun g : Fin p.order.quartets => q fun E => (E, v.links.getD g 0 - linkOf v.lam E 0)
  show PMF.map _ (each _ _) = _
  rw [e, Ladder.each_map, Ladder.each_unif, PMF.map_comp]
  exact (congrArg (PMF.map _) (unif_map_equiv (regroup r (Free r.n r.w))).symm).trans (PMF.map_comp ..)
/-- **Lemma A5, on the redraw.** The redraw gives the values of the late session. -/
theorem values {a : Account (setup Γ C)} {u out v w} (hc : Consistent layout w a u out) (hm : Matches a out v) :
    (given prior (a.Agrees u)).map (fun u' => quartetAt (out.held.map (ev (a.L.exact u'.1)))) =
      ({ set := a.t.old, order := order a.t, last := a.h } : Late Γ).values v := by
  obtain ⟨sv, hL⟩ := account_served hc
  have ok := sv.2
  have run := hc.2.1.2.2.2.2.2
  rw [hL, show (Request.layout _ True _).run a.cells a.g₀ = Request.program _ a.cells from if_pos trivial] at run
  obtain ⟨roots, t, lam, vals, seen₀, len, ho, split, seen⟩ := running _ _ ok.2.1 run
  have agrees := agrees_iff ok hL sv.batch roots len split seen u
  rw [funext fun u' => propext (agrees u'), values_eq, ho, hL]
  set r := request (order a.t) with hr
  refine redraw_law ok roots (fun x => quartetAt (List.map (ev (Moulin.Engine.Layout.exact _ x)) _)) _ ((agrees u).1 hc.2.2.2.2.1) fun x hx => funext fun g => ?_
  by_cases hg : g < r.G
  swap
  · rw [padWith, dif_neg hg]
    exact quartetAt_past (by simp only [Request.held, List.length_map, List.length_range, Request.A]; omega)
  have lt (p : Fin 4) : 4 * g + p < r.A := by unfold Request.A; omega
  have coin (p : Fin 4) : down (((r.held a.cells t).map (ev ((r.layout True (setup Γ C)).exact x))).getD (2 * (4 * g + p)) 0) =
      coinOf r.n (order a.t).line.far r.w (r.free a.cells x (4 * g + p)) := by
    rw [(held_getD r a.cells t _ (lt p)).1, down_eq]; exact coin_true rfl _ ok roots hx (lt p)
  rw [padWith, dif_pos hg]
  refine Prod.ext (funext coin) (funext fun j => ?_)
  have last : (a.seen.reverse.take (4 * (order a.t).quartets)).reverse = (r.links a.cells t lam).zip vals := by
    have l : ((r.links a.cells t lam).zip vals).reverse.length = 4 * (order a.t).quartets := by
      rw [List.length_reverse, List.length_zip, Request.links_eq, List.length_map, List.length_range, min_eq_left len]; rfl
    rw [split, List.reverse_append, ← l, List.take_left, List.reverse_reverse]
  have m := hm g hg j
  rw [last, List.getElem?_zip_eq_some, Request.links_eq, List.getElem?_map, List.getElem?_range (lt j), ho] at m
  have tr := hx.2.2 _ (lt j)
  have m1 : r.linked a.cells t lam (4 * g + j) - (r.wires a.cells t (4 * g + j)).x .mask =
      (r.held a.cells t).getD (2 * (4 * g + j) + 1) 0 + ∑ p : Fin 4, up (v.lam p j) • (r.held a.cells t).getD (2 * (4 * g + p)) 0 := Option.some.inj m.1
  have m2 : vals[4 * g + j]? = some (up (v.links.getD g 0 j)) := m.2
  rw [List.getD_eq_getElem?_getD, m2, Option.getD_some, m1, map_add, map_sum] at tr
  have id' {k} : (r.held a.cells t).getD k 0 = ((r.held a.cells t).map id).getD k 0 := by rw [List.map_id]
  simp only [id', (held_getD r a.cells t id (lt _)).1, (held_getD r a.cells t id (lt _)).2, id, map_smul, smul_eq_mul] at tr
  show down (((r.held a.cells t).map (ev ((r.layout True (setup Γ C)).exact x))).getD (2 * (4 * g + j) + 1) 0) = v.links.getD g 0 j - (0 + ∑ p, coinOf r.n (order a.t).line.far r.w (r.free a.cells x (4 * g + p.val)) • v.lam p) j
  rw [(held_getD r a.cells t _ (lt j)).2, ← down_up (v.links.getD g 0 j), tr, down_eq, down_eq, map_add, map_sum, zero_add, Finset.sum_apply, add_sub_assoc,
    sum_congr rfl fun p _ => ?_, sub_self, add_zero]
  rw [map_mul, ← down_eq, down_up, Pi.smul_apply, smul_eq_mul, mul_comm, ← coin p, (held_getD r a.cells t _ (lt p)).1, down_eq]

/-- **Lemma A5, on the program**, for each list of tosses. -/
theorem gives_at {a : Account (setup Γ C)} {u out v w} (hc : Consistent layout w a u out) (hm : Matches a out v) :
    (given prior (a.Agrees u)).map (fun u' i => quartetAt ((honestPart (a.entry u' out)).shares i)) = dealt a u out v := by
  obtain ⟨hh, hC⟩ := mem_sdiff.1 hc.2.1.2.2.2.1
  have hz := fun j hj => (hc.2.1.2.2.2.2.1 j hj).1
  rw [dealt, ← values hc hm, PMF.map_comp]
  congr 1
  funext u' i g
  show quartetAt (if i ∈ a.t.old \ C then out.held.map fun f => share a.t.old i (a.name u' f) else []) g =
    Late.dealt _ _ _ _ (quartetAt (out.held.map (ev (a.L.exact u'.1)))) i g
  rw [Late.dealt]
  dsimp only
  have N {l} (e : l ≠ a.h) (hl : l ∈ a.t.old \ C) : named a u out l g = quartetOn out.held g fun f => share a.t.old l (a.name u' f) := by
    rw [named, if_pos hl]
    exact congrArg (quartetOn out.held g) (funext fun f => (share_other a u u' e f).symm)
  by_cases e : i = a.h
  · subst e
    have S (T : Finset _) (hT : ∀ l, l ∈ T ↔ l ∈ a.t.old.erase a.h ∧ l ∉ C) : ∑ l ∈ T, named a u out l g =
        quartetOn out.held g (∑ l ∈ (a.t.old.erase a.h).filter (· ∉ C), fun f => share a.t.old l (a.name u' f)) := by
      rw [map_sum]
      exact sum_congr (Finset.ext fun l => (hT l).trans (mem_filter (p := (· ∉ C))).symm) fun l hl => N (ne_of_mem_erase (mem_filter.1 hl).1)
        (mem_sdiff.2 ⟨mem_of_mem_erase (mem_filter.1 hl).1, (mem_filter.1 hl).2⟩)
    rw [if_pos (mem_sdiff.2 ⟨hh, hC⟩), if_pos rfl, S]
    swap; · exact fun l => by simp only [mem_filter]
    refine Eq.trans ?_ (((quartetOn out.held g).map_sub ..).trans (congrArg (· - _) ((quartetOn out.held g).map_sub ..)))
    refine congrArg (quartetOn out.held g) (funext fun f => ?_)
    have s := shares_sum a u' hh hz f
    have c : ∑ j ∈ a.t.old ∩ C, share a.t.old j (a.name u f) = ∑ j ∈ (a.t.old.erase a.h).filter (· ∈ C), share a.t.old j (a.name u' f) :=
      sum_congr (by ext j; simp only [mem_inter, mem_filter, mem_erase]; exact ⟨fun h => ⟨⟨fun e => hC (e ▸ h.2), h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩)
        fun j hj => (share_other a u u' (ne_of_mem_erase (mem_filter.1 hj).1) f).symm
    rw [← add_sum_erase _ _ hh, ← sum_filter_add_sum_filter_not (a.t.old.erase a.h) (· ∈ C)] at s
    rw [Pi.sub_apply, Pi.sub_apply, Finset.sum_apply, c, part_eq, name_other a u f (o := none) nofun, ev_apply, ← s]
    ring
  · rw [if_neg e]
    split_ifs with hi
    · exact (N e hi).symm
    · rw [named, if_neg hi]; exact quartetAt_past (Nat.zero_le _)
omit [Cap] in
theorem gives : Gives := @fun _ _ _ _ _ _ _ _ hc hm => gives_at hc hm

end Glaze.Game.Joined.OnEngine
