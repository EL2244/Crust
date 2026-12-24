import AllLive.Proof.Box.LateFlagLaw
/-! # A response, on one content -/
noncomputable section
namespace AllLive.Proof.Late
open Classical Common Common.Hop Function
open Finset hiding image
open scoped ENNReal
open Rime.Core.Late (mean_each_two mean_each_swap pmf_ext)
open Rime.Core (each_pmf_map mem_support_each)
variable {r : Row} {C : Finset r.Party} {α β γ : Type} {n : ℕ} {A : Mat} {x : r.Party → Pair} {c : Held.Content r} {i : r.Party}
  {want : Finset (Fin r.K)}

/-- A part of independent values is shown, and the rest is drawn again. -/
theorem resample (p : Fin n → PMF α) (q : Fin n → α → PMF α) (s : Fin n → α → β) (t : Fin n → α → γ)
    (h : ∀ i, ((p i).bind fun a => (q i a).map fun a' => (s i a, t i a')) = (p i).map fun a => (s i a, t i a)) :
    ((each n p).bind fun v => (each n fun i => q i (v i)).map fun v' => (fun i => s i (v i), fun i => t i (v' i))) =
      (each n p).map fun v => (fun i => s i (v i), fun i => t i (v i)) := pmf_ext fun G => by
  have a := mean_each_two p q (fun i a a' => (s i a, t i a')) fun z => G (fun i => (z i).1, fun i => (z i).2)
  simp only [h, each_pmf_map, mean_map] at a
  simp only [mean_bind, mean_map]; exact a.symm
def ask (c : Held.Content r) (i : r.Party) (want : Finset (Fin r.K)) : Held.Content r := { c with asked := update c.asked i (some want) }
def askW (c : Inner.Content r) (i : r.Party) (want : Finset (Fin r.K)) : Inner.Content r := { c with asked := update c.asked i (some want) }
theorem Ok.ask (ok : Ok C c) {f} (hf : c.flags i = some f) (w : Wanted f want) : Ok C (ask c i want) := by
  refine ⟨ok.honest, ok.flagged, ok.done, ok.clean, fun j u h => ?_⟩
  by_cases e : j = i
  · subst e; obtain rfl : want = u := by simpa [Late.ask] using h
    exact ⟨f, hf, w⟩
  · exact ok.asked j u (by simpa [Late.ask, update_of_ne e] using h)
theorem coset_congr {y y' : Pair} (h : image A y = image A y') : coset r A y = coset r A y' := by rw [coset, coset, h]
theorem live_congr {c' : Held.Content r} {j k} (hp : c'.picks = c.picks) (hf : c'.flags = c.flags)
    (h : image A (ys c' j k) = image A (ys c j k)) : live A x c' j k = live A x c j k := by
  rw [live, live, hp, hf, coset_congr h]
theorem again_again (Y Y') : again (ask (again c Y) i want) Y' = again (ask c i want) Y' := by
  simp only [again, ask, Option.map_map]; rfl
/-- What a response shows of the nonces. -/
def shownOf (C : Finset r.Party) (c : Held.Content r) (j : r.Party) (a : Fin r.K → Pair) : Fin r.K → Pair :=
  if (c.y j).isSome then fun k => if c.Released C k then a k else 0 else 0
theorem ask_left (hV : 0 < r.V) (hi : i ∉ C) (na : c.asked i = none)
    (Ψ : (r.Party → Fin r.K → Pair) → Held.Content r → ℝ≥0∞) :
    mean (grid C A x c) (fun Y => Ψ (fun j => shownOf C (ask c i want) j (Y j)) (again (ask c i want) Y)) =
    mean (grid C A x c) fun Y => mean (leftLaw C A x (ask (again c Y) i want)) (Ψ fun j => shownOf C (ask c i want) j (Y j)) := by
  have nr (k) : ¬ c.Released C k := fun h => by obtain ⟨w, hw, -⟩ := h i hi; simp [na] at hw
  let t (j : r.Party) (a : Fin r.K → Pair) : Fin r.K → Pair := if (c.y j).isSome then a else 0
  have tt (Y : r.Party → Fin r.K → Pair) : again (ask c i want) (fun j => t j (Y j)) = again (ask c i want) Y := by
    simp only [again, ask, t]; congr 1; funext j; cases c.y j <;> simp
  have key := resample (fun j => each r.K (entry C A x c j)) (fun j a => each r.K (entry C A x (ask (again c fun _ => a) i want) j))
    (shownOf C (ask c i want)) t fun j => ?_
  · have := congrArg (mean · fun z => Ψ z.1 (again (ask c i want) z.2)) key
    simp only [mean_bind, mean_map, tt] at this
    refine this.symm.trans (mean_congr _ fun Y _ => ?_)
    simp only [leftLaw, mean_map, again_again]; rfl
  by_cases hb : (c.y j).isSome
  swap
  · have hb' : ¬ ((ask c i want).y j).isSome := hb
    simp only [shownOf, t, if_neg hb, if_neg hb']
    exact (congrArg _ (funext fun _ => PMF.map_const _ _)).trans ((PMF.bind_const _ _).trans (PMF.map_const _ _).symm)
  have hb' : ((ask c i want).y j).isSome := hb
  simp only [shownOf, t, if_pos hb, if_pos hb']
  have y (a : Fin r.K → Pair) : ys (ask (again c fun _ => a) i want) j = a := ys_again hb fun _ => a
  have := resample (entry C A x c j) (fun k a => entry C A x (ask (again c fun _ _ => a) i want) j k)
    (fun k a => if (ask c i want).Released C k then a else 0) (fun _ a => a) fun k => ?_
  · refine Eq.trans (congrArg _ (funext fun a => congrArg (PMF.map _) (congrArg _ (funext fun k => ?_)))) this
    have d : Dead C (ask (again c fun _ => a) i want) j k = Dead C (ask (again c fun _ _ => a k) i want) j k := rfl
    rw [entry, entry, d, y, y, live_congr (c := ask (again c fun _ _ => a k) i want)
      (c' := ask (again c fun _ => a) i want) rfl rfl (by rw [y, y])]
  by_cases rel : (ask c i want).Released C k
  · simp only [if_pos rel]
    refine Eq.trans (congrArg _ (funext fun a => ?_)) (PMF.bind_pure_comp _ _)
    rw [entry, if_pos (.inr rel), y, PMF.pure_map]; rfl
  simp only [if_neg rel]
  by_cases d : Dead C c j k
  · rw [entry, if_pos d, PMF.pure_bind, entry, if_pos (.inl (d.resolve_right (nr k))), y]
  · refine Eq.trans (bind_congr_support _ fun a ha => ?_) (PMF.bind_const _ _)
    have nd : ¬ Dead C (ask (again c fun _ _ => a) i want) j k := fun e => e.elim (fun e => d (.inl e)) rel
    rw [entry, if_neg nd, entry, if_neg d, live_congr (c := c) (c' := ask (again c fun _ _ => a) i want) rfl rfl
      (by rw [y]; exact (entry_mem hV ha).1)]
theorem ask_right (hV : 0 < r.V) (ok : Ok C c) {Y} (hY : Y ∈ (grid C A x c).support) :
    rightLaw C A x (ask (again c Y) i want) = (rightLaw C A x c).map (askW · i want) := by
  have b : bare A (again c Y) = bare A c := bare_again fun j _ => funext fun k => (grid_mem hV hY j k).1
  have b' : bare A (ask (again c Y) i want) = askW (bare A c) i want := by rw [← b]; rfl
  rcases hp : c.picks with _ | p
  · rw [right_open hp, right_open (c := ask (again c Y) i want) hp, PMF.pure_map, b']
  · have e : bits C A x (ask (again c Y) i want) p = bits C A x c p := by
      funext j; unfold bits; split_ifs with hj
      · rfl
      · have this (k) : coset r A (ys (ask (again c Y) i want) j k) = coset r A (ys c j k) := coset_congr (by
          rw [show ys (ask (again c Y) i want) j = Y j from ys_again (ok.done (by simp [hp]) j hj) Y]; exact (grid_mem hV hY j k).1)
        simp only [this]; rfl
    rw [rightLaw, rightLaw, show (ask (again c Y) i want).picks = some p from hp, hp, Option.elim_some, Option.elim_some, e, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun u => ?_)
    simp only [view, b', comp]; rfl
/-- The reply of the box of nonces, and the law of the staged game's reply. -/
def sums (C : Finset r.Party) (x : r.Party → Pair) (c : Held.Content r) (want : Finset (Fin r.K)) (k : Fin r.K) : Option (Vec 5 Fq) :=
  if k ∈ want ∧ c.Released C k then (c.picks.bind (· k)).map fun p => ∑ j ∈ Cᶜ, modq ((c.y j).elim 0 (· k) + shift p.c (x j)).1 else none
def sumsW (C : Finset r.Party) (A : Mat) (x : r.Party → Pair) (c : Inner.Content r) (want : Finset (Fin r.K)) :
    PMF (Fin r.K → Option (Vec 5 Fq)) := each r.K fun k => match c.plan.bind fun p => (p k).pick with
  | some p => if k ∈ want ∧ c.Released C k then some <$> realSum r C A p.c x fun j => (c.w j).elim 0 (· k) else pure none
  | none => pure none
theorem flagAt_fun (x : Pair) (c : Rime.Challenge) : flagAt r x (some c) = flagLaw r x c := funext fun y => flagAt_some x y c
theorem sums_law (ok : Ok C c) (ok' : Ok C (ask c i want)) (hi : i ∉ C) (na : c.asked i = none) {b} (hb : b ∈ (rightLaw C A x c).support) :
    (grid C A x c).map (fun Y => sums C x (again (ask c i want) Y) want) = sumsW C A x (askW b i want) want := by
  obtain ⟨pl, rfl, h1, h2⟩ := mem_right hb
  let col (k : Fin r.K) (u : r.Party → Pair) : Option (Vec 5 Fq) := sums C x (again (ask c i want) fun j _ => u j) want k
  have e (Y : r.Party → Fin r.K → Pair) : sums C x (again (ask c i want) Y) want = fun k => col k (Y · k) := by
    funext k
    have this (j) : ((again (ask c i want) Y).y j).elim 0 (· k) = ((again (ask c i want) fun j _ => Y j k).y j).elim 0 (· k) := by
      simp only [again]; cases (ask c i want).y j <;> rfl
    simp only [col, sums, this]; rfl
  refine pmf_ext fun G => ?_
  simp only [mean_map, e]
  rw [grid, mean_each_swap]
  refine Eq.trans (mean_map _ (fun (v : Fin r.K → r.Party → Pair) k => col k (v k)) G).symm (congrArg (mean · G) ?_)
  rw [← each_pmf_map]
  refine congrArg _ (funext fun k => ?_)
  have pk : (pl.bind fun p => (p k).pick) = c.picks.bind (· k) := by
    rcases hp : c.picks with _ | p
    · rw [hp] at h1; cases pl <;> simp_all
    · obtain ⟨u, rfl⟩ := h2 p hp
      simp only [Option.bind_some, planOf]; cases p k <;> rfl
  show _ = (match pl.bind fun p => (p k).pick with
    | some p => if k ∈ want ∧ (ask c i want).Released C k then some <$> realSum r C A p.c x fun j => ((bare A c).w j).elim 0 (· k) else pure none
    | none => pure none)
  rw [pk]
  have cl (u) : col k u = if k ∈ want ∧ (ask c i want).Released C k then (c.picks.bind (· k)).map fun p =>
      ∑ j ∈ Cᶜ, modq (((c.y j).map fun _ _ => u j).elim 0 (· k) + shift p.c (x j)).1 else none := rfl
  rcases hq : c.picks.bind (· k) with _ | q
  · simp only [funext cl, hq, Option.map_none, ite_self]; exact PMF.map_const _ _
  by_cases rel : k ∈ want ∧ (ask c i want).Released C k
  swap
  · simp only [funext cl, if_neg rel]; exact PMF.map_const _ _
  obtain ⟨p, hp, hk⟩ := Option.bind_eq_some_iff.1 hq
  simp only [funext cl, hq, if_pos rel, Option.map_some]
  have en : (fun j => if j ∈ C then pure 0 else after (onCoset A (nonceLaw r) (((bare A c).w j).elim 0 (· k))) (flagLaw r (x j) q.c)) =
      fun j => (entry C A x c j k).map fun a => if j ∈ C then 0 else a := by
    funext j; split_ifs with hj
    · exact (PMF.map_const _ _).symm
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (ok.done (by simp [hp]) j hj)
    obtain ⟨w, hw, kw⟩ := rel.2 j hj
    obtain ⟨f, hf, u⟩ := ok'.asked j w hw
    have nd : ¬ Dead C c j k := fun d => d.elim (fun d => by simp [hp] at d) fun h => by obtain ⟨w, hw, -⟩ := h i hi; simp [na] at hw
    rw [entry, if_neg nd, live, hp, show c.flags j = some f from hf]
    simp only [hk, Option.map_some, flagAt_fun, u.2.2 k kw, bare, ys, hy, Option.elim, Option.getD_some]
    exact (PMF.map_id _).symm
  rw [realSum, en, each_pmf_map, PMF.map_comp]
  refine Eq.trans ?_ (PMF.map_comp _ _ _).symm
  refine congrArg (PMF.map · _) (funext fun u => congrArg some (sum_congr rfl fun j hj => ?_))
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (ok.done (by simp [hp]) j (mem_compl.1 hj))
  simp only [hy, if_neg (mem_compl.1 hj), Option.map_some, Option.elim]
theorem core_ask (hV : 0 < r.V) (ok : Ok C c) (na : c.asked i = none) {f} (hf : c.flags i = some f) (w : Wanted f want) (T : Inner.Cover) :
    Core C A x c (fun b => PMF.pure (some (sums C x (ask b i want) want), ask b i want, T))
      fun b => (sumsW C A x (askW b i want) want).map fun z => (some z, askW b i want, T) := by
  intro Φ Φ' H
  have hi := ok.honest i (ok.flagged i (by simp [hf]))
  have sh (Y) : sums C x (again (ask c i want) fun j => shownOf C (ask c i want) j (Y j)) want = sums C x (again (ask c i want) Y) want := by
    funext k; unfold sums
    by_cases rel : k ∈ want ∧ (ask c i want).Released C k
    · refine (if_pos rel).trans (Eq.trans ?_ (if_pos rel).symm)
      congr 1; funext p; congr 1; funext j
      rcases e : (ask c i want).y j with _ | y <;> simp [again, shownOf, e, rel.2]
    · exact (if_neg rel).trans (if_neg rel).symm
  have := ask_left (A := A) (x := x) (want := want) hV hi na fun Y b => Φ (some (sums C x (again (ask c i want) Y) want), b, T)
  simp only [sh] at this
  simp only [mean_pure, mean_map]
  rw [leftLaw, mean_map]
  refine (Eq.le this).trans ((mean_mono _ fun Y hY => (H _ _ T ((ok.again Y).ask hf w)).trans_eq (by rw [ask_right hV ok hY, mean_map])).trans_eq ?_)
  rw [Common.mean_comm]
  refine mean_congr _ fun b hb => ?_
  rw [← sums_law ok (ok.ask hf w) hi na hb, mean_map]
end AllLive.Proof.Late
