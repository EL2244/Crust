import Ogive.Proof.Three.DirectScore
import Ogive.Proof.Three.NamesMeet
/-! # List in both games, and the first pass of a closing stage -/
noncomputable section
namespace Ogive.Three.Proof.Directing
open Classical Finset Function Common Common.Hop Three.Front Naming
variable {Γ : Setting} {α : Type}
variable (g : Table Γ) (A : Mat) (w : Written Γ) (β : Books Γ) (e : Extra Γ) (i : Γ.Party) (P : Pool Γ) (s : Γ.Party → Pair) (t : Vec 6 Fq) (pk : PK)
  (r : Ask .three Γ) (places : List Attempt)

/-- What is written after the opening of a list of L places. -/
def openW (pid : Hash) (S : Seats Γ) (d : Hash) (L : ℕ) : Written Γ :=
  put w (List.ofFn fun k : Fin L => [(⟨.shift (coinV g A w pid S d) d k, g (.shf pid S d k)⟩ : (x : Point .three Γ) × x.Ans)]).flatten
theorem put_get {l : Entries Γ} {x : Point .three Γ} {y : x.Ans} (h : ⟨x, y⟩ ∈ l) (u : ∀ z ∈ l, z.1 = x → z = ⟨x, y⟩) : put w l x = some y := by
  induction l with
  | nil => cases h
  | cons z l ih =>
    show update (put w l) z.1 (some z.2) x = _
    by_cases c : z.1 = x
    · rw [u z (by simp) c, update_self]
    · rw [update_of_ne (Ne.symm c)]
      exact ih ((List.mem_cons.1 h).resolve_left fun e => c (e ▸ rfl)) fun z hz => u z (List.mem_cons_of_mem _ hz)
theorem openW_get {pid S d L k} (h : k < L) : openW g A w pid S d L (.shift (coinV g A w pid S d) d k) = some (g (.shf pid S d k)) := by
  refine put_get w (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨⟨k, h⟩, rfl⟩, List.mem_singleton.2 rfl⟩) fun z hz e => ?_
  obtain ⟨_, h₁, h₂⟩ := List.mem_flatten.1 hz
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 h₁
  obtain rfl := List.mem_singleton.1 h₂
  obtain rfl : j.val = k := by injection e
  rfl
theorem on_opening (pid S d L) : onG .split A g w (sec (.opening pid S d L)) = .pure ((), openW g A w pid S d L) := by
  rw [onG_sec]
  simp only [serveSec, writes, reduceCtorEq, if_false, eval_map, eval_bind, gather, eval_each, eval_pure, eval_cell, openW, coinV]
  rw [eval_low]
def nameV : Bytes × Hash := Hop.eval (seenPub g w) (naming pk r places)
def mineV (d : Hash) : Fin 3 → Key := Hop.eval (tab g A w) (own P.p fun c => halfOf r.pid P.S d c P.p)
/-- The result of a List, where y gives the flags of an opening from what is written. -/
def listV (y : Written Γ → List (Bool × Bool)) : Both Γ (Fin 3 → Key) × Written Γ :=
  let mu := (nameV g w pk r places).1; let d := (nameV g w pk r places).2
  if SameList β i d ⟨r.pid, mu, places, r⟩ then
    let β₁ : Books Γ := { β with lists := update β.lists (i, d) (some ⟨r.pid, mu, places, r⟩) }
    let e₁ : Extra Γ := { e with mark := update e.mark i fun x => if x ∈ r.places then none else e.mark i x }
    if β₁.Opens P.S d then let w₁ := openW g A w r.pid P.S d places.length
      ((mineV g A w₁ P r d, { β₁ with live := update β.live d (some ((y w₁).map (·.2))) },
        { e₁ with placed := ((places.zip (y w₁)).filter (·.2.1)).map (fun x => (x.1.pid, x.1.j)) ++ e.placed }), w₁)
    else ((mineV g A w P r d, β₁, e₁), w)
  else ((0, β, { e with odd := True }), w)
variable {g A w β e i P s t pk r places} {v : Way}
theorem on_list {y : Written Γ → List (Bool × Bool)} (h : ∀ w₁, onG .split A g w₁ (if v.direct then verdicts v A P r.pid s t (nameV g w pk r places).2
      (nameV g w pk r places).1 places 0 true else pure []) = .pure (y w₁, w₁)) :
    onG .split A g w (list v A β e i P s t pk r places) = .pure (listV g A w β e i P pk r places y) := by
  have n₁ : NoDraw (naming pk r places) := nd (only_naming (fun _ => trivial) fun _ _ => trivial)
  have n₂ (d) : NoDraw (own P.p fun c => halfOf r.pid P.S d c P.p) := nd (only_own fun _ _ => only_halfOf streams)
  simp only [list, onG_bind, onG_open _ _ _ _ n₁, PMF.pure_bind]
  unfold listV
  by_cases c : SameList β i (nameV g w pk r places).2 ⟨r.pid, (nameV g w pk r places).1, places, r⟩
  · erw [if_pos c, if_pos c]
    by_cases c' : ({ β with lists := update β.lists (i, (nameV g w pk r places).2) (some ⟨r.pid, (nameV g w pk r places).1, places, r⟩) } : Books Γ).Opens P.S
      (nameV g w pk r places).2
    · erw [if_pos c', if_pos c']
      rw [onG_bind]; erw [on_opening]; rw [PMF.pure_bind]
      have h := h (openW g A w r.pid P.S (nameV g w pk r places).2 places.length)
      by_cases dv : v.direct
      · rw [if_pos dv] at h; rw [if_pos dv, onG_bind]; erw [h]
        simp only [onG_bind, PMF.pure_bind, onG_pure, onG_map, onG_run _ _ _ _ (n₂ _), PMF.pure_map]; rfl
      · rw [if_neg dv] at h; rw [if_neg dv, onG_bind]; erw [h]
        simp only [onG_bind, PMF.pure_bind, onG_pure, onG_map, onG_run _ _ _ _ (n₂ _), PMF.pure_map]; rfl
    · erw [if_neg c', if_neg c']
      simp only [onG_bind, PMF.pure_bind, onG_pure, onG_map, onG_run _ _ _ _ (n₂ _), PMF.pure_map]; rfl
  · erw [if_neg c, if_neg c]; rfl

/-! ## A closing -/
variable {x₀ : Option Pair} {lv : Hash → Option (List Bool)} {d : Hash} {l : Listed (Ask .three Γ)} {rq : Request Γ} {k : (Γ.Party → Pair) × Vec 6 Fq} {T : Tables Γ}
theorem begun_eq (T : Tidy v β e) (h : β.lists (i, d) = some l) (pre : Pre β e (.score i d rq)) :
    e.coined (i, d) = some (begun g A w β i d rq).1 ∧ (begun g A w β i d rq).2.2.1 = startOf β i d (β.stages (i, d)).length ∧
      1 ≤ rq.sizes.1 ∧ (begun g A w β i d rq).2.2.1 + rq.sizes.1 ≤ l.places.length := by
  obtain ⟨l', h', -, one, cov, -, m⟩ := pre
  obtain rfl : l' = l := Option.some.inj ((show β.lists (i, d) = some l' from h').symm.trans h)
  cases rq with
  | first n kit coin => simp only [begun, begin, eval_map, m.1, m.2, covered'] at cov ⊢; exact ⟨trivial, rfl, one, by simpa using cov⟩
  | later n kit told =>
    obtain ⟨y, hy, -⟩ := m
    have hy : (β.stages (i, d)).getLast? = some y := hy
    obtain ⟨j, hj⟩ : ∃ j, (β.stages (i, d)).length = j + 1 := Nat.exists_eq_succ_of_ne_zero fun z => by rw [List.eq_nil_of_length_eq_zero z] at hy; cases hy
    have hy' := (last_get hj).symm.trans hy
    simp only [begun, begin, hy, eval_pure, Option.elim, covered', hj, startOf, hy'] at cov ⊢
    exact ⟨(T.lists.stage i d l' j y h hy').2.2.2.2.1, trivial, one, cov⟩
  | release => exact m.elim
theorem mem_picked {z} (h : z ∈ picked g A w β i t d l rq) : l.places[z.1]? = some z.2.1 := by
  simp only [picked, eval_picks, List.mem_filterMap, Option.map_eq_some_iff, eval_pick, Option.bind_eq_some_iff] at h
  obtain ⟨m, -, y, ⟨x, hx, u, -, p, -, rfl⟩, rfl⟩ := h; exact hx
/-- At a closing the coin is the true one, and no earlier place passes. -/
theorem closing_coin (Y : Tidy v β e) (C : TidyClosed v β) (I : Inv g A w x₀ β e lv) (h : β.at i d = some (l, P)) (pre : Pre β e (.score i d rq))
    (c : (scored g A w β i P k.1 k.2 d l rq T).Closes P.S d (β.stages (i, d)).length rq) :
    (begun g A w β i d rq).1 = coinV g A w l.pid P.S d ∧ Clean ((lv d).getD []) (begun g A w β i d rq).2.2.1 ∧
      ∀ i' y, (β.stages (i', d))[(β.stages (i, d)).length]? = some y → y.done = (begun g A w β i d rq).2.2.1 + rq.sizes.1 := by
  obtain ⟨S, seat, hon, hS, -⟩ := at_facts Y h
  obtain ⟨b₁, b₂, -, -⟩ := begun_eq (g := g) (A := A) (w := w) Y (at_some h).1 pre
  obtain ⟨ln, fst, rqs⟩ := c
  replace ln : (β.closed d).length = (β.stages (i, d)).length := ln
  have oth (q) (ne : P.S q ≠ i) (hq : P.S q ≠ Γ.u) : (β.stages (P.S q, d))[(β.stages (i, d)).length]?.map (·.rq) = some (expected (β.closed d).getLast? q rq) := by
    have := rqs q hq
    simp only [scored] at this; rwa [update_of_ne (by simpa using ne)] at this
  have sit' (i' y) (j : ℕ) (hy : (β.stages (i', d))[j]? = some y) : β.lists (i', d) = some l ∧ ∃ q, P.S q = i' ∧ P.S q ≠ Γ.u := by
    obtain ⟨l', hl'⟩ := Option.isSome_iff_exists.1 (listed_of_stage Y hy)
    obtain rfl := Y.lists.same _ _ _ _ _ hl' (at_some h).1
    obtain ⟨P', -, ⟨n, q, hq⟩, -, e', -⟩ := Y.lists.lists i' d l' hl'
    exact ⟨hl', q, by rw [← hS, e', hq], by rw [← hS, e', hq]; exact n⟩
  have start (i' y) (hy : (β.stages (i', d))[(β.stages (i, d)).length]? = some y) : startOf β i' d (β.stages (i, d)).length = startOf β i d (β.stages (i, d)).length := by
    rcases hj : (β.stages (i, d)).length with _ | j
    · rfl
    · obtain ⟨D, hD, -⟩ := I.early d j _ (List.getElem?_eq_getElem (by omega))
      have a : j < (β.stages (i', d)).length := by have := (List.getElem?_eq_some_iff.1 hy).1; omega
      have b : j < (β.stages (i, d)).length := by omega
      simp only [startOf, List.getElem?_eq_getElem a, List.getElem?_eq_getElem b, Option.elim, hD _ _ (List.getElem?_eq_getElem a), hD _ _ (List.getElem?_eq_getElem b)]
  refine ⟨coin_true Y I h fun q hq => ?_, ?_, fun i' y hy => ?_⟩
  · by_cases ne : P.S q = i
    · rw [ne, b₁]
    rcases hj : (β.stages (i, d)).length with _ | j
    · obtain ⟨y, hy, hr⟩ := Option.map_eq_some_iff.1 (hj ▸ oth q ne hq)
      rw [(Y.lists.stage _ d l 0 y (sit' _ y 0 hy).1 hy).2.2.2.2.1]
      obtain ⟨-, -, -, -, -, -, m⟩ := pre
      cases rq with
      | first n kit coin => rw [Y.lists.first _ y hy] at hr; simp only [expected] at hr; injection hr with _ _ hc; rw [hc, ← b₁, m.2]
      | later n kit told => obtain ⟨y, hy, -⟩ := m; rw [List.eq_nil_of_length_eq_zero hj] at hy; cases hy
      | release => exact m.elim
    · obtain ⟨y, hy, -, -, -, y₀, h₀, hr⟩ := C.closed i d l 0 _ (at_some h).1 (List.getElem?_eq_getElem (by omega)) q (hS ▸ hq)
      rw [hS] at hy
      rw [(Y.lists.stage _ d l 0 y (sit' _ y 0 hy).1 hy).2.2.2.2.1, ← b₁, (Y.lists.stage _ d l 0 y₀ (at_some h).1 h₀).2.2.2.2.1]
      rw [Y.lists.first _ y hy, Y.lists.first _ y₀ h₀] at hr; simp only [expected] at hr; injection hr with _ _ hc; rw [hc]
  · rw [b₂]
    rcases hj : (β.stages (i, d)).length with _ | j
    · exact fun _ => nofun
    · have a : j < (β.closed d).length := by omega
      have b : j < (β.stages (i, d)).length := by omega
      obtain ⟨D, hD, cl⟩ := I.early d j _ (List.getElem?_eq_getElem a)
      simp only [startOf, List.getElem?_eq_getElem b, Option.elim, hD _ _ (List.getElem?_eq_getElem b)]
      exact cl (fst _ (by show (β.closed d).getLast? = _; rw [last_get (ln.trans hj), List.getElem?_eq_getElem a]))
  · obtain ⟨hl, q, rfl, hq⟩ := sit' i' y _ hy
    have ne : P.S q ≠ i := fun e => by rw [e] at hy; exact lt_irrefl _ (List.getElem?_eq_some_iff.1 hy).1
    have hr := oth q ne hq
    rw [hy, Option.map_some, Option.some.injEq] at hr
    rw [(Y.lists.stage _ d l _ y hl hy).2.2.2.1, start _ y hy, b₂, hr, sizes_expected]
end Ogive.Three.Proof.Directing
