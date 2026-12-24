import Ogive.Proof.Three.DirectKeep
/-! # Score and List keep the tie -/
noncomputable section
namespace Ogive.Three.Proof.Directing
open Classical Finset Function Common Common.Hop Three.Front Naming
variable {Γ : Setting} {g : Table Γ} {A : Mat} {w : Written Γ} {x₀ : Option Pair} {β : Books Γ} {e : Extra Γ} {lv : Hash → Option (List Bool)} {pl : List (Hash × ℕ)} {v : Way}
  {i : Γ.Party} {P : Pool Γ} {d : Hash} {l : Listed (Ask .three Γ)} {rq : Request Γ} {k : (Γ.Party → Pair) × Vec 6 Fq}

theorem Inv.score {first X} (Y : Tidy v β e) (C : TidyClosed v β) (I : Inv g A w x₀ β e lv) (h : β.at i d = some (l, P)) (pre : Pre β e (.score i d rq))
    (cl : ∀ T, (scored g A w β i P k.1 k.2 d l rq T).Closes P.S d (β.stages (i, d)).length rq → first = none →
      Clean ((lv d).getD []) ((begun g A w β i d rq).2.2.1 + rq.sizes.1)) :
    Inv g A w x₀ (scoreV g A w β e i P k.1 k.2 d l rq first X).2.1 (scoreV g A w β e i P k.1 k.2 d l rq first X).2.2 lv := by
  obtain ⟨-, seat, hon, hS, -⟩ := at_facts Y h
  have get (T i' d') (t : ℕ) (y) (hy : ((scored g A w β i P k.1 k.2 d l rq T).stages (i', d'))[t]? = some y) : (β.stages (i', d'))[t]? = some y ∨
      (i', d') = (i, d) ∧ t = (β.stages (i, d)).length ∧ y.done = (begun g A w β i d rq).2.2.1 + rq.sizes.1 := by
    simp only [scored] at hy
    by_cases eq : (i', d') = (i, d)
    · rw [eq, update_self] at hy; rw [eq]
      rcases lt_or_ge t (β.stages (i, d)).length with c | c
      · exact .inl (by rwa [List.getElem?_append_left c] at hy)
      · rw [List.getElem?_append_right c] at hy
        rcases o : t - (β.stages (i, d)).length with _ | j <;> rw [o] at hy
        · cases hy; exact .inr ⟨rfl, by omega, rfl⟩
        · cases hy
    · exact .inl (by rwa [update_of_ne eq] at hy)
  have old (T d') (t : ℕ) (c) (hc : (β.closed d')[t]? = some c) : ∃ D, (∀ i' y, ((scored g A w β i P k.1 k.2 d l rq T).stages (i', d'))[t]? = some y → y.done = D) ∧
      (c.first = none → Clean ((lv d').getD []) D) := by
    obtain ⟨D, a, b⟩ := I.early d' t c hc
    refine ⟨D, fun i' y hy => (get T i' d' t y hy).elim (a i' y) fun ⟨eq, ht, _⟩ => ?_, b⟩
    cases eq
    obtain ⟨y', hy', -⟩ := C.closed i d l t c (at_some h).1 hc P.p (by rw [hS, seat]; exact hon)
    rw [hS, seat, ht] at hy'
    exact absurd (List.getElem?_eq_some_iff.1 hy').1 (lt_irrefl _)
  unfold scoreV; dsimp only
  split_ifs with c c'
  · refine ⟨I.iso, I.fail, I.coin, I.shift, I.bits, fun d' t z hz => ?_⟩
    simp only [finish] at hz ⊢
    by_cases eq : d' = d
    · subst eq
      rw [update_self] at hz
      have ln : (β.closed d').length = (β.stages (i, d')).length := c.1
      rcases lt_or_ge t (β.closed d').length with a | a
      · exact old _ d' t z (by rwa [List.getElem?_append_left a] at hz)
      · rw [List.getElem?_append_right a] at hz
        rcases o : t - (β.closed d').length with _ | j <;> rw [o] at hz
        · cases hz
          obtain rfl : t = (β.stages (i, d')).length := by omega
          exact ⟨_, fun i' y hy => (get _ i' d' _ y hy).elim ((closing_coin Y C I h pre c).2.2 i' y) (·.2.2), cl _ c⟩
        · cases hz
    · exact old _ d' t z (by rwa [update_of_ne eq] at hz)
  · exact ⟨I.iso, I.fail, I.coin, I.shift, I.bits, I.early⟩
  · exact ⟨I.iso, I.fail, I.coin, I.shift, I.bits, old _⟩

variable {r : Ask .three Γ} {places : List Attempt} {pk : PK}
theorem Inv.list (Y : Tidy v β e) (C : TidyClosed v β) (I : Inv g A w x₀ β e lv) (hk : β.key = some k) (h : β.seat i r.pid = some P) (pre : Pre β e (.list i r places))
    (keep : ∀ x, Settled β (pt x) → (listV g A w β e i P pk r places fun _ => []).2 x = w x) : ∃ lv' pl',
    (listV g A w (relive β lv) (replace e pl) i P pk r places fun w₁ => verdV g A w₁ P k.2 (nameV g w pk r places).2 r.pid (allOf k.1 x₀) (nameV g w pk r places).1 places 0 true) =
      lift lv' pl' (listV g A w β e i P pk r places fun _ => []) ∧ let y := listV g A w β e i P pk r places fun _ => []
    Inv g A y.2 x₀ y.1.2.1 y.1.2.2 lv' := by
  have e₁ (d l) : SameList (relive β lv) i d l = SameList β i d l := by simp only [SameList]
  obtain ⟨P₀, h₀, sits, hS, -⟩ := pre
  obtain ⟨P₁, h₁, e₀, seat⟩ := seat_p h
  obtain rfl : P₁ = P₀ := Option.some.inj (h₁.symm.trans h₀)
  replace hS : r.S = P.S := hS.trans (by rw [e₀])
  generalize hn : nameV g w pk r places = n at keep ⊢
  simp only [listV, hn, e₁, Books.Opens] at keep ⊢
  by_cases c : SameList β i n.2 ⟨r.pid, n.1, places, r⟩
  swap; · simp only [if_neg c]; exact ⟨lv, pl, by simp only [lift], I.iso, I.fail, I.coin, I.shift, I.bits, I.early⟩
  have get (i' d' l') (hl : update β.lists (i, n.2) (some ⟨r.pid, n.1, places, r⟩) (i', d') = some l') :
      (d' ≠ n.2 → β.lists (i', d') = some l') ∧ (d' = n.2 → l' = ⟨r.pid, n.1, places, r⟩) ∧ ((i', d') = (i, n.2) ∨ β.lists (i', d') = some l') := by
    by_cases eq : (i', d') = (i, n.2)
    · rw [eq, update_self] at hl; cases eq; exact ⟨fun a => absurd rfl a, fun _ => (Option.some.inj hl).symm, .inl rfl⟩
    · rw [update_of_ne eq] at hl; exact ⟨fun _ => hl, fun a => c.2 i' l' (a ▸ hl), .inr hl⟩
  have dead : β.live n.2 = none := by
    refine Option.not_isSome_iff_eq_none.1 fun a => ?_
    obtain ⟨i', l', hl, op⟩ := (Y.lists.live _).1 a
    rw [c.2 i' l' hl] at op
    have := op P.p (by show r.S P.p ≠ _; rw [hS, seat sits.2]; exact sits.1)
    rw [show ({ pid := r.pid, mu := n.1, places := places, more := r } : Listed (Ask .three Γ)).more.S P.p = i by rw [← seat sits.2, ← hS], c.1] at this; cases this
  have none : lv n.2 = none := Option.not_isSome_iff_eq_none.1 (by rw [I.iso, dead]; simp)
  simp only [if_pos c] at keep ⊢
  by_cases c' : ∀ q, P.S q ≠ Γ.u → (update β.lists (i, n.2) (some ⟨r.pid, n.1, places, r⟩) (P.S q, n.2)).isSome
  · simp only [if_pos c'] at keep ⊢
    have J := I.table keep Y
    let ys := verdV g A (openW g A w r.pid P.S n.2 places.length) P k.2 n.2 r.pid (allOf k.1 x₀) n.1 places 0 true
    refine ⟨update lv n.2 (some (ys.map (·.2))), ((places.zip ys).filter (·.2.1)).map (fun x => (x.1.pid, x.1.j)) ++ pl, by simp only [lift, ys], fun d' => ?_, J.fail, fun i' d' l' u q hl hc => ?_, fun i' d' l' hl lv' j hj => ?_, fun i' d' l' k' y a hl b m x hx cl => ?_,
      fun d' t z hz => ?_⟩
    · by_cases eq : d' = n.2
      · simp [eq]
      · simp only [update_of_ne eq]; exact I.iso d'
    · exact (get _ _ _ hl).2.2.elim (fun eq => by rw [eq, (Y.lists.empty _ c.1).2.2.2.1] at hc; cases hc) fun a => J.coin i' d' l' u q a hc
    · by_cases eq : d' = n.2
      · obtain rfl := (get _ _ _ hl).2.1 eq
        subst eq; dsimp only at hj ⊢
        rw [coinV_keep keep, hS]; exact openW_get g A w hj
      · exact J.shift i' d' l' ((get _ _ _ hl).1 eq) (by simpa only [update_of_ne eq] using lv') j hj
    · by_cases eq : d' = n.2
      · obtain rfl := (get _ _ _ hl).2.1 eq
        subst eq; rw [update_self] at b; cases b; cases hk.symm.trans a
        rw [verdV_bits places 0 m x hx cl, zero_add, hS]
      · exact J.bits i' d' l' k' y a ((get _ _ _ hl).1 eq) (by rwa [update_of_ne eq] at b) m x hx cl
    · by_cases eq : d' = n.2
      · have := C.listed d' fun a => by rw [show β.closed d' = [] from a] at hz; cases hz
        rw [eq, dead] at this; cases this
      · rw [update_of_ne eq]; exact I.early d' t z hz
  · simp only [if_neg c']
    refine ⟨lv, pl, by simp only [lift], I.iso, I.fail, fun i' d' l' u q hl hc => ?_, fun i' d' l' hl lv' => ?_, fun i' d' l' k' y a hl b => ?_, I.early⟩
    · exact (get _ _ _ hl).2.2.elim (fun eq => by rw [eq, (Y.lists.empty _ c.1).2.2.2.1] at hc; cases hc) fun a => I.coin i' d' l' u q a hc
    · exact I.shift i' d' l' ((get _ _ _ hl).1 fun eq => by rw [eq, show Books.live _ n.2 = _ from dead] at lv'; cases lv') lv'
    · exact I.bits i' d' l' k' y a ((get _ _ _ hl).1 fun eq => by rw [eq, none] at b; cases b) b
end Ogive.Three.Proof.Directing
