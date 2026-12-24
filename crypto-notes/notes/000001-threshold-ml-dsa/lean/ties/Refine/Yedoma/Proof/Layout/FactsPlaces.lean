import Refine.Yedoma.Statement.Layout
import Refine.Yedoma.Proof.Layout.FactsLists
/-! # The places of digits among their powers -/
namespace Refine.Yedoma
variable {p : Profile} {o : Order} {lots : List Lot} {r : ℕ}

/-- One list of three counts for each slot. -/
def Counted (p : Profile) (c : List (List ℕ)) : Prop := c.length = p.slots ∧ ∀ x ∈ c, x.length = 3
/-- Each count of e' is that of e or more, by at most k. -/
def Grown (k : ℕ) (e e' : List (List ℕ)) : Prop := ∀ r b : ℕ, (e[r]!)[b]! ≤ (e'[r]!)[b]! ∧ (e'[r]!)[b]! ≤ (e[r]!)[b]! + k
theorem Grown.trans {k k' : ℕ} {a b c : List (List ℕ)} (h : Grown k a b) (h' : Grown k' b c) : Grown (k + k') a c := fun r i => by
  have := h r i; have := h' r i; omega
theorem bump {e : List (List ℕ)} {b : ℕ} (he : Counted p e) (hr : r < p.slots) (hb : b < 3) :
    let e' := e.modify r (·.modify b (· + 1))
    Counted p e' ∧ Grown 1 e e' ∧ (e[r]!)[b]! < (e'[r]!)[b]! := by
  have hr' : r < e.length := he.1 ▸ hr
  have h3 := he.2 _ (List.getElem_mem hr')
  refine ⟨⟨by simpa using he.1, fun x hx => ?_⟩, fun r' b' => ?_, by simp [hr', h3, hb]⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := he.2 _ (List.getElem_mem (by simpa using hi : i < e.length))
    rw [List.getElem_modify]; split_ifs <;> simpa using this
  · by_cases c : r = r'
    · subst c
      by_cases d : b = b'
      · subst d; simp [hr', h3, hb]
      · simp [hr', d]
    · simp [c]
theorem numbered_keep {x : Lot} {bits : ℕ} {e : List (List ℕ)} (hp : 0 < p.slots) (he : Counted p e) (hb : bits ≤ 6) :
    let z := numbered p o x bits e
    Counted p z.2 ∧ Grown x.lanes e z.2 ∧ z.1.length = x.lanes ∧ ∀ lane < x.lanes, z.1[lane]! < (z.2[x.shortSlot p o lane]!)[bits - 4]! := by
  simp only [numbered]
  induction x.lanes with
  | zero => exact ⟨he, fun _ _ => by simp, rfl, nofun⟩
  | succ n ih =>
    rw [List.range_succ, List.foldl_concat]
    generalize List.foldl _ ([], e) (List.range n) = y at ih ⊢
    obtain ⟨h1, h2, h3, h4⟩ := ih
    obtain ⟨b1, b2, b3⟩ := bump (r := x.shortSlot p o n) (b := bits - 4) h1 (Nat.mod_lt _ hp) (by omega)
    refine ⟨b1, h2.trans b2, by simp [h3], fun lane hl => ?_⟩
    by_cases c : lane < n
    · have e1 : (y.1 ++ [(y.2[x.shortSlot p o n]!)[bits - 4]!])[lane]! = y.1[lane]! := by simp [List.getElem?_append_left (h3 ▸ c)]
      exact e1 ▸ (h4 lane c).trans_le (b2 _ _).1
    · obtain rfl : lane = n := by omega
      have e1 : (y.1 ++ [(y.2[x.shortSlot p o lane]!)[bits - 4]!])[lane]! = (y.2[x.shortSlot p o lane]!)[bits - 4]! := by simp [← h3]
      exact e1.trans_lt b3
theorem numberAll_spec {c : List (List ℕ)} (hp : 0 < p.slots) (hc : Counted p c)
    (hd : ∀ x ∈ lots, x.digits.length = 2 ∧ ∀ y ∈ x.digits, 4 ≤ y.bits ∧ y.bits ≤ 6) :
    let z := numberAll p o lots c
    Counted p z.2 ∧ Grown (2 * (lots.map (·.lanes)).sum) c z.2 ∧ List.Forall₂ (fun x x' =>
      x' = { x with digits := x'.digits } ∧ List.Forall₂ (fun y y' => y' = { y with place := y'.place } ∧ y'.place.length = x.lanes ∧
        ∀ lane < x.lanes, y'.place[lane]! < (z.2[x.shortSlot p o lane]!)[y.bits - 4]!) x.digits x'.digits) lots z.1 := by
  have key (n : ℕ) (hn : n ≤ lots.length * 2) : let z := (List.range n).foldl (init := (lots, c)) fun y i =>
        let z := numbered p o y.1[i / 2]! y.1[i / 2]!.digits[i % 2]!.bits y.2
        (y.1.modify (i / 2) fun x => { x with digits := x.digits.modify (i % 2) ({ · with place := z.1 }) }, z.2)
      Counted p z.2 ∧ Grown ((List.range n).map fun i => lots[i / 2]!.lanes).sum c z.2 ∧ z.1.length = lots.length ∧ ∀ g < lots.length,
        z.1[g]! = { lots[g]! with digits := z.1[g]!.digits } ∧ z.1[g]!.digits.length = 2 ∧ ∀ d < 2,
          z.1[g]!.digits[d]! = { lots[g]!.digits[d]! with place := z.1[g]!.digits[d]!.place } ∧ (2 * g + d < n →
            z.1[g]!.digits[d]!.place.length = lots[g]!.lanes ∧ ∀ lane < lots[g]!.lanes,
              z.1[g]!.digits[d]!.place[lane]! < (z.2[lots[g]!.shortSlot p o lane]!)[lots[g]!.digits[d]!.bits - 4]!) := by
    induction n with
    | zero => exact ⟨hc, fun _ _ => by simp, rfl, fun g hg => ⟨rfl, (hd _ (by simp [hg])).1, fun _ _ => ⟨rfl, nofun⟩⟩⟩
    | succ n ih =>
      have ih := ih (by omega)
      simp only [List.range_succ, List.foldl_concat, List.map_append, List.sum_append] at ih ⊢
      generalize List.foldl _ (lots, c) (List.range n) = y at ih ⊢
      obtain ⟨h1, h2, h3, h4⟩ := ih
      have hg : n / 2 < lots.length := by omega
      obtain ⟨a1, a2, a3⟩ := h4 _ hg
      have a4 := (a3 (n % 2) (by omega)).1
      have hb : lots[n / 2]!.digits[n % 2]!.bits ≤ 6 := by
        have := hd lots[n / 2]! (by simp [hg])
        exact (this.2 _ (by rw [getElem!_pos lots[n / 2]!.digits _ (by omega)]; exact List.getElem_mem _)).2
      have e : numbered p o y.1[n / 2]! y.1[n / 2]!.digits[n % 2]!.bits y.2 = numbered p o lots[n / 2]! lots[n / 2]!.digits[n % 2]!.bits y.2 := by
        rw [a4, a1]; rfl
      rw [e]
      obtain ⟨b1, b2, b3, b4⟩ := numbered_keep (o := o) (x := lots[n / 2]!) hp h1 hb
      generalize numbered p o lots[n / 2]! lots[n / 2]!.digits[n % 2]!.bits y.2 = z at b1 b2 b3 b4 ⊢
      refine ⟨b1, by simpa using h2.trans b2, by simpa using h3, fun g hg' => ?_⟩
      obtain ⟨c1, c2, c3⟩ := h4 g hg'
      by_cases t : n / 2 = g
      · subst t
        have e1 : (y.1.modify (n / 2) fun x => { x with digits := x.digits.modify (n % 2) ({ · with place := z.1 }) })[n / 2]! =
            { y.1[n / 2]! with digits := y.1[n / 2]!.digits.modify (n % 2) ({ · with place := z.1 }) } := by simp [h3, hg]
        simp only [e1]
        refine ⟨by rw [c1], by simpa using c2, fun d hd' => ?_⟩
        by_cases u : n % 2 = d
        · subst u
          have e2 : (y.1[n / 2]!.digits.modify (n % 2) ({ · with place := z.1 }))[n % 2]! =
              { y.1[n / 2]!.digits[n % 2]! with place := z.1 } := modify_at _ (by omega)
          rw [e2]
          exact ⟨by rw [a4], fun _ => ⟨b3, b4⟩⟩
        · have e2 : (y.1[n / 2]!.digits.modify (n % 2) ({ · with place := z.1 }))[d]! = y.1[n / 2]!.digits[d]! := by
            simp [u]
          rw [e2]
          refine ⟨(c3 d hd').1, fun h => ?_⟩
          have := (c3 d hd').2 (by omega)
          exact ⟨this.1, fun lane hl => (this.2 lane hl).trans_le (b2 _ _).1⟩
      · have e1 : (y.1.modify (n / 2) fun x => { x with digits := x.digits.modify (n % 2) ({ · with place := z.1 }) })[g]! = y.1[g]! := by
          simp [t]
        simp only [e1]
        refine ⟨c1, c2, fun d hd' => ⟨(c3 d hd').1, fun h => ?_⟩⟩
        have := (c3 d hd').2 (by omega)
        exact ⟨this.1, fun lane hl => (this.2 lane hl).trans_le (b2 _ _).1⟩
  have key := key _ le_rfl
  rw [sum_range_div fun g => lots[g]!.lanes, Nat.mul_comm lots.length] at key
  obtain ⟨h1, h2, h3, h4⟩ := key
  have e : (List.range lots.length).map (fun g => lots[g]!.lanes) = lots.map (·.lanes) :=
    List.ext_getElem (by simp) fun i h _ => by simp [show i < lots.length by simpa using h]
  refine ⟨h1, e ▸ h2, List.forall₂_of_length_eq_of_get h3.symm fun g hg hg' => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h4 g hg
  have l2 := (hd _ (List.getElem_mem hg)).1
  rw [getElem!_pos lots g hg, getElem!_pos _ g hg'] at a1 a3
  rw [getElem!_pos _ g hg'] at a2
  refine ⟨a1, List.forall₂_of_length_eq_of_get (l2.trans a2.symm) fun d hd1 hd2 => ?_⟩
  have := a3 d (l2 ▸ hd1)
  rw [getElem!_pos lots[g].digits d hd1, getElem!_pos _ d hd2] at this
  exact ⟨this.1, this.2 (by have : d < 2 := l2 ▸ hd1; omega)⟩

end Refine.Yedoma
