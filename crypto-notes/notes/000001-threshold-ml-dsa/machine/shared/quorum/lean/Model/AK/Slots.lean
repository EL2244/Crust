import Model.SB.DHist
/-! Uniform values that are drawn, tested and shown. -/
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
attribute [local irreducible] unifT
variable {J Q A σ : Type}

abbrev Tab (J : Type) := J → Option Big
/-- The first 64 bytes (long) or 32 bytes of slot j are f of the other slots. -/
structure Try (J : Type) where
  j : J
  long : Bool
  f : Tab J → Bytes
def Try.len (e : Try J) : Nat := if e.long then 64 else 32
inductive SQ (J : Type)
  | draw (b : Bool) (j : J)
  | probe (b : Bool) (l : List (Try J))
  | «show» (j : J)
def Try.Hit (t : Tab J) (u : List J) (e : Try J) : Prop :=
  e.j ∈ u ∧ (∀ t x, e.f (setAt t e.j x) = e.f t) ∧ ∃ x, t e.j = some x ∧ x.take e.len = e.f t
def big0 : Big := (fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0)
abbrev SP (J Q A α : Type) := Prog (SQ J ⊕ Q) (Big ⊕ A) α
/-- The value when the draws and tests marked b run and a hit counts z; u lists the slots that are drawn and not shown. -/
noncomputable def von {α : Type} (b : Bool) (z : Rat) (st : Step σ Q A) (F : α → Tab J → List J → σ → Rat) :
    SP J Q A α → Tab J → List J → σ → Rat
  | .ret x, t, u, s => F x t u s
  | .coin d k, t, u, s => d.E fun y => von b z st F (k y) t u s
  | .ask (.inr q) k, t, u, s => (st s q).E fun r => von b z st F (k (.inr r.1)) t u r.2
  | .ask (.inl (.draw b' j)) k, t, u, s => if b' = b ∧ t j = none then
      (unifT Big).E fun x => von b z st F (k (.inl big0)) (setAt t j (some x)) (j :: u) s else von b z st F (k (.inl big0)) t u s
  | .ask (.inl (.probe b' l)) k, t, u, s => if b' = b ∧ ∃ e ∈ l, e.Hit t u then z else von b z st F (k (.inl big0)) t u s
  | .ask (.inl (.show j)) k, t, u, s => match t j with
    | some x => von b z st F (k (.inl x)) t (u.filter (· ≠ j)) s
    | none => (unifT Big).E fun x => von b z st F (k (.inl x)) (setAt t j (some x)) u s
/-- Values are drawn when they are shown. -/
noncomputable def off (st : Step σ Q A) : Step (Tab J × σ) (SQ J ⊕ Q) (Big ⊕ A) := fun s q => match q with
  | .inr q => (st s.2 q).map fun r => (.inr r.1, s.1, r.2)
  | .inl (.show j) => (match s.1 j with
    | some x => .pure (.inl x, s)
    | none => (unifT Big).map fun x => (.inl x, setAt s.1 j (some x), s.2))
  | .inl _ => .pure (.inl big0, s)
def cnt (b long : Bool) : SQ J ⊕ Q → Nat | .inl (.probe b' l) => if b' = b then l.countP (·.long == long) else 0 | _ => 0
def wt (n m : Nat) : Rat := n * (1 / 2 ^ (8 * 64)) + m * (1 / 2 ^ (8 * 32))
noncomputable def vof (st : Step σ Q A) (T : SP J Q A Bool) (t : Tab J) (s : σ) : Rat := (T.run (off st) (t, s)).E fun r => ind r.1
def StmtS : Prop := ∀ (J Q A σ : Type) (st : Step σ Q A) (b : Bool) (z : Rat) (T : SP J Q A Bool) (n m : Nat) (s : σ), 0 ≤ z → z ≤ 1 →
  T.Budget (cnt b true) n → T.Budget (cnt b false) m →
  von b z st (fun x _ _ _ => ind x) T (fun _ => none) [] s ≤ vof st T (fun _ => none) s + wt n m ∧
  vof st T (fun _ => none) s ≤ von b z st (fun x _ _ _ => ind x) T (fun _ => none) [] s + wt n m

noncomputable def mix (t : Tab J) (u : List J) (G : J → Big) : Tab J := fun j => if j ∈ u then some (G j) else t j
theorem von_bd {α : Type} {b z} {st : Step σ Q A} {F : α → Tab J → List J → σ → Rat} (h0 : 0 ≤ z) (h1 : z ≤ 1)
    (hF : ∀ x t u s, 0 ≤ F x t u s ∧ F x t u s ≤ 1) (T : SP J Q A α) : ∀ t u s, 0 ≤ von b z st F T t u s ∧ von b z st F T t u s ≤ 1 := by
  have e : ∀ {β : Type} (d : Dist β) (f : β → Rat), (∀ y, 0 ≤ f y ∧ f y ≤ 1) → 0 ≤ d.E f ∧ d.E f ≤ 1 := fun d f h =>
    ⟨E_nonneg _ fun y => (h y).1, E_le_const _ (by decide) fun y _ => (h y).2⟩
  induction T with
  | ret x => exact hF x
  | coin d k ih => exact fun t u s => e _ _ fun y => ih y t u s
  | ask q k ih =>
    intro t u s
    rcases q with (⟨b', j⟩ | ⟨b', l⟩ | j) | q <;> simp only [von]
    · split
      · exact e _ _ fun _ => ih ..
      · exact ih ..
    · split
      · exact ⟨h0, h1⟩
      · exact ih ..
    · split
      · exact ih ..
      · exact e _ _ fun _ => ih ..
    · exact e _ _ fun _ => ih ..
theorem wt_nn (n m : Nat) : 0 ≤ wt n m := Rat.add_nonneg (D.cast_nn n (w_nonneg _)) (D.cast_nn m (w_nonneg _))
theorem wt_add (a b c d : Nat) : wt (a + c) (b + d) = wt a b + wt c d := by
  unfold wt; rw [Rat.natCast_add, Rat.natCast_add]
  generalize (1 : Rat) / 2 ^ (8 * 64) = x; generalize (1 : Rat) / 2 ^ (8 * 32) = y; grind
theorem hit_le (t : Tab J) {u u' : List J} (hu : ∀ j ∈ u, j ∈ u') (l : List (Try J)) :
    P (slots u') (fun G => ∃ e ∈ l, e.Hit (mix t u G) u) ≤ wt (l.countP (·.long == true)) (l.countP (·.long == false)) := by
  induction l with
  | nil => rw [P_false _ fun _ ⟨_, h, _⟩ => nomatch h]; exact wt_nn ..
  | cons e l ih =>
    have a : P (slots u') (fun G => e.Hit (mix t u G) u) ≤ 1 / 2 ^ (8 * e.len) := by
      by_cases c : e.j ∈ u
      · refine slots_hit (hu _ c) e.len (by unfold Try.len; split <;> decide) _ fun G => ⟨e.f (mix t u G), fun x ⟨_, h2, y, h3, h4⟩ => ?_⟩
        have : mix t u (setAt G e.j x) = setAt (mix t u G) e.j (some x) := funext fun i => by
          by_cases d : i = e.j <;> simp [mix, setAt, d, c]
        rw [this] at h3 h4
        rw [setAt_self] at h3; cases h3; rw [h4, h2]
      · rw [P_false _ fun _ h => c h.1]; exact w_nonneg _
    have b := P_or (slots u') (fun G => e.Hit (mix t u G) u) fun G => ∃ e ∈ l, e.Hit (mix t u G) u
    have c := P_mono (slots u') (p := fun G => ∃ x ∈ e :: l, x.Hit (mix t u G) u)
      (q := fun G => e.Hit (mix t u G) u ∨ ∃ e ∈ l, e.Hit (mix t u G) u) fun G ⟨x, h, g⟩ =>
        (List.mem_cons.1 h).elim (fun z => .inl (z ▸ g)) fun z => .inr ⟨x, z, g⟩
    have d : (1 : Rat) / 2 ^ (8 * e.len) = wt (if e.long == true then 1 else 0) (if e.long == false then 1 else 0) := by
      unfold wt Try.len; cases e.long <;> simp [Rat.zero_add, Rat.add_zero]
    rw [List.countP_cons, List.countP_cons, wt_add, ← d]
    generalize (1 : Rat) / 2 ^ (8 * e.len) = x at *; grind
def Near (x y w : Rat) : Prop := x ≤ y + w ∧ y ≤ x + w
theorem Near.E {β : Type} (d : Dist β) {f g : β → Rat} {w : Rat} (hw : 0 ≤ w) (h : ∀ y, d.Supp y → Near (f y) (g y) w) :
    Near (d.E f) (d.E g) w := ⟨D.E_le_add d hw fun y s => (h y s).1, D.E_le_add d hw fun y s => (h y s).2⟩
theorem near {b z} {st : Step σ Q A} (h0 : 0 ≤ z) (h1 : z ≤ 1) (T : SP J Q A Bool) : ∀ (n m : Nat) (t : Tab J) (u u' : List J) s,
    T.Budget (cnt b true) n → T.Budget (cnt b false) m → (∀ j ∈ u, j ∈ u' ∧ t j = none) →
    Near ((slots u').E fun G => von b z st (fun x _ _ _ => ind x) T (mix t u G) u s) (vof st T t s) (wt n m) := by
  induction T with
  | ret x =>
    intro n m t u u' s _ _ _
    have := wt_nn n m
    simp only [von, vof, Prog.run, E_pure, PF.E_one (slots_mass u')]; constructor <;> grind
  | coin d k ih =>
    intro n m t u u' s hn hm hu
    simp only [von, vof, Prog.run, E_bind]; rw [E_comm]
    exact Near.E d (wt_nn ..) fun y hy => ih y n m t u u' s (hn y hy) (hm y hy) hu
  | ask q k ih =>
    intro n m t u u' s hn hm hu
    rcases q with (⟨b', j⟩ | ⟨b', l⟩ | j) | q <;> simp only [von, vof, Prog.run, E_bind, off, E_pure, E_map]
    · by_cases c : b' = b ∧ j ∉ u ∧ t j = none
      · have := ih _ n m t (j :: u) (j :: u') s (hn.2 (.inl big0)) (hm.2 _) fun i hi => (List.mem_cons.1 hi).elim
          (fun e => ⟨e ▸ List.mem_cons_self, e ▸ c.2.2⟩) fun e => ⟨List.mem_cons_of_mem _ (hu i e).1, (hu i e).2⟩
        rw [slots_cons, E_comm] at this
        rw [E_congr _ (g := fun G => (unifT Big).E fun x => von b z st (fun x _ _ _ => ind x) (k (.inl big0))
          (mix t (j :: u) (setAt G j x)) (j :: u) s) fun G => by
            rw [if_pos ⟨c.1, by simp [mix, c.2.1, c.2.2]⟩]
            exact E_congr _ fun x => by congr 1; funext i; by_cases d : i = j <;> simp [mix, setAt, d]]
        exact this
      · rw [E_congr _ fun G => if_neg fun h => c ⟨h.1, by have := h.2; unfold mix at this; split at this <;> simp_all⟩]
        exact ih _ n m t u u' s (hn.2 (.inl big0)) (hm.2 _) hu
    · have a := ih _ _ _ t u u' s (hn.2 (.inl big0)) (hm.2 _) hu
      have bd := fun G => von_bd (b := b) (st := st) (F := fun (x : Bool) (_ : Tab J) (_ : List J) (_ : σ) => ind x) h0 h1
        (fun x _ _ _ => ⟨ind_nonneg x, ind_le_one x⟩) (k (.inl big0)) (mix t u G) u s
      by_cases c : b' = b
      · have e := hit_le t (fun j h => (hu j h).1) l
        have n1 := hn.1; have m1 := hm.1
        simp only [cnt, if_pos c] at a n1 m1
        have w := wt_add (n - l.countP (·.long == true)) (m - l.countP (·.long == false)) (l.countP (·.long == true)) (l.countP (·.long == false))
        rw [Nat.sub_add_cancel n1, Nat.sub_add_cancel m1] at w
        have f : ∀ (x y : (J → Big) → Rat), (∀ G, x G ≤ y G + I (∃ e ∈ l, e.Hit (mix t u G) u)) →
            (slots u').E x ≤ (slots u').E y + P (slots u') fun G => ∃ e ∈ l, e.Hit (mix t u G) u := fun x y h => by
          unfold SB.P; rw [← E_add]; exact E_mono _ h
        have f1 := f (fun G => if b' = b ∧ ∃ e ∈ l, e.Hit (mix t u G) u then z else von b z st (fun x _ _ _ => ind x) (k (.inl big0)) (mix t u G) u s) _ fun G => by
          have := bd G
          show _ ≤ von b z st (fun x _ _ _ => ind x) (k (.inl big0)) (mix t u G) u s + _
          split
          · rename_i g; rw [I_pos g.2]; grind
          · have := I_nonneg (∃ e ∈ l, e.Hit (mix t u G) u); grind
        have f2 := f _ (fun G => if b' = b ∧ ∃ e ∈ l, e.Hit (mix t u G) u then z else von b z st (fun x _ _ _ => ind x) (k (.inl big0)) (mix t u G) u s) fun G => by
          have := bd G
          show von b z st (fun x _ _ _ => ind x) (k (.inl big0)) (mix t u G) u s ≤ _
          split
          · rename_i g; rw [I_pos g.2]; grind
          · have := I_nonneg (∃ e ∈ l, e.Hit (mix t u G) u); grind
        unfold Near vof at *; constructor <;> grind
      · simp only [cnt, if_neg c, Nat.sub_zero] at a
        rw [E_congr _ fun G => if_neg fun h => c h.1]; exact a
    · by_cases c : j ∈ u
      · rw [(hu j c).2, slots_resample (hu j c).1]; simp only [E_map]
        refine Near.E _ (wt_nn ..) fun x _ => ?_
        have := ih (.inl x) n m (setAt t j (some x)) (u.filter (· ≠ j)) u' s (hn.2 _) (hm.2 _) fun i hi => by
          have := List.mem_filter.1 hi
          exact ⟨(hu i this.1).1, by rw [setAt_ne _ _ (by simpa using this.2)]; exact (hu i this.1).2⟩
        rw [E_congr _ (g := fun G => von b z st (fun x _ _ _ => ind x) (k (.inl x)) (mix (setAt t j (some x)) (u.filter (· ≠ j)) G) (u.filter (· ≠ j)) s) fun G => by
          have e : mix t u (setAt G j x) j = some x := by simp [mix, c]
          simp only [e]; congr 1; funext i; by_cases d : i = j <;> simp [mix, setAt, d, c]]
        exact this
      · have e : ∀ G, mix t u G j = t j := fun G => if_neg c
        have e2 : u.filter (· ≠ j) = u := List.filter_eq_self.2 fun i hi => by simpa using fun z : i = j => c (z ▸ hi)
        simp only [e, e2]
        cases g : t j with
        | some x => simp only [E_pure]; exact ih _ n m t u u' s (hn.2 _) (hm.2 _) hu
        | none =>
          simp only [E_map]; rw [E_comm]
          refine Near.E _ (wt_nn ..) fun x _ => ?_
          have := ih (.inl x) n m (setAt t j (some x)) u u' s (hn.2 _) (hm.2 _) fun i hi =>
            ⟨(hu i hi).1, by rw [setAt_ne _ _ fun z : i = j => c (z ▸ hi)]; exact (hu i hi).2⟩
          rw [E_congr _ (g := fun G => von b z st (fun x _ _ _ => ind x) (k (.inl x)) (mix (setAt t j (some x)) u G) u s) fun G => by
            congr 1; funext i; by_cases d : i = j <;> simp [mix, setAt, d, c]]
          exact this
    · rw [E_comm]
      exact Near.E _ (wt_nn ..) fun r _ => ih _ n m t u u' r.2 (hn.2 _) (hm.2 _) hu
theorem hopS : StmtS := fun _ _ _ _ st b z T n m s h0 h1 hn hm => by
  have := near (b := b) (st := st) h0 h1 T n m (fun _ => none) [] [] s hn hm fun _ h => nomatch h
  simp only [slots, prodF, E_pure] at this
  exact this

end E2E.AK
