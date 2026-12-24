import Model.PW.ShutB
/-! The relation between the dealers on true and on shown data. -/
namespace E2E.PW.Su
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog PF2

def toP (φ : PD) : PD := { φ with y := φ.y.map pub }
def pubS (s : SD) : SD := { s with phs := s.phs.map toP }
noncomputable def datAt (s : SD) (b : Nat) (I : List Nat) : Option Dat := (s.at b I).bind (·.1.y)
structure Inv (s : SD) : Prop where
  bat : ∀ B ∈ s.bats, BatOk B
  rd : ∀ b V κ, s.rd b = some (V, κ) → ∃ B, s.bats[b]? = some B ∧ V.Ok B
  ph : ∀ φ ∈ s.phs, Shape φ.I ∧ ∀ y, φ.y = some y → y.Ok
  one : ∀ x ∈ s.phs.map (fun φ => (φ.b, φ.I)), ∀ z ∈ s.phs.map (fun φ => (φ.b, φ.I)), x.1 = z.1 → phNo x.2 = phNo z.2 → x.2 = z.2
/-- The streams l, l' at x belong to a phase that was tested. -/
def Kept (s : SD) (x : (Nat × Nat) × Id × Nat) (l l' : List Y) : Prop := ∃ I y B V κ, phNo I = x.1.2 ∧ datAt s x.1.1 I = some y ∧
  s.bats[x.1.1]? = some B ∧ s.rd x.1.1 = some (V, κ) ∧ Same (text B V I y x.2.1) (text B V I (pub y) x.2.1) l l'
def Mem (s : SD) (m m' : Memo) : Prop :=
  ∀ x, (look m x = none ∧ look m' x = none) ∨ ∃ l l', look m x = some l ∧ look m' x = some l' ∧ Kept s x l l'
def Rel (z z' : SD × Memo) : Prop := z'.1 = pubS z.1 ∧ Inv z.1 ∧ Mem z.1 z.2 z'.2

theorem at_pub (s : SD) (b : Nat) (I : List Nat) : (pubS s).at b I = (s.at b I).map fun x => (toP x.1, x.2) := by
  unfold SD.at pubS
  dsimp only
  rw [List.zipIdx_map, List.find?_map]; rfl
theorem dat_pub (s : SD) (b : Nat) (I : List Nat) : datAt (pubS s) b I = (datAt s b I).map pub := by
  unfold datAt; rw [at_pub]; cases s.at b I <;> rfl
theorem keys_pub (s : SD) : (pubS s).phs.map (fun φ => (φ.b, φ.I)) = s.phs.map fun φ => (φ.b, φ.I) := by
  unfold pubS; dsimp only; rw [List.map_map]; rfl
theorem at_get {t : SD} {b I φ u} (h : t.at b I = some (φ, u)) : t.phs[u]? = some φ ∧ φ.b = b ∧ φ.I = I := by
  have p := List.find?_some h
  simp only [decide_eq_true_eq] at p
  exact ⟨List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some h), p⟩
theorem dat_get {s : SD} {b I y} (h : datAt s b I = some y) : ∃ φ u, s.at b I = some (φ, u) ∧ φ ∈ s.phs ∧ φ.b = b ∧ φ.I = I ∧ φ.y = some y := by
  obtain ⟨⟨φ, u⟩, e1, e2⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨φ, u, e1, List.mem_of_getElem? (at_get e1).1, (at_get e1).2.1, (at_get e1).2.2, e2⟩
theorem find_set {α : Type} (p : α → Bool) {a a' : α} (e : p a' = p a) {x : α × Nat} (l : List α) : ∀ (o u : Nat), l[u]? = some a →
    (l.zipIdx o).find? (fun z => p z.1) = some x → x.2 ≠ o + u → ((l.set u a').zipIdx o).find? (fun z => p z.1) = some x := by
  induction l with
  | nil => intro o u h; cases h
  | cons c l ih =>
    intro o u h hx ne
    cases u with
    | zero =>
      cases h
      rw [List.set_cons_zero]
      rw [List.zipIdx_cons, List.find?_cons] at hx ⊢
      dsimp only at hx ⊢
      rw [e]
      cases q : p a with
      | true => rw [q] at hx; cases hx; exact absurd rfl ne
      | false => rw [q] at hx; exact hx
    | succ u =>
      rw [List.set_cons_succ]
      rw [List.zipIdx_cons, List.find?_cons] at hx ⊢
      dsimp only at hx ⊢
      cases q : p c with
      | true => rw [q] at hx; exact hx
      | false => rw [q] at hx; exact ih (o + 1) u h hx (by omega)
theorem get_left {α : Type} {l : List α} {b : Nat} {x : α} (h : l[b]? = some x) (l' : List α) : (l ++ l')[b]? = some x := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
theorem set_same {α : Type} {l : List α} {u : Nat} {x : α} (h : l[u]? = some x) : l.set u x = l := by
  obtain ⟨a, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.set_getElem_self a
theorem last_mem {J : List Nat} (h : Shape J) : J.getLastD 0 ∈ J := by
  cases J with
  | nil => exact absurd h.2.1 (by decide)
  | cons a J => rw [List.getLastD_cons]; exact List.getLastD_mem_cons

attribute [local irreducible] text Same
variable {s t : SD} {m m' : Memo}
theorem Mem.mono (h : Mem s m m') (hd : ∀ b I y, datAt s b I = some y → datAt t b I = some y)
    (hb : ∀ (b : Nat) B, s.bats[b]? = some B → t.bats[b]? = some B) (hr : ∀ b x, s.rd b = some x → t.rd b = some x) : Mem t m m' := fun x =>
  (h x).imp id fun ⟨l, l', a, a', I, y, B, V, κ, c1, c2, c3, c4, c5⟩ => ⟨l, l', a, a', I, y, B, V, κ, c1, hd _ _ _ c2, hb _ _ c3, hr _ _ c4, c5⟩
theorem Mem.cons (h : Mem s m m') {x l l'} (k : Kept s x l l') : Mem s ((x, l) :: m) ((x, l') :: m') := fun z => by
  by_cases c : x = z
  · subst c; exact .inr ⟨l, l', if_pos rfl, if_pos rfl, k⟩
  · have e : ∀ (a : List Y) (r : Memo), look ((x, a) :: r) z = look r z := fun _ _ => if_neg c
    rw [e, e]; exact h z
theorem Mem.both (h : Mem s m m') (v : Inv s) {b I y B V κ} (hy : datAt s b I = some y) (hB : s.bats[b]? = some B) (hV : s.rd b = some (V, κ))
    (i : Id) (c : Nat) : Both (text B V I y i) (text B V I (pub y) i) (look m ((b, phNo I), i, c)) (look m' ((b, phNo I), i, c)) :=
  (h _).imp id fun ⟨l, l', a, a', I', y', B', V', κ', c1, c2, c3, c4, c5⟩ => by
    dsimp only at c1 c2 c3 c4 c5
    obtain ⟨φ, _, -, p1, p2, p3, -⟩ := dat_get hy
    obtain ⟨ψ, _, -, q1, q2, q3, -⟩ := dat_get c2
    have e : ψ.I = φ.I := v.one _ (List.mem_map_of_mem q1) _ (List.mem_map_of_mem p1) (q2.trans p2.symm) (by dsimp only; rw [q3, p3, c1])
    have e' : I' = I := q3.symm.trans (e.trans p3)
    subst e'
    rw [hy] at c2; rw [hB] at c3; rw [hV] at c4
    cases c2; cases c3; cases c4
    exact ⟨l, l', a, a', c5⟩
theorem rel_back (v : Inv s) (h : Mem s m m') (b I o) : Rel (s.back b I o, m) ((pubS s).back b I o, m') := by
  cases o with
  | none => exact ⟨rfl, v, h⟩
  | some g => exact ⟨rfl, ⟨v.bat, v.rd, v.ph, v.one⟩, h⟩
theorem rel_add (v : Inv s) (h : Mem s m m') {b V I} (M er) (c : NewOk b V I (s.phs.map fun φ => (φ.b, φ.I)) s.ret) :
    Rel ({ s with phs := s.phs ++ [{ b := b, I := I, M := M, er := er }], msgs := M :: s.msgs }, m)
      ({ pubS s with phs := (pubS s).phs ++ [{ b := b, I := I, M := M, er := er }], msgs := M :: (pubS s).msgs }, m') := by
  have ne : ∀ x ∈ s.phs.map (fun φ => (φ.b, φ.I)), x.1 = b → phNo x.2 ≠ phNo I := fun x hx e q => by
    obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.1 hx
    have p := (v.ph ψ hψ).1
    have a := p.2.2.2.1; have a' := c.1.2.2.2.1
    have : I.getLastD 0 = ψ.I.getLastD 0 := by unfold phNo at q; dsimp only at q; omega
    exact c.2.2.1 _ hx e _ (last_mem c.1) (this ▸ last_mem p)
  refine ⟨by simp only [pubS, List.map_append]; rfl, ⟨v.bat, v.rd, fun φ hφ => ?_, fun x hx z hz e q => ?_⟩,
    h.mono (fun b' I' y e => ?_) (fun _ _ e => e) fun _ _ e => e⟩
  · rcases List.mem_append.1 hφ with a | a
    · exact v.ph φ a
    · rw [List.mem_singleton.1 a]; exact ⟨c.1, nofun⟩
  · simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hx hz
    rcases hx with hx | rfl <;> rcases hz with hz | rfl
    · exact v.one x hx z hz e q
    · exact absurd q (ne x hx e)
    · exact absurd q.symm (ne z hz e.symm)
    · rfl
  · obtain ⟨φ, u, a, -, -, -, a'⟩ := dat_get e
    unfold SD.at at a
    unfold datAt SD.at
    dsimp only
    rw [List.zipIdx_append, List.find?_append, a]
    exact a'
theorem rel_set (v : Inv s) (h : Mem s m m') {b I φ u} (e : s.at b I = some (φ, u)) (hn : φ.y = none) {y : Dat} (hy : y.Ok) :
    Rel ({ s with phs := s.phs.set u { φ with y := some y } }, m)
      ({ pubS s with phs := (pubS s).phs.set u { φ with y := some (pub y) } }, m') := by
  have g := (at_get e).1
  have k : (s.phs.set u { φ with y := some y }).map (fun φ => (φ.b, φ.I)) = s.phs.map fun φ => (φ.b, φ.I) := by
    rw [List.map_set]; exact set_same (by rw [List.getElem?_map, g]; rfl)
  refine ⟨by simp only [pubS, List.map_set]; rfl, ⟨v.bat, v.rd, fun ψ hψ => ?_, by rw [k]; exact v.one⟩,
    h.mono (fun b' I' z c => ?_) (fun _ _ e => e) fun _ _ e => e⟩
  · rcases List.mem_or_eq_of_mem_set hψ with a | rfl
    · exact v.ph ψ a
    · exact ⟨(v.ph φ (List.mem_of_getElem? g)).1, fun z c => by cases c; exact hy⟩
  · obtain ⟨ψ, w, a, -, -, -, a'⟩ := dat_get c
    have ne : w ≠ 0 + u := fun q => by
      have := (at_get a).1
      rw [q, Nat.zero_add, g] at this
      cases this; rw [hn] at a'; cases a'
    have := find_set (fun φ : PD => decide (φ.b = b' ∧ φ.I = I')) (a := φ) (a' := { φ with y := some y }) rfl s.phs 0 u g a ne
    exact (congrArg (fun o : Option (PD × Nat) => o.bind (·.1.y)) this).trans a'
theorem rel_ready (v : Inv s) (h : Mem s m m') {b B V} (κ) (hB : s.bats[b]? = some B) (h0 : s.rd b = none) (hV : V.Ok B) :
    Rel ({ s with rd := E2E.upd s.rd b (some (V, κ)) }, m) ({ pubS s with rd := E2E.upd (pubS s).rd b (some (V, κ)) }, m') := by
  refine ⟨rfl, ⟨v.bat, fun a V' κ' e => ?_, v.ph, v.one⟩, h.mono (fun _ _ _ e => e) (fun _ _ e => e) fun a x e => ?_⟩
  · by_cases q : a = b
    · subst q
      have e' : some (V, κ) = some (V', κ') := (if_pos rfl).symm.trans e
      cases e'; exact ⟨B, hB, hV⟩
    · exact v.rd a V' κ' ((if_neg q).symm.trans e)
  · exact (if_neg fun q => by rw [q, h0] at e; cases e).trans e
theorem rel_sample (v : Inv s) (h : Mem s m m') {B : HBat} (hB : BatOk B) :
    Rel ({ s with bats := s.bats ++ [B] }, m) ({ pubS s with bats := (pubS s).bats ++ [B] }, m') := by
  refine ⟨rfl, ⟨fun C a => ?_, fun b V κ e => ?_, v.ph, v.one⟩, h.mono (fun _ _ _ e => e) (fun _ _ e => get_left e _) fun _ _ e => e⟩
  · rcases List.mem_append.1 a with a | a
    · exact v.bat C a
    · rw [List.mem_singleton.1 a]; exact hB
  · obtain ⟨C, a, a'⟩ := v.rd b V κ e
    exact ⟨C, get_left a _, a'⟩

end E2E.PW.Su
