import Small.LowR
/-! Parameters and local arrays of a frame. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

theorem bind_cons (p v : Nat) (ps vs : List Nat) (x : Nat) : Ir.bind (p :: ps) (v :: vs) x = if x = p then v else Ir.bind ps vs x := by
  simp only [Ir.bind, List.zip_cons_cons, List.lookup_cons]
  by_cases h : x = p
  · simp [h]
  · have : (x == p) = false := by simpa using h
    simp [h, this]
theorem bind_range' (A P Q : List Nat) : ∀ s x, Ir.bind (List.range' s A.length ++ P) (A ++ Q) x =
    if s ≤ x ∧ x < s + A.length then A.getD (x - s) 0 else Ir.bind P Q x := by
  induction A with
  | nil => intro s x; rw [if_neg (by simp)]; rfl
  | cons a A ih =>
    intro s x
    rw [List.length_cons, List.range'_succ, List.cons_append, List.cons_append, bind_cons, ih]
    by_cases h : x = s
    · rw [if_pos h, if_pos (by omega), h, Nat.sub_self]; rfl
    · rw [if_neg h]
      by_cases k : s + 1 ≤ x ∧ x < s + 1 + A.length
      · rw [if_pos k, if_pos (by omega), show x - s = x - (s + 1) + 1 by omega, List.getD_cons_succ]
      · rw [if_neg k, if_neg (by omega)]

theorem param_spec : ∀ (as : List Arr) (rs : List (Nat × Nat)) (v : Nat), rs.length = as.length →
    (paramAcc as v).1.length = as.length ∧ (paramAcc as v).2.1.length = (passed rs as).length ∧ v ≤ (paramAcc as v).2.2 ∧
    (∀ x < v, Ir.bind (paramAcc as v).2.1 (passed rs as) x = 0) ∧
    ∀ (j : Nat) (c : Acc), (paramAcc as v).1[j]? = some c → ∃ u a r, as[j]? = some a ∧ rs[j]? = some r ∧ c.base = some u ∧ c.disp = 0 ∧
      v ≤ u ∧ u < (paramAcc as v).2.2 ∧ Ir.bind (paramAcc as v).2.1 (passed rs as) u = r.1 ∧
      ((∃ k, a.size = some k ∧ c.len = .lit k) ∨
        (c.len = .var (u + 1) ∧ u + 1 < (paramAcc as v).2.2 ∧ Ir.bind (paramAcc as v).2.1 (passed rs as) (u + 1) = r.2))
  | [], [], v, _ => ⟨rfl, rfl, Nat.le_refl _, fun _ _ => rfl, fun j c h => by simp [paramAcc] at h⟩
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: as, r :: rs, v, h => by
    have h : rs.length = as.length := by simpa using h
    cases e : a.size with
    | some k =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := param_spec as rs (v + 1) h
      simp only [paramAcc, passed, e, Option.isSome_some, if_true, List.length_cons, bind_cons]
      refine ⟨by omega, by omega, by omega, fun x hx => by rw [if_neg (by omega), h4 x (by omega)], fun j c hc => ?_⟩
      cases j with
      | zero =>
        cases hc
        exact ⟨v, a, r, rfl, rfl, rfl, rfl, Nat.le_refl _, by omega, if_pos rfl, .inl ⟨k, e, rfl⟩⟩
      | succ j =>
        obtain ⟨u, a', r', x1, x2, x3, x4, x5, x6, x7, x8⟩ := h5 j c hc
        exact ⟨u, a', r', x1, x2, x3, x4, by omega, x6, by rw [if_neg (by omega), x7],
          x8.imp id fun y => ⟨y.1, y.2.1, by rw [if_neg (by omega), y.2.2]⟩⟩
    | none =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := param_spec as rs (v + 2) h
      simp only [paramAcc, passed, e, Option.isSome_none, Bool.false_eq_true, if_false, List.length_cons, bind_cons]
      refine ⟨by omega, by omega, by omega, fun x hx => by rw [if_neg (by omega), if_neg (by omega), h4 x (by omega)], fun j c hc => ?_⟩
      cases j with
      | zero =>
        cases hc
        exact ⟨v, a, r, rfl, rfl, rfl, rfl, Nat.le_refl _, by omega, if_pos rfl, .inr ⟨rfl, by omega, by rw [if_neg (by omega), if_pos rfl]⟩⟩
      | succ j =>
        obtain ⟨u, a', r', x1, x2, x3, x4, x5, x6, x7, x8⟩ := h5 j c hc
        exact ⟨u, a', r', x1, x2, x3, x4, by omega, x6, by rw [if_neg (by omega), if_neg (by omega), x7],
          x8.imp id fun y => ⟨y.1, y.2.1, by rw [if_neg (by omega), if_neg (by omega), y.2.2]⟩⟩

theorem fits_size {g : Head} {n j k : Nat} {rs : List Region} {a : Arr} {r : Region} (h : g.fits n (rs.map (·.len)) = true)
    (ha : g.params[j]? = some a) (hr : rs[j]? = some r) (hk : a.size = some k) : r.len = k := by
  simp only [Head.fits, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 (a, r.len) (List.mem_of_getElem? (i := j) (by simp [List.getElem?_zip_eq_some, ha, hr]))
  simp only [hk, Option.all_some, beq_iff_eq] at this
  exact this.symm

theorem params_ok {g : Head} {bl vs rs ad m} {s : Ir.St} {io : Nat} (fp : Nat) (ha : Args g bl vs rs ad m)
    (hv : s.var = Ir.bind (List.range (1 + g.nargs) ++ (paramAcc g.params (1 + g.vars.length)).2.1)
      (io :: vs ++ passed (ad.zip (rs.map (·.len))) g.params)) :
    (List.range (1 + g.nargs) ++ (paramAcc g.params (1 + g.vars.length)).2.1).length =
      (io :: vs ++ passed (ad.zip (rs.map (·.len))) g.params).length ∧ (entered g vs m).vars.size = g.vars.length ∧
    (paramAcc g.params (1 + g.vars.length)).1.length = g.params.length ∧ 1 + g.vars.length ≤ (paramAcc g.params (1 + g.vars.length)).2.2 ∧
    s.var 0 = io ∧ (∀ y < g.vars.length, s.var (1 + y) = (entered g vs m).var y ∧ (entered g vs m).var y < (g.var y).w.lim) ∧
    ∀ (j : Nat) (c : Acc), (paramAcc g.params (1 + g.vars.length)).1[j]? = some c → ∃ r, rs[j]? = some r ∧
      Leads c (paramAcc g.params (1 + g.vars.length)).2.2 fp s (ad.getD j 0) r.len ∧ (∀ y ∈ c.base, 1 + g.vars.length ≤ y) ∧
      ∀ y, c.len = .var y → 1 + g.vars.length ≤ y := by
  obtain ⟨l1, l2, l3, l4⟩ := ha.len
  obtain ⟨h1, h2, h3, h4, h5⟩ := param_spec g.params (ad.zip (rs.map (·.len))) (1 + g.vars.length) (by simp; omega)
  have e : ∀ x, s.var x = if x < 1 + vs.length then (io :: vs).getD x 0 else
      Ir.bind (paramAcc g.params (1 + g.vars.length)).2.1 (passed (ad.zip (rs.map (·.len))) g.params) x := fun x => by
    have := bind_range' (io :: vs) (paramAcc g.params (1 + g.vars.length)).2.1 (passed (ad.zip (rs.map (·.len))) g.params) 0 x
    rw [List.length_cons, l1, Nat.add_comm g.nargs, ← List.range_eq_range'] at this
    rw [hv, this, l1]
    simp only [Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero]
  have ev : ∀ y, (entered g vs m).var y = vs.getD y 0 := fun y => by
    simp only [entered, Head.frame, Lang.St.var, rd_toArray, List.getD_eq_getElem?_getD]
    by_cases k : y < vs.length
    · rw [List.getElem?_append_left k]
    · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (l := vs) (by omega), List.getElem?_replicate]
      split <;> rfl
  refine ⟨by simp only [List.length_append, List.length_range, List.length_cons, h2]; omega, by simp [entered, Head.frame]; omega, h1, h3,
    by rw [e, if_pos (by omega)]; rfl, fun y hy => ?_, fun j c hc => ?_⟩
  · rw [ev, e]
    by_cases k : y < vs.length
    · rw [if_pos (by omega), Nat.add_comm, List.getD_cons_succ]; exact ⟨rfl, ha.vals y k⟩
    · have z : vs.getD y 0 = 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [if_neg (by omega), h4 _ (by omega), z]; exact ⟨rfl, lim_pos _⟩
  · obtain ⟨u, a, r, x1, x2, x3, x4, x5, x6, x7, x8⟩ := h5 j c hc
    obtain ⟨y1, y2⟩ := List.getElem?_zip_eq_some.1 x2
    rw [List.getElem?_map, Option.map_eq_some_iff] at y2
    obtain ⟨q, y2, y3⟩ := y2
    have y4 : ad.getD j 0 = r.1 := by rw [List.getD_eq_getElem?_getD, y1]; rfl
    refine ⟨q, y2, ⟨?_, ?_, fun y hy => ?_, ?_⟩, fun y hy => ?_, fun y hy => ?_⟩
    · rw [x3, x4, y4, Option.elim_some, e, if_neg (by omega), x7]; rfl
    · rcases x8 with ⟨k, a1, a2⟩ | ⟨a1, -, a2⟩
      · rw [a2, fits_size ha.fits x1 y2 a1]; rfl
      · rw [a1, Opd.val, e, if_neg (by omega), a2, y3]
    · rw [x3] at hy; cases hy; exact x6
    · rcases x8 with ⟨k, -, a2⟩ | ⟨a1, a2, -⟩
      · rw [a2]; trivial
      · rw [a1]; exact a2
    · rw [x3] at hy; cases hy; exact x5
    · rcases x8 with ⟨k, -, a2⟩ | ⟨a1, -, -⟩
      · rw [a2] at hy; cases hy
      · rw [a1] at hy; cases hy; omega

/-- The blocks of local arrays. -/
def locBlks (fp : Nat) : List Arr → Nat → List Blk
  | [], _ => []
  | a :: as, off => ⟨fp + off, a.w, a.size.getD 0, true⟩ :: locBlks fp as (off + room a)
theorem room_ge (a : Arr) : a.size.getD 0 * nb a.w ≤ room a ∧ 0 < room a := by unfold room; omega
theorem local_spec (fp : Nat) : ∀ (as : List Arr) (off : Nat),
    (localAcc as off).1.length = as.length ∧ (locBlks fp as off).length = as.length ∧ off ≤ (localAcc as off).2 ∧
    (∀ (k : Nat) (a : Arr), as[k]? = some a → ∃ o, (localAcc as off).1[k]? = some ⟨none, o, .lit (a.size.getD 0)⟩ ∧
      (locBlks fp as off)[k]? = some ⟨fp + o, a.w, a.size.getD 0, true⟩) ∧
    (∀ b ∈ locBlks fp as off, fp + off ≤ b.a ∧ b.a + b.size * nb b.w ≤ fp + (localAcc as off).2 ∧ b.a < fp + (localAcc as off).2) ∧
    (locBlks fp as off).Pairwise fun b b' => b.a + b.size * nb b.w ≤ b'.a
  | [], off => ⟨rfl, rfl, Nat.le_refl _, fun _ _ h => by simp at h, nofun, .nil⟩
  | a :: as, off => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := local_spec fp as (off + room a)
    have := room_ge a
    simp only [localAcc, locBlks, List.length_cons]
    refine ⟨by omega, by omega, by omega, fun k x hx => ?_, fun b hb => ?_, .cons (fun b hb => ?_) h6⟩
    · cases k with
      | zero => cases hx; exact ⟨off, rfl, rfl⟩
      | succ k => exact h4 k x hx
    · rcases List.mem_cons.1 hb with rfl | hb
      · dsimp only; omega
      · have := h5 b hb; omega
    · have := h5 b hb; dsimp only; omega

theorem at_old {g : Head} {rs : List Region} {m : Lang.St} {a : Nat} {r : Region} (h : rs[a]? = some r) : (inner g rs m).at a = r := by
  have l := (List.getElem?_eq_some_iff.1 h).1
  rw [Places.at, inner, List.getD_eq_getElem?_getD, List.getElem?_append_left l, h]; rfl
theorem at_new {g : Head} {rs : List Region} {m : Lang.St} {k : Nat} {x : Arr} (h : g.locals[k]? = some x) :
    (inner g rs m).at (rs.length + k) = ⟨m.arrs.size + k, 0, x.size.getD 0⟩ := by
  have l := (List.getElem?_eq_some_iff.1 h).1
  rcases at_parts rs m.arrs.size g.locals (rs.length + k) with ⟨r, h1, -⟩ | ⟨k', y, h1, h2, h3⟩ | ⟨h1, -⟩
  · have := (List.getElem?_eq_some_iff.1 h1).1; omega
  · obtain rfl : k = k' := by omega
    rw [h] at h2; cases h2; exact h3
  · omega

end Small
