import Small.VecDef
import Small.Big
import Lang.Arrays
/-! Statements that store nothing and pass no array, as functions on what a procedure sees. -/
namespace Small.Vec
open Threshold Threshold.Processor
open Lang

abbrev Ran := Option (St × List (List Nat))
def ploop (f : Nat → St → Ran) : Nat → Nat → St → Ran
  | 0, _, s => some (s, [])
  | n + 1, k, s => (f k s).bind fun r => (ploop f n (k + 1) r.1).map fun r' => (r'.1, r.2 ++ r'.2)
/-- The final state and the words of the events; none: a fault. -/
def prun : Stmt → St → Ran
  | .skip, s => some (s, [])
  | .seq a b, s => (prun a s).bind fun r => (prun b r.1).map fun r' => (r'.1, r.2 ++ r'.2)
  | .set x e, s => (e.eval s).map fun v => (s.set x v, [e.leak s])
  | .for i lo hi body, s => (lo.eval s).bind fun l => (hi.eval s).bind fun h =>
    (ploop (fun k s => prun body (s.set i k)) (h - l) l s).map fun r => (r.1, [lo.leak s, [l], hi.leak s, [h]] ++ r.2)
  | .call g body res x args _, s => (args.mapM (Expr.eval s)).bind fun vs =>
    if vs.length = g.nargs then (prun body (g.frame vs [])).bind fun r => (res.eval r.1).map fun v =>
      (s.setO x v, args.map (Expr.leak s) ++ (r.2 ++ [res.leak r.1])) else none
  | _, _ => none

variable {O : Oracle} {dur : Nat → Bool} {s s' : St} {u : List (List Nat)}
theorem vals_eq {es : List Expr} : ∀ {vs t}, Vals s es vs t → es.mapM (Expr.eval s) = some vs ∧ t = (es.map (Expr.leak s)).map .leak := by
  induction es with
  | nil => rintro _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | cons e es ih =>
    rintro _ _ ⟨v, vs, t, h, h', rfl, rfl⟩
    obtain ⟨a, rfl⟩ := ih h'
    exact ⟨by rw [List.mapM_cons, h, a]; rfl, rfl⟩
/-- The end of a run in which only variables change. -/
def Ends (ρ : Places) (m : St) (k : Nat) (x : Ran) (t : Events) (r : End) : Prop :=
  ∃ m' u, x = some (ρ.view m', u) ∧ m'.arrs = m.arrs ∧ r = some (m', k) ∧ t = u.map .leak
theorem big_prun (c : Stmt) : plain c = true → ∀ {ρ m k t r}, Big O dur c ρ m k t r → Ends ρ m k (prun c (ρ.view m)) t r := by
  induction c with
  | skip => rintro _ ρ m k _ _ ⟨rfl, rfl⟩; exact ⟨m, [], rfl, rfl, rfl, rfl⟩
  | seq a b iha ihb =>
    rintro hp ρ m k t r ⟨t1, r1, h1, h2⟩
    simp only [plain, Bool.and_eq_true] at hp
    obtain ⟨m1, u1, e1, a1, rfl, rfl⟩ := iha hp.1 h1
    obtain ⟨t2, h2, rfl⟩ := h2
    obtain ⟨m2, u2, e2, a2, rfl, rfl⟩ := ihb hp.2 h2
    exact ⟨m2, u1 ++ u2, by simp only [prun, e1, Option.bind_some, e2, Option.map_some], a2.trans a1, rfl, List.map_append.symm⟩
  | set x e => rintro _ ρ m k _ _ ⟨v, h, rfl, rfl⟩; exact ⟨m.set x v, _, by simp only [prun, h, Option.map_some]; rfl, rfl, rfl, rfl⟩
  | «for» i lo hi body ih =>
    rintro hp ρ m k t r ⟨l, h, _, _, t3, ⟨h1, rfl⟩, ⟨h2, rfl⟩, h3, rfl⟩
    have : Ends ρ m k (ploop (fun k s => prun body (s.set i k)) (h - l) l (ρ.view m)) t3 r := by
      clear h1 h2
      generalize h - l = n at h3
      induction n generalizing l m t3 with
      | zero => obtain ⟨rfl, rfl⟩ := h3; exact ⟨m, [], rfl, rfl, rfl, rfl⟩
      | succ n ihn =>
        obtain ⟨t1, r1, h1, h2⟩ := h3
        obtain ⟨m1, u1, e1, a1, rfl, rfl⟩ := ih hp h1
        obtain ⟨t2, h2, rfl⟩ := h2
        obtain ⟨m2, u2, e2, a2, rfl, rfl⟩ := ihn _ _ h2
        have e1' : prun body ((ρ.view m).set i l) = _ := e1
        exact ⟨m2, u1 ++ u2, by simp only [ploop, e1', Option.bind_some, e2, Option.map_some], a2.trans a1, rfl, List.map_append.symm⟩
    obtain ⟨m', u, e, a, rfl, rfl⟩ := this
    exact ⟨m', _, by simp only [prun, h1, h2, Option.bind_some, e, Option.map_some]; rfl, a, rfl, rfl⟩
  | call g body res x args arrs ih =>
    rintro hp ρ m k t r ⟨vs, rs, t1, t2, t3, r3, t4, h1, h2, h3, h4, h5, rfl⟩
    simp only [plain, Bool.and_eq_true, List.isEmpty_iff] at hp
    obtain ⟨⟨rfl, hl⟩, hp⟩ := hp
    obtain ⟨rfl, rfl⟩ := h2
    obtain ⟨e0, rfl⟩ := vals_eq h1
    obtain ⟨m1, u1, e1, a1, rfl, rfl⟩ := ih hp h4
    obtain ⟨_, ⟨v, e2, rfl, rfl⟩, rfl⟩ := h5
    have n : vs.length = g.nargs := by simp only [Head.fits, Bool.and_eq_true, beq_iff_eq] at h3; exact h3.1.1
    have p : inner g ([].map ρ.ptr) m = [] := by simp [inner, hl, fresh]
    have q : Places.view [] (entered g vs m) = g.frame vs [] := by simp [Places.view, entered, Head.frame, hl]
    have z : left m m1 = m := by simp [left, a1, entered, Head.frame, hl]
    rw [p] at e1 e2
    rw [q] at e1
    refine ⟨m.setO x v, args.map (Expr.leak (ρ.view m)) ++ (u1 ++ [res.leak (Places.view [] m1)]), ?_, by cases x <;> rfl, by rw [z], ?_⟩
    · simp only [prun, e0, Option.bind_some, n, if_true, e1, e2, Option.map_some]
      cases x <;> rfl
    · rw [p]; simp
  | _ => intro h; cases h

theorem ploop_add {f : Nat → St → Ran} (a b : Nat) : ∀ {k s s' u}, ploop f (a + b) k s = some (s', u) →
    ∃ s1 u1 u2, ploop f a k s = some (s1, u1) ∧ ploop f b (k + a) s1 = some (s', u2) ∧ u = u1 ++ u2 := by
  induction a with
  | zero => intro k s s' u h; exact ⟨s, [], u, rfl, by simpa using h, rfl⟩
  | succ a ih =>
    intro k s s' u h
    rw [Nat.add_right_comm] at h
    simp only [ploop, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨r, h1, r', h2, rfl, rfl⟩ := h
    obtain ⟨s1, u1, u2, e1, e2, e3⟩ := ih (s' := r'.1) (u := r'.2) h2
    exact ⟨s1, r.2 ++ u1, u2, by simp only [ploop, h1, Option.bind_some, e1, Option.map_some],
      by rwa [Nat.add_assoc, Nat.add_comm 1] at e2, by rw [e3, List.append_assoc]⟩
/-- The states between the rounds, if each round has c events. -/
theorem ploop_states {f : Nat → St → Ran} {c : Nat} (hc : ∀ k s r, f k s = some r → r.2.length = c) (n : Nat) :
    ∀ {k s s' u}, ploop f n k s = some (s', u) →
    ∃ S : Nat → St, S 0 = s ∧ S n = s' ∧ u.length = n * c ∧ ∀ l < n, ∃ v, f (k + l) (S l) = some (S (l + 1), v) := by
  induction n with
  | zero => intro k s s' u h; cases h; exact ⟨fun _ => s, rfl, rfl, by simp, nofun⟩
  | succ n ih =>
    intro k s s' u h
    simp only [ploop, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨r, h1, r', h2, rfl, rfl⟩ := h
    obtain ⟨S, e0, e1, e2, e3⟩ := ih (s' := r'.1) (u := r'.2) h2
    refine ⟨fun l => match l with | 0 => s | l + 1 => S l, rfl, e1, by rw [List.length_append, e2, hc _ _ _ h1, Nat.succ_mul]; omega, fun l hl => ?_⟩
    cases l with
    | zero => exact ⟨r.2, by simp only [e0]; exact h1⟩
    | succ l => obtain ⟨v, e⟩ := e3 l (by omega); exact ⟨v, by rwa [Nat.add_assoc, Nat.add_comm 1] at e⟩

/-- No loop inside. -/
def flat : Stmt → Bool
  | .skip | .set .. => true
  | .seq a b => flat a && flat b
  | .call _ b .. => flat b
  | _ => false
theorem sums_sets {w : W} {c : Stmt} {y : Nat} (h : y ∈ sums w c) : y ∈ sets c := by
  induction c with
  | seq a b iha ihb => simp only [sums, sets, List.mem_append] at h ⊢; exact h.imp iha ihb
  | set x e => simp only [sums] at h; split at h <;> simp_all [sets]
  | _ => cases h
theorem var_set {x y v : Nat} : (s.set x v).var y = if y = x ∧ x < s.vars.size then v else s.var y := rd_wr
theorem prun_flat (c : Stmt) : flat c = true → ∀ {s s' u}, prun c s = some (s', u) →
    s'.arrs = s.arrs ∧ s'.vars.size = s.vars.size ∧ u.length = count c ∧ ∀ y, y ∉ sets c → s'.var y = s.var y := by
  induction c with
  | skip => intro _ s s' u h; cases h; exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | seq a b iha ihb =>
    intro hf s s' u h
    simp only [flat, Bool.and_eq_true] at hf
    simp only [prun, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨r1, h1, r2, h2, rfl, rfl⟩ := h
    obtain ⟨a1, a2, a3, a4⟩ := iha hf.1 (s' := r1.1) (u := r1.2) h1
    obtain ⟨b1, b2, b3, b4⟩ := ihb hf.2 (s' := r2.1) (u := r2.2) h2
    refine ⟨b1.trans a1, b2.trans a2, by rw [List.length_append, a3, b3, count], fun y hy => ?_⟩
    simp only [sets, List.mem_append, not_or] at hy
    exact (b4 y hy.2).trans (a4 y hy.1)
  | set x e =>
    intro _ s s' u h
    simp only [prun, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨v, _, rfl, rfl⟩ := h
    exact ⟨rfl, size_wr, rfl, fun y hy => rd_wr_ne (by simpa [sets] using hy)⟩
  | call g body res x args arrs ih =>
    intro hf s s' u h
    simp only [prun, Option.bind_eq_some_iff] at h
    obtain ⟨vs, _, h⟩ := h
    split at h
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨r1, h1, v, _, rfl, rfl⟩ := h
      have := (ih hf (s' := r1.1) (u := r1.2) h1).2.2.1
      refine ⟨by cases x <;> rfl, ?_, by simp [count, this]; omega, fun y hy => ?_⟩
      · cases x
        · rfl
        · exact size_wr
      · cases x
        · rfl
        · exact rd_wr_ne (by simpa [sets] using hy)
    · cases h
  | _ => intro h; cases h

end Small.Vec
