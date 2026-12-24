import GyreHelped.Links.Proof.Follow.BatchRel
/-! # The moves `start` and `join` -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Common.Channels Polynomial GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {X : Ctx p L κ}

theorem map_set_same {α β : Type} {f : α → β} {l : List α} {n : ℕ} {x y : α} (h : l[n]? = some x) (e : f y = f x) :
    (l.set n y).map f = l.map f := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  rw [List.map_set, e, ← List.getElem_map f (h := by simpa using lt), List.set_getElem_self]
theorem map_set_congr {α β : Type} {f g : α → β} {l : List α} {n : ℕ} {y : α} (h : ∀ x ∈ l, g x = f x) :
    (l.set n y).map g = (l.map f).set n (g y) := by rw [List.map_set, List.map_congr_left h]
theorem findIdx_nodup {α β : Type} {f : α → β} {l : List α} (h : (l.map f).Nodup) {n : ℕ} {x : α} (hx : l[n]? = some x)
    {P : α → Bool} (hP : ∀ y, P y = true ↔ f y = f x) : l.findIdx P = n := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  refine (List.findIdx_eq lt).2 ⟨(hP _).2 rfl, fun m hm => ?_⟩
  rw [Bool.eq_false_iff]
  intro e
  have := (List.Nodup.getElem_inj_iff h (i := m) (hi := by simp; omega) (j := n) (hj := by simpa using lt)).1
    (by simpa using (hP _).1 e)
  omega
theorem Cap.number_val (cap : Cap p) {ι : Type} {l : List (ι × Run p × Digest)} (h : (l.map fun y => (y.1, y.2.2)).Nodup) {n a r v}
    (hx : l[n]? = some (a, r, v)) (lt : n < cap.n) : (cap.number l a v).val = n := by
  have := findIdx_nodup h hx (P := fun y => y.1 = a ∧ y.2.2 = v) fun y => by simp
  simp only [Cap.number, this]
  rw [dif_pos ⟨(List.getElem?_eq_some_iff.1 hx).1, lt⟩]

theorem moves_start (O : Ops X) (F : Facts X) (j r t) : Moves X (.start j r t) := fun w s u h => by
  obtain ⟨e, hk⟩ := F.helperKey w s u j r h
  simp only [answerWith]
  cases e1 : s.helperKey X.E X.sl j r with
  | none =>
    rw [e1, Option.map_none, Option.map_eq_none_iff] at e
    rw [e]; exact .pure fun _ => ⟨rfl, h⟩
  | some k =>
    obtain ⟨kid, o⟩ := k
    rw [e1, Option.map_some, Option.map_eq_some_iff] at e
    obtain ⟨⟨kid', o'⟩, e2, e3⟩ := e
    obtain ⟨rfl, e3⟩ := Prod.mk.inj e3
    have r1 : o'.rho = o.rho := by have := congrArg Key.Held.rho e3; exact this
    have r2 : o'.t = o.t := by have := congrArg Key.Held.t e3; exact this
    obtain ⟨k1, k2, k3, V, k4⟩ := hk _ e1
    have len : u.batches.length = s.batches.length := by rw [h.shadow.batches, List.length_map]
    rw [e2]; dsimp only; rw [len, r1, r2]
    refine .ite Iff.rfl (fun lt => ?_) fun _ => .pure fun _ => ⟨rfl, h⟩
    have := (O.start w j r t (.inl t) h.wire k3 (by rw [k4]; rfl)).bind (f := fun v => pure (some (s.batches.length, v),
      { s with batches := s.batches ++ [⟨.start (.inl j) r t (o.rho, o.t), 0, 0, v, none, some kid', 0, []⟩] })) (f' := fun v =>
      pure (some (s.batches.length, v), { u with batches := u.batches ++ [⟨.start (.inl j) r t (o.rho, o.t), 0, 0, v, none, some kid', 0, []⟩] }))
      (S := fun a b w' => a.1 = b.1 ∧ Rel X w' a.2 b.2) ?_
    · simpa only [bind_assoc, pure_bind] using this
    rintro v _ w' ⟨rfl, hw, le, ec, ends, made, hI⟩
    refine .pure fun _ => ⟨rfl, ?_⟩
    have aft : After X w.I w'.I := hI ▸ (After.refl h.reached h.coins).ideal F _
    have lt' : w.I.batches.length < p.procs := by
      rw [h.batches, List.length_map]; have := X.cap.room; omega
    have := h.batchMove F hw le (by rw [ec]) (by rw [ec]) ends aft
      (s.batches ++ [⟨.start (.inl j) r t (o.rho, o.t), 0, 0, v, none, some kid', 0, []⟩]) (l := w.I.said) ?_ ?_
      (by simp; omega) ?_ fun _ _ _ _ e => .inl (made ▸ e)
    · rwa [List.map_append, ← h.shadow.batches] at this
    · rw [hI, List.map_append, List.map_congr_left fun x hx => (h.batch x hx).batchProc le, ← h.batches]
      simp only [Ctx.ideal, answerD, answer, Engine.answerWith, k1, via_pure, eval_pure, if_pos (And.intro k2 lt')]
      rfl
    · rw [ec, List.map_append, List.map_append, h.starts]; rfl
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact (h.batch x hx).later le aft.ext.said
      · rw [List.mem_singleton.1 hx]
        exact ⟨⟨_, le.kids _ _ k4, rfl⟩, by simp, fun _ => rfl, by simp⟩

theorem moves_join (O : Ops X) (F : Facts X) (n ns) : Moves X (.join n ns) := fun w s u h => by
  simp only [answerWith, h.shadow.batches, List.getElem?_map]
  cases hx : s.batches[n]? with
  | none => exact .pure fun _ => ⟨by trivial, h⟩
  | some x =>
    simp only [Option.map_some]
    refine .ite Iff.rfl (fun ⟨hr, j, hj, hn⟩ => ?_) fun _ => .pure fun _ => ⟨by trivial, h⟩
    have mem := List.mem_of_getElem? hx
    have tie := h.batch x mem
    obtain ⟨k, k1, k2⟩ := tie.kid
    have lt := (List.getElem?_eq_some_iff.1 hx).1
    have hxI : w.I.batches[n]? = some (x.ideal none) := by
      rw [h.batches, List.getElem?_map, hx, Option.map_some, batchProc_unjoined hr]
    obtain ⟨-, -, -, -, -, fresh, -⟩ := (F.basic _ h.reached).1.batches n _ hxI
    obtain ⟨v0, d0, t0, -⟩ := fresh rfl
    have hs : w.c.starts[n]? = some (j, x.core.run, x.nonce) := by
      have := congrArg (·[n]?) h.starts
      simp only [List.getElem?_map, hx, Option.map_some, Option.map_eq_some_iff, hj] at this
      obtain ⟨⟨a, b⟩, e1, e2⟩ := this
      obtain ⟨e2, rfl⟩ := Prod.mk.inj e2
      obtain rfl : a = j := Sum.inl.inj e2
      exact e1
    refine (O.hash w (.batch (x.kid.getD 0) x.core.task ns) h.wire).bind ?_
    rintro _ _ w₁ ⟨rfl, rfl, hh, hw₁, c₁⟩
    set rid := X.h (.batch (x.kid.getD 0) x.core.task ns)
    let R : Rid p := ⟨x.core.run, x.core.task, fun a => X.cap.number w₁.c.starts a (ns a)⟩
    have hg : w₁.c.get rid = some (.batch R []) := by
      rw [hw₁.current _ hh, Core.meaning, k2, Option.getD_some, F.runOf w₁ _ k hw₁ (c₁.le.kids _ _ k1), Option.bind_some,
        if_pos ⟨j, by rw [c₁.starts, hn]; exact List.mem_of_getElem? hs⟩]
    have num : (R.nonces j).val = n :=
      X.cap.number_val hw₁.startsOnce (r := x.core.run) (by rw [c₁.starts, hn]; exact hs) (lt.trans_le h.caps.1)
    refine (O.told w₁ (.join n rid) (.join n rid) hw₁ trivial trivial).bind ?_
    rintro _ _ _ ⟨-, -, rfl, hw₂⟩
    have hI : X.heard w₁.c (.join n rid) w₁.I = ((), (X.ideal (.join n R.nonces) w.I).2) := by
      rw [Ctx.heard, hear, hg, c₁.I]; exact heard_done ..
    rw [hI] at hw₂ ⊢
    refine .pure fun _ => ⟨by trivial, ?_⟩
    have aft := (After.refl h.reached h.coins).ideal F (.join n R.nonces)
    have := h.batchMove (w' := w₁.at _) F hw₂ c₁.le c₁.nonces c₁.kids c₁.ends aft
      (s.batches.set n { x with rid := some rid, dg := rid }) (l := w.I.said) ?_ ?_ (by simpa using h.caps.1) ?_
      fun _ _ _ _ e => .inl ((c₁.made _ e).resolve_right id)
    · rwa [List.map_set] at this
    · dsimp only [St.at]
      rw [map_set_congr (f := w.c.batchProc) fun y hy => (h.batch y hy).batchProc (w' := w₁) c₁.le, ← h.batches,
        batchProc_joined (c := w₁.c) rfl hg]
      show (X.ideal _ _).2 = _
      simp only [Ctx.ideal, answerD, answer, Engine.answerWith, via_pure, eval_pure, hxI]
      rw [if_pos ⟨trivial, j, hj, num⟩]
      rfl
    · show (w₁.c.starts.map _) = _
      rw [c₁.starts, h.starts]; symm; exact map_set_same hx (by rfl)
    · intro y hy
      rcases List.mem_or_eq_of_mem_set hy with hy | rfl
      · exact (h.batch y hy).later c₁.le aft.ext.said
      · have d1 : x.core.dealNamed = [] := by simpa [Proc.face] using d0
        have t1 : x.core.takeNamed = [] := by simpa [Proc.face] using t0
        have v1 : x.core.view = [] := v0
        refine ⟨⟨k, c₁.le.kids _ _ k1, k2⟩, tie.made, by simp, fun _ e => ?_⟩
        cases e
        exact ⟨R.nonces, hg, by rw [v1]; exact hg, ⟨by simp [d1], by simp [t1]⟩, by simp [tie.unjoined hr]⟩
end GyreHelped.Links
