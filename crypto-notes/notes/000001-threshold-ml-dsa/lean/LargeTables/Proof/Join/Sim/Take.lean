import LargeTables.Proof.Join.Sim.Keyed

/-! # The reply to a list, and the moves of the desk -/
noncomputable section
namespace LargeTables.Run.Sim
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open LargeTables.Wire (Mine Desk Stock Named Move With keyPoints)
open MoulinTables (Name Item Shares KeyTest)
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {ν : Shares → PMF Pair} {key : KeyOnly.Key} {dealer : Bool}
variable {s s₂ : F.Home} {f f₂ : F.setting.Func} {d : F.Dg → Option (Items F)} {D : Desk F.rings} {w : Stock F.rings}
variable (ok : Setup F X C C') (hK : KeyTest key.2) (h : Link C C' X key dealer s f d D w)
include ok h

theorem Link.take (j a y) : Goal C C' N X ν key dealer (.take j a y) (s, f, d)
    (right C C' N X ν key dealer (star C' dealer key) (.take j a y) (({ s with desk := D }, f), w)) := by
  rcases hs : s.stage j with _ | _ | ⟨l, o₁, o₂, own⟩ | _ | _ | _ | _
  case listed =>
    let Out (r r' : Option F.Sent × F.Home) : Prop := Even s D r r' ∨ ∃ k, (l.number ≠ 1 ∧ l.number ≠ 2 ∧ l.number ≠ 3) ∧
      r = (none, Over.storedAt s j l.first k (keyOf o₁ o₂)) ∧ r' = (none, Over.storedAt { s with desk := D } j l.first k (keyOf o₁ o₂))
    have q : (code C C' N ν key dealer (.take j a y) s).Calls loud 0 := by
      simp only [code, turn, hs]
      refine quiet_bind (tags_quiet (fun i => .mac l j i own) (fun _ => rfl) _ _ fun _ => look_quiet _) fun _ => ?_
      split_ifs <;> first | trivial | exact list_quiet ..
    have P : Paired Out (fun _ => False) (code C C' N ν key dealer (.take j a y) s) (code C C' N (fun _ => pure 0) key dealer (.take j a y) { s with desk := D }) := by
      simp only [code, turn, hs]
      refine Paired.after _ fun _ => ?_
      have ev {x : F.Stage} (hx : ∀ kid, x ≠ .stored kid) : Out (none, s.at j x) (none, Home.at { s with desk := D } j x) :=
        .inl (even_at _ (fun kid e => absurd e (hx kid)) rfl rfl)
      split_ifs with h₀ h₁ h₂ h₃ h₄ h₅
      · exact Paired.pure (.inl (ev nofun))
      · exact Paired.pure (.inl (ev nofun))
      · exact Paired.pure (.inl (ev nofun))
      · exact (list_even (s' := { s with seeded := True }) rfl rfl _ _ _ _ _).mono (fun _ _ e => .inl (.inl e)) fun _ e => e
      · exact Paired.pure (.inl (ev nofun))
      · exact (list_even rfl rfl _ _ _ _ _).mono (fun _ _ e => .inl (.inl e)) fun _ e => e
      · exact Paired.pure (.inl (.inr ⟨_, ⟨h₁, h₃, h₅⟩, rfl, rfl⟩))
    refine of_moves h ?_
    rw [← bind_pure (middle ..), middle_eq, bind_map_left]
    simp only [Over.right, played_eq, bind_map_left]
    refine (lift q P f d).bind' ?_
    rintro ⟨⟨a, s₂⟩, _⟩ ⟨⟨b, s₂'⟩, f₂⟩ ⟨⟨e₁, e₂, e₃, e₄⟩ | ⟨k, n, e₁, e₂⟩, rfl⟩
    · dsimp only at e₁ e₂ e₃ e₄ ⊢
      have ns (kid) : s₂'.stage j ≠ .stored kid := fun e => by rw [e₂] at e; have := e₄ j kid e; rw [hs] at this; cases this
      rw [hs]
      generalize s₂'.stage j = z at ns
      cases z <;> first | exact absurd rfl (ns _) | exact Paired.pure (.inl ⟨e₁, fun mv => .inl ⟨D, Prod.ext e₂ rfl, h.quiet ok mv e₃ e₄⟩⟩)
    · cases e₁; cases e₂
      have e : (Over.storedAt { s with desk := D } j l.first k (keyOf o₁ o₂)).stage j = .stored (some l.first) := by simp [Over.storedAt, Home.at]
      dsimp only; rw [hs, e]
      refine Paired.pure (.inl ⟨rfl, fun mv => ?_⟩)
      by_cases so : Sound key dealer f₂ (Over.storedAt s j l.first k (keyOf o₁ o₂))
      · exact .inl ⟨_, by simp only [Over.storedAt, h.copy]; rfl, h.store ok hs n mv so⟩
      · exact .inr ⟨h.reach.step ok rewrites_star mv, so⟩
  all_goals
    have e₁ (ν) (D) : code C C' N ν key dealer (.take j a y) { s with desk := D } = pure (none, { s with desk := D }) := by simp only [code, turn, hs]
    refine of_moves h ?_
    simp only [Over.right, middle_eq, played_eq, e₁, show code C C' N ν key dealer (.take j a y) s = _ from e₁ ν s.desk, served_pure, map_pure, pure_bind, hs]
    exact Paired.pure (.inl ⟨rfl, fun _ => .inl ⟨D, rfl, h⟩⟩)

omit ok h in
theorem moveO_still (W : Desk F.rings) (hl : Listed W.book) (x : Move F.rings) : Lands (fun r => Still W r.2) (moveO C N ν W x) := (move_still _ _ _ _ W hl x).via _
/-- A move of both desks, once the key stands. -/
theorem Link.moved (x : Move F.rings) (hk : s.desk.book.key ≠ none)
    (e : middle C C' N X ν dealer key (.move x) (s, f, d) = (fun r => (r.1, { s with desk := r.2 }, f, d)) <$> moveO C N ν s.desk x) :
    Goal C C' N X ν key dealer (.move x) (s, f, d) ((fun o => (o.1, ({ s with desk := D }, f), o.2)) <$> wiredO C C' N ν key (.move x) w) := by
  refine of_moves h ?_
  have k : s.desk.book.key = some key.pub := by
    obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 hk; rw [e, h.pub k e]
  have ed : w.desk = adjust s.desk w.desk.book.made w.desk.book.keyed w.desk.mine := h.desk.trans (by rw [← k])
  have em : moveO C N ν w.desk x = (fun r => (r.1, adjust r.2 w.desk.book.made w.desk.book.keyed w.desk.mine)) <$> moveO C N ν s.desk x := by
    rw [moveO, moveO, ← Common.via_map, ← move_adjust _ _ _ _ _ _ _ _ hk h.listed fun j y m => ?_, ← ed]
    obtain ⟨⟨kid, a⟩, b, -⟩ := h.marks j y m
    exact ⟨(h.stored j kid a).2, b⟩
  rw [e, wired_move, em, Functor.map_map, Functor.map_map]
  refine Paired.map (((Paired.refl (Lost := fun _ => False) _).leaves (moveO_still s.desk h.listed x)).mono ?_ fun _ e => e.1)
  rintro ⟨a, W⟩ _ ⟨rfl, st⟩
  refine .inl ⟨rfl, fun mv => .inl ⟨D, rfl, h.reach.step ok rewrites_star mv, h.copy.trans st.key.symm, h.blank, st.key ▸ h.pub, ?_, st.listed, st.made.trans h.made,
    fun j kid a => ⟨st.key ▸ hk, st.mine ▸ (h.stored j kid a).2⟩, fun j y m => st.mine ▸ h.marks j y fun e => m ((st.mark j y).2 e), h.shared, h.future, h.drawn⟩⟩
  show adjust W _ _ _ = adjust { W with book := { W.book with key := some key.pub } } _ _ _
  rw [← k, ← st.key]; rfl
omit ok h in
theorem middle_move (x : Move F.rings) (hx : ∀ κ l i, x ≠ .late (.plus κ l i)) :
    middle C C' N X ν dealer key (.move x) (s, f, d) = (fun r => (r.1, { s with desk := r.2 }, f, d)) <$> moveO C N ν s.desk x := by
  have e : code C C' N ν key dealer (.move x) s = (fun r => (r.1, { s with desk := r.2 })) <$> s.desk.move C N hashed ν x := by
    rcases x with _ | _ | _ | _ | x <;> try rfl
    cases x <;> first | rfl | exact absurd rfl (hx _ _ _)
  rw [middle_eq, e, served_map, served_move, Functor.map_map, Functor.map_map]
theorem Link.hash (z) : Goal C C' N X ν key dealer (.move (.hash z)) (s, f, d)
    (right C C' N X ν key dealer (star C' dealer key) (.move (.hash z)) (({ s with desk := D }, f), w)) := by
  refine of_moves h ?_
  rw [middle_move _ fun _ _ _ e => by cases e]
  simp only [Over.right, wired_move, moveO, Desk.move, Common.via_map, Functor.map_map]
  exact Paired.map ((Paired.refl _).mono (fun _ _ e => .inl ⟨e, fun _ => .inl ⟨D, rfl, h⟩⟩) fun _ e => e)
theorem Link.plus (κ l i) : Goal C C' N X ν key dealer (.move (.late (.plus κ l i))) (s, f, d)
    (right C C' N X ν key dealer (star C' dealer key) (.move (.late (.plus κ l i))) (({ s with desk := D }, f), w)) := by
  refine of_moves h ?_
  have e : w.desk.shifts = s.desk.shifts := by rw [h.desk]; rfl
  simp only [Over.right, wired_move, moveO, move_plus _ _ _ _ w.desk (by simp [h.wireKey]), Common.via_map, Common.via_sample, Functor.map_map, e]
  have m : middle C C' N X ν dealer key (.move (.late (.plus κ l i))) (s, f, d) = (fun r => (r.1, { s with desk := { s.desk with shifts := r.2 } }, f, d)) <$>
      sample (MoulinTables.lookUp s.desk.shifts (κ, l, i)) := rfl
  rw [m]
  refine Paired.map ((Paired.refl _).mono ?_ fun _ e => e)
  rintro a _ rfl
  refine .inl ⟨rfl, fun mv => .inl ⟨D, rfl, ?_⟩⟩
  exact ⟨h.reach.step ok rewrites_star mv, h.copy, h.blank, h.pub, by rw [h.desk]; rfl, h.listed, h.made, h.stored, h.marks, h.shared, h.future, h.drawn⟩
theorem Link.move (x : Move F.rings) : Goal C C' N X ν key dealer (.move x) (s, f, d)
    (right C C' N X ν key dealer (star C' dealer key) (.move x) (({ s with desk := D }, f), w)) := by
  by_cases h₁ : ∃ z, x = .hash z
  · obtain ⟨z, rfl⟩ := h₁; exact h.hash ok z
  by_cases h₂ : ∃ κ l i, x = .late (.plus κ l i)
  · obtain ⟨κ, l, i, rfl⟩ := h₂; exact h.plus ok κ l i
  have m := middle_move (C := C) (C' := C') (N := N) (X := X) (ν := ν) (key := key) (dealer := dealer) (s := s) (f := f) (d := d) x fun κ l i e => h₂ ⟨κ, l, i, e⟩
  have e : right C C' N X ν key dealer (star C' dealer key) (.move x) (({ s with desk := D }, f), w) = if D.book.key = none then
      (fun o => (o.1, o.2, w)) <$> playedO C C' N X (star C' dealer key) (.move x) ({ s with desk := D }, f)
      else (fun o => (o.1, ({ s with desk := D }, f), o.2)) <$> wiredO C C' N ν key (.move x) w := by
    rcases x with _ | _ | _ | _ | x <;> first | exact absurd ⟨_, rfl⟩ h₁ | rfl | skip
    cases x <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ h₂
  rw [e]; split_ifs with hk
  · obtain ⟨a, bl⟩ := move_blank C N x fun z e => h₁ ⟨z, e⟩
    have e₁ (ν) (W : Desk F.rings) (b : W.move C N (hashed (Q := F.setting.Both) (A := Both.Ans _)) ν x = pure (a, W)) :
        code C C' N ν key dealer (.move x) { s with desk := W } = pure (a, { s with desk := W }) := by
      have e : code C C' N ν key dealer (.move x) { s with desk := W } = (fun r => (r.1, { s with desk := r.2 })) <$> W.move C N hashed ν x := by
        rcases x with _ | _ | _ | _ | x <;> try rfl
        cases x <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ h₂
      rw [e, b]; rfl
    have em := h.empty (h.copy ▸ hk)
    refine of_moves h ?_
    rw [middle_eq, played_eq, e₁ _ D (bl _ _ _ _ D hk (h.blank hk).1 (h.blank hk).2),
      show code C C' N ν key dealer (.move x) s = _ from e₁ ν s.desk (bl _ _ _ _ _ (h.copy ▸ hk) em.1 em.2)]
    exact Paired.pure (.inl ⟨rfl, fun _ => .inl ⟨D, rfl, h⟩⟩)
  · exact h.moved ok x (h.copy ▸ hk) m

end LargeTables.Run.Sim
