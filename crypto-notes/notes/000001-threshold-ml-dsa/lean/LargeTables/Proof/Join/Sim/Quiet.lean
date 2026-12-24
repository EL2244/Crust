import LargeTables.Proof.Join.Sim.Rel

/-! # Turns that leave the desks -/
noncomputable section
namespace LargeTables.Run.Sim
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open LargeTables.Wire (Mine Desk Stock Named Move With keyPoints)
open MoulinTables (Name Item Shares KeyTest)
variable {p : Profile} {F : Frame p} (C C' : Finset p.Party) (N : ℕ) (X : F.Rules) (ν : Shares → PMF Pair) (key : KeyOnly.Key) (dealer : Bool)

/-- The code of a turn on true values. -/
def code (x : Move' F) (s : F.Home) : F.Code F.setting.Both (Both.Ans _) (x.Ans × F.Home) :=
  turn C C' N F.runPorts (if dealer then some key else none) key.1.2 (fun _ => masks) (fourthList · key.1.2) ν x s
theorem middle_eq (x : Move' F) (s : F.Home) (u) : middle C C' N X ν dealer key x (s, u) =
    (fun r => (r.1.1, r.1.2, r.2)) <$> served (code C C' N ν key dealer x s) (engineM C C' X key) onWire u := rfl
theorem played_eq (x : Move' F) (s : F.Home) (f) : playedO C C' N X (star C' dealer key) x (s, f) =
    (fun r => (r.1.1, r.1.2, r.2)) <$> served (code C C' N (fun _ => pure 0) key dealer x s) (copyBy C C' X (setKey C' key)) onSpare f := rfl
/-- What a step must show. -/
abbrev Goal (x : Move' F) (m : Mid F) (y : O F (x.Ans × Right F)) : Prop :=
  Paired (fun a b => a.1 = b.1 ∧ Rel C C' X key dealer a.2 b.2) (fun a => Bad C C' X key dealer a.2) (middle C C' N X ν dealer key x m) y

variable {C C' N X ν key dealer} {s s₂ : F.Home} {f f₂ : F.setting.Func} {d : F.Dg → Option (Items F)} {D : Desk F.rings} {w : Stock F.rings} {α β : Type}
theorem of_moves (h : Link C C' X key dealer s f d D w) {x : Move' F} {y : O F (x.Ans × Right F)}
    (c : Paired (fun a b => a.1 = b.1 ∧ (Moves C C' N X (star C' dealer key) (shownKey key) (s, f) (a.2.1, a.2.2.1) →
      Rel C C' X key dealer a.2 b.2 ∨ Bad C C' X key dealer a.2)) (fun _ => False) (middle C C' N X ν dealer key x (s, f, d)) y) :
    Goal C C' N X ν key dealer x (s, f, d) y :=
  (c.leaves (middle_moves dealer key x (s, f, d) h.reach)).mono (fun _ _ e => (e.1.2 e.2).imp (⟨e.1.1, ·⟩) id) fun _ e => e.1.elim
theorem lift {Rel₀ : α → β → Prop} {c : F.Code F.setting.Both (Both.Ans _) α} {c' : F.Code F.setting.Both (Both.Ans _) β} (q : c.Calls loud 0)
    (P : Paired Rel₀ (fun _ => False) c c') (f : F.setting.Func) (d) : Paired (fun a b => Rel₀ a.1 b.1 ∧ a.2 = (b.2, d)) (fun _ => False)
      (served c (engineM C C' X key) onWire (f, d)) (served c' (copyBy C C' X (setKey C' key)) onSpare f) := by
  rw [served_quiet C C' X key c q, ← id_map (served c' _ _ _)]
  exact Paired.map ((P.served _ f).mono (fun a b e => .inl ⟨e.1, by rw [e.2]; rfl⟩) fun _ e => e)
/-- Both memories end alike, the desks stay, and no key is stored. -/
def Even (s : F.Home) (D : Desk F.rings) (r r' : α × F.Home) : Prop :=
  r.1 = r'.1 ∧ r'.2 = { r.2 with desk := D } ∧ r.2.desk = s.desk ∧ ∀ j kid, r.2.stage j = .stored kid → s.stage j = .stored kid
theorem even_same (a : α) : Even s D (a, s) (a, { s with desk := D }) := ⟨rfl, rfl, rfl, fun _ _ e => e⟩
theorem even_at (a : α) {j : p.Party} {x : F.Stage} (hx : ∀ kid, x = .stored kid → s.stage j = .stored kid) {s' : F.Home} (e : s'.desk = s.desk)
    (e' : s'.stage = s.stage) : Even s D (a, s'.at j x) (a, Home.at { s' with desk := D } j x) := by
  refine ⟨rfl, rfl, e, fun i kid hi => ?_⟩
  by_cases hj : i = j
  · subst hj; exact hx kid (by simpa [Home.at] using hi)
  · simpa [Home.at, hj, e'] using hi
theorem Link.even (ok : Setup F X C C') (h : Link C C' X key dealer s f d D w) {x : Move' F} (q : (code C C' N ν key dealer x s).Calls loud 0)
    (P : Paired (Even s D) (fun _ => False) (code C C' N ν key dealer x s) (code C C' N (fun _ => pure 0) key dealer x { s with desk := D })) :
    Goal C C' N X ν key dealer x (s, f, d) ((fun o => (o.1, o.2, w)) <$> playedO C C' N X (star C' dealer key) x ({ s with desk := D }, f)) := by
  refine of_moves h ?_
  rw [middle_eq, played_eq, Functor.map_map]
  refine Paired.map ((lift q P f d).mono ?_ fun _ e => e)
  rintro ⟨⟨a, s₂⟩, _⟩ ⟨⟨b, s₂'⟩, f₂⟩ ⟨⟨e₁, e₂, e₃, e₄⟩, rfl⟩
  exact .inl ⟨e₁, fun mv => .inl ⟨D, Prod.ext e₂ rfl, h.quiet ok mv e₃ e₄⟩⟩
theorem port_quiet (z : F.setting.Both) (hz : loud (.inl (.inl (.inl z))) = false) :
    (port (call z) : F.Code F.setting.Both (Both.Ans _) _).Calls loud 0 := by
  rw [port, Common.via_call]; exact Prog.Calls.call_zero hz 0
theorem look_quiet (z : F.Table) : (look z : F.Code F.setting.Both (Both.Ans _) _).Calls loud 0 := Prog.Calls.call_zero rfl 0
theorem quiet_bind {c : F.Code F.setting.Both (Both.Ans _) α} {k : α → F.Code F.setting.Both (Both.Ans _) β} (a : c.Calls loud 0) (b : ∀ x, (k x).Calls loud 0) :
    (c >>= k).Calls loud 0 := a.bind b
theorem tags_quiet (g : p.Party → F.Table) (e : ∀ i, (g i).Val = F.Mac) (S : Finset p.Party) (k : (i : p.Party) → F.Code F.setting.Both (Both.Ans _) F.Mac)
    (hk : ∀ i, (k i).Calls loud 0) : (each p.N fun i => if i ∈ S then k i else pure 0).Calls loud 0 := by
  simpa using Prog.Calls.each (a := 0) fun i => Prog.Calls.ite (hk i) (Prog.Calls.pure _ _)
theorem list_quiet (s : F.Home) (j l o₁ o₂ y) : (s.list C j l o₁ o₂ y : F.Code F.setting.Both (Both.Ans _) _).Calls loud 0 :=
  quiet_bind (tags_quiet (fun i => .mac l j i y) (fun _ => rfl) _ _ fun _ => look_quiet _) fun _ => trivial
theorem list_even {s' : F.Home} (e : s'.desk = s.desk) (e' : s'.stage = s.stage) (j l o₁ o₂ y) : Paired (Even s D) (fun _ => False)
    (s'.list C j l o₁ o₂ y : F.Code F.setting.Both (Both.Ans _) _) (Home.list C { s' with desk := D } j l o₁ o₂ y) :=
  Paired.after _ fun _ => Paired.pure (.inl (even_at _ (fun _ h => by cases h) e e'))

variable (ok : Setup F X C C') (h : Link C C' X key dealer s f d D w)
include ok h
theorem Link.draw (j) : Goal C C' N X ν key dealer (.draw j) (s, f, d) (right C C' N X ν key dealer (star C' dealer key) (.draw j) (({ s with desk := D }, f), w)) :=
  h.even ok (port_quiet _ rfl).map (Paired.map ((Paired.refl _).mono (fun a _ e => .inl (by
    subst e; dsimp only; split_ifs; exacts [⟨rfl, rfl, rfl, fun _ _ e => e⟩, even_same _])) fun _ e => e))
theorem Link.weights (g) : Goal C C' N X ν key dealer (.weights g) (s, f, d)
    (right C C' N X ν key dealer (star C' dealer key) (.weights g) (({ s with desk := D }, f), w)) :=
  h.even ok (look_quiet _).map (Paired.map ((Paired.refl _).mono (fun _ _ e => .inl (e ▸ even_same _)) fun _ e => e))
theorem Link.matrix : Goal C C' N X ν key dealer .matrix (s, f, d) (right C C' N X ν key dealer (star C' dealer key) .matrix (({ s with desk := D }, f), w)) :=
  h.even ok trivial (Paired.pure (.inl (even_same _)))
theorem Link.engine (z) : Goal C C' N X ν key dealer (.engine z) (s, f, d)
    (right C C' N X ν key dealer (star C' dealer key) (.engine z) (({ s with desk := D }, f), w)) :=
  h.even ok (port_quiet _ rfl).map (Paired.map ((Paired.refl _).mono (fun _ _ e => .inl (e ▸ even_same _)) fun _ e => e))
theorem Link.start (j x) : Goal C C' N X ν key dealer (.start j x) (s, f, d)
    (right C C' N X ν key dealer (star C' dealer key) (.start j x) (({ s with desk := D }, f), w)) := by
  have nx (next) (e : (s.stage j).next x.1 = some next) (kid) (hk : next = .stored kid) : s.stage j = .stored kid := by
    subst hk; revert e; rcases s.stage j with _ | _ | _ | _ | _ | _ | kid' <;> rcases x.1 with _ | _ | _ | _ <;> simp +contextual [Stage.next]
  refine h.even ok ?_ ?_ <;> simp only [code, turn] <;> generalize (if dealer = true then some key else none) = dl <;> rcases e : (s.stage j).next x.1 with _ | next
  · trivial
  · dsimp only; split_ifs
    · trivial
    · exact quiet_bind (Prog.Calls.sample _ _) fun _ => quiet_bind (port_quiet _ rfl) fun _ => trivial
    · exact quiet_bind trivial fun _ => quiet_bind (port_quiet _ rfl) fun _ => trivial
  · exact Paired.pure (.inl (even_same _))
  · dsimp only
    have last (b : Option (F.Dg × ℕ)) : Even s D (b, if b.isSome then { s.at j next with runs := put (G := F.setting) s.runs j (s.salts j) (some x.1) } else s)
        (b, if b.isSome then { Home.at { s with desk := D } j next with runs := put (G := F.setting) s.runs j (s.salts j) (some x.1) } else { s with desk := D }) := by
      split_ifs
      · exact even_at (s' := { s with runs := put (G := F.setting) s.runs j (s.salts j) (some x.1) }) _ (nx next e) rfl rfl
      · exact even_same _
    split_ifs
    · exact Paired.pure (.inl (even_same _))
    all_goals exact Paired.after _ fun _ => Paired.after _ fun _ => Paired.pure (.inl (last _))

end LargeTables.Run.Sim
