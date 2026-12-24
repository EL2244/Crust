import LargeTables.Proof.Join.Bad.Defs
import LargeTables.Proof.Join.Runs.Natural

/-! # The turns of the middle game with no dealer, written out -/
noncomputable section
namespace LargeTables.Run.Over.Bad
open Common Common.KeyOnly Common.Prog Finset Function Classical SeedEngine LargeTables.Setting Frame
open MoulinTables (Shares KeyTest)
variable {p : Profile} {F : Frame p} (C C' : Finset p.Party) (N : ℕ) (X : F.Rules) (ν : Shares → PMF Pair) (key : KeyOnly.Key)

section Served
variable {σ α β : Type} (e : (z : F.setting.Both) → σ → O F (Both.Ans _ z × σ)) (w : (z : Wire.Table F.rings) → O F z.Val) (s : σ)
theorem served_pure (a : α) : served (pure a) e w s = pure (a, s) := rfl
theorem served_bind (c : F.Code F.setting.Both (Both.Ans _) α) (f : α → F.Code F.setting.Both (Both.Ans _) β) :
    served (c >>= f) e w s = served c e w s >>= fun r => served (f r.1) e w r.2 := serve_seq ..
theorem served_map (c : F.Code F.setting.Both (Both.Ans _) α) (f : α → β) : served (f <$> c) e w s = (fun r => (f r.1, r.2)) <$> served c e w s := serve_map ..
theorem served_sample (l : PMF α) : served (sample l) e w s = (·, s) <$> sample l := rfl
theorem served_call (z : F.setting.Both) : served (port (call z)) e w s = e z s := by simp only [served, port, via_call, serve_call]
theorem served_look (z : F.Table) : served (look z) e w s = (·, s) <$> onKeys z := by simp only [served, look, serve_call]
theorem served_ite (c : Prop) [Decidable c] (x y : F.Code F.setting.Both (Both.Ans _) α) :
    served (if c then x else y) e w s = if c then served x e w s else served y e w s := by split_ifs <;> rfl
theorem served_each {n : ℕ} (x : Fin n → F.Code F.setting.Both (Both.Ans _) α) (y : Fin n → O F α) (h : ∀ i, served (x i) e w s = (·, s) <$> y i) :
    served (each n x) e w s = (·, s) <$> each n y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each_succ, served_bind, h, bind_map_left, ih _ _ fun i => h i.succ, served_pure, map_bind, map_pure]
end Served

/-- The MACs that j reads from the others, on their points y. -/
def tagsO (l : F.Label) (j : p.Party) (y : p.Party → F.Entries) : O F (p.Party → F.Mac) :=
  each p.N fun i => if i ∈ Cᶜ.erase j then onKeys (.mac l i j (y i)) else pure 0
/-- Holder j sends a list. -/
def sendO (s : F.Home) (j : p.Party) (l : F.Label) (o₁ o₂ : F.setting.Outs) (y : F.Entries) : O F (Option F.Sent × F.Home) :=
  (fun m => (some (y, m), s.at j (.listed l o₁ o₂ y))) <$> each p.N fun i => if i ∈ Cᶜ.erase j then onKeys (.mac l j i y) else pure 0
/-- What follows a test that holds. -/
def passO (s : F.Home) (j : p.Party) (l : F.Label) (o₁ o₂ : F.setting.Outs) (v : F.σ → F.Entries) : O F (Option F.Sent × F.Home) :=
  if l.number = 1 then pure (none, s.at j (if ∃ i, (opened v).number i = 2 ^ 64 - 1 then .stopped else .opened (nextLabel l v) o₁ (opened v)))
  else if l.number = 2 then (if Passes v (opened (l.shown.headD v)) then sendO C { s with seeded := True } j (nextLabel l v) o₁ o₂ (thirdList o₁)
    else pure (none, s.at j .stopped))
  else if l.number = 3 then sendO C s j (nextLabel l v) o₁ o₂ (fourthList o₂ key.1.2 j)
  else pure (none, storedAt s j l.first ((seedOf (l.shown.getLastD v), key.1.2), imageOf v) (keyOf o₁ o₂))
/-- A move on the desk. -/
def moveO (W : Wire.Desk F.rings) (x : Wire.Move F.rings) : O F (x.Reply × Wire.Desk F.rings) :=
  (W.move C N Wire.hashed ν x).via fun | .inl z => onHash z | .inr z => onWire z

variable {σ : Type} (e : (z : F.setting.Both) → σ → O F (Both.Ans _ z × σ)) (t : σ)
theorem served_list (w) (s : F.Home) (j l o₁ o₂ y) : served (s.list C j l o₁ o₂ y) e w t = (·, t) <$> sendO C s j l o₁ o₂ y := by
  rw [Home.list, served_bind, served_each e w t _ (fun i => if i ∈ Cᶜ.erase j then onKeys (.mac l j i y) else pure 0)
    fun i => by rw [served_ite, served_look]; split_ifs <;> rfl]
  simp only [bind_map_left, served_pure, sendO, Functor.map_map]
  exact bind_pure_comp ..
theorem served_move (W : Wire.Desk F.rings) (x) : served (W.move C N hashed ν x) e onWire t = (·, t) <$> moveO C N ν W x := by
  have := Wire.via_move (R := F.rings) (X := Bytes) (Y := fun _ => Out) (X' := (F.setting.Both ⊕ Bytes) ⊕ F.Table) (Y' := Two (Two (Both.Ans _) fun _ => Out) Table.Val)
    (fun | .inl z => hashed z | .inr z => Wire.look z) (fun _ => rfl) W C N Wire.hashed ν x
  simp only [Wire.hashed, via_call] at this
  rw [← this, served, serve_via, moveO, ← serve_still]
  congr 1; funext z u
  rcases z with z | z
  · simp only [Frame.hashed, serve_call]
  · simp only [Wire.look, serve_call]

variable (s : Mid F)
abbrev mid := middle C C' N X ν false key
theorem mid_key : mid C C' N X ν key .key s = pure (none, s) := rfl
theorem mid_share (y r) : mid C C' N X ν key (.share y r) s = pure ((), s) := rfl
theorem mid_matrix : mid C C' N X ν key .matrix s = pure (if s.1.seeded then some key.1.2 else none, s) := rfl
theorem mid_weights (g) : mid C C' N X ν key (.weights g) s = (·, s) <$> onKeys (.weights g) := by
  simp only [mid, middle, turn, served_map, Functor.map_map]
  erw [served_look]; exact Functor.map_map ..
theorem mid_engine (z) : mid C C' N X ν key (.engine z) s = (fun r => (r.1, s.1, r.2)) <$> engineM C C' X key (.inr z) s.2 := by
  simp only [mid, middle, turn, served_map, runPorts, Functor.map_map]
  erw [served_call]
theorem mid_draw (j) : mid C C' N X ν key (.draw j) s = (fun r => (r.1, if r.1.isSome then { s.1 with salts := update s.1.salts j (s.1.salts j + 1) } else s.1, r.2)) <$>
    engineM C C' X key (.inl (.draw j)) s.2 := by
  simp only [mid, middle, turn, served_map, runPorts, Functor.map_map]
  erw [served_call]
theorem mid_start (j x) : mid C C' N X ν key (.start j x) s = match (s.1.stage j).next x.1 with
    | some next => (if x.1 = .first then sample masks else pure 0) >>= fun a =>
      (fun r => (r.1, if r.1.isSome then { s.1.at j next with runs := put (G := F.setting) s.1.runs j (s.1.salts j) (some x.1) } else s.1, r.2)) <$>
        engineM C C' X key (.inl (.start j (.inl x) a)) s.2
    | none => pure (none, s) := by
  simp only [mid, middle, turn]
  cases (s.1.stage j).next x.1 with
  | none => rfl
  | some next =>
    simp only [Bool.false_eq_true, if_false, Option.isSome_none, false_and, runPorts]
    by_cases h : x.1 = .first
    · simp only [if_pos h, served_bind, served_sample, bind_map_left, served_pure, map_bind, map_pure]
      refine bind_congr fun a => ?_
      erw [served_call]; exact bind_pure_comp ..
    · simp only [if_neg h, served_bind, served_pure, pure_bind, map_bind, map_pure]
      erw [served_call]
      exact bind_pure_comp ..
theorem mid_plus (κ l i) : mid C C' N X ν key (.move (.late (.plus κ l i))) s =
    (fun r => (r.1, { s.1 with desk := { s.1.desk with shifts := r.2 } }, s.2)) <$> sample (MoulinTables.lookUp s.1.desk.shifts (κ, l, i)) := by
  simp only [mid, middle, turn, served_map, served_sample, Functor.map_map]
theorem mid_move (x) (h : ∀ κ l i, x ≠ .late (.plus κ l i)) :
    mid C C' N X ν key (.move x) s = (fun r => (r.1, { s.1 with desk := r.2 }, s.2)) <$> moveO C N ν s.1.desk x := by
  rcases x with _ | _ | _ | _ | x
  case late => cases x <;> first | exact absurd rfl (h _ _ _) | (simp only [mid, middle, turn, served_map, Functor.map_map]; erw [served_move]; exact Functor.map_map ..)
  all_goals (simp only [mid, middle, turn, served_map, Functor.map_map]; erw [served_move]; exact Functor.map_map ..)
theorem mid_take (j sum y) : mid C C' N X ν key (.take j sum y) s = match s.1.stage j with
    | .listed l o₁ o₂ own => tagsO C l j (fun i => Entries.at y (.inl i)) >>= fun tags =>
      (fun r => (r.1, r.2, s.2)) <$> if Entries.at y (.inl j) ≠ own ∨ sum ≠ ∑ i, tags i then pure (none, s.1.at j .stopped)
        else passO C key s.1 j l o₁ o₂ fun a => Entries.at y (.inr a)
    | _ => pure (none, s) := by
  simp only [mid, middle, turn]
  cases s.1.stage j with
  | listed l o₁ o₂ own =>
    simp only [served_bind]
    rw [served_each _ _ _ _ (fun i => if i ∈ Cᶜ.erase j then onKeys (.mac l i j (Entries.at y (.inl i))) else pure 0)
      fun i => by rw [served_ite]; erw [served_look]; split_ifs <;> rfl]
    simp only [bind_map_left, map_bind, tagsO]
    refine bind_congr fun tags => ?_
    simp only [served_ite, passO, served_list, served_pure]
    split_ifs <;> first | rfl | exact Functor.map_map ..
  | _ => rfl
theorem mid_collect (j n) : mid C C' N X ν key (.collect j n) s = (s.1.runs j n).elim (pure (none, s)) fun o =>
    engineM C C' X key (.inl (.result j n)) s.2 >>= fun a => (fun r => (r.1, r.2, a.2)) <$> match a.1, o, s.1.stage j with
      | some r, .first, .joined => sendO C s.1 j { number := 1, first := r.1 } r.2 (fun _ _ => none) (firstList r.2)
      | some r, .second .., .second l o₁ => onKeys (.weights r.1) >>= fun c => sendO C s.1 j { l with number := 2, second := some r.1 } o₁ r.2 (secondList o₁ r.2 c)
      | some r, _, .stored _ => pure (none, collected C N s.1 j n o r.1 r.2)
      | _, _, _ => pure (none, s.1) := by
  simp only [mid, middle, turn]
  cases s.1.runs j n with
  | none => rfl
  | some o =>
    simp only [Option.elim, served_bind, runPorts, map_bind]
    erw [served_call]
    refine bind_congr fun a => ?_
    obtain ⟨_ | r, u⟩ := a
    · rfl
    · cases o <;> cases s.1.stage j <;> first | rfl | (simp only [served_list]; exact Functor.map_map ..) | skip
      simp only [served_bind, served_list]
      erw [served_look]
      simp only [bind_map_left, map_bind, Functor.map_map]

end LargeTables.Run.Over.Bad
