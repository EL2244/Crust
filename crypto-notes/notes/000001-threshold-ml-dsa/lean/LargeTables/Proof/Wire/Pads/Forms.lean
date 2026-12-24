import LargeTables.Proof.Wire.Pads.Total

/-! # The two boards as code on cells -/
noncomputable section
namespace LargeTables.Wire.Pads
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Blur Chal)
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party) {α β : Type}

theorem flat_bind (q : Ops R α) (f : α → Ops R β) : flat C C' (q >>= f) = flat C C' q >>= fun a => flat C C' (f a) := via_bind ..
theorem flat_map (q : Ops R α) (f : α → β) : flat C C' (f <$> q) = f <$> flat C C' q := via_map ..
theorem flat_pure (a : α) : flat C C' (pure a : Ops R α) = pure a := rfl
theorem flat_sample (l : PMF α) : flat C C' (sample l : Ops R α) = sample l := rfl
theorem flat_each {n : ℕ} (f : Fin n → Ops R α) : flat C C' (each n f) = each n fun i => flat C C' (f i) := via_each ..
theorem flat_ite (c : Prop) [Decidable c] (q q' : Ops R α) : flat C C' (if c then q else q') = if c then flat C C' q else flat C C' q' := via_ite ..
theorem flat_op (x : Op R) : flat C C' (op x) = onFirst C C' x := via_call ..
theorem first_cell (c : Cell R) : onFirst C C' (.cell c) = call c := by simp [onFirst, first, cell]
theorem first_own (y : Spot p) : onFirst (R := R) C C' (.own y) = onTables y.read := by simp [onFirst, first]
theorem first_hash (z : Hash R) : onFirst C C' (.hash z) = call (R := V R) (.table (.hash z)) := by simp [onFirst, first, cell]
theorem first_opens (U) : onFirst (R := R) C C' (.opens U) = pure () := rfl
theorem first_probe (ok) (q : Probe R) : onFirst C C' (.probe ok q) = q.check C C' := by simp [onFirst, first]
theorem flat_key (u v i l) : flat C C' (α := R.K) (op (.cell (.table (.key u v i l)))) = call (R := V R) (.table (.key u v i l)) := rfl
theorem flat_blind (a) : flat C C' (α := Fin p.T → R.K) (op (.cell (.blind a))) = call (R := V R) (.blind a) := rfl
theorem flat_cover (a) : flat C C' (α := LinearMap.ker R.long.tr) (op (.cell (.cover a))) = call (R := V R) (.cover a) := rfl
theorem flat_pads (l : Label p) : flat C C' (α := Sym2 p.Party → l.Msg R) (op (.cell (.table (.pads l)))) = call (R := V R) (.table (.pads l)) := rfl
theorem flat_wrap (v j) : flat C C' (α := Numbers R × Terms R) (op (.own (.wrap v j))) = onTables (Spot.wrap v j).read := (flat_op ..).trans (first_own ..)
theorem flat_lock (v i j) : flat C C' (R := R) (α := Vec 5 Fq) (op (.own (.lock v i j))) = onTables (Spot.lock v i j).read := (flat_op ..).trans (first_own ..)
theorem flat_body (v i j) : flat C C' (α := (Terms R × Terms R) × Vec 5 Fq) (op (.own (.body v i j))) = onTables (Spot.body v i j).read :=
  (flat_op ..).trans (first_own ..)
theorem flat_probe (ok) (q : Probe R) : flat C C' (α := Prop) (op (.probe ok q)) = q.check C C' := (flat_op ..).trans (first_probe ..)
theorem flat_hash (z : Hash R) : flat C C' (α := z.Val) (op (.hash z)) = call (R := V R) (.table (.hash z)) := (flat_op ..).trans (first_hash ..)
theorem flat_opens (U) : flat C C' (R := R) (α := Unit) (op (.opens U)) = pure () := rfl
theorem flat_ops (q : Plain R α) : flat C C' (ops q) = onTables q := by
  rw [flat, ops, onTables, via_via]
  congr 1
  funext z
  rcases z with z | z
  · exact z.elim
  · cases z <;> exact (via_call ..).trans (by first | exact first_hash .. | exact first_cell ..)

/-! ## Code that reads no pad -/
/-- The call is not for pads. -/
def NoPad : Empty ⊕ Table R → Prop | .inr (.pads _) => False | _ => True
theorem avoids_tables {q : Plain R α} (h : Avoids NoPad q) : Avoids Other (onTables q) :=
  h.via fun | .inr z, e => Avoids.call fun l k => by cases k; exact e
theorem avoids_look {z : Table R} (h : NoPad (.inr z)) : Avoids NoPad (look z : Plain R _) := Avoids.call h
theorem avoids_macs (v j y) : Avoids NoPad (macs C v j y : Plain R _) := Avoids.each fun _ => .ite (avoids_look (by trivial)) (.pure _)
theorem avoids_read (y : Spot p) : Avoids NoPad (y.read : Plain R _) := by
  cases y <;> simp only [Spot.read, chain, bind_assoc, pure_bind]
  · exact (avoids_look (by trivial)).bind fun _ => avoids_look (by trivial)
  · exact (avoids_look (by trivial)).bind fun _ => avoids_look (by trivial)
  · refine (avoids_look (by trivial)).bind fun _ => Avoids.bind (Avoids.mapM fun _ => ?_) fun _ => ?_ <;> exact ⟨trivial, fun _ => trivial⟩
theorem avoids_cell {c : Cell R} (h : Other c) : Avoids Other (call c : OnCells R _) := Avoids.call h
theorem avoids_covers (v : View p) : Avoids Other (flat C C' (coversO (R := R) v)) := by
  simp only [coversO, coversWith, flat_each, flat_ite, flat_key, flat_blind, flat_cover, flat_pure]
  exact .each fun _ => .ite (avoids_cell (by simp [Other])) (.pure _)
theorem avoids_check (q : Probe R) : Avoids Other (q.check C C') := by
  cases q with
  | key c k => exact (avoids_cell (by simp [Other])).map _
  | keeper g v π J chals =>
    refine Avoids.bind (.each fun _ => .ite (avoids_cell (by simp [Other])) (.pure _)) fun _ => avoids_tables ?_
    unfold Proof.holds
    refine Avoids.bind (Avoids.each fun _ => .ite ?_ (.pure _)) fun _ => .pure _
    exact ⟨trivial, fun _ => trivial⟩
/-- Blinds and keys under a label. -/
def secrets (l : Label p) : OnCells R (Blinds R × l.Msg R) := do let b ← flat C C' (blindsO l); let k ← flat C C' (allKeys C l); pure (b, k)
/-- Shut points and the streams of bodies. -/
def rest (j : p.Party) (J : Job R) (chals : List Chal) (l : Label p) : OnCells R (l.Shut R × l.Msg R × l.Shut R) := do
  let z ← flat C C' (shutO C C' j J chals l); let b ← flat C C' (bodiesO j l); pure (z, b)
theorem flat_keys (S u v i) : flat C C' (keysO (R := R) C S u v i) =
    each p.N fun l => if l ∈ S \ C then call (R := V R) (.table (.key u v i l)) else pure 0 := by
  simp only [keysO, flat_each, flat_ite, flat_key, flat_blind, flat_cover, flat_pure]
theorem secrets_shape (P : ∀ {α : Type}, OnCells R α → Prop) (pure' : ∀ {α : Type} (a : α), P (pure a))
    (bind' : ∀ {α β : Type} {q : OnCells R α} {f : α → OnCells R β}, P q → (∀ a, P (f a)) → P (q >>= f))
    (each' : ∀ {α : Type} {n : ℕ} {f : Fin n → OnCells R α}, (∀ i, P (f i)) → P (each n f)) (call' : ∀ c, Other c → P (call c)) (l : Label p) :
    P (flat C C' (blindsO l)) ∧ P (flat C C' (allKeys C l)) := by
  have keys (S u v i) : P (flat C C' (keysO (R := R) C S u v i)) := by
    rw [flat_keys]; exact each' fun _ => by split_ifs; exacts [call' _ (by simp [Other]), pure' _]
  cases l with
  | commit | list => exact ⟨pure' _, pure' _⟩
  | number v =>
    refine ⟨?_, keys ..⟩
    simp only [blindsO, flat_each, flat_ite, flat_key, flat_blind, flat_cover, flat_pure]
    exact each' fun _ => by split_ifs; exacts [call' _ (by simp [Other]), pure' _]
  | release v =>
    simp only [blindsO, allKeys, flat_each, flat_ite, flat_key, flat_blind, flat_cover, flat_pure, flat_bind]
    exact ⟨each' fun _ => by split_ifs; exacts [call' _ (by simp [Other]), pure' _], each' fun _ => bind' (keys ..) fun _ => bind' (keys ..) fun _ => pure' _⟩
theorem avoids_secrets (l : Label p) : Avoids Other (secrets (R := R) C C' l) :=
  have h := secrets_shape C C' (Avoids Other) Avoids.pure Avoids.bind Avoids.each (fun _ => avoids_cell) l
  h.1.bind fun _ => h.2.bind fun _ => .pure _
theorem noDraw_secrets (l : Label p) : NoDraw (secrets (R := R) C C' l) :=
  have h := secrets_shape C C' NoDraw noDraw_pure noDraw_bind noDraw_each (fun c _ => noDraw_call c) l
  noDraw_bind h.1 fun _ => noDraw_bind h.2 fun _ => trivial
theorem avoids_rest (j J chals) (l : Label p) : Avoids Other (rest (R := R) C C' j J chals l) := by
  have o (y : Spot p) : Avoids Other (onTables (y.read : Plain R _)) := avoids_tables (avoids_read y)
  cases l with
  | commit | list => exact .pure _
  | number v =>
    simp only [rest, shutO, bodiesO, flat_bind, flat_ops, flat_wrap, flat_lock, flat_body, flat_pure]
    exact ((avoids_covers C C' v).bind fun _ => (avoids_tables (avoids_macs C ..)).bind fun _ => (o _).bind fun _ => .pure _).bind fun _ => .pure _
  | release v =>
    simp only [rest, shutO, bodiesO, flat_map, flat_each, flat_ite, flat_wrap, flat_lock, flat_body, flat_pure]
    refine Avoids.bind (.each fun i => .ite ((o (.lock v i j)).map _) (.pure _)) fun _ => Avoids.bind (Avoids.map _ (.each fun i => ?_)) fun _ => .pure _
    exact .ite (o (.body v i j)) (.pure _)

/-! ## Keys among the secrets -/
variable {C C'}
theorem reads_keys {T : Tab (V R)} {S u v i k} (h : Reads T (flat C C' (keysO (R := R) C S u v i)) k) (l : p.Party) :
    (l ∈ S \ C → T (.table (.key u v i l)) = some (k l)) ∧ (l ∉ S \ C → k l = 0) := by
  rw [flat_keys, reads_each] at h
  have := h l
  refine ⟨fun m => ?_, fun m => ?_⟩
  · rw [if_pos m] at this; exact reads_call.1 this
  · rw [if_neg m] at this; exact this.symm
theorem reads_all {T : Tab (V R)} {l : Label p} {s} (h : Reads T (secrets (R := R) C C' l) s) : Reads T (flat C C' (allKeys C l)) s.2 := by
  simp only [secrets, reads_bind, reads_pure] at h
  obtain ⟨b, -, k, hk, rfl⟩ := h
  exact hk
theorem reads_release {T : Tab (V R)} {v : View p} {k : Fin 16 → Terms R × Terms R} (h : Reads T (flat C C' (allKeys C (.release v))) k) (i : Fin 16) :
    Reads T (flat C C' (keysO (R := R) C v.list.signers .lock v i)) (k i).1 ∧ Reads T (flat C C' (keysO (R := R) C v.list.signers .next v i)) (k i).2 := by
  simp only [allKeys, flat_each, flat_bind, flat_pure, reads_each, reads_bind, reads_pure] at h
  obtain ⟨a, x, b, y, e⟩ := h i
  rw [← e]; exact ⟨x, y⟩
theorem keyed_of_reads {T : Tab (V R)} {l : Label p} {s} (h : Reads T (secrets (R := R) C C' l) s) : Keyed C l s.2 := by
  replace h := reads_all h
  cases l with
  | commit | list => trivial
  | number v => exact fun l => (reads_keys h l).2
  | release v => exact fun i l m => ⟨(reads_keys (reads_release h i).1 l).2 m, (reads_keys (reads_release h i).2 l).2 m⟩
theorem reads_own {T : Tab (V R)} {l : Label p} {k} {j : p.Party} (hj : j ∉ C) (sg : Signs j l) (h : Reads T (flat C C' (allKeys C l)) k) :
    Reads T (onTables (keyed j l : Plain R _)) (own j l k) := by
  cases l with
  | commit | list => rfl
  | number v =>
    simp only [keyed, onTables, look, via_map, via_call, reads_map]
    exact ⟨_, reads_call.2 ((reads_keys h j).1 (mem_sdiff.2 ⟨sg, hj⟩)), rfl⟩
  | release v =>
    simp only [keyed, onTables, look, via_each, via_bind, via_call, via_pure, reads_each, reads_bind, reads_pure]
    exact fun i => ⟨_, reads_call.2 ((reads_keys (reads_release h i).1 j).1 (mem_sdiff.2 ⟨sg, hj⟩)), _,
      reads_call.2 ((reads_keys (reads_release h i).2 j).1 (mem_sdiff.2 ⟨sg, hj⟩)), rfl⟩

/-- A post other than a message runs one piece of code with no pad beside both boards. -/
theorem other_post (f f' : Sender R) (x : Post R) (hx : ∀ j l J c, x ≠ .send j l J c) (B : Rec R) (M M' : Mem R) (e : M.set = M'.set) :
    ∃ (q : OnCells R x.Reply) (after : x.Reply → Rec R), Avoids Other q ∧ (∀ r, ∃ X, after r = { B with cleared := X }) ∧
      flat C C' (board C f (probed C C' False) False x (B, M)) = (fun r => (r, after r, M)) <$> q ∧
      flat C C' (board C f' (probed C C' False) False x (B, M')) = (fun r => (r, after r, M')) <$> q := by
  by_cases ok : B.Allows C x
  swap
  · exact ⟨pure x.refuse, fun _ => B, .pure _, fun _ => ⟨_, rfl⟩, by unfold board; rw [if_neg ok]; rfl, by unfold board; rw [if_neg ok]; rfl⟩
  rcases x with z | ⟨j, l, J, c⟩ | ⟨j, v, π⟩ | ⟨j, v, i, k⟩
  · refine ⟨flat C C' ((M.set z).elim (op (.hash z)) pure), fun _ => B, ?_, fun _ => ⟨_, rfl⟩, by simp only [board, if_pos ok, flat_map],
      by simp only [board, if_pos ok, flat_map, e]⟩
    rcases M.set z with _ | y
    · rw [Option.elim_none, flat_hash]; exact avoids_cell (by simp [Other])
    · exact .pure _
  · exact (hx _ _ _ _ rfl).elim
  · refine ⟨flat C C' (probed C C' False j v π B M), B.after C (.test j v π), ?_, fun _ => ⟨_, rfl⟩, by simp only [board, if_pos ok, flat_map],
      by simp only [board, if_pos ok, flat_map]; rfl⟩
    unfold probed
    rcases B.jobs (.number (numbered v)) with _ | y
    · exact .pure _
    · simp only [Option.elim_some, flat_bind, flat_ite, flat_map, flat_probe, flat_pure]
      exact .ite (((avoids_covers C C' v).map _).bind fun _ => (avoids_check C C' _).map _) ((Avoids.pure _).bind fun _ => (avoids_check C C' _).map _)
  · refine ⟨(fun r : Prop => r ∧ (False → (v.list, i.val) ∈ B.passed)) <$> (Probe.key ⟨.lock, v, i, j⟩ k).check C C', fun _ => B,
      (avoids_check C C' _).map _, fun _ => ⟨_, rfl⟩, ?_, ?_⟩ <;> simp only [board, if_pos ok, flat_map, flat_probe, Functor.map_map]

end LargeTables.Wire.Pads
