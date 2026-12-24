import LargeTables.Proof.Wire.Moves.DeadTabs

/-! # At a dead position the total of the last sender is hidden by the stream of its body -/
noncomputable section
namespace LargeTables.Wire.Moves.Dead
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal coupled_seq coupled_maps coupled_binds coupled_right coupled_unif)
open MoulinCores.Wire.Locks (Reads)
open LargeTables.Wire.Rare (Still toCells still_each still_op still_macs)
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {B : Rec R} {U : Set (KeyAt p)} {T T' : Cells R} {M M' : Mem R}
  {j : p.Party} {J : Job R} {chals : List Chal}

/-- All honest signers have sent under a label of step 3. -/
def Full (C : Finset p.Party) (B : Rec R) (l : Label p) : Prop := ∃ v, l = .release v ∧ v.list.signers \ C ⊆ B.who l
def Rel (C : Finset p.Party) (B : Rec R) (U : Set (KeyAt p)) (M M' : Mem R) (T T' : Cells R) : Prop :=
  Tabs B U T T' ∧ M.set = M'.set ∧ ∀ l, ¬ Full C B l → M.sent l = M'.sent l

/-- The reads before the total. -/
def pre (C : Finset p.Party) (B : Rec R) (j : p.Party) (l : Label p) : Ops R (Blinds R × l.Msg R) :=
  if B.Last C l l.signers j then do pure (← blindsO l, ← allKeys C l) else pure (0, 0)
theorem pad_eq (l : Label p) : padSend C C' j l J chals B M = pre C B j l >>= fun x => rest C C' j l J chals B M (J.total C x.1 l x.2) := by
  unfold padSend pre rest; split_ifs <;> simp only [bind_assoc, pure_bind]
theorem dead_eq (l : Label p) : deadSend C C' j l J chals B M =
    pre C B j l >>= fun x => veiled C B j J chals l (J.total C x.1 l x.2) >>= rest C C' j l J chals B M := by
  unfold deadSend pre; split_ifs <;> simp only [bind_assoc, pure_bind]
theorem no_table (z : Table R) : NoBody (.table z) := fun _ _ _ => nofun
theorem still_keys (S : Finset p.Party) (u : Use) (v : View p) (i : ℕ) : Still NoBody (keysO (R := R) C S u v i) :=
  still_each fun _ => by split_ifs; exacts [still_op (no_table _), trivial]
theorem still_pre (l : Label p) : Still NoBody (pre C B j l) := by
  have b : Still NoBody (blindsO (R := R) l) := by
    cases l with
    | number v | release v => exact still_each fun _ => by split_ifs; exacts [still_op fun _ _ _ => nofun, trivial]
    | _ => trivial
  have k : Still NoBody (allKeys (R := R) C l) := by
    cases l with
    | number v => exact still_keys ..
    | release v => exact still_each fun _ => (still_keys ..).bind fun _ => (still_keys ..).bind fun _ => trivial
    | _ => trivial
  unfold pre; split_ifs
  · exact b.bind fun _ => k.bind fun _ => trivial
  · trivial
theorem still_shut (l : Label p) : Still NoBody (shutO C C' j J chals l) := by
  cases l with
  | number v =>
    refine Still.bind (q := coversO v) (still_each fun _ => by split_ifs; exacts [still_op fun _ _ _ => nofun, trivial]) fun _ => ?_
    exact (still_macs fun _ => no_table _).bind fun _ => (still_op fun _ _ _ => nofun).bind fun _ => trivial
  | release v => exact still_each fun _ => by split_ifs; exacts [Still.map _ (still_op fun _ _ _ => nofun), trivial]
  | _ => trivial

theorem keep_rel {l : Label p} (a : B.Allows C (.send j l J chals)) (h : M.set = M'.set ∧ ∀ l, ¬ Full C B l → M.sent l = M'.sent l) {m m' z z'}
    (nf : ¬ Full C B l) (e : ¬ Full C (B.sent C j l J chals) l → m = m') :
    (M.keep j l m z).set = (M'.keep j l m' z').set ∧ ∀ l', ¬ Full C (B.sent C j l J chals) l' → (M.keep j l m z).sent l' = (M'.keep j l m' z').sent l' := by
  refine ⟨h.1, fun l' n => ?_⟩
  by_cases c : l' = l
  · subst c; simp only [Mem.keep, update_self, h.2 _ nf, e n]
  · simp only [Mem.keep, update_of_ne c]
    exact h.2 l' fun ⟨v, x, y⟩ => n ⟨v, x, fun k hk => (later_sent a).1 _ _ (y hk)⟩

/-- The part after the total, under a label with no body. -/
theorem rest_plain {l : Label p} (hl : ∀ v, l ≠ .release v) (a : B.Allows C (.send j l J chals)) (h : Rel C B U M M' T T') (t : l.Msg R) :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Rel C (B.sent C j l J chals) (U ∪ shownKeys C B j J chals l) r.1.2 r'.1.2 r.2 r'.2) 1 0
      (law ((rest C C' j l J chals B M t).via toCells) T) (law ((rest C C' j l J chals B M' t).via toCells) T') := by
  have nf : ¬ Full C B l := fun ⟨v, e, _⟩ => hl v e
  have e (u) : completed C B M j l J t u = completed C B M' j l J t u := by simp only [completed, h.2.2 l nf]
  have b : bodiesO (R := R) j l = pure 0 := by cases l <;> first | rfl | exact absurd rfl (hl _)
  simp only [rest, via_bind, via_sample, law, lawWith_sample_seq, b, via_pure, pure_bind, e]
  refine coupled_binds _ fun u _ => ?_
  rw [lawWith_seq, lawWith_seq]
  refine coupled_seq (h.1.plain (still_shut l).reads) ?_
  rintro ⟨z, K⟩ ⟨_, K'⟩ ⟨rfl, k⟩
  exact Coupled.pure ⟨rfl, k.mono (later_sent a) Set.subset_union_left, keep_rel a h.2 nf fun _ => rfl⟩

/-- The position is released by the last message, and its sums do not show. -/
def Dies (C : Finset p.Party) (B : Rec R) (J : Job R) (chals : List Chal) (j : p.Party) (v : View p) (i : Fin 16) : Prop :=
  Released v i ∧ B.Last C (.release v) v.list.signers j ∧ ¬ B.Live J chals v i
theorem dies (F : Fine (R := R) C C') (g : Good C B U) {v} (a : B.Allows C (.send j (.release v) J chals)) {i} (d : Dies C B J chals j v i) :
    p.chain ∧ ∃ k < i.val, J.Passes v k := by
  obtain ⟨o, n⟩ := g.complete F a d.2.1
  have ps : ∃ k < i.val, J.Passes v k := by
    by_contra c
    exact d.2.2 ⟨o, n, fun k hk x => c ⟨k, hk, x⟩⟩
  refine ⟨?_, ps⟩
  obtain ⟨k, hk, -⟩ := ps
  have l₁ := (g.of_release a).2.2.2.1
  have l₂ : v.sent ≤ v.list.positions.length := a.2.2.2.2.2.2.1
  have l₃ := d.1.2
  by_contra c
  rw [Profile.most, if_neg c] at l₁
  omega
abbrev Body (R : Rings p) := (Terms R × Terms R) × Vec 5 Fq
/-- The streams of the bodies of one message, where those at dead positions move by d. -/
theorem bodies_shift (F : Fine (R := R) C C') (g : Good C B U) {v} (a : B.Allows C (.send j (.release v) J chals)) (h : Tabs B U T T')
    (d : Fin 16 → Terms R × Terms R) :
    Coupled (fun r r' => (∀ i, r'.1 i = r.1 i + if Dies C B J chals j v i then (d i, 0) else 0) ∧
        Tabs (B.sent C j (.release v) J chals) (U ∪ shownKeys C B j J chals (.release v)) r.2 r'.2) 1 0
      (law (each 16 fun i => if p.chain ∧ Released v i then (cell (.spot (.body v i j)) : OnCells R (Body R)) else pure 0) T)
      (law (each 16 fun i => if p.chain ∧ Released v i then (cell (.spot (.body v i j)) : OnCells R (Body R)) else pure 0) T') := by
  have alive (i : Fin 16) : ¬ Gone B (.spot (.body v i j)) := fun ⟨_, _, _, _, e, m, _⟩ => by cases e; exact a.2.1 m
  have mine : j ∈ (B.sent C j (.release v) J chals).who (.release v) := Rare.mem_who.2 (.inr ⟨rfl, rfl⟩)
  refine (each_shift (ν := Cell.law) (fun i : Fin 16 => (.spot (.body v i j) : Cell R)) (fun i k e => by cases e; rfl) (Dies C B J chals j v)
    (fun i => if Dies C B J chals j v i then (d i, 0) else 0) _ (fun i K K' e => ?_) T T' fun i => ?_).mono ?_ le_rfl le_rfl
  · by_cases x : Dies C B J chals j v i
    · rw [if_pos x] at e
      rw [if_pos x, if_pos (show p.chain = true ∧ Released v i from ⟨(dies F g a x).1, x.1⟩), cell, lawWith_call, lawWith_call, ro_none _ e.1, ro_none _ e.2]
      refine Coupled.map ((coupled_unif (Equiv.addRight ((d i, 0) : Body R))).mono ?_ le_rfl le_rfl)
      rintro y _ rfl
      exact ⟨rfl, fun c n => ⟨update_of_ne n .., update_of_ne n ..⟩, fun n => (n x).elim⟩
    · rw [if_neg x] at e
      rw [if_neg x]
      split_ifs
      · refine (Thin.same_on (A := (· = .spot (.body v i j))) (q := (cell (.spot (.body v i j)) : OnCells R (Body R))) ⟨rfl, fun _ => trivial⟩
          (by rintro _ rfl; exact e)).mono ?_ le_rfl le_rfl
        rintro r r' ⟨⟨e₁, e₂, e₃⟩, m⟩
        exact ⟨by rw [add_zero, e₁], fun c n => ⟨e₃ c n, left_alone (A := (· = Cell.spot (.body v i j)))
          (q := (cell (.spot (.body v i j)) : OnCells R (Body R))) ⟨rfl, fun _ => trivial⟩ r' m c n⟩, fun _ => e₂ _ rfl⟩
      · exact Coupled.pure ⟨(add_zero _).symm, fun _ _ => ⟨rfl, rfl⟩, fun _ => e⟩
  · have e := h.off _ (alive i)
    split_ifs with x
    · have : T' (.spot (.body v i j)) = none := by
        by_contra c
        obtain ⟨k, hk, ps⟩ := (dies F g a x).2
        rcases h.drawn _ c v i j rfl with m | m
        · exact a.2.1 m
        · exact g.dead (g.of_release a).2.1 ps j (m _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)))
      exact ⟨e.trans this, this⟩
    · exact e
  · rintro r r' ⟨e₁, e₂, e₃⟩
    refine ⟨e₁, fun c n => ?_, fun c n => ?_⟩
    · by_cases x : ∃ i, c = .spot (.body v i j)
      · obtain ⟨i, rfl⟩ := x
        exact e₃ i fun y => n ⟨v, i, j, J, rfl, mine, (later_sent a).2 _ _ (g.of_release a).2.1, (dies F g a y).2⟩
      · have := e₂ c fun i y => x ⟨i, y⟩
        rw [this.1, this.2]; exact h.off c fun y => n (y.mono (later_sent a))
    · by_cases x : ∃ i, c = .spot (.body v i j)
      · obtain ⟨i, rfl⟩ := x
        intro _ _ _ e; cases e; exact .inl mine
      · exact (h.drawn c ((e₂ c fun i y => x ⟨i, y⟩).2 ▸ n)).mono (later_sent a) Set.subset_union_left

/-- The message with its bodies. -/
def dressed (j : p.Party) (v : View p) (m : (Label.release v).Msg R) (z : (Label.release v).Shut R) (b : Fin 16 → Body R) :
    (Label.release v).Msg R × (Label.release v).Shut R := (m, z) + (Label.gather j (.release v) fun _ i => (b i).1, fun i => (b i).2)
theorem dressed_eq {v : View p} (e : M.sent (.release v) = M'.sent (.release v)) (t u u₀ : Fin 16 → Terms R × Terms R) (z) {b b' : Fin 16 → Body R}
    (h : ∀ i, b' i = b i + if Dies C B J chals j v i then (t i - u i, 0) else 0) :
    dressed j v (completed C B M j (.release v) J t u₀) z b =
      dressed j v (completed C B M' j (.release v) J (fun i => if B.Shows C J chals j v i.val then t i else u i) u₀) z b' := by
  have key (i : Fin 16) (r : Released v i) (X : Fin 16 → Terms R × Terms R) :
      (if B.Last C (.release v) v.list.signers j then t - X else u₀ : Fin 16 → Terms R × Terms R) i + (b i).1 =
      (if B.Last C (.release v) v.list.signers j then (fun i => if B.Shows C J chals j v i.val then t i else u i) - X else u₀ :
        Fin 16 → Terms R × Terms R) i + (b' i).1 := by
    rw [h i]
    by_cases l : B.Last C (.release v) v.list.signers j
    · by_cases s : B.Live J chals v i
      · rw [if_pos l, if_pos l, if_neg fun d : Dies C B J chals j v i => d.2.2 s, add_zero, Pi.sub_apply, Pi.sub_apply, if_pos ⟨r, l, s⟩]
      · rw [if_pos l, if_pos l, if_pos ⟨r, l, s⟩, Pi.sub_apply, Pi.sub_apply, if_neg fun x : B.Shows C J chals j v i => s x.2.2]
        show t i - X i + (b i).1 = u i - X i + ((b i).1 + (t i - u i))
        abel
    · rw [if_neg l, if_neg l, if_neg fun d : Dies C B J chals j v i => l d.2.1, add_zero]
  refine Prod.ext (funext fun i => Prod.ext (funext fun l => ?_) (funext fun l => ?_)) (funext fun i => ?_)
  · simp only [dressed, completed, Label.gather, ← e, sub_sub, Prod.fst_add, Pi.add_apply]
    by_cases x : Released v i ∧ l ∈ v.list.signers
    · simp only [if_pos x]; exact congrFun (congrArg Prod.fst (key i x.1 _)) l
    · simp only [if_neg x]
  · simp only [dressed, completed, Label.gather, ← e, sub_sub, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    by_cases x : Released v i ∧ l ∈ v.list.signers ∧ p.chain = true
    · simp only [if_pos x]; exact congrFun (congrArg Prod.snd (key i x.1 _)) l
    · simp only [if_neg x]
  · show z i + (b i).2 = z i + (b' i).2
    rw [h i]; split_ifs <;> simp

theorem rest_release (F : Fine (R := R) C C') (g : Good C B U) {v} (a : B.Allows C (.send j (.release v) J chals)) (h : Rel C B U M M' T T')
    (t : (Label.release v).Msg R) :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Rel C (B.sent C j (.release v) J chals) (U ∪ shownKeys C B j J chals (.release v)) r.1.2 r'.1.2 r.2 r'.2) 1 0
      (law ((rest C C' j (.release v) J chals B M t).via toCells) T)
      (law ((veiled C B j J chals (.release v) t >>= rest C C' j (.release v) J chals B M').via toCells) T') := by
  have nf : ¬ Full C B (.release v) := fun ⟨_, e, x⟩ => by cases e; exact a.2.1 (x (g.of_release a).1)
  simp only [veiled, rest, bodiesO, bind_map_left, via_bind, via_sample, law, lawWith_sample_seq, via_pure, via_each, via_ite, op, via_call, toCells]
  refine coupled_right _ fun u _ => coupled_binds _ fun u₀ _ => ?_
  rw [lawWith_seq, lawWith_seq]
  refine coupled_seq (h.1.plain (still_shut (.release v)).reads) ?_
  rintro ⟨z, K⟩ ⟨_, K'⟩ ⟨rfl, k⟩
  rw [lawWith_seq, lawWith_seq]
  refine coupled_seq (bodies_shift F g a k fun i => t i - u i) ?_
  rintro ⟨b, L⟩ ⟨b', L'⟩ ⟨e, k'⟩
  refine Coupled.pure ⟨dressed_eq (h.2.2 _ nf) t u u₀ z e, k', keep_rel a h.2 nf fun n => ?_⟩
  have l : ¬ B.Last C (.release v) v.list.signers j := fun l => n ⟨v, rfl, fun x hx => Rare.mem_who.2 <| by
    by_cases c : x = j
    · exact .inr ⟨rfl, c⟩
    · exact .inl (l (mem_erase.2 ⟨c, hx⟩))⟩
  simp only [completed, Label.gather, if_neg l]

theorem steps (F : Fine (R := R) C C') : Steps C C' (padSend C C') (deadSend C C') (Rel (R := R) C) where
  start := ⟨⟨fun _ _ => rfl, fun _ n => (n rfl).elim⟩, rfl, fun _ _ => rfl⟩
  agree h c x := h.1.off c fun ⟨_, _, _, _, e, _⟩ => by subst e; exact x
  probes X h a b _ _ := by
    refine ⟨⟨fun c n => ?_, fun c n => ?_⟩, h.2⟩
    · by_cases x : Probed c
      · exact a c x
      · rw [(b c x).1, (b c x).2]; exact h.1.off c n
    · by_cases x : Probed c
      · rintro _ _ _ rfl; exact x.elim
      · exact h.1.drawn c ((b c x).2 ▸ n)
  hash z g h := by
    unfold hashC
    rw [h.2.1]
    rcases Mem.set _ z with _ | y
    · exact (h.1.reads (reads_hash (C' := C') g z)).mono (fun _ _ e => ⟨e.1, e.2, h.2⟩) le_rfl le_rfl
    · exact Coupled.pure ⟨rfl, h⟩
  send j l J chals g a _ h := by
    rw [sendC, sendC, pad_eq, dead_eq, via_bind, via_bind, law, law, lawWith_seq, lawWith_seq]
    refine coupled_seq (h.1.plain (still_pre l).reads) ?_
    rintro ⟨x, K⟩ ⟨_, K'⟩ ⟨rfl, k⟩
    cases l with
    | release v => exact rest_release F g a ⟨k, h.2⟩ _
    | _ => exact rest_plain (by simp) a ⟨k, h.2⟩ _

theorem stepDead : StepDead := fun _ _ _ _ F => (steps F).le F

end LargeTables.Wire.Moves.Dead
