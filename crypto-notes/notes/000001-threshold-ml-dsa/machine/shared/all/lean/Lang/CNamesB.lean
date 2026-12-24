import Lang.CNamesA
/-! The same for statements. -/
namespace Threshold.Lang.C
variable {h : Head} {ts : List Table} {qs : List Proc}

theorem toS_all : ∀ (s : Stmt) (sc : List Nat), inS h s = true → (∀ e ∈ s.exprs, ∀ T ∈ e.tables, T ∈ ts) → (∀ q ∈ s.direct, q ∈ qs) →
    All h ts qs (toS h sc s).1.ids := by
  have two : ∀ {y z : Slice} (s : Bool), inY h y = true → inY h z = true → (∀ e ∈ [y.off, y.len, z.off, z.len], ∀ T ∈ e.tables, T ∈ ts) →
      All h ts qs ((span h s y).ids ++ (span h s z).ids) := fun s a b t =>
    (span_all a fun T k => (List.mem_append.1 k).elim (t _ (by simp) T) (t _ (by simp) T)).app
      (span_all b fun T k => (List.mem_append.1 k).elim (t _ (by simp) T) (t _ (by simp) T))
  intro s
  induction s with
  | skip | stop => exact fun _ _ _ _ => All.nil
  | seq a b iha ihb =>
    intro sc k t d; simp only [inS, Bool.and_eq_true] at k
    exact (iha sc k.1 (fun e m => t e (List.mem_append_left _ m)) fun q m => d q (List.mem_append_left _ m)).app
      (ihb _ k.2 (fun e m => t e (List.mem_append_right _ m)) fun q m => d q (List.mem_append_right _ m))
  | set x e =>
    intro sc k t _; simp only [inS, Bool.and_eq_true] at k
    exact All.cons (.var (Nat.blt_eq.mp k.1)) (update_all k.2 (t e List.mem_cons_self))
  | reveal x e =>
    intro sc k t _; simp only [inS, Bool.and_eq_true] at k
    exact All.cons (.var (Nat.blt_eq.mp k.1)) (toC_all _ _ k.2 (t e List.mem_cons_self))
  | put a i e =>
    intro sc k t _; simp only [inS, Bool.and_eq_true] at k
    exact All.cons (.arr (Nat.blt_eq.mp k.1.1)) ((toC_all _ _ k.1.2 (t i (by simp [Stmt.exprs]))).app (update_all k.2 (t e (by simp [Stmt.exprs]))))
  | ite c a b iha ihb =>
    intro sc k t d; simp only [inS, Bool.and_eq_true] at k
    exact ((toC_all _ _ k.1.1 (t c List.mem_cons_self)).app
      (iha sc k.1.2 (fun e m => t e (List.mem_cons_of_mem _ (List.mem_append_left _ m))) fun q m => d q (List.mem_append_left _ m))).app
      (ihb sc k.2 (fun e m => t e (List.mem_cons_of_mem _ (List.mem_append_right _ m))) fun q m => d q (List.mem_append_right _ m))
  | «for» i lo hi b ih =>
    intro sc k t d; simp only [inS, Bool.and_eq_true] at k
    have hi' := Nat.blt_eq.mp k.1.1.1
    refine All.cons (.var hi') (((All.app ?_ (toC_all _ _ k.1.1.2 (t lo (by simp [Stmt.exprs])))).app
      (toC_all _ _ k.1.2 (t hi (by simp [Stmt.exprs])))).app (ih _ k.2 (fun e m => t e (by simp [Stmt.exprs, m])) d))
    split
    · exact All.nil
    · exact All.cons (.last hi') All.nil
  | call g body res x args arrs _ =>
    intro sc k t d; simp only [inS, Bool.and_eq_true, List.all_eq_true] at k
    have c : ∀ dst : Option Obj, All h ts qs (dst.toList.map (·.id)) → All h ts qs (S.call (sig g body) (toS g (List.range g.nargs) body).1
        (result g res) dst ((args.zip g.vars).map fun (e, v) => into h v.w e) ((arrs.zip g.params).map fun (y, p) => arg h y p)).ids := by
      intro dst hd
      refine All.cons (.fn (q := ⟨g, body, res⟩) (d _ List.mem_cons_self)) ((hd.app ?_).app ?_)
      · rw [idsOf_eq, List.flatMap_map]
        exact All.flat fun ⟨e, v⟩ m => into_all (k.1.2 e (List.of_mem_zip m).1) (t e (List.mem_append_left _ (List.of_mem_zip m).1))
      · rw [List.flatMap_map]
        refine All.flat fun ⟨y, p⟩ m => arg_all (k.2 y (List.of_mem_zip m).1) fun T k => ?_
        have := fun e (he : e ∈ [y.off, y.len]) => t e (List.mem_append_right _ (List.mem_flatMap.2 ⟨y, (List.of_mem_zip m).1, he⟩)) T
        exact (List.mem_append.1 k).elim (this _ (by simp)) (this _ (by simp))
    cases x with
    | none => exact c none All.nil
    | some x =>
      have hx : Src h ts qs (obj h sc x).id := .var (Nat.blt_eq.mp k.1.1)
      simp only [toS]
      split
      · exact (c none All.nil).app (All.cons hx All.nil)
      · exact c _ (All.cons hx All.nil)
  | xof d y ys =>
    intro sc k t _; simp only [inS, Bool.and_eq_true, List.all_eq_true] at k
    have one : ∀ z ∈ y :: ys, inY h z = true → All h ts qs (span h true z).ids := fun z m i => span_all i fun T k =>
      have := fun e (he : e ∈ [z.off, z.len]) => t e (List.mem_flatMap.2 ⟨z, m, he⟩) T
      (List.mem_append.1 k).elim (this _ (by simp)) (this _ (by simp))
    refine (one y List.mem_cons_self k.1).app ?_
    rw [List.flatMap_map]
    exact All.flat fun z m => one z (List.mem_cons_of_mem _ m) (k.2 z m)
  | reveals y z | reply y z => intro sc k t _; simp only [inS, Bool.and_eq_true] at k; exact two true k.1 k.2 t
  | commit y z b =>
    intro sc k t _; simp only [inS, Bool.and_eq_true] at k
    refine All.app ?_ ((span_all (s := true) k.1.2 nofun).app (span_all (s := true) k.2 nofun))
    split
    · exact All.nil
    · exact two true k.1.1.1 k.1.1.2 t

end Threshold.Lang.C
