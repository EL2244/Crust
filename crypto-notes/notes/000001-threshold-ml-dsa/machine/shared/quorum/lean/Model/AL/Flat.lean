import Model.AL.Legal
import Model.PA.Hist
/-! What `remark` keeps. -/
namespace E2E.AL
open MM Fields Classical Skel E2E.AD E2E.PA
variable {pl : List (Nat × Id)} {h : VH} {q : VQ} {a : VA}

theorem more_nil (n : Nat) (R : Par) : more [] n R = R := by simp [more]
theorem more_self (n : Nat) (i : Id) (R : Par) : more ((n, i) :: pl) n R = more pl n (R.addC i) := by
  unfold more Par.addC; dsimp only; congr 1; funext j
  by_cases e : j = i <;> simp [E2E.upd, e]
theorem more_ne {n m : Nat} (e : m ≠ n) (i : Id) (R : Par) : more ((m, i) :: pl) n R = more pl n R := by
  unfold more; congr 1; funext j; simp [Ne.symm e]
theorem more_C {n : Nat} {R : Par} {j : Id} : (more pl n R).C j = false ↔ R.C j = false ∧ (n, j) ∉ pl := by simp [more]
theorem more_off {n : Nat} (e : ∀ j, (n, j) ∉ pl) (R : Par) : more pl n R = R := by
  unfold more; simp [e]
theorem hon_more {n : Nat} {R : Par} {l : List Id} {j : Id} (x : j ∈ (more pl n R).hon l) : j ∈ R.hon l := by
  simp only [Par.hon, List.mem_filter, Bool.not_eq_true'] at x ⊢; exact ⟨x.1, (more_C.1 x.2).1⟩

theorem remark_other (e : ∀ R, q ≠ .new R) : remark pl ((q, a) :: h) = (q, a) :: remark pl h := by
  cases q <;> first | rfl | exact absurd rfl (e _)
theorem remark_new (R : Par) : remark pl ((.new R, a) :: h) = (.new (more pl h.pars.length R), a) :: remark pl h := rfl
theorem mem_remark (e : ∀ R, q ≠ .new R) : (q, a) ∈ remark pl h ↔ (q, a) ∈ h := by
  induction h with
  | nil => exact Iff.rfl
  | cons x h ih =>
    obtain ⟨q', a'⟩ := x
    by_cases c : ∃ R, q' = .new R
    · obtain ⟨R, rfl⟩ := c
      rw [remark_new, List.mem_cons, List.mem_cons, ih]
      exact or_congr ⟨fun z => absurd (congrArg Prod.fst z) (e _), fun z => absurd (congrArg Prod.fst z) (e _)⟩ Iff.rfl
    · rw [remark_other fun R z => c ⟨R, z⟩, List.mem_cons, List.mem_cons, ih]
theorem of_remark {x : VQ × VA} (m : x ∈ remark pl h) : (∃ R, x.1 = .new R) ∨ x ∈ h :=
  (em _).imp_right fun c => (mem_remark fun R z => c ⟨R, z⟩).1 m
theorem remark_pars : (remark pl h).pars = h.pars.zipIdx.map fun x => more pl x.2 x.1 := by
  induction h with
  | nil => rfl
  | cons x h ih =>
    obtain ⟨q', a'⟩ := x
    by_cases c : ∃ R, q' = .new R
    · obtain ⟨R, rfl⟩ := c
      rw [remark_new, pars_new, pars_new, ih, List.zipIdx_append, List.map_append]; simp
    · have c' := fun R z => c ⟨R, z⟩
      rw [remark_other c', pars_other c', pars_other c', ih]
theorem remark_par (n : Nat) : (remark pl h).pars[n]? = (h.pars[n]?).map (more pl n) := by
  rw [remark_pars, List.getElem?_map, List.getElem?_zipIdx]; cases h.pars[n]? <;> simp
theorem remark_len : (remark pl h).pars.length = h.pars.length := by rw [remark_pars]; simp
theorem remark_passed {n i cs} : (remark pl h).Passed n i cs ↔ h.Passed n i cs :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => mem_remark nofun
theorem remark_joined {n i s} : (remark pl h).Joined n i s ↔ h.Joined n i s :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => mem_remark nofun
theorem remark_stored {n i p k d} : (remark pl h).Stored n i p k d ↔ h.Stored n i p k d := exists_congr fun _ => mem_remark nofun
theorem remark_formed {n i w v} : (remark pl h).Formed n i w v ↔ h.Formed n i w v := mem_remark nofun
theorem remark_parent {n m k d} : (remark pl h).Parent n m k d ↔ h.Parent n m k d :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => and_congr remark_joined remark_stored
theorem remark_root {n m} : (remark pl h).Root n m ↔ h.Root n m := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · induction x with
    | self b c =>
      rw [remark_par] at b
      obtain ⟨R, e, rfl⟩ := Option.map_eq_some_iff.1 b
      exact .self e c
    | step b _ ih => exact .step (remark_parent.1 b) ih
  · induction x with
    | self b c => exact .self (R := more pl _ _) (by rw [remark_par, b]; rfl) c
    | step b _ ih => exact .step (remark_parent.2 b) ih
theorem remark_filterMap {β : Type} (f : VQ × VA → Option β) (e : ∀ R a, f (.new R, a) = none) :
    (remark pl h).filterMap f = h.filterMap f := by
  induction h with
  | nil => rfl
  | cons x h ih =>
    obtain ⟨q', a'⟩ := x
    by_cases c : ∃ R, q' = .new R
    · obtain ⟨R, rfl⟩ := c
      rw [remark_new, List.filterMap_cons, List.filterMap_cons, e, e, ih]
    · rw [remark_other fun R z => c ⟨R, z⟩, List.filterMap_cons, List.filterMap_cons, ih]
theorem remark_tbl : (remark pl h).tbl = h.tbl := remark_filterMap _ fun _ _ => rfl
theorem remark_firsts (k : Kind) : (remark pl h).firsts k = h.firsts k := by
  have e : sel (remark pl h).pars k = sel h.pars k := funext fun x => by
    unfold sel; split
    · rename_i n _ _ _ _ _
      rw [remark_par]; cases h.pars[n]? <;> rfl
    · rfl
  rw [firsts_eq, firsts_eq, e, List.filterMap_reverse, List.filterMap_reverse, remark_filterMap _ fun _ _ => rfl]
theorem remark_blocks : (remark pl h).blocks = h.blocks := by
  unfold VH.blocks; rw [remark_firsts]
  congr 2; funext n; rw [remark_par]; cases h.pars[n]? <;> rfl
theorem remark_gen {cap : Caps} (g : Gen h cap) : Gen (remark pl h) cap :=
  ⟨fun x m => (of_remark m).elim (fun ⟨_, e⟩ => e ▸ id) (g.1 x), by rw [remark_blocks]; exact g.2.1,
    by rw [remark_firsts]; exact g.2.2⟩

variable {g : VHA}
theorem sizes_new (R N) : sizesOf ((.q (.new R) N, .a a) :: g) = sizesOf g ++ [N] := by simp [sizesOf, List.filterMap_append]
theorem sizes_other (e : ∀ R, q ≠ .new R) (N b) : sizesOf ((.q q N, b) :: g) = sizesOf g := by
  cases q <;> first | exact absurd rfl (e _) | simp [sizesOf, List.filterMap_append]
theorem sizes_corruption (ps b) : sizesOf ((.corruption pl ps, b) :: g) = sizesOf g := by simp [sizesOf, List.filterMap_append]
theorem sizes_len (g : VHA) : (sizesOf g).length = (flat g).pars.length := by
  induction g with
  | nil => rfl
  | cons x g ih =>
    obtain ⟨y | ⟨pl, ps⟩, b⟩ := x
    · rename_i N
      cases b with
      | opened => simpa [sizesOf, List.filterMap_append, flat] using ih
      | a b =>
        by_cases c : ∃ R, y = .new R
        · obtain ⟨R, rfl⟩ := c
          rw [sizes_new, flat, pars_new, List.length_append, List.length_append, ih]; rfl
        · have c' := fun R z => c ⟨R, z⟩
          rw [sizes_other c', flat, pars_other c', ih]
    · rw [sizes_corruption, flat, remark_len, ih]
theorem Here.cons {n i} (x : Here h n i) : Here ((q, a) :: h) n i := let ⟨R, b, c⟩ := x; ⟨R, prefix_get pars_prefix b, c⟩

end E2E.AL
