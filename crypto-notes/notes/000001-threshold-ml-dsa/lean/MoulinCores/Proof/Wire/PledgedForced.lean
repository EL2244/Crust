import MoulinCores.Proof.Wire.PledgedMoves

/-! # The entries that the translator forces at a pledge -/
noncomputable section
namespace MoulinCores.Wire.Pledges
open Common Common.KeyOnly Finset Function Classical Outer Joined.Second
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {N : Counts} {key : Key} {ν : Vec 5 Short → PMF Pair}
  {W : Desk R} {V : Vault p} {y : Name → p.Party → Vec 5 Fq} {a : Name}

/-- The state after the signers `S` have entered with the noises and terms `x`. -/
def fillAt (a : Name) (S : Finset p.Party) (x : p.Party → Pair × Vec 6 Fq) (s : State (R := R)) : State (R := R) :=
  let t := s.2.1.tries a
  ({ s.1 with book := { s.1.book with entered := update s.1.book.entered a (s.1.book.entered a ∪ S) } },
    { s.2.1 with tries := update s.2.1.tries a { t with entered := t.entered ∪ S, noise := t.noise + ∑ j ∈ S, (x j).1, terms := t.terms + ∑ j ∈ S, (x j).2 } },
    update s.2.2 a fun j => if j ∈ S then s.2.2 a j + modq (x j).1.1 else s.2.2 a j)
theorem fillAt_empty (x) (s : State (R := R)) : fillAt a ∅ x s = s := by simp [fillAt]
theorem fillAt_enter {S : Finset p.Party} {j} (h : j ∈ S) (x z d) (s : State (R := R)) :
    fillAt a (S.erase j) x (enterAt a j z d s) = fillAt a S (update x j (z, d)) s := by
  have u (E : Finset p.Party) : insert j E ∪ S.erase j = E ∪ S := by rw [insert_union, ← union_insert, insert_erase h]
  have σ {M : Type} [AddCommMonoid M] (f : Pair × Vec 6 Fq → M) : ∑ l ∈ S, f (update x j (z, d) l) = f (z, d) + ∑ l ∈ S.erase j, f (x l) := by
    rw [← add_sum_erase S _ h, update_self]
    exact congrArg _ (sum_congr rfl fun l m => by rw [update_of_ne (ne_of_mem_erase m)])
  simp only [fillAt, enterAt, update_self, update_idem, u, σ Prod.fst, σ Prod.snd, add_assoc]
  congr 3; funext l
  by_cases e : l = j
  · subst e; simp [h]
  · simp [e]
/-- One forced entry. -/
abbrev force (a : Name) (j : p.Party) : Player R (Option (Vec 6 Fq)) := Prod.fst <$> call (R := Two (fun _ => Out) (Move.Reply (R := R)))
  (.inr (.call (.act a.1 (.enter a.2 j 0 0)) (fun _ => default) fun _ _ => (0, default, 0)))
theorem base_enter (j z d) : base key (enterAt a j z d (W, V, y)).2.1 a = base key V a + image key.1.2 z - d := by
  simp only [base, enterAt, update_self, image_add]; abel
theorem forced {n : ℕ} (g : Fin n → p.Party) (inj : Injective g) {S : Finset p.Party} (hS : S = (V.tries a).plan.honest \ (V.tries a).entered)
    (sub : (V.tries a).entered ⊆ (V.tries a).plan.honest) (opens : ∀ j, Opens W.book a j ↔ j ∈ S) (all : ∀ j ∈ S, ∃ i, g i = j) :
    ((each n fun i => force a (g i)).serve (hostOf (moveWith ν C C' N key)) (W, V, y)).Same
      (sample (entries (Common.image key.1.2) (noiseOf ν V a) ((List.ofFn g).filter (· ∈ S)) (base key V a)) >>= fun x =>
        pure (fun i => if g i ∈ S then some (x (g i)).2 else none, fillAt a S x (W, V, y))) := by
  induction n generalizing S W V y with
  | zero =>
    obtain rfl : S = ∅ := eq_empty_of_forall_notMem fun j m => let ⟨i, _⟩ := all j m; i.elim0
    refine .symm ((Prog.Same.sample_pure _ _).trans (.of_eq ?_))
    rw [fillAt_empty]; exact congrArg pure (Prod.ext (Subsingleton.elim ..) rfl)
  | succ n ih =>
    have ne (i : Fin n) : g i.succ ≠ g 0 := inj.ne (Fin.succ_ne_zero i)
    simp only [each_succ, serve_seq, serve_map, serve_call, serve_pure, bind_map_left, hostOf, List.ofFn_succ]
    by_cases c : g 0 ∈ S
    · have rest : (List.ofFn fun i => g i.succ).filter (· ∈ S) = (List.ofFn fun i => g i.succ).filter (· ∈ S.erase (g 0)) :=
        List.filter_congr fun j m => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 m; simp [ne i]
      have all' (j) (m : j ∈ S.erase (g 0)) : ∃ i : Fin n, g i.succ = j := by
        obtain ⟨i, rfl⟩ := all j (mem_of_mem_erase m)
        cases i using Fin.cases
        exacts [(ne_of_mem_erase m rfl).elim, ⟨_, rfl⟩]
      have last : insert (g 0) (V.tries a).entered = (V.tries a).plan.honest ↔ (List.ofFn fun i => g i.succ).filter (· ∈ S.erase (g 0)) = [] := by
        rw [List.filter_eq_nil_iff]
        refine ⟨fun e j _ m => ?_, fun e => Subset.antisymm (insert_subset (mem_sdiff.1 (hS ▸ c)).1 sub) fun j m => by_contra fun z => ?_⟩
        · rw [hS, ← e] at m; simp at m; tauto
        · have : j ∈ S.erase (g 0) := by rw [hS]; simp at z ⊢; tauto
          obtain ⟨i, rfl⟩ := all' j this
          exact e _ (List.mem_ofFn.2 ⟨i, rfl⟩) (by simpa using this)
      rw [List.filter_cons_of_pos (by simpa using c), rest, entries]
      refine ((move_entry ((opens _).2 c) 0 0 _ _ _ rfl).1.left _).trans (.symm ((Prog.Same.sample_bind _ _ _).trans ?_))
      simp only [LawfulMonad.bind_assoc, pure_bind, add_zero, last]
      refine .right _ fun z => (Prog.Same.sample_bind _ _ _).trans (.right _ fun d => (Prog.Same.sample_map _ _ _).trans (.symm ?_))
      refine ((ih (W := (enterAt a (g 0) z d (W, V, y)).1) (V := (enterAt a (g 0) z d (W, V, y)).2.1) (y := (enterAt a (g 0) z d (W, V, y)).2.2) (S := S.erase (g 0))
        (fun i => g i.succ) (inj.comp (Fin.succ_injective n)) ?_ ?_ (fun j => ?_) all').left _).trans ?_
      · simp only [enterAt, update_self, hS, sdiff_insert]
      · simp only [enterAt, update_self]; exact insert_subset (mem_sdiff.1 (hS ▸ c)).1 sub
      · rw [mem_erase, ← opens]; simp only [Opens, enterAt, update_self, mem_insert]; tauto
      · rw [base_enter, show noiseOf ν (enterAt a (g 0) z d (W, V, y)).2.1 a = noiseOf ν V a by funext j; simp only [noiseOf, enterAt, update_self]]
        simp only [LawfulMonad.bind_assoc, pure_bind]
        refine .right _ fun x => .of_eq (congrArg pure (Prod.ext (funext fun i => ?_) (fillAt_enter c ..)))
        cases i using Fin.cases
        · simp [c]
        · simp [ne]
    · rw [List.filter_cons_of_neg (by simpa using c), move_shut (mt (opens _).1 c), pure_bind]
      refine ((ih (fun i => g i.succ) (inj.comp (Fin.succ_injective n)) hS sub opens fun j m => ?_).left _).trans ?_
      · obtain ⟨i, rfl⟩ := all j m
        cases i using Fin.cases
        exacts [(c m).elim, ⟨_, rfl⟩]
      · simp only [LawfulMonad.bind_assoc, pure_bind]
        refine .right _ fun x => .of_eq (congrArg pure (Prod.ext (funext fun i => ?_) rfl))
        cases i using Fin.cases
        · simp [c]
        · simp
theorem forced_all {S : Finset p.Party} (hS : S = (V.tries a).plan.honest \ (V.tries a).entered)
    (sub : (V.tries a).entered ⊆ (V.tries a).plan.honest) (opens : ∀ j, Opens W.book a j ↔ j ∈ S) :
    ((each p.N fun j => force a j).serve (hostOf (moveWith ν C C' N key)) (W, V, y)).Same
      (sample (entries (Common.image key.1.2) (noiseOf ν V a) S.toList (base key V a)) >>= fun x =>
        pure (fun j => if j ∈ S then some (x j).2 else none, fillAt a S x (W, V, y))) := by
  rw [entries_perm (l' := (List.ofFn (id : Fin p.N → p.Party)).filter (· ∈ S)) ((List.perm_ext_iff_of_nodup (nodup_toList S)
    ((List.nodup_ofFn.2 injective_id).filter _)).2 fun j => by simp [List.mem_ofFn]) (nodup_toList S)]
  exact forced id injective_id hS sub opens fun j _ => ⟨j, rfl⟩
theorem unforced {n : ℕ} (g : Fin n → p.Party) (h : ∀ j, ¬ Opens W.book a j) :
    (each n fun i => force a (g i)).serve (hostOf (moveWith ν C C' N key)) (W, V, y) = pure (fun _ => none, W, V, y) := by
  induction n with
  | zero => rw [Subsingleton.elim (fun _ : Fin 0 => none) Fin.elim0]; rfl
  | succ n ih =>
    simp only [each_succ, serve_seq, serve_map, serve_call, serve_pure, bind_map_left, hostOf, move_shut (h _), pure_bind, ih]
    exact congrArg pure (Prod.ext (funext fun i => by cases i using Fin.cases <;> rfl) rfl)

end MoulinCores.Wire.Pledges
