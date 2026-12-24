import Sylvanite.Proof.Math.Uc.QIdealDefs
/-! The two ideal worlds are the programs on triples. -/
open ENNReal
namespace Sylvanite.Final.Uc.Wrap
open Model
open Sylvanite.Comp hiding pure
variable {Q O Leak : Type} {R : Q → Type} [Fintype O] [Nonempty O] {S : Scheme Q R Leak} {K : Kit S O}
  {M : Model Q R} {Q' : Type} {R' : Q' → Type} [DecidableEq Q'] [∀ q, Fintype (R' q)]
  [∀ q, Nonempty (R' q)] {X : Final.Simulator M (rom Q' R') Leak} {lim : ℕ∞} {α β : Type}
  {Z : Env M (fun _ => False) Leak α}

/-- The table with its values written as strings. -/
def written (f : O → Bytes) (T : Log Triple fun _ => O) : Table := T.map fun e => ⟨e.1, f e.2⟩

omit [Fintype O] [Nonempty O] in
theorem get_written (f : O → Bytes) (T : Log Triple fun _ => O) (p) :
    (written f T).get p = (T.get p).map f := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    obtain ⟨q, y⟩ := e
    by_cases h : p = q
    · subst h; simp [written]
    · simp only [written, List.map_cons]
      rw [Log.get_cons_ne h, Log.get_cons_ne h]; exact ih

theorem run_down (ho : S.out = (PMF.uniformOfFintype O).map K.bytes) (c : FnProg (rom Q' R') β)
    (L : Log Q' R') (T : Log Triple fun _ => O) :
    ((c.sim (down K) L).run (ro (unif _)) T).map (fun o => o.1.1) =
      (c.run (S.lazyFn (rom Q' R')) (L, written K.bytes T)).map Prod.fst := by
  refine Eq.trans ?_ (congrArg (PMF.map Prod.fst) (run_map_state' (h := compose (down K) (ro (unif _)))
    (h' := S.lazyFn (rom Q' R')) (fun s => (s.1, written K.bytes s.2)) ?_ c (L, T)))
  · rw [run_sim, PMF.map_comp, PMF.map_comp]; rfl
  rintro ((e | q) | p) ⟨L, T⟩
  · exact e.elim
  · simp [compose, down, prodH, rom, PMF.map_comp, Function.comp_def]
  · simp only [compose, down, prodH, run_map, run_ask, PMF.map_comp, Function.comp_def]
    cases h : T.get p with
    | some y =>
      rw [ro_of_some _ h, ro_of_some _ ((get_written _ T p).trans (by rw [h]; rfl)), PMF.pure_map,
        PMF.pure_map]
    | none =>
      rw [ro_of_none _ h, ro_of_none _ ((get_written _ T p).trans (by rw [h]; rfl)), ho]
      simp only [PMF.map_comp, Function.comp_def]; rfl

theorem runP_eq : (fun o => (o.1, o.2.1.Bad)) <$> runP K X lim Z =
    (fun o => o.1.1) <$> (S.idealO X (wrapper K lim Z)).sim (down K) [] := by
  have e1 := sim_map_state (h := fun q (s : Outer S × PSt X) =>
      (fun o => (o.1.1, o.1.2, o.2)) <$> (wrapH (outer K lim) q s.1).sim (stepP K X) s.2)
    (h' := zP K X lim) (fun s => (s.1, s.2.1))
    (fun q s => by simp only [zP, Functor.map_map]) Z ({}, (({}, X.init, {}), [], False), False)
  have e2 := sim_map_state (h := fun q (s : (Book × X.σ × Final.Fn) × Log Q' R') =>
      (fun o => (o.1.1, o.1.2, o.2)) <$> (S.idealStepO X q s.1).sim (down K) s.2)
    (h' := stepP K X) (fun s => (s.1, s.2.1))
    (fun q s => by simp only [stepP, Functor.map_map]) (wrapper K lim Z) (({}, X.init, {}), [], False)
  rw [Scheme.idealO, sim_sim, e2, wrapper, wrap_eq, sim_map, sim_sim, e1]
  simp only [Functor.map_map, runP]
  rfl

theorem ideal_runP (ho : S.out = (PMF.uniformOfFintype O).map K.bytes) :
    S.ideal X (wrapper K lim Z) =
      (out (unif _) (runP K X lim Z) []).map fun o => (o.1, o.2.1.Bad) := by
  have h1 := congrArg (fun c => out (unif _) c []) (runP_eq (K := K) (X := X) (lim := lim) (Z := Z))
  have h2 := congrArg (PMF.map Prod.fst) (run_down ho (S.idealO X (wrapper K lim Z)) [] [])
  simp only [out, run_map, PMF.map_comp, Function.comp_def] at h1 h2 ⊢
  rw [h1, h2, Scheme.ideal_eq]
  exact PMF.pure_bind ..

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {v : Bool}

omit [Fintype O] [Nonempty O] in
theorem Twice.cons {u : List Point} (h : Twice u) (n) : Twice (n :: u) :=
  let ⟨a, ha, b, hb, e⟩ := h; ⟨a, .tail _ ha, b, .tail _ hb, e⟩

/-- The tables agree on what was read. -/
structure Agree (s : (Log Q R × List Point) × Log Triple fun _ => O)
    (L : Log (Q ⊕ Point) (SumR R fun _ => O)) : Prop where
  hash : ∀ q, L.get (.inl q) = s.1.1.get q
  old : ∀ n ∈ s.1.2, L.get (.inr n) = s.2.get (back n)
  new : ∀ n ∉ s.1.2, L.get (.inr n) = none
  src : ∀ p, s.2.get p ≠ none → ∃ n ∈ s.1.2, back n = p

theorem up_lift [∀ q : Q ⊕ Point, Fintype (SumR R (fun _ => O) q)]
    [∀ q : Q ⊕ Point, Nonempty (SumR R (fun _ => O) q)] (c : (Wr K).M.Prog β)
    (g : ∀ x : (Wr K).M.E ⊕ (Q ⊕ Point), Log (Q ⊕ Point) (SumR R fun _ => O) →
      PMF (SumR (Wr K).M.RE (SumR R fun _ => O) x × Log (Q ⊕ Point) (SumR R fun _ => O)))
    (hg : ∀ q L, g (.inr q) L = ro (unif _) q L) :
    Lift (fun o o' => Twice o.2.1.2 ∨ o.1 = o'.1) 0
      (c.run (compose (up K) (ro (unif _))) (([], []), [])) (c.run g []) := by
  have u1 : ∀ q, unif (SumR R fun _ : Point => O) (.inl q) = unif R q := fun q => by
    unfold unif; congr 1; exact Subsingleton.elim _ _
  have u2 : ∀ n, unif (SumR R fun _ : Point => O) (.inr n) = PMF.uniformOfFintype O := fun q => by
    unfold unif; congr 1; exact Subsingleton.elim _ _
  have e1 : ∀ q s, compose (up K) (ro (unif fun _ : Triple => O)) (.inr (.inl q)) s =
      (ro (unif R) q s.1.1).map fun o => (o.1, (o.2, s.1.2), s.2) := fun q s => by
    simp [compose, up, PMF.map_comp, Function.comp_def]
  have e2 : ∀ n s, compose (up K) (ro (unif fun _ : Triple => O)) (.inr (.inr n)) s =
      (ro (unif fun _ => O) (back n) s.2).map fun o => (o.1, (s.1.1, n :: s.1.2), o.2) := fun q s => by
    simp [compose, up, PMF.map_comp, Function.comp_def]
  refine (run_until_bad Agree (fun s => Twice s.1.2) (fun _ => False) ?_ (by simp) ?_ c
    ⟨fun _ => rfl, by simp, fun _ _ => rfl, by simp⟩).mono ?_ le_rfl
  · rintro (e | q | n) s h o ho
    · exact e.elim
    all_goals first | rw [e1] at ho | rw [e2] at ho
    all_goals obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exacts [h, h.cons n]
  · rintro (e | q | n) s L h - -
    · exact e.elim
    · rw [e1, hg]
      cases a : s.1.1.get q with
      | some r =>
        rw [ro_of_some _ a, ro_of_some _ ((h.hash q).trans a), PMF.pure_map]
        exact .pure (.inr (.inr ⟨rfl, h⟩))
      | none =>
        rw [ro_of_none _ a, ro_of_none _ ((h.hash q).trans a), u1, PMF.map_comp]
        refine .of_map _ _ _ fun r _ => .inr (.inr ⟨rfl, fun q' => ?_, fun n hn => ?_, fun n hn => ?_, h.src⟩)
        · by_cases b : q' = q
          · subst b; simp
          · dsimp only [Function.comp]
            rw [Log.get_cons_ne (by simpa using b), Log.get_cons_ne b]; exact h.hash q'
        · exact (Log.get_cons_ne (by simp) _ _).trans (h.old n hn)
        · exact (Log.get_cons_ne (by simp) _ _).trans (h.new n hn)
    · by_cases tw : Twice (n :: s.1.2)
      · refine .of_forall fun o ho _ _ => .inl ?_
        rw [e2] at ho
        obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
        exact tw
      have inj : ∀ m ∈ s.1.2, back m = back n → m = n := fun m hm e =>
        by_contra fun ne => tw ⟨m, .tail _ hm, n, .head _, ne, e⟩
      have eq : L.get (.inr n) = s.2.get (back n) := by
        by_cases hn : n ∈ s.1.2
        · exact h.old n hn
        · rw [h.new n hn]
          by_contra ne
          obtain ⟨m, hm, e⟩ := h.src _ (Ne.symm ne)
          exact hn (inj m hm e ▸ hm)
      rw [e2, hg]
      cases a : s.2.get (back n) with
      | some r =>
        rw [ro_of_some _ a, ro_of_some _ (eq.trans a), PMF.pure_map]
        refine .pure (.inr (.inr ⟨rfl, h.hash, fun m hm => ?_, fun m hm => h.new m fun x => hm (.tail _ x),
          fun p hp => ?_⟩))
        · rcases List.mem_cons.1 hm with rfl | hm
          exacts [eq, h.old m hm]
        · obtain ⟨m, hm, e⟩ := h.src p hp
          exact ⟨m, .tail _ hm, e⟩
      | none =>
        rw [ro_of_none _ a, ro_of_none _ (eq.trans a), u2, PMF.map_comp]
        refine .of_map _ _ _ fun r _ => .inr (.inr ⟨rfl, fun q => ?_, fun m hm => ?_, fun m hm => ?_,
          fun p hp => ?_⟩)
        · exact (Log.get_cons_ne (by simp) _ _).trans (h.hash q)
        · by_cases b : m = n
          · subst b; simp
          · have hm' := (List.mem_cons.1 hm).resolve_left b
            dsimp only [Function.comp]
            rw [Log.get_cons_ne (by simpa using b), Log.get_cons_ne fun e => b (inj m hm' e)]
            exact h.old m hm'
        · have b : m ≠ n := fun e => hm (e ▸ .head _)
          exact (Log.get_cons_ne (by simpa using b) _ _).trans (h.new m fun x => hm (.tail _ x))
        · by_cases b : p = back n
          · exact ⟨n, .head _, b.symm⟩
          · obtain ⟨m, hm, e⟩ := h.src p (by rwa [← Log.get_cons_ne b r s.2])
            exact ⟨m, .tail _ hm, e⟩
  · rintro a b (h | h | h)
    exacts [.inl h, h.elim, .inr h.1]

theorem runU_ideal (E : α → Prop) :
    Pr (out (unif _) (runU K X lim v Z) []) (fun o => E o.1 ∧ ¬ Twice o.2.2.2) ≤
      Pr (ideal S (lifted (W := Wr K) K X) v lim Z) E := by
  let c := Z.sim (idealH K X lim v) (({}, (X.init, []), {}), {})
  have e1 : ideal S (lifted (W := Wr K) K X) v lim Z = (c.run (Wr K).M.step []).map fun o => o.1.1 := by
    rw [ideal, run_map', run_def]
    refine (congrArg _ (PMF.pure_bind ..)).trans ((PMF.map_comp ..).trans ?_)
    congr 3
    funext q s; cases q <;> rfl
  have e2 : out (unif _) (runU K X lim v Z) [] =
      (c.run (compose (up K) (ro (unif _))) (([], []), [])).map fun o => (o.1.1, o.1.2, o.2.1) := by
    rw [run_compose, sim_sim]
    simp only [out, run_map, PMF.map_comp, Function.comp_def]
    rfl
  rw [e1, e2]
  refine (Privacy.Pr_map ..).le.trans (le_trans ?_ (Privacy.Pr_map ..).ge)
  have := @up_lift _ _ _ _ _ _ S K _ _ _ _ (_) (_) c (Wr K).M.step fun _ _ => rfl
  exact (this.pr_le fun a b h ha => (h.resolve_left ha.2) ▸ ha.1).trans (add_zero _).le

end Sylvanite.Final.Uc.Wrap
