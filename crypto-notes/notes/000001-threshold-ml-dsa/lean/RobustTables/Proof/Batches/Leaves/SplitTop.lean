import RobustTables.Proof.Batches.Leaves.SplitBase

/-! # Leaves set late: from single moves to the whole game -/
noncomputable section
namespace RobustTables.Batch.Leaves
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinCores.Wire.Locks (Reads)
open RobustTools (Extra)
open Firm
open scoped ENNReal

section Engine
variable {G : SeedEngine.Setting} [G.Chosen] {E : Extra G} {Q : Type} {A : Q → Type}
/-- A program over the parties of batches, as a run under one host from the first state. -/
theorem run_first (k : (c : Q) → E.Mem × E.Held → Prog (G.Hash ⊕ E.Hash) (Two (Setting.Hash.Ans G) fun _ => G.Dg) (A c × E.Mem × E.Held)) (q : Prog Q A Prop) :
    ((unif (G.Table × E.Marks)).bind fun t => (E.beside G.oracle).law <| Prod.fst <$> q.serve k
      (.start, ⟨t, none, 0, fun _ => none, fun _ _ => none, fun _ _ => none, fun _ _ _ _ => none⟩)) True =
    mean (first E) fun w => mean (lawWith (under (E.beside G.oracle).answer k) q w) fun r => ind r.1 := by
  rw [← mean_ind_true, first, mean_bind, mean_bind]
  refine congrArg _ (funext fun t => ?_)
  rw [Env.mean_law, mean_map]
  refine congrArg _ (funext fun u => ?_)
  rw [mean_lawWith_map, mean_lawWith_serve]
end Engine

variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {Q α : Type} {A : Q → Type}
  (ν : Shares → PMF Pair) (H : (c : Q) → World E → PMF (A c × World E))
/-- The point of a leaf among the oracles of the game. -/
abbrev leafAt (a : Name) (j : p.Party) (t : Salt) (m : Sent) : Inner Y := .inl (.inr (.inl (.leaf a j t m)))
theorem leaf_or (z : Inner Y) : NoLeaf z ∨ ∃ a j t m, z = leafAt a j t m := by
  rcases z with (z | z | z) | z
  · exact .inl trivial
  · cases z <;> first | exact .inl trivial | exact .inr ⟨_, _, _, _, rfl⟩
  all_goals exact .inl trivial
/-- One table holds the leaves of `T'` and all other values of `T₀`. -/
def Merged (T : Tab (Inner.Val (Y := Y))) (T' : Points p) (T₀ : Tab (Inner.Val (Y := Y))) : Prop :=
  (∀ z, NoLeaf z → T z = T₀ z) ∧ ∀ a j t m, T (leafAt a j t m) = T' ((j, a), t, m)
theorem Merged.other {T T₀ : Tab (Inner.Val (Y := Y))} {T' : Points p} (h : Merged T T' T₀) {z : Inner Y} (n : NoLeaf z) (v : z.Val) :
    Merged (update T z (some v)) T' (update T₀ z (some v)) := by
  refine ⟨fun y hy => ?_, fun a j t m => ?_⟩
  · by_cases e : y = z
    · subst e; rw [update_self, update_self]
    · rw [update_of_ne e, update_of_ne e, h.1 y hy]
  · rw [update_of_ne (by rintro rfl; exact n), h.2]
theorem Merged.leaf {i : DecidableEq ((p.Party × Name) × Salt × Sent)} {i' : DecidableEq (Inner Y)} {T T₀ : Tab (Inner.Val (Y := Y))} {T' : Points p} (h : Merged T T' T₀) (a j t m) (v : Dig) :
    Merged (update T (leafAt a j t m) (some v)) (update T' ((j, a), t, m) (some v)) T₀ := by
  refine ⟨fun y hy => ?_, fun a' j' t' m' => ?_⟩
  · rw [update_of_ne (by rintro rfl; exact hy), h.1 y hy]
  · by_cases e : ((j', a'), t', m') = ((j, a), t, m)
    · cases e; rw [update_self, update_self]
    · rw [update_of_ne e, update_of_ne (fun c => e (by cases c; rfl)), h.2]
/-- The oracles of the game may stand below the batches, with the leaves in a table apart. -/
theorem absorbed (c : Code Y Q A α) (w : World E) {T T₀ : Tab (Inner.Val (Y := Y))} {T' : Points p} (h : Merged T T' T₀) :
    (lawWith H (Prod.fst <$> c.serve (keeps (Inner.law ν)) T) w).map Prod.fst =
      lazy (Inner.law ν) (Prod.fst <$> c.serve (absorb H) (w, T')) T₀ := by
  induction c generalizing w T T' T₀ with
  | ret a => exact PMF.pure_map Prod.fst (a, w)
  | draw l k ih => exact (PMF.map_bind _ _ _).trans (congrArg l.bind (funext fun b => ih b w h))
  | ask x k ih =>
    rcases x with x | z
    · exact (PMF.map_bind _ _ _).trans (congrArg (H x w).bind (funext fun r => ih r.1 r.2 h))
    show (lawWith H (Prod.fst <$> (keeps (Inner.law ν) (.inr z) T >>= fun r => (k r.1).serve (keeps (Inner.law ν)) r.2)) w).map Prod.fst =
      lazy (Inner.law ν) (Prod.fst <$> (((fun r => (r.1, w, r.2)) <$> route z T') >>= fun r => (k r.1).serve (absorb H) r.2)) T₀
    rcases leaf_or z with n | ⟨a, j, t, m, rfl⟩
    · rw [route_other n]
      show _ = lazy (Inner.law ν) (.ask z fun v => Prod.fst <$> (k v).serve (absorb H) (w, T')) T₀
      rcases e : T z with _ | v
      · rw [lazy, ← h.1 z n, e]
        simp only [keeps, e]
        exact (PMF.map_bind _ _ _).trans (congrArg (Inner.law ν z).bind (funext fun v => ih v w (h.other n v)))
      · rw [lazy, ← h.1 z n, e]
        simp only [keeps, e]
        exact ih v w h
    · show _ = (ro (fun _ => unif Dig) ((j, a), t, m) T').bind fun r => lazy (Inner.law ν) (Prod.fst <$> (k r.1).serve (absorb H) (w, r.2)) T₀
      rcases e : T (leafAt a j t m) with _ | v
      · rw [ro_none _ ((h.2 a j t m).symm.trans e), PMF.bind_map]
        simp only [keeps, e]
        exact (PMF.map_bind _ _ _).trans (congrArg (unif Dig).bind (funext fun v => ih v w (by dsimp only; exact h.leaf (i := fun _ _ => propDecidable _) (i' := fun _ _ => propDecidable _) a j t m v)))
      · rw [ro_some _ ((h.2 a j t m).symm.trans e), PMF.pure_bind]
        simp only [keeps, e]
        exact ih v w h

theorem join_empty : join ({} : Home Y) (empty p) = {} := by
  have : setOf (Y := Y) (empty p).set = fun _ => none := funext fun z => by cases z <;> rfl
  unfold join; rw [this]; rfl
/-- The hash among the oracles of the game. -/
def hashing (z : Bytes) : Flat Y Out := call (R := Inner.Val) (.inl (.inl (.inl (.inl z))))
theorem absorb_test (x : P α) (u) : Prod.fst <$> (x.via hashed : Code Y Q A α).serve (absorb H) u = x.via hashing := by
  rw [serve_via, serve_reads (g := hashing) (h := fun z s => (hashed z).serve (absorb H) s) (reads_all x)
    fun z _ => absorb_own H (z := .inl (.inl (.inl (.inl z)))) trivial u, Functor.map_map]
  exact id_map _
theorem keeper_test (late : Bool) (x : P α) (e) : Prod.fst <$> (x.via hashed : Ops Y α).serve (keeper Y late) e = x.via hashing := by
  rw [serve_via, serve_reads (g := hashing) (reads_all x) fun z _ => keeper_own late _ e, Functor.map_map]
  exact id_map _

variable (X : Rules F C C') (N : ℕ) (late : Bool) (W : Ports E Q A) (P : KeyShown → Player Y E (Bytes × Sig))
/-- The caller from a first state of the batches. -/
def callerFrom (w₀ : World E) : Ops Y Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2); let υ ← sample (unif (F.Dg → Finset p.Party → F.Rounds))
  let r ← (P w).serve (beside X N key υ) ({}, w₀)
  (forged key r.2.1.held.desk.book r.1).via hashed
/-- The adversary, a host for it and the last test. -/
theorem tested (key : Key) (υ) (B : Player Y E (Bytes × Sig)) (w₀ : World E)
    (k : (x : Bytes ⊕ Turn Y E) → Home Y → Code Y Q A (Two (fun _ => Out) Turn.Reply x × Home Y)) (hash : ∀ z s, k (.inl z) s = (·, s) <$> hashed z)
    (turns : ∀ x s w e, Link H late (k (.inr x) (join s e)) (turning X N key υ x (s, w)) w e) :
    (Prod.fst <$> (B.serve k {} >>= fun r => (forged key r.2.held.desk.book r.1).via hashed).serve (absorb H) (w₀, fun _ => none)).Same
      (Prod.fst <$> (B.serve (beside X N key υ) ({}, w₀) >>= fun r => (forged key r.2.1.held.desk.book r.1).via hashed).serve (keeper Y late) (empty p)) := by
  have := same_nest (k := k) (a := absorb H) (k' := beside X N key υ) (b := keeper Y late) (fun s e => join s.1 e) (fun s e => (s.2, e.table))
    (fun x s e => by
      rcases x with z | x
      · refine .of_eq ?_
        rw [hash, beside, serve_map, serve_map, hashed, hashed, absorb_own H (z := .inl (.inl (.inl (.inl z)))) trivial, keeper_own]
        simp only [Functor.map_map]
      · exact turns x s.1 s.2 e) B ({}, w₀) (empty p)
  rw [join_empty] at this
  rw [serve_seq, serve_seq, _root_.map_bind, _root_.map_bind]
  simp only [absorb_test, keeper_test]
  refine (this.left _).trans (.of_eq ?_)
  rw [bind_map_left]; rfl
theorem play_eq (turns : Turns) (ok : Y.Ok) (reach : Reaches X Y H late W) (w₀ : World E) :
    mean (lawWith H (play X N ν late W P) w₀) (fun r => ind r.1) =
      mean (lazy (Inner.law ν) ((callerFrom X N P w₀).serve (keeper Y late) (empty p)) fun _ => none) fun r => ind r.1 := by
  have map {β γ : Type} (f : β → γ) (q : Flat Y β) : lazy (Inner.law ν) (f <$> q) (fun _ => none) = (lazy (Inner.law ν) q fun _ => none).map f := by
    rw [MoulinCores.Blur.lazy_ro, MoulinCores.Blur.lazy_ro, lawWith_map, PMF.map_comp, PMF.map_comp]; rfl
  rw [← mean_map _ Prod.fst ind, ← mean_map _ Prod.fst ind, ← map, play, aside, absorbed ν H _ w₀ (T' := fun _ => none) (T₀ := fun _ => none)
    ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩]
  refine congrArg (mean · ind) (Prog.Same.lazy_eq ?_ _ _)
  refine Prog.Same.sample_right (ideal Stock.key) fun key _ => Prog.Same.sample_right (maskedKey key.2) fun w _ =>
    Prog.Same.sample_right (unif (F.Dg → Finset p.Party → F.Rounds)) fun υ _ => ?_
  exact tested H X N late key υ (P w) w₀ _ (fun _ _ => rfl) fun x s w e => turns p F Y C C' E X N Q A H late W key υ ok reach x s w e
theorem win_eq : win (Inner.law ν) (code Y) (empty p) (caller X N P) late =
    mean (first E) fun w₀ => mean (lazy (Inner.law ν) ((callerFrom X N P w₀).serve (keeper Y late) (empty p)) fun _ => none) fun r => ind r.1 :=
  mean_bind (first E) (fun w₀ => lazy (Inner.law ν) ((callerFrom X N P w₀).serve (keeper Y late) (empty p)) fun _ => none) _

theorem earlySplit_of (h : Turns) : EarlySplit := fun p F Y C C' E X N ν P ε J => by
  refine le_of_eq ((run_first _ _).trans ?_)
  rw [win_eq]
  refine congrArg _ (funext fun w₀ => play_eq ν _ X N false _ P h J.names ⟨fun c u => .refl _, fun _ j n u => ?_⟩ w₀)
  exact (Prog.Same.sample_map (PMF.pure ((peeked u.1 j n, u.1.1), u.1.2)) (fun r => (r.1.1, r.1.2, r.2)) fun r => pure (r.1, r.2, u.2)).trans
    (Prog.Same.sample_pure _ _)
theorem lateSplit_of (h : Turns) : LateSplit := fun p F Y C C' E X N ν P ε J => by
  refine le_of_eq (Eq.trans ?_ (run_first _ _).symm)
  rw [win_eq]
  exact congrArg _ (funext fun w₀ => (play_eq ν _ X N true _ P h J.names ⟨fun c u => .refl _, nofun⟩ w₀).symm)

end RobustTables.Batch.Leaves
