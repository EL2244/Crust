import MoulinTables.Proof.Two.Wire.Locks.Tables.Rel
import MoulinTables.Proof.Two.Wire.Locks.Steps

/-! # The message of a party, on both sides -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks.Tables
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (coupled_binds coupled_seq coupled_maps)
open MoulinCores.Wire.Locks (Reads)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {ω : Kept R} {α β : Type} {S : Side R} {K K' : Cells R}
  {Φ : Name → Option (Fixed R)} {σ : Sets R}

abbrev before' : Stage := ⟨false, false, false⟩
abbrev after' : Stage := ⟨true, false, false⟩
/-- Operations that read no cell of a garbler. -/
def Free : Op R → Prop | .rows .. | .tables .. => False | .own y => owner (R := R) (.spot y) = none | _ => True
theorem reads_free {x : Ops R α} (h : Reads Free x) : Reads (owner · = none) (x.via (still ω S)) := reads_via (fun z hz => by
  cases z with
  | rows | tables => exact hz.elim
  | hash z => exact reads_cell (c := .plain z) rfl
  | own y =>
    refine reads_ite (fun _ => ?_) fun _ => trivial
    cases y with
    | body v i j => exact (reads_cell (c := .terms v i j) rfl).bind fun _ => (reads_cell (c := .point v i j) rfl).bind fun _ => trivial
    | lock v i j => exact reads_cell (c := .spot (.lock v i j)) rfl
    | _ => cases hz
  | _ => trivial) h
def OnHash : Empty ⊕ Table R → Prop | .inr (.hash _) => True | _ => False
theorem free_lift {x : With R Empty Nothing α} (h : Reads OnHash x) : Reads Free (lift C' x) :=
  reads_via (fun | .inr (.hash _), _ => reads_op trivial) h
theorem hash_bare (τ : Setting R) (o s j l) : Reads OnHash (bare C C' τ o s j l : With R Empty Nothing _) := by
  cases l with
  | commit a =>
    exact reads_ite (fun _ => Reads.map _ ((reads_all fun _ => Reads.map _ (reads_look trivial)).bind fun _ =>
      (reads_all fun _ => Reads.map _ (reads_look trivial)).bind fun _ => (reads_all fun _ => Reads.map _ (reads_look trivial)).bind fun _ => trivial))
      fun _ => trivial
  | list l => trivial
  | step v => exact Reads.map _ (reads_each fun _ => reads_ite (fun _ => Reads.map _ (reads_look trivial)) fun _ => trivial)
theorem hash_streams (τ : Setting R) (s j l) : Reads OnHash (streams C C' τ s j l : With R Empty Nothing _) := by
  cases l with
  | commit a => exact reads_ite (fun _ => Reads.map _ (reads_all fun _ => reads_look trivial)) fun _ => trivial
  | list l => trivial
  | step v => exact Reads.map _ (reads_each fun _ => reads_ite (fun _ => reads_look trivial) fun _ => trivial)

/-- The operations give this value and draw nothing. -/
def Gives (ω : Kept R) (S : Side R) (K : Cells R) (x : Ops R α) (a : α) : Prop := lawWith (ro Slot.law) (x.via (still ω S)) K = .pure (a, K)
theorem Gives.bind {x : Ops R α} {a : α} (h : Gives ω S K x a) (f : α → Ops R β) :
    lawWith (ro Slot.law) ((x >>= f).via (still ω S)) K = lawWith (ro Slot.law) ((f a).via (still ω S)) K := by
  rw [via_bind, lawWith_seq, h, PMF.pure_bind]
theorem Gives.seq {x : Ops R α} {a : α} {f : α → Ops R β} {b : β} (h : Gives ω S K x a) (h' : Gives ω S K (f a) b) : Gives ω S K (x >>= f) b :=
  (h.bind f).trans h'
theorem Gives.left {γ : Type} {x : Ops R α} {a : α} {f : α → Ops R β} {μ : PMF γ} {Rel} (h : Gives ω S K x a)
    (c : Coupled Rel 1 0 (lawWith (ro Slot.law) ((f a).via (still ω S)) K) μ) :
    Coupled Rel 1 0 (lawWith (ro Slot.law) ((x >>= f).via (still ω S)) K) μ := by rwa [h.bind]
theorem Gives.right {γ : Type} {x : Ops R α} {a : α} {f : α → Ops R β} {μ : PMF γ} {Rel} (h : Gives ω S K x a)
    (c : Coupled Rel 1 0 μ (lawWith (ro Slot.law) ((f a).via (still ω S)) K)) :
    Coupled Rel 1 0 μ (lawWith (ro Slot.law) ((x >>= f).via (still ω S)) K) := by rwa [h.bind]
theorem Gives.map {x : Ops R α} {a : α} (h : Gives ω S K x a) (f : α → β) : Gives ω S K (f <$> x) (f a) := by
  rw [Gives, via_map, lawWith_map, h, PMF.pure_map]
theorem gives_each {n : ℕ} {f : Fin n → Ops R β} {a : Fin n → β} (h : ∀ i, Gives ω S K (f i) (a i)) : Gives ω S K (each n f) a := by
  induction n with
  | zero => exact congrArg PMF.pure (Prod.ext (Subsingleton.elim _ _) rfl)
  | succ n ih => exact (h 0).seq ((ih fun i => h i.succ).seq (congrArg PMF.pure (Prod.ext (Fin.cons_self_tail a) rfl)))
theorem gives_every {ι : Type} [Fintype ι] {f : ι → Ops R β} {a : ι → β} (h : ∀ i, Gives ω S K (f i) (a i)) : Gives ω S K (every f) a := by
  have := (gives_each fun n => h ((Fintype.equivFin ι).symm n)).map fun y x => y (Fintype.equivFin ι x)
  simp only [Equiv.symm_apply_apply] at this
  exact this
theorem gives_own {y : Spot p} (o : owner (R := R) (.spot y) ≠ none) {s} (h : K (.spot y) = some s) : Gives ω S K (op (.own y)) s := by
  rw [Gives, still_op]
  cases y <;> first | exact (o rfl).elim | exact (congrArg (lawWith _ · K) (if_pos trivial)).trans (run_drawn h)
theorem gives_tables {a g y} (h : K (.tables a g) = some y) : Gives ω S K (op (.tables a g)) y := by rw [Gives, still_op]; exact run_drawn h
theorem gives_rows {a g y} (h : K (.rows a g) = some y) :
    Gives ω S K (toOp C' (.rows a g)) (if Apart C' (R.garblers a) g then y else ω (.rows a g)) := by
  simp only [toOp]
  split_ifs
  · rw [Gives, still_op]; exact run_drawn h
  · rfl
theorem gives_cover {a g y} (n : Apart C' (R.garblers a) g) (h : K (.rows a g) = some y) : Gives ω S K (toOp C' (.rows a g)) y := by
  simpa only [if_pos n] using gives_rows (ω := ω) (S := S) (C' := C') h
theorem gives_kept {a g} (n : ¬ Apart C' (R.garblers a) g) : Gives ω S K (toOp C' (.rows a g)) (ω (.rows a g)) := by
  simp only [toOp, if_neg n]; rfl
theorem Pair.reads' (h : Pair C C' ω Φ σ K K') {q : Code R α} (r : Reads (owner · = none) q) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Pair C C' ω Φ σ r.2 r'.2 ∧ ∀ z, owner z ≠ none → r'.2 z = K' z) 1 0 (lawWith (ro Slot.law) q K)
      (lawWith (ro Slot.law) q K') :=
  (MoulinTables.Wire.Locks.reads_couple r h.same).mono (fun _ _ c => ⟨c.1, h.keep c.2.1 c.2.2, fun z hz => (c.2.2 z hz).2⟩) le_rfl le_rfl
theorem apart_unique {O : Finset p.Party} {g l : p.Party} (h : Apart C' O g) (h' : Apart C' O l) : g = l := le_antisymm (h.2 l h'.1) (h'.2 g h.1)
theorem gives_garble {a : Name} {w : Whole a} (h : ∀ i, K (place a i) = some (w i)) (m : Named R) (g : p.Party) :
    Gives ω S K (garbleO C C' m (hid ω a) a g) (plainOf C C' ω m a g + garbledOf w g) :=
  (gives_every fun y : (i : Fin 5) × Res p i => (gives_own (y := .first a g y.1 y.2) nofun (h (g, .first y.1 y.2))).map _).seq
    ((gives_every fun d : R.Digit => (gives_own (y := .last a g d) nofun (h (g, .last d))).map _).seq
      ((gives_every fun b => (gives_own (y := .bundle a g b) nofun (h (g, .bundle b))).map _).seq rfl))
theorem streams_commit (τ : Setting R) (s j a) : (lift C' (streams C C' τ s j (.commit a)) : Ops R _) =
    (fun b => (b.1, 0)) <$> lift C' (streams C C' τ s j (.commit a)) := by
  simp only [streams, lift]
  split_ifs
  · simp only [via_map, Functor.map_map]
  · rfl

theorem gather_rows {a : Name} (j : p.Party) (x : Vec 5 Fq) (y : Vec 6 Fq) {A H Y : Rows R} (e : ∀ t, ∀ k ∈ R.garblers a, A t k + H t k = Y t k) :
    Label.gather (R := R) j (.commit a) (fun _ => (x, y, A)) + Label.gather j (.commit a) (fun _ => (0, 0, H)) =
      Label.gather j (.commit a) (fun _ => (x, y, Y)) + 0 := by
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun t => funext fun k => ?_))
  · show (if j ∈ p.wide a i then x i else 0) + (if j ∈ p.wide a i then 0 else 0) = (if j ∈ p.wide a i then x i else 0) + 0
    split_ifs <;> rfl
  · show (if j ∈ p.narrow a i then y i else 0) + (if j ∈ p.narrow a i then 0 else 0) = (if j ∈ p.narrow a i then y i else 0) + 0
    split_ifs <;> rfl
  · show (if j ∈ R.panel a ∧ k ∈ R.garblers a then A t k else 0) + (if j ∈ R.panel a ∧ k ∈ R.garblers a then H t k else 0) =
      (if j ∈ R.panel a ∧ k ∈ R.garblers a then Y t k else 0) + 0
    split_ifs with c
    · rw [add_zero, e t k c.2]
    · rfl
theorem rest_eq (J : Job R) {a : Name} {j : p.Party} (n : Apart C' (R.garblers a) j) (y : p.Party → Rows R) :
    (J.total C C' (secs ω (.commit a)) (.commit a) - ∑ i ∈ R.panel a ∩ C, term C' J.setting {} 0 (secs ω (.commit a)) i (.commit a) (R.panel a) :
      (Label.commit a).Msg R).2.2 - ∑ i ∈ (R.panel a \ C).erase j, (if Apart C' (R.garblers a) i then y i else ω (.rows a i) : Rows R) =
      restOf C C' ω (J.fixes a) a j := by
  have e : ∑ i ∈ (R.panel a \ C).erase j, (if Apart C' (R.garblers a) i then y i else ω (.rows a i) : Rows R) =
      ∑ i ∈ (R.panel a \ C).erase j, (ω (.rows a i) : Rows R) := sum_congr rfl fun i hi => if_neg fun y => (mem_erase.1 hi).1 (apart_unique y n)
  have s (x y : (Label.commit a).Msg R) : (x - y).2.2 = x.2.2 - y.2.2 := rfl
  rw [e, s, show secs ω (.commit a) = (0, fun _ => hid ω a) from rfl, known_eq]
  funext t k
  simp only [Pi.sub_apply, Finset.sum_apply, restOf]
  rfl

theorem couple_dress (h : Pair C C' ω Φ σ K K') (J : Job R) (w j l m) (hF : ∀ a, l = .commit a → Φ a = some (J.fixes a)) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Pair C C' ω Φ σ r.2 r'.2) 1 0
      (lawWith (ro Slot.law) ((dress C C' before' J (secs ω l) w j l m).via (still ω S)) K)
      (lawWith (ro Slot.law) ((dress C C' after' J (secs ω l) w j l m).via (still ω S)) K') := by
  cases l with
  | list l => exact Coupled.pure ⟨rfl, h⟩
  | step v =>
    refine h.reads (reads_free (Reads.bind (reads_ite (fun _ => free_lift (hash_bare ..)) fun _ => reads_ite (fun _ => trivial) fun _ =>
      Reads.map _ (reads_each fun _ => reads_ite (fun _ => Reads.map _ (reads_op rfl)) fun _ => trivial)) fun _ => Reads.bind ?_ fun _ => trivial))
    exact reads_ite (fun _ => free_lift (hash_streams ..)) fun _ => Reads.map _ (reads_each fun _ => reads_ite (fun _ => reads_op rfl) fun _ => trivial)
  | commit a =>
    obtain ⟨x, hx⟩ := h.tied a _ (hF a rfl)
    have L (i) := (hx i).1
    have Lr (n) : K (.rows a n) = some (rowsOf x n) := L (n, .rows)
    have Lh (t k) : K (.spot (.row a j t k)) = some (rowOf x j t k) := L (j, .row t k)
    have Tr : K' (.rows a j) = some (fun t k => if k ∈ R.garblers a then restOf C C' ω (J.fixes a) a j t k + rowOf x j t k else rowsOf x j t k) :=
      (hx (j, .rows)).2
    have Tt : K' (.tables a j) = some (plainOf C C' ω (J.setting.named (.attempt a)) a j + garbledOf x j) := (hx (j, .tables)).2
    simp only [dress, Bool.false_eq_true, if_false, if_true]
    have Y : Gives ω S K (every fun n => toOp C' (.rows a n)) fun n => (if Apart C' (R.garblers a) n then rowsOf x n else ω (.rows a n) : Rows R) :=
      gives_every fun n => gives_rows (Lr n)
    refine Y.left ?_
    have tail {z : Bare R} {f : (Label.commit a).Msg R} {T T' : Cells R} (h : Pair C C' ω Φ σ T T') (n : ¬ Apart C' (R.garblers a) j)
        {q : Ops R (Bare R)} (hq : ∀ U, (∀ z, owner z ≠ none → U z = T' z) → Gives ω S U q z) :
        Coupled (fun r r' => r.1 = r'.1 ∧ Pair C C' ω Φ σ r.2 r'.2) 1 0
        (lawWith (ro Slot.law) ((streamsO C C' J.setting (secs ω (.commit a)) j (.commit a) >>= fun b =>
          pure ((f, z) + b, (0 : Fin 16 → Vec 5 Fq))).via (still ω S)) T)
        (lawWith (ro Slot.law) ((streamsO C C' J.setting (secs ω (.commit a)) j (.commit a) >>= fun b => q >>= fun z =>
          pure ((f + b.1, z), (0 : Fin 16 → Vec 5 Fq))).via (still ω S)) T') := by
      simp only [streamsO, if_neg n]
      rw [streams_commit]
      simp only [bind_map_left, Prod.mk_add_mk, add_zero]
      rw [via_bind, via_bind, lawWith_seq, lawWith_seq]
      refine coupled_seq (h.reads' (reads_free (free_lift (hash_streams ..)))) ?_
      rintro ⟨b, U⟩ ⟨_, U'⟩ ⟨rfl, e, o⟩
      exact (hq U' o).right (Coupled.pure ⟨rfl, e⟩)
    by_cases g : j ∈ R.garblers a \ C'
    · simp only [if_pos g, if_neg (mem_sdiff.1 g).2, pure_bind]
      refine ((gives_garble L _ j).map _).left ?_
      by_cases n : Apart C' (R.garblers a) j
      · simp only [if_pos n, pure_bind, streamsO]
        refine (gives_cover n Tr).right ?_
        refine ((gives_every fun y : Cell p × p.Party => gives_own (y := .row a j y.1 y.2) nofun (Lh y.1 y.2)).map _).left
          (((gives_tables Tt).map _).right ?_)
        refine Coupled.pure ⟨Prod.ext (Prod.ext ?_ (add_zero _)) rfl, h⟩
        refine gather_rows j m.1 m.2.1 fun t k c => ?_
        rw [rest_eq J n, if_pos c]
      · simp only [if_neg n]
        refine (gives_kept n).right ?_
        exact tail (q := (0, ·) <$> op (.tables a j)) h n fun U o => (gives_tables ((o (.tables a j) nofun).trans Tt)).map _
    · have n : ¬ Apart C' (R.garblers a) j := fun n => g n.1
      simp only [if_neg g, if_neg n]
      have e : (if j ∈ C' then lift C' (bare C C' J.setting {} (secs ω (.commit a)) j (.commit a)) else pure 0 : Ops R (Bare R)) =
          lift C' (bare C C' J.setting {} (secs ω (.commit a)) j (.commit a)) := by
        split_ifs with c
        · rfl
        · simp only [bare, if_neg fun y => g (mem_sdiff.2 ⟨y, c⟩)]; rfl
      rw [e, via_bind, via_bind, lawWith_seq, lawWith_seq]
      refine coupled_seq (h.reads (reads_free (free_lift (hash_bare ..)))) ?_
      rintro ⟨z, U⟩ ⟨_, U'⟩ ⟨rfl, c⟩
      exact (gives_kept n).right (tail c n fun _ _ => rfl)

end MoulinTables.Two.Wire.Locks.Tables
