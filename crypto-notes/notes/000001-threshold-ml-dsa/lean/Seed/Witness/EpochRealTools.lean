import Seed.Statement.EpochReal
import Seed.Witness.EpochRun
import Seed.Witness.SessionSignedNet
/-! # Runs of programs that draw nothing, and of the parties' outer layer -/
noncomputable section
namespace Seed.Witness.EpochReal
open Classical Finset Common Seed.Keys Seed.Witness.Session Seed.EpochReal Seed.EpochReal.World
open Seed.Epoch.Frame (Only)
section General
variable {Q Q' α β ι St St' : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → St → R x × St} {o : Q → Prop}

theorem ends_bind (p : Prog Q R α) (f : α → Prog Q R β) (s : St) :
    ends h (p >>= f) s = ends h (f (ends h p s).1) (ends h p s).2 := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact ih _ s
  | ask x k ih => exact ih _ _
theorem ends_pure (a : α) (s : St) : ends h (pure a : Prog Q R α) s = (a, s) := rfl
theorem ends_map (f : α → β) (p : Prog Q R α) (s : St) : ends h (f <$> p) s = (f (ends h p s).1, (ends h p s).2) :=
  ends_bind p _ s
theorem ends_call (x : Q) (s : St) : ends h (call x) s = h x s := rfl
theorem only_bind {p : Prog Q R α} {f : α → Prog Q R β} (a : Only o p) (b : ∀ x, Only o (f x)) : Only o (p >>= f) := by
  induction p with
  | ret x => exact b x
  | draw q k ih => exact a
  | ask x k ih => exact ⟨a.1, fun r => ih r (a.2 r)⟩
theorem only_pure (a : α) : Only o (pure a : Prog Q R α) := trivial
theorem only_map {p : Prog Q R α} (f : α → β) (a : Only o p) : Only o (f <$> p) := only_bind a fun _ => trivial
theorem only_call {x : Q} (a : o x) : Only o (call x : Prog Q R (R x)) := ⟨a, fun _ => trivial⟩
theorem only_mapM {g : ι → Prog Q R α} {l : List ι} (a : ∀ i, Only o (g i)) : Only o (l.mapM g) := by
  induction l with
  | nil => trivial
  | cons i l ih => rw [List.mapM_cons]; exact only_bind (a i) fun _ => only_bind ih fun _ => trivial
theorem only_forM {g : ι → Prog Q R Unit} {l : List ι} (a : ∀ i, Only o (g i)) : Only o (l.forM g) := by
  induction l with
  | nil => trivial
  | cons i l ih => exact only_bind (a i) fun _ => ih
theorem only_serve {o' : Q' → Prop} {k : (x : Q) → St → Prog Q' R' (R x × St)} (a : ∀ x s, o x → Only o' (k x s))
    {p : Prog Q R α} (b : Only o p) (s : St) : Only o' (p.serve k s) := by
  induction p generalizing s with
  | ret x => trivial
  | draw q k ih => exact b
  | ask x k ih => exact only_bind (a x s b.1) fun r => ih _ (b.2 _) _
theorem runs_ends {p : Prog Q R α} (a : Only o p) (s : St) : Runs h p s (ends h p s) := by
  induction p generalizing s with
  | ret x => exact Runs.ret ..
  | draw q k ih => exact a.elim
  | ask x k ih => exact Runs.ask (ih _ (a.2 _) _)
theorem runs_bind {p : Prog Q R α} {f : α → Prog Q R β} {s a r} (h1 : Runs h p s a) (h2 : Runs h (f a.1) a.2 r) :
    Runs h (p >>= f) s r := by
  unfold Runs at *
  exact (Tree.lawWith_bind _ p f s).trans (by rw [h1, PMF.pure_bind, h2])
/-- The host H behind the program k, as one host. -/
def joined (H : (y : Q') → St' → R' y × St') (k : (x : Q) → St → Prog Q' R' (R x × St)) (x : Q) (u : St × St') :
    R x × St × St' := ((ends H (k x u.1) u.2).1.1, (ends H (k x u.1) u.2).1.2, (ends H (k x u.1) u.2).2)
theorem runs_serve {H : (y : Q') → St' → R' y × St'} {k : (x : Q) → St → Prog Q' R' (R x × St)} {o' : Q' → Prop}
    (a : ∀ x s, Only o' (k x s)) {p : Prog Q R α} {u r} (b : Runs (joined H k) p u r) :
    Runs H (p.serve k u.1) u.2 ((r.1, r.2.1), r.2.2) := by
  have := law_served H k (fun _ => True) (fun x s t => runs_ends (a x s) t) (fun _ _ => trivial) p ⟨u, trivial⟩
  have e : ∀ (p : Prog Q R α) (u : Subtype fun _ : St × St' => True), (lawWith (fun x (u : Subtype fun _ => True) =>
      .pure ((ends H (k x u.1.1) u.1.2).1.1, ⟨((ends H (k x u.1.1) u.1.2).1.2, (ends H (k x u.1.1) u.1.2).2),
        trivial⟩)) p u).map (fun r => (r.1, r.2.1)) = lawWith (fun x u => .pure (joined H k x u)) p u.1 := fun p => by
    induction p with
    | ret x => exact fun _ => PMF.pure_map ..
    | draw q t ih => intro u; simp only [lawWith, PMF.map_bind, ih]
    | ask x t ih => intro u; simp only [lawWith, PMF.pure_bind, ih]; rfl
  unfold Runs at *
  rw [this, show (fun r : α × Subtype fun _ : St × St' => True => ((r.1, r.2.1.1), r.2.1.2)) =
    (fun r : α × St × St' => ((r.1, r.2.1), r.2.2)) ∘ fun r => (r.1, r.2.1) from rfl, ← PMF.map_comp, e, b,
    PMF.pure_map]
/-- A program whose calls are answered with no call of the host's. -/
theorem serve_pure {H : (y : Q') → St' → R' y × St'} {k : (x : Q) → St → Prog Q' R' (R x × St)}
    (a : ∀ x s, o x → k x s = pure (h x s)) {p : Prog Q R α} (b : Only o p) (s : St) (t : St') :
    Runs H (p.serve k s) t (ends h p s, t) := by
  induction p generalizing s with
  | ret x => exact Runs.ret ..
  | draw q k ih => exact b.elim
  | ask x c ih => rw [Prog.serve, a x s b.1]; exact ih _ (b.2 _) _
theorem ends_side {L : Type} (p : Prog Q R α) (s : St) (l : L) :
    ends (fun x (t : St × L) => ((h x t.1).1, (h x t.1).2, t.2)) p (s, l) = ((ends h p s).1, (ends h p s).2, l) := by
  induction p generalizing s with
  | ret x => rfl
  | draw q k ih => exact ih _ s
  | ask x k ih => exact ih _ _
/-- If each program gives its value and keeps I, so does the collection. -/
theorem ends_mapM {I : St → Prop} {g : ι → Prog Q R α} {v : ι → α} {l : List ι}
    (a : ∀ i ∈ l, ∀ s, I s → (ends h (g i) s).1 = v i ∧ I (ends h (g i) s).2) (s : St) (hs : I s) :
    (ends h (l.mapM g) s).1 = l.map v ∧ I (ends h (l.mapM g) s).2 := by
  induction l generalizing s with
  | nil => exact ⟨rfl, hs⟩
  | cons i l ih =>
    have b := a i List.mem_cons_self s hs
    have c := ih (fun j hj => a j (List.mem_cons_of_mem _ hj)) _ b.2
    rw [List.mapM_cons, ends_bind, ends_bind, ends_pure, b.1, c.1]
    exact ⟨rfl, c.2⟩
theorem ends_gather {I : St → Prop} {g : Zp → Prog Q R α} {v : Zp → α} {T : Finset Zp} (d : α)
    (a : ∀ i ∈ T, ∀ s, I s → (ends h (g i) s).1 = v i ∧ I (ends h (g i) s).2) (s : St) (hs : I s) :
    (∀ j ∈ T, (ends h (gather T d g) s).1 j = v j) ∧ I (ends h (gather T d g) s).2 := by
  have b := ends_mapM (h := h) (g := fun j => (j, ·) <$> g j) (v := fun j => (j, v j)) (l := T.toList)
    (fun i hi s hs => by rw [ends_map, (a i (mem_toList.1 hi) s hs).1]; exact ⟨rfl, (a i (mem_toList.1 hi) s hs).2⟩)
    s hs
  rw [gather, ends_map, b.1]
  refine ⟨fun j hj => ?_, b.2⟩
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨(j, v j), List.mem_map_of_mem (mem_toList.2 hj),
    decide_eq_true rfl⟩ : ((T.toList.map fun j => (j, v j)).find? (·.1 = j)).isSome)
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some e)
  have : i = j := by simpa using List.find?_some e
  simp only [e, this, Option.map_some, Option.getD_some]
theorem ends_forM {I : St → Prop} {g : ι → Prog Q R Unit} {l : List ι} (a : ∀ i ∈ l, ∀ s, I s → I (ends h (g i) s).2)
    (s : St) (hs : I s) : I (ends h (l.forM g) s).2 := by
  induction l generalizing s with
  | nil => exact hs
  | cons i l ih =>
    exact (congrArg (fun r => I r.2) (ends_bind (g i) (fun _ => l.forM g) s)).mpr
      (ih (fun j hj => a j (List.mem_cons_of_mem _ hj)) _ (a i List.mem_cons_self s hs))
end General

variable {w : Seed.EpochReal.World}
/-- The inner calls that ask for no signature under a phase key. -/
def Unsigned : w.Inner → Prop | .sign .. => False | _ => True
theorem only_gather {β : Type} {o : w.Inner → Prop} {T d} {g : Zp → w.Back β} (a : ∀ j, Only o (g j)) :
    Only o (gather T d g) := only_map _ (only_mapM fun j => only_map _ (a j))
theorem only_follow {o : w.Inner → Prop} (a : ∀ x, Unsigned x → o x) (r) : Only o (follow r) :=
  only_bind (only_gather fun _ => only_map _ (only_call (a _ trivial))) fun _ =>
    only_forM fun _ => only_map _ (only_call (a _ trivial))
theorem only_front {o : w.Inner → Prop} (a : ∀ x, Unsigned x → o x) (x : w.Call)
    (b : (x matches .round ..) → ∀ y, o y) (s) : Only o (front x s) := by
  have c : ∀ {y : w.Inner}, Unsigned y → Only o (ask y) := fun e => only_call (a _ e)
  have sp : ∀ r j (y : Option (Phase.Post Zp w.τ)) g, (x matches .round ..) →
      Only o ((y.map fun y => signPost r j y g).getD (pure none)) := fun r j y g e => by
    rcases y with _ | y
    · trivial
    · simp only [Option.map_some, Option.getD_some, signPost]
      split <;> first | exact c trivial | exact only_map _ (only_call (b e _)) | trivial
  obtain ⟨_ | r, n⟩ := s <;> cases x <;> simp only [front] <;> (try split_ifs) <;> try trivial
  all_goals
    repeat' first
      | exact only_follow a _ | exact c trivial | exact only_pure _ | exact sp _ _ _ _ rfl
      | refine only_gather fun _ => ?_ | refine only_forM fun _ => ?_ | refine only_map _ ?_
      | refine only_bind ?_ fun _ => ?_ | split
end Seed.Witness.EpochReal
