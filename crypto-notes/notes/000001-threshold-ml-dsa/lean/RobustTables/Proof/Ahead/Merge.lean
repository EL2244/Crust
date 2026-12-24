import RobustTables.Proof.Ahead.Twins

/-! # The noise and the pads of an attempt that is held may come from cells apart

The cells at the true points of honest owners are read by calls only when the attempt lies in `K`, and by Commit only when it lies outside. -/
noncomputable section
namespace RobustTables.Ahead.Merge
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Twins
open MoulinCores.Wire.Locks (Reads)
variable {p : Profile} {X : Firm p} (ν : Shares → PMF Pair) (C : Finset p.Party)

/-- On the left Commit reads the cells at true points, and on the right it draws its noise and reads pads apart. -/
def pairs : Twins.Host X
  | .draw j a c, u => (·, u) <$> twin (Y := Kind.Val) (.noise c) (some (.noise j a)) none
  | .wire a e, u => (·, u) <$> twin (Y := Kind.Val) .pad (some (.pad a e)) (some (.wire a e))
  | x, u => diag (onCells ν C true false x u)
theorem left_pairs (x : Op X) (u : Side X) : left (Kind.law ν) (pairs ν C x u) = onCells ν C true false x u := by
  cases x <;> first | exact left_diag _ _ | rfl
theorem right_pairs (x : Op X) (u : Side X) : right (Kind.law ν) (pairs ν C x u) = onCells ν C false false x u := by
  cases x <;> first | exact right_diag _ _ | rfl

/-! ## The pairs that were called -/
/-- The attempt lies in the set `K` of its batch. -/
def Inside (F : X.Front) (a : Name) : Prop := ∃ K ∈ F.chosen (X.batch (.attempt a)), a ∈ K
/-- The spots that may be read alike on both sides. -/
def Free (F : X.Front) : Spot X → Prop
  | .noise j a => j ∈ C ∨ Inside F a | .pad a e => Meets C e ∨ Inside F a | .wire .. => False | _ => True
def Ok (F : X.Front) (sent : Set (p.Party × Name)) (w : Pairs X) : Prop := (∃ i, w.2 = (some i, some i) ∧ Free C F i) ∨
  (∃ j a, w.2 = (some (.noise j a), none) ∧ (j, a) ∈ sent ∧ j ∉ C ∧ Outside F a) ∨
  ∃ a e, w.2 = (some (.pad a e), some (.wire a e)) ∧ ¬ Meets C e ∧ Outside F a
def Link (F : X.Front) (sent : Set (p.Party × Name)) (u : Side X) (S : Set (Pairs X)) : Prop :=
  (∀ a ∈ u.opened, Inside F a) ∧ ∀ w ∈ S, Ok C F sent w
variable {C} {F F' : X.Front} {sent sent' : Set (p.Party × Name)} {u : Side X} {S : Set (Pairs X)} {g : Values X} {P : Kind X → Prop}
theorem apart {a : Name} (i : Inside F a) (o : Outside F a) : False := by
  obtain ⟨K, e, m⟩ := i; obtain ⟨K', e', n⟩ := o
  cases Option.mem_unique e e'; exact n m
theorem Link.mono (l : Link C F sent u S) (e : ∀ b K, F.chosen b = some K → F'.chosen b = some K) (m : sent ⊆ sent') : Link C F' sent' u S := by
  have i {a} : Inside F a → Inside F' a := fun ⟨K, x, y⟩ => ⟨K, e _ K x, y⟩
  have o {a} : Outside F a → Outside F' a := fun ⟨K, x, y⟩ => ⟨K, e _ K x, y⟩
  refine ⟨fun a h => i (l.1 a h), fun w h => (l.2 w h).imp (fun ⟨k, x, y⟩ => ⟨k, x, ?_⟩)
    (Or.imp (fun ⟨j, a, x, y, z, v⟩ => ⟨j, a, x, m y, z, o v⟩) fun ⟨a, e, x, y, z⟩ => ⟨a, e, x, y, o z⟩)⟩
  cases k <;> first | exact y | exact y.imp_right i
theorem fits_free (l : ∀ w ∈ S, Ok C F sent w) {k : Kind X} {i : Spot X} (f : Free C F i) : Fits S (k, some i, some i) := fun w m _ => by
  rcases l w m with ⟨k, e, -⟩ | ⟨j, a, e, -, n, o⟩ | ⟨a, y, e, n, o⟩
  · simp only [e]
  · simp only [e]
    refine ⟨fun x => ?_, fun x => nomatch x.1⟩
    cases x.1; exact (f.elim n (apart · o)).elim
  · simp only [e]
    refine ⟨fun x => ?_, fun x => ?_⟩ <;> cases x.1
    exacts [(f.elim n (apart · o)).elim, f.elim]
theorem fits_draw (l : ∀ w ∈ S, Ok C F sent w) {k : Kind X} {j a} (s : (j, a) ∉ sent) (n : j ∉ C) (o : Outside F a) :
    Fits S (k, some (.noise j a), none) := fun w m _ => by
  refine ⟨fun x => ?_, fun x => absurd rfl x.2⟩
  rcases l w m with ⟨k, e, f⟩ | ⟨j, a, e, y, -⟩ | ⟨a, y, e, -⟩ <;> simp only [e] at x <;> cases x.1
  exacts [(f.elim n (apart · o)).elim, absurd y s]
theorem fits_wire (l : ∀ w ∈ S, Ok C F sent w) {k : Kind X} {a e} (n : ¬ Meets C e) (o : Outside F a) :
    Fits S (k, some (.pad a e), some (.wire a e)) := fun w m _ => by
  rcases l w m with ⟨k, y, f⟩ | ⟨j, a, y, -⟩ | ⟨a, z, y, -⟩ <;> simp only [y]
  · refine ⟨fun x => ?_, fun x => ?_⟩ <;> cases x.1
    exacts [(f.elim n (apart · o)).elim, f.elim]
  · exact ⟨fun x => (nomatch x.1), fun x => nomatch x.1⟩
  · refine ⟨fun x => ?_, fun x => ?_⟩ <;> cases x.1 <;> exact ⟨rfl, nofun⟩

/-! ## Operations that keep the link -/
variable (C) in
def Mild (F : X.Front) : Op X → Prop
  | .keys a | .noise _ a _ => Inside F a | .pad a e => Meets C e ∨ Inside F a | .wire a e => ¬ Meets C e ∧ Outside F a | .draw .. => False | _ => True
theorem walk_free {α : Type} {q : Code X (α × Side X)} (h : Reads (fun c => Free C F c.2) q) (e : Ends (fun r => ∀ a ∈ r.2.opened, Inside F a) q)
    (l : Link C F sent u S) : Walk P g (diag q) S fun r S => Link C F sent r.2 S :=
  ((Walk.diag (D := fun c => Free C F c.2) (J := fun S => ∀ w ∈ S, Ok C F sent w)
    (fun y _ f o => ⟨fits_free o f, fun w m => m.elim (fun x => .inl ⟨y.2, by rw [x], f⟩) (o w)⟩) h l.2).ends (e.via _)).mono fun _ _ x => ⟨x.2, x.1⟩
theorem walk_mild (x : Op X) (u : Side X) (S : Set (Pairs X)) (m : Mild C F x) (l : Link C F sent u S) :
    Walk (fun _ => False) g (pairs ν C x u) S fun (r : x.Val × Side X) S => Link C F sent r.2 S := by
  have same {α : Type} (q : Code X α) : Ends (fun r : α × Side X => ∀ a ∈ r.2.opened, Inside F a) ((·, u) <$> q) := ((Ends.all q).mono fun _ _ => l.1).map
  cases x with
  | draw => exact m.elim
  | wire a e => exact ⟨fits_wire l.2 m.1 m.2, False.elim, fun _ _ => ⟨l.1, fun w y => y.elim (fun x => .inr (.inr ⟨a, e, by rw [x], m⟩)) (l.2 w)⟩⟩
  | base z => exact walk_free ⟨trivial, fun _ => trivial⟩ (same _) l
  | known a =>
    refine walk_free (Reads.map _ (reads_every fun o => ?_)) (same _) l
    split_ifs; exacts [⟨trivial, fun _ => trivial⟩, trivial]
  | keys a =>
    exact walk_free (Reads.map _ (reads_every fun o => ⟨trivial, fun _ => trivial⟩))
      ((Ends.all _).mono fun _ _ b y => y.elim (fun e => e ▸ m) (l.1 b)).map l
  | salt j a => exact walk_free ⟨trivial, fun _ => trivial⟩ (fun _ => l.1) l
  | noise j a c => exact walk_free ⟨.inr m, fun _ => trivial⟩ (same _) l
  | pad a e => exact walk_free ⟨m, fun _ => trivial⟩ (same _) l
  | leaf j a v => exact walk_free ⟨trivial, fun _ => trivial⟩ (same _) l
  | fresh j a v => exact walk_free (fun _ => trivial) (same _) l
  | ask z =>
    have tab : Reads (fun c : Cell X => Free C F c.2) (table z) := ⟨trivial, fun _ => trivial⟩
    show Walk _ g (diag (onCells ν C true false (.ask z) u)) S _
    simp only [onCells]
    rcases e : place z with _ | γ
    · exact walk_free (tab.map _) (same _) l
    simp only [Option.elim]
    split_ifs with c
    · exact walk_free (tab.map _) ((Ends.all _).mono fun _ _ => l.1).map l
    refine walk_free (Reads.bind ⟨by rcases γ with ⟨_ | _, _⟩ <;> trivial, fun _ => trivial⟩ fun v => Reads.map _ ?_)
      ((Ends.all _).bind fun _ _ => same _) l
    split_ifs
    swap
    · exact tab
    refine ⟨?_, fun _ => trivial⟩
    cases z <;> cases e
    · exact (not_and_or.1 c).imp not_not.1 fun y => l.1 _ (not_not.1 y)
    · exact (not_and_or.1 c).imp not_not.1 fun y => l.1 _ (not_not.1 y)
    · trivial

/-! ## The moves -/
theorem reads_mapM {Q α β : Type} {R : Q → Type} {A : Q → Prop} {f : α → Prog Q R β} (h : ∀ a, Reads A (f a)) (l : List α) : Reads A (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => trivial
variable {τ : Type} {C' : Finset p.Party} {Q : ℕ} {h : (x : Bytes) → τ → PMF (Out × τ)} {key : Key}
theorem inside_of {j a} (c : F.Audits j a) : Inside F a := c.2
theorem reads_mild (x : X.Move) (s : St X τ) (n : ∀ j a, x ≠ .commit j a) : Reads (Mild C s.1.front) (host C C' Q h .late key x s) := by
  by_cases c : Special x
  swap
  · refine reads_mono (fun y m => ?_) (reads_host C C' Q h x s c)
    cases y <;> first | trivial | exact m.elim | exact m.elim fun _ => inside_of
  obtain ⟨G, W, V, t⟩ := s
  cases x with
  | ask z =>
    refine Reads.map _ ?_
    cases G.set z; exacts [⟨trivial, fun _ => trivial⟩, trivial]
  | lock j b =>
    simp only [host]; split_ifs
    exacts [(reads_mapM (A := Mild C G.front) (f := fun a => row C' key G.front V j a .late) (fun _ => ⟨trivial, fun _ => trivial⟩) _).bind
      fun _ => ⟨trivial, fun _ => trivial⟩, trivial]
  | commit j a => exact absurd rfl (n j a)
  | audit j a =>
    simp only [host]; split_ifs with y
    swap
    · trivial
    have i := inside_of y.1
    have f : Reads (Mild C G.front) (form C' key G.front V a j) := by
      refine ⟨i, fun _ => (reads_each fun l => ?_).bind fun _ => trivial⟩
      split_ifs; exacts [⟨.inr i, fun _ => trivial⟩, trivial]
    exact ⟨i, fun _ => f.bind fun _ => ⟨trivial, fun _ => trivial⟩⟩
  | _ => exact c.elim
theorem walk_commit (j : p.Party) (a : Name) (s : St X τ) (b : Base C s.1.front s.2.1) (l : Link C s.1.front s.2.1.desk.committed u S) :
    Walk (fun _ => False) g ((host C C' Q h .late key (.commit j a) s).serve (pairs ν C) u) S fun r S =>
      Link C s.1.front r.1.2.2.1.desk.committed r.2 S := by
  obtain ⟨G, W, V, t⟩ := s
  simp only [host]
  by_cases c : G.front.MayHold j (.attempt a) ∧ W.desk.Waits j a
  swap
  · rw [if_neg c]; exact l
  rw [if_pos c]
  have hj : j ∉ C := (mem_sdiff.1 (b.locked j _ (.inr (.inr c.1.1))).1).2
  have o : Outside G.front a := by
    obtain ⟨K, e⟩ := Option.ne_none_iff_exists'.1 (b.chosen j _ c.1.1)
    exact ⟨K, e, fun m => c.1.2 ⟨c.1.1, K, e, m⟩⟩
  refine walk_seq ((walk_reads (walk_mild ν) (reads_rear h (fun _ => trivial) _ _) l).mono ?_)
  rintro ⟨⟨⟨⟨_, B⟩, _⟩, t⟩, u⟩ S l
  have more : Link C G.front (insert (j, a) W.desk.committed) u S := l.mono (fun _ _ e => e) (Set.subset_insert _ _)
  dsimp only
  split_ifs with y z
  · refine walk_seq (walk_seq (walk_op ⟨fits_draw l.2 c.2.2 hj o, False.elim, fun _ v => ?_⟩))
    have new : Link C G.front (insert (j, a) W.desk.committed) u (insert (.noise (centres C' G.front V a j), some (.noise j a), none) S) :=
      ⟨l.1, fun w m => m.elim (fun x => .inr (.inl ⟨j, a, by rw [x], Set.mem_insert _ _, hj, o⟩)) (more.2 w)⟩
    refine walk_seq ((walk_reads (walk_mild ν) (reads_each fun i => ?_) new).mono fun r S l => ?_)
    · split_ifs with m n
      · exact ⟨.inl ⟨i, Sym2.mem_mk_right _ _, n⟩, fun _ => trivial⟩
      · exact ⟨⟨fun ⟨k, e, d⟩ => by rcases Sym2.mem_iff.1 e with rfl | rfl; exacts [hj d, n d], o⟩, fun _ => trivial⟩
      · trivial
    · exact walk_map (walk_map (walk_op (walk_mild ν (.salt j a) _ _ trivial l)))
  · exact more
  · exact l

end RobustTables.Ahead.Merge

namespace RobustTables.Ahead
open Twins Merge
/-- The step `Merge`. -/
theorem merge_of (keeps : Keeps) (rm : Rematch) : Merge := fun p X C C' Q ε ν key α A test τ h t fine => by
  refine (good_eq rm ν C (pairs ν C) (left_pairs ν C) (right_pairs ν C) (fun _ => False) _ fun g => ?_).le
  refine (walk_caller C C' Q h (fun G W u S => Base C G.front W ∧ Link C G.front W.desk.committed u S)
    ⟨⟨fun j b y => (by rcases y with y | y | y <;> cases y), fun _ y => absurd rfl y, fun j b y => (by rcases y with y | y <;> cases y),
      nofun, nofun, nofun⟩, nofun, nofun⟩ (fun x s u S i => ?_) A test t).mono ?_
  · have k := keeps p X C C' Q ε τ h .late key x s fine i.1
    by_cases c : ∃ j a, x = .commit j a
    · obtain ⟨j, a, rfl⟩ := c
      exact (walk_ends (walk_commit ν j a s i.1 i.2) k).mono fun r S y => ⟨y.2.1, y.1.mono y.2.2.chosen fun _ e => e⟩
    · exact (walk_ends (walk_reads (walk_mild ν) (reads_mild x s fun j a e => c ⟨j, a, e⟩) i.2) k).mono fun r S y =>
        ⟨y.2.1, y.1.mono y.2.2.chosen y.2.2.committed⟩
  · rintro r S ⟨G, W, -, l⟩
    refine ⟨fun i => match i with | .noise .. | .pad .. | .wire .. => True | _ => False, fun w m => ?_, fun c => by cases c <;> exact id⟩
    rcases l.2 w m with ⟨i, e, -⟩ | ⟨j, a, e, -⟩ | ⟨a, y, e, -⟩
    · exact .inl ⟨i, e⟩
    · refine .inr fun i x => ?_
      simp only [e] at x; rcases x with x | x <;> cases x; trivial
    · refine .inr fun i x => ?_
      simp only [e] at x; rcases x with x | x <;> cases x <;> trivial

end RobustTables.Ahead
