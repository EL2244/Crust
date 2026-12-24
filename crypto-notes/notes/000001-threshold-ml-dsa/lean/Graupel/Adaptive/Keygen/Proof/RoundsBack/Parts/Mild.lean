import Graupel.Adaptive.Keygen.Proof.RoundsBack.Parts.Hidden
import Graupel.Adaptive.Keygen.Proof.Rounds.Lays
/-! # Which tags of the last echo have been read -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Part.Agree
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Echo PartyProg)
open Net (Seat Base Far World Opens Sim Ended string)
open Rounds (Joint Move Tag Calm tracked moves emit fell)
open Hidden
open scoped ENNReal
set_option exponentiation.threshold 512
variable {T N : ℕ} {J : Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {h : Seat N}
  {shown : J.KeyName → Prop}

/-! ## Runs -/
variable (h) in
/-- The code has a twin in the static game, so that no message of it carries the last echo. -/
def Mild (p : PartyProg (Base N) (Option (Net.Ends N))) : Prop := ∃ p', Sim (C := Net.rivals N h) (Ended (C := Net.rivals N h)) p p'
variable (h) in
def Waits (w : World N) : Prop := ∀ j, ∀ a ∈ w.runs j, ∀ e k, a.wait = some (e, k) →
  a.kept = none ∧ e ≠ some .final ∧ ∀ b y x, Mild h (k ⟨b, y, 0, x, 0, none⟩).run
def Kept (w : World N) (k : Seat N) (d : Net.Digest N) : Prop := ∃ b ∈ w.runs k, b.dg = d ∧ b.kept.isSome
/-- A step of run i of party j keeps the runs that have ended. -/
theorem after_spec {w : World N} (ok : Waits h w) {j i a} (run : (w.runs j)[i]? = some a) (live : a.kept = none) (d) {p} (mild : Mild h p) :
    ∀ y ∈ (Net.advance p (w.tape j)).support, Waits h (w.after j i d y).2 ∧ (∀ k x, Kept w k x → Kept (w.after j i d y).2 k x) ∧
      ∀ b ∈ ((w.after j i d y).2.runs j)[i]?, b.dg = d := fun y m => by
  obtain ⟨p', sim⟩ := mild
  have mem : (y.1, (0, 0, 1, 0)) ∈ (Net.aheadWith p).support := (PMF.mem_support_bind_iff ..).2 ⟨y.1,
    Net.advance_law p (w.tape j) ▸ (PMF.mem_support_map_iff ..).2 ⟨y, m, rfl⟩, (PMF.mem_support_map_iff ..).2 ⟨_, PMF.mem_support_uniformOfFintype _, rfl⟩⟩
  obtain ⟨b, step⟩ := Hidden.partner sim.law mem
  have put (a₂ : Net.Run N) (e) (dg : a₂.dg = d) (good : ∀ e k, a₂.wait = some (e, k) →
      a₂.kept = none ∧ e ≠ some .final ∧ ∀ b y x, Mild h (k ⟨b, y, 0, x, 0, none⟩).run) :
      let w' := World.put { w with tape := update w.tape j y.2 } j i a₂ e
      Waits h w' ∧ (∀ k x, Kept w k x → Kept w' k x) ∧ ∀ b ∈ (w'.runs j)[i]?, b.dg = d := by
    refine ⟨fun k b m => ?_, fun k x a => ?_, fun b m => ?_⟩
    · simp only [World.put] at m
      by_cases f : k = j
      · subst f; rw [update_self] at m
        exact (List.mem_or_eq_of_mem_set m).elim (ok k b) fun f => f ▸ good
      · rw [update_of_ne f] at m; exact ok k b m
    · obtain ⟨b, m₂, q⟩ := a
      refine ⟨b, ?_, q⟩
      simp only [World.put]
      by_cases f : k = j
      · subst f; rw [update_self]
        obtain ⟨n, at'⟩ := List.mem_iff_getElem?.1 m₂
        have ne : i ≠ n := by
          rintro rfl; cases run.symm.trans at'; rw [live] at q; exact nomatch q.2
        exact List.mem_iff_getElem?.2 ⟨n, (List.getElem?_set_ne ne).trans at'⟩
      · rwa [update_of_ne f]
    · simp only [World.put] at m
      rw [update_self, List.getElem?_set_self (List.getElem?_eq_some_iff.1 run).1] at m
      cases m; exact dg
  obtain ⟨(_ | k) | ⟨x, k⟩, l⟩ := y
  · exact put ⟨d, none, none⟩ none rfl nofun
  · exact put ⟨d, none, some k⟩ (some .final) rfl nofun
  rcases b with _ | ⟨x', k'⟩
  · exact step.elim
  refine put ⟨d, some (x.echo, k), none⟩ x.echo rfl fun e k₂ q => ?_
  cases q
  refine ⟨rfl, fun q => ?_, fun b y x => ⟨_, step.2 _ ⟨Net.body b, y, 0, Net.coins x, 0, none⟩ ⟨rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, by simp⟩⟩⟩
  rcases step.1.opens _ q with o | o | o <;> cases o

/-! ## Tags -/
variable (J) in
abbrev Sheet := Tab (Two (Wire.Cell.Ans J.late) fun _ : Tag J => Key)
variable (shown) in
/-- A tag of the last echo may be read once its sender has ended on this digest, or one of the two parties has fallen, or under a shown name. -/
def Free (w : World N) (C : Finset Party) (z : Tag J) : Prop :=
  z.2.1 = .final → z.2.2.1.party ∈ C ∨ z.2.2.2.1.party ∈ C ∨ Kept w z.2.2.1 z.2.2.2.2.1 ∨ shown z.1.1
def Only (S : Tag J → Prop) (Y : Sheet J) : Prop := ∀ z, Y (.inr z) ≠ none → S z
abbrev Asked (T : ℕ) (J : Joint N) (F : Primitives E) := Wire.Call J.late T N F ⊕ Rounds.Below J
/-- A call that reads no cell directly, and a tag of S alone. -/
def Allowed (S : Tag J → Prop) : Asked T J F → Prop | .inr (.inl (.inl _)) => False | .inr (.inl (.inr z)) => S z | _ => True
variable (loads c h) in
abbrev floor := Rounds.lower T J loads F c h
theorem only_step {S : Tag J → Prop} (x : Asked T J F) (a : Allowed S x) (u) (o : Only S u.2.1) : ∀ r ∈ (floor loads c h x u).support, Only S r.2.2.1 := fun r m => by
  obtain ⟨y, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  have step (z) (a : ∀ t, z = .inl (.inr t) → S t) (s) (o : Only S s.1) :
      ∀ r ∈ (Keygen.Links.both (Rounds.ground J) (Rounds.tossed J h false) z s).support, Only S r.2.1 := fun r m t q =>
    (both_step _ _ z s r m (.inr t)).elim (fun f => o t (f ▸ q)) fun f => a t f.1
  have cells {α : Type} (p : Wire.Code J.late α) : ∀ r ∈ (lawWith (Keygen.Links.both (Rounds.ground J) (Rounds.tossed J h false))
      (Rounds.cells J p) u.2).support, Only S r.2.1 := by
    rw [Rounds.cells, lawWith_via]
    exact lawWith_inv (Inv := fun s : Sheet J × Rounds.Pot J h => Only S s.1)
      (fun z s o r m => step (.inl (.inl z)) nofun s o r (by rwa [lawWith_call] at m)) p o
  rcases x with x | z
  · cases x
    case seat =>
      simp only [Rounds.within] at m'
      split_ifs at m'
      · obtain ⟨z, m₂, rfl⟩ := mem_lawWith_map.1 m'; exact cells _ z m₂
      · exact cells _ y m'
    all_goals exact cells _ y m'
  · obtain ⟨w, m₂, rfl⟩ := mem_lawWith_map.1 m'
    rw [lawWith_call] at m₂
    exact step z (by rintro t rfl; exact a) _ o w m₂
theorem calm_only {S : Tag J → Prop} {α : Type} {P : α → Prop} {p} (e : Calm (Allowed (T := T) (F := F) S) P p) (u) (o : Only S u.2.1) :
    ∀ r ∈ (lawWith (floor loads c h) p u).support, P r.1 ∧ Only S r.2.2.1 := by
  induction p generalizing u with
  | ret a => intro r m; rw [mem_lawWith_pure.1 m]; exact ⟨e, o⟩
  | draw l k ih => intro r m; obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b (e b) u o r m
  | ask x k ih =>
    intro r m; obtain ⟨y, m', m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact ih y.1 (e.2 _) y.2 (only_step x e.1 u o y m') r m
variable (s : Crs (Far N h))
theorem calm_tested {S : Tag J → Prop} (C l i e d x t) (a : ∀ j : Seat N, j.party ∉ C → ∀ n, S (n, e, j, i, d, x j)) :
    Calm (Allowed (T := T) (F := F) S) (fun _ => True) (Rounds.tested (Rounds.own T J F (string s)).tag C l i e d x t) :=
  .map (.each fun j => by split_ifs with q; exacts [⟨a j q.2 _, fun _ => trivial⟩, trivial]) fun _ => trivial
variable (h shown) in
/-- The runs are mild, and only free tags of the last echo have been read. -/
def Sane (u : Rounds.Front J × Finset Party) (Y : Sheet J) : Prop := Waits h u.1.world ∧ Only (Free shown u.1.world u.2) Y
theorem Only.mono {S S' : Tag J → Prop} {Y} (o : Only S Y) (i : ∀ z, S z → S' z) : Only S' Y := fun z q => i z (o z q)
theorem Free.mono {w w' : World N} {C C'} (a : ∀ k x, Kept w k x → Kept w' k x) (b : C ⊆ C') (z : Tag J) (f : Free shown w C z) : Free shown w' C' z :=
  fun q => (f q).imp (b ·) (Or.imp (b ·) (Or.imp_left (a _ _)))
theorem sub_fell (x : Move T J F) (r C) : C ⊆ fell x r C := by
  unfold fell; split; exacts [subset_insert .., Subset.rfl]
theorem moves_sane {C} (x : Move T J F) (u : Rounds.Front J) (y : Rounds.Left T J F h) (ok : Sane h shown (u, C) y.2.1)
    (look : ∀ z, x = .look z → shown z.1.1 ∨ z.2.2.1.party ∈ C ∨ z.2.2.2.1.party ∈ C) (pass : ∀ j i t, x = .pass j i t → Agreed u.world C j i) :
    ∀ r ∈ (lawWith (floor loads c h) (moves 1 (Rounds.own T J F (string s)) C x u) y).support, Sane h shown (r.1.2, C) r.2.2.1 := by
  have still {α : Type} {p : Prog _ _ (α × Rounds.Front J)} (e : Calm (Allowed (T := T) (F := F) (Free shown u.world C)) (·.2.world = u.world) p) :
      ∀ r ∈ (lawWith (floor loads c h) p y).support, Sane h shown (r.1.2, C) r.2.2.1 := fun r m => by
    obtain ⟨a, b⟩ := calm_only e y ok.2 r m
    exact ⟨a ▸ ok.1, by dsimp only; rw [a]; exact b⟩
  rcases x with x | j | ⟨j, i, ns⟩ | ⟨j, i, r, held, t, names⟩ | ⟨j, i, t⟩ | x | z | j | ⟨x, j⟩
  · rcases x with x | x | x | ⟨i, _ | _⟩ | x | x | _
    case order.begin => exact still (.elim rfl fun _ => ⟨trivial, fun _ => rfl⟩)
    case seat => exact still rfl
    all_goals exact still ⟨trivial, fun _ => rfl⟩
  · intro r m
    simp only [moves] at m
    split_ifs at m
    · rw [mem_lawWith_pure.1 m]; exact ok
    obtain ⟨x, m₁, rfl⟩ := mem_lawWith_map.1 m
    obtain ⟨m₂, e⟩ := mem_lawWith_sample.1 m₁
    clear m
    obtain ⟨z, m, f⟩ := (PMF.mem_support_map_iff ..).1 m₂
    replace f : (u.world.fresh j).after j _ [] z = x.1 := f
    have fresh : Waits h (u.world.fresh j) := fun k a m => by
      simp only [World.fresh] at m
      by_cases q : k = j
      · subst q; rw [update_self] at m
        exact (List.mem_append.1 m).elim (ok.1 k a) fun m => by rw [List.mem_singleton.1 m]; nofun
      · rw [update_of_ne q] at m; exact ok.1 k a m
    erw [Moulin.Engine.run_lift_bind] at m
    obtain ⟨a, b, -⟩ := after_spec fresh (j := j) (i := (u.world.runs j).length) (a := ⟨[], none, none⟩) (by simp [World.fresh]) rfl []
      ⟨_, (Net.transports N _ 0 s j).1⟩ z m
    rw [f] at a b
    refine ⟨a, e ▸ ok.2.mono (Free.mono (fun k d o => b k d ?_) Subset.rfl)⟩
    obtain ⟨o, m₃, q⟩ := o
    refine ⟨o, ?_, q⟩
    simp only [World.fresh]
    by_cases q : k = j
    · subst q; rw [update_self]; exact List.mem_append_left _ m₃
    · rwa [update_of_ne q]
  · exact still (.ite rfl (.bind ⟨trivial, fun _ => trivial⟩ fun _ => .bind ⟨trivial, fun _ => trivial⟩ fun _ =>
      .bind ⟨trivial, fun _ => trivial⟩ fun _ => Eq.refl u.world))
  · intro o m
    simp only [moves] at m
    rcases run : (u.world.runs j)[i]? with _ | a
    · rw [run] at m; rw [mem_lawWith_pure.1 m]; exact ok
    rcases wait : a.wait with _ | ⟨e, k⟩
    · simp only [run, wait, Option.bind_some, Option.bind_none, Option.elim_none] at m; rw [mem_lawWith_pure.1 m]; exact ok
    rcases q : (u.lines j i).nonces with _ | ns
    · simp only [run, wait, q, Option.bind_some, Option.map_none, Option.elim_none] at m; rw [mem_lawWith_pure.1 m]; exact ok
    simp only [run, wait, q, Option.bind_some, Option.map_some, Option.elim_some] at m
    obtain ⟨live, plain, mild⟩ := ok.1 j a (List.mem_of_getElem? run) e k wait
    split_ifs at m
    · rw [mem_lawWith_pure.1 m]; exact ok
    all_goals
      obtain ⟨y₁, m₁, m⟩ := mem_lawWith_seq.1 m
      have o₁ := (calm_only (S := Free shown u.world C) (P := fun _ => True) (by
        cases e
        exacts [trivial, calm_tested s _ _ _ _ _ _ _ fun _ _ _ f => (plain (congrArg some f)).elim]) y ok.2 y₁ m₁).2
      split_ifs at m
      swap
      · rw [mem_lawWith_pure.1 m]; exact ⟨ok.1, o₁⟩
      obtain ⟨y₂, m₂, m⟩ := mem_lawWith_seq.1 m
      have o₂ := (fun e => (calm_only (S := Free shown u.world C) (P := fun _ => True) e _ o₁ y₂ m₂).2)
        (.elim trivial fun _ => ⟨trivial, fun _ => trivial⟩)
      obtain ⟨_ | x, y₂⟩ := y₂
      · rw [mem_lawWith_pure.1 m]; exact ⟨ok.1, o₂⟩
      obtain ⟨y₃, m₃, m⟩ := mem_lawWith_seq.1 m
      obtain ⟨m₃, e₃⟩ := mem_lawWith_sample.1 m₃
      rw [Net.goes, wait] at m₃
      obtain ⟨z, m₃, f⟩ := (PMF.mem_support_map_iff ..).1 m₃
      replace f : u.world.after j i _ z = y₃.1 := f
      obtain ⟨a₁, a₂, a₃⟩ := after_spec (w := u.world) ok.1 run live _ (mild _ _ _) z m₃
      rw [f] at a₁ a₂ a₃
      obtain ⟨b₁, b₂⟩ := calm_only (S := Free shown y₃.1.2 C) (P := (·.2.world = y₃.1.2)) (by
        unfold emit
        refine .bind (.elim trivial fun _ => ⟨trivial, fun _ => trivial⟩) fun x => .bind ?_ fun _ => rfl
        rcases at' : (y₃.1.2.runs j)[i]? with _ | b
        · trivial
        simp only [Option.bind_some]
        by_cases kept : b.kept.isSome
        · rw [if_pos kept]
          exact .each fun _ => .ite ⟨fun _ => .inr (.inr (.inl ⟨b, List.mem_of_getElem? at', a₃ b at', kept⟩)), fun _ => trivial⟩ trivial
        rw [if_neg kept]
        rcases w' : b.wait with _ | ⟨_ | e', k'⟩
        · trivial
        · trivial
        exact .each fun _ => .ite ⟨fun f => ((a₁ j b (List.mem_of_getElem? at') _ _ w').2.1 (congrArg some f)).elim, fun _ => trivial⟩ trivial)
        _ (e₃ ▸ o₂.mono (Free.mono a₂ Subset.rfl)) o m
      exact ⟨b₁ ▸ a₁, by dsimp only; rw [b₁]; exact b₂⟩
  · obtain ⟨a, run, all⟩ := pass j i t rfl
    refine still ?_
    simp only [moves, show (u.world.runs j)[i]? = some a from run, Option.bind_some]
    cases a.kept
    · rfl
    exact .ite rfl (.bind (calm_tested s _ _ _ _ _ _ _ fun k l _ _ => .inr (.inr (.inl (all k l)))) fun _ => .ite rfl ⟨trivial, fun _ => rfl⟩)
  · exact still ⟨trivial, fun _ => rfl⟩
  · exact still (.ite ⟨fun _ => (look z rfl).elim (fun a => .inr (.inr (.inr a))) (Or.imp_right .inl), fun _ => rfl⟩ rfl)
  · exact still rfl
  · exact still (.ite ⟨trivial, fun _ => rfl⟩ rfl)

/-! ## Names -/
variable (shown) in
/-- No run holds a shown name for an honest peer. -/
def Plain (u : Rounds.Front J) (C : Finset Party) : Prop := ∀ j i (k : Seat N), k ≠ j → k.party ∉ C → ¬ shown ((u.lines j i).names k.party)
theorem Plain.put {u : Rounds.Front J} {C} (e : Plain shown u C) (w j i) {l : Rounds.Line J}
    (a : ∀ k : Seat N, k ≠ j → k.party ∉ C → ¬ shown (l.names k.party)) : Plain shown (u.put w j i l) C := fun j' i' => by
  simp only [Rounds.Front.put]
  by_cases p : j' = j
  · subst p; rw [update_self]
    by_cases q : i' = i
    · subst q; rw [update_self]; exact a
    · rw [update_of_ne q]; exact e _ _
  · rw [update_of_ne p]; exact e _ _
theorem moves_plain {Q : Type} {R : Q → Type} (P : Rounds.Parts T J F R) {C} (x : Move T J F) {u : Rounds.Front J} (e : Plain shown u C)
    (fit : Fitting T F J shown C x) : Leaves (fun r => Plain shown r.2 C) (moves 1 P C x u) := by
  have all {α β : Type} {p : Prog Q R α} {f : α → Prog Q R (β × Rounds.Front J)} (k : ∀ a, Leaves (fun r => Plain shown r.2 C) (f a)) :
      Leaves (fun r => Plain shown r.2 C) (p >>= f) := Hop.leaves_bind (Hop.leaves_true _) fun a _ => k a
  rcases x with x | j | ⟨j, i, ns⟩ | ⟨j, i, r, held, t, names⟩ | ⟨j, i, t⟩ | x | z | j | ⟨x, j⟩
  · rcases x with x | x | x | ⟨i, _ | _⟩ | x | x | _
    case order.begin => simp only [moves]; cases u.went i; exacts [e, all fun _ => e]
    case seat => exact e
    all_goals exact all fun _ => e
  · simp only [moves]; split_ifs; exacts [e, all fun _ => e.put _ _ _ (e j _)]
  · simp only [moves]; split_ifs; exacts [e, all fun _ => all fun _ => all fun _ => e.put _ _ _ (e j _)]
  · simp only [moves]
    generalize Option.bind _ _ = o
    rcases o with _ | ⟨a, x, ns⟩
    · exact e
    simp only [Option.elim_some]
    split_ifs
    · exact e
    all_goals
      refine all fun ok => ?_
      split_ifs
      swap
      · exact e
      refine all fun y => ?_
      cases y
      · exact e
      exact all fun _ => all fun _ => all fun _ => e.put _ _ _ (by first | exact fit | exact e j _)
  · simp only [moves]
    generalize Option.bind _ _ = o
    rcases o with _ | ⟨a, k⟩
    · exact e
    simp only [Option.elim_some]
    split_ifs
    · exact e
    refine all fun ok => ?_
    split_ifs
    exacts [all fun _ => e, e]
  · exact all fun _ => e
  · simp only [moves]; split_ifs; exacts [all fun _ => e, e]
  · exact e
  · simp only [moves]; split_ifs; exacts [all fun _ => e, e]
end Graupel.Adaptive.Keygen.RoundsBack.Part.Agree
