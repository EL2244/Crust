import Graupel.Adaptive.Keygen.Proof.ManyRounds.ByRunsTools
/-! # The guess among runs: which tags of the last echo have been read -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyRounds.ByRuns
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Echo)
open Net (Seat Base Far World string)
open Rounds (Joint Tag Calm emit bottom)
open scoped ENNReal
set_option exponentiation.threshold 512
variable {T N n Q : ℕ} {J : Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {h : Seat N}
  {shown : J.KeyName → Prop}

variable (J) in
abbrev Sheet := Tab (Two (Wire.Cell.Ans J.late) fun _ : Tag J => Key)
/-- Party k has a run whose nonces the first reply of d lists. -/
def Made (u : Rounds.Front J) (k : Seat N) (d : Net.Digest N) : Prop := ∃ i s, (u.lines k i).nonces = some s ∧ d.getLast?.map (·.nonces) = some s
variable (shown) in
/-- A tag of the last echo may be read for such a run of its sender, once one of the two parties has fallen, or under a shown name. -/
def Free (u : Rounds.Front J) (C : Finset Party) (z : Tag J) : Prop :=
  z.2.1 = .final → z.2.2.1.party ∈ C ∨ z.2.2.2.1.party ∈ C ∨ Made u z.2.2.1 z.2.2.2.2.1 ∨ shown z.1.1
def Only (S : Tag J → Prop) (Y : Sheet J) : Prop := ∀ z, Y (.inr z) ≠ none → S z
abbrev Asked (T : ℕ) (J : Joint N) (F : Primitives E) := Among T J F ⊕ Rounds.Below J
def Allowed (S : Tag J → Prop) : Asked T J F → Prop | .inr (.inl (.inr z)) => S z | _ => True
theorem only_step {S : Tag J → Prop} (x : Asked T J F) (a : Allowed S x) (u : Low T J F) (o : Only S u.2.1) :
    ∀ r ∈ (truly T J loads F Q x u).support, Only S r.2.2.1 := fun r m => by
  obtain ⟨y, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  have step (z) (a : ∀ t, z = .inl (.inr t) → S t) (s) (o : Only S s.1) : ∀ r ∈ (bottom J z s).support, Only S r.2.1 := fun r m t q =>
    (both_step _ _ z s r m (.inr t)).elim (fun f => o t (f ▸ q)) fun f => a t f.1
  rcases x with x | z
  · rw [below, Rounds.cells, lawWith_via] at m'
    exact lawWith_inv (Inv := fun s : Sheet J × _ => Only S s.1)
      (fun z s o r m => step (.inl (.inl z)) nofun s o r (by rwa [lawWith_call] at m)) _ o y m'
  · obtain ⟨w, m₂, rfl⟩ := mem_lawWith_map.1 m'
    rw [lawWith_call] at m₂
    exact step z (by rintro t rfl; exact a) _ o w m₂
theorem calm_only {S : Tag J → Prop} {α : Type} {P : α → Prop} {p} (e : Calm (Allowed (T := T) (F := F) S) P p) (u : Low T J F) (o : Only S u.2.1) :
    ∀ r ∈ (lawWith (truly T J loads F Q) p u).support, P r.1 ∧ Only S r.2.2.1 := by
  induction p generalizing u with
  | ret a => intro r m; rw [mem_lawWith_pure.1 m]; exact ⟨e, o⟩
  | draw l k ih => intro r m; obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b (e b) u o r m
  | ask x k ih =>
    intro r m; obtain ⟨y, m', m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact ih y.1 (e.2 _) y.2 (only_step x e.1 u o y m') r m
variable (s : Crs (Far N h))
theorem calm_tested {S : Tag J → Prop} (C l i e d x t) (a : ∀ j : Seat N, j ≠ i → j.party ∉ C → ∀ n, S (n, e, j, i, d, x j)) :
    Calm (Allowed (T := T) (F := F) S) (fun _ => True) (Rounds.tested (own T J F (string s)).tag C l i e d x t) :=
  .map (.each fun j => by split_ifs with q; exacts [⟨a j q.1 q.2 _, fun _ => trivial⟩, trivial]) fun _ => trivial
theorem Only.mono {S S' : Tag J → Prop} {Y} (o : Only S Y) (i : ∀ z, S z → S' z) : Only S' Y := fun z q => i z (o z q)
theorem Free.mono {u u' : Rounds.Front J} {C C'} (a : Keeps u u') (b : C ⊆ C') (z : Tag J) (f : Free shown u C z) : Free shown u' C' z :=
  fun q => (f q).imp (b ·) (Or.imp (b ·) (Or.imp_left fun ⟨i, s, e, g⟩ => ⟨i, s, a _ _ _ e, g⟩))
theorem early_sane {C} (x : Rounds.Move T J F) (u : Rounds.Front J) (y : Low T J F) (ok : Fine n h u) (o : Only (Free shown u C) y.2.1)
    (late : ∀ z, x ≠ .late z) (pass : ∀ j i t, x ≠ .pass j i t) (look : ∀ z, x = .look z → shown z.1.1 ∨ z.2.2.1.party ∈ C ∨ z.2.2.2.1.party ∈ C) :
    ∀ r ∈ (lawWith (truly T J loads F Q) (Rounds.moves n (own T J F (string s)) C x u) y).support,
      Fine n h r.1.2 ∧ Keeps u r.1.2 ∧ Only (Free shown r.1.2 C) r.2.2.1 := by
  have stay {Y : Sheet J} (o : Only (Free shown u C) Y) : Fine n h u ∧ Keeps u u ∧ Only (Free shown u C) Y := ⟨ok, fun _ _ _ => id, o⟩
  have still {α : Type} {p : Prog _ _ (α × Rounds.Front J)} (e : Calm (Allowed (T := T) (F := F) (Free shown u C)) (·.2 = u) p) :
      ∀ r ∈ (lawWith (truly T J loads F Q) p y).support, Fine n h r.1.2 ∧ Keeps u r.1.2 ∧ Only (Free shown r.1.2 C) r.2.2.1 := fun r m => by
    obtain ⟨a, b⟩ := calm_only e y o r m
    rw [a]; exact stay b
  rcases x with x | j | ⟨j, i, ns⟩ | ⟨j, i, r, held, t, names⟩ | ⟨j, i, t⟩ | x | z | j | ⟨x, j⟩
  · exact absurd rfl (late x)
  · intro r m
    simp only [Rounds.moves] at m
    split_ifs at m with room
    · rw [mem_lawWith_pure.1 m]; exact stay o
    obtain ⟨x, m₁, rfl⟩ := mem_lawWith_map.1 m
    obtain ⟨m₂, e⟩ := mem_lawWith_sample.1 m₁
    clear m
    obtain ⟨z, m, f⟩ := (PMF.mem_support_map_iff ..).1 m₂
    replace f : (u.world.fresh j).after j _ [] z = x.1 := f
    have fresh : Waits h (u.world.fresh j) := fun k a m => by
      simp only [World.fresh] at m
      by_cases q : k = j
      · subst q; rw [update_self] at m
        exact (List.mem_append.1 m).elim (ok.waits k a) fun m => by rw [List.mem_singleton.1 m]; nofun
      · rw [update_of_ne q] at m; exact ok.waits k a m
    erw [Moulin.Engine.run_lift_bind] at m
    obtain ⟨a, b, dg, runs⟩ := after_spec fresh j (u.world.runs j).length [] ⟨_, (Net.transports N _ 0 s j).1⟩ z m
    rw [f] at a runs
    simp only [World.fresh, update_self, update_idem] at runs
    obtain ⟨g, k⟩ := ok.put (i := (u.world.runs j).length) (l := { u.lines j (u.world.runs j).length with first := x.1.1.getD {} }) a runs
      (fun i' c ne q => by
        rw [List.getElem?_set_ne (Ne.symm ne)] at q
        have lt := (List.getElem?_eq_some_iff.1 q).1
        rw [List.length_append, List.length_singleton] at lt
        rwa [List.getElem?_append_left (by omega)] at q) (by simp) (by simp; omega) (fun _ => id)
      (fun s e => absurd (ok.named j _ s e).2 (lt_irrefl _)) fun c q ne => by
        rw [List.getElem?_set_self (by simp)] at q
        cases q; exact absurd dg ne
    exact ⟨g, k, e ▸ o.mono (Free.mono k Subset.rfl)⟩
  · intro r m
    simp only [Rounds.moves] at m
    split_ifs at m with q
    · rw [mem_lawWith_pure.1 m]; exact stay o
    simp only [not_or, not_not, not_le] at q
    have none : (u.lines j i).nonces = none := by simpa using q.2.1
    obtain ⟨a, b⟩ := (fun e => calm_only (S := Free shown u C) (P := fun r : Option (Rounds.Message N) × Rounds.Front J =>
      ∃ x, r.2 = u.put u.world j i { u.lines j i with nonces := ns, listed := x }) e y o r m)
      ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨_, rfl⟩⟩⟩⟩
    obtain ⟨x, a⟩ := a
    obtain ⟨g, k⟩ := ok.put (i := i) (l := { u.lines j i with nonces := ns, listed := x }) ok.waits (update_eq_self j _).symm (fun _ _ _ => id) le_rfl
      (ok.few j) (fun s e => nomatch none.symm.trans e) (fun s e => Option.some.inj e ▸ ⟨q.2.2.1, q.2.2.2⟩) fun c at' ne => by
        have := (ok.first j i c at' ne).trans none
        rw [Option.map_eq_none_iff, List.getLast?_eq_none_iff] at this
        exact absurd this ne
    rw [a]; exact ⟨g, k, b.mono (Free.mono k Subset.rfl)⟩
  · intro v m
    simp only [Rounds.moves] at m
    rcases run : (u.world.runs j)[i]? with _ | a
    · rw [run] at m; rw [mem_lawWith_pure.1 m]; exact stay o
    rcases wait : a.wait with _ | ⟨e, k⟩
    · simp only [run, wait, Option.bind_some, Option.bind_none, Option.elim_none] at m; rw [mem_lawWith_pure.1 m]; exact stay o
    rcases q : (u.lines j i).nonces with _ | ns
    · simp only [run, wait, q, Option.bind_some, Option.map_none, Option.elim_none] at m; rw [mem_lawWith_pure.1 m]; exact stay o
    simp only [run, wait, q, Option.bind_some, Option.map_some, Option.elim_some] at m
    obtain ⟨plain, mild⟩ := ok.waits j a (List.mem_of_getElem? run) e k wait
    have head : (({ r with nonces := if a.dg = [] then ns else r.nonces } : Net.Heard N) :: a.dg).getLast?.map (·.nonces) = some ns := by
      by_cases z : a.dg = []
      · rw [z, if_pos rfl]; rfl
      · rw [List.getLast?_cons_of_ne_nil z]; exact (ok.first j i a run z).trans q
    generalize (if a.dg = [] then ns else r.nonces) = ns' at m head
    generalize (if a.dg = [] then names else (u.lines j i).names) = names' at m
    split_ifs at m
    · rw [mem_lawWith_pure.1 m]; exact stay o
    obtain ⟨y₁, m₁, m⟩ := mem_lawWith_seq.1 m
    have o₁ := (calm_only (S := Free shown u C) (P := fun _ => True) (by
      cases e
      exacts [trivial, calm_tested s _ _ _ _ _ _ _ fun _ _ _ _ f => (plain (congrArg some f)).elim]) y o y₁ m₁).2
    split_ifs at m
    swap
    · rw [mem_lawWith_pure.1 m]; exact stay o₁
    obtain ⟨y₂, m₂, m⟩ := mem_lawWith_seq.1 m
    have o₂ := (fun e => (calm_only (S := Free shown u C) (P := fun _ => True) e _ o₁ y₂ m₂).2) (.elim trivial fun _ => ⟨trivial, fun _ => trivial⟩)
    obtain ⟨_ | x, y₂⟩ := y₂
    · rw [mem_lawWith_pure.1 m]; exact stay o₂
    obtain ⟨y₃, m₃, m⟩ := mem_lawWith_seq.1 m
    obtain ⟨m₃, e₃⟩ := mem_lawWith_sample.1 m₃
    rw [Net.goes, wait] at m₃
    obtain ⟨z, m₃, f⟩ := (PMF.mem_support_map_iff ..).1 m₃
    replace f : u.world.after j i _ z = y₃.1 := f
    obtain ⟨a₁, b, dg, runs⟩ := after_spec (w := u.world) ok.waits j i _ (mild _ _ _) z m₃
    rw [f] at a₁ runs
    have lt := (List.getElem?_eq_some_iff.1 run).1
    obtain ⟨⟨x', b₁⟩, b₂⟩ := calm_only (S := Free shown u C) (P := fun r => ∃ x, r.2 = u.put y₃.1.2 j i ⟨(u.lines j i).first, some ns, names', x⟩) (by
      unfold emit
      refine .bind (.elim trivial fun _ => ⟨trivial, fun _ => trivial⟩) fun x => .bind ?_ fun _ => ⟨_, rfl⟩
      exact .elim trivial fun _ => .each fun _ => .ite ⟨fun _ => .inr (.inr (.inl ⟨i, ns, q, head⟩)), fun _ => trivial⟩ trivial) _ (e₃ ▸ o₂) v m
    obtain ⟨g, k⟩ := ok.put (i := i) (l := ⟨(u.lines j i).first, some ns, names', x'⟩) a₁ runs
      (fun i' c ne w => by rwa [List.getElem?_set_ne (Ne.symm ne)] at w) (by simp) (by simpa using ok.few j) (fun s e => q.symm.trans e)
      (fun s e => Option.some.inj e ▸ ⟨(ok.named j i ns q).1, by simpa using lt⟩) fun c w _ => by
        rw [List.getElem?_set_self lt] at w
        cases w; rw [dg]; exact head
    rw [b₁]; exact ⟨g, k, b₂.mono (Free.mono k Subset.rfl)⟩
  · exact absurd rfl (pass j i t)
  · exact still ⟨trivial, fun _ => rfl⟩
  · exact still (.ite ⟨fun _ => (look z rfl).elim (.inr <| .inr <| .inr ·) (Or.imp_right .inl), fun _ => rfl⟩ rfl)
  · exact still rfl
  · exact still (.ite ⟨trivial, fun _ => rfl⟩ rfl)
omit s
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
theorem moves_plain {Q : Type} {R : Q → Type} (P : Rounds.Parts T J F R) {C} (x : Rounds.Move T J F) {u : Rounds.Front J} (e : Plain shown u C)
    (fit : Fitting T J F shown C (.early x)) : Leaves (fun r => Plain shown r.2 C) (Rounds.moves n P C x u) := by
  have all {α β : Type} {p : Prog Q R α} {f : α → Prog Q R (β × Rounds.Front J)} (k : ∀ a, Leaves (fun r => Plain shown r.2 C) (f a)) :
      Leaves (fun r => Plain shown r.2 C) (p >>= f) := Hop.leaves_bind (Hop.leaves_true _) fun a _ => k a
  rcases x with x | j | ⟨j, i, ns⟩ | ⟨j, i, r, held, t, names⟩ | ⟨j, i, t⟩ | x | z | j | ⟨x, j⟩
  · rcases x with x | x | x | ⟨i, _ | _⟩ | x | x | _
    case order.begin => simp only [Rounds.moves]; cases u.went i; exacts [e, all fun _ => e]
    case seat => exact e
    all_goals exact all fun _ => e
  · simp only [Rounds.moves]; split_ifs; exacts [e, all fun _ => e.put _ _ _ (e j _)]
  · simp only [Rounds.moves]; split_ifs; exacts [e, all fun _ => all fun _ => all fun _ => e.put _ _ _ (e j _)]
  · simp only [Rounds.moves]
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
  · simp only [Rounds.moves]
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
  · simp only [Rounds.moves]; split_ifs; exacts [all fun _ => e, e]
  · exact e
  · simp only [Rounds.moves]; split_ifs; exacts [all fun _ => e, e]
end Graupel.Adaptive.Keygen.ManyRounds.ByRuns
