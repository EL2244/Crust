import Seed.Witness.PhaseControls
/-! # Runs with no deadline: a member waits, follows the decisions from a wait, and catches up at the replay -/
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace Seed.Phase.Game
open Seed.Witness Core Classical Finset Common
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ} {α : Type}
  {w : Game F A K G Col I V Dg Tl Root k f} [Fintype V] [Fintype Col] [Fintype F] [Fintype K] [Fintype G]
  [Nonempty G] [Fintype I] [Fintype Tl] {z : w.Draws} {σ : w.State} {n : w.τ.Name} {m : Member F w.τ} {j : F}

theorem catchUp_stop {x : Inbox F w.τ} (ht : ¬ w.plan.timely) (h1 : m.joins = none) (hd : ∀ i, x.1 .decide i = none)
    (h2 : ∃ j ∈ active w.plan m, joinsIn w.plan m (under x (.name (nameOf w.plan m))).1 j = none) :
    catchUp w.plan m x = note w.plan m x (.name (nameOf w.plan m)) .join := by
  unfold catchUp
  simp only [note_idle hd]
  rw [show late w.plan m x (.name (nameOf w.plan m)) .join = _ from if_pos (.inl ht)]
  exact if_pos ⟨h1, .inr h2⟩
def some_on (S : Finset F) (p : F → Post F w.τ) : w.Board := fun i => if i ∈ S then some (p i) else none
theorem of_some_on {S p i u} (e : some_on (w := w) S p i = some u) : i ∈ S ∧ u = p i :=
  let ⟨a, b⟩ := Option.ite_none_right_eq_some.1 e; ⟨a, (Option.some.inj b).symm⟩
theorem results_on {S : Finset F} {Y Y0} {x : Step → F → Option (Got F w.τ)} (hl : w.Live) (h : active w.plan m =
    w.act n)
    (hS : S ⊆ w.act n) (hc : 2 * f < #S) (hx : x .gather = plain .gather (some_on S (pGather z n Y Y0)) j .gather) :
    w.plan.decCol none (resultsIn w.plan m x) = some (colAt Y0) :=
  decode_eq (hl.sound.2 none) (hl.cols none) (low_colAt Y0) hc fun i => by
    rw [resultsIn, h, hx]
    by_cases c : i ∈ S
    · simp only [plain, some_on, if_true, if_pos c, if_pos (hS c)]; rfl
    · simp [plain, some_on, c]
end Seed.Phase.Game

namespace Seed.Witness.Phase
open Classical Finset Common Seed.Phase Seed.Phase.Game Seed.Phase.Core Seed.Keys
local instance (priority := high) decWait : DecidableEq Zp := fun a b => propDecidable (a = b)
abbrev slow : Toy := toy ∅ 1 false
abbrev n₀ : slow.τ.Name := (0, ∅)
theorem all_act : slow.act n₀ = four := act_none ∅ 1 0

/-! ## A void batch -/
def joins (i : Zp) : Post Zp slow.τ := if i = 4 then lone (.name n₀) (.malformed .join false) else pJoin n₀ i
abbrev voids : slow.Board := only {2, 3, 4} (some (lone (.name n₀) (.decide none)))
abbrev seeds : slow.Board := only {1, 2, 3} (some (lone (.name n₀) (.reveal ())))
def one : List Zp := ({1} : Finset Zp).toList
/-- Party 4 is corrupt and posts a malformed join. Party 1 lacks two joins, then gets three voids, then the seeds, and
then the seeds with the joins. The program says whether party 1 first posted nothing and then its seed. -/
def waiting : slow.Adversary Prop :=
  .ask (.corrupt 4) fun _ => relay {1, 2, 3} .join (fun _ => none) (fun _ => none) fun _ =>
    stage (give .join (some_on {1, 3} joins)) one (fun _ => none) fun P =>
      relay {2, 3} .join (some_on four joins) (fun _ => none) fun _ => stage (give .decide voids) one (fun _ => none)
        fun Q => relay {2, 3} .decide voids (fun _ => none) fun _ => stage (give .reveal seeds) one (fun _ => none)
          fun _ => stage (both .join (some_on four joins) .reveal seeds) one (fun _ => none) fun _ =>
            .ret (P 1 = none ∧ Q 1 = some (lone (.name n₀) (.reveal ())))
structure Idle (s : Step) (m : Member Zp slow.τ) : Prop where
  name : nameOf slow.plan m = n₀
  last : m.last = some s
  went : m.went = false
  seen : m.seen .join = fun i => (some_on {1, 3} joins i).map fun u => (u.1, u.2.1)
  twice : m.twice = ∅
  joins : m.joins = none
theorem joins_name (i) : (joins i).1 = .name n₀ := by unfold joins; split_ifs <;> rfl
theorem joins_step (i) : (joins i).2.1.step = .join := by unfold joins; split_ifs <;> rfl

/-- With no deadline, party 1 waits, shows its seed on T voids without a decision of its own, waits at the replay for a
join that has not come, and names party 4 once the late joins are there. -/
theorem waits_and_catches_up : play true waiting (fun b _ σ => b ∧
    σ.mem 1 = { batch := 1, out := {4}, found := some ({4}, {4}) }) = 1 := play_one fun z => by
  obtain ⟨n12, n13, n14, n23, n24, n34⟩ := apart
  have nt : ¬ slow.plan.timely := Bool.false_ne_true
  have act : ∀ {m : Member Zp slow.τ}, nameOf slow.plan m = n₀ → active slow.plan m = four := fun h =>
    (congrArg slow.act h).trans all_act
  have e : step z slow.init true (.corrupt 4) = { corrupt := {4}, exposed := {4} } := by
    simp only [step]
    rw [if_neg (by simp [toy]), if_pos ⟨in_four.2.2.2.1, by simp [toy]⟩]
    rfl
  generalize hσ : step z slow.init true (.corrupt 4) = σ₀ at e
  have x4 : 4 ∈ σ₀.exposed := by rw [e]; exact mem_singleton_self _
  have s1 : ({1} : Finset Zp) ⊆ {1, 2, 3} := by simp
  have s2 : ({2, 3} : Finset Zp) ⊆ {1, 2, 3} := by simp
  have o2 : ∀ j ∈ ({2, 3} : Finset Zp), j ∉ ({1} : Finset Zp) := by simp [n12.symm, n13.symm]
  have o1 : (1 : Zp) ∉ ({2, 3} : Finset Zp) := by simp [n12, n13]
  obtain ⟨σ₁, l1, -, c1, f1, q1, p1, -, r1⟩ := quiet_runs (z := z) (σ := σ₀) (n := n₀) (α := Prop) (S := {1, 2, 3})
    (give .join fun _ => none) (fun _ m => m = { out := ∅, last := some .join }) (fun j => some (pJoin n₀ j))
    (by rw [e]; exact ⟨rfl, rfl⟩) (fun j hj => by
      rw [e]
      refine ⟨mem_four.2 ?_, notMem_empty _, ?_, notMem_empty _⟩ <;> simp at hj ⊢ <;>
        rcases hj with rfl | rfl | rfl <;> simp [*]) (fun j hj => filtered_give (σ := σ₀) nofun)
    (fun j hj => ⟨_, by rw [e]; exact round_join (n := n₀) rfl rfl rfl (by decide) (by simp) (all_act ▸ mem_four.2 (by
      simp at hj; rcases hj with rfl | rfl | rfl <;> simp)) _, rfl⟩) fun _ _ a => a ▸ rfl
  have sj : ∀ {S : Finset Zp} {τ : slow.State}, S ⊆ four → σ₁.log ⊆ τ.log → τ.exposed = σ₀.exposed → ∀ i u,
      some_on S joins i = some u → u.2.1.step = .join ∧ Sig τ i u.1 u.2.1 := fun hS a b i u c => by
    obtain ⟨hi, rfl⟩ := of_some_on c
    refine ⟨joins_step i, ?_⟩
    by_cases d : i = 4
    · exact .inl (by rw [b, d]; exact x4)
    · rw [joins, if_neg d]
      exact .inr (a (p1 i (by simpa [d] using mem_four.1 (hS hi)) _ rfl))
  have vj : ∀ (S : Finset Zp) j, (under (give .join (some_on S joins) j) (.name n₀)).1 = plain .join (some_on S joins)
      j :=
    fun S j => under_give (fun i u c => by rw [(of_some_on c).2, joins_name]) j
  have vj' : ∀ (S : Finset Zp) j, (view slow.plan { out := ∅, last := some .join } (give .join (some_on S joins) j)).1 =
      plain .join (some_on S joins) j := fun S j => view_give (fun i u c => by rw [(of_some_on c).2, joins_name]; rfl) j
  have a0 : active slow.plan { out := ∅, last := some .join } = four := act rfl
  obtain ⟨σ₂, l2, -, c2, -, q2, -, -, r2⟩ := quiet_runs (z := z) (n := n₀) (α := Prop) (S := {1})
    (give .join (some_on {1, 3} joins)) (fun _ => Idle .join) (fun _ => none) c1 (fun j hj => f1 j (s1 hj))
    (fun j hj => filtered_give (sj (by simp [insert_subset_iff, in_four]) (List.Subset.refl _) l1.same.2.2.1))
    (fun j hj => by
      rw [q1 j (s1 hj), round_wait (vj' _ j) rfl rfl nt ⟨2, a0 ▸ in_four.2.1, by simp [plain, some_on, n12.symm, n23]⟩]
      refine ⟨noteAt slow.plan { out := ∅, last := some .join } (give .join (some_on {1, 3} joins) j) .join, ?_, rfl,
          rfl,
        rfl, ?_, ?_, rfl⟩
      · unfold follow
        rw [if_neg (by simp [votes, plain, slow, toy, Core.plan])]
        rfl
      · funext i
        refine (seen_note _ _ (.name n₀) .join i).trans ?_
        rw [vj, a0]
        by_cases c : i ∈ ({1, 3} : Finset Zp)
        · have : i ∈ four := by simp at c; rcases c with rfl | rfl <;> simp [in_four]
          simp [plain, some_on, c, this, joins_name]
        · simp [plain, some_on, c]
      · simp [note, under, give]) fun _ _ a => a.went
  have x2 := l2.same.2.2.1.trans l1.same.2.2.1
  have fr : ∀ {τ τ' : slow.State} {S}, Onward z n₀ S τ τ' → (∀ j ∈ ({1, 2, 3} : Finset Zp), Free τ j) →
      ∀ j ∈ ({1, 2, 3} : Finset Zp), Free τ' j := fun l a j hj => by have := a j hj; rwa [Free, l.same.1, l.same.2.1]
  have f2 := fr l2 f1
  obtain ⟨σ₃, l3, -, c3, -, q3, p3, -, r3⟩ := quiet_runs (z := z) (n := n₀) (α := Prop) (S := {2, 3})
    (give .join (some_on four joins)) (fun _ m => nameOf slow.plan m = n₀ ∧ m.last = some .decide ∧ m.went = false)
    (fun _ => some (lone (.name n₀) (.decide none))) c2 (fun j hj => f2 j (s2 hj))
    (fun j hj => filtered_give (sj Subset.rfl l2.log x2)) (fun j hj => by
      rw [l2.mem j (o2 j hj), q1 j (s2 hj)]
      refine Turns.intro (round_void (vj' _ j) rfl (.inr fun ⟨i, hi, a⟩ => ?_)
        ⟨4, a0 ▸ in_four.2.2.2.1, by simp [joinsIn, plain, some_on, in_four, joins, lone]⟩) rfl ⟨rfl, rfl, rfl⟩
      rw [a0] at hi
      by_cases d : i = 4 <;> simp [plain, some_on, hi, joins, d, lone, pJoin, in_four] at a) fun _ _ a => a.2.2
  have x3 := l3.same.2.2.1.trans x2
  have f3 := fr l3 f2
  have sv : ∀ {τ : slow.State}, σ₃.log ⊆ τ.log → τ.exposed = σ₀.exposed → ∀ i u, voids i = some u →
      u.2.1.step = .decide ∧ Sig τ i u.1 u.2.1 := fun a b => sig_only rfl fun i hi => by
    by_cases d : i = 4
    · exact .inl (by rw [b, d]; exact x4)
    · exact .inr (a (p3 i (by simpa [d] using hi) _ rfl))
  have tv : ∀ {m : Member Zp slow.τ} j, nameOf slow.plan m = n₀ → slow.plan.T ≤ votes slow.plan m (plain .decide voids
      j)
      none := fun j h => le_trans (show 3 ≤ #({2, 3, 4} : Finset Zp) by simp [n23, n24, n34])
    (votes_only (by rw [act h]; simp [insert_subset_iff, in_four]) _ _ _)
  have i3 : Idle .join (σ₃.mem 1) := l3.mem 1 o1 ▸ q2 1 (mem_singleton_self _)
  obtain ⟨σ₄, l4, -, c4, -, q4, p4, -, r4⟩ := quiet_runs (z := z) (n := n₀) (α := Prop) (S := {1})
    (give .decide voids) (fun _ => Idle .reveal) (fun _ => some (lone (.name n₀) (.reveal ()))) c3
    (fun j hj => f3 j (s1 hj)) (fun j hj => filtered_give (sv (List.Subset.refl _) x3)) (fun j hj => by
      obtain rfl := mem_singleton.1 hj
      refine Turns.intro (n' := σ₃.mem 1) (s' := .reveal) (b := .reveal ()) (ps := fun _ => none) (sl := fun _ =>
          none) ?_
        (Prod.ext (congrArg Ctx.name i3.name) rfl) ⟨i3.name, rfl, i3.went, i3.seen, i3.twice, i3.joins⟩
      rw [round_wait (view_only (by exact congrArg Ctx.name i3.name)) i3.last rfl nt
        ⟨1, act i3.name ▸ in_four.1, by simp [plain]⟩, noteAt, note_idle fun i => if_neg nofun]
      exact if_pos (tv 1 i3.name)) fun _ _ a => a.went
  have x4' := l4.same.2.2.1.trans x3
  have f4 := fr l4 f3
  obtain ⟨σ₅, l5, -, c5, -, -, p5, -, r5⟩ := quiet_runs (z := z) (n := n₀) (α := Prop) (S := {2, 3})
    (give .decide voids) (fun _ m => m.went = false) (fun _ => some (lone (.name n₀) (.reveal ()))) c4
    (fun j hj => f4 j (s2 hj)) (fun j hj => filtered_give (sv l4.log x4')) (fun j hj => by
      have q := q3 j hj
      rw [← l4.mem j (o2 j hj)] at q
      exact Turns.intro (round_reveal (view_only (by exact congrArg Ctx.name q.1)) q.2.1 (tv j q.1))
        (Prod.ext (congrArg Ctx.name q.1) rfl) q.2.2) fun _ _ a => a
  have f5 := fr l5 f4
  have ss : ∀ {τ : slow.State}, σ₅.log ⊆ τ.log → ∀ i u, seeds i = some u → u.2.1.step = .reveal ∧ Sig τ i u.1 u.2.1 :=
    fun a => sig_only rfl fun i hi => .inr (a ((mem_insert.1 hi).elim
      (fun d => l5.log (p4 i (mem_singleton.2 d) _ rfl)) fun d => p5 i d _ rfl))
  have i5 : Idle .reveal (σ₅.mem 1) := l5.mem 1 o1 ▸ q4 1 (mem_singleton_self _)
  obtain ⟨σ₆, l6, -, c6, -, q6, -, -, r6⟩ := quiet_runs (z := z) (n := n₀) (α := Prop) (S := {1})
    (give .reveal seeds) (fun _ => Idle .reveal) (fun _ => none) c5 (fun j hj => f5 j (s1 hj))
    (fun j hj => filtered_give (ss (List.Subset.refl _))) (fun j hj => by
      obtain rfl := mem_singleton.1 hj
      generalize σ₅.mem 1 = m at i5
      have cu : catchUp slow.plan m (give .reveal seeds 1) = m := (catchUp_stop nt i5.joins (fun i => if_neg nofun)
        ⟨1, act i5.name ▸ in_four.1, by simp [joinsIn, under, give]⟩).trans (note_idle fun i => if_neg nofun)
      refine ⟨m, (round_stays i5.last nt fun a => ?_).trans (congrArg (fun n => some (n, none)) cu), i5⟩
      have s2 : m.seen .join 2 = none := by simp [i5.seen, some_on, n12.symm, n23]
      have l2 : ∀ c b, 2 ∈ (compare slow.plan m .join c b).2.2 := fun c b =>
        mem_filter.2 ⟨act i5.name ▸ in_four.2.1, .inl s2⟩
      rw [verdictOf, cu] at a
      generalize seedsIn slow.plan m _ = sd at a
      rw [replay_first (fun d => by
        have := l2 (.name (nameOf slow.plan m)) fun j => (sd j).map fun s => .join
          (keyPair slow.plan (raw z) (nameOf slow.plan m) j s).1
        rw [(Prod.mk.inj d).2] at this
        exact notMem_empty _ this) rfl rfl] at a
      have := a (l2 (.name (nameOf slow.plan m)) fun j => (sd j).map fun s => .join
        (keyPair slow.plan (raw z) (nameOf slow.plan m) j s).1)
      simp [i5.twice, s2, Phase.compare, view, under, give] at this) fun _ _ a => a.went
  have i6 := q6 1 (mem_singleton_self _)
  obtain ⟨σ₇, -, -, -, -, q7, -, -, r7⟩ := quiet_runs (z := z) (n := n₀) (α := Prop) (S := {1})
    (both .join (some_on four joins) .reveal seeds) (fun _ m => m = { batch := 1, out := {4}, found := some ({4}, {4})
        })
    (fun _ => none) c6 (fun j hj => fr l6 f5 j (s1 hj)) (fun j hj => filtered_both (sj Subset.rfl
      (fun _ a => l6.log (l5.log (l4.log (l3.log (l2.log a)))))
      (l6.same.2.2.1.trans (l5.same.2.2.1.trans x4'))) (ss l6.log)) (fun j hj => by
      obtain rfl := mem_singleton.1 hj
      generalize σ₆.mem 1 = m at i6
      have a := act i6.name
      have u : (under (both .join (some_on four joins) .reveal seeds 1) (.name n₀)).1 .join =
          plain .join (some_on four joins) 1 .join := by rw [under_both, if_pos rfl, vj]
      have cu := catchUp_stop (x := both .join (some_on four joins) .reveal seeds 1) nt i6.joins
        (fun i => by simp [both, give]) ⟨4, a ▸ in_four.2.2.2.1, by
          simp [joinsIn, i6.name, u, plain, some_on, in_four, joins, lone]⟩
      rw [i6.name] at cu
      generalize hm : note slow.plan m _ (.name n₀) .join = m' at cu
      have b1 : nameOf slow.plan m' = n₀ := hm ▸ i6.name
      have b2 : ∀ i ∈ four, m'.seen .join i = some (.name n₀, (joins i).2.1) := fun i hi => by
        rw [← hm, seen_note, u, a, i6.seen]
        by_cases c : i ∈ ({1, 3} : Finset Zp) <;> simp [plain, some_on, c, hi, joins_name]
      have b3 : m'.twice = ∅ := by
        rw [← hm]
        refine (congrArg₂ _ i6.twice (filter_false_of_mem fun i hi => ?_)).trans (union_empty _)
        rw [u, i6.seen]
        rw [a] at hi
        by_cases c : i ∈ ({1, 3} : Finset Zp) <;> simp [plain, some_on, c, hi, joins_name, under, both]
      have sd : ∀ i ∈ four, seedsIn slow.plan m (view slow.plan m (both .join (some_on four joins) .reveal seeds 1)).1
          i =
          if i = 4 then none else some () := fun i hi => by
        have vr : (view slow.plan m (both .join (some_on four joins) .reveal seeds 1)).1 .reveal =
            plain .reveal seeds 1 .reveal := by
          rw [view, under_both, if_neg nofun]
          exact congrFun (view_only (m := m) (s := .reveal) (u := lone (.name n₀) (.reveal ())) (congrArg Ctx.name
              i6.name)) .reveal
        rw [seedsIn, a, if_pos hi, vr]
        by_cases d : i = 4
        · rw [if_pos d, plain, if_pos rfl, seeds, only, if_neg (by simp [d, n14.symm, n24.symm, n34.symm])]; rfl
        · rw [if_neg d, plain, if_pos rfl, seeds, only, if_pos (by simpa [d] using mem_four.1 hi)]; rfl
      have v : verdictOf slow.plan (raw z) m (both .join (some_on four joins) .reveal seeds 1) = ({4}, {4}, {4}) := by
        rw [verdictOf, cu]
        have cm : Phase.compare slow.plan m' .join (.name (nameOf slow.plan m')) (fun j => (seedsIn slow.plan m (view
            slow.plan m (both .join (some_on four joins) .reveal seeds 1)).1 j).map fun s => .join
            (keyPair slow.plan (raw z) (nameOf slow.plan m') j s).1) = (∅, {4}, {4}) := by
          rw [Phase.compare, act b1, b1]
          refine Prod.ext (filter_false_of_mem fun i hi ⟨x, hx, y, hy, c⟩ => c ?_)
            (congrArg (fun y => (y, y)) (ext fun i => ?_))
          · rw [sd i hi] at hy
            split_ifs at hy with d
            · cases hy
            · cases hy
              rw [b2 i hi, joins, if_neg d] at hx
              exact (Option.some.inj hx).symm
          · rw [mem_filter, mem_singleton]
            refine ⟨fun ⟨hi, c⟩ => by_contra fun d => ?_, fun d => d ▸ ⟨in_four.2.2.2.1, .inr (by
              rw [sd 4 in_four.2.2.2.1, if_pos rfl]; rfl)⟩⟩
            rw [b2 i hi, sd i hi, if_neg d] at c
            exact c.elim nofun nofun
        refine replay_first (by simp) ?_ (congrArg Prod.snd cm)
        rw [cm, b3, filter_false_of_mem fun i _ => by simp [view, under, both], act b1, empty_union, empty_union,
          union_empty]
        refine eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨in_four.2.2.2.1, _, false, by
          rw [b2 4 in_four.2.2.2.1, joins, if_pos rfl]; rfl⟩, fun i hi => by_contra fun d => ?_⟩
        obtain ⟨hi, _, _, c⟩ := mem_filter.1 hi
        rw [b2 i hi, joins, if_neg d] at c
        cases c
      refine ⟨_, round_blame i6.last (.inr (by rw [v])), ?_⟩
      rw [v, next, show m.batch = 0 from congrArg Prod.fst i6.name, show m.out = ∅ from congrArg Prod.snd i6.name,
        if_neg nt, empty_union, union_empty]
      rfl) fun _ _ a => a ▸ rfl
  refine ⟨(True, σ₇), Runs.ask ?_, trivial, q7 1 (mem_singleton_self _)⟩
  dsimp only [Game.host]
  rw [hσ]
  refine r1 _ _ _ (r2 _ _ _ (r3 _ _ _ (r4 _ _ _ (r5 _ _ _ (r6 _ _ _ (r7 _ _ _ ?_))))))
  simp only [mem_singleton, if_true, eq_self, and_self]
  exact Runs.ret ..

/-! ## A batch that goes on -/
/-- Party 1 posts its slices and then gets no slice, only the results and the goes of the three others. -/
def skipping : slow.Adversary Unit :=
  chain n₀ [.join, .join, .deal, .state] (fun _ => none) fun P => relay {2, 3, 4} .spread P (fun _ => none) fun P =>
    relay {2, 3, 4} .gather P (fun _ => none) fun Q => stage (both .gather P .decide Q) one (fun _ => none) fun _ =>
        .ret ()
/-- With no deadline, party 1 follows T goes from its wait, on squares from late results. -/
theorem follows_from_wait : play true skipping (fun _ _ σ => (σ.mem 1).went ∧ σ.secret ≠ none) = 1 := play_one fun z
    => by
  obtain ⟨n12, n13, n14, n23, n24, n34⟩ := apart
  have hl := toy_live ∅ 1 false
  have sub : ({2, 3, 4} : Finset Zp) ⊆ slow.act n₀ := by rw [all_act]; simp [insert_subset_iff, in_four]
  have c3 : #({2, 3, 4} : Finset Zp) = 3 := by simp [n23, n24, n34]
  have m1 : 1 ∈ slow.act n₀ := all_act ▸ in_four.1
  have o1 : (1 : Zp) ∉ ({2, 3, 4} : Finset Zp) := by simp [n12, n13, n14]
  obtain ⟨σ₁, -, s1, p1, -, -, r1⟩ := leads_spread (z := z) (α := Unit) (y := 0) hl true (ready ∅ 1 rfl (by simp))
  obtain ⟨σ₂, l2, s2, p2, -, -, r2⟩ := relay_runs (α := Unit) true (S := {2, 3, 4}) ⟨s1.1, fun j hj => s1.2 j (sub hj)⟩
    (fun j hj => sig_on (fun _ => rfl) fun i hi => .inr (p1 i hi))
    (fun j hj _ => goes_gather hl (by simp) (sub hj) (low_masked hl (by simp)) fun _ _ => rfl) (.inl rfl)
  have sg : ∀ {τ : slow.State} {s} {p : Zp → Post Zp slow.τ}, (∀ i, (p i).2.1.step = s) →
      (∀ j ∈ ({2, 3, 4} : Finset Zp), (j, (p j).1, (p j).2.1) ∈ τ.log) → ∀ i u, some_on {2, 3, 4} p i = some u →
      u.2.1.step = s ∧ Sig τ i u.1 u.2.1 := fun a b i u c => by
    obtain ⟨hi, rfl⟩ := of_some_on c
    exact ⟨a i, .inr (b i hi)⟩
  obtain ⟨σ₃, l3, s3, p3, -, -, r3⟩ := relay_runs (α := Unit) true s2 (y' := squaresN z n₀) (s' := .decide)
    (P := some_on {2, 3, 4} (pGather z n₀ (maskedN z n₀) (maskedN z n₀ 0))) (o := pDecide z n₀ (some (squaresN z n₀)))
    (fun j hj => sg (fun _ => rfl) p2) (fun j hj m h => Turns.intro (round_go (view_give (fun i u c => by
        rw [(of_some_on c).2]; exact (congrArg Ctx.counted (h.counted (by decide))).symm) j) h.last
        (results_on hl h.act sub (by rw [c3]; decide) rfl))
      (by rw [h.counted (by decide)]; exact Prod.ext (congrArg Ctx.name h.name) rfl)
      ⟨h.batch, h.out, rfl, fun _ => h.joins (by decide), fun _ => h.held (by decide), nofun,
        fun _ => h.values (by decide), fun _ => rfl, nofun, h.went.trans (by decide), nofun⟩) (.inl rfl)
  obtain ⟨f1, h⟩ := s1.2 1 m1
  rw [← l2.mem 1 o1, ← l3.mem 1 o1] at h
  obtain ⟨σ₄, nx, q4, -, r4⟩ := stage_runs (z := z) (α := Unit) true (both .gather (some_on {2, 3, 4}
      (pGather z n₀ (maskedN z n₀) (maskedN z n₀ 0))) .decide (some_on {2, 3, 4} (pDecide z n₀ (some (squaresN z n₀)))))
    (fun _ m => m.went) (fun j => some (pDigits z n₀ (squaresN z n₀) j)) one σ₃ (nodup_toList _) s3.1
    (fun j hj => by
      obtain rfl := mem_singleton.1 (mem_toList.1 hj)
      rwa [Free, l3.same.1, l3.same.2.1, l2.same.1, l2.same.2.1])
    (fun j hj => filtered_both (sg (fun _ => rfl) fun i hi => l3.log (p2 i hi)) (sg (fun _ => rfl) p3)) (fun j hj => by
      obtain rfl := mem_singleton.1 (mem_toList.1 hj)
      generalize σ₃.mem 1 = m at h
      generalize hx : both (w := slow) .gather _ .decide _ (1 : Zp) = x
      have g : (view slow.plan m x).1 .gather = plain .gather (some_on {2, 3, 4}
          (pGather z n₀ (maskedN z n₀) (maskedN z n₀ 0))) 1 .gather := by
        rw [← hx, view, under_both, if_pos rfl, under_give fun i u c => by
          rw [(of_some_on c).2]; exact (congrArg Ctx.counted (h.counted (by decide))).symm]
      have d : (view slow.plan m x).1 .decide = plain .decide (only {2, 3, 4}
          (some (pDecide z n₀ (some (squaresN z n₀)) 1))) 1 .decide := by
        rw [← hx, view, under_both, if_neg nofun, under_give fun i u c => by
          rw [(of_some_on c).2]; exact (congrArg Ctx.name h.name).symm]
        rfl
      have sp : ∀ i, x.1 .spread i = none := fun i => by rw [← hx]; simp [both, give]
      refine ⟨_, (round_wait rfl h.last rfl Bool.false_ne_true ⟨1, h.act ▸ m1, by simp [view, under, sp]⟩).trans ?_,
          (rfl :
        ({ m with squares := some (squaresN z n₀), went := true, last := some .digits } : Member Zp slow.τ).went)⟩
      rw [noteAt, note_idle sp, follow_digits (s := squaresN z n₀) ?_ (h.values le_rfl) ?_ ?_]
      · exact congrArg (fun c => some (_, some (Ctx.go (τ := slow.τ) (c, squaresN z n₀), _))) (h.counted (by decide))
      · rw [votes, d, filter_false_of_mem fun i _ ⟨a, e⟩ => by simp [plain, only, pDecide, lone] at e]
        exact not_le.2 hl.sizes.2.1
      · rw [h.idle le_rfl]
        exact congrArg (Option.map _) (results_on hl h.act sub (by rw [c3]; decide) g)
      · rw [h.counted (by decide), votes, d]
        exact c3.ge.trans (votes_only (h.act ▸ sub) _ _ _)) (.inl rfl)
  have w1 := q4 1 (mem_toList.2 (mem_singleton_self _))
  exact ⟨((), σ₄), r1 [] _ _ (r2 _ _ _ (r3 _ _ _ (r4 _ _ _ (Runs.ret ..)))), w1,
    nx.set (.inr ⟨1, mem_toList.2 (mem_singleton_self _), w1⟩)⟩

/-! ## Decisions are noted without the guard on late posts -/
/-- Beside the seeds come a go and a void of party 4. -/
def twoWords (g : (toy ∅ 1).τ.Go) : Inbox Zp (toy ∅ 1).τ :=
  (fun s i => if s = .decide ∧ i = 4 then some (.name (0, ∅), .decide (some g), none, none) else none,
    fun s i => if s = .decide ∧ i = 4 then some (.name (0, ∅), .decide none) else none)
/-- One member has read the void before, and another nothing. Under the guard on late posts only the first would mark
party 4, so they would leave out different sets. Without it both mark party 4. -/
theorem needs_all_decisions (g) :
    let m₁ : Member Zp (toy ∅ 1).τ :=
      { out := ∅, seen := fun s i => if s = .decide ∧ i = 4 then some (.name (0, ∅), .decide none) else none }
    let m₂ : Member Zp (toy ∅ 1).τ := { out := ∅ }
    (4 ∈ (late (toy ∅ 1).plan m₁ (twoWords g) (.name (0, ∅)) .decide).twice ∧
      4 ∉ (late (toy ∅ 1).plan m₂ (twoWords g) (.name (0, ∅)) .decide).twice) ∧
    ∀ m ∈ [m₁, m₂], 4 ∈ (note (toy ∅ 1).plan m (twoWords g) (.name (0, ∅)) .decide).twice := by
  intro m₁ m₂
  have a : ∀ m : Member Zp (toy ∅ 1).τ, m.out = ∅ → 4 ∈ active (toy ∅ 1).plan m := fun m e =>
    mem_sdiff.2 ⟨in_four.2.2.2.1, by rw [e]; exact notMem_empty _⟩
  have b : ∀ m : Member Zp (toy ∅ 1).τ, m.out = ∅ →
      4 ∈ (note (toy ∅ 1).plan m (twoWords g) (.name (0, ∅)) .decide).twice := fun m e =>
    mem_union_right _ (mem_filter.2 ⟨a m e, (.decide (some g), none, none), by simp [under, twoWords],
      .inl ⟨.decide none, by simp [under, twoWords], nofun⟩⟩)
  refine ⟨⟨?_, ?_⟩, fun m hm => b m (by simp at hm; rcases hm with rfl | rfl <;> rfl)⟩
  · rw [late, if_pos (.inr fun j _ h => by by_cases d : j = 4 <;> simp [m₁, under, twoWords, d] at h ⊢)]
    exact b m₁ rfl
  · rw [late, if_neg fun h => h.elim (· rfl) fun h => by simpa [m₂, under, twoWords] using h 4 (a m₂ rfl)]
    exact notMem_empty _
end Seed.Witness.Phase
