import Gyre.Async.Quantum.Proof.Hashed.LiftMove
import Gyre.Async.Quantum.Proof.Hashed.LiftTrue
open Gyre.Async.Digests Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Basic Gyre.Async.Base Gyre.Async.Game Gyre.Async.Rename Classical
variable {L : Type} [Field L] [Algebra Fq L] {S : Scene L}
namespace Lifts
theorem inv_init : Inv S .init := ⟨nofun, fun _ _ _ _ _ _ h => (nomatch h.choose_spec.1), ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩⟩
theorem refuse {σ y} (h : ¬ S.Passes σ y) : S.go σ y = none := by
  simp only [Scene.Passes, not_forall] at h
  obtain ⟨pid, b, x, ha, hx, hb, hg⟩ := h
  rw [Scene.go, move, ha, Option.bind_some, step, hx, Option.bind_some, Turn.refused hg]
  rfl
theorem rel_of (hS : S.Ok) (one : Opening.Single S.p S.D) : S.O.Rel S.mid S.c₁ :=
  have o := (opens S.p S.c S.h S.D tabled).1
  rel hS.lies o.2.1 o.2.2.1 (o.2.2.2.2 one)
theorem pull_set {c : Ctx Fq (V L) ℕ} {W l σ} (U : Pull (Luck.Vec.setMul c W l) σ) : Pull c σ :=
  ⟨U.one, U.position, U.net, U.source, U.held, U.counted, U.first, U.once, U.failed, U.sender, U.sized⟩
theorem pull_of (hS : S.Ok) (R : S.O.Rel S.mid S.c₁) {σ} (h : S.c₁.Reachable .none (S.O.state σ)) : Pull S.c σ :=
  pull_set ((congrArg (Pull · σ) (mid_set S)).mp (pull R (good hS) h))
theorem inv_next {k y} (hy : S.l[k]? = some y) (I : Inv S (S.at' k).1) (U : Pull S.c (S.at' k).1) : Inv S (S.at' (k + 1)).1 := by
  rw [S.at_succ hy]
  cases e : S.go (S.at' k).1 y with
  | none => exact I
  | some σ' =>
    obtain ⟨a, h1, h2, h3⟩ := go_step e
    exact inv_step I U (drawn h1) h2 h3
theorem stages (hS : S.Ok) (one : Opening.Single S.p S.D) (hu : Inv S S.last) :
    ∀ k ≤ S.l.length, S.c₁.Reachable .none (S.O.state (S.at' k).1) ∧ Inv S (S.at' k).1 := by
  have R := rel_of hS one
  intro k hk
  induction k with
  | zero => exact ⟨.refl, inv_init⟩
  | succ k ih =>
    obtain ⟨hr, I⟩ := ih (by omega)
    have hy := List.getElem?_eq_getElem hk
    have U := pull_of hS R hr
    refine ⟨?_, inv_next hy I U⟩
    rw [S.at_succ hy]
    cases e : S.go (S.at' k).1 S.l[k] with
    | none => exact hr
    | some σ' =>
      obtain ⟨a, h1, h2, -⟩ := go_step e
      have hp : S.Passes (S.at' k).1 S.l[k] := by_contra fun h => by rw [refuse h] at e; cases e
      exact reach_step _ _ hr ((first_step hS hu.uniq hy I U R h1 hp).trans (congrArg _ h2))
theorem single_of (I : Inv S S.last) (h : ∀ z ∈ (S.at' S.l.length).2, True' S S.last z) : Opening.Single S.p S.D := by
  have part {a d y} (ha : (In.leaf a d, y) ∈ S.D) (hh : Hidden S.p a) : let key := keyOf (keys S.τ a.sid a.b a.i) a.l
      a.part = if a.h = 0 then key.headD 0 else S.c.evalAt a.sid.f key a.h := by
    obtain ⟨lf, ⟨x, hx, H, key, item, h1, h2⟩, rfl, -⟩ := h _ (mem_D.1 ha).1 hh
    obtain ⟨-, e1, e2, -, e3⟩ := root_names h2
    dsimp only
    rw [e3, (I.facts x hx _ h1).1, e1, e2]
    rfl
  intro a b d d' y z ha hb e _
  have hid : Hidden S.p a ↔ Hidden S.p b := by
    have k (c : Leaf ℕ (V L)) : Hidden S.p (Digests.digest S.p c) ↔ Hidden S.p c := by
      unfold Digests.digest; split <;> rfl
    rw [← k a, e, k b]
  by_cases hh : Hidden S.p a
  · have p1 := part ha hh
    have p2 := part hb (hid.1 hh)
    simp only [Digests.digest, if_pos hh, if_pos (hid.1 hh)] at e
    cases a; cases b
    simp only [Leaf.mk.injEq, true_and] at e p1 p2 ⊢
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
    simp only [p1, p2, and_self]
  · simpa only [Digests.digest, if_neg hh, if_neg (mt hid.2 hh)] using e
def cut (S : Scene L) (n : ℕ) : Scene L := { S with l := S.l.take n }
theorem cut_at {n k : ℕ} (h : k ≤ n) : (cut S n).at' k = S.at' k := by
  unfold Scene.at'
  rw [show (cut S n).l.take k = S.l.take k by simp [cut, List.take_take, h]]
  rfl
theorem whole : ∀ n (S : Scene L), S.l.length = n → S.Ok → Inv S S.last ∧ ∀ z ∈ (S.at' S.l.length).2, True' S S.last z := by
  intro n
  induction n with
  | zero => exact fun S h _ => by rw [Scene.last, h]; exact ⟨inv_init, nofun⟩
  | succ n ih =>
    intro S h hS
    have len : (cut S n).l.length = n := by simp [cut, h]
    have e : (cut S n).at' (cut S n).l.length = S.at' n := by rw [len, cut_at le_rfl]
    have hS' : (cut S n).Ok := ⟨hS.ok, hS.binds, hS.lies, fun ⟨a, ha, b, hb, k⟩ => by
      have sub {y} (hy : y ∈ (cut S n).D) : y ∈ S.D := mem_D.2 ⟨record_mono (by omega) le_rfl (e ▸ (mem_D.1 hy).1), (mem_D.1 hy).2⟩
      exact hS.apart ⟨a, sub ha, b, sub hb, k⟩⟩
    obtain ⟨I', T'⟩ := ih _ len hS'
    have one := single_of I' T'
    have U' := pull_of hS' (rel_of hS' one) (stages hS' one I' _ le_rfl).1
    rw [Scene.last, e] at I' T'
    rw [e] at U'
    have I : Inv S (S.at' n).1 := ⟨I'.facts, I'.uniq, I'.cap⟩
    have U : Pull S.c (S.at' n).1 := U'
    have hy := List.getElem?_eq_getElem (show n < S.l.length by omega)
    rw [Scene.last, h]
    refine ⟨inv_next hy I U, fun z hz => ?_⟩
    rw [S.at_succ hy] at hz
    exact (List.mem_append.1 hz).elim (reads_true hS hy I U z) fun k => True'.mono (grows_at n.le_succ h.ge) (T' z k)
end Lifts
open Gyre.Async.Hashed.Lifts
theorem Scene.single (S : Scene L) (hS : S.Ok) : Opening.Single S.p S.D := single_of (Lifts.whole _ S rfl hS).1 (Lifts.whole _ S rfl hS).2
theorem lifting : Lifting L := fun S hS =>
  have I := (Lifts.whole _ S rfl hS).1
  have R := rel_of hS (S.single hS)
  have A := stages hS (S.single hS) I
  have le {k y} (hy : S.l[k]? = some y) := A k (List.getElem?_eq_some_iff.1 hy).1.le
  { blind := blind S, good := good hS, rel := R, sound := Opening.sound tabled, reach := fun k hk => (A k hk).1
    fit := fun _ _ _ _ _ hy => fit hS I.uniq hy (le hy).2 (pull_of hS R (le hy).1)
    step := fun _ _ _ hy => first_step hS I.uniq hy (le hy).2 (pull_of hS R (le hy).1) R
    move := fun _ y hy hp => moved hS R (le hy).2 (pull_of hS R (le hy).1) (le hy).1 y.1 fun _ hb =>
      first_step hS I.uniq hy (le hy).2 (pull_of hS R (le hy).1) R hb hp
    refuse := fun _ _ _ => refuse }
theorem Scene.filled (S : Scene L) (hS : S.Ok) : ∀ k ≤ S.l.length, ∀ x ∈ (S.at' k).1.procs, ∀ s st run j pf, run ≠ 1 →
    (.proofHeld s st run j pf ∈ x.mem ∨ .proved s st run j pf ∈ x.mem) → fill S.p S.e s st j pf.hashes = pf.hashes :=
  fun k hk _ hx _ _ _ _ _ hr h => have A := stages hS (S.single hS) (Lifts.whole _ S rfl hS).1 k hk
    Lifts.filled (Lifts.whole _ S rfl hS).1.uniq A.2 (pull_of hS (lifting S hS).rel A.1) hk hx hr h
namespace Lifts
theorem acts_succ {k y} (hy : S.l[k]? = some y) :
    S.acts (k + 1) = S.acts k ++ (if S.Passes (S.at' k).1 y then S.lift (S.at' k).1 y.1 else none).toList := by
  have hk := (List.getElem?_eq_some_iff.1 hy).1
  simp only [Scene.acts, List.take_add_one, hy, Option.toList_some, List.zipIdx_append, List.filterMap_append, List.length_take,
    min_eq_left hk.le, List.zipIdx_cons, List.zipIdx_nil, List.filterMap_cons, List.filterMap_nil, Nat.zero_add]
  split <;> simp_all
theorem acts_prefix {k n : ℕ} (h : k ≤ n) (hn : n ≤ S.l.length) : S.acts k <+: S.acts n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ n _ ih => rw [acts_succ (List.getElem?_eq_getElem hn)]; exact (ih (by omega)).trans (List.prefix_append ..)
theorem stage_script {α σ : Type} (h : (x : Call₂ (V L)) → σ → x.Reply × σ) (f : α) (l l' : List (Act ℕ (V L))) (s : σ) :
    (stage h (script f (l ++ l')) s l.length).st = l.foldl (fun s a => (h (.old (.act a)) s).2) s := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => exact (congrArg Cfg.st (Luck.Reader.stage_ask h _ (fun _ => script f (l ++ l')) s _)).trans (ih _)
theorem fold_acts (hS : S.Ok) : ∀ k ≤ S.l.length, (S.acts k).foldl (fun s a =>
    (S.q.reply S.H S.τN S.υN S.ς (S.cN.step .none) (.old (.act a)) s).2) .init = S.N (S.at' k).1 := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hy := List.getElem?_eq_getElem hk
    rw [acts_succ hy, List.foldl_append, ih (by omega), S.at_succ hy]
    split
    · have e := (lifting S hS).move k _ hy ‹_›
      cases e1 : S.lift (S.at' k).1 S.l[k].1 with
      | none =>
        rw [e1] at e
        rw [Option.map_eq_none_iff.1 e.symm]
        rfl
      | some a =>
        rw [e1, Option.bind_some] at e
        show (S.q.move S.τN S.ς (S.cN.step .none) a _).getD _ = _
        rw [e, Option.getD_map]
    · rw [refuse ‹_›]
      rfl
end Lifts
theorem lifts : Lifts L := fun S hS => by
  obtain ⟨I, T⟩ := Lifts.whole _ S rfl hS
  have U := pull_of hS (lifting S hS).rel ((lifting S hS).reach _ le_rfl)
  refine ⟨fun α f k hk => ?_, (lifting S hS).reach, fun z d y h hh => ?_, fun s st j k e y h hp => ?_⟩
  · obtain ⟨l', e⟩ := acts_prefix hk le_rfl
    rw [← e, stage_script, fold_acts hS k hk]
  · obtain ⟨lf, ⟨x, hx, H, key, item, h1, h2⟩, rfl, e⟩ := T _ (mem_D.1 h).1 hh
    obtain ⟨sh, h3⟩ := (I.facts x hx _ h1).2.2.2.2.1
    exact ⟨x, hx, H, key, item, h1, lf, positionOf_eq U hx h3 ▸ h2, rfl, e⟩
  · obtain ⟨h1, pf, h2, h3⟩ := T _ (mem_D.1 h).1 hp
    have e1 := e_eq I.uniq h2 h3
    refine ⟨h1, ?_, pf, h2, e1 ▸ h3⟩
    rw [e1, show y = S.h (.vec (s, st, j, k) e) from (mem_D.1 h).2]
    exact congrArg (fun g : In (V L) → Ans L => ((g (.vec (s, st, j, k) e)).1 : ℕ)) (ite_self _).symm
end Gyre.Async.Hashed
