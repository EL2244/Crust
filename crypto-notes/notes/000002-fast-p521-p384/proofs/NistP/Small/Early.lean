import NistP.Small.Sums
import NistP.Small.Check.Early
import NistP.Small.Words.Inverse
import NistP.Word.CoversSound
import Isa.Sym.Sound
import NistP.SmallBase.Asm.Look
/-! # INVERT as a unit that is proved apart -/
namespace NistP.Small.Inv
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word
variable {F : Calls} {σ : ℕ → W} {q : Ids}

/-- The condition of the exit at the state y; h: the high limbs. -/
def Ids.cond (q : Ids) (F : Calls) (h y : List W) : W := (F.fn q.test (y ++ h)).getD 0 0

def Ids.exits (q : Ids) (F : Calls) (h y : List W) : Prop := if q.flip then q.cond F h y = 0 else q.cond F h y ≠ 0

def Goes (q : Ids) (F : Calls) (h y : List W) (t : ℕ) (exit : Bool) : Prop :=
  ∀ j < t, (q.exits F h ((F.fn q.pass)^[j + 1] y) ↔ j + 1 = t ∧ exit = true)

theorem nodes_lt {s k i : ℕ} (h : s + k ≤ i) : (nodes s k).all (·.lt i) = true := by simp [nodes, Atom.lt]; omega

theorem rounds_sem (hp : ∀ f x, F.pre f x) (len : ∀ y, (F.fn q.pass y).length = q.w) {h exit} : ∀ t s i, h + q.h ≤ i → s + q.w ≤ i → ∀ rest,
    let r := rounds q h exit t s i
    (wfBody r.2.2 rest = true → wfBody i (r.1 ++ rest) = true) ∧ r.2.1 + q.w ≤ r.2.2 ∧ (Sat F σ i (r.1 ++ rest) → Sat F σ r.2.2 rest ∧
      seg σ r.2.1 q.w = (F.fn q.pass)^[t] (seg σ s q.w) ∧
      (Ok F σ r.1 ↔ Goes q F (seg σ h q.h) (seg σ s q.w) t exit))
  | 0, s, i, _, hs, rest => ⟨id, hs, fun S => ⟨S, rfl, by simp [rounds, Ok, Goes]⟩⟩
  | t + 1, s, i, hh, hs, rest => by
    have two (more) (S : Sat F σ i (.app q.pass (nodes s q.w) q.w :: .app q.test (nodes i q.w ++ nodes h q.h) 1 :: more)) :
        seg σ i q.w = F.fn q.pass (seg σ s q.w) ∧
          σ (i + q.w) = q.cond F (seg σ h q.h) (F.fn q.pass (seg σ s q.w)) := by
      obtain ⟨a, b, -⟩ := S
      simp only [Stmt.Sat, Stmt.width, nodes_eval, List.map_append] at a b
      have a := (seg_of a (len _)).symm
      exact ⟨a, by rw [← a, Ids.cond]; exact b 0 (by omega)⟩
    have three (more) (S : Sat F σ i (.app q.pass (nodes s q.w) q.w :: .app q.test (nodes i q.w ++ nodes h q.h) 1 :: .op .eqz (.n (i + q.w)) (.c 0) (.c 0) :: more)) :
        (σ (if q.flip then i + q.w + 1 else i + q.w) ≠ 0 ↔ q.exits F (seg σ h q.h) (F.fn q.pass (seg σ s q.w))) ∧
        (σ (if q.flip then i + q.w else i + q.w + 1) ≠ 0 ↔ ¬ q.exits F (seg σ h q.h) (F.fn q.pass (seg σ s q.w))) := by
      have z := S.2.2.1
      simp only [Stmt.Sat, Stmt.width, Atom.eval, Op.eval, W.ofBool] at z
      rw [Ids.exits, ← (two _ S).2]
      by_cases c : σ (i + q.w) = 0#64 <;> cases q.flip <;> simp [z, c]
    have lt (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) : [Atom.n (if q.flip then i + q.w + a else i + q.w + b)].all (·.lt (i + q.w + 1 + 1)) = true := by
      simp [Atom.lt]; split <;> omega
    simp only [rounds]
    split
    · rename_i c
      obtain ⟨rfl, rfl⟩ := c
      refine ⟨fun w => ?_, by simp, fun S => ⟨S.2.2.2.2, (two _ S).1, ?_⟩⟩
      · simp only [List.cons_append, List.nil_append, wfBody, Stmt.atoms, Stmt.width, List.all_append, Bool.and_eq_true]
        exact ⟨nodes_lt hs, ⟨nodes_lt (by omega), nodes_lt (by omega)⟩, by simp [Atom.lt], lt 1 0 le_rfl (by omega), w⟩
      · simpa [Ok, Goes, Stmt.Ok, hp, Atom.eval] using (three _ S).1
    · rename_i c
      obtain ⟨w, le, k⟩ := rounds_sem hp len (h := h) (exit := exit) t i (i + q.w + 2) (by omega) (by omega) rest
      refine ⟨fun w' => ?_, le, fun S => ?_⟩
      · simp only [List.cons_append, List.nil_append, wfBody, Stmt.atoms, Stmt.width, List.all_append, Bool.and_eq_true]
        exact ⟨nodes_lt hs, ⟨nodes_lt (by omega), nodes_lt (by omega)⟩, by simp [Atom.lt], lt 0 1 (by omega) le_rfl, w w'⟩
      · obtain ⟨k1, k2, k3⟩ := k S.2.2.2.2
        have e1 := (two _ S).1
        refine ⟨k1, by rw [k2, e1]; rfl, ?_⟩
        have : Ok F σ ([Stmt.app q.pass (nodes s q.w) q.w, .app q.test (nodes i q.w ++ nodes h q.h) 1, .op .eqz (.n (i + q.w)) (.c 0) (.c 0)] ++
            [.assert (.n (if q.flip then i + q.w else i + q.w + 1))] ++ (rounds q h exit t i (i + q.w + 2)).1) ↔
            σ (if q.flip then i + q.w else i + q.w + 1) ≠ 0 ∧ Ok F σ (rounds q h exit t i (i + q.w + 2)).1 := by
          simp only [Ok, List.cons_append, List.nil_append, List.forall_mem_cons, Stmt.Ok, hp, Atom.eval, true_and]
        rw [this, k3, (three _ S).2, e1]
        simp only [Goes, Nat.forall_lt_succ_left', Function.iterate_succ_apply, Nat.add_right_cancel_iff, zero_add, Function.iterate_zero, id]
        refine and_congr_left' ?_
        exact ⟨fun a => iff_of_false a fun z => c ⟨by have := z.1; omega, z.2⟩, fun a z => c ⟨by have := (a.1 z).1; omega, (a.1 z).2⟩⟩

theorem path_sem (hp : ∀ f x, F.pre f x) (len : ∀ y, (F.fn q.pass y).length = q.w) (ls : ∀ y, (F.fn q.start y).length = q.w)
    (lh : ∀ y, (F.fn q.high y).length = q.h) {nIn} (h9 : 9 ≤ nIn) (t) (exit : Bool) (lt : ∀ y, (F.fn (if exit then q.tail else q.over) y).length = 9) (x : List W) :
    let a := words x (List.range 9)
    (pathFn q nIn t exit).eval F x = F.fn (if exit then q.tail else q.over) ((F.fn q.pass)^[t] (F.fn q.start a)) ∧
      ((pathFn q nIn t exit).Pre F x ↔ Goes q F (F.fn q.high a) (F.fn q.start a) t exit) := by
  intro a
  let f := pathFn q nIn t exit
  obtain ⟨w, le, k⟩ := rounds_sem (σ := f.nodes F.fn x) hp len (h := nIn + q.w) (exit := exit) t nIn (nIn + q.w + q.h) le_rfl (by omega)
    [.app (if exit then q.tail else q.over) (nodes (rounds q (nIn + q.w) exit t nIn (nIn + q.w + q.h)).2.1 q.w) 9]
  have S := f.nodes_sat F x (by
    simp only [f, pathFn, List.cons_append, List.nil_append, wfBody, Stmt.atoms, Stmt.width, Bool.and_eq_true]
    exact ⟨nodes_lt (by omega), nodes_lt (by omega), w (by simp only [wfBody, Stmt.atoms, nodes_lt le]; rfl)⟩)
  have ea : seg (f.nodes F.fn x) 0 9 = a := List.map_congr_left fun i hi => by
    rw [Nat.zero_add]; exact f.nodes_in F x i (by have := List.mem_range.1 hi; show i < nIn; omega)
  obtain ⟨s1, s2, S⟩ := S
  simp only [Stmt.Sat, Stmt.width, nodes_eval, ea] at s1 s2
  obtain ⟨k1, k2, k3⟩ := k S
  have k1 := k1.1
  simp only [Stmt.Sat, nodes_eval] at k1
  have s1 : F.fn q.start a = seg _ nIn _ := seg_of s1 (ls _)
  have s2 : F.fn q.high a = seg _ (nIn + q.w) _ := seg_of s2 (lh _)
  rw [← s1] at k2 k3
  rw [← s2] at k3
  refine ⟨?_, Iff.trans ?_ k3⟩
  · rw [← k2, seg_of k1 (lt _)]; exact nodes_eval ..
  · show Ok F (f.nodes F.fn x) f.body ↔ _
    simp [f, pathFn, Ok, Stmt.Ok, hp, or_imp, forall_and]

theorem goes_some (h y : List W) (N : ℕ) : ∃ x ∈ paths N, Goes q F h y x.1 x.2 := by
  classical
  by_cases e : ∃ j, j < N ∧ q.exits F h ((F.fn q.pass)^[j + 1] y)
  · obtain ⟨k, ⟨a, b⟩, least⟩ : ∃ k, (k < N ∧ q.exits F h ((F.fn q.pass)^[k + 1] y)) ∧ ∀ j, (j < N ∧ q.exits F h ((F.fn q.pass)^[j + 1] y)) → k ≤ j :=
      ⟨_, Nat.find_spec e, fun _ => Nat.find_min' e⟩
    refine ⟨(k + 1, true), by simp [paths, a], fun j hj => ⟨fun c => ?_, fun c => ?_⟩⟩
    · have := least j ⟨by simp at hj; omega, c⟩
      simp at hj ⊢; omega
    · rw [show j = k by simpa using c]; exact b
  · exact ⟨(N, false), by simp [paths], fun j hj => by simpa using fun c => e ⟨j, hj, c⟩⟩

def meaning (t : Table) : Calls := close ⟨fun _ _ => [], fun _ _ => True⟩ 0 t

theorem meaning_ok {t} (h : tableOk t) : Implements (meaning t) t ∧ ∀ i x, (meaning t).pre i x := by
  simp only [tableOk, Bool.and_eq_true] at h
  have I : Implements (meaning t) t := close_implements _ _ h.1.1
  exact ⟨I, I.pre_all h.1.1 h.1.2 fun i hi x => by rw [meaning, (close_open _ _ i hi).2]; trivial⟩

theorem pick_get (p : ℕ → Bool) : ∀ (t : Table) (k i : ℕ) g, (pickTable p t k).get i = some g → k ≤ i ∧ t[i - k]? = some (some g)
  | [], _, _, _, h => by simp [pickTable] at h
  | none :: r, k, i, g, h => by
    have := pick_get p r (k + 1) i g h
    exact ⟨by omega, by rw [show i - k = i - (k + 1) + 1 by omega]; exact this.2⟩
  | some f :: r, k, i, g, h => by
    have old (h : (pickTable p r (k + 1)).get i = some g) : k ≤ i ∧ (some f :: r)[i - k]? = some (some g) :=
      have := pick_get p r (k + 1) i g h
      ⟨by omega, by rw [show i - k = i - (k + 1) + 1 by omega]; exact this.2⟩
    simp only [pickTable] at h
    cases c : p k <;> simp only [c, cond_true, cond_false] at h
    · exact old h
    · rw [Trie.get_set] at h
      split at h
      · cases h; subst_vars; simp
      · exact old h

theorem widen_eval {f n} (h : 9 ≤ n) (l : ∀ y, (F.fn f y).length = 9) (x : List W) : (widen f n).eval F x = F.fn f (words x (List.range 9)) := by
  have S := ((widen f n).nodes_sat F x (by simp [widen, wfBody, Stmt.atoms, nodes, Atom.lt]; omega)).1
  have ea : seg ((widen f n).nodes F.fn x) 0 9 = words x (List.range 9) := List.map_congr_left fun i hi => by
    rw [Nat.zero_add]; exact Fn.nodes_in F _ x i (by have := List.mem_range.1 hi; show i < n; omega)
  simp only [widen, Stmt.Sat, nodes_eval] at S ea
  rw [← ea, seg_of S (l _)]; exact nodes_eval ..

theorem words_take {n} (h : 9 ≤ n) (x : List W) : words (x.take n) (List.range 9) = words x (List.range 9) :=
  List.map_congr_left fun i hi => by have := List.mem_range.1 hi; simp [List.getD_eq_getElem?_getD, show i < n by omega]

variable {env : Env} {p : Program} {t : Table} {j : Job} {c : Contract} {us : List Use}

theorem along_some {path stop q} (h : along p j path stop q us) : ∃ steps r, check p { j with path, uses := us, steps } = some r ∧ q r := by
  unfold along at h
  obtain ⟨n, h⟩ := foundOk_elim h
  exact ⟨n, Option.any_eq_true .. |>.1 h⟩

/-- Code that computes function i of the table may be applied by its contract. -/
theorem along_use (hl : Loaded env p) (ok : tableOk t) {i g stop n k} (tg : t[i]? = some (some g))
    (h : along p j [] stop fun r => r.1 == c && SmallBase.Asm.noAsserts r.2 && r.2.nIn == n && alike (but t []) 8 r.2 g) : Use.Valid env p (meaning t) ⟨i, c, n, k⟩ := by
  obtain ⟨_, ⟨_, f⟩, e, q⟩ := along_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at q
  obtain ⟨⟨⟨rfl, a⟩, rfl⟩, q⟩ := q
  exact check_use hl e nofun (fun x => ((meaning_ok ok).1 i g tg x).1.trans (alike_sound (fun i g e x => ((meaning_ok ok).1 i g (pick_get _ _ _ _ _ e).2 x).1) q x).symm)
    fun x _ => SmallBase.Asm.noAsserts_pre a _ x

/-- STATUS: code that the check accepts and that runs all batches of divsteps is valid for the function inv. -/
theorem whole_sound (hl : Loaded env p) (ok : tableOk t) {inv} (h : whole p t inv j c us) (h9 : 9 ≤ j.nArg) (l : ∀ y, ((meaning t).fn inv y).length = 9)
    (hu : ∀ u ∈ us, u.Valid env p (meaning t) := by nofun) :
    Valid env p c (fun x => (meaning t).fn inv (words x (List.range 9))) fun _ => True := by
  obtain ⟨_, ⟨_, f⟩, e, k⟩ := along_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at k
  obtain ⟨⟨⟨rfl, a⟩, -⟩, k⟩ := k
  refine (check_sound hl e hu).mono (fun x _ s hs => ?_) fun x _ => ?_
  · have := List.all_eq_true.1 a s hs
    cases s <;> first | trivial | exact (meaning_ok ok).2 _ _ | cases this
  rw [sameFn_sound (fun i g e x => ((meaning_ok ok).1 i g (pick_get _ _ _ _ _ e).2 x).1) k, widen_eval h9 l]

/-- STATUS: the same with the early exit; the function gives the tail of a state at which the batches of divsteps end. -/
theorem early_sound (hl : Loaded env p) (ok : tableOk t) {N stop} (h : early p t q N j stop c us) (len : ∀ y, ((meaning t).fn q.pass y).length = q.w)
    (ls : ∀ y, ((meaning t).fn q.start y).length = q.w) (lh : ∀ y, ((meaning t).fn q.high y).length = q.h) (lt : ∀ (e : Bool) y, ((meaning t).fn (if e then q.tail else q.over) y).length = 9)
    (hu : ∀ u ∈ us, u.Valid env p (meaning t) := by nofun) :
    ∃ G : List W → List W, Valid env p c (fun x => G (words x (List.range 9))) (fun _ => True) ∧ ∀ a, ∃ x ∈ paths N,
      Goes q (meaning t) ((meaning t).fn q.high a) ((meaning t).fn q.start a) x.1 x.2 ∧ G a = (meaning t).fn (if x.2 then q.tail else q.over) (((meaning t).fn q.pass)^[x.1] ((meaning t).fn q.start a)) := by
  obtain ⟨I, hp⟩ := meaning_ok ok
  generalize meaning t = F at *
  choose pick mem go using fun a => goes_some (q := q) (F := F) (F.fn q.high a) (F.fn q.start a) N
  refine ⟨fun a => F.fn (if (pick a).2 then q.tail else q.over) ((F.fn q.pass)^[(pick a).1] (F.fn q.start a)), ?_, fun a => ⟨_, mem a, go a, rfl⟩⟩
  simp only [early, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨pub, h9⟩, k⟩ := h
  have cut (x : List W) : words (c.pub.map (x.getD · 0)) (List.range 9) = words x (List.range 9) := pub ▸ words_range fun i hi => by have := List.mem_range.1 hi; omega
  refine Valid.cases (fun y => pick (words y (List.range 9))) fun x => ?_
  by_cases hx : x ∈ paths N
  · obtain ⟨_, y, e, k⟩ := along_some (k _ hx)
    simp only [Bool.and_eq_true, beq_iff_eq] at k
    obtain ⟨⟨e1, e2⟩, e3⟩ := k
    have cv := covers_sound (F := F) (fun i g e => ⟨fun x => (I i g (pick_get _ _ _ _ _ e).2 x).1, fun x => (I i g (pick_get _ _ _ _ _ e).2 x).2.1⟩) e3
    rw [← e1]
    refine ((check_sound (F := F) hl e hu).weaken e2).mono (fun z hz => (cv z).2 ((path_sem hp len ls lh h9 _ _ (lt _) z).2.2 ?_)) fun z hz => ?_
    · have := hz.2; rw [e1, cut] at this; exact this ▸ go _
    · have := hz.2; rw [e1, cut] at this
      rw [← (cv z).1, (path_sem hp len ls lh h9 _ _ (lt _) z).1]; simp only [this]
  · exact ⟨fun _ _ => [], fun β z s u _ _ hz => absurd (hz.2 ▸ mem _) hx⟩

theorem skips_sound (hl : Loaded env p) {m stop} (h : skips p m j stop c) : Valid env p c (fun _ => []) fun _ => True := by
  simp only [skips, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨pub, k⟩ := h
  refine Valid.cases (fun y => decide (y.getD 0 0 &&& m = 0)) fun b => ?_
  obtain ⟨_, y, e, k⟩ := along_some (k b (by cases b <;> simp))
  simp only [Bool.and_eq_true, beq_iff_eq] at k
  obtain ⟨⟨e1, e2⟩, e3⟩ := k
  let F : Calls := ⟨fun _ _ => [], fun _ _ => True⟩
  have cv := covers_sound (F := F) (fun i _ e => by simp at e) e3
  rw [← e1]
  refine ((check_sound (F := F) hl e nofun).weaken e2).mono (fun z hz => (cv z).2 ?_) fun z _ => (cv z).1
  have := hz.2
  rw [e1, pub] at this
  have S := (bitsFn m b).nodes_sat F z (by cases b <;> rfl)
  have i := (bitsFn m b).nodes_in F z 0 Nat.one_pos
  cases b <;> simp only [bitsFn, Sat, Stmt.Sat, Stmt.width, Atom.eval, Op.eval, W.ofBool, List.cons_append, List.nil_append, Bool.false_eq_true, if_true, if_false] at S i ⊢ <;>
    simp_all [Fn.Pre, Ok, Stmt.Ok, Atom.eval]

theorem lined_sound (hl : Loaded env p) {b stop} (h : lined p b j stop c) : Valid env p c (fun _ => []) fun _ => True := by
  simp only [lined, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨al, k⟩ := h
  have one (r) (hr : r ∈ [0, 16, 32, 48]) : Valid env p { c with aligns := [(b, 64, r)] } (fun _ => []) fun _ => True := by
    obtain ⟨_, y, e, k⟩ := along_some (k r hr)
    simp only [Bool.and_eq_true, beq_iff_eq] at k
    obtain ⟨⟨e1, e2⟩, e3⟩ := k
    let F : Calls := ⟨fun _ _ => [], fun _ _ => True⟩
    have cv := covers_sound (F := F) (fun i _ e => by simp at e) e3
    rw [← e1]
    exact ((check_sound (F := F) hl e nofun).weaken e2).mono (fun z _ => (cv z).2 nofun) fun z _ => (cv z).1
  choose T hT using one
  refine ⟨fun β => if h : (β b).toNat % 64 ∈ [0, 16, 32, 48] then T _ h β else fun _ => [], fun β x s u L P _ => ?_⟩
  have m : (β b).toNat % 64 ∈ [0, 16, 32, 48] := by have := L.align (b, 16, 0) (al ▸ .head _); simp only [List.mem_cons] at *; omega
  obtain ⟨n, s', a, q, e⟩ := hT _ m β x s u ⟨L.data, L.nowrap, fun a ha => List.mem_singleton.1 ha ▸ rfl, L.sep⟩ ⟨P.rip, P.data, P.places⟩ trivial
  simp only [dif_pos m]
  exact ⟨n, s', a, ⟨q.rip, q.places, q.regs, q.mem⟩, e⟩

end NistP.Small.Inv
