import NistP.Small.Text.Forget
import NistP.Small.Check.Last
/-! # Functions over the assembly that branch once more, on their status (soundness of the check) -/
namespace NistP.Small.Text
variable [Routines]
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym
variable {C : Curve} {D : Dump} {X : Format C.p} {F : Calls}

/-- As overOk. -/
def lastOk (P : Program) (D : Dump) (T : Table) (aids : List Fn) (jobs : List Job) (z : Aids) (lanes : List (ℕ × ℕ × List Lane)) (le : ℕ → ℕ → Bool) (a length : ℕ) (o : Ways := {}) : Bool :=
  let n := min length D.form.size
  let r := T.length + aids.length
  let U := T ++ aids.map some ++ machines D n r
  let sums := outsides D n r
  a < 6 && unitsOk P U jobs && sums.all (fun u => (P.funcs.lookup u.name).isNone) && (used n).all (lowRun D) &&
    lastlyOk P D U (jobs.map (·.sum) ++ sums) z T.length (fun i => T.length ≤ i || [z.failed, z.status, z.byte, z.mark, z.load].contains i || o.loose && z.load ≤ i && i ≤ z.load + 72 || o.more i) (runAt n r)
      (fun i => match runAt n r i with | some j => (D.runOf j).results | none => ((lanes.lookup i).map (·.1)).getD (if i = r + 40 then 1 else if r + 40 < i then memoryWords else width U i)) le
      (fun i => match runAt n r i with | some _ => [] | none => ((lanes.lookup i).map (·.2)).getD []) o a length

theorem answer_shape {d k h x y r s ok a out} (ha : a < 6) (A : Answer C d k h x y r s ok a out) : out.headD [] = [0] ∨ out = refusal (outBytes C.bytes a) := by
  interval_cases a <;> simp only [Answer] at A
  · split at A
    · obtain ⟨_, _, _, rfl⟩ := A; exact .inl rfl
    · exact .inr A
  · split at A
    · obtain ⟨_, _, _, _, rfl⟩ := A; exact .inl rfl
    · exact .inr A
  · split at A
    · obtain ⟨_, _, _, _, _, rfl⟩ := A; exact .inl rfl
    · exact .inr A
  · split at A <;> subst A
    exacts [.inl rfl, .inr rfl]
  · split at A <;> subst A
    exacts [.inl rfl, .inr rfl]
  · split at A
    · obtain ⟨_, _, _, _, rfl⟩ := A; exact .inl rfl
    · exact .inr A

theorem shows_status {s l n out} (h : Shows X (s :: l) (resultWant n) out) : out.headD [] = [s.toNat] := by
  obtain ⟨vs, h, rfl⟩ := h
  cases h with
  | cons h _ => simpa [Arg.Holds, Format.has, words, number] using h

theorem shows_refusal (k n) : Shows X (1 :: .replicate k 0) (resultWant n) (refusal n) := by
  refine ⟨(0, [1]) :: .replicate n (0, [0]), .cons (by simp [Arg.Holds, Format.has, words, number]) ?_, by simp [refusal]⟩
  refine List.forall₂_iff_get.2 ⟨by simp, fun i h1 h2 => ?_⟩
  have : ((1 : W) :: List.replicate k 0).getD (1 + i / 8) 0 = 0 := by
    rw [Nat.add_comm, List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range, List.getElem_replicate, Arg.Holds, this]
  simp

theorem tests_on {π : List Bool} {ks} {E : List W} (oc : Expect.Outcomes ks π) (s1 : Shows X (E.take π.length) (testsWant π.length) ks) : ∀ q ∈ E.zip π, (q.1 ≠ 0 ↔ q.2 = true) := fun q hq => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
  simp only [List.length_zip, lt_min_iff] at hi
  obtain ⟨vs, v1, rfl⟩ := s1
  have lv : vs.length = π.length := by simpa [testsWant] using v1.length_eq.symm
  have a1 := v1.get (i := i) (by simpa [testsWant] using hi.2) (lv ▸ hi.2)
  obtain ⟨v, a2, a3⟩ := oc.get (i := i) (by simpa [lv] using hi.2) hi.2
  simp only [testsWant, List.get_eq_getElem, List.getElem_map, List.getElem_range, Arg.Holds, Format.has, if_true, words, List.map, number, mul_zero, add_zero] at a1 a2 a3
  rw [a1] at a2
  simp only [List.getElem_zip, ← a3, ← List.cons.inj a2 |>.1]
  simp [hi.1, hi.2, BitVec.toNat_eq]

theorem firsts_eval (k g) (w : List W) : (firsts k g).eval F w = (g.eval F w).take k := by simp [firsts, Fn.eval, Fn.nodes, List.map_take]
theorem drop_eval {g : Fn} {k} {l : List W} (h : g.outs.drop k = l.map .c) (w) : (g.eval F w).drop k = l := by
  simp only [Fn.eval, ← List.map_drop, h, List.map_map]; exact List.map_id' l

/-- A list of t tests, a tested word, k cells and a last word, in its parts. -/
theorem parts_of {E : List W} {t k} {z : W} (l : E.length = t + 1 + k + 1) (e : E.drop (t + 1 + k) = [z]) :
    ∃ a s c, a.length = t ∧ c.length = k ∧ E = a ++ s :: (c ++ [z]) := by
  refine ⟨E.take t, E[t], (E.drop (t + 1)).take k, by simp; omega, by simp; omega, ?_⟩
  rw [← e, ← List.drop_drop (i := k) (j := t + 1), List.take_append_drop, ← List.drop_eq_getElem_cons, List.take_append_drop]

theorem on_last {π : List Bool} {a : List W} {s b} {l} (la : a.length = π.length) (h : ∀ q ∈ a.zip π, (q.1 ≠ 0 ↔ q.2 = true)) (hs : s ≠ 0 ↔ b = true) :
    ∀ q ∈ (a ++ s :: l).zip (π ++ [b]), (q.1 ≠ 0 ↔ q.2 = true) := by
  rw [List.zip_append la]
  simpa only [List.forall_mem_append, List.zip_cons_cons, List.zip_nil_right, List.forall_mem_singleton] using ⟨h, hs⟩

theorem either_way {P Y sums} {u : Sum} {k plain π g m args w ks n out} (t : ∀ i x, F.pre i x) (hs : ∀ v ∈ sums, v.Holds P Y F) (e : eitherWay P sums u k plain π = some g)
    (ld : P.Loaded m) (I : Sym.Ins m u.objs u.params args w) (pw : (u.params.zip args).Pairwise (PairOk u)) (oc : Expect.Outcomes ks π)
    (s1 : Shows X ((g.eval F w).take π.length) (testsWant π.length) ks) (s2 : Shows X ((g.eval F w).drop π.length) (resultWant n) out) (sh : out.headD [] = [0] ∨ out = refusal n) :
    ∃ r, Shows X (r.getLastD 0 :: r.dropLast) (resultWant n) out ∧ Edge.Call P Y u.name args m (u.Gives m args r) := by
  have one (e : oneWay P sums u π = some g) : ∃ r, Shows X (r.getLastD 0 :: r.dropLast) (resultWant n) out ∧ Edge.Call P Y u.name args m (u.Gives m args r) := by
    obtain ⟨g0, p0, p1⟩ := Option.bind_eq_some_iff.1 e
    exact conclude p1 (pathFn_sound t rules_ok hs p0 ld I pw) oc s1 s2
  unfold eitherWay at e
  split at e
  · exact one e
  cases b : bothWays P sums u k π with
  | none => exact one (by simpa [b] using e)
  | some g' =>
  obtain rfl : g' = g := by simpa [b] using e
  simp only [bothWays, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, guard] at b
  obtain ⟨f, ef, h, eh, _, c, rfl⟩ := b
  split at c
  case isFalse => cases c
  clear c; rename_i c
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at c
  obtain ⟨⟨⟨⟨l0, z0⟩, l1⟩, z1⟩, c⟩ := c
  have cf := pathFn_sound t rules_ok hs ef ld I pw
  have ch := pathFn_sound t rules_ok hs eh ld I pw
  have N : Inlines F .nil := fun _ _ h => by simp at h
  obtain ⟨a, s, y, la, ly, Ef⟩ := parts_of (E := f.eval F w) (by simpa [Fn.eval] using l0) (drop_eval (l := [0]) z0 w)
  obtain ⟨a', s', y', la', ly', Eh⟩ := parts_of (E := h.eval F w) (by simpa [Fn.eval] using l1) (drop_eval (l := [1]) z1 w)
  have cut {a : List W} {s y z} (la : a.length = π.length) (ly : List.length y = k) : (a ++ s :: (y ++ [z])).take (π.length + 1 + k) = a ++ s :: y := by
    rw [show a ++ s :: (y ++ [z]) = (a ++ s :: y) ++ [z] by simp]; exact List.take_left' (by simp; omega)
  have cut' {a : List W} {s y} (la : a.length = π.length) : (a ++ s :: y).take (π.length + 1) = a ++ [s] := by
    rw [show a ++ s :: y = (a ++ [s]) ++ y by simp]; exact List.take_left' (by simp; omega)
  have rest {a : List W} {s y b} (la : a.length = π.length) : (a ++ s :: y).drop (π ++ [b]).length = y := by
    rw [show a ++ s :: y = (a ++ [s]) ++ y by simp]; exact List.drop_left' (by simp; omega)
  rw [firsts_eval, Ef, cut la ly] at s1 s2
  have on := tests_on (E := a) oc (by rwa [List.take_left' la, ← List.take_of_length_le la.le] at s1)
  rw [List.drop_left' la] at s2
  rw [Ef, rest la] at cf
  rw [Eh, rest la'] at ch
  by_cases z : s = 0
  · exact ⟨_, by simpa [z] using s2, cf (on_last la on (by simp [z]))⟩
  have st := shows_status s2
  obtain rfl : out = refusal n := sh.resolve_left fun q => z (BitVec.eq_of_toNat_eq (List.cons.inj (st.symm.trans q)).1)
  obtain rfl : s = 1 := BitVec.eq_of_toNat_eq (by simpa [refusal] using st.symm)
  rcases c with ⟨c0, c⟩ | c <;> have c := sameFn_sound N c w <;> rw [firsts_eval, firsts_eval, Ef, Eh] at c
  · rw [cut' la, cut' la'] at c
    obtain ⟨rfl, q⟩ := List.append_inj c (la'.trans la.symm)
    obtain ⟨rfl, -⟩ := List.cons.inj q
    have := drop_eval (F := F) (l := .replicate k 0 ++ [1]) (c0.trans (by simp)) w
    rw [Eh, show π.length + 1 = (π ++ [true]).length by simp, rest la] at this
    rw [this] at ch
    exact ⟨_, by simpa using shows_refusal k n, ch (this ▸ on_last la on (by simp))⟩
  · rw [cut la ly, cut la' ly'] at c
    obtain ⟨rfl, q⟩ := List.append_inj c (la'.trans la.symm)
    obtain ⟨rfl, rfl⟩ := List.cons.inj q
    exact ⟨_, by simpa using s2, ch (on_last la on (by simp))⟩

theorem last_sound {R : ℕ} (ok : D.Ok C R) {P T aids jobs z lanes le a l o} (c : lastOk P D T aids jobs z lanes le a l o = true) (hl : le = X.le)
    (hb : ∀ F, SmallBase.Words.Modulus.Gives F T → Part F T.length aids → ∀ e ∈ lanes, Small.Means (Seam.flat X D.form.limbs) (ideal C R) (F.fn e.1) e.2.1 e.2.2) : AnswersOver C D R X P a l := by
  subst hl
  simp only [lastOk, lastlyOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Option.any_eq_true] at c
  obtain ⟨⟨⟨⟨ha, w⟩, out⟩, low⟩, c⟩ := c
  intro Y f J control O Lv ι d k h x y r s valid St m args v ld I pw giv
  have hn := Nat.min_le_right l D.form.size
  simp only [lastly] at c
  generalize min l D.form.size = n at *
  set r0 := T.length + aids.length
  obtain ⟨F, t, G, GT, GA, hs, op⟩ := world hn rfl w out low O Lv
  choose! fn e1 e2 e3 using c
  obtain ⟨π, hπ, ks, o, oc, s1, s2, ans⟩ := Small.runs_sound (X := Seam.flat X D.form.limbs) (F := F) ok ha e3 (fun π hπ g l k hg => by
    have kw := e2 π hπ _ hg
    simp only [beq_iff_eq] at kw
    cases ra : runAt n r0 g with
    | some i =>
      simp only [ra] at kw ⊢
      refine ⟨fun _ _ => nofun, fun _ e x => ?_⟩
      cases e
      obtain ⟨hi, hm, ev⟩ := op g i ra
      rw [ev, kw]
      exact ⟨computes_flat (low i hi) ((O i hm).2 _).1, ((O i hm).2 _).2⟩
    | none =>
      simp only [ra] at kw ⊢
      refine ⟨?_, nofun⟩
      cases e : lanes.lookup g with
      | none => exact fun _ _ => nofun
      | some l =>
        simp only [e, Option.map_some, Option.getD_some] at kw ⊢
        exact kw ▸ hb F GT GA (g, l) (by obtain ⟨a, b, e, -⟩ := List.lookup_eq_some_iff.1 e; simp [e])) giv St
  have e := e1 π hπ
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, guard] at e
  obtain ⟨g1, p1, g2, -, _, q, p2⟩ := e
  split at q
  case isFalse => cases q
  rename_i q'
  rw [← p2, ← sameFn_sound (G.inlines _) q'] at s1 s2
  obtain ⟨res, s, call⟩ := either_way t (fun u hu => hs u (List.mem_filter.1 hu).1) p1 ld I pw oc s1 s2 (answer_shape ha ans)
  exact ⟨res, o, call, (shows_flat (by simp [resultWant, lowArg])).1 s, ans⟩

end NistP.Small.Text
