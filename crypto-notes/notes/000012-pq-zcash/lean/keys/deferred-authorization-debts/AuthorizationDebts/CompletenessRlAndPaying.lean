import AuthorizationDebts.LinkHashRowCompleteness
/-! Completeness: rl and its uses; paying; a whole bundle. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.RecursiveRows.WideDebts.DebtCompleteness
open LedgerRules.ChainCircuits LedgerRules.Safe List LedgerRules.RecursiveRows.RecursiveSoundness
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {d : Nat} {alg : U} {X : Box W} {z : Sz}
local notation "DV" => Dv o P Hs d alg X (fits z)
local notation "DER" => Der o P Hs d alg X z
variable {a b x t u v e k : W} {an : U × W × W × W} {g : Rg W} {n l : U} {r : Rb W} {on : Bool} (hP : ∀ c, P.off c = false) {fk fm : W} (fl : X.sg fk fm)
include hP
theorem rl_ex {e0 d1 y c} {x0 : Lf W} {L} (o1 ou eq lt ow : Bool) (h : DER a t) (nr : Near o P x an a) (p0 : At o t (wrap o u e0)) (p1 : At o t (rebw o o1 (full o false ((x0 :: L).map (·.u))).1 d1))
    (cu : g.cur o d alg on n l u) (ro : rows o X.sg d g.kr g.m [c] n l = some y) (ln : L.length ≤ z.n) (rp : ∀ q ∈ L, q.rep = false)
    (lv : ∀ q ∈ x0 :: L, (R o P Hs box (.s q.y) (.s q.w)).isSome ∧ (q.e → y.1 = 0 ∧ g.au o d alg = q.w.au ∧ g.m = q.w.msg (val o) P q.y) ∧ (q.m → ow ∧ q.u = bw o q.v d1))
    (tl : (eq → e0.getD d1 = d1) ∧ (e0.isSome → ou) ∧ (ow → ou) ∧ (o1 → ow)) : let T := (full o false ((x0 :: L).map (·.out o u))).1
    DER x (rebw o ou (if lt then sn o u T else T) (e0.elim d1 fun d0 => if ow then (if eq then d0 else sn o d0 d1) else d0)) := by
  obtain ⟨q, rfl, kq⟩ := kid t nr; obtain ⟨s0, c0, v0⟩ := p0; obtain ⟨s1, c1, v1⟩ := p1
  obtain ⟨j, jl, jb⟩ := tree_bits (o := o) (z.n + 1) L.length (z.n - L.length) (by omega)
  let pad : Lf W := { x0 with e := false, m := false, rep := false }
  let w : Rl W := ⟨⟨x, an.2.1, an.2.2.1, an.2.2.2, x, x, an.1, [q], [], false, false, false, [], [], []⟩, q.t, x, x, s0, s1, obOf u e0 d1, ⟨o1, (full o false ((x0 :: L).map (·.u))).1, d1⟩, g.gw o d alg on n l, c,
    (x0 :: L) ++ replicate (z.n - L.length) pad, j, ou, eq, lt, false, ow⟩
  have le : w.lv.length = z.n + 1 := by simp [w]; omega
  have tr : ∀ f : Lf W → W, (tree o false false w.lv.length (w.lv.map f) w.j).1 = (full o false ((x0 :: L).map f)).1 := fun f => by
    rw [le]; show (tree o false false _ (map f (_ ++ _)) j).1 = _; rw [map_append]; exact jb _ _ _ (by simp) (by simp) (by simp)
  have b0 : w.b0.val w.s0.v = u := by show (obOf u e0 d1).val s0.v = u; rw [v0]; exact (ob_ok (P := P)).2
  have := Dv.step h h (.r (it o q.t a) w y) (fun K m _ => by
    simp only [St.ok, Rl.ok, Bool.and_eq_true, contains_iff_mem, beq_iff_eq, all_eq_true, Rl.inn, tr]
    refine ⟨m, ⟨⟨⟨⟨⟨⟨⟨⟨?_, rfl⟩, c0⟩, c1⟩, v0 ▸ ob_ok.1⟩, ?_⟩, (core_ex (g := g) (by simp only [Rl.gw, b0]; exact cu) rfl).trans ro⟩, ?_⟩, ?_⟩, fun p i => ?_⟩
    · simp only [Wit.ok, w, zip_cons_cons, zip_nil_right, all_cons, Bool.and_eq_true]; exact ⟨⟨⟨rfl, rfl⟩, kq _ _ rfl rfl rfl, rfl⟩, rfl⟩
    · cases o1 <;> simp [Ob.ok, ck, w, v1, rebw]
    · cases o1 <;> simp [Ob.val, w, v1, rebw]
    · revert tl; simp only [Rl.tail, ck, hP, w, obOf]; cases eq <;> cases ou <;> cases ow <;> cases o1 <;> simp
    · obtain i | i := mem_append.1 i
      · have := lv p i; revert this; simp only [ck, hP, w, Rg.gw]; cases p.e <;> cases p.m <;> simp +contextual
      · cases eq_of_mem_replicate i; simpa [ck, pad] using (lv x0 (.head _)).1) rfl
    ⟨le, by show j.length = _; omega, fun p i => (mem_append.1 i).elim (rp p) fun i => by cases eq_of_mem_replicate i; rfl⟩
  simp only [St.root, St.kind, Rl.root, Rl.t2, Rl.t1, Rl.out, Rl.dd, tr, b0, sw_on hP] at this
  cases e0 <;> exact this
theorem idleS (a : W) : ∃ y w, (R o P Hs box (.s y) (.s w)).isSome :=
  ⟨⟨cellOf (val o) (rkOf (val o) P a ((replicate P.C a).map (owOf (val o) a))) a, 0, a, a⟩, ⟨a, a, a, replicate P.C a, 0, 1, []⟩, by simp [R, S, box, Par.ok, Chk.ok, Alg.le, val]⟩
/-- S items join their V words (the last hash row c may be idle), under the debts of the ok word and any more debt k (a dummy row): the bundle's word -/
theorem Der.join {e c y} {q : List (W × SPub W U × SWit W U Bool)} (k : Option W) (h : DER a t) (nr : Near o P x an a) (p0 : At o t (wrap o u e)) (p1 : At o t (full o false (q.map (·.1))).1) (cu : g.cur o d alg on n l u)
    (ro : rows o X.sg d g.kr g.m [c] n l = some (0, y)) (ln : q ≠ [] ∧ q.length ≤ z.n + 1) (s : ∀ i ∈ q, (R o P Hs box (.s i.2.1) (.s i.2.2)).isSome ∧ g.au o d alg = i.2.2.au ∧ g.m = i.2.2.msg (val o) P i.2.1) :
    DER x (wrap o (full o false (q.flatMap fun i => [i.1, itemS (val o) i.2.1])).1 (k.elim e fun k => some (more o e k))) := by
  obtain _ | ⟨i, q⟩ := q
  · exact absurd rfl ln.1
  let f : W × SPub W U × SWit W U Bool → Lf W := fun i => ⟨i.1, i.1, true, false, false, false, i.2.1, i.2.2⟩
  have := rl_ex hP (x0 := f i) (L := q.map f) (d1 := k.getD u) false (e.isSome || k.isSome) false false k.isSome h nr p0 (by rw [← map_cons, map_map]; exact p1) cu ro (by simpa using ln.2) (forall_mem_map.2 fun _ _ => rfl)
    (by rw [← map_cons]; exact forall_mem_map.2 fun i m => ⟨(s i m).1, fun _ => ⟨rfl, (s i m).2⟩, nofun⟩) (by simp +contextual)
  have e' := full_pairs (o := o) ((i :: q).map fun i => (i.1, itemS (val o) i.2.1))
  rw [flatMap_map, map_map] at e'; rw [← map_cons, map_map] at this; erw [e']; cases e <;> cases k <;> exact this
/-- one S item under the debts, for a delegate -/
theorem Der.alone {e c y i w} (h : DER a t) (nr : Near o P x an a) (p0 : At o t (wrap o u e)) (cu : g.cur o d alg on n l u) (ro : rows o X.sg d g.kr g.m [c] n l = some (0, y))
    (s : (R o P Hs box (.s i) (.s w)).isSome ∧ g.au o d alg = w.au ∧ g.m = w.msg (val o) P i) : DER x (wrap o (itemS (val o) i) e) := by
  have := rl_ex hP (x0 := ⟨t, t, true, true, false, false, i, w⟩) (L := []) (d1 := u) false e.isSome false false false h nr p0 .refl cu ro (Nat.zero_le _) nofun
    (forall_mem_singleton.2 ⟨s.1, fun _ => ⟨rfl, s.2⟩, nofun⟩) ⟨nofun, id, nofun, nofun⟩
  cases e <;> exact this
include fl
/-- rl with no row and no S: leaves (word, under d1?) -/
theorem rl_pass {e0 d1} {q : List (W × Bool)} (o1 ou eq lt ow : Bool) (h : DER a t) (nr : Near o P x an a) (p0 : At o t (wrap o u e0)) (p1 : At o t (rebw o o1 (full o false (q.map fun i => rebw o i.2 i.1 d1)).1 d1))
    (ln : q ≠ [] ∧ q.length ≤ z.n + 1) (m : ∀ i ∈ q, i.2 → ow) (tl : (eq → e0.getD d1 = d1) ∧ (e0.isSome → ou) ∧ (ow → ou) ∧ (o1 → ow)) : let T := (full o false (q.map (·.1))).1
    DER x (rebw o ou (if lt then sn o u T else T) (e0.elim d1 fun d0 => if ow then (if eq then d0 else sn o d0 d1) else d0)) := by
  obtain _ | ⟨i, q⟩ := q
  · exact absurd rfl ln.1
  obtain ⟨y, w, s⟩ := idleS (o := o) (Hs := Hs) hP a
  let f : W × Bool → Lf W := fun i => ⟨rebw o i.2 i.1 d1, i.1, false, false, i.2, false, y, w⟩
  have := rl_ex hP (g := ⟨1, a, a, a⟩) (on := false) (x0 := f i) (L := q.map f) o1 ou eq lt ow h nr p0 (by rw [← map_cons, map_map]; exact p1) ⟨rfl, rfl, UInt64.le_refl _⟩ (rows_fill fl 1) (by simpa using ln.2) (forall_mem_map.2 fun _ _ => rfl)
    (by rw [← map_cons]; exact forall_mem_map.2 fun i n => ⟨s, nofun, fun b => ⟨m i n b, ite_eq_left b⟩⟩) tl
  rwa [← map_cons, map_map, show (fun x : Lf W => x.out o u) ∘ f = (·.1) from funext fun | (_, false) | (_, true) => rfl] at this
/-- lift, unmerge, re-mask of any word (also of bw) -/
theorem Der.lift (h : DER a t) (nr : Near o P x an a) (p : At o t u) : DER x u :=
  rl_pass hP fl (e0 := none) (d1 := u) (q := [(u, false)]) false false false false false h nr p p ⟨nofun, by simp⟩ (by simp) (by simp)
/-- wrap under any word: a dummy row -/
theorem Der.wrap (h : DER a t) (nr : Near o P x an a) (p : At o t u) (k) : DER x (bw o u k) :=
  rl_pass hP fl (e0 := none) (d1 := k) (q := [(u, false)]) false true false false false h nr p p ⟨nofun, by simp⟩ (by simp) (by simp)
/-- more debt, by put -/
theorem Der.more (h : DER a t) (nr : Near o P x an a) (p : At o t (bw o u e)) (k) : DER x (bw o u (RecursiveRows.sn o e k)) := let ⟨y, w, s⟩ := idleS (o := o) (Hs := Hs) hP a
  rl_ex hP (g := ⟨1, a, a, a⟩) (on := false) (e0 := some e) (d1 := k) (x0 := ⟨t, t, false, false, false, true, y, w⟩) (L := []) false true false false true h nr p .refl ⟨rfl, rfl, UInt64.le_refl _⟩ (rows_fill fl 1) (Nat.zero_le _) nofun
    (forall_mem_singleton.2 ⟨s, nofun, nofun⟩) (by simp)
/-- two words, each under its debts, as one -/
theorem Der.glue {e0 e1} (h : DER a t) (nr : Near o P x an a) (p : At o t (DebtCompleteness.wrap o u e0)) (q : At o t (DebtCompleteness.wrap o v e1)) : DER x (DebtCompleteness.wrap o (RecursiveRows.sn o u v) (e1.elim e0 fun k => some (DebtCompleteness.more o e0 k))) := by
  have := rl_pass hP fl (d1 := e1.getD u) (q := [(v, false)]) e1.isSome (e0.isSome || e1.isSome) false true e1.isSome h nr p (by cases e1 <;> exact q) ⟨nofun, by simp⟩ (by simp) (by simp +contextual)
  cases e0 <;> cases e1 <;> exact this
theorem Der.glue_eq (h : DER a t) (nr : Near o P x an a) (p : At o t (bw o u e)) (q : At o t (bw o v e)) : DER x (bw o (RecursiveRows.sn o u v) e) :=
  rl_pass hP fl (e0 := some e) (d1 := e) (q := [(v, false)]) true true true true true h nr p q ⟨nofun, by simp⟩ (by simp) (by simp)
/-- handed parts bw(S, e) among the leaves: the tree under e -/
theorem Der.handed {q : List (W × Bool)} (h : DER a t) (nr : Near o P x an a) (p : At o t (full o false (q.map fun i => rebw o i.2 i.1 e)).1) (ln : q ≠ [] ∧ q.length ≤ z.n + 1) : DER x (bw o (full o false (q.map (·.1))).1 e) :=
  rl_pass hP fl (e0 := none) false true false false true h nr .refl p ln (by simp) (by simp)
end LedgerRules.RecursiveRows.WideDebts.DebtCompleteness
