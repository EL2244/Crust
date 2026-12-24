import AuthorizationDebts.CompletenessRaRjPaying
/-! Completeness: chains of debts, mv, a whole bundle, the statement. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.RecursiveRows.WideDebts.DebtCompleteness
open LedgerRules.ChainCircuits LedgerRules.Safe List LedgerRules.RecursiveRows.RecursiveSoundness
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {d : Nat} {alg : U} {X : Box W} {z : Sz}
local notation "DER" => Der o P Hs d alg X z
variable {a b x t u v e k : W} {an : U × W × W × W} {c : Option W} (hP : ∀ c, P.off c = false)
variable (o) in
/-- lj's debts: sn(..sn(e, k1).., kn), given from the end -/
def cs (e : W) : List W → W | [] => e | k :: l => sn o (cs e l) k
section
include hP
theorem turn (p : Pd o X k) : ∀ (l m : List W) e f, DER a (kp o (bw o x (sn o (cs o e l) (cs o f m))) c) → DER a (kp o (bw o x (sn o e (cs o f (l.reverse ++ m)))) c)
  | [], _, _, _, h => h
  | y :: l, m, e, f, h => by rw [reverse_cons, append_assoc]; exact turn p l (y :: m) e f (h.rot hP p)
theorem cs_app : ∀ l m : List W, cs o e (l ++ m) = cs o (cs o e m) l
  | [], _ => rfl | y :: l, m => congrArg (sn o · y) (cs_app l m)
/-- a chain stays a chain when ANY one of its rows is paid (so any subset, in any order) -/
theorem Der.chain (p : Pd o X k) {l} (m : k ∈ e :: l) (n : l ≠ []) (h : DER a (kp o (bw o x (cs o e l)) c)) : ∃ f r, k :: f :: r ~ e :: l ∧ DER a (kp o (bw o x (cs o f r)) c) := by
  obtain rfl | m := mem_cons.1 m
  · obtain _ | ⟨y, l⟩ := l
    · exact absurd rfl n
    exact ⟨y, l.reverse ++ [], by simp, ((turn hP p l [] _ y h).swap hP p).payR hP p⟩
  obtain ⟨_ | ⟨y, s⟩, t, rfl⟩ := append_of_mem m
  · exact ⟨e, t, .swap .., h.payR hP p⟩
  · have h := (turn hP p s [] _ y (by rw [← cs_app hP s (k :: t)]; exact h)).swap hP p
    have h : DER a (kp o (bw o x (RecursiveRows.sn o (cs o y (s.reverse ++ [])) (cs o e t))) c) :=
      mach_ex (m := [⟨true, false, false, true, false, false, cs o e (k :: t), cs o y (s.reverse ++ []), k, k, k, k⟩, ⟨true, true, false, false, true, true, cs o e t, k, zero o, k, k, k⟩]) false false (h.swap hP p) p.ra (by simp)
        (by simp [run, mach, ck, Ms.see, rebw, sw_on hP, cs])
    refine ⟨e, y :: (_ ++ t), ?_, (turn hP p _ t y e h).swap hP p⟩
    simp only [append_nil, reverse_reverse]; exact (Perm.swap ..).trans (.cons _ (perm_middle (l₁ := y :: s)).symm)
end
theorem Der.mv {w : RecursiveRows.Wit W} (h : DER a u) (c : w.ok o P (mv (z.mw + 1)) [o.H DomainTagNumber.it [u, a]]) : DER w.x (w.t o (mv (z.mw + 1))) :=
  Dv.step h h (.baseStep (.n _ [it o u a] w)) (fun K m _ => by simp only [St.ok, Step.ok, all_cons, all_nil, Bool.and_eq_true, contains_iff_mem]; exact ⟨⟨m, trivial⟩, c⟩) rfl (.inr rfl)
/-- cut, on lists of any words (bw too) -/
theorem Der.cut {A O} (h : DER a (list o A).1) (n : Near o P x an a) (N : A.Nodup) (c : O <+ A) (l : A.length ≤ z.mw + 1) : DER x (list o O).1 := let ⟨_, p, q, r⟩ := cut_ex n N c l; q ▸ r ▸ h.mv p
theorem Der.nil (h : DER a t) : DER a (zero o) := by
  obtain ⟨w, c, f, e⟩ := mv_ex (o := o) (P := P) (an := (0, a, a, a)) (n := z.mw) (u := t) (out := zero o) (s := at0 true t) (t := at0 false t) (e0 := false) (e1 := false)
    (p := replicate (z.mw + 1) ⟨false, false, false, t, t, t⟩ ++ []) (.inl rfl : Near o P a _ a) (by simp [Slot.ok, at0, ups, replicate]) (by simp [Slot.ok, at0, ups, replicate])
    (by rw [append_nil, length_replicate]) false (by rw [RecursiveRows.idle]; simp [walk])
  exact f ▸ e ▸ h.mv c
theorem Der.ls (h : DER a u) (k : DER a t) : DER a (ls o u t) := by
  obtain ⟨w, c, f, e⟩ := mv_ex (o := o) (P := P) (an := (0, a, a, a)) (n := z.mw) (u := RecursiveRows.sn o u t) (out := RecursiveRows.ls o u t) (s := at1 true t u) (t := at1 false u t) (e0 := false) (e1 := true)
    (p := replicate (z.mw + 1) ⟨false, false, false, t, t, t⟩ ++ []) (.inl rfl : Near o P a _ a) (by simp [Slot.ok, at1, ups, replicate, pair, RecursiveRows.sn, tg]) (by simp [Slot.ok, at1, ups, replicate, pair, RecursiveRows.sn, tg])
    (by rw [append_nil, length_replicate]) true (by rw [RecursiveRows.idle]; simp [walk, at1])
  exact f ▸ e ▸ (h.sn k).mv c
theorem der_level : ∀ l, (∀ y ∈ l, DER a y) → (level o false true l []).2.1 = [] ∧ ∀ y ∈ (level o false true l []).1, DER a y
  | p :: q :: r, h => by
    simp only [level, forall_mem_cons, tail_nil, headD_nil, ite_true] at *; exact ⟨(der_level r h.2.2).1, h.1.sn h.2.1, (der_level r h.2.2).2⟩
  | [p], h => ⟨rfl, h⟩
  | [], h => ⟨rfl, h⟩
theorem der_tree (z0 : DER a (zero o)) : ∀ n l, (∀ y ∈ l, DER a y) → DER a (tree o false true n l []).1
  | n + 1, p :: q :: r, h => by simp only [tree, (der_level _ h).1]; exact der_tree z0 n _ (der_level _ h).2
  | 0, [], _ | _ + 1, [], _ => z0
  | 0, p :: _, h | _ + 1, [p], h => h p (.head _)
theorem der_chain : ∀ (l : List W) y, DER a y → (∀ y ∈ l, DER a y) → DER a (chain o y (l.map (·, true))).1
  | [], _, h, _ => h
  | p :: l, _, h, k => der_chain l _ (h.ls (k p (.head _))) fun y m => k y (.tail _ m)
theorem der_lifts : ∀ ls a, unlift o P a ls = some b → DER b t → DER a t
  | [], _, e, h => Option.some.inj e ▸ h
  | l :: r, a, e, h => by
    simp only [unlift, Option.ite_none_right_eq_some] at e
    have n : Near o P a (l.e, l.rt, l.hr, l.sp) l.low := .inr (.inr ⟨l.path, by simp only [unlift, Option.ite_none_right_eq_some, and_true]; exact e.1⟩)
    exact Der.mg false n n (der_lifts r _ e.2 h) (der_lifts r _ e.2 h)
theorem der_parts (z0 : DER a t) {m} {ls : List (List W)} (u : ∀ y ∈ ls.flatten, DER a y) : DER a (parts o m ls).1 := by
  refine der_tree z0.nil _ _ (forall_mem_map.2 (forall_mem_map.2 fun l q => ?_))
  have u : ∀ t ∈ l, _ := fun t r => u t (mem_flatten.2 ⟨l, q, r⟩)
  unfold canon; split
  · exact u _ (.head _)
  · exact der_tree z0.nil _ _ (forall_mem_map.2 (forall_mem_map.2 fun y p => der_chain y _ z0.nil fun t q => u t (chunks_sub _ _ y p q)))
include hP
/-- A bundle of one range, at most n + 1 cells: V witnesses, S witnesses on (au, msg), the ok word u so far under its debts e, a last hash row r (or an idle one) that ends at need 0.
    Its word is derived under e and any more debt k; no signature on a link is read. -/
theorem bundle {y : Body W} {g : Rg W} {on n l r j e} (k : Option W) (ln : 0 < y.As.length ∧ y.As.length ≤ z.n + 1) (v : ∀ i < y.As.length, ∃ ls w, (R o P Hs box (.v (y.vpub o P a i)) (.v ls w)).isSome)
    (s : Nat → SWit W U Bool) (hs : ∀ i < y.As.length, (R o P Hs box (.s (y.spub o P i)) (.s (s i))).isSome ∧ g.au o d alg = (s i).au ∧ g.m = (s i).msg (val o) P (y.spub o P i))
    (h : DER b (wrap o u e)) (nr : Near o P a an b) (cu : g.cur o d alg on n l u) (ro : rows o X.sg d g.kr g.m [r] n l = some (0, j)) :
    DER a (wrap o (unit o (y.facts o P a)).1 (k.elim e fun k => some (more o e k))) := by
  have h := Der.mg false nr nr h h
  let q := (range y.As.length).map fun i => ((y.vpub o P a i).D (val o), y.spub o P i, s i)
  have t : DER a (full o false (q.map (·.1))).1 := der_tree h.nil _ _ (forall_mem_map.2 (forall_mem_map.2 fun i m => by
    obtain ⟨ls, w, r⟩ := v i (mem_range.1 m)
    obtain ⟨_, r⟩ := Option.isSome_iff_exists.1 r; obtain ⟨c, e, r⟩ := Option.bind_eq_some_iff.1 r
    exact der_lifts ls _ e (Der.lf (y := { y.vpub o P a i with anc := c }) (Option.isSome_iff_exists.2 ⟨_, r⟩))))
  have := Der.join hP (an := an) (q := q) k (t.sn h) (.inl rfl) .r .l cu ro ⟨ne_nil_of_length_pos (by simpa [q] using ln.1), by simp [q]; omega⟩ (forall_mem_map.2 fun i m => hs i (mem_range.1 m))
  simp only [unit, Body.facts, hP, map_flatMap, q, flatMap_map] at this ⊢; exact this
omit hP
/-- the statement: if each shown word is derived and each shown row passes Ver, Check's premise Ev.Ok has a derivation with no b = 1 node -/
theorem complete {vr m y0} {ls : List (List W)} {row} {p : Pack W} (n0 : y0 ∈ p) (one : ∀ y ∈ p, y.2.2 = a) (h : ∀ y ∈ p, DER a (wordC o (unit o (y.1.facts o P a)) (row y.1)).1) (r : ∀ y ∈ p, ∀ x, row y.1 = some x → vr x.1 x.2)
    (s : ∀ x, x ∈ ls.flatten ↔ x ∈ (Ev.els o P ⟨ls, a, row, []⟩ p).map (·.1)) : ∃ l, Ev.Ok o P Hs d alg X vr ⟨ls, a, row, l⟩ m p ∧ stps o P l = [] ∧ ∀ s ∈ l, fits z s := by
  obtain ⟨l, g, q⟩ := der_parts (m := m) (ls := ls) (h _ n0) fun x i => by
    obtain ⟨_, i2, rfl⟩ := mem_map.1 ((s x).1 i); obtain ⟨y, j, rfl⟩ := mem_map.1 i2; rw [one y j]; exact h y j
  exact ⟨l, ⟨g.1, one, q, fun x i => (s x).2 i, r⟩, g.2⟩
end LedgerRules.RecursiveRows.WideDebts.DebtCompleteness
#print axioms LedgerRules.RecursiveRows.WideDebts.DebtCompleteness.bundle
#print axioms LedgerRules.RecursiveRows.WideDebts.DebtCompleteness.complete
#print axioms LedgerRules.RecursiveRows.WideDebts.DebtCompleteness.Der.chain
