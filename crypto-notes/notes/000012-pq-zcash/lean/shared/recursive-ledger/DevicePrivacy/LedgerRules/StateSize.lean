import LedgerRules.LiveNode
import DevicePrivacy.LedgerRules.TxidOrderDevice
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Size of the state, join from anchors, path upkeep, checked advice. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace DevicePrivacy.LedgerRules.ChainCircuits
open Safe
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist}
variable {vs : List (View W)} {as : List (Anc W)} {s s' : St W (Hs.S W)} {ch : List (Blk W)}

/-! A frontier is bound by its root and the count. -/
def bitsOf : Nat → Nat → List Bool | 0, _ => [] | d+1, n => (n % 2 == 1) :: bitsOf d (n / 2)
theorem frOf_shape (t d) (xs : List W) : (frOf o t d xs).map (·.isSome) = bitsOf d xs.length := by
  induction d generalizing xs with
  | zero => simp [bitsOf, List.eq_nil_of_length_eq_zero (frOf_length o t 0 xs)]
  | succ d ih =>
    rw [frOf_succ, List.map_cons, ih, AppendTrees.upF_length, bitsOf, AppendTrees.odd_eq]; congr 1
    by_cases c : xs.length % 2 = 1
    · simp [c]; omega
    · simp [c]
variable (o) in
def frCalls (t : Nat) : Option W → Fr W → List (Call W)
  | _, [] => []
  | c, f :: r => (match c, f with
      | none, none => [] | some a, none => [(t, [a, zero o])] | a, some l => [(t, [l, a.getD (zero o)])]) ++
      frCalls t (Fr.up o t c f) r
theorem fr_bind' {D t} (nc : NC o.H (zero o) D) {f g : Fr W} {c c'} (a : frCalls o t c f ⊆ D) (b : frCalls o t c' g ⊆ D)
    (sh : f.map (·.isSome) = g.map (·.isSome)) (sc : c.isSome = c'.isSome)
    (e : (f.foldl (Fr.up o t) c).getD (zero o) = (g.foldl (Fr.up o t) c').getD (zero o)) : f = g ∧ c = c' := by
  induction f generalizing g c c' with
  | nil => cases g with
    | nil => cases c <;> cases c' <;> simp_all
    | cons => simp at sh
  | cons x r ih => cases g with
    | nil => simp at sh
    | cons y q =>
      simp only [List.map_cons, List.cons.injEq] at sh
      have a := List.append_subset.1 a; have b := List.append_subset.1 b
      obtain ⟨rfl, u⟩ := ih a.2 b.2 sh.2 (by cases c <;> cases c' <;> cases x <;> cases y <;> simp_all [Fr.up]) e
      cases c <;> cases c' <;> cases x <;> cases y <;> simp at sh sc <;> simp only [Fr.up, Option.some.injEq] at u
      · simp
      all_goals have := (nc.args (a.1 (.head _)) (b.1 (.head _)) u).2; simp_all
theorem fr_bind {D t d xs} (nc : NC o.H (zero o) D) {f : Fr W} (a : frCalls o t none f ⊆ D) (b : frCalls o t none (frOf o t d xs) ⊆ D)
    (sh : f.map (·.isSome) = bitsOf d xs.length) (e : f.root o t = (frOf o t d xs).root o t) : f = frOf o t d xs :=
  (fr_bind' nc a b (sh.trans (frOf_shape t d xs).symm) rfl e).1
theorem size_list (l : List (Doc W)) : (Doc.list l).size = (l.map fun d => max 1 d.size).sum := by
  induction l <;> simp [Doc.list, Doc.size, *]
theorem size_ws (l : List W) : (Doc.ws l).size = l.length := by
  induction l with
  | nil => rfl
  | cons a r ih => simp only [Doc.ws, List.map_cons, Doc.list, Doc.size, List.length_cons] at *; omega
theorem size_fr (f : Fr W) : f.doc.size = f.length := by
  rw [Fr.doc, size_list]
  induction f with
  | nil => rfl
  | cons a r ih => cases a <;> simp [size_ws] at ih ⊢ <;> omega
/-- the sp frontier is a function of the anchors held and one word -/
theorem Spec.spf' (law : Sound o P Hs) (h : Spec o P Hs vs as s) :
    s.spf = frOf o DomainTagNumber.sp (P.lgE + 1) ((s.ancs.reverse.filter fun y => P.x y.1 = P.x s.n).map (·.2)) ++
      [some (root o DomainTagNumber.sp (P.lgE + 1) (oldOf o P as s.n))] := by
  rw [h.spf, h.ancs]
  simp only [List.reverse_reverse, List.filter_map, List.filter_filter, List.map_map]
  congr 2
  refine congrArg _ (List.filter_congr fun y _ => ?_)
  have := law.tip s.n
  by_cases q : P.x y.n = P.x s.n <;> simp [q]; omega
theorem filter_ge_len (h : Ancs o P Hs vs as) (p : Anc W → Bool) (m) (hp : ∀ y, p y = true → m ≤ y.n) :
    (as.filter p).length ≤ vs.length + 1 - m := by
  rw [← List.take_append_drop m as, List.filter_append, List.filter_eq_nil_iff.2]
  · have := List.length_filter_le p (as.drop m); have := h.len; simp at *; omega
  · intro y e c; have := mem_take_n (fun i an e => (h.opn i an e).1) e; have := hp y c; omega
/-- anchors held: those since the start of the previous epoch, at most 2E - cut -/
theorem Spec.ancs_len (law : Sound o P Hs) (h : Spec o P Hs vs as s) :
    s.ancs.length ≤ s.n + 1 - (s.n / P.E - 1) * P.E ∧ s.ancs.length + law.cut ≤ 2 * P.E := by
  have := law.exp.1
  rw [h.ancs, List.length_reverse, List.length_map]
  constructor
  · refine h.n ▸ filter_ge_len h.anc _ _ fun y c => ?_
    have c := of_decide_eq_true c; have a := law.exp.2 (P.x y.n); have := P.x_lo y.n
    have : vs.length / P.E < P.x y.n + 2 := (Nat.div_lt_iff_lt_mul P.E_pos).2 (by omega)
    have := Nat.mul_le_mul_right P.E (show vs.length / P.E - 1 ≤ P.x y.n by omega); omega
  · have := filter_ge_len h.anc (fun y => s.n ≤ Hs.exp (P.x y.n)) (s.n + 1 + law.cut - 2 * P.E) fun y c => by
      have := of_decide_eq_true c; have := (law.life y.n).2.2; omega
    have := h.n; omega
theorem sum_le {α} (l : List α) (f : α → Nat) (k) (h : ∀ a ∈ l, f a ≤ k) : (l.map f).sum ≤ k * l.length := by
  induction l with
  | nil => simp
  | cons a r ih => have := h a (.head _); have := ih fun b m => h b (.tail _ m); simp [Nat.mul_add]; omega
theorem size_nat {n : Nat} (h : n < 2 ^ 64) : (Doc.n n : Doc W).size = 1 := by
  have : n.log2 < 64 := by
    by_cases c : n = 0
    · simp [c]
    · exact (Nat.log2_lt c).2 h
  simp [Doc.size]; omega
/-- size in words: height, three frontiers, two words an anchor, the slot -/
theorem Spec.size (hP : P.Ok) (h : Spec o P Hs vs as s) :
    (dSt Hs.doc s).size ≤ 2 * P.dH + P.lgE + 9 + 2 * s.ancs.length + (Hs.doc s.hs).size := by
  have d : s.last.length ≤ P.dH + 2 := by
    rw [h.last]; split
    · simp
    · have := List.length_filterMap_le id (frOf o DomainTagNumber.nd P.dH ((vs.take (P.x s.n * P.E + P.lag)).map (·.root)))
      rw [frOf_length] at this; rw [List.length_append]
      cases as[P.x s.n * P.E + P.lag]? <;> simp only [Option.toList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.length_cons, List.length_nil] <;> omega
  have a : s.fr.length = P.dH := by rw [h.fr, frOf_length]
  have b : s.spf.length = P.lgE + 2 := by rw [h.spf]; simp
  have l5 : s.n < 2 ^ 64 := by have := h.room; have := Nat.pow_le_pow_right (n := 2) (by omega) hP.d.2; omega
  have l6 := sum_le s.ancs (fun y => max 1 (Doc.cons (.n y.1) (.w y.2) : Doc W).size) 2 fun y m => by
    obtain ⟨⟨an, e, _⟩, _⟩ := h.known.1 m
    have := h.anc.le e; have := h.n
    show max 1 (max 1 (Doc.n _ : Doc W).size + 1) ≤ 2
    rw [size_nat (by omega)]; omega
  simp only [dSt, dl, size_list, size_fr, size_ws, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, size_nat l5,
    List.map_map, Function.comp_def] at *
  omega

variable (o) in
/-- an opening (e, rt, hr, old, cur) of an anchor word, and its calls -/
def openW (P : Par) (e : U) (rt hr old cur : W) : W := ancOf (val o) P e rt hr (o.H DomainTagNumber.sp [old, cur])
variable (o) in
def openWC (e : U) (rt hr old cur : W) : List (Call W) := [ancC o e rt hr (o.H DomainTagNumber.sp [old, cur]), (DomainTagNumber.sp, [old, cur])]
theorem Ancs.open (hP : P.Ok) (h : Ancs o P Hs vs as) {D} (nc : NC o.H (zero o) D) (d : ancsC o P as ⊆ D) {an} (m : an ∈ as)
    {e rt hr old cur} (d1 : openWC o e rt hr old cur ⊆ D) (q : openW o P e rt hr old cur = an.word o P) :
    rt = an.rt ∧ hr = an.hr ∧ old = root o DomainTagNumber.sp (P.lgE + 1) (oldOf o P as an.n) := by
  rw [Anc.word, openW, ancOf_eq hP, ancOf_eq hP] at q
  have q := (nc.args (d1 (.head _)) (d (List.mem_flatMap.2 ⟨an, m, .head _⟩)) q).2
  simp only [List.cons.injEq] at q
  have k2 := q.2.2.2.1.trans (h.opn _ an (h.idx m)).2.2.2
  rw [spW] at k2; split at k2
  · exact (nc.ne (d1 (.tail _ (.head _))) k2).elim
  · exact ⟨q.2.1, q.2.2.1,
      (List.cons.inj (nc.args (d1 (.tail _ (.head _))) (d (List.mem_flatMap.2 ⟨an, m, .tail _ (.head _)⟩)) k2).2).1⟩
variable (o P) in
/-- Join: height and live anchors from headers, two frontiers and three words from anyone, the slot's state. -/
def rebuild {X} (n : Nat) (an : List (Nat × W)) (fr : Fr W) (old : W) (hs : X) (last : List W) : St W X :=
  ⟨n, fr, frOf o DomainTagNumber.sp (P.lgE + 1) ((an.reverse.filter fun y => P.x y.1 = P.x n).map (·.2)) ++ [some old], an, hs, last⟩
/-- openings of the tip's anchor and of the last anchor of the index before give the state; no state hash is used -/
theorem Spec.join (hP : P.Ok) (law : Sound o P Hs) (h : Spec o P Hs vs as s) {D} (nc : NC o.H (zero o) D) (d : ancsC o P as ⊆ D)
    {fr fr' : Fr W} {e hr old cur e' hr' old' cur'} (sh : fr.map (·.isSome) = bitsOf P.dH s.n)
    (sh' : fr'.map (·.isSome) = bitsOf P.dH (P.x s.n * P.E + P.lag))
    (q : (as[s.n]?).map (·.word o P) = some (openW o P e (fr.root o DomainTagNumber.nd) hr old cur))
    (q' : (as[P.x s.n * P.E + P.lag]?).map (·.word o P) = some (openW o P e' (fr'.root o DomainTagNumber.nd) hr' old' cur'))
    (d1 : openWC o e (fr.root o DomainTagNumber.nd) hr old cur ⊆ D) (d2 : openWC o e' (fr'.root o DomainTagNumber.nd) hr' old' cur' ⊆ D)
    (d3 : frCalls o DomainTagNumber.nd none fr ⊆ D) (d4 : frCalls o DomainTagNumber.nd none s.fr ⊆ D) (d5 : frCalls o DomainTagNumber.nd none fr' ⊆ D)
    (d6 : frCalls o DomainTagNumber.nd none (frOf o DomainTagNumber.nd P.dH ((vs.take (P.x s.n * P.E + P.lag)).map (·.root))) ⊆ D) (z : P.x s.n ≠ 0) :
    rebuild o P s.n s.ancs fr old s.hs (fr'.filterMap id ++ [hr', old']) = s ∧ hr = Hs.root o s.hs := by
  obtain ⟨an, e1, e2, e3⟩ := h.tip
  rw [e1] at q
  obtain ⟨a1, a2, a3⟩ := h.anc.open hP nc d (List.mem_of_getElem? e1) d1 (Option.some.inj q).symm
  obtain ⟨an', e1', q'⟩ := Option.map_eq_some_iff.1 q'
  obtain ⟨b1, b2, b3⟩ := h.anc.open hP nc d (List.mem_of_getElem? e1') d2 q'.symm
  have k1 : fr = s.fr := by
    rw [h.fr] at d4 e2 ⊢
    exact fr_bind nc d3 d4 (by simpa [h.n] using sh) (a1.trans e2)
  have l := h.anc.le e1'; have := h.room; have := h.n
  have k3 := fr_bind nc d5 d6 (by simpa [Nat.min_eq_left l] using sh')
    (by rw [b1, (h.anc.opn _ _ e1').2.1, frOf_root _ _ _ _ (by simp; omega)])
  have k2 : fr'.filterMap id ++ [hr', old'] = s.last := by rw [h.last, if_neg z, e1', k3, b2, b3]; rfl
  exact ⟨by rw [rebuild, k1, k2, a3, (h.anc.opn _ _ e1).1, ← h.spf' law], a2.trans e3⟩

/-- on the model: the upper path follows from block roots, one word a block -/
theorem upkeep (t d) (rs new : List W) (h) (l : h < rs.length) (c : h < 2 ^ d) :
    (new.foldl (AppendTrees.follow (nd o t) (zero o) h) (pathOf o t d rs h, AppendTrees.fr (nd o t) rs, rs.length)).1 =
      pathOf o t d (rs ++ new) h := by
  rw [pathOf_eq _ _ _ _ _ c, pathOf_eq _ _ _ _ _ c, AppendTrees.follow_path _ _ _ _ _ _ l]
variable (o P) in
/-- calls of the note tree under anchor n -/
def treeCalls (ls : List (List W)) : List (Call W) :=
  ls.flatMap (rootCalls o DomainTagNumber.nd P.dI) ++ rootCalls o DomainTagNumber.nd P.dH (ls.map (root o DomainTagNumber.nd P.dI))
/-- a path that climbs to rt names a filed position and is its path -/
theorem path_sound {D} (nc : NC o.H (zero o) D) {ls : List (List W)} {x} {p : Path W Bool} (a : climbCalls o DomainTagNumber.nd x p ⊆ D)
    (b : treeCalls o P ls ⊆ D) (l : p.length = P.dI + P.dH) (nz : x ≠ zero o)
    (e : (val o).climb DomainTagNumber.nd x p = root o DomainTagNumber.nd P.dH (ls.map (root o DomainTagNumber.nd P.dI))) :
    ∃ h i, (ls.getD h [])[i]? = some x ∧
      p = pathOf o DomainTagNumber.nd P.dI (ls.getD h []) i ++ pathOf o DomainTagNumber.nd P.dH (ls.map (root o DomainTagNumber.nd P.dI)) h := by
  have b := List.append_subset.1 b
  rw [← List.take_append_drop P.dI p] at a e
  rw [climb_app] at e
  simp only [climbCalls, calls_append, tag, List.map_append, List.append_subset, ← climb_eq] at a
  obtain ⟨u1, u2⟩ := climb_unique o nc a.2 b.2 (by simp [l]) e
  generalize ofBits ((p.drop P.dI).map (·.1)) = h at u1 u2
  have g : (ls.map (root o DomainTagNumber.nd P.dI)).getD h (zero o) = root o DomainTagNumber.nd P.dI (ls.getD h []) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases ls[h]? <;> simp [root_eq]
  have k : rootCalls o DomainTagNumber.nd P.dI (ls.getD h []) ⊆ D := by
    rw [List.getD_eq_getElem?_getD]
    cases q : ls[h]? with
    | none => simp [rootCalls, tcalls_nil, tag]
    | some y => exact fun c m => b.1 (List.mem_flatMap.2 ⟨y, List.mem_of_getElem? q, m⟩)
  obtain ⟨v1, v2⟩ := climb_unique o nc a.1 k (by simp [l]) (u1.trans g)
  refine ⟨h, _, ?_, by rw [← v2, ← u2, List.take_append_drop]⟩
  rw [List.getD_eq_getElem?_getD] at v1
  cases q : (ls.getD h [])[ofBits ((p.take P.dI).map (·.1))]? with
  | none => rw [q] at v1; exact (nz v1).elim
  | some y => rw [q] at v1; exact congrArg _ v1.symm
/-- a cached path that checks is the path that the archive gives, when the leaf is filed once -/
theorem find_unique {X D} (nc : NC o.H (zero o) D) {a : Arch W X} (hv : a.views.map (·.root) = a.leaves.map (root o DomainTagNumber.nd P.dI))
    {n x} {p : Path W Bool} (c1 : climbCalls o DomainTagNumber.nd x p ⊆ D) (c2 : treeCalls o P (a.leaves.take n) ⊆ D)
    (l : p.length = P.dI + P.dH) (nz : x ≠ zero o)
    (e : (val o).climb DomainTagNumber.nd x p = root o DomainTagNumber.nd P.dH ((a.views.take n).map (·.root)))
    (one : ∀ h i h' i' : Nat, (a.leaves.getD h [])[i]? = some x → (a.leaves.getD h' [])[i']? = some x → h = h' ∧ i = i') :
    a.find o P n x = some p := by
  have r : (a.views.take n).map (·.root) = (a.leaves.take n).map (root o DomainTagNumber.nd P.dI) := by rw [List.map_take, hv, List.map_take]
  obtain ⟨h, i, m, rfl⟩ := path_sound nc c1 c2 l nz (r ▸ e)
  have hl : h < (a.leaves.take n).length := Nat.lt_of_not_le fun q => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none q] at m
  have g : ∀ j, j < (a.leaves.take n).length → (a.leaves.take n).getD j [] = a.leaves.getD j [] := fun j q => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take]; rw [if_pos (by simp at q; omega)]
  unfold Arch.find
  cases q : (a.leaves.take n).findIdx? (·.contains x) with
  | none =>
    have := List.findIdx?_eq_none_iff.1 q _ (List.getElem_mem hl)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl] at m
    exact absurd (List.mem_of_getElem? m) (by simpa [-List.getElem_take] using this)
  | some h' =>
    obtain ⟨hi, pi, _⟩ := List.findIdx?_eq_some_iff_getElem.1 q
    have m' : x ∈ a.leaves.getD h' [] := by
      rw [← g _ hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; simpa using pi
    rw [g _ hl] at m
    obtain ⟨rfl, rfl⟩ := one _ _ _ _ m (show (a.leaves.getD h' [])[(a.leaves.getD h' []).idxOf x]? = some x by
      rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem m'), List.getElem_idxOf])
    simp only [bind, Option.bind, pure, r, g _ hl]
end DevicePrivacy.LedgerRules.ChainCircuits
