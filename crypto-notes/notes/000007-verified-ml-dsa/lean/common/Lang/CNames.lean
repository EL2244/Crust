import Lang.CNamesB
import Lang.NamesProg
/-! Names, from facts that the kernel evaluates once for each procedure. -/
namespace MlDsa.Lang.C
variable {h : Head} {ts : List Table} {qs : List Proc}

def ext (k : Nat) (s : String) : Nat := s.toByteArray.data.toList.foldl (fun a c => a * 256 + c.toNat) k
theorem key_app (a b : String) : key (a ++ b) = ext (key a) b := by simp [key, ext, String.toByteArray_append, List.foldl_append]
def bits (m : Nat) : List Nat → Nat | [] => 0 | k :: r => Nat.lor (bits m r) (Nat.pow 2 (k % m))
def out (m : Nat) (l : List Nat) (k : Nat) : Bool := !(bits m l).testBit (k % m) || !l.contains k
def uniq (m : Nat) : List Nat → Bool | [] => true | k :: r => out m r k && uniq m r
theorem out_ok {m k : Nat} {l : List Nat} (o : out m l k = true) : k ∉ l := fun z => by
  have : ∀ l : List Nat, k ∈ l → (bits m l).testBit (k % m) = true := fun l z => by
    induction l with
    | nil => cases z
    | cons a r ih =>
      show (bits m r ||| 2 ^ (a % m)).testBit _ = true
      rw [Nat.testBit_or]
      rcases List.mem_cons.1 z with rfl | z
      · simp
      · simp [ih z]
  simp [out, this l z, z] at o
theorem uniq_ok {m : Nat} : ∀ {l : List Nat}, uniq m l = true → l.Nodup
  | [], _ => List.nodup_nil
  | _ :: _, u => by simp only [uniq, Bool.and_eq_true] at u; exact List.nodup_cons.2 ⟨out_ok u.1, uniq_ok u.2⟩

def word (n : String) : Bool := n.toList.all fun c => c.isAlphanum || c == '_'
def plain0 (n : String) : Bool := n.toList.head?.any Char.isAlpha && word n && (n.toList.any Char.isLower || !n.toList.contains '_')
theorem plain_app {n : String} (k : plain0 n = true) : plain n = true ∧ plain (n ++ "_") = true ∧ plain (n ++ "_end") = true ∧
    plain (n ++ "_len") = true := by
  have e1 : "_".toList = ['_'] := by decide
  have e2 : "_end".toList = ['_', 'e', 'n', 'd'] := by decide
  have e3 : "_len".toList = ['_', 'l', 'e', 'n'] := by decide
  simp only [plain0, word, Bool.and_eq_true] at k
  simp only [plain, String.toList_append, e1, e2, e3, List.all_append, List.any_append, List.dropLast_concat, k.1.2, Bool.and_eq_true]
  generalize n.toList = l at k
  obtain ⟨⟨a, -⟩, c⟩ := k
  cases l with
  | nil => cases a
  | cons x r =>
    refine ⟨⟨⟨a, trivial⟩, ?_⟩, ⟨⟨a, trivial, by decide⟩, ?_⟩, ⟨⟨a, trivial, by decide⟩, by simp⟩, ⟨a, trivial, by decide⟩, by simp⟩
    · rcases Bool.or_eq_true_iff.1 c with c | c
      · simp only [c, Bool.true_or]
      · have : ¬ '_' ∈ (x :: r).dropLast := fun z => by simp [List.dropLast_subset _ z] at c
        simp [this]
    · rcases Bool.or_eq_true_iff.1 c with c | c <;> simp only [c, Bool.true_or, Bool.or_true]
theorem plain_pre {n : String} (k : word n = true) : plain ("p_" ++ n) = true ∧ plain ("mldsa_" ++ n) = true ∧
    plain ("mldsa_" ++ n ++ "_body") = true := by
  have e1 : "p_".toList = ['p', '_'] := by decide
  have e2 : "mldsa_".toList = ['m', 'l', 'd', 's', 'a', '_'] := by decide
  have e3 : "_body".toList = ['_', 'b', 'o', 'd', 'y'] := by decide
  simp only [word] at k
  simp only [plain, String.toList_append, e1, e2, e3, List.all_append, List.any_append, k]
  simp
theorem name_or (n : String) : name n = n ∨ name n = n ++ "_" := by unfold name; split <;> simp
theorem name_res {n : String} (k : reserved.contains n = true) : name n = n ++ "_" := by unfold name; simp [-List.contains_eq_mem, k]

def cands (f : String → String) (h : Head) : Ids :=
  h.vars.zipIdx.map (fun (v, x) => (f v.name, .var x)) ++ (h.params ++ h.locals).zipIdx.map fun (a, j) => (f a.name, .arr j)
def lens (h : Head) : Ids := (h.params.zipIdx.filter (·.1.size.isNone)).map fun (a, j) => (a.name ++ "_len", .len j)
def both (h : Head) : Ids :=
  cands id h ++ cands (· ++ "_") h ++ h.vars.zipIdx.map (fun (v, x) => (v.name ++ "_end", .last x)) ++ lens h
def bothKeys (h : Head) : List Nat := h.names.map key ++ h.names.map (fun n => ext (key n) "_") ++ h.vars.map (fun v => ext (key v.name) "_end") ++
  (h.params.zipIdx.filter (·.1.size.isNone)).map fun a => ext (key a.1.name) "_len"
theorem zip_map {α β : Type} (l : List α) (f : α → β) : l.zipIdx.map (fun x => f x.1) = l.map f := by
  rw [← List.zipIdx_map_fst 0 l, List.map_map, List.zipIdx_map_fst]; rfl
theorem both_keys : ((both h).map (·.1)).map key = bothKeys h := by
  simp only [both, bothKeys, cands, lens, Head.names, List.map_append, List.map_map, Function.comp_def, key_app, id]
  rw [zip_map h.vars fun v => key v.name, zip_map h.vars fun v => ext (key v.name) "_", zip_map h.vars fun v => ext (key v.name) "_end",
    zip_map (h.params ++ h.locals) fun v => key v.name, zip_map (h.params ++ h.locals) fun v => ext (key v.name) "_"]
  simp only [List.map_append]
def outerOf (T : List Table) (L E : List Proc) : List String :=
  taken ++ (fns.map (·.name) ++ T.map (global ·.name) ++ L.map (global ·.head.name)) ++
    E.flatMap fun p => ["mldsa_" ++ p.head.name, "mldsa_" ++ p.head.name ++ "_body"]
def outerKeys (T : List Table) (L E : List Proc) : List Nat :=
  taken.map key ++ (fns.map (key ·.name) ++ T.map (ext (key "p_") ·.name) ++ L.map (ext (key "p_") ·.head.name)) ++
    E.flatMap fun p => [ext (key "mldsa_") p.head.name, ext (ext (key "mldsa_") p.head.name) "_body"]
theorem outer_keys {T L E} : (outerOf T L E).map key = outerKeys T L E := by
  simp only [outerOf, outerKeys, List.map_append, List.map_map, List.map_flatMap, Function.comp_def, global, key_app, List.map_cons, List.map_nil]
def good (G : List Nat) (p : Proc) : Bool :=
  inS p.head p.body && inE p.head p.res && uniq 4093 (bothKeys p.head) && word p.head.name &&
    p.head.names.all fun n => plain0 n && (out 65521 G (key n) || reserved.contains n) && out 65521 G (ext (key n) "_") &&
      out 65521 G (ext (key n) "_end") && out 65521 G (ext (key n) "_len")
theorem fixed_plain : (taken ++ fns.map (·.name)).all plain = true := by decide +kernel

theorem zip_mem {α : Type} {l : List α} {x : Nat} (d : α) (k : x < l.length) : (l.getD x d, x) ∈ l.zipIdx :=
  List.mem_zipIdx_iff_getElem?.2 (by simp [List.getD, List.getElem?_eq_getElem k])
theorem zip_get {α : Type} {l : List α} {a : α} {x : Nat} (d : α) (k : (a, x) ∈ l.zipIdx) : x < l.length ∧ l.getD x d = a :=
  have e : l[x]? = some a := List.mem_zipIdx_iff_getElem?.1 k
  ⟨(List.getElem?_eq_some_iff.1 e).1, by simp [List.getD, e]⟩
theorem get_mem {α : Type} {l : List α} {x : Nat} (d : α) (k : x < l.length) : l.getD x d ∈ l := by
  simp [List.getD, List.getElem?_eq_getElem k]
theorem arr_param {a : Nat} (k : a < h.params.length) (d : Arr) : h.arr a = h.params.getD a d := by
  simp [Head.arr, List.getD, List.getElem?_append_left k, List.getElem?_eq_getElem k]
theorem len_mem {a : Nat} (k : a < h.params.length) (e : (h.arr a).size = none) : ((h.arr a).name ++ "_len", Key.len a) ∈ lens h :=
  List.mem_map.2 ⟨(h.arr a, a), List.mem_filter.2 ⟨arr_param k (h.arr a) ▸ zip_mem _ k, by simp [e]⟩, rfl⟩
theorem declared_all : All h ts qs (declared h) := by
  refine (All.app (fun u m => ?_) fun u m => ?_).app fun u m => ?_ <;> obtain ⟨⟨a, j⟩, z, rfl⟩ := List.mem_map.1 m
  · have e : (h.vars.take h.nargs)[j]? = some a := List.mem_zipIdx_iff_getElem?.1 z
    rw [List.getElem?_take] at e
    split at e
    · have := zip_get ⟨"", .u64, .sec⟩ (List.mem_zipIdx_iff_getElem?.2 e : (a, j) ∈ h.vars.zipIdx)
      exact this.2 ▸ .var this.1
    · cases e
  · have := zip_get (⟨"", .u8, .sec, none, false⟩ : Arr) z
    exact this.2 ▸ .arr this.1
  · obtain ⟨z, y⟩ := List.mem_filter.1 z
    have := zip_get a z
    have e : h.arr j = a := (arr_param this.1 a).trans this.2
    exact e ▸ .len this.1 (by simpa [e] using y)
theorem Src.cand {u : String × Key} (s : Src h ts qs u) (i : u.2.inner = true) : u ∈ both h ∧
    ∃ n ∈ h.names, u.1 = name n ∨ u.1 = n ++ "_end" ∨ u.1 = n ++ "_len" := by
  have v : ∀ {x}, x < h.vars.length → (h.var x).name ∈ h.names := fun k => List.mem_append_left _ (List.mem_map_of_mem (get_mem _ k))
  have a : ∀ {x}, x < (h.params ++ h.locals).length → (h.arr x).name ∈ h.names := fun k =>
    List.mem_append_right _ (List.mem_map_of_mem (get_mem _ k))
  have c : ∀ n y, (∀ f, (f n, y) ∈ cands f h) → (name n, y) ∈ both h := fun n y k => List.mem_append_left _ (List.mem_append_left _
    ((name_or n).elim (fun e => by rw [e]; exact List.mem_append_left _ (k id)) fun e => by
      rw [e]; exact List.mem_append_right _ (k (· ++ "_"))))
  cases s with
  | var k => exact ⟨c _ _ fun _ => List.mem_append_left _ (List.mem_map.2 ⟨_, zip_mem _ k, rfl⟩), _, v k, .inl rfl⟩
  | last k => exact ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨_, zip_mem _ k, rfl⟩)), _, v k, .inr (.inl rfl)⟩
  | arr k => exact ⟨c _ _ fun _ => List.mem_append_right _ (List.mem_map.2 ⟨_, zip_mem _ k, rfl⟩), _, a k, .inl rfl⟩
  | len k e => exact ⟨List.mem_append_right _ (len_mem k e), _, a (by rw [List.length_append]; omega), .inr (.inr rfl)⟩
  | help | tab | fn => cases i
theorem Src.decl {u : String × Key} (s : Src h ts qs u) (e : ∃ a, u.2 = .arr a ∨ u.2 = .len a) : u ∈ declared h := by
  obtain ⟨a, e⟩ := e
  cases s with
  | arr k => exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨_, zip_mem _ k, rfl⟩))
  | len k z => exact List.mem_append_right _ (len_mem k z)
  | var | last | help | tab | fn => rcases e with e | e <;> cases e
theorem Src.one {u v : String × Key} (a : Src h ts qs u) (b : Src h ts qs v) (i : u.2.inner = true) (e : u.2 = v.2) : u.1 = v.1 := by
  cases a <;> cases b <;> first | (cases e; rfl) | cases e | cases i
theorem Src.top {P : Program} {v : String × Key} (s : Src h P.tables P.procs v) (i : v.2.inner = false) : v ∈ atTop P := by
  cases s with
  | var | last | arr | len => cases i
  | help k => exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨_, k, rfl⟩))
  | tab k => exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨_, k, rfl⟩))
  | fn k => exact List.mem_append_right _ (List.mem_map.2 ⟨_, k, rfl⟩)

theorem names_ok {E L : List Proc} {T : List Table} {P : Program} (hP : Program.check E = .ok P)
    (h2 : ∀ p ∈ L ++ E, ∀ q ∈ p.body.direct, q ∈ L) (h4 : ∀ p ∈ L ++ E, ∀ t ∈ p.tables, t ∈ T)
    (h5 : (T.map (·.name) ++ (L ++ E).map (·.head.name)).Nodup) (hn : uniq 65521 (outerKeys T L E) = true)
    (hp : T.all (word ·.name) = true) (he : ((E.map fun p => key p.head.name) ++ E.map fun p => ext (key p.head.name) "_").Nodup)
    (h0 : E.all (·.head.nargs == 0) = true) (hg : ∀ p ∈ L ++ E, good (outerKeys T L E) p = true) : Names P := by
  obtain ⟨eE, pL, pT, cl⟩ := check_parts hP h2 h4 (by
    have := (List.nodup_append.1 h5).2.1
    rw [List.map_append] at this; exact (List.nodup_append.1 this).1)
  have sub : Sub (outer P) (outerOf T L E) := by
    have r : ∀ l : List String, Sub l l := fun _ => ⟨id, fun _ => id⟩
    have := ((r taken).append (((r (fns.map (·.name))).append (pT.sub (global ·.name))).append (pL.sub (global ·.head.name)))).append
      (r (E.flatMap fun p => ["mldsa_" ++ p.head.name, "mldsa_" ++ p.head.name ++ "_body"]))
    simpa only [outer, outerOf, atTop, eE, List.map_append, List.map_map, Function.comp_def] using this
  have wd : ∀ p ∈ L ++ E, word p.head.name = true := fun p m => by
    have g := hg p m; simp only [good, Bool.and_eq_true] at g; exact g.1.2
  refine ⟨sub.1 (nodup_of_key (outer_keys ▸ uniq_ok hn)), fun n m => ?_, ?_, ?_, fun p m u hu => ?_⟩
  · have fx := List.all_eq_true.1 fixed_plain n
    simp only [outerOf, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at fx
    have := sub.2 n m
    simp only [outerOf, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with (k | (k | ⟨t, k, rfl⟩) | ⟨q, k, rfl⟩) | ⟨q, k, rfl | rfl⟩
    · exact fx (.inl k)
    · exact fx (.inr k)
    · exact (plain_pre (List.all_eq_true.1 hp t k)).1
    · exact (plain_pre (wd q (List.mem_append_left _ k))).1
    · exact (plain_pre (wd q (List.mem_append_right _ k))).2.1
    · exact (plain_pre (wd q (List.mem_append_right _ k))).2.2
  · rw [eE]
    obtain ⟨a, b, c⟩ := List.nodup_append.1 he
    refine List.pairwise_map.2 (((List.pairwise_map.1 a).and (List.pairwise_map.1 b)).imp_of_mem fun {x y} mx my k e => ?_)
    have e := congrArg key e
    rcases name_or x.head.name with u | u <;> rcases name_or y.head.name with v | v <;> rw [u, v] at e <;> try simp only [key_app] at e
    · exact k.1 e
    · exact c _ (List.mem_map_of_mem mx) _ (List.mem_map_of_mem my) e
    · exact c _ (List.mem_map_of_mem my) _ (List.mem_map_of_mem mx) e.symm
    · exact k.2 e
  · rw [eE]; exact fun p m => beq_iff_eq.1 (List.all_eq_true.1 h0 p m)
  rw [eE] at m
  have g := hg p (List.mem_append.2 ((List.mem_append.1 m).imp (pL.2 p) id))
  simp only [good, Bool.and_eq_true, List.all_eq_true] at g
  obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, -⟩, g4⟩ := g
  have tb : ∀ e ∈ p.res :: p.body.exprs, ∀ t ∈ e.tables, t ∈ P.tables := fun e k t k' => (cl p m).2 t (List.mem_flatMap.2 ⟨e, k, k'⟩)
  have all : All p.head P.tables P.procs (ids p) := by
    refine (declared_all.app (toS_all _ _ g1 (fun e k => tb e (List.mem_cons_of_mem _ k)) (cl p m).1)).app ?_
    unfold result
    split
    · exact All.nil
    · exact (into_all g2 (tb _ List.mem_cons_self)).app All.nil
  split
  · rename_i i
    obtain ⟨c, n, hn, e⟩ := (all u hu).cand i
    obtain ⟨⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, k4⟩ := g4 n hn
    have far : ∀ s, out 65521 (outerKeys T L E) (key s) = true → s ∉ outer P := fun s o z =>
      out_ok o (outer_keys ▸ List.mem_map_of_mem (sub.2 _ z))
    rw [← key_app] at k2 k3 k4
    have pl := plain_app k0
    have k : plain u.1 = true ∧ u.1 ∉ outer P := by
      rcases e with e | e | e <;> rw [e]
      · rcases Bool.or_eq_true_iff.1 k1 with k1 | k1
        · rcases name_or n with z | z <;> rw [z]
          · exact ⟨pl.1, far _ k1⟩
          · exact ⟨pl.2.1, far _ k2⟩
        · rw [name_res k1]; exact ⟨pl.2.1, far _ k2⟩
      · exact ⟨pl.2.2.1, far _ k3⟩
      · exact ⟨pl.2.2.2, far _ k4⟩
    refine ⟨k.1, k.2, fun v hv => ⟨fun e => ?_, (all u hu).one (all v hv) i⟩, (all u hu).decl⟩
    cases j : v.2.inner
    · exact absurd (e ▸ List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem ((all v hv).top j)))) k.2
    · rw [inj_on (nodup_of_key (both_keys ▸ uniq_ok g3)) u c v ((all v hv).cand j).1 e]
  · rename_i i
    exact (all u hu).top (by simpa using i)

end MlDsa.Lang.C
