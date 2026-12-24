import Model.AK.TwoHist
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
variable {K : Kem1} {s : NSt K} {t : Tab (Slot K)} {u : List (Slot K)} {o : OSt K} {l : LSt K} {b : ISt K} {k : KX K} {g y : BH K}
  {q q' : BQ K} {a : BA K} {w : KN K → Bytes} {bn : List (KN K)}

theorem getD_snoc {β : Type} (m : List β) (z d : β) (i : Nat) : (m ++ [z]).getD i d = if i = m.length then z else m.getD i d := by
  simp only [List.getD_eq_getElem?_getD]; split
  · rename_i e; rw [e, List.getElem?_concat_length]; rfl
  · by_cases c : i < m.length
    · rw [List.getElem?_append_left c]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem name_snoc (n : KN K) (i) : (s.push n).name i = if i = s.names.length then n else s.name i := getD_snoc ..
theorem name_old {n : KN K} {i} (h : i < s.names.length) : (s.push n).name i = s.name i := by rw [name_snoc, if_neg (Nat.ne_of_lt h)]
theorem sh_tree {kd} {n : KN K} (h : Sh2 kd n) (ht : D.treeK kd = true) : isTree n ∧ ncls n = some kd := by
  cases kd <;> first | exact h | cases ht
theorem sh_val {kd} {n : KN K} (h : Sh2 kd n) (ht : D.treeK kd = false) (hk : ¬ kept (some kd)) : isVal n := by
  cases kd <;> first | exact h | cases ht | skip
  all_goals exact absurd (by simp [kept]) hk
theorem sh_not {kd} {n : KN K} (h : Sh2 kd n) (ht : D.treeK kd = false) : ¬ isTree n := fun z => by
  cases kd <;> first | cases ht | skip
  all_goals cases n <;> first | exact z | exact h | exact h.elim id id
theorem sh_cls {kd} {n : KN K} (h : Sh2 kd n) (hc : ncls n ≠ none) : some kd = ncls n := by
  cases e : D.treeK kd
  · cases kd <;> first | cases e | skip
    all_goals cases n <;> first | rfl | exact absurd rfl hc | exact h.elim | exact (h.elim id id : False).elim
  · exact (sh_tree h e).2.symm
theorem at_mem {n : KN K} (h : n ∈ s.names) : ∃ i, i < s.names.length ∧ s.name i = n :=
  let ⟨i, p, e⟩ := List.mem_iff_getElem.1 h
  ⟨i, p, by unfold NSt.name; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem p, ← e]; rfl⟩
theorem mem_at {i} (h : i < s.names.length) : s.name i ∈ s.names := by
  unfold NSt.name; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h
theorem Nr.nl_len (N : Nr s w g l bn) : (nl l bn).length = s.names.length := by simp [nl, N.len]
theorem Nr.nl_get (N : Nr s w g l bn) (i : Nat) :
    (nl l bn).getD i (.val []) = s.name i ∨ (isVal ((nl l bn).getD i (.val [])) ∧ isVal (s.name i)) := by
  by_cases c : i < bn.length
  · have e : (nl l bn).getD i (.val []) = (look l.mk' i).getD (if isTree (bn.getD i (.val [])) then bn.getD i (.val []) else .val []) := by
      simp [nl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem c]
    rw [e, N.mk']; split
    · exact .inl rfl
    · rename_i z
      cases p : kindAt g i with
      | none => rw [(N.nok i p).1, if_neg fun v => tree_not_val v (N.nok i p).2]; exact .inl rfl
      | some kd =>
        have sh : Sh2 kd (s.name i) := N.hf.shape i kd p
        rw [N.kind i (by rw [p]; nofun), dn]
        cases ht : D.treeK kd
        · rw [if_neg (sh_not sh ht), if_neg (c := isTree (.val _)) id]; exact .inr ⟨trivial, sh_val sh ht (p ▸ z)⟩
        · rw [if_pos (sh_tree sh ht).1, if_pos (sh_tree sh ht).1]; exact .inl rfl
  · have := N.len; have := N.nl_len
    unfold NSt.name; simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]; exact .inl rfl
theorem Nr.cls (N : Nr s w g l bn) {i} (hc : ncls (s.name i) ≠ none) : kindAt g i = ncls (s.name i) := by
  cases p : kindAt g i with
  | none => exact absurd (by rw [(N.nok i p).1]; rfl) hc
  | some kd => exact sh_cls (N.hf.shape i kd p) hc
theorem Nr.idx (N : Nr s w g l bn) {n} (hn : n ∈ s.names) (hc : ncls n ≠ none) :
    s.name ((nl l bn).idxOf n) = n ∧ kindAt g ((nl l bn).idxOf n) = ncls n := by
  have nv : ¬ isVal n := fun v => by cases n <;> first | exact hc rfl | exact v
  obtain ⟨i, p, e⟩ := at_mem hn
  have m : n ∈ nl l bn := by
    have := (N.nl_get i).resolve_right fun z => nv (e ▸ z.2)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (N.nl_len ▸ p), e] at this
    exact this ▸ List.getElem_mem _
  have lt := List.idxOf_lt_length_of_mem m
  have f : (nl l bn).getD ((nl l bn).idxOf n) (.val []) = n := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]; exact List.getElem_idxOf lt
  have r : s.name ((nl l bn).idxOf n) = n := ((N.nl_get _).resolve_right fun z => nv (f ▸ z.1)).symm.trans f
  exact ⟨r, by rw [N.cls (by rwa [r]), r]⟩
theorem Nr.mem (N : Nr s w g l bn) {i kd} (h : kindAt g i = some kd) : s.name i ∈ s.names := mem_at (N.hf.lt h)
theorem Nr.tree (N : Nr s w g l bn) {n c} (h : .der n c ∈ s.names) : isTree (.der n c) := by
  obtain ⟨i, _, e⟩ := at_mem h
  cases p : kindAt g i with
  | none => rw [(N.nok i p).1] at e; cases e
  | some kd =>
    have sh : Sh2 kd (.der n c) := e ▸ N.hf.shape i kd p
    cases kd <;> first | exact sh.1 | exact sh.elim | exact (sh.elim id id : False).elim
/-- Values may change off the names. -/
theorem Nr.cong (N : Nr s w g l bn) {w'} (h : ∀ n ∈ s.names, w' n = w n) : Nr s w' g l bn :=
  { N with kind := fun i p => by
            obtain ⟨kd, e⟩ := Option.ne_none_iff_exists'.1 p
            rw [N.kind i p, dn, dn, h _ (N.mem e)] }
theorem Rel2.jval (R : Rel2 g s t u o l y b k) {i kd} (h : kindAt g i = some kd) (ht : D.treeK kd = false) :
    b.name i = .val (iv t (s.name i)) ∧ jval b i = iv t (s.name i) := by
  have e : b.name i = .val (iv t (s.name i)) := (R.nr.kind i (by rw [h]; nofun)).trans (if_neg (sh_not (R.nr.hf.shape i kd h) ht))
  exact ⟨e, by unfold SB.jval; rw [e]⟩
theorem Rel2.tree (R : Rel2 g s t u o l y b k) {i kd} (h : kindAt g i = some kd) (ht : D.treeK kd = true) :
    b.name i = s.name i ∧ isTree (s.name i) ∧ ncls (s.name i) = some kd :=
  have z := sh_tree (R.nr.hf.shape i kd h) ht
  ⟨(R.nr.kind i (by rw [h]; nofun)).trans (if_pos z.1), z⟩
theorem Tb.old {lt ro pv} (T : Tb s t u lt ro pv) {n} (h : isPair n → n ∈ s.names) : Tb (s.push n) t u lt ro pv := by
  have m : ∀ z ∈ (s.push n).names, isPair z → z ∈ s.names := fun z p r =>
    (List.mem_append.1 p).elim id fun e => by rw [List.mem_singleton.1 e] at r ⊢; exact h r
  refine { T with
    sec := fun z p r => T.sec z (m z p r) r, out := fun c p => T.out c fun r => p ?_
    inj := fun z p r => ⟨fun z' p' r' => (T.inj z (m z p r) r).1 z' (m z' p' r') r', (T.inj z (m z p r) r).2⟩
    fresh := fun z c p r => List.mem_append_left _ (T.fresh z c p r), drawn := fun z p => ?_
    ord := fun _ _ _ _ _ _ _ p => T.ord _ _ _ _ _ _ _ (m _ p trivial) }
  · cases c with
    | pub => exact r
    | key v c => exact r.imp id fun ⟨z, p, e⟩ => ⟨z, List.mem_append_left _ p, e⟩
  · cases z <;> first | exact T.drawn _ (m _ p trivial) | exact ⟨List.nodup_nil, nofun⟩
/-- An answer without a handle. -/
theorem Rel2.same (R : Rel2 g s t u o l y b k) (h : D.isH a = false) {y'} (H : Hs ((q, a) :: g) y') : Rel2 ((q, a) :: g) s t u o l y' b k := by
  have e : kindAt ((q, a) :: g) = kindAt g := funext (kind_no h)
  have N := R.nr
  refine { R with
    hs := H, cold := fun z p => by unfold Read; rw [e]; exact R.cold z p
    nr := { N with
      hf := N.hf.same h, kind := e ▸ N.kind, nok := e ▸ N.nok, pv := e ▸ N.pv, mk' := e ▸ N.mk', memo := e ▸ N.memo
      car := fun i ct p => N.car i ct ((car_cons p).resolve_left fun z => ?_) }
    en := ⟨fun n tk i j tg p => let ⟨cv, z, r⟩ := R.en.eh n tk i j tg p; ⟨cv, z, r.1, r.2.1, List.mem_cons_of_mem _ r.2.2⟩, R.en.pl,
      by rw [mk_no h]; exact R.en.par⟩ }
  rcases car_one z with rfl | ⟨_, rfl⟩ <;> cases h
/-- A new handle with the name n, and n' below. -/
theorem Rel0.push (R : Rel0 g s t u o l y b k) (ha : a = .h s.names.length ∨ ∃ c, a = .ct c s.names.length) {y' n n' mk}
    (H : Hs ((q, a) :: g) y') (T : Tb (s.push n) t u l.t b.ro b.priv)
    (h1 : ∀ kd, q.hk = some kd → Sh2 kd n ∧ n' = dn (iv t) n) (h2 : q.hk = none → n = .val [] ∧ isVal n')
    (h3 : ∀ v, q.hk = some .pair → n = .val v → (.pair, v) ∈ s.ks) (h4 : mk = if kept q.hk then (s.names.length, n) :: l.mk' else l.mk')
    (h5 : ∀ i ct, Car [(q, a)] i ct → Carries s n ct) (h6 : ∀ m, n = .base m → ∃ e ∈ s.made, e.2.2 = m) :
    Rel0 ((q, a) :: g) (s.push n) t u o { l with mk' := mk } y' (b.push n') k := by
  have N := R.nr
  have hh : D.isH a = true := by rcases ha with rfl | ⟨_, rfl⟩ <;> rfl
  have e : ∀ i, kindAt ((q, a) :: g) i = if i = s.names.length then q.hk else kindAt g i := fun i => by rw [kind_yes hh, N.hf.len]
  have f : ∀ i, (b.names ++ [n']).getD i (.val []) = if i = s.names.length then n' else b.names.getD i (.val []) := fun i => by
    rw [getD_snoc, N.len]
  have ln : (s.push n).names.length = s.names.length + 1 := List.length_append
  have k0 : kindAt g s.names.length = none := by
    cases z : kindAt g s.names.length with
    | none => rfl
    | some kd => exact absurd (N.hf.lt z) (Nat.lt_irrefl _)
  refine ⟨T, H, { N with
    hf := N.hf.one hh fun kd z => (h1 kd z).1, len := by show (b.names ++ [n']).length = _; rw [ln, List.length_append, N.len]; rfl
    kind := fun i => ?_, nok := fun i => ?_, pv := fun i v => ?_, mk' := fun i => ?_
    memo := fun z => ⟨(N.memo z).1, fun v p => let r := (N.memo z).2 v p; ⟨(name_old (N.hf.lt r.2)).trans r.1, kind_mono r.2⟩⟩
    car := fun i ct p => ?_
    bas := fun m p => (List.mem_append.1 p).elim (N.bas m) fun z => h6 m (List.mem_singleton.1 z).symm
    lab := fun z p => ⟨(N.lab z p).1.imp (List.mem_append_left _) id, (N.lab z p).2⟩ },
    { R.km with idx := ⟨fun z p => ⟨by have := (R.km.idx.1 z p).1; omega, (R.km.idx.1 z p).2⟩, R.km.idx.2.1,
      fun z p => by have := R.km.idx.2.2 z p; omega⟩ }, R.τ, fun z p => ?_⟩
  · show _ → (b.names ++ [n']).getD _ _ = _
    rw [e, f, name_snoc]; split
    · exact fun z => let ⟨kd, r⟩ := Option.ne_none_iff_exists'.1 z; (h1 kd r).2
    · exact N.kind i
  · show _ → _ ∧ isVal ((b.names ++ [n']).getD _ _)
    rw [e, f, name_snoc]; split
    · exact h2
    · exact N.nok i
  · rw [e, name_snoc]; split
    · exact h3 v
    · exact N.pv i v
  · show look mk i = _
    rw [e, name_snoc, h4]
    by_cases c : i = s.names.length
    · subst c; simp only [if_true]; split
      · rw [D.look_cons, if_pos rfl]
      · rw [N.mk', k0, if_neg (by simp [kept])]
    · simp only [if_neg c]; rw [← N.mk']; split
      · rw [D.look_cons, if_neg (Ne.symm c)]
      · rfl
  · rcases car_cons p with z | z
    · have : i = s.names.length := by rcases car_one z with rfl | ⟨_, rfl⟩ <;> rcases ha with v | ⟨_, v⟩ <;> cases v <;> rfl
      exact ⟨by omega, by rw [name_snoc, if_pos this]; exact h5 i ct z⟩
    · have r := N.car i ct z
      exact ⟨by have := r.1; omega, by rw [name_old r.1]; exact r.2⟩
  · have r := R.cold z p
    unfold Read; rw [name_old (N.hf.lt r.1)]; exact ⟨kind_mono r.1, r.2⟩
theorem En.grow {be t'} (E : En s t g be) (h : Grows t t') : En s t' g be :=
  { E with pl := fun n tk i j e c p => let ⟨z, r, v⟩ := E.pl n tk i j e c p; ⟨z, (h _ (by rw [r]; nofun)).trans r, v⟩ }
theorem En.push {be n} (E : En s t g be) (hl : (makers g).length = s.names.length) (ha : D.isH a = true) (h1 : ∀ p, q = .hedge p → n = .hedge p)
    (h2 : ∀ p c, q = .derive p c → treeCall c → p < s.names.length ∧ n = .der (s.name p) c) : En (s.push n) t ((q, a) :: g) be := by
  have ln : (s.push n).names.length = s.names.length + 1 := List.length_append
  refine ⟨fun m tk i j tg p => let ⟨cv, z, r⟩ := E.eh m tk i j tg p
    ⟨cv, z, by have := r.1; omega, (name_old r.1).trans r.2.1, List.mem_cons_of_mem _ r.2.2⟩, E.pl, fun i => ⟨fun p m => ?_, fun p c m v => ?_⟩⟩ <;>
    rw [mk_yes ha] at m <;> rcases snoc_get m with m | ⟨m, z⟩
  · rw [name_old (hl ▸ (List.getElem?_eq_some_iff.1 m).1)]; exact (E.par i).1 p m
  · rw [name_snoc, if_pos (m.trans hl)]; exact h1 p z.symm
  · have r := (E.par i).2 p c m v
    exact ⟨by have := r.1; omega, by rw [name_old (hl ▸ (List.getElem?_eq_some_iff.1 m).1), name_old r.1]; exact r.2⟩
  · have r := h2 p c z.symm v
    exact ⟨by have := r.1; omega, by rw [name_snoc, if_pos (m.trans hl), name_old r.1]; exact r.2⟩

end E2E.AK
