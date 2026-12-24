import Model.AK.OneDefs
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
variable {K : Kem1} {h h' : HA K} {s s' : NSt K} {t t' : Tab (Slot K)} {u u' : List (Slot K)} {κ : Nat → Made K} {r : D.RS K} {o o' : OSt K}
  {q : BQ K} {a : BA K} {x : BQA K × BAA K}

theorem nm_mem {i : Nat} (hi : i < s.names.length) : s.name i ∈ s.names := by
  unfold NSt.name; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
theorem nm_push {n : KN K} {i : Nat} (hi : i < s.names.length) : (s.push n).name i = s.name i := by
  unfold NSt.name NSt.push; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
theorem nm_new (n : KN K) : (s.push n).name s.names.length = n := by unfold NSt.name NSt.push; simp
theorem len_push (n : KN K) : (s.push n).names.length = s.names.length + 1 := by simp [NSt.push]
theorem Full1.val (H : Full1 h s t u κ r o) (i : Nat) : r.1.val i = tv s t κ (s.name i) := by
  unfold BSt.val NSt.name; rw [H.vals, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases s.names[i]? <;> rfl
theorem Full1.len (H : Full1 h s t u κ r o) : r.1.vals.length = s.names.length := by rw [H.vals, List.length_map]
theorem hot_eq {s s' : NSt K} (e1 : s'.corrupted = s.corrupted) (e2 : s'.opn = s.opn) (n : KN K) : s'.Hot n ↔ s.Hot n := by
  cases n with
  | der n c => exact hot_eq e1 e2 n
  | hedge p => simp only [NSt.Hot, e1]
  | pair => simp only [NSt.Hot, NSt.Shut, e2]
  | _ => exact Iff.rfl
theorem cold_eq {s s' : NSt K} (e1 : s'.corrupted = s.corrupted) (e2 : s'.opn = s.opn) (j : Slot K) : Cold s' j ↔ Cold s j := by
  cases j <;> simp only [Cold, e1, hot_eq e1 e2, NSt.Shut, e2]
theorem under_hot {n : KN K} (ht : isTree n) : s.Hot n ↔ ∃ p ∈ s.corrupted, Under p n := by
  cases n with
  | der n c => exact under_hot (n := n) ht.1
  | hedge p => simp [NSt.Hot, Under]
  | _ => exact ht.elim
theorem Ledger.chain (B : Ledger h s κ o) (f : Nat) : ∀ i, i < s.names.length → isTree (s.name i) → RO.chain (makers (base h)) f i = D.nc f (s.name i) := by
  induction f with
  | zero => intro i _ _; cases s.name i <;> rfl
  | succ f ih =>
    intro i hi ht
    rcases B.par i hi ht with ⟨p, e1, e2⟩ | ⟨b, c, e1, hb, e2, _⟩
    · simp only [RO.chain, e1, e2, D.nc]
    · simp only [RO.chain, e1, e2, D.nc]; rw [ih b hb (by rw [e2] at ht; exact ht.1)]
/-- The root of a handle of the tree. -/
theorem Ledger.root (B : Ledger h s κ o) {i p} (hi : i < s.names.length) (ht : isTree (s.name i)) (hp : Under p (s.name i)) : root (base h) i = some p := by
  unfold AK.root; rw [B.chain 4 i hi ht]
  have hg : ∀ {b}, ncls (s.name b) = some .hedge → ∃ p, s.name b = .hedge p := fun {b} y => by
    cases e : s.name b <;> rw [e] at y <;> first | exact ⟨_, rfl⟩ | cases y | skip
    rename_i n c; cases c <;> cases y
  rcases B.par i hi ht with ⟨p', _, e⟩ | ⟨b, c, _, hb, e, k⟩
  · rw [e] at hp ⊢; cases hp; rfl
  · rw [e] at hp ht ⊢
    cases c <;> first | exact ht.2.elim | skip
    · obtain ⟨p', e'⟩ := hg k; rw [e'] at hp ⊢; cases hp; rfl
    · rcases B.par b hb ht.1 with ⟨p', _, e'⟩ | ⟨b', c', _, _, e', k'⟩
      · rw [e'] at k; cases k
      · rw [e'] at k hp ⊢
        cases c' <;> first | cases k | skip
        obtain ⟨p', e''⟩ := hg k'; rw [e''] at hp ⊢; cases hp; rfl
/-- A handle of the tree that a fair call reads has no label. -/
theorem Ledger.unlabelled {cd} (B : Ledger h s κ o) (hf : FairA cd h (.q q)) {i kd} (hu : under q = some i) (hk : kindAt (base h) i = some kd)
    (ht : D.treeK kd = true) : i < s.names.length ∧ isTree (s.name i) ∧ ncls (s.name i) = some kd ∧ Nm s (s.name i) ∧ ¬ s.Hot (s.name i) ∧
      look s.lab (s.name i) = none := by
  have a := B.hf.shape i kd hk; have l := B.hf.lt hk
  rw [ShN, if_pos ht] at a
  have n : Nm s (s.name i) := ⟨.inl (nm_mem l), by rw [show ncls (s.name i) = _ from a.2]; nofun⟩
  have c : ¬ s.Hot (s.name i) := fun y => by
    obtain ⟨p, y1, y2⟩ := (under_hot a.1).1 y
    obtain ⟨z, hz⟩ := B.corrupted.2 p y1
    exact (hf.2.2 p z hz).2.2 i hu (B.root l a.1 y2)
  exact ⟨l, a.1, a.2, n, c, Classical.byContradiction fun y => c ((B.hot _ n).1 y)⟩
theorem At.mono {g g' : BH K} {v j cx ct} (A : At g s v j cx ct) (hg : ∀ y ∈ g, y ∈ g') : At g' s v j cx ct := by
  obtain ⟨tk, p, z⟩ := A
  refine ⟨tk, ?_, z⟩
  unfold CxOf at p ⊢; split
  · rename_i y; rwa [if_pos y] at p
  · rename_i y; rw [if_neg y] at p; exact let ⟨z, a, b⟩ := p; ⟨z, hg _ a, b⟩
theorem Drawn.mono (W : Drawn h s t u) (hg : ∀ y ∈ base h, y ∈ base h') (hp : ∀ c z, (.ro (.pub c), .big z) ∈ base h' → t (.plain (.pub c)) = some z) :
    Drawn h' s t u :=
  { W with
    src := ⟨hp, fun a i j cx lo hi y => (W.src.rows a i j cx lo hi y).mono hg, W.src.uniq⟩
    row := fun n c y => (W.row n c y).imp id fun z => ⟨z.1, z.2.imp id fun w => ⟨w.1, fun tk i j e g =>
      let ⟨sv, a, b, c, d⟩ := w.2 tk i j e g; ⟨sv, a, b, c, hg _ d⟩⟩⟩ }
/-- An answer without a handle. -/
theorem Full1.same (H : Full1 h s t u κ r o) (ha : D.isH a = false) (hp : ∀ c z, q = .ro (.pub c) → a = .big z → t (.plain (.pub c)) = some z) :
    Full1 ((.q q, .a a) :: h) s t u κ r o := by
  have m : makers ((q, a) :: base h) = makers (base h) := by rw [D.makers_cons, ha]; exact List.append_nil _
  have up : ∀ y ∈ base h, y ∈ (q, a) :: base h := fun _ => List.mem_cons_of_mem _
  have old : ∀ {y z}, D.isH z = true → (y, z) ∈ (q, a) :: base h → (y, z) ∈ base h := fun e w =>
    (List.mem_cons.1 w).resolve_left fun g => by cases g; rw [ha] at e; cases e
  have B := H.ledger
  exact { H with
    ledger := { B with
      hf := B.hf.same ha, par := fun i y z => by show _ ∨ _; rw [show makers (base ((.q q, .a a) :: h)) = _ from m]; exact B.par i y z
      henc := fun sv tk i j p c b y => B.henc sv tk i j p c b (old rfl y), hto := fun sv tk i j p c b y => B.hto sv tk i j p c b (old rfl y)
      hdec := fun p c b y => B.hdec p c b (old rfl y)
      made := fun p ct m y => let ⟨a, b, c, d, e, sv, tk, i, j, z, w⟩ := B.made p ct m y; ⟨a, b, c, d, e, sv, tk, i, j, z, up _ w⟩
      cn := fun n c m y => let ⟨tk, i, j, e, sv, p, a, b1, b2, b3, b4, b5, b6⟩ := B.cn n c m y; ⟨tk, i, j, e, sv, p, a, b1, b2, b3, b4, b5, up _ b6⟩
      corrupted := ⟨B.corrupted.1, fun p y => let ⟨z, w⟩ := B.corrupted.2 p y; ⟨z, List.mem_cons_of_mem _ w⟩⟩
      pairs := fun a b i j cx lo hi y => let ⟨p, q, w, z⟩ := B.pairs a b i j cx lo hi y; ⟨p, q.mono up, w.mono up, z⟩ }
    drawn := H.drawn.mono up fun c z y => (List.mem_cons.1 y).elim (fun g => by cases g; exact hp c z rfl rfl) (H.drawn.src.pub c z) }
/-- What a pushed name must satisfy: bytes, a base, or a name with its slots. -/
structure Pushed (h : HA K) (s : NSt K) (t : Tab (Slot K)) (u : List (Slot K)) (q : BQ K) (a : BA K) (n : KN K) : Prop where
  shape : ∀ kd, q.hk = some kd → ShN kd n
  form : isVal n ∨ (∃ m p ct, n = .base m ∧ (p, ct, m) ∈ s.made) ∨ (ncls n ≠ none ∧ (isTree n ∨ isPair n))
  par : isTree n → (∃ p, q = .hedge p ∧ n = .hedge p) ∨ ∃ b c, q = .derive b c ∧ b < s.names.length ∧ n = .der (s.name b) c ∧ ncls (s.name b) = cls c
  henc : ∀ sv tk i j p c b, q = .enc sv tk i j p → a = .ct c b → p = partyAt tk.1 j ∧ Holds (s.push n) b p c
  hto : ∀ sv tk i j e c b, q = .encTo sv tk i j e → a = .ct c b → Holds (s.push n) b (partyAt tk.1 j) c
  hdec : ∀ p c b, q = .dec p c → a = .h b → Holds (s.push n) b p c
  new : ncls n ≠ none → Nm s n ∨ (¬ s.Hot n ∧ (∀ j ∈ s.parts n, Cold s j → j ∈ u) ∧ ∀ a b i j cx lo hi, n = .pair a b i j cx lo hi →
    (i < j ∧ At (base h) s a j cx lo ∧ At (base h) s b i cx hi ∧ look s.memo n ≠ none) ∧
    (s.Shut a → (a, .pair i j cx lo hi) ∈ s.rows) ∧ (s.Shut b → (b, .pair j i cx lo hi) ∈ s.rows))
theorem nm_of_push {n m : KN K} (y : Nm (s.push n) m) : Nm s m ∨ m = n :=
  y.1.elim (fun z => (List.mem_append.1 z).imp (fun w => ⟨.inl w, y.2⟩) List.mem_singleton.1) fun z => .inl ⟨.inr z, y.2⟩
theorem Nm.push {n m : KN K} (y : Nm s m) : Nm (s.push n) m := ⟨y.1.imp (List.mem_append_left _) id, y.2⟩
theorem Holds.push {n b p c} (y : Holds s b p c) : Holds (s.push n) b p c := ⟨by rw [len_push]; exact Nat.lt_succ_of_lt y.1, by rw [nm_push y.1]; exact y.2⟩
theorem Ledger.push (B : Ledger h s κ o) (e : base (x :: h) = (q, a) :: base h) (ha : D.isH a = true) {n} (P : Pushed h s t u q a n) :
    Ledger (x :: h) (s.push n) κ o := by
  have m : makers (base (x :: h)) = makers (base h) ++ [q] := by rw [e, D.makers_cons, ha]; rfl
  have up : ∀ y ∈ base h, y ∈ base (x :: h) := fun _ y => e ▸ List.mem_cons_of_mem _ y
  have cs : ∀ {y}, y ∈ base (x :: h) → y = (q, a) ∨ y ∈ base h := fun y => List.mem_cons.1 (e ▸ y)
  have lt : ∀ {i}, i < s.names.length → i < (s.push n).names.length := fun y => by rw [len_push]; omega
  refine { B with
    hf := e ▸ B.hf.one ha P.shape, form := fun m y => (List.mem_append.1 y).elim (B.form m) fun z => List.mem_singleton.1 z ▸ P.form
    labn := fun m y => (B.labn m y).imp (List.mem_append_left _) id, par := fun i y z => ?_
    henc := fun sv tk i j p c b y => (cs y).elim (fun g => P.henc sv tk i j p c b (Prod.mk.inj g).1.symm (Prod.mk.inj g).2.symm)
      fun g => (B.henc sv tk i j p c b g).imp id Holds.push
    hto := fun sv tk i j p c b y => (cs y).elim (fun g => P.hto sv tk i j p c b (Prod.mk.inj g).1.symm (Prod.mk.inj g).2.symm)
      fun g => (B.hto sv tk i j p c b g).push
    hdec := fun p c b y => (cs y).elim (fun g => P.hdec p c b (Prod.mk.inj g).1.symm (Prod.mk.inj g).2.symm) fun g => (B.hdec p c b g).push
    made := fun p ct m y => let ⟨a, b, c, d, e, sv, tk, i, j, z, w⟩ := B.made p ct m y; ⟨a, b, lt c, d, e, sv, tk, i, j, z, up _ w⟩
    cn := fun n c m y => let ⟨tk, i, j, e, sv, p, a, b1, b2, b3, b4, b5, b6⟩ := B.cn n c m y
      ⟨tk, i, j, e, sv, p, a, b1, b2, lt b3, (nm_push b3).trans b4, b5, up _ b6⟩
    hot := fun m y => ?_, corrupted := ⟨B.corrupted.1, fun p y => let ⟨z, w⟩ := B.corrupted.2 p y; ⟨z, List.mem_cons_of_mem _ w⟩⟩
    pairs := fun a b i j cx lo hi y => ?_ }
  · rw [m]
    by_cases c : i < s.names.length
    · rw [nm_push c] at z ⊢; rw [List.getElem?_append_left (B.hf.len ▸ c)]
      exact (B.par i c z).imp id fun ⟨b, d, p1, p2, p3⟩ => ⟨b, d, p1, lt p2, by rw [nm_push p2]; exact p3⟩
    · obtain rfl : i = s.names.length := by rw [len_push] at y; omega
      rw [nm_new] at z ⊢; rw [← B.hf.len, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      exact (P.par z).imp (fun ⟨p, p1, p2⟩ => ⟨p, congrArg some p1, p2⟩) fun ⟨b, d, p1, p2, p3⟩ => ⟨b, d, congrArg some p1, lt p2, by rw [nm_push p2]; exact p3⟩
  · rw [hot_eq (s := s) (s' := s.push n) rfl rfl]
    refine (nm_of_push y).elim (B.hot m) fun z => (P.new (z ▸ y.2)).elim (fun w => B.hot m (z ▸ w)) fun w => ⟨fun g => ?_, fun g => absurd (z ▸ g) w.1⟩
    exact (B.hot m ⟨.inr g, y.2⟩).1 g
  · have : i < j ∧ At (base h) s a j cx lo ∧ At (base h) s b i cx hi ∧ look s.memo (.pair a b i j cx lo hi) ≠ none :=
      (nm_of_push y).elim (B.pairs _ _ _ _ _ _ _) fun z => (P.new (z ▸ y.2)).elim (fun w => B.pairs _ _ _ _ _ _ _ (z ▸ w))
        fun w => z ▸ (w.2.2 _ _ _ _ _ _ _ z.symm).1
    exact ⟨this.1, this.2.1.mono up, this.2.2.1.mono up, this.2.2.2⟩
theorem Core.pushOld {ro} (C : Core s t u κ ro o) {n} (hn : ncls n ≠ none → Nm s n) : Core (s.push n) t u κ ro o := by
  have nm : ∀ {m}, Nm (s.push n) m → Nm s m := fun y => (nm_of_push y).elim id fun z => z ▸ hn (z ▸ y.2)
  refine { C with
    sec := fun m d y => C.sec m d (nm y), out := fun d y => C.out d fun z => y ?_, inj := fun m m' y z => C.inj m m' (nm y) (nm z)
    ks := fun e y m z => C.ks e y m (nm z), drawn := fun m y => C.drawn m (nm y), hid := fun m y => C.hid m (nm y)
    both := fun m d => ⟨(C.both m d).1, fun y => (C.both m d).2 (nm y)⟩ }
  cases d with
  | pub => exact z
  | key v d => exact z.imp (fun ⟨m, p, g⟩ => ⟨m, p.push, g⟩) id
/-- Drawn, but row and hedge may already rest on the name and the entry that come next. -/
theorem Drawn.push' {n} (wf : Wf s t) (src : Src (base h) s t) (e : base (x :: h) = (q, a) :: base h) (ha : D.isH a = true) (P : Pushed h s t u q a n)
    (row : ∀ m c, t (.row m c) ≠ none → isBase m ∨ (Nm s m ∧ (look s.lab m ≠ none ∨ ((treeCall c → .der m c ∈ (s.push n).names) ∧
      ∀ tk i j e, c = .coins tk i j e → ∃ sv a, sv < s.names.length ∧ s.name sv = m ∧ (.encTo sv tk i j e, a) ∈ base (x :: h)))))
    (junk : ∀ n c, t (.junk n c) ≠ none → Nm s n ∧ (look s.cn (n, c) ≠ none ∨ runCall c ∨ seedCall c))
    (hedge : ∀ p, t (.hedge p) ≠ none → Nm (s.push n) (.hedge p)) (cold : ∀ n, Nm s n → ∀ j ∈ s.parts n, Cold s j → j ∈ u)
    (rows : ∀ e ∈ s.rows, s.Shut e.1 → .row e.1 e.2 ∈ u) : Drawn (x :: h) (s.push n) t u := by
  have up : ∀ y ∈ base h, y ∈ base (x :: h) := fun _ y => e ▸ List.mem_cons_of_mem _ y
  refine ⟨⟨fun a b i j cx lo hi y => (nm_of_push y).elim (wf.half _ _ _ _ _ _ _) fun z => (P.new (z ▸ y.2)).elim
      (fun w => wf.half _ _ _ _ _ _ _ (z ▸ w)) fun w => (w.2.2 _ _ _ _ _ _ _ z.symm).2, wf.back⟩,
    ⟨fun c z y => src.pub c z ((List.mem_cons.1 (e ▸ y)).resolve_left fun g => by cases g; cases ha),
      fun a i j cx lo hi y => (src.rows a i j cx lo hi y).mono up, src.uniq⟩,
    fun m c y => (row m c y).imp id fun z => ⟨z.1.push, z.2.imp id fun w => ⟨w.1, fun tk i j e g =>
      let ⟨sv, a, b, c, d⟩ := w.2 tk i j e g; ⟨sv, a, by rw [len_push]; omega, (nm_push b).trans c, d⟩⟩⟩,
    fun m c y => (junk m c y).imp Nm.push id, hedge, fun m y j z w => ?_, rows⟩
  have w := (cold_eq (s := s) (s' := s.push n) rfl rfl j).1 w
  exact (nm_of_push y).elim (fun g => cold m g j z w) fun g => (P.new (g ▸ y.2)).elim (fun v => cold m (g ▸ v) j z w) fun v => v.2.1 j (g ▸ z) w
theorem Drawn.push {n} (W : Drawn h s t u) (e : base (x :: h) = (q, a) :: base h) (ha : D.isH a = true) (P : Pushed h s t u q a n) :
    Drawn (x :: h) (s.push n) t u :=
  Drawn.push' W.wf W.src e ha P (fun m c y => (W.row m c y).imp id fun z => ⟨z.1, z.2.imp id fun w => ⟨fun g => List.mem_append_left _ (w.1 g),
    fun tk i j k g => let ⟨sv, a, b, c, d⟩ := w.2 tk i j k g; ⟨sv, a, b, c, e ▸ List.mem_cons_of_mem _ d⟩⟩⟩) W.junk
    (fun p y => (W.hedge p y).push) W.cold W.rows
/-- An answer with a handle. -/
theorem Full1.push (H : Full1 h s t u κ r o) (e : base (x :: h) = (q, a) :: base h) (ha : D.isH a = true) {n} (P : Pushed h s t u q a n)
    (C : Core (s.push n) t u κ r.1.ro o) {v} (hv : v = tv s t κ n) : Full1 (x :: h) (s.push n) t u κ ({ r.1 with vals := r.1.vals ++ [v] }, r.2) o :=
  { H with
    core := C, ledger := H.ledger.push e ha P, drawn := H.drawn.push e ha P
    memo := fun a b i j cx lo hi m y => let ⟨p1, p2, p3, p4⟩ := H.memo a b i j cx lo hi m y
      ⟨List.mem_append_left _ p1, List.mem_append_left _ p2, p3.imp id (·.imp (List.mem_append_left _) id), p4⟩
    vals := by show r.1.vals ++ [v] = (s.names ++ [n]).map _; rw [H.vals, hv, List.map_append]; rfl }
theorem Pushed.val (v : Bytes) (hk : ∀ kd, q.hk = some kd → D.treeK kd = false) (h1 : ∀ c b, a ≠ .ct c b) (h2 : ∀ p c, q ≠ .dec p c) :
    Pushed h s t u q a (.val v) :=
  ⟨fun kd y => by rw [ShN, hk kd y]; exact .inl trivial, .inl trivial, fun y => y.elim, fun _ _ _ _ _ _ _ _ y => absurd y (h1 _ _),
    fun _ _ _ _ _ _ _ _ y => absurd y (h1 _ _), fun _ _ _ y => absurd y (h2 _ _), fun y => absurd rfl y⟩

end E2E.AK
