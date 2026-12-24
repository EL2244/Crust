import Model.AK.TwoName
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
attribute [local irreducible] unifT
variable {K : Kem1} {s : NSt K} {t : Tab (Slot K)} {u : List (Slot K)} {o : OSt K} {α β : Type} {nk cm : Nat} {cd : Codec}
  {F : α → Tab (Slot K) → List (Slot K) → OSt K → Rat} {G : β × XS K → Rat} {l : LSt K} {x : XH K} {b : ISt K} {k : KX K} {g y : BH K}

theorem pair_ct {c : KCall K} {ct} (h : ctOf c = some ct) : pairCall c := by cases c <;> first | trivial | cases h
theorem pair_cls {c : KCall K} (h : pairCall c) : cls c = none := by cases c <;> first | rfl | exact h.elim
theorem Rel2.shown (R : Rel2 g s t u o l y b k) {j} (hd : ¬ Deep j) : Rel2 g s t (u.filter (· ≠ j)) o l y b k :=
  { R with tb := { R.tb with hid := fun i p r => List.mem_filter.2 ⟨R.tb.hid i p r, decide_eq_true fun z : i = j => hd (z ▸ r)⟩ } }
theorem Rel2.ap (R : Rel2 g s t u o l y b k) (ap) : Rel2 g { s with apart := ap } t u o l y b k :=
  ⟨⟨{ R.tb with }, R.hs, { R.nr with }, { R.km with }, R.τ, R.cold⟩, { R.en with }⟩
/-- A new value in a slot that is not deep, and in one of the tables. -/
theorem Rel2.set (R : Rel2 g s t u o l y b k) {j} (h : t j = none) (hd : ¬ Deep j) (z : Big) {lt ro pv}
    (own : ∀ i, Own i → look lt i = setAt t j (some z) i) (priv : ∀ n c, isTree n → D.privCall c → look pv (n, c) = setAt t j (some z) (.row n c))
    (sec : ∀ n ∈ s.names, isPair n → ∀ c, cls c = some .pair → look ro (.key (iv t n) c) = setAt t j (some z) (.row n c))
    (pr : ∀ v c, pairCall c → look ro (.key v c) = look b.ro (.key v c)) (out : ∀ c, ¬ Below s (iv t) c → look ro c = setAt t j (some z) (.plain c))
    (plain : ∀ v c, cls c = some .pair → j = .plain (.key v c) → (.pair, v) ∈ s.ks) (fresh : ∀ n c, isPair n → j = .row n c → n ∈ s.names) :
    Rel2 g s (setAt t j (some z)) u o { l with t := lt } y { b with ro := ro, priv := pv } k := by
  have e := iv_set (t := t) hd (some z)
  have d : ∀ i, Deep i → setAt t j (some z) i = t i := fun i y => setAt_ne _ _ fun w => hd (w ▸ y)
  have T := R.tb
  refine ⟨⟨⟨own, priv, by rw [e]; exact sec, fun a c p => ?_, fun v c p r => ?_, by rw [e]; exact out, by rw [e]; exact T.inj, fun v c p r => ?_,
    fun n c p r => ?_, fun n p => ⟨(T.drawn n p).1, fun i r => set_ne ((T.drawn n p).2 i r)⟩, T.ord, fun m => by rw [d (.ik m) trivial]; exact T.ik m,
    fun i p r => T.hid i (by rwa [d i r] at p) r⟩, R.hs, by rw [e]; exact { R.nr with }, by rw [e]; exact { R.km with }, R.τ,
    fun v p => (R.cold v p).grow (.set h _)⟩, R.en.grow (.set h _)⟩
  · rw [d (.irow a c) trivial] at p ⊢; rw [e]
    obtain ⟨r, ct, v⟩ := T.half a c p
    exact ⟨(pr _ _ (pair_ct v.1)).trans r, ct, v⟩
  · exact (pr v c p).trans (T.free v c p fun a w => by rw [← e]; exact r a (set_ne w))
  · by_cases w : j = .plain (.key v c)
    · exact plain v c p w
    · exact T.plain v c p (by rwa [setAt_ne _ _ (Ne.symm w)] at r)
  · by_cases w : j = .row n c
    · exact fresh n c p w
    · exact T.fresh n c p (by rwa [setAt_ne _ _ (Ne.symm w)] at r)
theorem look_set {A : Type} [DecidableEq A] {m : Table A Big} {a a' : A} {j i : Slot K} {z : Big} (h : a = a' ↔ i = j) (e : look m a' = t i) :
    look ((a, z) :: m) a' = setAt t j (some z) i := by
  rw [D.look_cons]; split
  · rename_i c; rw [h.1 c, setAt_self]
  · rename_i c; rw [setAt_ne _ _ fun w => c (h.2 w), e]
theorem off_set {v : Option Big} {j i : Slot K} {z : Big} (e : v = t i) (h : i ≠ j) : v = setAt t j (some z) i := e.trans (setAt_ne _ _ h).symm
theorem own_row {n : KN K} {c} (h : Own (.row n c)) : ¬ isPair n ∧ ¬ (isTree n ∧ D.privCall c) :=
  ⟨fun p => by cases n <;> first | exact p | exact h.elim id (·.1), fun p => h.elim (fun z => by cases n <;> first | exact z | exact p.1) fun z => z.2 p.2⟩
theorem own_plain {c : Call K} {w} (h : Own (.plain c)) : Below s w c := by
  cases c with
  | pub => exact h
  | key => exact .inl h
/-- A slot of the layer. -/
theorem own_two (R : Rel2 g s t u o l y b k) {j} (hj : Own j) {f : Big → NP K α} {f' : LSt K → Big → XP K β}
    (N : ∀ t' u' lt z, Rel2 g s t' u' o { l with t := lt } y b k → Grows t t' → t' j = some z →
      W nk cm F (f z) t' u' o ≤ X cd nk cm G (f' { l with t := lt } z) x b k) :
    W nk cm F (sask (.show j) f) t u o ≤ X cd nk cm G (own l j f') x b k := by
  have hd : ¬ Deep j := fun p => by cases j <;> first | exact p | exact hj
  have T := R.tb
  rw [X_own]
  cases e : t j with
  | some z => rw [W_show_some e, E_lazy_some ((T.own j hj).trans e)]; exact N t _ l.t z (R.shown hd) (.rfl' t) e
  | none =>
    rw [W_show_none e, E_lazy_none ((T.own j hj).trans e), ← D.unifT_big]
    exact E_mono _ fun z => N _ _ _ z (R.set e hd z (fun i p => look_set eq_comm (T.own i p))
      (fun n c p r => off_set (T.priv n c p r) fun w => (own_row (w ▸ hj)).2 ⟨p, r⟩)
      (fun n p r c v => off_set (T.sec n p r c v) fun w => (own_row (w ▸ hj)).1 r) (fun _ _ _ => rfl)
      (fun c p => off_set (T.out c p) fun w => p (own_plain (w ▸ hj)))
      (fun v c p w => by rw [w] at hj; rw [pair_cls hj] at p; cases p) fun n c p w => absurd p (own_row (w ▸ hj)).1) (.set e _) (setAt_self ..)
theorem W_plain (c : Call K) (f : NSt K → Big → NP K α) :
    ∃ ap, W nk cm F (plainN s c f) t u o = W nk cm F (sask (.show (.plain c)) (f { s with apart := ap })) t u o := by
  unfold plainN; split
  · exact ⟨_, by rw [W_dt, W_pt]⟩
  · exact ⟨s.apart, rfl⟩
/-- A pair call under bytes stays in the layer. -/
theorem pcall_two (R : Rel2 g s t u o l y b k) (hG : ∀ r, 0 ≤ G r) {halt : NP K α} (hh : ∀ t u o, W nk cm F halt t u o = 0) {v d} (hd : pairCall d)
    {f : NSt K → Big → NP K α} {f' : LSt K → Big → XP K β}
    (N : ∀ ap t' u' o' lt z, Rel2 g { s with apart := ap } t' u' o' { l with t := lt } y b k → Grows t t' →
      W nk cm F (f { s with apart := ap } z) t' u' o' ≤ X cd nk cm G (f' { l with t := lt } z) x b k) :
    W nk cm F (callN halt s (.key v d) f) t u o ≤ X cd nk cm G (own l (l.n.pslot v d) f') x b k := by
  rw [show l.n.pslot v d = s.pslot v d by rw [R.nr.lists]; rfl]
  obtain ⟨ct, hc⟩ : ∃ ct, ctOf d = some ct := by cases d <;> first | exact ⟨_, rfl⟩ | exact hd.elim
  simp only [callN, pair_cls hd, hc]
  unfold NSt.pslot
  cases s.opn.find? fun e => bytesOf e.2.k = v ∧ (KN.base e.1, d) ∈ s.rows with
  | some e => exact own_two R (j := .row (.base e.1) d) (.inl trivial) fun t' u' lt z R' p _ => N s.apart t' u' o lt z R' p
  | none =>
    dsimp only; rw [W_kask]; simp only [ko, kemO, E_pure]
    by_cases w : ∃ e ∈ o.shut, e.ct = ct ∧ bytesOf e.k = v
    · rw [if_pos w]; dsimp only; rw [hh]; exact X_nn hG ..
    · rw [if_neg w]; dsimp only
      obtain ⟨ap, e⟩ := W_plain (nk := nk) (cm := cm) (F := F) (s := s) (t := t) (u := u) (o := { o with tests := (ct, v) :: o.tests }) (.key v d) f
      rw [e]
      have R' : Rel2 g s t u { o with tests := (ct, v) :: o.tests } l y b k := { R with km := { R.km with } }
      exact own_two (R'.ap ap) (j := .plain (.key v d)) hd fun t' u' lt z R' p _ => N ap t' u' _ lt z R' p
theorem mark_two (R : Rel2 g s t u o l y b k) {kd v} (hl : (s.lab.find? fun e => e.2 = v ∧ ncls e.1 = some kd) = none) {z : Rat} (h0 : 0 ≤ z)
    {f : NSt K → NP K α} (N : Rel2 g { s with ks := (kd, v) :: s.ks } t u o l y b k → W nk cm F (f { s with ks := (kd, v) :: s.ks }) t u o ≤ z) :
    W nk cm F (mark s kd v f) t u o ≤ z := by
  unfold mark; rw [W_pt]
  have T := R.tb
  refine W_probe _ _ h0 fun nh => N ⟨⟨{ T with
      inj := fun n p r => ⟨(T.inj n p r).1, fun e m => (List.mem_cons.1 m).elim (fun w c => ?_) ((T.inj n p r).2 e)⟩
      plain := fun v c p r => List.mem_cons_of_mem _ (T.plain v c p r) }, R.hs,
    { R.nr with
      pv := fun a v p r => List.mem_cons_of_mem _ (R.nr.pv a v p r)
      lab := fun e p => ⟨(R.nr.lab e p).1, fun c m => (List.mem_cons.1 m).elim
        (fun w r a => List.find?_eq_none.1 hl e p (decide_eq_true (by subst w; exact ⟨a, r⟩))) ((R.nr.lab e p).2 c)⟩ },
    { R.km with }, R.τ, R.cold⟩, { R.en with }⟩
  subst w
  cases n <;> first | exact r.elim | skip
  have d := T.drawn _ p
  obtain ⟨e, e1, e2⟩ := tries_hit (u := u) d.1 d.2 List.mem_cons_self (T.hid _ (d.2 _ List.mem_cons_self) trivial)
  exact nh e (List.mem_flatMap.2 ⟨_, p, by rw [← show _ = v from c]; exact e1⟩) e2
/-- After a read of the table below; the slot j is drawn if P holds. -/
def Next2 (nk cm : Nat) (F : α → Tab (Slot K) → List (Slot K) → OSt K → Rat) (g : BH K) (s : NSt K) (t : Tab (Slot K)) (o : OSt K) (l : LSt K)
    (y : BH K) (b : ISt K) (k : KX K) (P : Tab (Slot K) → Prop) (f : NSt K → Big → NP K α) (Ψ : Big → RT K → Rat) : Prop :=
  ∀ ks ap t' u' ro z, Rel2 g { s with ks := ks, apart := ap } t' u' o l y { b with ro := ro } k → Grows t t' → P t' →
    W nk cm F (f { s with ks := ks, apart := ap } z) t' u' o ≤ Ψ z ro
variable {f : NSt K → Big → NP K α} {Ψ : Big → RT K → Rat}
theorem plain_two (R : Rel2 g s t u o l y b k) {c : Call K} (hb : ¬ Below s (iv t) c)
    (hk : ∀ v d, cls d = some .pair → c = .key v d → (.pair, v) ∈ s.ks) (N : Next2 nk cm F g s t o l y b k (fun _ => True) f Ψ) :
    W nk cm F (plainN s c f) t u o ≤ L b.ro c Ψ := by
  obtain ⟨ap, e⟩ := W_plain (nk := nk) (cm := cm) (F := F) (s := s) (t := t) (u := u) (o := o) c f
  have T := R.tb
  rw [e]
  cases r : t (.plain c) with
  | some z => rw [W_show_some r, L_some ((T.out c hb).trans r)]; exact N s.ks ap t _ b.ro z ((R.ap ap).shown id) (.rfl' t) trivial
  | none =>
    rw [W_show_none r, L_none ((T.out c hb).trans r)]
    exact E_mono _ fun z => N s.ks ap _ _ _ z ((R.set r id z (fun i p => off_set (T.own i p) fun w => hb (own_plain (w ▸ p)))
      (fun n d p r => off_set (T.priv n d p r) nofun)
      (fun n p r d v => look_set ⟨fun w => absurd (by rw [w]; exact .inr ⟨n, p, r, v, rfl⟩) hb, nofun⟩ (T.sec n p r d v))
      (fun v d p => by rw [D.look_cons, if_neg fun w => hb (by rw [w]; exact .inl p)])
      (fun d p => look_set ⟨fun w => w ▸ rfl, fun w => (Slot.plain.inj w).symm⟩ (T.out d p))
      (fun v d p w => hk v d p (Slot.plain.inj w)) nofun).ap ap) (.set r _) trivial
/-- A call under bytes that are no label, and no pair call. -/
theorem call_two (R : Rel2 g s t u o l y b k) (h0 : ∀ z r, 0 ≤ Ψ z r) {halt : NP K α} {c : Call K}
    (hc : ∀ v d, c = .key v d → ¬ pairCall d ∧ ∀ e ∈ s.lab, e.2 = v → ncls e.1 = cls d → cls d = none)
    (N : Next2 nk cm F g s t o l y b k (fun _ => True) f Ψ) : W nk cm F (callN halt s c f) t u o ≤ L b.ro c Ψ := by
  cases c with
  | pub c => exact plain_two R id nofun N
  | key v d =>
    obtain ⟨h1, h2⟩ := hc v d rfl
    unfold callN; dsimp only; split
    · rename_i kd hk
      have hl : (s.lab.find? fun e => e.2 = v ∧ ncls e.1 = some kd) = none := List.find?_eq_none.2 fun e p z => by
        have z := of_decide_eq_true z
        rw [h2 e p z.1 (z.2.trans hk.symm)] at hk; cases hk
      rw [hl]
      exact mark_two R hl (E_nonneg _ fun _ => h0 ..) fun R' => plain_two R'
        (fun z => z.elim h1 fun ⟨n, p, r, _, w⟩ => (R'.tb.inj n p r).2 _ List.mem_cons_self w)
        (fun v' d' p w => by cases w; rw [hk] at p; cases p; exact List.mem_cons_self) N
    · rename_i ct _ e; exact absurd (pair_ct e) h1
    · rename_i hk _
      exact plain_two R (fun z => z.elim h1 fun ⟨n, _, _, p, _⟩ => by rw [hk] at p; cases p) (fun v' d' p w => by cases w; rw [hk] at p; cases p) N
theorem row_two (R : Rel2 g s t u o l y b k) {n c} (hn : n ∈ s.names) (hp : isPair n) (hc : cls c = some .pair) {f : Big → NP K α}
    (N : ∀ t' u' ro z, Rel2 g s t' u' o l y { b with ro := ro } k → Grows t t' → t' (.row n c) ≠ none → W nk cm F (f z) t' u' o ≤ Ψ z ro) :
    W nk cm F (sask (.show (.row n c)) f) t u o ≤ L b.ro (.key (iv t n) c) Ψ := by
  have T := R.tb
  cases r : t (.row n c) with
  | some z => rw [W_show_some r, L_some ((T.sec n hn hp c hc).trans r)]; exact N t _ b.ro z (R.shown id) (.rfl' t) (by rw [r]; nofun)
  | none =>
    rw [W_show_none r, L_none ((T.sec n hn hp c hc).trans r)]
    exact E_mono _ fun z => N _ _ _ z (R.set r id z (fun i p => off_set (T.own i p) fun w => (own_row (w ▸ p)).1 hp)
      (fun m d p r => off_set (T.priv m d p r) fun w => by cases w; cases n <;> first | exact hp | exact p)
      (fun m p r d v => look_set ⟨fun w => by rw [(T.inj n hn hp).1 m p r (Call.key.inj w).1, (Call.key.inj w).2], fun w => by cases w; rfl⟩
        (T.sec m p r d v))
      (fun v d p => by rw [D.look_cons, if_neg fun w => by cases w; rw [pair_cls p] at hc; cases hc])
      (fun d p => look_set ⟨fun w => absurd (by rw [← w]; exact .inr ⟨n, hn, hp, hc, rfl⟩) p, nofun⟩ (T.out d p))
      nofun fun m d _ w => (Slot.row.inj w).1 ▸ hn) (.set r _) (by rw [setAt_self]; nofun)
theorem priv_two (R : Rel2 g s t u o l y b k) {n c} (hn : isTree n) (hc : D.privCall c) {f : Big → NP K α} {Ψ : Big × Table (KN K × KCall K) Big → Rat}
    (N : ∀ t' u' pv z, Rel2 g s t' u' o l y { b with priv := pv } k → Grows t t' → W nk cm F (f z) t' u' o ≤ Ψ (z, pv)) :
    W nk cm F (sask (.show (.row n c)) f) t u o ≤ (lazy (univ Big) b.priv (n, c)).E Ψ := by
  have T := R.tb
  have np : ¬ isPair n := fun p => by cases n <;> first | exact p | exact hn
  cases r : t (.row n c) with
  | some z => rw [W_show_some r, E_lazy_some ((T.priv n c hn hc).trans r)]; exact N t _ b.priv z (R.shown id) (.rfl' t)
  | none =>
    rw [W_show_none r, E_lazy_none ((T.priv n c hn hc).trans r), ← D.unifT_big]
    exact E_mono _ fun z => N _ _ _ z (R.set r id z (fun i p => off_set (T.own i p) fun w => (own_row (w ▸ p)).2 ⟨hn, hc⟩)
      (fun m d p r => look_set ⟨fun w => by cases w; rfl, fun w => by cases w; rfl⟩ (T.priv m d p r))
      (fun m p r d v => off_set (T.sec m p r d v) fun w => np ((Slot.row.inj w).1 ▸ r)) (fun _ _ _ => rfl)
      (fun d p => off_set (T.out d p) nofun) nofun fun m d p w => absurd ((Slot.row.inj w).1 ▸ p) np) (.set r _)
/-- A call under a handle with bytes below. -/
theorem at_two (R : Rel2 g s t u o l y b k) (h0 : ∀ z r, 0 ≤ Ψ z r) {halt : NP K α} {a kd c} (hk : kindAt g a = some kd) (ht : D.treeK kd = false)
    (hc : (kd = .pair ∧ cls c = some .pair) ∨ (¬ kept (some kd) ∧ cls c = none ∧ ¬ pairCall c))
    (N : Next2 nk cm F g s t o l y b k (fun t' => isPair (s.name a) → t' (.row (s.name a) c) ≠ none) f Ψ) :
    W nk cm F (atN halt s a c f) t u o ≤ L b.ro (.key (jval b a) c) Ψ := by
  rw [(R.jval hk ht).2]
  have sh : Sh2 kd (s.name a) := R.nr.hf.shape a kd hk
  unfold atN; split
  · rename_i v e
    rw [e] at N ⊢
    refine call_two R h0 (fun v' d w => ?_) fun ks ap t' u' ro z R' p _ => N ks ap t' u' ro z R' p fun w => w.elim
    cases w
    rcases hc with ⟨rfl, hc⟩ | hc
    · exact ⟨fun p => (by rw [pair_cls p] at hc; cases hc), fun z p r w => absurd r ((R.nr.lab z p).2 _ (R.nr.pv a v hk e) (w.trans hc))⟩
    · exact ⟨hc.2.2, fun _ _ _ _ => hc.2.1⟩
  · rename_i nv
    have nv : ¬ isVal (s.name a) := fun p => by cases e : s.name a <;> rw [e] at p <;> first | exact nv _ e | exact p
    rcases hc with ⟨rfl, hc⟩ | hc
    · exact row_two R (R.nr.mem hk) (sh.resolve_left nv) hc fun t' u' ro z R' p r => N s.ks s.apart t' u' ro z R' p fun _ => r
    · exact absurd (sh_val sh ht hc.1) nv

end E2E.AK
