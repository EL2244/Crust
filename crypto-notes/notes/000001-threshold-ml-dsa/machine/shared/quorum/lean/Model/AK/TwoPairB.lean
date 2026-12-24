import Model.AK.TwoRead
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
attribute [local irreducible] unifT
variable {K : Kem1} {s : NSt K} {t : Tab (Slot K)} {u : List (Slot K)} {o : OSt K} {α β : Type} {nk cm : Nat}
  {F : α → Tab (Slot K) → List (Slot K) → OSt K → Rat} {l : LSt K} {b : ISt K} {k : KX K} {g y : BH K}

theorem Carries.leaf {n ct} (h : Carries s n ct) : isVal n ∨ isBase n := h.elim (fun ⟨_, _, e, _⟩ => .inr (e ▸ trivial)) fun e => .inl e.1
theorem iv_leaf {a c n} (h : isVal n ∨ isBase n) (z) : iv (setAt t (.irow a c) z) n = iv t n := by
  cases n <;> first | rfl | exact h.elim False.elim False.elim | exact congrArg (tk 32) (setAt_ne _ _ nofun)
theorem Tb.iv_new {lt ro pv} (T : Tb s t u lt ro pv) {a c} (h : t (.irow a c) = none) (z) {n} (hn : n ∈ s.names) :
    iv (setAt t (.irow a c) z) n = iv t n := by
  have d := (T.drawn n hn).2
  cases n <;> first | rfl | exact congrArg (tk 32) (setAt_ne _ _ nofun) | exact sumT_set _ (fun w => d _ w h) _ _
theorem ct_pair {c : KCall K} {ct} (h : ctOf c = some ct) : pairCall c := by cases c <;> first | trivial | cases h
theorem Tb.irow {lt ro pv} (T : Tb s t u lt ro pv) {a c ct} (h : t (.irow a c) = none) (hc : ctOf c = some ct) (ha : Carries s a ct)
    (hp : ∀ p m, (p, ct, m) ∈ s.made → iv t a = iv t (.base m) → a = .base m) (z : Big) : look ro (.key (iv t a) c) = none ∧
    Tb s (setAt t (.irow a c) (some z)) (.irow a c :: u) lt ((.key (iv t a) c, z) :: ro) pv := by
  have e : ∀ {n}, n ∈ s.names → iv (setAt t (.irow a c) (some z)) n = iv t n := fun hn => T.iv_new h _ hn
  have p : ∀ j, ¬ Deep j → setAt t (.irow a c) (some z) j = t j := fun j w => setAt_ne _ _ fun q => w (q ▸ trivial)
  have fr : ∀ a', t (.irow a' c) ≠ none → iv t a' ≠ iv t a := fun a' w q => by
    obtain ⟨_, ct', r1, r2, r3⟩ := T.half a' c w
    obtain rfl := Option.some.inj (hc.symm.trans r1)
    refine w (?_ : t (.irow a' c) = none)
    rcases ha with ⟨_, m, rfl, v⟩ | ⟨v, _⟩
    · rw [r3 _ m v q]; exact h
    · rcases r2 with ⟨_, m, rfl, v'⟩ | ⟨v', _⟩
      · rw [← hp _ m v' q.symm]; exact h
      · cases a <;> first | exact v.elim | skip
        cases a' <;> first | exact v'.elim | skip
        cases q; exact h
  have old : ∀ a' d, setAt t (.irow a c) (some z) (.irow a' d) ≠ none → (a' = a ∧ d = c) ∨
      (t (.irow a' d) ≠ none ∧ setAt t (.irow a c) (some z) (.irow a' d) = t (.irow a' d)) := fun a' d w => by
    by_cases q : Slot.irow a' d = .irow a c
    · exact .inl (Slot.irow.inj q)
    · exact .inr ⟨by rwa [setAt_ne _ _ q] at w, setAt_ne _ _ q⟩
  refine ⟨T.free _ c (ct_pair hc) fr, fun j w => ?_, fun n d v w => by rw [p (.row n d) id]; exact T.priv n d v w, fun n v w d q => ?_,
    fun a' d w => ?_, fun v d w q => ?_, fun d w => ?_,
    fun n v w => ⟨fun n' v' w' q => (T.inj n v w).1 n' v' w' (by rwa [e v, e v'] at q), by rw [e v]; exact (T.inj n v w).2⟩,
    fun v d w q => T.plain v d w (by rwa [p (.plain _) id] at q), fun n d w q => T.fresh n d w (by rwa [p (.row n d) id] at q),
    fun n v => ⟨(T.drawn n v).1, fun j w => set_ne ((T.drawn n v).2 j w)⟩, T.ord,
    fun m => by rw [show setAt t (.irow a c) (some z) (.ik m) = t (.ik m) from setAt_ne _ _ nofun]; exact T.ik m, fun j v w => ?_⟩
  · rw [p j fun q => by cases j <;> first | exact q | exact w]; exact T.own j w
  · rw [e v, p (.row n d) id, D.look_cons, if_neg fun r => by rw [← (Call.key.inj r).2, cls_ct hc] at q; cases q]; exact T.sec n v w d q
  · rcases old a' d w with ⟨rfl, rfl⟩ | ⟨v, q⟩
    · exact ⟨by rw [iv_leaf ha.leaf, D.look_cons, if_pos rfl, setAt_self], ct, hc, ha, fun p m v q =>
        hp p m v (by rwa [iv_leaf ha.leaf, iv_leaf (n := .base m) (.inr trivial)] at q)⟩
    · obtain ⟨r0, ct', r1, r2, r3⟩ := T.half a' d v
      refine ⟨?_, ct', r1, r2, fun p m v q => r3 p m v (by rwa [iv_leaf r2.leaf, iv_leaf (n := .base m) (.inr trivial)] at q)⟩
      rw [iv_leaf r2.leaf, q, D.look_cons, if_neg fun r => by injection r with r4 r5; subst r5; exact fr a' v r4.symm, r0]
  · rw [D.look_cons, if_neg fun r => by
      injection r with r4 r5; subst r5; exact q a (by rw [setAt_self]; nofun) ((iv_leaf ha.leaf _).trans r4)]
    exact T.free v d w fun a' r => by
      obtain ⟨_, _, _, r2, _⟩ := T.half a' d r
      rw [← iv_leaf (a := a) (c := c) r2.leaf (some z)]; exact q a' (set_ne r)
  · rw [p (.plain d) id, D.look_cons, if_neg fun r => w (by rw [← r]; exact .inl (ct_pair hc))]
    refine T.out d fun r => w ?_
    cases d with
    | pub => exact r
    | key v d => exact r.imp id fun ⟨n, r1, r2, r3, r4⟩ => ⟨n, r1, r2, r3, (e r1).trans r4⟩
  · by_cases q : j = .irow a c
    · exact q ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (T.hid j (by rwa [setAt_ne _ _ q] at v) w)
theorem Km.cong {w w' : KN K → Bytes} (M : Km s w o b k) (h : ∀ m, w' (.base m) = w (.base m)) : Km s w' o b k :=
  { M with
    keys := by simp only [h]; exact M.keys
    encs := fun z i j => ⟨(M.encs z i j).1.trans (by
      cases e : look s.encs (z, i, j) with
      | none => rfl
      | some c => obtain ⟨m, q, _⟩ := (M.encs z i j).2 c e; simp only [Option.map_some, q, h]), (M.encs z i j).2⟩ }
/-- A half below. -/
theorem irow_two (R : Rel2 g s t u o l y b k) {a c ct} (hc : ctOf c = some ct) (ha : Carries s a ct)
    (hp : ∀ p m, (p, ct, m) ∈ s.made → iv t a = iv t (.base m) → a = .base m) {f : Big → NP K α} {Ψ : Big → RT K → Rat}
    (N : ∀ t' u' ro z, Rel2 g s t' u' o l y { b with ro := ro } k → Grows t t' → t' (.irow a c) = some z →
      (∀ n, isVal n ∨ isBase n → iv t' n = iv t n) → W nk cm F (f big0) t' u' o ≤ Ψ z ro) :
    W nk cm F (sask (.draw false (.irow a c)) f) t u o ≤ L b.ro (.key (iv t a) c) Ψ := by
  cases e : t (.irow a c) with
  | some z =>
    have n : t (.irow a c) ≠ none := by rw [e]; nofun
    rw [W_draw_some n, L_some ((R.tb.half a c n).1.trans e)]
    exact N t u b.ro z R (.rfl' t) e fun _ _ => rfl
  | none =>
    rw [W_draw_none e, L_none (R.tb.irow e hc ha hp big0).1]
    exact E_mono _ fun z => N _ _ _ z ⟨⟨(R.tb.irow e hc ha hp z).2, R.hs, R.nr.cong fun n hn => R.tb.iv_new e _ hn,
      { R.km.cong (w' := iv (setAt t (.irow a c) (some z))) fun m => iv_leaf (n := .base m) (.inr trivial) _ with }, R.τ, fun c w => (R.cold c w).grow (.set e _)⟩, R.en.grow (.set e _)⟩
      (.set e _) (setAt_self ..) fun n hn => iv_leaf hn _
/-- A pair that is born with a shut half. -/
theorem born_two {lt ro pv} (T : Tb s t u lt ro pv) {p q i j cx lo hi} (ij : i < j) (hd : ∀ z ∈ NSt.iparts (.pair p q i j cx lo hi), t z ≠ none)
    {z : Rat} (h0 : 0 ≤ z) {f : NSt K → NP K α} (N : Tb (s.push (.pair p q i j cx lo hi)) t u lt ro pv → W nk cm F (f s) t u o ≤ z) :
    W nk cm F (born s (.pair p q i j cx lo hi) f) t u o ≤ z := by
  unfold born; rw [W_pt]
  refine W_probe _ _ h0 fun nh => N ?_
  by_cases hn : KN.pair p q i j cx lo hi ∈ s.names
  · exact T.old fun _ => hn
  have nd : (NSt.iparts (.pair p q i j cx lo hi)).Nodup := by
    simp only [NSt.iparts, List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
    exact fun e => by injection e with _ e; injection e with e; exact Fin.lt_irrefl _ (e ▸ ij)
  have hu : ∀ z ∈ NSt.iparts (.pair p q i j cx lo hi), z ∈ u := fun z w => T.hid z (hd z w) (by
    simp only [NSt.iparts, List.mem_cons, List.not_mem_nil, or_false] at w; rcases w with rfl | rfl <;> trivial)
  have k1 : ∀ e ∈ s.ks, iv t (.pair p q i j cx lo hi) ≠ e.2 := fun e he w => by
    obtain ⟨v, e1, e2⟩ := tries_hit nd hd List.mem_cons_self (hu _ List.mem_cons_self)
    exact nh v (List.mem_append_left _ (List.mem_flatMap.2 ⟨e, he, w ▸ e1⟩)) e2
  have k2 : ∀ m ∈ s.names, isPair m → iv t (.pair p q i j cx lo hi) ≠ iv t m := fun m hm pm w => by
    cases m <;> first | exact pm.elim | skip
    rename_i p' q' i' j' cx' lo' hi'
    have o' := T.ord _ _ _ _ _ _ _ hm
    have : ∃ z ∈ NSt.iparts (.pair p q i j cx lo hi), z ∉ NSt.iparts (.pair p' q' i' j' cx' lo' hi') := Classical.byContradiction fun c => by
      have a1 := Classical.not_not.1 fun r => c ⟨_, List.mem_cons_self, r⟩
      have a2 := Classical.not_not.1 fun r => c ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, r⟩
      simp only [NSt.iparts, List.mem_cons, List.not_mem_nil, or_false] at a1 a2
      rcases a1 with a1 | a1 <;> cases a1
      · rcases a2 with a2 | a2 <;> cases a2
        · exact Fin.lt_irrefl _ ij
        · exact hn hm
      · exact Fin.lt_asymm ij o'
    obtain ⟨z, z1, z2⟩ := this
    obtain ⟨v, e1, e2⟩ := meet_hit nd hd z1 z2 (hu z z1) w
    exact nh v (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hm, List.mem_append_left _ e1⟩)) e2
  have nm : ∀ {m}, m ∈ (s.push (.pair p q i j cx lo hi)).names → m ∈ s.names ∨ m = .pair p q i j cx lo hi := fun h =>
    (List.mem_append.1 h).imp id List.mem_singleton.1
  refine { T with
    sec := fun m a v c w => (nm a).elim (fun r => T.sec m r v c w) fun r => ?_, out := fun c w => T.out c fun r => w ?_
    inj := fun m a v => ⟨fun m' a' v' w => ?_, (nm a).elim (fun r => (T.inj m r v).2) fun r => r ▸ k1⟩
    fresh := fun m c v w => List.mem_append_left _ (T.fresh m c v w)
    drawn := fun m a => (nm a).elim (T.drawn m) fun r => r ▸ ⟨nd, hd⟩
    ord := fun _ _ _ _ _ _ _ a => (nm a).elim (T.ord _ _ _ _ _ _ _) fun r => by cases r; exact ij }
  · subst r
    rw [show t (.row (.pair p q i j cx lo hi) c) = none from Classical.byContradiction fun r => hn (T.fresh _ c v r),
      T.out (.key (iv t (.pair p q i j cx lo hi)) c) fun r => Or.elim r (fun r => by cases c <;> first | exact r | cases w)
        fun ⟨m, r1, r2, _, r4⟩ => k2 m r1 r2 r4.symm]
    exact Classical.byContradiction fun r => k1 _ (T.plain _ c w r) rfl
  · cases c with
    | pub => exact r
    | key v d => exact r.imp id fun ⟨n, r1, r2⟩ => ⟨n, List.mem_append_left _ r1, r2⟩
  · rcases nm a with r | r <;> rcases nm a' with r' | r'
    · exact (T.inj m r v).1 m' r' v' w
    · subst r'; exact absurd w.symm (k2 m r v)
    · subst r; exact absurd w (k2 m' r' v')
    · rw [r, r']

end E2E.AK
