import Model.AK.TwoCorruptionA
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
attribute [local irreducible] unifT
variable {K : Kem1} {s : NSt K} {t : Tab (Slot K)} {u : List (Slot K)} {o : OSt K} {nk cm : Nat} {cd : Codec} {h : AH K} {F : FN K} {G : GL K}
  {l : LSt K} {x : XH K} {b : ISt K} {k : KX K} {q : BQ K} {g y : BH K}

theorem X_pass (C : Ctx2 cd h (.q q) F G) (R : Rel2 (base h) s t u o l (baseX x) b k) (h1 : ∀ a, q ≠ .tell a) (hq : ¬ kemE q) :
    X cd nk cm G (low (.q q) fun a => .ret (.a a, l)) x b k =
      (SB.rstep cd nk cm (b, k.1) q).E fun r => G ((.a r.1, l), (.q q, .a r.1) :: x, r.2.1, r.2.2, k.2) := by
  rw [X_q (R.hs.fair C.fair.1) h1 (fun _ _ _ _ _ e => hq (e ▸ trivial)) fun _ _ _ _ _ e => hq (e ▸ trivial)]; simp only [X_ret]
theorem Ctx2.off {q} (C : Ctx2 cd h q F G) (s : NSt K) (t u o) : W nk cm F (.ret (.halt, s)) t u o = 0 := (W_ret _).trans (C.halt ..)
theorem Ctx2.ret (C : Ctx2 cd h (.q q) F G) (R : Rel2 (base h) s t u o l (baseX x) b k) {a} (ha : D.isH a = false) :
    W nk cm F (.ret (.a a, s)) t u o ≤ G ((.a a, l), (.q q, .a a) :: x, b, k) := by
  rw [W_ret]
  exact C.ih _ _ _ _ _ _ _ _ _ (R.same ha (R.hs.both C.fair.1 fun c n e => by rw [e] at ha; cases ha))
theorem Rel2.give (R : Rel2 g s t u o l y b k) (hf : Fair cd g q) {kd n} (hk : q.hk = some kd) (hn : ¬ kept (some kd)) (sh : Sh2 kd n)
    (h1 : ∀ p, q = .hedge p → n = .hedge p) (h2 : ∀ p c, q = .derive p c → treeCall c → p < s.names.length ∧ n = .der (s.name p) c) :
    Rel2 ((q, .h s.names.length) :: g) (s.push n) t u o l ((q, .h s.names.length) :: y) (b.push n) k := by
  have v : isTree n ∨ isVal n := by
    cases e : D.treeK kd
    · exact .inr (sh_val sh e hn)
    · exact .inl (sh_tree sh e).1
  refine ⟨R.toRel0.push (mk := l.mk') (.inl rfl) (R.hs.both hf nofun) (R.tb.old fun p => ?_) (fun kd' e => ⟨by rw [hk] at e; cases e; exact sh, ?_⟩)
    (fun e => by rw [hk] at e; cases e) (fun _ e => absurd (.inr (.inr (hk ▸ e))) hn) (by rw [hk, if_neg hn]) (fun i ct z => ?_)
    fun m e => by subst e; exact (v.elim id id : False).elim, R.en.push R.nr.hf.len rfl h1 h2⟩
  · cases n <;> first | exact p.elim | exact (v.elim id id : False).elim
  · unfold dn; split
    · rfl
    · rename_i z; cases n <;> first | rfl | exact (v.elim z id : False).elim
  · rcases car_one z with e | ⟨⟨p, e⟩, _⟩ <;> cases e
    cases hk; exact absurd (.inr (.inl rfl)) hn
theorem Ctx2.give (C : Ctx2 cd h (.q q) F G) (R : Rel2 (base h) s t u o l (baseX x) b k) {kd n} (hk : q.hk = some kd) (hn : ¬ kept (some kd))
    (sh : Sh2 kd n) (h1 : ∀ p, q = .hedge p → n = .hedge p) (h2 : ∀ p c, q = .derive p c → treeCall c → p < s.names.length ∧ n = .der (s.name p) c) :
    W nk cm F (s.give n) t u o ≤ G ((.a (.h b.names.length), l), (.q q, .a (.h b.names.length)) :: x, b.push n, k) := by
  unfold NSt.give; rw [W_ret, R.nr.len]; exact C.ih _ _ _ _ _ _ _ _ _ (R.give C.fair.1 hk hn sh h1 h2)
theorem W_new {n : KN K} {z : Rat} (h0 : 0 ≤ z) (h : W nk cm F (s.give n) t u o ≤ z) :
    W nk cm F (if n ∈ s.names then s.give n else born s n fun s => s.give n) t u o ≤ z := by
  split
  · exact h
  · exact W_born _ h0 h
theorem Rel2.jv (R : Rel2 g s t u o l y b k) {a kd} (hk : kindAt g a = some kd) (ht : D.treeK kd = false) (hn : ¬ kept (some kd)) :
    boxN.jv (s.name a) = SB.jval b a := by
  have v : isVal (s.name a) := sh_val (R.nr.hf.shape a kd hk) ht hn
  rw [(R.jval hk ht).2]; cases e : s.name a <;> rw [e] at v <;> first | rfl | exact v.elim
theorem nk_sk : ¬ kept (some .sk) ∧ ¬ kept (some .seed) ∧ ¬ kept (some .run) ∧ ¬ kept (some .tag) := by simp [kept]

theorem two_hash {z} : Step2 (K := K) cd nk cm (.q (.hash z)) := fun h F G C s t u o l x b k R => by
  simp only [boxN, boxL]; rw [X_pass C R nofun id, R_hash, W_coin, ← R.τ]
  exact E_mono _ fun r => C.ret (s := { s with τ := r.2 }) (b := { b with τ := r.2 })
    ⟨⟨{ R.tb with }, R.hs, { R.nr with }, { R.km with }, rfl, R.cold⟩, { R.en with }⟩ rfl
theorem two_mention {z} : Step2 (K := K) cd nk cm (.q (.mention z)) := fun h F G C s t u o l x b k R => by
  simp only [boxN, boxL]; rw [X_pass C R nofun id, R_mention]; exact C.ret R rfl
theorem two_sum {a z} : Step2 (K := K) cd nk cm (.q (.sum a z)) := fun h F G C s t u o l x b k R => by
  simp only [boxN, boxL]; rw [X_pass C R nofun id, R_sum, R.jv C.fair.1 rfl nk_sk.1]; exact C.ret R rfl
theorem two_tell {a} : Step2 (K := K) cd nk cm (.q (.tell a)) := fun h F G C s t u o l x b k R => by
  have e : ∀ z, D.isH z = false → F (.a z, s) t u o ≤ G ((.a z, l), x, b, k) := fun z p => C.ih _ _ _ _ _ _ _ _ _ (R.same p (R.hs.up p id))
  simp only [boxN, boxL]
  rw [X_ret, W_ret, R.nr.mk', if_pos (.inr (.inr C.fair.1)), show l.n.lab = s.lab by rw [R.nr.lists], Option.getD_some]
  cases s.name a <;> first | exact e _ rfl | (dsimp only; cases look s.lab _ <;> exact e _ rfl)
theorem two_ro {c} : Step2 (K := K) cd nk cm (.q (.ro c)) := fun h F G C s t u o l x b k R => by
  simp only [boxN, boxL]; rw [X_pass C R nofun id, R_ro]
  refine call_two (Ψ := fun z ro => G ((.a (.big z), l), (.q (.ro c), .a (.big z)) :: x, { b with ro := ro }, k)) R (fun _ _ => C.nn _)
    (fun v d e => ?_) fun ks ap t' u' ro z R' _ _ => C.ret R' rfl
  subst e
  have p : rcptCall d := C.fair.2.1
  cases d <;> first | exact p.elim | exact ⟨id, fun _ _ _ _ => rfl⟩
theorem two_hedge {p} : Step2 (K := K) cd nk cm (.q (.hedge p)) := fun h F G C s t u o l x b k R => by
  simp only [boxN, boxL]; rw [X_pass C R nofun id, R_hedge, W_dt]
  exact W_new (C.nn _) (C.give R rfl (by simp [kept]) ⟨trivial, rfl⟩ (fun _ e => by cases e; rfl) nofun)
theorem kind_cls {c : KCall K} {kd} (h : c.kind = some kd) (ht : D.treeK kd = false) :
    (kd = .pair ∧ cls c = some .pair) ∨ (¬ kept (some kd) ∧ cls c = none ∧ ¬ pairCall c) := by
  cases c <;> cases h <;> first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨by simp [kept], rfl, id⟩ | cases ht
theorem atN_name {α : Type} {halt : NP K α} {a c f} (h : ¬ isVal (s.name a)) : atN halt s a c f = sask (.show (.row (s.name a) c)) (f s) := by
  unfold atN; split
  · rename_i e; exact absurd (e ▸ trivial) h
  · rfl
theorem two_eval {a c} : Step2 (K := K) cd nk cm (.q (.eval a c)) := fun h F G C s t u o l x b k R => by
  obtain ⟨kd, e⟩ := Option.ne_none_iff_exists'.1 C.fair.1.2
  have hk := C.fair.1.1.trans e
  simp only [boxN, boxL]; rw [X_pass C R nofun id]
  cases ht : D.treeK kd
  · rw [R_eval_val _ _ _ (R.jval hk ht).1]
    exact at_two (Ψ := fun z ro => G ((.a (.big z), l), (.q (.eval a c), .a (.big z)) :: x, { b with ro := ro }, k)) R (fun _ _ => C.nn _) hk ht
      (kind_cls e ht) fun ks ap t' u' ro z R' _ _ => C.ret R' rfl
  · obtain ⟨p, r, _⟩ := R.tree hk ht
    rw [R_eval_tree (b, k.1) _ _ (p ▸ tree_not_val r), atN_name (tree_not_val r)]; dsimp only; rw [p]
    exact priv_two R r (D.privCall_kind C.fair.1.2) fun t' u' pv z R' _ => C.ret R' rfl
theorem two_check {a c n tag} : Step2 (K := K) cd nk cm (.q (.check a c n tag)) := fun h F G C s t u o l x b k R => by
  have p : kindAt (base h) a = some .pair ∧ cls c = some .pair := by
    have := C.fair.1; cases c <;> first | exact this.elim | exact ⟨this.1, rfl⟩
  simp only [boxN, boxL]; rw [X_pass C R nofun id, R_check]
  exact at_two (Ψ := fun z ro => G ((.a (.bit (decide (tag = z.take n))), l), (.q (.check a c n tag), .a (.bit (decide (tag = z.take n)))) :: x,
    { b with ro := ro }, k)) R (fun _ _ => C.nn _) p.1 rfl (.inl ⟨rfl, p.2⟩) fun ks ap t' u' ro z R' _ _ => C.ret R' rfl
theorem two_seal {a th i w m hs} : Step2 (K := K) cd nk cm (.q (.seal a th i w m hs)) := fun h F G C s t u o l x b k R => by
  obtain ⟨⟨_, e⟩, p, _⟩ := C.fair.1
  have hk : kindAt (base h) a = some .sk := by unfold kindAt; rw [e]; rfl
  have v : (hs.map fun a => boxN.jv (s.name a)) = hs.map (SB.jval b) := List.map_congr_left fun z r =>
    (p z r).elim (fun w => R.jv w rfl nk_sk.2.1) fun w => R.jv w rfl nk_sk.2.2.1
  simp only [boxN, boxL]; rw [X_pass C R nofun id, R_seal]
  refine at_two (Ψ := fun z ro => let c := BA.bytes (xorB (cd.plain m (hs.map (SB.jval b))) (z.take (cd.plain m (hs.map (SB.jval b))).length))
    G ((.a c, l), (.q (.seal a th i w m hs), .a c) :: x, { b with ro := ro }, k)) R (fun _ _ => C.nn _) hk rfl (.inr ⟨nk_sk.1, rfl, id⟩)
    fun ks ap t' u' ro z R' _ _ => ?_
  rw [← v]; exact C.ret R' rfl
theorem two_derive {a c} : Step2 (K := K) cd nk cm (.q (.derive a c)) := fun h F G C s t u o l x b k R => by
  obtain ⟨kd, kd', m, hk⟩ := C.fair.1
  have hq : (BQ.derive a c).hk = some kd' := by simp only [BQ.hk, m, Option.map_some]
  simp only [boxN, boxL]; rw [X_pass C R nofun id]
  rcases D.makes_kind m with ⟨rfl, p⟩ | ⟨p1, p2, p3⟩ | ⟨rfl, rfl, th, i, n, rfl⟩
  · have c1 : ¬ treeCall c ∧ cls c = some .pair ∧ (runCall c ∨ seedCall c → c.len = 64) := by
      cases c <;> cases m <;> exact ⟨id, rfl, fun z => by first | rfl | exact (z.elim id id : False).elim⟩
    have nk' : ¬ kept (some kd') := by rcases p with rfl | rfl <;> simp [kept]
    have sv : ∀ v, Sh2 kd' (.val v : KN K) := fun v => by rcases p with rfl | rfl <;> trivial
    let Ψ : Big → RT K → Rat := fun z ro => G ((.a (.h b.names.length), l), (.q (.derive a c), .a (.h b.names.length)) :: x,
      ISt.push { b with ro := ro } (.val (z.take c.len)), k)
    rw [if_neg c1.1, R_derive_val _ _ _ (R.jval hk rfl).1]
    show _ ≤ L b.ro (.key (SB.jval b a) c) Ψ
    split
    · rename_i z
      have sh : Sh2 .pair (s.name a) := R.nr.hf.shape a _ hk
      rw [(R.jval hk rfl).2]
      refine row_two R (R.nr.mem hk) (sh.resolve_left fun v => ?_) c1.2.1 fun t' u' ro y R' _ _ => ?_
      · cases e : s.name a <;> rw [e] at v z <;> first | exact z.1 rfl | exact v
      · rw [W_dt, ← c1.2.2 z.2]; exact C.give R' hq nk' (sv _) nofun fun _ _ e w => by cases e; exact absurd w c1.1
    · exact at_two R (fun _ _ => C.nn _) hk rfl (.inl ⟨rfl, c1.2.1⟩) fun ks ap t' u' ro z R' _ _ =>
        C.give R' hq nk' (sv _) nofun fun _ _ e w => by cases e; exact absurd w c1.1
  · obtain ⟨p, r, _⟩ := R.tree hk p1
    rw [if_pos p3, W_dt, R_derive_tree (b, k.1) _ _ (p ▸ tree_not_val r) fun z => by cases c <;> first | exact z | exact p3]
    dsimp only; rw [p]
    refine W_new (C.nn _) (C.give R hq (by cases kd' <;> first | (simp [kept]; done) | cases p2) ?_ nofun fun _ _ e _ => by cases e; exact ⟨R.nr.hf.lt hk, rfl⟩)
    cases c <;> first | exact p3.elim | (cases m; exact ⟨⟨r, trivial⟩, rfl⟩)
  · obtain ⟨p, r, z⟩ := R.tree hk rfl
    rw [if_neg (c := treeCall _) id, if_pos ⟨by rw [z]; nofun, .inr trivial⟩, R_derive_seed (b, k.1) _ _ (p ▸ tree_not_val r) (by exact trivial)]
    dsimp only; rw [p]
    unfold headN
    exact priv_two R r (c := .seed th i n) trivial fun t' u' pv z R' _ => by
      rw [W_dt]; exact C.give R' hq nk_sk.2.1 trivial nofun fun _ _ e w => by cases e; exact w.elim
theorem accT_nn {th i w} (m : List (Id × Nat)) : ∀ {Ψ : List Bytes → SB.RS K → Rat}, (∀ z r, 0 ≤ Ψ z r) → ∀ r, 0 ≤ accT th i w m Ψ r := by
  induction m with
  | nil => exact fun h => h _
  | cons e m ih => exact fun h r => E_nonneg _ fun _ => ih (fun _ _ => h ..) _
theorem tags_two {halt : NP K (BAA K × NSt K)} {th i w} (m : List (Id × Nat)) : ∀ {s t u b} {f : NSt K → List Bytes → NP K (BAA K × NSt K)}
    {Ψ : List Bytes → SB.RS K → Rat}, Rel2 g s t u o l y b k → (∀ e ∈ m, kindAt g e.2 = some .pair) → (∀ z r, 0 ≤ Ψ z r) →
    (∀ ks ap t' u' ro z, Rel2 g { s with ks := ks, apart := ap } t' u' o l y { b with ro := ro } k → Grows t t' →
      (∀ e ∈ m, isPair (s.name e.2) → t' (.row (s.name e.2) (.vtag e.1 i th w)) ≠ none) →
      W nk cm F (f { s with ks := ks, apart := ap } z) t' u' o ≤ Ψ z ({ b with ro := ro }, k.1)) →
    W nk cm F (tagsN halt th i w m s f) t u o ≤ accT th i w m Ψ (b, k.1) := by
  induction m with
  | nil => exact fun R _ _ N => N _ _ _ _ _ [] R (.rfl' _) nofun
  | cons e m ih =>
    intro s t u b f Ψ R hk h0 N
    exact at_two (Ψ := fun z ro => accT th i w m (fun r => Ψ (z.take 64 :: r)) ({ b with ro := ro }, k.1)) R
      (fun _ _ => accT_nn m (fun _ _ => h0 ..) _) (hk e List.mem_cons_self) rfl (.inl ⟨rfl, rfl⟩) fun ks ap t' u' ro z R' p r =>
      ih R' (fun v a => hk v (List.mem_cons_of_mem _ a)) (fun _ _ => h0 ..) fun ks ap t'' u'' ro z' R'' p' r' =>
        N ks ap t'' u'' ro _ R'' (p.trans p') fun v a => (List.mem_cons.1 a).elim (fun c d => p'.nn (c ▸ r (c ▸ d))) (r' v)
theorem two_vkey {th i w m} : Step2 (K := K) cd nk cm (.q (.vkey th i w m)) := fun h F G C s t u o l x b k R => by
  have hk := C.fair.1.2
  have pr : ∀ e ∈ m, l.hot e.2 = true ∨ l.shut e.2 = true → isPair (s.name e.2) := fun e a z => by
    have sh : Sh2 .pair (s.name e.2) := R.nr.hf.shape _ _ (hk e a)
    refine sh.resolve_left fun v => ?_
    unfold LSt.shut LSt.hot at z
    rw [R.nr.mk', if_pos (.inr (.inr (hk e a))), show l.n.lab = s.lab by rw [R.nr.lists]] at z
    cases r : s.name e.2 <;> rw [r] at v z <;> first | exact v | skip
    simp only [Bool.and_false, Bool.false_eq_true, or_false, Option.bind_some] at z
    obtain ⟨_, p⟩ := look_mem (Option.isSome_iff_ne_none.1 z)
    exact R.nr.labv _ p trivial
  simp only [boxN, boxL]; rw [X_q (R.hs.fair C.fair.1) nofun nofun nofun, R_vkey]
  refine tags_two m R hk (fun _ _ => X_nn C.nn ..) fun ks ap t' u' ro z R' _ r => ?_
  have R1 := R'.give (n := .val (sumOf z)) C.fair.1 rfl nk_sk.1 trivial nofun nofun
  have rd : ∀ (p : Id × Nat → Bool), (∀ e, p e = true → l.hot e.2 = true ∨ l.shut e.2 = true) → ∀ e ∈ (m.filter p).map (Await.mk th i w m),
      Read (NSt.push { s with ks := ks, apart := ap } (.val (sumOf z))) t' ((.vkey th i w m, .h s.names.length) :: base h) e := fun p hp e a => by
    obtain ⟨v, a', rfl⟩ := List.mem_map.1 a
    have a := List.mem_filter.1 a'
    unfold Read; rw [name_old (R'.nr.hf.lt (hk v a.1))]
    exact ⟨kind_mono (hk v a.1), pr v a.1 (hp v a.2), r v a.1 (pr v a.1 (hp v a.2))⟩
  dsimp only [pushN]; rw [R.nr.len]
  obtain ⟨x', R2, e⟩ := send_two (cd := cd) (nk := nk) (cm := cm) (G := G) (x := (.q (.vkey th i w m), .a (.h s.names.length)) :: x) _
    (.ret (.a (.h s.names.length), { l with cold := l.cold ++ (m.filter fun x => l.shut x.2).map (⟨th, i, w, m, ·⟩) })) R1 (rd _ fun _ => .inl)
  rw [e, X_ret, NSt.give, W_ret]
  exact C.ih _ _ _ _ _ _ _ _ _ ⟨⟨R2.tb, R2.hs, { R2.nr with }, R2.km, R2.τ,
    fun v a => (List.mem_append.1 a).elim (R2.cold v) (rd _ (fun _ => .inr) v)⟩, R2.en⟩

end E2E.AK
