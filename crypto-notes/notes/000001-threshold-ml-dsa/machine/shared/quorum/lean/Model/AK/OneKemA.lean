import Model.AK.OneExt
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
attribute [local irreducible] unifT
variable {K : Kem1} {h : HA K} {s s' : NSt K} {t : Tab (Slot K)} {u : List (Slot K)} {κ : Nat → Made K} {r : D.RS K} {o : OSt K} {nk cm : Nat}

theorem O_ek (p) (Ψ) : (ko K nk cm o (.ek p)).E Ψ = (D.wk nk o.k p).E fun y => Ψ (.ek y.2.1, { o with k := y.1 }) := by
  show (withKey K.toKem nk o.k p _).E Ψ = _; rw [D.E_withKey]; simp only [E_pure]
theorem O_dec (p c) (Ψ) : (ko K nk cm o (.dec p c)).E Ψ = (D.wk nk o.k p).E fun y =>
    Ψ (if ∃ e ∈ o.shut, e.p = p ∧ e.ct = c then .ok else .key (K.dec y.2.2 c), { o with k := y.1 }) := by
  show (withKey K.toKem nk o.k p _).E Ψ = _; rw [D.E_withKey]; simp only [E_pure]
theorem wk_grow {k : D.KS K} {p y} (hy : (D.wk nk k p).Supp y) :
    y.1.keys p = some y.2 ∧ y.1.cnt = k.cnt ∧ y.1.made = k.made ∧ ∀ q x, k.keys q = some x → y.1.keys q = some x := by
  unfold D.wk withKey at hy; split at hy
  · rename_i x hx; rw [supp_pure hy]; exact ⟨hx, rfl, rfl, fun _ _ z => z⟩
  · rename_i hx
    split at hy
    · obtain ⟨w, hw, _⟩ := hy; simp [Dist.zero] at hw
    · obtain ⟨x, _, hy⟩ := supp_bind hy
      rw [supp_pure hy]
      refine ⟨by simp [E2E.upd], rfl, rfl, fun q x' z => ?_⟩
      simp only [E2E.upd]; split
      · rename_i w; rw [w, hx] at z; cases z
      · exact z
theorem Full1.keyed (H : Full1 h s t u κ r o) {k : D.KS K} (e1 : k.made = o.k.made) (e2 : ∀ q x, o.k.keys q = some x → k.keys q = some x) :
    Full1 h s t u κ ({ r.1 with cnt := k.cnt }, D.kOf k) { o with k := k } :=
  have B := H.ledger
  { H with
    core := { H.core with }
    ledger := { B with
      made := fun p ct m y => let ⟨a, b, c, ⟨x, d, d'⟩, e⟩ := B.made p ct m y; ⟨a, b, c, ⟨x, e2 _ _ d, d'⟩, e⟩
      encs := fun n tk i j x y => let ⟨m, z, a, b, c, d⟩ := B.encs n tk i j x y; ⟨m, z, a, b, e2 _ _ c, d⟩
      made0 := e1.trans B.made0 }
    cnt := rfl, kem := rfl }
theorem key_step (H : Full1 h s t u κ r o) (p) {A B : D.KS K × (K.EK × K.DK) → Rat} (N : ∀ y : D.KS K × (K.EK × K.DK),
    Full1 h s t u κ (r.1, D.kOf y.1) { o with k := y.1 } → y.1.keys p = some y.2 → A (D.kOf y.1, y.2) ≤ B y) :
    (D.wk nk r.2 p).E A ≤ (D.wk nk o.k p).E B := by
  rw [H.kem, D.wk_kOf]
  refine E_mono_supp fun y hy => ?_
  obtain ⟨a, b, c, d⟩ := wk_grow hy
  have := H.keyed c d
  rw [b, ← H.cnt] at this
  exact N y this a
theorem step1_ek (p) : Step1 K (.q (.ek p)) := fun cd nk cm h Φ F s t u κ r o C H => by
  rw [RA_q]; simp only [box, boxN]; rw [D.V_ask, D.K_ek, V_kask, O_ek]
  exact key_step H p fun y H' _ => by
    simp only [D.V_ret]; exact C.ih _ _ _ _ _ _ _ (H'.same rfl fun _ _ z => nomatch z)
/-- New ciphertexts are not among those that were decapsulated or planted. -/
structure More1 (s s' : NSt K) : Prop where
  made : ∀ e ∈ s.made, e ∈ s'.made
  decd : ∀ e ∈ s.decd, e ∈ s'.decd
  new : ∀ e ∈ s'.made, e ∈ s.made ∨ e.2.1 ∉ s.decd
theorem At.more {g v j cx ct} (A : At g s v j cx ct) (M : More1 s s') : At g s' v j cx ct :=
  let ⟨tk, p, q, z⟩ := A
  ⟨tk, p, q, z.imp (fun ⟨m, a, b⟩ => ⟨m, a, M.made _ b⟩) fun ⟨a, b, c⟩ => ⟨a, M.decd _ b, fun m y => (M.new _ y).elim (c m) fun w => w b⟩⟩
theorem Holds.more {b p c} (A : Holds s b p c) (M : More1 s s') (e : s'.names = s.names) : Holds s' b p c := by
  unfold Holds NSt.name at *; rw [e]
  exact ⟨A.1, A.2.imp (fun ⟨m, a, b⟩ => ⟨m, a, M.made _ b⟩) fun ⟨a, b, c⟩ => ⟨a, M.decd _ b, fun m y => (M.new _ y).elim (c m) fun w => w b⟩⟩
theorem Full1.decd (H : Full1 h s t u κ r o) (c : K.CT) : Full1 h { s with decd := c :: s.decd } t u κ r o :=
  have B := H.ledger; have W := H.drawn
  have M : More1 s { s with decd := c :: s.decd } := ⟨fun _ y => y, fun _ => List.mem_cons_of_mem _, fun _ => .inl⟩
  { H with
    core := { H.core with }
    ledger := { B with
      henc := fun sv tk i j p c a y => (B.henc sv tk i j p c a y).imp id (·.more M rfl)
      hto := fun sv tk i j p c a y => (B.hto sv tk i j p c a y).more M rfl, hdec := fun p c a y => (B.hdec p c a y).more M rfl
      hot := fun n y => (B.hot n y).trans (hot_eq (s := s) (s' := { s with decd := c :: s.decd }) rfl rfl n).symm
      pairs := fun a b i j cx lo hi y => let ⟨p, q, w, z⟩ := B.pairs a b i j cx lo hi y; ⟨p, q.more M, w.more M, z⟩ }
    drawn := { W with
      wf := ⟨W.wf.half, W.wf.back⟩, src := ⟨W.src.pub, fun a i j cx lo hi y => (W.src.rows a i j cx lo hi y).more M, W.src.uniq⟩
      cold := fun n y j z w => W.cold n y j z ((cold_eq (s := s) (s' := { s with decd := c :: s.decd }) rfl rfl j).1 w) } }
theorem holds_new {n p c} (y : (∃ m, n = .base m ∧ (p, c, m) ∈ s.made) ∨ ((∃ v, n = .val v) ∧ c ∈ s.decd ∧ ∀ m, (p, c, m) ∉ s.made)) :
    Holds (s.push n) s.names.length p c := ⟨by rw [len_push]; omega, by rw [nm_new]; exact y⟩
/-- The push of a KEM key for the party p and the ciphertext c. -/
theorem pushed_key {q a n p c} (hk : q.hk = some .out ∨ q.hk = some .inn)
    (y : (∃ m, n = .base m ∧ (p, c, m) ∈ s.made) ∨ ((∃ v, n = .val v) ∧ c ∈ s.decd ∧ ∀ m, (p, c, m) ∉ s.made))
    (h1 : ∀ sv tk i j p' c' b, q = .enc sv tk i j p' → a = .ct c' b → p' = partyAt tk.1 j ∧ p' = p ∧ c' = c ∧ b = s.names.length)
    (h2 : ∀ sv tk i j e c' b, q = .encTo sv tk i j e → a = .ct c' b → partyAt tk.1 j = p ∧ c' = c ∧ b = s.names.length)
    (h3 : ∀ p' c' b, q = .dec p' c' → a = .h b → p' = p ∧ c' = c ∧ b = s.names.length) : Pushed h s t u q a n := by
  have z := holds_new y
  refine ⟨fun kd w => ?_, y.elim (fun ⟨m, a, b⟩ => .inr (.inl ⟨m, p, c, a, b⟩)) fun ⟨⟨v, a⟩, _⟩ => .inl (a ▸ trivial), fun w => ?_,
    fun sv tk i j p' c' b e e' => ?_, fun sv tk i j p' c' b e e' => ?_, fun p' c' b e e' => ?_, fun w => ?_⟩
  · rcases hk with e | e <;> rw [e] at w <;> cases w <;> rcases y with ⟨m, rfl, _⟩ | ⟨⟨v, rfl⟩, _⟩ <;> simp [ShN, D.treeK, isVal, isBase]
  · rcases y with ⟨m, rfl, _⟩ | ⟨⟨v, rfl⟩, _⟩ <;> exact w.elim
  · obtain ⟨a, rfl, rfl, rfl⟩ := h1 _ _ _ _ _ _ _ e e'; exact ⟨a, z⟩
  · obtain ⟨rfl, rfl, rfl⟩ := h2 _ _ _ _ _ _ _ e e'; exact z
  · obtain ⟨rfl, rfl, rfl⟩ := h3 _ _ _ e e'; exact z
  · rcases y with ⟨m, rfl, _⟩ | ⟨⟨v, rfl⟩, _⟩ <;> exact absurd rfl w
theorem step1_dec (p ct) : Step1 K (.q (.dec p ct)) := fun cd nk cm h Φ F s t u κ r o C H => by
  rw [RA_q]; simp only [box, boxN]; rw [D.V_ask, D.K_dec _ (by rw [H.kem]; exact H.ledger.made0), V_kask, O_dec]
  refine key_step H p fun y H' ky => ?_
  have H2 := H'.decd ct
  simp only [BSt.give, D.V_ret, H.len]
  cases g : s.made.find? fun e => e.1 = p ∧ e.2.1 = ct with
  | some e =>
    have a := List.find?_some g; have a := of_decide_eq_true a; have b := List.mem_of_find?_eq_some g
    obtain ⟨p', c', m⟩ := e; obtain ⟨rfl, rfl⟩ := a
    obtain ⟨_, _, _, ⟨x, k1, k2, _⟩, _⟩ := H'.ledger.made _ _ _ b
    obtain rfl : y.2 = x := Option.some.inj (ky.symm.trans k1)
    exact C.ih _ _ _ _ _ _ _ (H2.push rfl rfl (pushed_key (q := .dec _ _) (.inr rfl) (.inl ⟨m, rfl, b⟩)
      (fun _ _ _ _ _ _ _ e => by cases e) (fun _ _ _ _ _ _ _ e => by cases e)
      fun _ _ _ e e' => by cases e; cases e'; exact ⟨rfl, rfl, rfl⟩) (H2.core.pushOld fun z => absurd rfl z) (congrArg bytesOf k2))
  | none =>
    have a : ∀ m, (p, ct, m) ∉ s.made := fun m z => List.find?_eq_none.1 g _ z (decide_eq_true ⟨rfl, rfl⟩)
    rw [if_neg fun ⟨e, b, c, d⟩ => let ⟨m, z, _⟩ := H.ledger.shut e b; a m (by rwa [c, d] at z)]
    exact C.ih _ _ _ _ _ _ _ (H2.push rfl rfl (pushed_key (q := .dec _ _) (.inr rfl) (.inr ⟨⟨_, rfl⟩, List.mem_cons_self, a⟩)
      (fun _ _ _ _ _ _ _ e => by cases e) (fun _ _ _ _ _ _ _ e => by cases e)
      fun _ _ _ e e' => by cases e; cases e'; exact ⟨rfl, rfl, rfl⟩) (H2.core.pushOld fun z => absurd rfl z) rfl)
theorem Ledger.same_chain (B : Ledger h s κ o) {a b} (ha : a < s.names.length) (hb : b < s.names.length) (ht : isTree (s.name b))
    (e : s.name a = s.name b) : RO.chain (makers (base h)) 4 a = RO.chain (makers (base h)) 4 b := by
  rw [B.chain 4 a ha (e ▸ ht), B.chain 4 b hb ht, e]
theorem to_full {cd sv tk i j e t' u' ro' o'} (H : Full1 h s t u κ r o) (hf : FairA cd h (.q (.encTo sv tk i j e))) (l : sv < s.names.length)
    (C' : Core s' t' u' κ ro' o') (E : Ext (fun n c => n = s.name sv ∧ c = .coins tk i j e) s t u r.1.ro o s' t' u' ro' o') (c : K.CT) (v : Bytes) :
    s'.names = s.names ∧ Full1 ((.q (.encTo sv tk i j e), .a (.ct c s.names.length)) :: h) (NSt.push { s' with decd := c :: s'.decd } (.val v))
      t' u' κ ({ r.1 with ro := ro', vals := r.1.vals ++ [v] }, r.2) o' := by
  have e1 := E.st
  generalize s'.ks = ks at e1; generalize s'.apart = ap at e1; subst e1
  have H2 := H.decd c
  have H3 := H2.push (x := (.q (.encTo sv tk i j e), .a (.ct c s.names.length))) rfl rfl
    (pushed_key (q := .encTo sv tk i j e) (n := .val v) (p := partyAt tk.1 j) (.inl rfl) (.inr ⟨⟨_, rfl⟩, List.mem_cons_self, fun m z =>
      let ⟨_, _, _, _, _, _, _, _, _, _, w⟩ := H.ledger.made _ _ _ z; hf.2.1 _ _ _ _ _ _ w rfl⟩) (fun _ _ _ _ _ _ _ e => by cases e)
      (fun _ _ _ _ _ _ _ e e' => by cases e; cases e'; exact ⟨rfl, rfl, rfl⟩) fun _ _ _ e => by cases e) (H2.core.pushOld fun z => absurd rfl z) (v := v) rfl
  refine ⟨rfl, H3.ext' (X := fun n c => n = s.name sv ∧ c = .coins tk i j e)
    (Core.pushOld (s := { s with ks := ks, apart := ap, decd := c :: s.decd }) { C' with } fun z => absurd rfl z)
    ⟨rfl, E.ks, E.tab, fun j => (E.new j).imp id (·.imp id fun ⟨n, d, a, b⟩ => ⟨n, d, Nm.push (s := { s with decd := c :: s.decd }) a, b⟩),
      E.sec, E.ro, E.kem⟩ fun n d y => ⟨by rw [y.2]; exact id, fun _ _ _ _ z => ?_⟩⟩
  rw [y.2] at z; cases z
  exact ⟨sv, _, by rw [len_push]; exact Nat.lt_succ_of_lt l, (nm_push (s := { s with decd := c :: s.decd }) l).trans y.1.symm, List.mem_cons_self⟩
theorem step1_encTo (sv tk i j e) : Step1 K (.q (.encTo sv tk i j e)) := fun cd nk cm h Φ F s t u κ r o C H => by
  obtain ⟨l, tr, nc, nm, _, _⟩ := H.ledger.unlabelled C.fair (i := sv) rfl C.fair.1.1 rfl
  have g : look s.cn (s.name sv, .coins tk i j e) = none := Classical.byContradiction fun z => by
    obtain ⟨m, z⟩ := Option.ne_none_iff_exists'.1 z
    obtain ⟨_, _, _, _, sv', p, a, b1, _, b3, b4, _, b6⟩ := H.ledger.cn _ _ _ z
    cases b1
    exact C.fair.1.2.2 sv' p a b6 (H.ledger.same_chain b3 l tr b4)
  rw [RA_q]; simp only [box, boxN, encOn]; rw [V_roL, H.val]; simp only [D.V_ret, H.len]
  refine row_sim (n := s.name sv) (c := .coins tk i j e) (X := fun n c => n = s.name sv ∧ c = .coins tk i j e)
    (f := fun s z => .ret (BAA.a (.ct (K.encI e (coinsOf z)).1 s.names.length),
      NSt.push { s with decd := (K.encI e (coinsOf z)).1 :: s.decd } (.val (bytesOf (K.encI e (coinsOf z)).2)))) H.core nm nc (fun z => z)
    (fun z => z.elim id id) g ⟨rfl, rfl⟩ fun s' t' u' ro' o' x C' E _ => ?_
  obtain ⟨a, b⟩ := to_full H C.fair l C' E (K.encI e (coinsOf x)).1 (bytesOf (K.encI e (coinsOf x)).2)
  rw [V_ret, show s'.names.length = s.names.length by rw [a]]
  exact C.ih _ _ _ _ _ _ _ b

end E2E.AK
