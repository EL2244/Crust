import Model.SB.DJ1
namespace E2E.SB.J
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB E2E.SB.D
attribute [local irreducible] unifT V
variable {K : Kem1} {σ : Type} {st : Step σ (KemQ K.toKem) (KemA K.toKem)}

structure Ctx (cd : Codec) (d : Bool) (n : Nat) (h : BH K) (s r : ISt K) (c : Nat) (q : BQ K) (ΨI ΨJ : (BA K × ISt K) × σ → Rat) (B : Rat) :
    Prop where
  rel : R0 s r c
  hf : HF Sh h s.names
  fair : Fair cd h q
  hc : d = false → c + q.isCall ≤ n
  hB : 0 ≤ B
  h0 : ∀ y, 0 ≤ ΨJ y
  h1 : ∀ y, ΨJ y ≤ 1
  ih : ∀ a s' r' k', R0 s' r' (c + q.isCall) → HF Sh ((q, a) :: h) s'.names → Le d (ΨI ((a, s'), k')) (ΨJ ((a, r'), k')) B
variable {cd : Codec} {d : Bool} {n : Nat} {h : BH K} {s r : ISt K} {c : Nat} {q : BQ K} {ΨI ΨJ : (BA K × ISt K) × σ → Rat} {B : Rat}
theorem Ctx.sh (C : Ctx cd d n h s r c q ΨI ΨJ B) {a : Nat} {kd : HK} (hk : kindAt h a = some kd) : Sh kd (s.name a) := C.hf.shape a kd hk
theorem Ctx.v (C : Ctx cd d n h s r c q ΨI ΨJ B) {a : Nat} {kd : HK} (hk : kindAt h a = some kd) (h1 : treeK kd = false) (h2 : kd ≠ .sk) :
    ∃ v, s.name a = .val v := by
  have := C.sh hk
  simp only [Sh, h1, h2, Bool.false_eq_true, if_false] at this
  cases e : s.name a <;> rw [e] at this <;> first | exact ⟨_, rfl⟩ | exact this.elim
theorem Ctx.t (C : Ctx cd d n h s r c q ΨI ΨJ B) {a : Nat} {kd : HK} (hk : kindAt h a = some kd) (h1 : treeK kd = true) :
    isTree (s.name a) := by
  have := C.sh hk; simpa only [Sh, h1, if_true] using this
theorem Ctx.ret (C : Ctx cd d n h s r c q ΨI ΨJ B) {s' r' : ISt K} {c' : Nat} (H : R0 s' r' c') (hc : c' ≤ c + q.isCall)
    (hn : s'.names = s.names) (a : BA K) (ha : isH a = false) (k : σ) :
    Le d (V st (.ret (a, s')) k ΨI) (V st (.ret (a, r')) k ΨJ) B := by
  rw [V_ret, V_ret]; exact C.ih a s' r' k (H.up hc) (hn ▸ C.hf.same ha)
theorem Ctx.give (C : Ctx cd d n h s r c q ΨI ΨJ B) {s' r' : ISt K} {c' : Nat} (H : R0 s' r' c') (hc : c' ≤ c + q.isCall)
    (hn : s'.names = s.names) {m : KN K} (hv : VkOk s' m) (hs : ∀ kd, q.hk = some kd → Sh kd m) (k : σ) :
    Le d (V st (s'.give m) k ΨI) (V st (r'.give (cl s' m)) k ΨJ) B := by
  unfold ISt.give; rw [V_ret, V_ret, H.len]
  exact C.ih _ _ _ k ((H.push hv).up hc) (by show HF Sh _ (s'.names ++ [m]); rw [hn]; exact C.hf.one rfl hs)
theorem Ctx.again (C : Ctx cd d n h s r c q ΨI ΨJ B) {s' r' : ISt K} (H : R0 s' r' c) (hn : s'.names = s.names) {x : K.CT × KN K}
    (hv : isV x.2) (hs : q.hk = some .out) (k : σ) : Le d (V st (s'.again x) k ΨI) (V st (r'.again x) k ΨJ) B := by
  obtain ⟨ct, m⟩ := x
  cases m <;> first | exact hv.elim | skip
  unfold ISt.again; rw [V_ret, V_ret, H.len]
  exact C.ih _ _ _ k ((H.push (n := .val _) trivial).up (Nat.le_add_right _ _)) (by
    show HF Sh _ (s'.names ++ [_]); rw [hn]; exact C.hf.one rfl fun kd e => by rw [hs] at e; cases e; trivial)
theorem zip_comps (tg : List Bytes) : ((tg.map fun a => ((0 : Id), (KN.val a : KN K))).map (·.1)).zip
    ((tg.map fun a => ((0 : Id), (KN.val a : KN K))).map (·.2)) = tg.map fun a => (0, .val a) := by
  induction tg with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.zip_cons_cons, ih]
theorem map_cl {s' : ISt K} {l : List (KN K)} (h : ∀ m ∈ l, look s'.opened m = look s.opened m) : l.map (cl s') = l.map (cl s) :=
  List.map_congr_left fun m hm => by
    have := h m hm
    cases m <;> first | rfl | (simp only [cl]; rw [this])
theorem exposeAll_val {α : Type} (l : List Bytes) (s : ISt K) (f : ISt K → KP K α) : ISt.exposeAll (l.map .val) s f = f s := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ISt.exposeAll, ISt.expose, ISt.bytes, Option.isSome_some, if_true, ih]
theorem vals_val (l : List Bytes) (s : ISt K) : s.vals (l.map .val) = l := by
  unfold ISt.vals; rw [List.map_map]; exact List.map_id' _
theorem one_mul' (x : Rat) : ((1 : Nat) : Rat) * x = x := by simp
theorem two_mul' (x : Rat) : ((2 : Nat) : Rat) * x = x + x := by simp only [Rat.natCast_ofNat]; grind

set_option maxHeartbeats 800000 in
theorem step_le (C : Ctx cd d n h s r c q ΨI ΨJ B) (k : σ) :
    Le d (V st (boxI cd false s q) k ΨI) (V st (boxJ cd r q) k ΨJ) (B + q.isCall * (n * ww)) := by
  have H := C.rel; have hB := C.hB
  have z := cast_nn n ww_nn; have z' := cast_nn q.isCall z
  have wk : ∀ {x y}, Le d x y B → Le d x y (B + q.isCall * (n * ww)) := fun h => h.weak (by grind)
  have hc0 : d = false → c ≤ n := fun e => by have := C.hc e; omega
  cases q with
  | hash x =>
    simp only [boxJ, boxI, V_coin, H.τ]
    exact wk (Le.E _ hB fun y _ => C.ret (s' := { s with τ := y.2 }) (r' := { r with τ := y.2 })
      ⟨rfl, H.ro, H.priv, H.encs, H.made, H.decd, H.names, H.vk, H.op, H.ev, H.seen⟩ (Nat.le_add_right _ _) rfl _ rfl k)
  | ro x =>
    simp only [boxJ, boxI, BQ.isCall, one_mul']
    exact call_le H hc0 hB C.h0 C.h1 _ _ _ fun t sn b _ H' => C.ret H' (Nat.le_refl _) rfl _ rfl k
  | ek p =>
    simp only [boxJ, boxI, V_ask]
    refine wk (Le.E _ hB fun y _ => ?_)
    cases y.1 <;> simp only [V_fail] <;> first | exact Le.zero hB | exact C.ret H (Nat.le_add_right _ _) rfl _ rfl _
  | mention y =>
    simp only [boxJ, boxI]
    exact wk (C.ret (s' := { s with seen := y :: s.seen })
      ⟨H.τ, H.ro, H.priv, H.encs, H.made, H.decd, H.names, H.vk, H.op, H.ev, Nat.succ_le_succ H.seen⟩ (Nat.le_refl _) rfl _ rfl k)
  | hedge p =>
    simp only [boxJ, boxI]
    exact wk (C.give H (Nat.le_add_right _ _) rfl (m := .hedge p) trivial (fun kd e => by cases e; trivial) k)
  | derive a x =>
    obtain ⟨y, o, f1, f2⟩ := C.fair
    have hk : ∀ kd, (BQ.derive a x).hk = some kd → kd = o := fun kd e => by
      simp only [BQ.hk, f1, Option.map_some, Option.some.injEq] at e; exact e.symm
    rcases makes_kind f1 with ⟨rfl, ho⟩ | ⟨t1, t2, t3⟩ | ⟨rfl, rfl, th, i, m, rfl⟩
    · obtain ⟨v, hv⟩ := C.v f2 rfl (by decide)
      simp only [boxJ, boxI, hv, (H.val hv).1, BQ.isCall, one_mul']
      exact call_le H hc0 hB C.h0 C.h1 _ _ _ fun t sn b _ H' =>
        C.give H' (Nat.le_refl _) rfl (m := .val _) trivial (fun kd e => by rw [hk kd e]; rcases ho with rfl | rfl <;> trivial) k
    · have ht := C.t f2 t1
      have e1 : boxI cd false s (.derive a x) = s.give (.der (s.name a) x) := by
        simp only [boxI]; cases e : s.name a <;> rw [e] at ht <;> cases x <;> first | rfl | exact ht.elim | exact t3.elim
      have e2 : boxJ cd r (.derive a x) = r.give (.der (s.name a) x) := by
        simp only [boxJ, H.name a, cl_tree ht]; cases e : s.name a <;> rw [e] at ht <;> cases x <;> first | rfl | exact ht.elim | exact t3.elim
      rw [e1, e2]
      exact wk (C.give H (Nat.le_add_right _ _) rfl (m := .der _ x) trivial (fun kd e => by
        rw [hk kd e]; simp only [Sh, t2, if_true]; exact ⟨ht, t3⟩) k)
    · have ht := C.t f2 rfl
      have e1 : boxI cd false s (.derive a (.seed th i m)) = .coin (lazy (univ Big) s.priv (s.name a, .seed th i m)) fun y =>
          ISt.give { s with priv := y.2 } (.val (y.1.take 64)) := by
        simp only [boxI]; cases e : s.name a <;> rw [e] at ht <;> first | rfl | exact ht.elim
      have e2 : boxJ cd r (.derive a (.seed th i m)) = .coin (lazy (univ Big) s.priv (s.name a, .seed th i m)) fun y =>
          ISt.give { r with priv := y.2 } (.val (y.1.take 64)) := by
        simp only [boxJ, H.name a, cl_tree ht, ISt.under, H.priv]; cases e : s.name a <;> rw [e] at ht <;> first | rfl | exact ht.elim
      rw [e1, e2, V_coin, V_coin]
      exact wk (Le.E _ hB fun y _ => C.give (s' := { s with priv := y.2 }) (r' := { r with priv := y.2 })
        ⟨H.τ, H.ro, rfl, H.encs, H.made, H.decd, H.names, H.vk, H.op, H.ev, H.seen⟩ (Nat.le_add_right _ _) rfl (m := .val _) trivial
        (fun kd e => by rw [hk kd e]; trivial) k)
  | enc cv tk i j p =>
    have ht := C.t C.fair.1 rfl
    simp only [boxJ, boxI, H.name cv, cl_tree ht, H.encs, H.made, H.decd]
    cases e : look s.encs ((s.name cv, tk), i, j, .inl p) with
    | some x => exact wk (C.again H rfl (H.ev _ _ e) rfl k)
    | none =>
      simp only [V_ask]
      refine wk (Le.E _ hB fun y _ => ?_)
      cases y.1 <;> simp only [V_fail] <;> first | exact Le.zero hB | skip
      split
      · rw [V_fail, V_fail]; exact Le.zero hB
      · simp only [Bool.false_eq_true, if_false]
        refine C.again (x := (_, .val _)) ?_ (by rfl) trivial rfl _
        refine ⟨H.τ, H.ro, H.priv, rfl, rfl, rfl, H.names, H.vk, H.op, fun y x hx => ?_, H.seen⟩
        rw [look_cons] at hx; split at hx
        · cases hx; trivial
        · exact H.ev _ _ hx
  | encTo cv tk i j e0 =>
    have ht := C.t C.fair.1 rfl
    simp only [boxJ, boxI, H.name cv, cl_tree ht, H.encs]
    cases e : look s.encs ((s.name cv, tk), i, j, .inr e0) with
    | some x => exact wk (C.again H rfl (H.ev _ _ e) rfl k)
    | none =>
      simp only [V_coin]
      refine wk (Le.E _ hB fun y _ => ?_)
      refine C.again (x := (_, .val _)) ?_ (by rfl) trivial rfl _
      refine ⟨H.τ, H.ro, H.priv, rfl, H.made, H.decd, H.names, H.vk, H.op, fun y x hx => ?_, H.seen⟩
      rw [look_cons] at hx; split at hx
      · cases hx; trivial
      · exact H.ev _ _ hx
  | dec p ct =>
    have nf : ∀ l : List (Party × K.CT × KN K), (l.find? fun e => decide (false = true ∧ e.1 = p ∧ e.2.1 = ct)) = none :=
      fun l => List.find?_eq_none.2 fun x _ => by simp
    simp only [boxJ, boxI, V_ask, nf, H.decd]
    refine wk (Le.E _ hB fun y _ => ?_)
    cases y.1 <;> simp only [V_fail] <;> first | exact Le.zero hB | skip
    exact C.give (s' := { s with decd := ct :: s.decd }) (r' := { r with decd := ct :: s.decd })
      ⟨H.τ, H.ro, H.priv, H.encs, H.made, rfl, H.names, H.vk, H.op, H.ev, H.seen⟩ (Nat.le_add_right _ _) rfl (m := .val _) trivial
      (fun kd e => by cases e; trivial) _
  | pair a b i j cx lo hi =>
    obtain ⟨_, fa, fb, _⟩ := C.fair
    obtain ⟨u, hu⟩ := C.v fa rfl (by decide); obtain ⟨v, hv⟩ := C.v fb rfl (by decide)
    simp only [boxJ, boxI, hu, ISt.half, (H.val hu).2, BQ.isCall, two_mul']
    rw [← Rat.add_assoc]
    refine call_le H hc0 (by grind) C.h0 C.h1 _ _ _ fun t sn x _ H' => ?_
    have hv' : ISt.name { s with ro := t, seen := sn } b = .val v := hv
    simp only [hv', (H'.val hv').2]
    exact call_le H' (fun e => by have := C.hc e; simp only [BQ.isCall] at this; omega) hB C.h0 C.h1 _ _ _ fun t' sn' y _ H'' =>
      C.give H'' (Nat.le_refl _) rfl (m := .val _) trivial (fun kd e => by cases e; trivial) k
  | eval a x =>
    obtain ⟨f1, f2⟩ := C.fair
    obtain ⟨kd, hkd⟩ := Option.ne_none_iff_exists'.1 f2
    rw [hkd] at f1
    simp only [BQ.isCall, one_mul']
    by_cases t1 : treeK kd = true
    · have ht := C.t f1 t1
      obtain ⟨e1, l1, rfl⟩ : ∃ e1 l1, x = .nonce e1 l1 := by
        cases x <;> simp only [KCall.kind, Option.some.injEq, reduceCtorEq] at hkd <;> subst hkd <;>
          first | exact absurd t1 (by decide) | exact ⟨_, _, rfl⟩
      have e2 : boxJ cd r (.eval a (.nonce e1 l1)) =
          .coin (lazy (univ Big) s.priv (s.name a, .nonce e1 l1)) fun y => .ret (.big y.1, { r with priv := y.2 }) := by
        simp only [boxJ, H.name a, cl_tree ht, ISt.under, H.priv]; cases e : s.name a <;> rw [e] at ht <;> first | rfl | exact ht.elim
      have e3 : boxI cd false s (.eval a (.nonce e1 l1)) = match look s.priv (s.name a, .nonce e1 l1) with
          | some x => .ret (.big x, s)
          | none => .coin (unifT Big) fun x => if x.y ∈ s.seen then Prog.fail else
              .ret (.big x, { s with priv := ((s.name a, .nonce e1 l1), x) :: s.priv, seen := x.y :: s.seen }) := by
        simp only [boxI]; cases e : s.name a <;> rw [e] at ht <;> first | rfl | exact ht.elim
      rw [e2, e3, V_coin]
      cases e : look s.priv (s.name a, .nonce e1 l1) with
      | some y =>
        rw [E_lazy_some e]
        exact (C.ret (s' := s) (r' := { r with priv := s.priv })
          ⟨H.τ, H.ro, rfl, H.encs, H.made, H.decd, H.names, H.vk, H.op, H.ev, H.seen⟩ (Nat.le_add_right _ _) rfl _ rfl k).weak (by grind)
      | none =>
        rw [E_lazy_none e, ← unifT_big]
        simp only [V_coin]
        rw [E_congr (unifT Big) (g := fun y => if y.y ∈ s.seen then 0 else V st (.ret (.big y,
          { s with priv := ((s.name a, .nonce e1 l1), y) :: s.priv, seen := y.y :: s.seen })) k ΨI) fun y => by
            by_cases c : y.y ∈ s.seen
            · simp only [c, if_true, V_fail]
            · simp only [c, if_false]]
        exact Le.abort _ _ hB (fun _ => V_nn _ _ C.h0) (fun _ => V_le _ _ C.h1) (fun e => seen_le _ (Nat.le_trans H.seen (hc0 e)))
          fun y _ => C.ret (s' := { s with priv := ((s.name a, .nonce e1 l1), y) :: s.priv, seen := y.y :: s.seen })
            (r' := { r with priv := ((s.name a, .nonce e1 l1), y) :: s.priv })
            ⟨H.τ, H.ro, rfl, H.encs, H.made, H.decd, H.names, H.vk, H.op, H.ev, Nat.succ_le_succ H.seen⟩ (Nat.le_refl _) rfl _ rfl k
    · obtain ⟨v, hv⟩ := C.v f1 (by simpa using t1) (by rintro rfl; cases x <;> cases hkd)
      simp only [boxJ, boxI, hv, (H.val hv).1]
      exact call_le H hc0 hB C.h0 C.h1 _ _ _ fun t sn b _ H' => C.ret H' (Nat.le_refl _) rfl _ rfl k
  | check a x m tag =>
    obtain ⟨v, hv⟩ : ∃ v, s.name a = .val v := by
      have f := C.fair
      cases x <;> simp only [Fair] at f <;> first | exact f.elim | exact C.v f.1 rfl (by decide)
    simp only [boxJ, boxI, hv, (H.val hv).2, BQ.isCall, one_mul']
    exact call_le H hc0 hB C.h0 C.h1 _ _ _ fun t sn b _ H' => C.ret H' (Nat.le_refl _) rfl _ rfl k
  | vkey th i w l =>
    simp only [boxJ, boxI]
    have hc := C.hc
    simp only [BQ.isCall] at hc ⊢
    refine (comps_le (n := n) (B := B) th i w s.name C.h0 C.h1 hB l H (fun e => by have := hc e; omega)
      (fun x hx => by obtain ⟨v, hv⟩ := C.v (C.fair.2 x hx) rfl (by decide); rw [hv, (H.val hv).2]) _ _ fun t sn tg H' => ?_).weak
      (by rw [Rat.natCast_add]; simp only [Rat.natCast_ofNat]; grind)
    have e1 : ∀ s' : ISt K, (tg.map fun a => ((0 : Id), (KN.val a : KN K))).map (s'.tagOf th i w) = tg := fun s' => by
      rw [List.map_map]; exact List.map_id' _
    have e2 : (tg.map fun a => ((0 : Id), (KN.val a : KN K))).map tagV = tg := by rw [List.map_map]; exact List.map_id' _
    generalize hN : (KN.vk th i w ((tg.map fun a => ((0 : Id), (KN.val a : KN K))).map (·.1))
      ((tg.map fun a => ((0 : Id), (KN.val a : KN K))).map (·.2)) : KN K) = N
    have hK : isK N := hN ▸ trivial
    by_cases hm : N ∈ s.names
    · have a2 := H'.vk N hm
      rw [if_neg fun x => x.2.1 hm, if_pos (.inl hm)]
      have := C.give (st := st) H' (by simp only [BQ.isCall]; omega) rfl a2 (fun kd e => by cases e; exact hK) k
      subst hN
      have a3 : look s.opened _ = _ := a2
      rw [zip_comps, e2] at a3
      simp only [cl, a3, Option.getD_some] at this
      exact this
    · have hb : look s.opened N = none := Classical.byContradiction fun x => hm (H.op N x).1
      rw [if_pos ⟨by subst hN; exact hb, hm, fun x hx => by obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx; exact .inl ⟨a, rfl⟩⟩, e1]
      have old : ∀ m ∈ s.names, look ((N, sumOf tg) :: s.opened) m = look s.opened m := fun m hm' => by
        rw [look_cons, if_neg fun e : N = m => hm (e ▸ hm')]
      have R : R0 { s with ro := t, seen := sn, opened := (N, sumOf tg) :: s.opened, names := s.names ++ [N] }
          { r with ro := t, names := r.names ++ [.val (sumOf tg)] } (c + (l.length + 1)) := by
        refine ⟨H.τ, rfl, H.priv, H.encs, H.made, H.decd, ?_, fun m hm' => ?_, fun m hm' => ?_, H.ev, Nat.le_trans H'.seen (by omega)⟩
        · show r.names ++ _ = List.map _ (s.names ++ [N])
          rw [List.map_append, map_cl (s := s) old, H.names]
          subst hN; simp only [List.map_cons, List.map_nil, cl, look_cons, if_true, Option.getD_some]
        · rcases List.mem_append.1 hm' with x | x
          · have a1 := H.vk m x; have a2 := old m x
            cases m <;> first | trivial | exact a2.trans a1
          · rw [List.mem_singleton.1 x]; subst hN
            show look (_ :: _) _ = _
            rw [look_cons, if_pos rfl, zip_comps, e2]
        · by_cases e : N = m
          · exact e ▸ ⟨List.mem_append_right _ List.mem_cons_self, hK⟩
          · have : look ((N, sumOf tg) :: s.opened) m ≠ none := hm'
            rw [look_cons, if_neg e] at this
            exact ⟨List.mem_append_left _ (H.op m this).1, (H.op m this).2⟩
      unfold ISt.give; rw [V_ret, V_ret]
      have hl : r.names.length = s.names.length := H.len
      show Le d (ΨI ((.h s.names.length, _), k)) (ΨJ ((.h r.names.length, _), k)) B
      rw [hl]
      exact C.ih _ _ _ k R (C.hf.one rfl fun kd e => by cases e; exact hK)
  | «seal» a th i w m hs =>
    obtain ⟨⟨l, f⟩, fh, _⟩ := C.fair
    have f1 : kindAt h a = some .sk := by unfold kindAt; rw [f]; rfl
    have hb : s.bytes (s.name a) = some (jval r a) := H.sk (C.hf.lt f1) (C.sh f1)
    have hv : ∀ x ∈ hs, s.name x = .val (jval r x) := fun x hx => by
      obtain ⟨v, e⟩ : ∃ v, s.name x = .val v := (fh x hx).elim (fun z => C.v z rfl (by decide)) fun z => C.v z rfl (by decide)
      rw [e, (H.val e).2]
    have e1 : hs.map s.name = (hs.map (jval r)).map .val := by rw [List.map_map]; exact List.map_congr_left hv
    simp only [boxJ, boxI, hb, e1, exposeAll_val, vals_val]
    refine (call_le H hc0 hB C.h0 C.h1 _ _ _ fun t sn x _ H' => ?_).weak ?_
    · exact C.ret H' (by simp only [BQ.isCall]; omega) rfl _ rfl k
    · have := cast_nn (hs.length + 1) z
      simp only [BQ.isCall]; rw [show hs.length + 2 = hs.length + 1 + 1 from rfl, Rat.natCast_add (hs.length + 1), Rat.add_mul, one_mul']; grind
  | sum a b =>
    have hb : s.bytes (s.name a) = some (jval r a) := H.sk (C.hf.lt C.fair) (C.sh C.fair)
    simp only [boxJ, boxI, hb]
    exact wk (C.ret H (Nat.le_add_right _ _) rfl _ rfl k)
  | tell a =>
    obtain ⟨v, hv⟩ := C.v (a := a) (kd := .pair) C.fair rfl (by decide)
    simp only [boxJ, boxI, hv, (H.val hv).2]
    exact wk (C.ret H (Nat.le_add_right _ _) rfl _ rfl k)

noncomputable def VF {τ : Type} (cd : Codec) (bx : τ → BQ K → KP K (BA K × τ)) (st : Step σ (KemQ K.toKem) (KemA K.toKem))
    (T : BP K Bool) (h : BH K) (s : τ) (k : σ) : Rat :=
  (T.run (fair cd ⟨τ × σ, .zero, Prog.wrap bx st⟩).step (h, (s, k))).E fun y => ind y.1
section vf
variable {τ : Type} {bx : τ → BQ K → KP K (BA K × τ)}
theorem VF_ret (x : Bool) (h s k) : VF cd bx st (.ret x) h s k = ind x := by simp only [VF, Prog.run, E_pure]
theorem VF_coin {β : Type} (D : Dist β) (f : β → BP K Bool) (h s k) : VF cd bx st (.coin D f) h s k = D.E fun b => VF cd bx st (f b) h s k := by
  simp only [VF, Prog.run, E_bind]
theorem VF_ask (q : BQ K) (f : BA K → BP K Bool) (h s k) : VF cd bx st (.ask q f) h s k =
    if Fair cd h q then V st (bx s q) k fun y => VF cd bx st (f y.1.1) ((q, y.1.1) :: h) y.1.2 y.2 else 0 := by
  unfold VF; simp only [Prog.run, E_bind, fair]
  split
  · rw [E_map]; simp only [Prog.wrap, E_map, V]
  · exact E_zero_dist _
theorem VF_nn (T : BP K Bool) (h s k) : 0 ≤ VF cd bx st T h s k := E_nonneg _ fun _ => ind_nonneg _
theorem VF_le (T : BP K Bool) (h s k) : VF cd bx st T h s k ≤ 1 := E_le_const _ (by decide) fun _ _ => ind_le_one _
theorem VF_out (init : τ) (nk cm : Nat) (real : Bool) (T : BP K Bool) :
    (T.out (fair cd (over bx init (kemSys K.toKem nk cm real)))).Pr id = VF cd bx (kemSys K.toKem nk cm real).step T [] init {} := by
  simp only [Dist.Pr, Prog.out, fair, over, kemSys, E_map, E_bind, E_pure, VF, id]
end vf
attribute [irreducible] VF

theorem run_le (T : BP K Bool) : ∀ (h : BH K) (s r : ISt K) (c : Nat) (k : σ) (b : Nat), R0 s r c → HF Sh h s.names →
    (d = false → Prog.Budget BQ.isCall T b ∧ c + b ≤ n) →
    Le d (VF cd (boxI cd false) st T h s k) (VF cd (boxJ cd) st T h r k) (b * (n * ww)) := by
  have z := cast_nn n ww_nn
  induction T with
  | ret x =>
    intro h s r c k b _ _ _
    have := cast_nn b z
    rw [VF_ret, VF_ret]; cases d <;> simp only [Le, if_true, Bool.false_eq_true, if_false] <;> grind
  | coin D f ih =>
    intro h s r c k b H F hb
    rw [VF_coin, VF_coin]
    exact Le.E _ (cast_nn b z) fun x hx => ih x h s r c k b H F fun e => ⟨(hb e).1 x hx, (hb e).2⟩
  | ask q f ih =>
    intro h s r c k b H F hb
    rw [VF_ask, VF_ask]
    by_cases hf : Fair cd h q
    · rw [if_pos hf, if_pos hf]
      have := step_le (st := st) (n := n) (d := d) (B := (b - q.isCall : Nat) * (n * ww))
        (ΨI := fun y => VF cd (boxI cd false) st (f y.1.1) ((q, y.1.1) :: h) y.1.2 y.2)
        (ΨJ := fun y => VF cd (boxJ cd) st (f y.1.1) ((q, y.1.1) :: h) y.1.2 y.2)
        ⟨H, F, hf, fun e => by have := (hb e).1.1; have := (hb e).2; omega, cast_nn _ z, fun _ => VF_nn _ _ _ _, fun _ => VF_le _ _ _ _,
          fun a s' r' k' H' F' => ih a _ s' r' _ k' (b - q.isCall) H' F' fun e =>
            ⟨(hb e).1.2 a, by have := (hb e).1.1; have := (hb e).2; omega⟩⟩ k
      cases d
      · refine this.weak (le_of_eq' ?_)
        rw [← Rat.add_mul, ← Rat.natCast_add]; congr 2; have := (hb rfl).1.1; omega
      · exact this
    · rw [if_neg hf, if_neg hf]; exact Le.zero (cast_nn b z)

theorem R0_nil : R0 ({} : ISt K) {} 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp [look], by simp [look], Nat.le_refl _⟩
end E2E.SB.J

namespace E2E.SB
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB.D E2E.SB.J
theorem hopJ (K : Kem1) : StmtJ K := fun cd nk cm real T => by
  unfold boxISys boxJSys; rw [VF_out, VF_out]
  have h1 := run_le (cd := cd) (st := (kemSys K.toKem nk cm real).step) (d := true) (n := 0) T [] {} {} 0 {} 0 R0_nil HF.nil
    fun e => by cases e
  refine ⟨h1, fun n hn => ?_⟩
  have := run_le (cd := cd) (st := (kemSys K.toKem nk cm real).step) (d := false) (n := n) T [] {} {} 0 {} n R0_nil HF.nil
    fun _ => ⟨hn, by omega⟩
  rw [Rat.div_def, Rat.mul_assoc, ← Rat.one_mul (2 ^ 512 : Rat)⁻¹, ← Rat.div_def, ← ww_eq]; exact this
end E2E.SB
