import Refine.Nilas.Proof.Game.Top
import Fips204.Main
import Fips204.Proof.Model
import Refine.Nilas.Proof.List
import Refine.Nilas.Proof.Certificate
/-! # A win on the code is a win in the model -/
noncomputable section
namespace Refine.Nilas.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas Classical Function

/-! ## Results that every path gives -/
section Paths
variable {Q α β : Type} {R : Q → Type} (g : (x : Q) → R x)
theorem mem_support_mapM {γ : Type} (l : List γ) (f : γ → Prog Q R α) :
    ∀ vs ∈ (Common.fixed g (l.mapM f)).support, List.Forall₂ (fun x y => y ∈ (Common.fixed g (f x)).support) l vs := by
  induction l with
  | nil => intro vs h; rw [List.mapM_nil] at h; simp at h; subst h; exact .nil
  | cons x l ih =>
    intro vs h
    rw [List.mapM_cons] at h
    change vs ∈ (Common.fixed g (Prog.bind (f x) fun a => Prog.bind (l.mapM f) fun r => .ret (a :: r))).support at h
    rw [fixed_bind] at h
    obtain ⟨a, ha, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    rw [fixed_bind] at h
    obtain ⟨r, hr, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    simp only [Common.fixed, PMF.support_pure, Set.mem_singleton_iff] at h
    subst h
    exact .cons ha (ih r hr)
theorem fixed_true {p : Prog Q R α} {k : α → Prog Q R Prop}
    (h : ∀ a ∈ (Common.fixed g p).support, Common.fixed g (k a) = PMF.pure True) :
    Common.fixed g (p.bind k) = PMF.pure True := by
  rw [fixed_bind]
  ext b
  rw [PMF.bind_apply, ← PMF.bind_const (Common.fixed g p) (PMF.pure True), PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ (Common.fixed g p).support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]
theorem fixed_ret {P : Prop} (h : P) : Common.fixed g (.ret P : Prog Q R Prop) = PMF.pure True := by
  rw [eq_true h]; rfl
theorem mem_pure_true {P : Prop} (h : P ∈ (PMF.pure True).support) : P := by
  rw [PMF.support_pure, Set.mem_singleton_iff] at h; rw [h]; trivial
end Paths

/-! ## Lists of results -/
theorem mapM_value {α β : Type} (l : List α) (f : α → Result β) (P : α → β → Prop)
    (h : ∀ x ∈ l, ∃ b, f x = ok b ∧ P x b) :
    ∃ bs, l.mapM (fun x => value (f x)) = some bs ∧ List.Forall₂ P l bs := by
  induction l with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons x l ih =>
    obtain ⟨b, e, hb⟩ := h x (by simp)
    obtain ⟨bs, e', hbs⟩ := ih fun y hy => h y (by simp [hy])
    refine ⟨b :: bs, ?_, .cons hb hbs⟩
    rw [List.mapM_cons, value_ok e, e']; rfl


/-! ## The list, the key, the terms and the signatures on bytes -/
theorem holds_of_decode {X : nilas.Ext} {O : Oracles} (hX : Runs X O) (x : Slice U8) :
    @list.List.decode X x ⦃ r => match r with
      | .Ok v => ListWf (bytes x.val) ∧ ListHolds O (listOf (bytes x.val)).2 (listOf (bytes x.val)).1 v
      | .Err _ => ¬ ListWf (bytes x.val) ⦄ := by
  obtain ⟨l, hl, e⟩ := (derived O).2.2 X x
  rw [e]
  refine spec_mono (decode_under_spec hX l x (isLabel_bytes hl (by decide))) fun r hr => ?_
  rcases r with v | k
  · obtain ⟨wf, h1, h2, h3, h4, h5, h6⟩ := hr
    have enc := encode_listOf wf
    refine ⟨wf, ⟨wf.2.2.1, wf.2.2.2.1, wf.2.2.2.2.1, ?_, by simp [listOf]⟩, wf.2.1, h2, h1.trans enc.symm, ?_, h3, h4, h5,
      by rw [enc, ← hl]; exact h6⟩
    · rw [← h5]; scalar_tac
    · intro k hk
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk
      have hj' := List.mem_range.1 hj
      have := wf.2.2.2.2.2
      show List.length _ = if ((bytes x.val).getD 0 0).val = 65 then 1952 else 2592
      simp only [List.length_take, List.length_drop]
      generalize (if ((bytes x.val).getD 0 0).val = 65 then 1952 else 2592) = len at this ⊢
      have := Nat.mul_le_mul_right len (Nat.succ_le_of_lt hj')
      rw [Nat.succ_mul, Nat.mul_comm j] at this
      omega
  · exact hr.2

/-- The terms that a forgery's bytes hold after the key. -/
theorem termsOf_drop (c : Bytes) (a : ℕ) (h : termsEnd c a ≤ c.length) :
    termsOf (c.drop a) = some (termsAt c a, termsEnd c a - a) := by
  have e16 : (c.drop a).getD 16 0 = c.getD (a + 16) 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
  unfold termsEnd at h
  have hl : (c.drop a).length = c.length - a := List.length_drop ..
  unfold termsOf termsAt termsEnd
  simp only [e16]
  rw [if_pos ⟨by rw [hl]; omega, by rw [hl]; omega⟩, List.drop_drop, List.drop_drop, Nat.add_sub_cancel_left,
    show a + 17 + (c.getD (a + 16) 0).val - a = 17 + (c.getD (a + 16) 0).val by omega]

theorem read_pk {Y : Setting} (C : Calls Y) (a : Rho × Mat) (pk : Bytes) {IS : Type}
    (c : Nilas.Certificate IS) (h1 : c.rho = (keyOf (C.mat a) pk).rho) (h2 : c.A = (keyOf (C.mat a) pk).A)
    (h3 : c.t1 = (keyOf (C.mat a) pk).t1) : Nilas.Certificate.pk a c = keyOf (C.mat a) pk := by
  unfold Nilas.Certificate.pk
  simp only [h1, h2, h3]
  unfold keyOf
  congr 1
  split
  · next h => change fix 32 pk = a.1 at h; rw [h, C.own]
  · rfl

theorem encode_keyOf (mat : Rho → Mat) {pk : Bytes} (h : pk.length = 1952) (A : Vector (Vector Fips204.Rq 5) 6) :
    (keyOf mat pk).encode = pk := by
  have e : (keyOf mat pk).encode = (Fips204.toPK pk A).encode := by
    simp only [Common.PK.encode_form, keyOf, Fips204.toPK]; rfl
  rw [e]; exact Fips204.encode_toPK h A

theorem toVec_at {n : ℕ} {α : Type} (v : Vector (Vector α 256) n) (i : Fin n) (j : Fin 256) :
    Fips204.toVec v (finProdFinEquiv (i, j)) = v[i][j] := by
  have h := finProdFinEquiv.symm_apply_apply (i, j)
  simp only [finProdFinEquiv_symm_apply, Prod.mk.injEq] at h
  simp only [Fips204.toVec, h.1, h.2]

theorem sigOf_inj {σ σ' : Bytes} (h1 : σ.length = 3309) (h2 : σ'.length = 3309)
    (d1 : (Fips204.sigDecode Fips204.ml65 σ).2.2.isSome) (d2 : (Fips204.sigDecode Fips204.ml65 σ').2.2.isSome)
    (e : sigOf σ = sigOf σ') : σ = σ' := by
  obtain ⟨h, hh⟩ := Option.isSome_iff_exists.1 d1
  obtain ⟨h', hh'⟩ := Option.isSome_iff_exists.1 d2
  have stock : Fips204.Stock Fips204.ml65 := .inr (.inl rfl)
  have c1 := (Fips204.canonical_holds _ stock).2 σ _ _ h h1 (by rw [← hh])
  have c2 := (Fips204.canonical_holds _ stock).2 σ' _ _ h' h2 (by rw [← hh'])
  have z1 := Fips204.sigDecode_z_within stock σ
  have z2 := Fips204.sigDecode_z_within stock σ'
  simp only [sigOf, Fips204.toSig, hh, hh', Option.getD_some, Common.Sig.mk.injEq] at e
  obtain ⟨ect, ez, eh⟩ := e
  have hz : (Fips204.sigDecode Fips204.ml65 σ).2.1 = (Fips204.sigDecode Fips204.ml65 σ').2.1 := by
    ext i hi j hj
    have := congrFun ez (finProdFinEquiv (⟨i, hi⟩, ⟨j, hj⟩))
    simp only [Common.modq, toVec_at] at this
    have w1 := z1 ⟨i, hi⟩ ⟨j, hj⟩
    have w2 := z2 ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Fin.getElem_fin] at w1 w2
    have d := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 this
    have hq : (q : ℤ) = 8380417 := rfl
    rw [hq] at d
    obtain ⟨m, hm⟩ := d
    simp only [Fin.getElem_fin] at hm
    norm_num at w1 w2
    have : m = 0 := by omega
    subst this; omega
  have hh2 : h = h' := by
    ext i hi j hj
    have := congrFun eh (finProdFinEquiv (⟨i, hi⟩, ⟨j, hj⟩))
    simpa only [toVec_at, Fin.getElem_fin] using this
  rw [← c1.1, ← c2.1, ect, hz, hh2]

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l')
    {b : β} (hb : b ∈ l') : ∃ x ∈ l, R x b := by
  induction h with
  | nil => simp at hb
  | cons r _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self .., r⟩
    · obtain ⟨x, hx, hr⟩ := ih hb; exact ⟨x, List.mem_cons_of_mem _ hx, hr⟩
theorem forall₂_get {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') :
    l.length = l'.length ∧ ∀ i (h1 : i < l.length) (h2 : i < l'.length), R l[i] l'[i] :=
  ⟨h.length_eq, fun i h1 h2 => (List.forall₂_iff_get.1 h).2 i h1 h2⟩

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l')
    {x : α} (hx : x ∈ l) : ∃ b ∈ l', R x b := by
  induction h with
  | nil => simp at hx
  | cons r _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self .., r⟩
    · obtain ⟨b, hb, hr⟩ := ih hx; exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩
theorem find_true {β : Type} (zs : List (ℕ × β)) (vs : List (ℕ × Prop)) (P : ℕ → Prop) (f : ℕ × Prop → Bool)
    (hf : ∀ y, f y = true ↔ P y.1) (h : List.Forall₂ (fun z y => y.1 = z.1 ∧ (P z.1 → y.2)) zs vs) (hex : ∃ z ∈ zs, P z.1) :
    ∃ y ∈ vs.find? f, y.2 := by
  induction h with
  | nil => simp at hex
  | @cons z y zs vs r _ ih =>
    by_cases hp : P y.1
    · rw [List.find?_cons_of_pos ((hf y).2 hp)]
      exact ⟨y, rfl, r.2 (r.1 ▸ hp)⟩
    · rw [List.find?_cons_of_neg fun c => hp ((hf y).1 c)]
      refine ih ?_
      obtain ⟨z', hz', hp'⟩ := hex
      rcases List.mem_cons.1 hz' with rfl | hz'
      · exact absurd (r.1 ▸ hp') hp
      · exact ⟨z', hz', hp'⟩
theorem nats_inj {l l' : List U8} (h : nats l = nats l') : l = l' := by
  have := congrArg (List.map fun n => (Fin.ofNat 256 n : Fin 256)) h
  rw [← byteList, ← byteList, byteList_nats, byteList_nats] at this
  exact bytes_inj.1 this

theorem ret_bind {Q α β : Type} {R : Q → Type} (x : α) (f : α → Prog Q R β) : (Prog.ret x : Prog Q R α).bind f = f x := rfl
theorem seq_bind {Q α β : Type} {R : Q → Type} (p : Prog Q R α) (f : α → Prog Q R β) : p >>= f = p.bind f := rfl
theorem map_bind {Q α β : Type} {R : Q → Type} (p : Prog Q R α) (f : α → β) : f <$> p = p.bind fun x => .ret (f x) := rfl

/-- **A win on the code is a win in the model.** -/
theorem winCarries {Y : Setting} (C : Calls Y) (g : Y.Table) (a : Rho × Mat) (ps : List Party) (good : Good C g a ps) :
    WinCarries C g a ps := by
  intro o s t m r w
  let _ : nilas.Ext := C.X (C.O g a)
  have hX := (C.runs g a).1
  rcases w with hb | ⟨hsh, w⟩
  · exact absurd hb (by rw [r.sound]; decide)
  have big := usize_big
  have hshort : o.cert.val.length + 256 ≤ Usize.max := by unfold Short at hsh; omega
  -- the list
  obtain ⟨rd, ed, hrd⟩ := spec_imp_exists (holds_of_decode hX o.list)
  simp only [verdict, value_ok ed, Option.bind_some] at w
  rcases rd with v | e
  swap
  · exact w.elim
  obtain ⟨wf, hL⟩ := hrd
  -- the certificate
  obtain ⟨rc, ec, hrc⟩ := spec_imp_exists (check_spec hX v o.cert hL hshort _ rfl)
  simp only [value_ok ec, Option.bind_some] at w
  rcases rc with k | e
  swap
  · exact w.elim
  by_cases nd : (listOf (bytes o.list.val)).1.keys.Nodup
  swap
  · rw [if_neg nd] at hrc; cases hrc
  rw [if_pos nd, CheckPost] at hrc
  split_ifs at hrc with c1 c2
  obtain ⟨S', pk', τ', eS, epk, eτ, hrc⟩ := hrc
  rw [CheckTail] at hrc
  split_ifs at hrc with c3 c4 c5 c6
  obtain ⟨k', ek, hk1, hk2, hk3, hk4⟩ := hrc
  cases ek
  -- the signatures
  obtain ⟨bs, ebs, hbs⟩ := mapM_value o.sigs (fun σ => certificate.Certified.verify k o.now o.ctx o.M σ) _
    (fun σ _ => spec_imp_exists (verifiesSignature _ _ k o.now o.ctx o.M σ hX))
  set x := bytes o.list.val with hx
  set c := bytes o.cert.val with hc
  set L := (listOf x).1 with hL'
  set T := L.t with hT
  have hcl : c.length = o.cert.val.length := bytes_length _
  have lS' : S'.length = T := by
    have := congrArg List.length eS; rw [bytes_length, List.length_take, List.length_drop] at this; omega
  have lpk' : pk'.length = 1952 := by
    have := congrArg List.length epk; rw [bytes_length, List.length_take, List.length_drop] at this; omega
  have lsig : k.signers.val.length = T := by rw [← nats_length, hk2, nats_length, lS']
  have lpk : k.pk.val.length = 1952 := by rw [← bytes_length, hk3, bytes_length, lpk']
  have lnote : k.terms.note.val.length ≤ 255 := by
    have := congrArg (fun τ => τ.free.length) hk4; simp only [terms, bytes_length] at this; rw [this]; exact c5.2.2
  obtain ⟨st, est, hst⟩ := spec_imp_exists (statement_spec v k.signers.deref k.pk.deref k.terms (by
    simp only [deref_val, lsig, lpk]; have : T ≤ 128 := hL.1.2.1.trans hL.1.2.2.1; omega))
  simp only [ebs, Option.bind_some, value_ok est, Option.map_some] at w
  by_cases hall : bs.all id = true
  swap
  · rw [if_neg hall] at w; exact w.elim
  rw [if_pos hall] at w
  obtain ⟨wset, wT, wnd, w⟩ := w
  have eSk : k.signers.val = S' := nats_inj (hk2.trans rfl)
  have hpass : ∀ σ ∈ o.sigs, ((k.terms.not_before.val ≤ o.now.val ∧ o.now.val ≤ k.terms.not_after.val) ∧
      o.ctx.val.length ≤ 255 ∧ (C.O g a).verify 0 (bytes pk') (Nilas.formatted (bytes o.ctx.val) (bytes o.M.val))
        (bytes σ.val) = true) := fun σ hσ => by
    obtain ⟨b, hb, hr⟩ := forall₂_mem_left hbs hσ
    rw [← hk3]; exact hr.1 (by simpa using List.all_eq_true.1 hall b hb)
  have hE : termsEnd c (1 + T + 1952) ≤ c.length := by rw [hcl]; omega
  obtain ⟨j, hj, p, u, hu, hcor, hLj, hcount⟩ : ∃ j ∈ nats S', ∃ p u, s.parties[p]? = some u ∧ p ∉ s.corrupt ∧
      L.key j = some u.key ∧ List.count (p, bytes st.val, Nilas.formatted (bytes o.ctx.val) (bytes o.M.val)) s.log <
        o.sigs.length := by
    rw [eSk] at w
    rcases w with w | ⟨some, late⟩ | w
    · exact absurd ⟨by rw [nats_length, lS', wT], c4⟩ w
    · obtain ⟨σ, hσ⟩ := List.exists_mem_of_ne_nil _ some
      refine absurd ⟨_, by rw [← wT]; exact termsOf_drop c _ hE, ?_⟩ late
      rw [eτ, ← hk4]; exact (hpass σ hσ).1
    · exact w
  let key : Bytes × Kept := (u.key, u.kept)
  have hkey' : m.keys[p]? = some key := by rw [r.keys, keysOf, List.getElem?_map, ← r.parties, hu]; rfl
  obtain ⟨σ0, hσ0⟩ : ∃ σ, σ ∈ o.sigs := List.exists_mem_of_ne_nil _ (by rintro e; rw [e] at hcount; simp at hcount)
  have hT' : T ≤ 128 := hL.1.2.1.trans hL.1.2.2.1
  have hE' : 1 + T + 1952 + 17 ≤ termsEnd c (1 + T + 1952) := by unfold termsEnd; omega
  have eb : (terms τ').free = bytes τ'.note.val := rfl
  have hpkb : (c.drop (1 + Y.T)).take 1952 = bytes pk' := by rw [← wT]; exact epk
  have lpkb : (bytes pk').length = 1952 := by rw [bytes_length, lpk']
  have hSr : ((c.drop 1).take Y.T).map Fin.val = nats S' := by rw [← wT, eS, vals_bytes]
  have hτr : (termsOf (c.drop (1 + Y.T + 1952))).getD (⟨0, 0, []⟩, 0) =
      (terms τ', termsEnd c (1 + T + 1952) - (1 + T + 1952)) := by
    rw [← wT, termsOf_drop c _ hE, Option.getD_some, eτ]
  set vouches := (List.range T).map fun i => (c.drop (termsEnd c (1 + T + 1952) + sigLen Y.set * i)).take (sigLen Y.set)
    with hvouches
  have hread : Output.read (Y := Y) (C.mat a) o = (⟨L, ⟨nats S', (keyOf (C.mat a) (bytes pk')).rho,
      (keyOf (C.mat a) (bytes pk')).A, (keyOf (C.mat a) (bytes pk')).t1, terms τ', vouches⟩, o.now.val,
      bytes o.ctx.val, bytes o.M.val, o.sigs.map fun σ => sigOf (bytes σ.val)⟩ : Nilas.Output Y.I) := by
    unfold Output.read
    dsimp only
    rw [← hc, hpkb, hSr, hτr, hvouches, ← wT]
    rw [show 1 + T + 1952 + (termsEnd c (1 + T + 1952) - (1 + T + 1952)) = termsEnd c (1 + T + 1952) by omega]
  rw [hread]
  unfold Nilas.wins Nilas.tests
  simp only [seq_bind, map_bind, bind_bind]
  rw [read_pk C a (bytes pk') _ rfl rfl rfl]
  set msg := Nilas.formatted (bytes o.ctx.val) (bytes o.M.val) with hmsg
  have hL1 : L.Ok := hL.1
  have hkeys : ∀ k ∈ L.keys, k.length = if Y.set = 65 then 1952 else 2592 := by rw [← wset]; exact hL.2.2.2.2.1
  have hgL : List.ofFn (g (.list L)) = bytes v.hash.val := by
    rw [← C.tables g a (.list L) ⟨hL1, hkeys⟩]
    show List.ofFn (fix 64 (first ((C.O g a).g (label "nilas/list") (encodeList Y.set L)) 64)) = _
    rw [ofFn_fix 64 _ (by simp [first]), ← wset, ← hL.2.2.2.2.2.2.2.2, ofFn_fixed 64 v.hash.val (by simp)]
  have hvb : ({ h := g (.list L), S := nats S', pk := keyOf (C.mat a) (bytes pk'), terms := terms τ' } : Nilas.Vouch).bytes =
      bytes v.hash.val ++ Nilas.le 1 T ++ bytes S' ++ bytes pk' ++ (terms τ').bytes := by
    simp only [Nilas.Vouch.bytes]
    rw [hgL, nats_length, lS', show (nats S').map (Fin.ofNat 256) = byteList (nats S') from rfl, byteList_nats,
      encode_keyOf _ lpkb (Vector.replicate 6 (Vector.replicate 5 (Vector.replicate 256 0)))]
  have hvst : bytes st.val = bytes v.hash.val ++ Nilas.le 1 T ++ bytes S' ++ bytes pk' ++ (terms τ').bytes := by
    rw [hst, deref_val, deref_val, lsig, eSk, hk3, hk4]
  refine fixed_true g fun ss hss => ?_
  refine fixed_true g fun ok hok => ?_
  refine fixed_true g fun h hh => ?_
  refine fixed_true g fun vs hvs => fixed_ret g ?_
  rw [show Common.fixed g (pure _ : Nilas.Code Bytes Y.row.b Prop) = PMF.pure _ from rfl, PMF.support_pure,
    Set.mem_singleton_iff] at hok
  rw [show Common.fixed g (Nilas.G (Nilas.Point.list L) : Nilas.Code Bytes Y.row.b _) = PMF.pure (g (.list L)) from rfl,
    PMF.support_pure, Set.mem_singleton_iff] at hh
  subst hok hh
  have hnb : (terms τ').notBefore = k.terms.not_before.val := by rw [← hk4]; rfl
  have hna : (terms τ').notAfter = k.terms.not_after.val := by rw [← hk4]; rfl
  obtain ⟨⟨d1, d2⟩, dctx, -⟩ := hpass σ0 hσ0
  refine ⟨⟨⟨hL1, wT, by rw [nats_length, lS', wT], c4.1, c4.2, by simp [hvouches, wT]⟩,
    ⟨by rw [hnb]; exact d1, by rw [hna]; exact d2, c5.2.1, by rw [eb, bytes_length]; exact c5.2.2⟩,
    by rw [bytes_length]; exact dctx, fun x hx => ?_⟩, ?_, p, key, hkey', r.corrupt ▸ hcor, ?_, ?_⟩
  · obtain ⟨σ', hσ', hx⟩ := forall₂_mem_right (mem_support_mapM g _ _ ss hss) hx
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hσ'
    rw [(C.stock g a (bytes pk') _ _ (bytes σ.val) lpkb (hpass σ hσ).2.2).2.2] at hx
    exact mem_pure_true hx
  · have e : o.sigs.map (fun σ => sigOf (bytes σ.val)) = (o.sigs.map (·.val)).map (fun l => sigOf (bytes l)) := by
      rw [List.map_map]; rfl
    rw [e]
    refine wnd.map_on fun x hx y hy e => ?_
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hx
    obtain ⟨σ', hσ', rfl⟩ := List.mem_map.1 hy
    have s1 := C.stock g a (bytes pk') _ _ (bytes σ.val) lpkb (hpass σ hσ).2.2
    have s2 := C.stock g a (bytes pk') _ _ (bytes σ'.val) lpkb (hpass σ' hσ').2.2
    exact bytes_inj.1 (sigOf_inj s1.1 s2.1 s1.2.1 s2.2.1 e)
  · have apart : fix 32 key.1 ≠ a.1 := by
      obtain ⟨_, _, _ | i⟩ := u
      · unfold Nilas.Committee.key at hLj
        split at hLj; · cases hLj
        have := hkeys _ (List.mem_of_getElem? hLj)
        split at this <;> cases this
      · exact (good _ (r.parties ▸ List.mem_of_getElem? hu) i rfl).2.1
    have hin : key.1 ∈ m.keys.map (·.1) := List.mem_map_of_mem (List.mem_of_getElem? hkey')
    set zs := List.take Y.T ((nats S').zip vouches) with hzs
    have hzT : zs = (nats S').zip vouches := by
      rw [hzs, List.take_of_length_le]; simp [hvouches, nats_length, lS', wT]
    have hz : ∀ z ∈ zs, L.key z.1 = some key.1 → (C.O g a).verify Y.set key.1 (Nilas.formatted Nilas.vouchContext
        ({ h := g (.list L), S := nats S', pk := keyOf (C.mat a) (bytes pk'), terms := terms τ' } : Nilas.Vouch).bytes) z.2 = true := by
      intro z hz hk
      rw [hzT] at hz
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hz
      have hi' : i < T := by simpa [nats_length, lS', hvouches] using hi
      have hv := not_exists.1 c6 i
      simp only [not_and, Bool.not_eq_false] at hv
      have hv := hv hi'
      rw [List.getElem_zip] at hk ⊢
      have hiS : i < (nats S').length := by rw [nats_length, lS']; exact hi'
      have hgd : (nats S').getD i 0 = (nats S')[i] := List.getD_eq_getElem _ _ hiS
      have hkd : L.keys.getD ((nats S')[i] - 1) [] = key.1 := by
        unfold Nilas.Committee.key at hk
        split_ifs at hk
        rw [List.getD_eq_getElem?_getD, hk, Option.getD_some]
      rw [hgd, hkd, wset] at hv
      rw [hvb]
      simpa [hvouches, wset] using hv
    refine find_true zs vs (fun n => L.key n = some key.1) _ (fun _ => @decide_eq_true_iff _ (_)) ?_ ?_
    · refine ((List.forall₂_and_left _ _).2 ⟨fun _ h => h, mem_support_mapM g _ _ vs hvs⟩).imp fun z y ⟨hm, hy⟩ => ?_
      rw [fixed_bind] at hy
      obtain ⟨b, hb, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
      rw [show Common.fixed g (Prog.ret (z.1, b) : Nilas.Code Bytes Y.row.b _) = PMF.pure (z.1, b) from rfl,
        PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      refine ⟨rfl, fun hk => ?_⟩
      simp only [hk, if_pos hin] at hb
      rw [C.vouch g a key.1 _ _ apart (hz z hm hk)] at hb
      exact mem_pure_true hb
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hj
      have hi' : i < ((nats S').zip vouches).length := by simpa [hvouches, lS'] using hi
      exact ⟨((nats S').zip vouches)[i], by rw [hzT]; exact List.getElem_mem hi', by rw [List.getElem_zip]; exact hLj⟩
  · rw [List.length_map]
    refine lt_of_le_of_lt ?_ hcount
    rw [r.log, hvst, ← hvb]
    unfold Nilas.State.approvals
    rw [List.count_eq_countP, List.count_eq_countP, List.countP_map]
    exact List.countP_mono_left fun e _ he => by
      rw [beq_iff_eq] at he; subst he; exact beq_self_eq_true _

end Refine.Nilas.Code
