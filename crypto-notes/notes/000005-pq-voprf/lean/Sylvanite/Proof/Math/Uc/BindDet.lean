import Sylvanite.Proof.Math.Uc.BindDetRun
/-! References name one key throughout, unless a rare event occurs. -/
namespace Sylvanite.Final.Uc.Bind
open Function (partialInv)
open Nizk Consts Seeding Suite
open _root_.Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P}
  (T : Final.Setting C (proofs C.hashes c k)) (H : ∀ q, TR' C c k q) {α : Type}
  {L L' : TLog C c k} {lam a : ℕ} (ok : k.Ok lam a) (Nice : P.MatA → Prop)

/-- The log leads from a valid public key to the id of `ck`. -/
def Names (L : TLog C c k) (ck : CK (C := C) (c := c) (k := k)) : Prop :=
  ∃ pk π, Chain L ck.kid pk π ∧ cut (T.W.pk (pk, π)) = T.W.pk (pk, π) ∧
    ((C.seeding (proofs C.hashes c k)).lift ((C.suite _).checkKey pk π)).val (zf H) = some (some ck)

noncomputable abbrev keyOf (ck : CK (C := C) (c := c) (k := k)) : P.Blk → P.F :=
  (C.suite (proofs C.hashes c k)).keyOf T.Good ck.K

structure SeenOk (L : TLog C c k) (e : Bytes × Option (P.Blk → P.F)) : Prop where
  ment : ∀ kid, e.1 = kref C kid → kid ∈ ment L
  key : ∀ ck, e.1 = kref C ck.kid → Names T H L ck → e.2 = some (keyOf T ck)
  named : e.2 ≠ none → ∃ ck, e.1 = kref C ck.kid ∧ Names T H L ck

structure Inv (s : State C c k) (L : TLog C c k) : Prop where
  seen : ∀ e ∈ s.seen, SeenOk T H L e
  cks : ∀ ck ∈ s.cks, Names T H L ck
  stale : ¬ s.stale
  keys : ∀ o, some o ∈ s.servers.keys → Names T H L (canon o.1) ∧ keyOf T (canon o.1) = o.1.1.coins.k
  valid : ∀ v ∈ s.clients.valid, ∃ ck, v.1 = kref C ck.kid ∧ Names T H L ck

def Rare (L : TLog C c k) : Prop := Late L ∨ ExtBad ok L ∨ NotNice Nice L

variable {T H ok Nice}

theorem Rare.mono (h : L <:+ L') (hg : Good (zf H) L') : Rare ok Nice L → Rare ok Nice L' := by
  rintro (e | ⟨X, hX, e⟩ | ⟨ρ, r, A, e, e'⟩)
  exacts [.inl (e.mono h), .inr (.inl ⟨X, hX.trans h, e⟩),
    .inr (.inr ⟨ρ, r, A, Log.Le.of_suffix h hg.1 _ _ e, e'⟩)]

theorem Names.mono (h : L <:+ L') {ck} : Names T H L ck → Names T H L' ck :=
  fun ⟨pk, π, a, b⟩ => ⟨pk, π, a.mono h.subset, b⟩

theorem Names.ment {ck} : Names T H L ck → ck.kid ∈ ment L := fun ⟨_, _, a, _⟩ => a.ment

theorem Names.early (h : L <:+ L') (hl : ¬ Late L') {ck} (hk : ck.kid ∈ Bind.ment L) :
    Names T H L' ck → Names T H L ck := fun ⟨pk, π, a, b⟩ => ⟨pk, π, a.early h hl hk, b⟩

theorem Names.unique (hl : ¬ Late L) {ck ck'} (h : Names T H L ck) (h' : Names T H L ck')
    (e : kref C ck.kid = kref C ck'.kid) : ck = ck' := by
  obtain ⟨pk, π, a, -, b⟩ := h
  obtain ⟨pk', π', a', -, b'⟩ := h'
  rw [← kref_inj e] at a'
  obtain ⟨rfl, rfl⟩ := a.unique hl a'
  simpa using b.symm.trans b'

theorem Names.seenOk (hl : ¬ Late L) {ck} (h : Names T H L ck) :
    SeenOk T H L (kref C ck.kid, some (keyOf T ck)) :=
  ⟨fun _ e => kref_inj e ▸ h.ment, fun _ e h' => by rw [h.unique hl h' e], fun _ => ⟨ck, rfl, h⟩⟩

theorem SeenOk.mono (h : L <:+ L') (hl : ¬ Late L') {e} (o : SeenOk T H L e) : SeenOk T H L' e :=
  ⟨fun kid e => ment_mono h.subset (o.ment kid e),
    fun ck e n => o.key ck e (n.early h hl (o.ment _ e)),
    fun e => let ⟨ck, a, b⟩ := o.named e; ⟨ck, a, b.mono h⟩⟩

theorem Inv.mono (h : L <:+ L') (hl : ¬ Late L') {s} (o : Inv T H s L) : Inv T H s L' :=
  ⟨fun e he => (o.seen e he).mono h hl, fun ck he => (o.cks ck he).mono h, o.stale,
    fun x hx => ⟨(o.keys x hx).1.mono h, (o.keys x hx).2⟩,
    fun v hv => let ⟨ck, a, b⟩ := o.valid v hv; ⟨ck, a, b.mono h⟩⟩

theorem Inv.not_bad (hl : ¬ Late L) {s} (o : Inv T H s L) : ¬ s.Bad := by
  rintro (e | ⟨x, hx, y, hy, e, n⟩ | ⟨x, hx, y, hy, e, n⟩)
  · exact o.stale e
  · have key : ∀ x ∈ s.seen, ∀ y ∈ s.seen, x.1 = y.1 → x.2 ≠ none → x.2 = y.2 := fun x hx y hy e n => by
      obtain ⟨ck, a, b⟩ := (o.seen x hx).named n
      rw [(o.seen x hx).key ck a b, (o.seen y hy).key ck (e ▸ a) b]
    by_cases h : x.2 = none
    · exact n (key y hy x hx e.symm fun h' => n (h.trans h'.symm)).symm
    · exact n (key x hx y hy e h)
  · exact n ((o.cks x hx).unique hl (o.cks y hy) e)

theorem log_wValidate {b ck} (h : L.evalLog ((C.seeding _).wValidate T.W (cut b)) = some (some ck)) :
    ∃ pk π, cut b = T.W.pk (pk, π) ∧ cut (T.W.pk (pk, π)) = T.W.pk (pk, π) ∧
      L.evalLog ((C.seeding _).lift ((C.suite _).checkKey pk π)) = some (some ck) := by
  unfold wValidate at h
  split at h
  swap; · cases h
  rename_i x hx
  have e := (T.pk_inj.isPartialInv _ _).1 hx
  refine ⟨x.1, x.2, e.symm, ?_, h⟩
  rw [show T.W.pk (x.1, x.2) = cut b from e]
  unfold cut; split_ifs with h1 h2 <;> simp_all

theorem names_of_validate (hg : Good (zf H) L) {b ck}
    (h : L.evalLog ((C.seeding _).wValidate T.W (cut b)) = some (some ck)) : Names T H L ck :=
  let ⟨pk, π, _, a, e⟩ := log_wValidate h
  ⟨pk, π, (log_checkKey e).1, a, hg.val e⟩

theorem names_of_short (hg : Good (zf H) L) (hl : ¬ Late L) {b ck ck₀} (h₀ : Names T H L ck₀)
    (h : L.evalLog (loadShort C _ b) = some (some ck)) (e : ck₀.kid = ck.kid) : ck = ck₀ := by
  obtain ⟨pk, d, d', r, A, m0, m1, hr, hA, hK⟩ := log_loadShort h
  obtain ⟨pk₀, π, ⟨e₀, e₀', n0, n1, -⟩, -, hv⟩ := h₀
  rw [e] at n0
  have a := congrArg Sigma.fst (out_inj hl m0 n0 rfl rfl)
  obtain ⟨rfl, rfl⟩ := XQ.kid0.inj (Sum.inr.inj a)
  have a := congrArg Sigma.fst (out_inj hl m1 n1 rfl rfl)
  obtain rfl := XQ.kid1.inj (Sum.inr.inj a)
  have hr' : induced (zf H) (.inl (.expA pk.seed)) = r := (hg.2 _ (Log.mem_of_get hr)).symm
  have hA' : (C.suite (proofs C.hashes c k)).H.toA r = some A := hA
  simp only [val_lift, checkKey, val_bind, val_hash, Option.bind_eq_some_iff] at hv
  obtain ⟨_, e', hv⟩ := hv
  obtain rfl := hr'.symm.trans (Option.some.inj e')
  simp only [hA', checkKeyWith, val_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨b, -, hv⟩ := hv
  split_ifs at hv
  · simp only [val_bind, val_hash, Option.bind_some, val_pure, Option.some.injEq] at hv
    obtain ⟨kid, K'⟩ := ck
    subst hv; cases hK; cases e; rfl
  · simp at hv

theorem mem_of_find {keys ref} {o : SK (C := C) (c := c) (k := k) × ℕ} (h : find keys ref = some o) :
    ∃ pk, some (o.1, pk) ∈ keys ∧ kref C o.1.1.kid = ref := by
  obtain ⟨⟨x, i⟩, hx, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨y, rfl, h⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at h with e
  cases h
  exact ⟨y.2, List.fst_mem_of_mem_zipIdx hx, e⟩

variable {εA} (hG : k.C.Good = T.Good) (hL : T.Lens)
  (hB : (C.suite (proofs C.hashes c k)).KeyBound T.Good Nice εA) {t₀ : Tag P}
  {Leak : Type} {Y : Parties C (proofs C.hashes c k) Leak} [pl : Plainly T Y]
set_option linter.unusedSectionVars false

include hG hB in
theorem foreign_ok {ref r} (h : RunsIn T H (foreign T Y ref) L r L') (hg : Good (zf H) L)
    (hr : ¬ Rare ok Nice L') : (∀ ck, ref = kref C ck.kid → Names T H L' ck → r = some (keyOf T ck)) ∧
      (r ≠ none → ∃ ck, ref = kref C ck.kid ∧ Names T H L' ck) := by
  have hs := (h.good hg).2
  have hl : ¬ Late L := fun e => hr (.inl (e.mono hs))
  replace h := h.bind
  obtain ⟨_, _, h0, h⟩ := h
  obtain ⟨rfl, rfl⟩ := h0.readLog
  split at h
  swap
  · rename_i hn
    obtain ⟨rfl, rfl⟩ := h.pure
    refine ⟨fun ck e ⟨pk, π, a, _⟩ => (hn (T.W.pk (pk, π)) ?_).elim, fun e => (e rfl).elim⟩
    rw [e]; erw [Function.partialInv_left kref_inj, Option.bind_some, a.key hl]; rfl
  rename_i b hb
  replace hb := Option.map_eq_some_iff.1 hb
  obtain ⟨⟨pk, π⟩, hb, rfl⟩ := hb
  replace hb := Option.bind_eq_some_iff.1 hb
  obtain ⟨kid, hk, hb⟩ := hb
  obtain rfl := (kref_inj.isPartialInv _ _).1 hk
  replace hb := chain_of_key hb
  replace h := h.bind
  obtain ⟨o, L₁, h1, h⟩ := h
  obtain ⟨g1, s1⟩ := h1.good hg
  obtain ⟨g2, s2⟩ := h.good g1
  have hl1 : ¬ Late L₁ := fun e => hr (.inl (e.mono s2))
  obtain ⟨x, hx, ho⟩ := h1.validate hg
  split at h
  swap
  · rename_i hn
    obtain ⟨rfl, rfl⟩ := h.pure
    refine ⟨fun ck e ⟨pk', π', a, cu, v⟩ => (hn o.1 ck (Prod.ext rfl ?_)).elim, fun e => (e rfl).elim⟩
    obtain rfl := kref_inj e
    obtain ⟨rfl, rfl⟩ := a.unique hl1 (hb.mono s1.subset)
    have := g1.val hx
    rw [cu, wValidate, Function.partialInv_left T.pk_inj] at this
    rw [ho, Option.some.inj (this.symm.trans v)]
    exact Option.filter_eq_some_iff.2 ⟨rfl, by simp⟩
  rename_i l ck
  obtain ⟨rfl, e⟩ := Option.filter_eq_some_iff.1 ho.symm
  replace e : kref C kid = kref C ck.kid := by simpa using e
  have hn := names_of_validate g1 hx
  obtain ⟨pk', π', e1, -, e2⟩ := log_wValidate hx
  obtain ⟨c1, r', A, hr', hA, hK, hv⟩ := log_checkKey e2
  obtain ⟨rfl, rfl⟩ := c1.unique hl1 (kref_inj e ▸ hb.mono s1.subset)
  replace h := h.bind
  obtain ⟨_, _, h0, h⟩ := h
  obtain ⟨rfl, rfl⟩ := h0.readLog
  have hm := may_liftR h.may
  rw [May, eval_of_val (val_extract T ok g1 hl1 hv)] at hm
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hm
  have rel : k.Rel C.hashes pk' A _ := not_not.1 fun n =>
    hr (.inr (.inl ⟨_, s2, pk', π', r', A, hr', hA, hv, n⟩))
  have nice : Nice A := not_not.1 fun n =>
    hr (.inr (.inr ⟨_, r', A, Log.Le.of_suffix s2 g2.1 _ _ hr', hA, n⟩))
  have ek := hB.keyOf (K := ck.K) (hK ▸ nice) (hK ▸ rel.1) (hG ▸ rel.2)
  refine ⟨fun ck' e' n => ?_, fun _ => ⟨ck, e, hn.mono s2⟩⟩
  rw [← (hn.mono s2).unique (fun e => hr (.inl e)) n (e.symm.trans e')]
  exact congrArg some ek.symm

theorem mark_ok {ref u} (h : RunsIn T H (mark t₀ ref) L u L') (hg : Good (zf H) L) (kid)
    (e : ref = kref C kid) : kid ∈ ment L' := by
  rw [e, mark, Function.partialInv_left kref_inj] at h
  replace h := RunsIn.map h
  obtain ⟨r, h, -⟩ := h
  have := RunsIn.det (p := Comp.ask (.inl (.inl (.ht kid t₀)))) (.ask _) h hg
  exact ment_ref (Log.mem_of_get ((Log.evalLog_ask ..).symm.trans this)) (by simp [refs])

theorem mark_names {ref u ck} (h : RunsIn T H (mark t₀ ref) L u L') (n : Names T H L' ck) :
    Names T H L ck := by
  unfold mark at h
  rcases e : partialInv (kref C) ref with _ | kid <;> rw [e] at h
  · exact (RunsIn.pure h).2 ▸ n
  replace h := RunsIn.map h
  obtain ⟨r, h, -⟩ := h
  obtain ⟨o, h1, h2⟩ := (PMF.mem_support_bind_iff ..).1 h
  have e : L' = note _ _ L := (RunsIn.pure h2).2.trans ((full_inl h1).2.2 _ rfl)
  unfold note at e
  split_ifs at e <;> subst e
  swap; · exact n
  obtain ⟨pk, π, ⟨d, d', a, b, e⟩, v⟩ := n
  exact ⟨pk, π, ⟨d, d', (List.mem_cons.1 a).resolve_left nofun, (List.mem_cons.1 b).resolve_left nofun,
    (List.mem_cons.1 e).resolve_left nofun⟩, v⟩

theorem other_ok {b q s r s'} (hq : Srv.wKey q = 0) (hi : Inv T H s L)
    (h : RunsIn T H ((fun o => (o.1, { s with servers := o.2 })) <$>
      liftL ((sch T Y b).servers q s.servers)) L' (r, s') L) : Inv T H s' L ∧ (s.hit → s'.hit) := by
  replace h := h.map
  obtain ⟨o, h, e⟩ := h
  cases e
  have := Scheme.early_keys (ks := fun _ => none) ((sch T Y b).early_none.symm ▸ h.may :)
  have e := (this.resolve_right fun x => by omega).2
  exact ⟨⟨hi.seen, hi.cks, hi.stale, fun x hx => hi.keys x (e ▸ hx), hi.valid⟩, id⟩

include hL in
theorem key_ok {b src s r s'} (h : RunsIn T H (call T Y b t₀ (.srv (.key src)) s) L (r, s') L')
    (hg : Good (zf H) L) (hl : ¬ Late L') (hh : ¬ s'.hit) (hi : Inv T H s L) : Inv T H s' L' := by
  have hs := (h.good hg).2
  have hi' := hi.mono hs hl
  replace h := h.bind
  obtain ⟨⟨seed, sv⟩, L₁, h1, h⟩ := h
  have ek : sv.keys = s.servers.keys := (Scheme.newSeed_keys h1.may).1
  obtain ⟨g1, s1⟩ := h1.good hg
  rcases seed with _ | seed
  · cases h.pure.1
    exact ⟨hi'.seen, hi'.cks, hi'.stale, fun x hx => hi'.keys x (ek ▸ (List.mem_append.1 hx).resolve_right fun e => nomatch List.mem_singleton.1 e), hi'.valid⟩
  replace h := h.bind
  obtain ⟨_, _, h0, h⟩ := h
  obtain ⟨rfl, rfl⟩ := h0.readLog
  replace h := h.bind
  obtain ⟨⟨l, key⟩, L₂, h2, h⟩ := h
  obtain ⟨e, rfl⟩ := h.pure
  cases e
  rcases key with _ | ⟨sk, pk⟩
  · exact ⟨hi'.seen, hi'.cks, by simpa using hi'.stale,
      fun x hx => hi'.keys x (ek ▸ (List.mem_append.1 hx).resolve_right fun e => nomatch List.mem_singleton.1 e), hi'.valid⟩
  obtain ⟨g2, s2⟩ := h2.good g1
  obtain ⟨d, a, rfl, e⟩ := h2.keyGen g1
  have v := g2.val e
  obtain ⟨ch, σ, t, m1, m2, et⟩ := log_keyGen e
  have hn : Names T H L' (canon sk) := ⟨_, _, ch, hL.pk _ _ _ _ v,
    checkKey_keyGen T.supported T.completePk T.costPk.det v⟩
  have f := keyFacts T.supported v
  refine ⟨hi'.seen, ?_, ?_, fun x hx => ?_, hi'.valid⟩
  · exact List.forall_mem_cons.2 ⟨hn, hi'.cks⟩
  · rintro (st | ⟨_, ⟨⟩, st⟩)
    · exact hi.stale st
    have hm : sk.1.kid ∈ ment L := by
      rcases st with st | st
      · obtain ⟨x, hx, e⟩ := List.mem_map.1 st
        exact (hi.seen x hx).ment _ e
      · obtain ⟨o, e⟩ := Option.ne_none_iff_exists'.1 st
        obtain ⟨pk', hx, e⟩ := mem_of_find e
        exact kref_inj e ▸ (hi.keys _ hx).1.ment
    obtain ⟨_, _, -, n1, -⟩ := ch.early s2 hl (ment_mono s1.subset hm)
    have n2 := early s2 hl m2 rfl (ment_ref n1 (List.mem_singleton.2 et))
    have n3 := early s2 hl m1 rfl (ment_ref n2 (List.mem_singleton.2 rfl))
    exact hh (.inr ⟨a, d, rfl, by rw [Log.get_of_mem g1.1 n3]; nofun⟩)
  · rcases List.mem_append.1 hx with hx | hx
    · exact hi'.keys x (ek ▸ hx)
    · cases List.mem_singleton.1 hx
      exact ⟨hn, T.determined.keyOf f.cert f.K2 f.mat⟩

theorem loaded {s : State C c k} (hl : ¬ Late L) (hi : Inv T H s L) {cl} {x : Option (CK (C := C) (c := c) (k := k))}
    (hx : ∀ ck ∈ x, Names T H L ck)
    (hv : ∀ v ∈ cl.valid, v ∈ s.clients.valid ∨ ∃ ck ∈ x, v.1 = kref C ck.kid) :
    Inv T H { s with
      clients := cl, cks := x.toList ++ s.cks
      seen := x.toList.map (fun o => (kref C o.kid, (some (keyOf T o) : Option (P.Blk → P.F)))) ++ s.seen } L := by
  refine ⟨fun e he => ?_, fun ck he => ?_, hi.stale, hi.keys, fun v h => ?_⟩
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨ck, h, rfl⟩ := List.mem_map.1 he
      exact (hx ck (Option.mem_toList.1 h)).seenOk hl
    · exact hi.seen e he
  · exact (List.mem_append.1 he).elim (fun h => hx ck (Option.mem_toList.1 h)) (hi.cks ck)
  · exact (hv v h).elim (hi.valid v) fun ⟨ck, a, b⟩ => ⟨ck, b, hx ck a⟩

theorem load_ok {b l s r s'} (h : RunsIn T H (call T Y b t₀ (.load l) s) L (r, s') L')
    (hg : Good (zf H) L) (hl : ¬ Late L') (hi : Inv T H s L) : Inv T H s' L' := by
  obtain ⟨g, hs⟩ := h.good hg
  have hi' := hi.mono hs hl
  replace h := h.bind
  obtain ⟨⟨o, cl⟩, L₁, h1, h⟩ := h
  obtain ⟨e, rfl⟩ := h.pure
  cases e
  rcases l with ⟨pk, ref⟩ | ⟨sh, ref⟩
  · replace h1 := RunsIn.bindL h1
    obtain ⟨⟨l, x⟩, _, h1, h2⟩ := h1
    obtain ⟨e, rfl⟩ := RunsIn.pure h2
    cases e
    obtain ⟨r, e, rfl⟩ := h1.validate hg
    simp only [List.getLast?_append]
    refine loaded hl hi' (fun ck hc => ?_) fun v hv => (List.mem_append.1 hv).imp_right fun hv => ?_
    · obtain ⟨rfl, -⟩ := Option.filter_eq_some_iff.1 hc
      exact names_of_validate g e
    · obtain ⟨ck, a, rfl⟩ := List.mem_map.1 hv
      exact ⟨ck, Option.mem_toList.1 a, rfl⟩
  · simp only [Scheme.clients] at h1
    split_ifs at h1 with hv
    swap
    · cases (RunsIn.pure h1).1
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.join_some]
      exact loaded (x := none) hl hi' nofun fun _ => .inl
    replace h1 := RunsIn.bindL h1
    obtain ⟨⟨l, x⟩, _, h1, h2⟩ := h1
    obtain ⟨e, rfl⟩ := RunsIn.pure h2
    cases e
    obtain ⟨r, e, rfl⟩ := h1.stored hg
    simp only [List.getLast?_append]
    refine loaded hl hi' (fun ck hc => ?_) fun _ => .inl
    obtain ⟨rfl, er⟩ := Option.filter_eq_some_iff.1 hc
    obtain ⟨v, hv', rfl⟩ := List.mem_map.1 hv
    obtain ⟨ck₀, a, n⟩ := hi'.valid v hv'
    rwa [names_of_short g hl n e (kref_inj (a.symm.trans (by simpa using er)))]

include hG hB in
theorem probe_ok {b ref s r s'} (h : RunsIn T H (call T Y b t₀ (.probe ref) s) L (r, s') L')
    (hg : Good (zf H) L) (hr : ¬ Rare ok Nice L') (hi : Inv T H s L) : Inv T H s' L' := by
  have hl : ¬ Late L' := fun e => hr (.inl e)
  obtain ⟨g, hs⟩ := h.good hg
  have hi' := hi.mono hs hl
  have tail : ∀ {x L₁}, RunsIn T H (mark t₀ ref >>= fun _ => Pure.pure
      (x, ({ s with seen := (ref, x.2) :: s.seen } : State C c k))) L₁ (r, s') L' → Good (zf H) L₁ →
      ((∀ kid, ref = kref C kid → kid ∈ ment L') → L₁ <:+ L' →
        (∀ ck, Names T H L' ck → Names T H L₁ ck) → SeenOk T H L' (ref, x.2)) →
      Inv T H s' L' := by
    intro x L₁ h g1 f
    replace h := h.bind
    obtain ⟨_, _, h1, h2⟩ := h
    obtain ⟨e, rfl⟩ := h2.pure
    cases e
    exact ⟨List.forall_mem_cons.2 ⟨f (mark_ok h1 g1) (h1.good g1).2 fun _ => mark_names h1, hi'.seen⟩, hi'.cks, hi'.stale,
      hi'.keys, hi'.valid⟩
  simp only [call] at h
  split at h
  · rename_i o ho
    replace h := h.bind
    obtain ⟨_, _, h0, h⟩ := h
    obtain ⟨rfl, rfl⟩ := h0.pure
    obtain ⟨pk, hx, rfl⟩ := mem_of_find ho
    obtain ⟨n, e⟩ := hi'.keys _ hx
    exact tail h hg fun _ _ _ => e ▸ n.seenOk hl
  · replace h := h.bind
    obtain ⟨_, L₁, h0, h⟩ := h
    replace h0 := h0.map
    obtain ⟨x, h0, rfl⟩ := h0
    obtain ⟨g1, s1⟩ := h0.good hg
    refine tail h g1 fun m s2 back => ?_
    obtain ⟨a, b⟩ := foreign_ok hG hB h0 hg fun e => hr (e.mono s2 g)
    exact ⟨m, fun ck e n => a ck e (back ck n), fun e => let ⟨ck, x, y⟩ := b e; ⟨ck, x, y.mono s2⟩⟩

theorem call_hit {b q s r s'} (h : RunsIn T H (call T Y b t₀ q s) L (r, s') L') (hh : s.hit) : s'.hit := by
  rcases q with q | l | ref | _
  · cases q
    case key src =>
      replace h := h.bind
      obtain ⟨⟨_ | seed, sv⟩, _, -, h⟩ := h
      · cases h.pure.1; exact hh
      replace h := h.bind
      obtain ⟨_, _, -, h⟩ := h
      replace h := h.bind
      obtain ⟨_, _, -, h⟩ := h
      cases h.pure.1; exact .inl hh
    all_goals obtain ⟨_, -, e⟩ := RunsIn.map h; cases e; exact hh
  · replace h := h.bind
    obtain ⟨_, _, -, h⟩ := h
    cases h.pure.1; exact hh
  · simp only [call] at h
    split at h
    all_goals
      replace h := h.bind
      obtain ⟨_, _, -, h⟩ := h
      replace h := h.bind
      obtain ⟨_, _, -, h⟩ := h
      cases h.pure.1; exact hh
  · cases h.pure.1; exact hh

include hG hL hB in
theorem step_ok {b q s r s'} (h : RunsIn T H (step T Y b t₀ q s) L (r, s') L') (hg : Good (zf H) L)
    (hi : s.hit ∨ Rare ok Nice L ∨ Inv T H s L) : s'.hit ∨ Rare ok Nice L' ∨ Inv T H s' L' := by
  obtain ⟨g, hs⟩ := h.good hg
  by_cases hr : Rare ok Nice L'
  · exact .inr (.inl hr)
  have hl : ¬ Late L' := fun e => hr (.inl e)
  replace hi := hi.imp_right fun e => e.resolve_left fun e => hr (e.mono hs g)
  rcases q with (e | x) | q
  · exact e.elim
  · replace h := RunsIn.map h
    obtain ⟨_, -, e⟩ := h
    cases e; exact hi.imp_right fun e => .inr (e.mono hs hl)
  by_cases hh : s'.hit
  · exact .inl hh
  replace hi := hi.resolve_left fun e => hh (call_hit h e)
  refine .inr (.inr ?_)
  rcases q with q | l | ref | _
  · cases q
    case key src => exact key_ok (t₀ := t₀) hL h hg hl hh hi
    all_goals exact (other_ok (by rfl) (hi.mono hs hl) h).1
  · exact load_ok (t₀ := t₀) h hg hl hi
  · exact probe_ok (b := b) hG hB h hg hr hi
  · obtain ⟨e, rfl⟩ := RunsIn.pure h
    cases e; exact hi

include hG hL hB in
theorem run_ok {b} (Z : Adv C c k Leak α) {s o} (h : RunsIn T H (Z.sim (step T Y b t₀) s) L o L')
    (hg : Good (zf H) L) (hi : s.hit ∨ Rare ok Nice L ∨ Inv T H s L) :
    o.2.hit ∨ Rare ok Nice L' ∨ Inv T H o.2 L' := by
  induction Z generalizing s L with
  | pure a => obtain ⟨rfl, rfl⟩ := RunsIn.pure h; exact hi
  | query q f ih =>
    replace h := RunsIn.bind h
    obtain ⟨⟨r, s'⟩, L₁, h1, h2⟩ := h
    exact ih _ h2 (h1.good hg).1 (step_ok hG hL hB h1 hg hi)
  | sample p f ih =>
    obtain ⟨x, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    exact ih x h hg hi

variable (T ok) in
include hG hL hB in
theorem bad_imp {b} {Z : Adv C c k Leak α} : ∀ o ∈ (game T Y b t₀ Z).support, o.1.2.Bad →
    o.1.2.hit ∨ Late o.2 ∨ ExtBad ok o.2 ∨ NotNice Nice o.2 := by
  have := T.pointwise.pr_le_const (c := Model.hon ((Z.sim (step T Y b t₀) {}).sim (full T) []))
    (E := fun o => ¬ (o.1.2.Bad → o.1.2.hit ∨ Rare ok Nice o.2)) (ε := 0) fun H _ _ e t => by
      rw [Model.at_run_hon, eval_sim, pr_eq_zero]
      rintro ⟨o, X⟩ ho
      refine not_not.2 fun hb => ?_
      rcases run_ok (ok := ok) hG hL hB Z ho ⟨List.nodupKeys_nil, nofun⟩
        (.inr (.inr ⟨nofun, nofun, id, nofun, nofun⟩)) with h | h | h
      exacts [.inl h, .inr h, by_contra fun n => h.not_bad (fun l => n (.inr (.inl l))) hb]
  intro o ho
  by_contra n
  exact ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).1 (le_zero_iff.1 this)).ne_of_mem ho n rfl

end Sylvanite.Final.Uc.Bind
