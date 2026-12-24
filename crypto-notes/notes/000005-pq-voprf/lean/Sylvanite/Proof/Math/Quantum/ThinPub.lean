import Sylvanite.Proof.Math.Quantum.ThinMid
import Sylvanite.Proof.Math.Cost.Suites
import Sylvanite.Proof.Math.Final.LazyCosts
import Sylvanite.Proof.Math.Final.LazySame
import Sylvanite.Proof.Math.Quantum.PubNear
import Sylvanite.Spec.QuantumRed
/-! KeyGen attempts and the publication of the key by programs that read few strings. -/
open ENNReal
namespace Sylvanite.Cost
open Suite Seeding Bridge Consts Nizk Final
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (h : C.Fits) (f : ProofFits c k)

/-- `pub` leaves the result and the functions of `publishAll`, asks for no symbol, and makes at
most `n` table operations. -/
structure Publishes (Y : Parts (C.full c k)) (pub : P.MatA → P.PubMat → U (C.full c k) (Option (C.full c k).Pub))
    (n : ℕ) : Prop where
  same : ∀ A mat G H, (pub A mat).run (semF G) H =
    (publishAll (Z := C.seeded c k) (bridge h (proofBytes h f)) Y A mat).run (semF G) H
  shown : ∀ A mat, Public (pub A mat)
  quiet : ∀ A mat, (pub A mat).Cost (Sum.elim (fun _ => 0) fun _ => 1) 0
  size : ∀ A mat, (pub A mat).Cost wEntry n

variable (s : C.Small c k) (z : LazyFits c k)

/-! ### An attempt -/

/-- Strings per attempt. -/
def tryPrice (C : Consts P) (k : KeyCfg P) : ℕ :=
  1 + (1 + (8 + P.e) * C.B) + (P.n * P.n * C.B + (provePrice k.logD 3 k.B + 3))

include s z in
theorem tryL_law (a) : CodeLaw (Z := C.seeded c k) (bridge h (proofBytes h f))
    (tryL (bridge h (proofBytes h f)) a) (digestOf · 0) a (tryPrice C k) where
  bound ws := by
    have p := lazy_prices h f
    refine Asks.bind (asks_extra (p.kseed ..)) (fun _ => .bind (asks_extra (p.ktape _))
      (fun _ => .map (asks_lift (n := P.n * P.n * C.B + (provePrice k.logD 3 k.B + 3)) ?_) _)
      le_rfl) (by unfold tryPrice; omega)
    refine .bind (p.hExpA _) (fun r => ?_) le_rfl
    dsimp only
    split
    · split_ifs
      · split
        · refine .bind (asks_pk (p.provePk ..)) (fun π => ?_) le_rfl
          split
          exacts [.bind (p.hKid ..) (fun _ => .pure _ 0) le_rfl, .pure ..]
        · exact .pure ..
      · exact .pure ..
    · exact .pure ..
  eval ws O _ := by
    have n := lazy_near O h f s z
    exact SameLaw.subst (fun q => eval_lazyRead O _ (.inr q))
      (fun q => eval_of_val (Bridge.val_read _ O q))
      ((n.x _).bind fun _ => (n.x _).bind fun _ => (Near.lift (n.keyAttempt _)).map _)

/-! ### The publication -/

/-- What `readPk` returns. -/
noncomputable def pkFn (β : Bridge Bytes Block (C.seeded c k).Q (C.seeded c k).R) (O : Bytes → Block) :
    ∀ q : (C.full c k).pk.Q, (C.full c k).pk.R q
  | .inr (.query h n) => nonceFn O k.B (domOf C 0x80) k.g h n
  | q => β.typedFn O (.inl (.inr (.inr q)))

theorem eval_readPk (β : Bridge Bytes Block (C.seeded c k).Q (C.seeded c k).R) (O q) :
    (readPk β q).eval O = PMF.pure (pkFn β O q) := by
  rcases q with q | _ | _
  exacts [eval_of_val (β.val_read O _), eval_of_val (β.val_read O _), eval_askNonce ..]

theorem eval_pub {S : Suite} {Z : Seeding S} {α γ} (seed) {p : Comp S.pk.Q S.pk.R α}
    (g : S.H.RA → α → γ) (H : ∀ q, Z.R q) {r}
    (e : p.eval (fun q => H (.inl (.inr (.inr q)))) = PMF.pure r) :
    (Z.lift (hash (.expA seed) >>= fun x => liftPk p >>= fun r => pure (g x r))).eval H =
      PMF.pure (g (H (.inl (.inl (.expA seed)))) r) := by
  have : ((liftPk p).subst Z.base).eval H = PMF.pure r := by
    rw [liftPk, subst_subst, eval_subst_of _ _ _ fun _ => rfl, e]
  simp only [Seeding.lift, Comp.subst_bind, Comp.eval_bind, this]
  exact (PMF.pure_bind ..).trans (PMF.pure_bind ..)

variable {nZ : ℕ} (zS : Sampler (Fin (k.J + 0) → ZMod P.q))

/-- The entries to set. -/
abbrev entries (E : (C.full c k).pk.L) (x : Σ q, (C.full c k).R q) :
    Log (C.full c k).Q (C.full c k).R := E.map (fun e => ⟨.inr (.inr e.1), e.2⟩) ++ [x]

include s z in
theorem eval_publishL (M mat ws) (O : Bytes → Block) :
    ∃ (pk : PubKey C.hashes) (r : Option (C.full c k).pk.Proof × (C.full c k).pk.L) (v : _),
      (∀ e ∈ r.2, e.1.isLeft = false →
        e.2 = (bridge h (proofBytes h f)).typedFn O (.inl (.inr (.inr e.1)))) ∧
      evS (Z := C.seeded c k) (bridge h (proofBytes h f)) O (C.publish c k zS M mat ws) =
        PMF.pure (r.1.map fun π => (pk, π, entries r.2 ⟨.inl (.expA pk.seed), v⟩)) ∧
      (publishL (bridge h (proofBytes h f)) zS M mat ws).eval O = PMF.pure (r.1.map fun π =>
        (pk, π, entries (r.2.filter (·.1.isLeft)) ⟨.inl (.expA pk.seed), v⟩)) := by
  classical
  have := countable_of_st (fun _ => rfl) (stPk_inj h)
  have : NeZero k.B := ⟨f.Bk⟩
  have npk := wire_near O (pkCodec_ok h f).inj (g := k.g) (logN := k.logD) z.pk.1 z.pk.2.1
    (fun _ => rfl) (fun _ _ => used_pk h s)
    (H := fun q => lazyFn O (bridge h (proofBytes h f)) (.inr (.inl (.inr (.inr q)))))
    (fun _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  set β := bridge h (proofBytes h f)
  let pk : PubKey C.hashes := ⟨digestOf (ws.getD 0 []) 0, mat⟩
  obtain ⟨r, e1, e2, e3⟩ := (pkIop C k M).eval_simL (pkView C k pk M (onList zS (ws.getD 1 []))
    (k.coinsOf (onList (modS P.q k.nCoins) (ws.getD 2 [])))) pk
    (H := fun q => β.typedFn O (.inl (.inr (.inr q)))) (H' := pkFn β O) (fun _ => rfl)
    (fun _ _ => rfl) (fun d n hn => npk.query d n hn)
    (fun i => digestOf (ws.getD 3 []) i) (digestOf (ws.getD 4 []))
  refine ⟨pk, r, fun ij => replStrm C (M ij.1 ij.2) (β.typedFn O (.inl (.inl (.expA pk.seed))) ij),
    e2, ?_, ?_⟩
  · rw [evS, strs, eval_subst_of (β.typedFn O) _ _ fun q => eval_of_val (β.val_read O q)]
    exact eval_pub (S := C.full c k) _ _ _ e1
  · simp only [publishL, Comp.eval_bind, eval_of_val (β.val_read O _), PMF.pure_bind]
    erw [eval_subst_of _ _ _ (eval_readPk β O), e3]
    exact PMF.pure_bind ..

theorem patch_filter (β : Bridge Bytes Block (C.seeded c k).Q (C.seeded c k).R) (O) (E : (C.full c k).pk.L)
    (hE : ∀ e ∈ E, e.1.isLeft = false → e.2 = β.typedFn O (.inl (.inr (.inr e.1)))) (q v) :
    β.patchFn (inZ _ (entries (E.filter (·.1.isLeft)) ⟨.inl q, v⟩)) O =
      β.patchFn (inZ _ (entries E ⟨.inl q, v⟩)) O := by
  let p : (C.seeded c k).Q → Bool := fun | .inl (.inr (.inr q)) => q.isLeft | _ => true
  have := Log.overlay_filter (p := p) (H := β.typedFn O)
    (E := inZ _ (E.map fun e => ⟨.inr (.inr e.1), e.2⟩)) (fun e he hp => by
      simp only [inZ, List.map_map, List.mem_map] at he
      obtain ⟨e, he, rfl⟩ := he
      exact hE e he hp) (inZ _ [⟨.inl q, v⟩]) (by simp [inZ, p])
  funext b
  simp only [patchFn, inZ, List.map_append, List.map_map, List.filter_map] at this ⊢
  split
  · exact congrArg (fun H => (β.split _).symm (H _, _) _) this
  · rfl

/-- Table operations of the publication. -/
def pubPrice (C : Consts P) (k : KeyCfg P) : ℕ :=
  3 * (P.n * P.n * C.B) + 6 * k.B + 2 ^ 32 + 2 * (2 ^ k.logD + 3 + k.l) + num(nonceBlocks + 4)

theorem search_asks {St Wit Coins Msg Part Leaf : Type} {B dom g : ℕ} (hB : B ≠ 0)
    (I : Iop St Wit Coins Msg Part Leaf (Raw B)) (hg : I.grind = Raw.grind g)
    {ι : ∀ q, Comp Bytes (RB Bytes Block) (Ans St Msg Leaf Digest (Raw B) q)}
    (hι : ∀ h n, ι (.inr (.query h n)) = askNonce B dom g h n) (d r s y) :
    Asks ι (I.search d r s y) (r + num(nonceBlocks)) := by
  induction r generalizing s y with
  | zero => exact .pure ..
  | succ r ih =>
    unfold Asks
    rw [Iop.search, Comp.subst_bind, show (romOracle.xof (.query d s)).subst ι = _ from
      (subst_ask ..).trans (hι d s), askNonce, bind_assoc]
    refine (askUsed_cost (n := 1) fun _ => le_rfl).bind' (m := r + num(nonceBlocks)) (fun b => ?_) (by omega)
    have e : ∀ f : ℕ → Block, I.grind (fun _ j => Function.update f 0 b j) =
        decide (Sampler.low g (b 0) = 0) := fun f => by
      simp [hg, Raw.grind, Raw.stream, Hash.flat, Sampler.extend, Nat.pos_of_ne_zero hB]
    dsimp only
    split
    · rename_i c
      simp only [bind_assoc, pure_bind, e, c, decide_true, if_true]
      exact (askBlocks_cost (a := 1) (fun _ _ => le_rfl) num(nonceBlocks)).bind' (m := 0)
        (fun _ => .pure ..) (by omega)
    · rename_i c
      simp only [pure_bind, e, c, decide_false]
      exact ih ..

theorem simL_asks {St Wit Coins Msg Part Leaf : Type} [Inhabited Msg] [Inhabited Leaf] {B dom g a : ℕ}
    (hB : B ≠ 0) (I : Iop St Wit Coins Msg Part Leaf (Raw B)) (hg : I.grind = Raw.grind g)
    {ι : ∀ q, Comp Bytes (RB Bytes Block) (Ans St Msg Leaf Digest (Raw B) q)}
    (h₁ : ∀ q, (ι (.inl q)).QBound 1) (h₂ : ∀ i d, (ι (.inr (.chal i d))).QBound a)
    (hι : ∀ h n, ι (.inr (.query h n)) = askNonce B dom g h n) (vw st tree hs) :
    Asks ι (I.simL vw st tree hs) (1 + (I.n * a + (I.maxNonce + num(nonceBlocks)))) :=
  Asks.bind (.ask (h₁ _)) (fun _ => .bind (.forFin fun _ => .ask (h₂ ..)) (fun _ => .bind
    (search_asks hB _ hg hι ..) (fun _ => .pure _ 0) le_rfl) le_rfl) le_rfl

theorem ends_subst {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {p : Comp Q R α} {E : α → Prop}
    (h : p.Ends E) (g : ∀ q, Comp Q' R' (R q)) : (p.subst g).Ends E := by
  induction h with
  | pure a ha => exact .pure _ ha
  | query q k _ ih => exact Ends.bind' _ ih
  | sample p k _ ih => exact .sample _ _ ih

open Classical in
theorem simL_ends {St Wit Coins Msg Part Leaf X : Type} [Inhabited Msg] [Inhabited Leaf] [Fintype X]
    [Inhabited X] (I : Iop St Wit Coins Msg Part Leaf X) {l}
    (hl : ∀ x S, I.pos x = some S → S.length ≤ l) (vw st tree) (hs : ℕ → Digest) :
    (I.simL vw st tree hs).Ends fun r => (∀ e ∈ r.2, e.1.isLeft) ∧
      r.2.length ≤ 2 ^ I.logN + I.n + l :=
  Ends.bind' _ fun _ => Ends.bind' _ fun _ => Ends.bind' _ fun _ => .pure _
    ⟨fun _ he => (List.mem_filter.1 he).2, I.length_asm _ _ _ hl _⟩

theorem entry_onPub {X RX α} {p : Comp Bytes (RB Bytes Block) α} {n} (h : p.QBound n) :
    (onPub p : Upper X RX α).Cost wEntry n := Cost.subst (fun _ => Cost.ask _) h

theorem entry_draws {X RX} (l) : (draws l : Upper X RX _).Cost wEntry 0 := by
  have d : ∀ n, (draw n : Upper X RX _).Cost wEntry 0 := fun n => by
    induction n with
    | zero => exact .pure ..
    | succ n ih => exact Cost.bind (n := 0) (m := 0) (Cost.ask _) fun _ => ih.map _
  induction l with
  | nil => exact .pure ..
  | cons n l ih => exact Cost.bind (n := 0) (m := 0) (d n) fun _ => ih.map _

theorem cost_forM {Q ι : Type} {R : Q → Type} {w : Q → ℕ} {g : ι → Comp Q R Unit} {a : ι → ℕ}
    (h : ∀ i, (g i).Cost w (a i)) (l : List ι) : (l.forM g).Cost w (l.map a).sum := by
  induction l with
  | nil => exact .pure ..
  | cons i l ih => exact Cost.bind (h i) fun _ => ih

theorem cost_setQ {S : Suite} {Z : Seeding S} (β : Bridge Bytes Block Z.Q Z.R) {X RX}
    {w : TOp ⊕ X → ℕ} {a} (h₁ : ∀ b, w (.inl (.hash b)) = a) (h₂ : ∀ b v, w (.inl (.put b v)) = a) (e) :
    (setQ β e : Upper X RX _).Cost w (2 * (a * Fintype.card (β.I (.inl e.1)))) := by
  have : ∀ l, (β.readList (.inl e.1) l).QBound l.length := fun l => by
    induction l with
    | nil => exact .pure _ _
    | cons i l ih => exact .query' (fun _ => ih.map _) (by simp [add_comm])
  refine Cost.bind' (Cost.subst (fun b => (Cost.ask _).mono (by simp [h₁])) ((this _).smul a))
    (fun _ => cost_forM (a := fun _ => a) (fun _ => (Cost.ask _).mono (h₂ ..).le) _) ?_
  simp [mul_comm]; omega

include s z in
theorem pubS_same (M mat G H) : (pubS (bridge h (proofBytes h f)) nZ zS M mat).run (semF G) H =
    (publishAll (Z := C.seeded c k) (bridge h (proofBytes h f)) (C.parts c k nZ zS) M mat).run
      (semF G) H := by
  obtain ⟨O, O'⟩ := H
  simp only [pubS, publishAll, Comp.run_bind, runF_draws, runF_lower, msAt_hon, runF_onPub,
    PMF.bind_map, Function.comp_def]
  congr 1; funext ws
  obtain ⟨pk, ⟨π, E⟩, v, e1, e2, e3⟩ := eval_publishL h f s z zS M mat ws O
  erw [e2, e3]
  erw [PMF.pure_bind, PMF.pure_bind]
  cases π with
  | none => rfl
  | some π =>
    simp only [Option.map_some, Comp.run_bind]
    erw [runF_setAll, runF_setAll, patch_filter _ O E e1]

theorem pubS_shown (M mat) : Public (pubS (bridge h (proofBytes h f)) nZ zS M mat) :=
  (public_draws _).bind fun _ => (public_onPub _).bind fun o => by
  split
  · exact (public_forM _ fun _ => public_setQ ..).bind fun _ => (public_lower ..).bind fun _ =>
      .pure ..
  · exact .pure ..

theorem pubS_quiet (M mat) : (pubS (bridge h (proofBytes h f)) nZ zS M mat).Cost
    (Sum.elim (fun _ => 0) fun _ => 1) 0 := by
  have d : ∀ n, (draw n : U (C.full c k) _).Cost (Sum.elim (fun _ => 0) fun _ => 1) 0 := fun n => by
    induction n with
    | zero => exact .pure ..
    | succ n ih => exact Cost.bind (n := 0) (m := 0) (Cost.ask _) fun _ => ih.map _
  have ds : ∀ l, (draws l : U (C.full c k) _).Cost (Sum.elim (fun _ => 0) fun _ => 1) 0 := fun l => by
    induction l with
    | nil => exact .pure ..
    | cons n l ih => exact Cost.bind (n := 0) (m := 0) (d n) fun _ => ih.map _
  have on : ∀ {α} (p : Comp Bytes (RB Bytes Block) α), (onPub p : U (C.full c k) α).Cost
      (Sum.elim (fun _ => 0) fun _ => 1) 0 := fun p =>
    Comp.Cost.subst (fun _ => Cost.ask _) (Cost.zero p)
  refine Cost.bind (n := 0) (m := 0) (ds _) fun _ => Cost.bind (n := 0) (m := 0) (on _) fun o => ?_
  split
  swap; · exact .pure ..
  refine Cost.bind (n := 0) (m := 0) ((cost_forM (cost_setQ _ (a := 0) (fun _ => rfl)
    fun _ _ => rfl) _).mono (by simp)) fun _ => Cost.bind (n := 0) (m := 0) ?_ fun _ => .pure ..
  exact Cost.bind (n := 0) (m := 0) (on _) fun _ => .pure ..

theorem pubS_size (hl : ∀ x S, (k.tail C.hashes).iop.pos x = some S → S.length ≤ k.l) (M mat) :
    (pubS (bridge h (proofBytes h f)) nZ zS M mat).Cost wEntry (pubPrice C k) := by
  set β := bridge h (proofBytes h f)
  have one : ∀ i : Fintype Unit, @Fintype.card Unit i = 1 := fun i => by convert Fintype.card_unit
  have two : ∀ i : Fintype (Fin 2 × Fin k.B), @Fintype.card _ i = 2 * k.B := fun i => by
    rw [← Nat.card_eq_fintype_card, Nat.card_prod]; simp
  have cA : ∀ i : Fintype ((Fin P.n × Fin P.n) × Fin C.B), @Fintype.card _ i = P.n * P.n * C.B :=
    fun i => by rw [← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_prod]; simp
  refine Cost.bind' (entry_draws _) (fun ws => ?_) (zero_add _).le
  obtain ⟨m, hm, em⟩ : ∃ m, (pkIop C k M).maxNonce = m ∧ m = 2 ^ 32 := ⟨_, rfl, rfl⟩
  have q : (publishL β zS M mat ws).QBound (P.n * P.n * C.B + (1 + (3 * (2 * k.B) + (m + num(nonceBlocks))) + 0)) := by
    refine ((qbound_read β _).mono (cA _).le).bind fun _ => Cost.bind ?_ fun _ => .pure ..
    subst hm
    exact simL_asks f.Bk (pkIop C k M) rfl (fun _ => (qbound_read β _).mono (one _).le)
      (fun _ _ => (qbound_read β _).mono (two _).le) (fun _ _ => rfl) ..
  have en : (publishL β zS M mat ws).Ends fun o => ∀ x, o = some x →
      (x.2.2.reverse.map fun e => 2 * (1 * Fintype.card (β.I (.inl e.1)))).sum ≤
        2 * (2 ^ k.logD + 3 + k.l) + 2 * (P.n * P.n * C.B) := by
    refine Ends.bind' _ fun raw => Ends.bind (P := fun r => (∀ e ∈ r.2, e.1.isLeft) ∧
      r.2.length ≤ 2 ^ k.logD + 3 + k.l) ?_ fun r hr => .pure _ fun x e => ?_
    · exact ends_subst (simL_ends (pkIop C k M) hl ..) _
    · obtain ⟨π, -, rfl⟩ := Option.map_eq_some_iff.1 e
      simp only [List.map_reverse, List.sum_reverse, List.map_append, List.sum_append, List.map_map]
      refine add_le_add ((List.sum_le_card_nsmul _ 2 fun a ha => ?_).trans (by
        simp only [List.length_map, smul_eq_mul]; omega)) (by simp; exact (cA _).le)
      obtain ⟨⟨q | q, v⟩, he, rfl⟩ := List.mem_map.1 ha
      · exact (congrArg (fun n => 2 * (1 * n)) (one _)).le
      · cases hr.1 _ he
  have en' : (onPub (publishL β zS M mat ws) : U (C.full c k) _).Ends fun o => ∀ x, o = some x →
      (x.2.2.reverse.map fun e => 2 * (1 * Fintype.card (β.I (.inl e.1)))).sum ≤
        2 * (2 ^ k.logD + 3 + k.l) + 2 * (P.n * P.n * C.B) := ends_subst en _
  refine ((entry_onPub q).bind_ends (m := 2 * (2 ^ k.logD + 3 + k.l) + 2 * (P.n * P.n * C.B) + 3)
    en' fun o ho => ?_).mono (by rw [pubPrice, ← em]; omega)
  split
  swap; · exact .pure ..
  refine ((cost_forM (cost_setQ _ (a := 1) (fun _ => rfl) fun _ _ => rfl) _).mono
    (ho _ rfl)).bind fun _ => Cost.bind (m := 0) (Cost.bind (m := 0) (entry_onPub ?_)
      fun _ => .pure ..) fun _ => .pure ..
  exact Asks.bind (.ask ((qbound_read β _).mono (one _).le)) (fun _ => .bind
    (.ask ((qbound_read β _).mono (one _).le))
    (fun _ => .ask ((qbound_read β _).mono (one _).le)) (Nat.le_refl 2)) le_rfl

include s z in
theorem pubS_publishes (hl : ∀ x S, (k.tail C.hashes).iop.pos x = some S → S.length ≤ k.l) :
    Publishes h f (C.parts c k nZ zS) (pubS (bridge h (proofBytes h f)) nZ zS) (pubPrice C k) :=
  ⟨pubS_same h f s z zS, pubS_shown h f zS, pubS_quiet h f zS, pubS_size h f zS hl⟩

end Sylvanite.Cost
