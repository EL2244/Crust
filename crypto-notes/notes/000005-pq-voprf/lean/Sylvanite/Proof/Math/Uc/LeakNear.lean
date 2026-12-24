import Sylvanite.Proof.Math.Final.LazySame
import Sylvanite.Proof.Math.Leak.Results
/-! The parties with leakage show the same under two functions that agree for the protocol. -/
namespace Sylvanite
open _root_.Sylvanite.Comp Suite Seeding Bridge Hash Nizk

namespace Sampler

theorem reads_freshL (logN v t) : Reads (freshL logN v t) t := by
  induction t with
  | zero => exact .pure _ _
  | succ t ih =>
    refine .word _ _ fun w => ?_
    split
    exacts [(ih.bind (m := 0) fun _ => .pure _ _), .pure _ _]

theorem reads_positionsL (logN l v) : Reads (positionsL logN l v) (l * cap) := by
  induction l generalizing v with
  | zero => exact .pure _ _
  | succ l ih =>
    rw [Nat.succ_mul, Nat.add_comm (_ * _)]
    refine (reads_freshL ..).bind fun ⟨s, o⟩ => ?_
    cases o
    exacts [.pure _ _, ((ih _).bind (m := 0) fun _ => .pure _ _).mono (Nat.add_zero _).le]

end Sampler

namespace Nizk
variable {St Wit Coins Msg Part Leaf X : Type} {P : Iop St Wit Coins Msg Part Leaf X}
  (shown : St → List Msg → List X → Words) {tried : X → Words}

section
variable {m n : Type → Type*} [Monad m] [Monad n] {S : Merkle.Sim m n} {O : Oracle m St Msg Leaf Digest X}
  {O' : Oracle n St Msg Leaf Digest X} (h : Oracle.Rel S O O')
include h

theorem Oracle.Rel.roundsL (st w c r h₀ ms xs) :
    S.rel (P.roundsL shown O st w c r h₀ ms xs) (P.roundsL shown O' st w c r h₀ ms xs) := by
  induction r generalizing h₀ ms xs with
  | zero => exact S.pure _
  | succ r ih =>
    refine S.bind (h.xof _) fun x => ?_
    dsimp only
    split
    · exact S.bind (h.hash _) fun _ => S.bind (ih ..) fun _ => S.pure _
    · exact S.pure _

theorem Oracle.Rel.findNonceL (h₀ r s) : S.rel (P.findNonceL O h₀ r s) (P.findNonceL O' h₀ r s) := by
  induction r generalizing s with
  | zero => exact S.pure _
  | succ r ih =>
    refine S.bind (h.xof _) fun x => ?_
    split
    · exact S.pure _
    · exact S.bind (ih _) fun _ => S.pure _

theorem Oracle.Rel.proveL [LawfulMonad m] [LawfulMonad n] (st w c) :
    S.rel (P.proveL shown tried O st w c) (P.proveL shown tried O' st w c) := by
  refine S.bind (h.hash _) fun _ => S.bind (h.hashLeaves P _) fun _ =>
    S.bind (S.build (fun _ _ _ => h.hash _) ..) fun _ => S.bind (h.hash _) fun _ =>
    S.bind (h.roundsL shown ..) fun o => ?_
  split
  · exact S.pure _
  refine S.bind (h.findNonceL ..) fun o => ?_
  split <;> exact S.pure _
end

variable {enc : ℕ → Msg → Prop} {O O' : Oracle Id St Msg Leaf Digest X}
  (h : Near P.grind P.pos enc O O') (hf : P.Fit enc)
  (ht : ∀ h, ∀ n < 2 ^ 32, P.grind (O'.xof (.query h n)) →
    tried (O.xof (.query h n)) = tried (O'.xof (.query h n)))
include h

include hf in
theorem Near.roundsL (st w c r h₀ xs) (hr : xs.length + r ≤ P.n) :
    P.roundsL shown O st w c r h₀ (P.transcript st w c xs) xs =
      P.roundsL shown O' st w c r h₀ (P.transcript st w c xs) xs := by
  induction r generalizing h₀ xs with
  | zero => rfl
  | succ r ih =>
    have := hf.n
    simp only [Iop.roundsL, id_bind]
    rw [h.chal _ (by omega)]
    split
    · rename_i hk
      rw [← P.transcript_concat] at hk ⊢
      rw [h.absorb _ (by omega) _ _ (hf.msg _ _ _ _ _ (by simp) (by omega) hk),
        ih _ _ (by simp; omega)]
    · rfl

include ht in
theorem Near.findNonceL (h₀ r s) (hr : s + r ≤ 2 ^ 32) :
    Prod.map id (Option.map fun o : ℕ × X => (o.1, P.pos o.2, tried o.2)) (P.findNonceL O h₀ r s) =
      Prod.map id (Option.map fun o : ℕ × X => (o.1, P.pos o.2, tried o.2)) (P.findNonceL O' h₀ r s) := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih =>
    obtain ⟨e1, e2⟩ := h.query h₀ s (by omega)
    simp only [Iop.findNonceL, id_bind]
    rw [e1]
    split
    · rename_i g
      exact congrArg₂ (fun p t => ([[1]], some (s, p, t))) e2 (ht _ _ (by omega) g)
    · exact congrArg (Prod.map ([0] :: ·) id) (ih _ (by omega))

include hf ht in
theorem Near.proveL (st w c) : P.proveL shown tried O st w c = P.proveL shown tried O' st w c := by
  have hN := hf.logN
  have e1 : P.hashLeaves O (P.leaf st w c) = P.hashLeaves O' (P.leaf st w c) :=
    (mapM_id _ _).trans ((List.map_congr_left fun i hi =>
      h.leaf _ (by have := List.mem_range.1 hi; omega) _).trans (mapM_id _ _).symm)
  have e2 := fun l => build_near (f := fun i a b => O.hash (.node i a b))
    (g := fun i a b => O'.hash (.node i a b)) (N := 2 ^ 32)
    (fun i hi => by funext a b; exact h.node i hi a b) P.logN (by omega) l
  have e3 : ∀ h₀, P.roundsL shown O st w c P.n h₀ [] [] = P.roundsL shown O' st w c P.n h₀ [] [] :=
    fun h₀ => h.roundsL shown hf st w c P.n h₀ [] (by simp)
  simp only [Iop.proveL, id_bind]
  rw [h.init, e1, e2, h.root, e3]
  generalize P.roundsL shown O' st w c P.n _ _ _ = o
  rcases o with ⟨l, _ | ⟨h₁, ms, xs⟩⟩
  · rfl
  have e4 := h.findNonceL ht h₁ P.maxNonce 0 (by simpa using hf.nonce)
  dsimp only
  generalize P.findNonceL O h₁ _ _ = a at e4 ⊢
  generalize P.findNonceL O' h₁ _ _ = a' at e4 ⊢
  rcases a with ⟨g, _ | ⟨n, x⟩⟩ <;> rcases a' with ⟨g', _ | ⟨n', x'⟩⟩ <;> try cases e4
  · rfl
  simp only [Prod.map, id, Option.map_some, Prod.mk.injEq, Option.some.injEq] at e4
  obtain ⟨rfl, rfl, e5, e6⟩ := e4
  dsimp only
  rw [e5, e6]

end Nizk

namespace Final

theorem same_proveL {St Wit Coins Msg Part Leaf X : Type} {P : Iop St Wit Coins Msg Part Leaf X}
    {enc shown tried} {H H'} (h : Near P.grind P.pos enc (fnOracle H) (fnOracle H')) (hf : P.Fit enc)
    (ht : ∀ h, ∀ n < 2 ^ 32, P.grind (H' (.inr (.query h n))) →
      tried (H (.inr (.query h n))) = tried (H' (.inr (.query h n)))) (st w k) :
    SameLaw H H' (P.proveL shown tried romOracle st w k) := by
  have r : ∀ H, Oracle.Rel (simEval H) romOracle
      (fnOracle (St := St) (Msg := Msg) (Leaf := Leaf) (X := X) H) := fun _ => ⟨fun _ => rfl, fun _ => rfl⟩
  exact ((r H).proveL shown st w k).trans ((congrArg (fun o => PMF.pure (Id.run o))
    (h.proveL shown hf ht st w k)).trans ((r H').proveL shown st w k).symm)

theorem nonceFn_tried (O : Bytes → Block) {B dom g logN l h n} (hB : B ≠ 0) (hl : l ≤ num(17 * nonceBlocks / 256)) {x : Raw B}
    (hx : ∀ j : Fin B, x 0 j = O (nonceAt dom h n j) ∧ Used (nonceAt dom h n j)) (hg : x.grind g) :
    Raw.tried logN l (nonceFn O B dom g h n) = x.tried logN l := by
  have m : ∀ j : Fin B, mask O (nonceAt dom h n j) = x 0 j := fun j =>
    (if_pos (hx j).2).trans (hx j).1.symm
  have m0 := m ⟨0, Nat.pos_of_ne_zero hB⟩
  have x0 : x.stream 0 0 = mask O (nonceAt dom h n 0) 0 := by
    simp only [Raw.stream, Hash.flat, Sampler.extend, Nat.zero_div, dif_pos (Nat.pos_of_ne_zero hB), m0]
    rfl
  have c : Sampler.low g (mask O (nonceAt dom h n 0) 0) = 0 := x0 ▸ of_decide_eq_true hg
  refine congrArg ([1] :: ·) ((Sampler.reads_positionsL logN l []).run_congr fun i hi => ?_)
  have : (i + 1) / 17 < num(nonceBlocks) := by simp only [Sampler.cap] at hi; omega
  simp only [Raw.stream, Hash.flat, Sampler.extend]
  split
  · rename_i hb
    rw [← m ⟨_, hb⟩, nonceFn, if_pos c]
    rcases eq_or_ne ((i + 1) / 17) 0 with e | e
    · simp only [e, Function.update_self]
    · simp only [Function.update_of_ne e, if_pos this]
  · rfl

theorem wire_tried (O : Bytes → Block) {St Msg Leaf : Type} [Countable St] [Countable Msg] [Countable Leaf]
    {w : Wire St Msg Leaf} (hw : w.Inj) {B g logN l : ℕ} [NeZero B] (hB : B ≤ 2 ^ 64) (hl : l ≤ num(17 * nonceBlocks / 256))
    (hu : ∀ x b, w.str (B := B) x = some b → Used b) (h) (n) (hn : n < 2 ^ 32)
    (hg : Raw.grind g ((Wire.bridge hw B).typedFn O (.inr (.query h n)))) :
    Raw.tried logN l (nonceFn O B w.dom g h n) =
      Raw.tried logN l ((Wire.bridge hw B).typedFn O (.inr (.query h n))) := by
  refine nonceFn_tried O (NeZero.ne B) hl (fun j => ?_) hg
  have e : w.str (B := B) ⟨.inr (.query h n), (0, j)⟩ = some (nonceAt w.dom h n j) :=
    if_pos ⟨hn, j.2.trans_le hB, rfl⟩
  refine ⟨?_, hu _ _ e⟩
  change O ((w.str (B := B) ⟨.inr (.query h n), (0, j)⟩).getD _) = _
  rw [e]; rfl

variable {P : Params} {C : Consts P}

/-- The provers with leakage show the same under `G` and `G'`. -/
structure NearShows {N : Proofs P C.hashes} (L : N.Shows) (G G' : ∀ q, (C.seeding N).R q) : Prop where
  cl : ∀ st K w y r, SameLaw (fun q => G (.inl (.inr (.inl q)))) (fun q => G' (.inl (.inr (.inl q))))
    (L.proveCl st K w y r)
  pk : ∀ st A w y r, SameLaw (fun q => G (.inl (.inr (.inr q)))) (fun q => G' (.inl (.inr (.inr q))))
    (L.provePk st A w y r)

open Consts Classical in
theorem lazy_nearShows {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : ClientCfg P K}
    {k : KeyCfg P} (O) (h : C.Fits) (f : ProofFits c k) (s : C.Small c k) (z : LazyFits c k) :
    NearShows (shows C.hashes c k) (fun q => lazyFn O (bridge h (proofBytes h f)) (.inr q))
      ((bridge h (proofBytes h f)).typedFn O) := by
  have := countable_of_st (fun _ => rfl) (stCl_inj h)
  have := countable_of_st (fun _ => rfl) (stPk_inj h)
  have : NeZero c.B := ⟨f.Bc⟩
  have : NeZero k.B := ⟨f.Bk⟩
  have ncl := wire_near O (clCodec_ok h f).inj (g := c.g) (logN := c.logN) z.cl.1 z.cl.2.1
    (fun _ => rfl) (fun _ _ => used_cl h s)
    (H := fun q => lazyFn O (bridge h (proofBytes h f)) (.inr (.inl (.inr (.inl q)))))
    (fun _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  have npk := wire_near O (pkCodec_ok h f).inj (g := k.g) (logN := k.logD) z.pk.1 z.pk.2.1
    (fun _ => rfl) (fun _ _ => used_pk h s)
    (H := fun q => lazyFn O (bridge h (proofBytes h f)) (.inr (.inl (.inr (.inr q)))))
    (fun _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  have fcl : ∀ key, ((c.tail C.hashes).iop.comap (·, key)).Fit
      fun i m => ((C.clCodec c).msg i m).isSome := fun key =>
    ⟨Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ z.cl.2.2.1),
      show c.μ + 3 ≤ _ by have := z.cl.2.2.2; omega, le_rfl,
      fun _ _ e => (Sampler.run_queries e).2.1.2,
      fun st W r => TailA.msg_isSome (c.tail C.hashes) rfl c.bits (st, key) W r⟩
  have fpk : ∀ A, ((k.tail C.hashes).iop.comap (·, A)).Fit
      fun i m => ((C.pkCodec k).msg i m).isSome := fun A =>
    ⟨Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ z.pk.2.2), show 3 ≤ _ by decide, le_rfl,
      fun _ _ e => (Sampler.run_queries e).2.1.2,
      fun st W r => TailB.msg_isSome (k.tail C.hashes) rfl k.bits (st, A) W r⟩
  exact ⟨fun st K w y r => same_proveL (tried := Raw.tried c.logN c.l) ncl (fcl K)
      (fun a b => by exact wire_tried O (clCodec_ok h f).inj z.cl.1 z.cl.2.1 (fun _ _ => used_cl h s) a b) st _ r,
    fun st A w y r => same_proveL (tried := Raw.tried k.logD k.l) npk (fpk A)
      (fun a b => by exact wire_tried O (pkCodec_ok h f).inj z.pk.1 z.pk.2.1 (fun _ _ => used_pk h s) a b) st _ r⟩

theorem same_firstL {Q T α : Type} {R : Q → Type} {H H' : ∀ q, R q}
    {c : T → Comp Q R (Words × Option α)} (h : ∀ t, SameLaw H H' (c t)) (ts) :
    SameLaw H H' (Leak.firstL c ts) := by
  induction ts with
  | nil => exact .pure _
  | cons t ts ih => exact (h t).bind fun | (_, none) => ih.map _ | (_, some _) => .pure _

namespace Alike
variable {N : Proofs P C.hashes} {W : (C.suite N).Codec} {okCl okPk} {H H' : ∀ q, TR C N q}
  (h : Alike W okCl okPk H H') {L : N.Shows} (hL : L.Ok)
  (n : NearShows L (fun q => H (.inr q)) fun q => H' (.inr q))
include h n

omit h in
theorem attemptL (ck tag hv xs t) : SameLaw (fun q => H (.inr (.inl (.inr (.inl q)))))
    (fun q => H' (.inr (.inl (.inr (.inl q))))) (Leak.attempt L ck tag hv xs t) := by
  unfold Leak.attempt; split
  swap; · exact .pure _
  dsimp only; split
  swap; · exact .pure _
  refine (n.cl ..).bind fun o => ?_
  split <;> exact .pure _

omit n in
theorem loadSk (k) : SameLaw (fun q => H (.inr q)) (fun q => H' (.inr q))
    ((C.seeding N).lift (Leak.loadSk k)) := Near.lift ((h.near.hsh _).map _)

include hL

theorem keyAttemptL (t) : SameLaw (induced fun q => H (.inr q)) (induced fun q => H' (.inr q))
    (Leak.keyAttempt L t) := by
  unfold Leak.keyAttempt
  refine (h.near.hsh _).bind fun r => ?_
  dsimp only
  iterate 2 (split <;> try exact .pure _)
  cases (C.seeding N).keyProver t with
  | none => exact .pure _
  | some p =>
    dsimp only
    split
    · exact .pure _
    refine (Near.liftPk (n.pk ..)).bind' fun ⟨l, o⟩ ho => ?_
    rcases o with _ | π
    · exact .pure _
    erw [eval_liftPk] at ho
    have := (PMF.mem_support_map_iff Prod.snd _ _).2 ⟨_, ho, rfl⟩
    erw [← eval_map, hL.pk] at this
    exact (h.near.kid _ (h.near.okPk _ _ _ _ _ _ _ this)).bind fun _ => .pure _

theorem keyGenL (s) : SameLaw (fun q => H (.inr q)) (fun q => H' (.inr q)) (Leak.keyGen L s) :=
  SameLaw.bind ((SameLaw.forFin fun a => h.near.x (.kseed a _)).bind fun σ =>
    .forFin fun a => h.near.x (.ktape (σ a))) fun _ =>
      Near.lift (same_firstL (fun _ => (h.keyAttemptL hL n _).map _) _)

theorem partiesL : (Leak.parties L W).Stable okPk (fun q => H (.inr q)) fun q => H' (.inr q) where
  keyGen s := (h.keyGenL hL n s).bind fun g => by
    split
    exacts [(h.loadSk _).map _, .pure _]
  key s l a sk e := by
    obtain ⟨o, ho⟩ := h.det (fun q => H' (.inr q)) s
    have := eval_of_val ((Leak.val_keyGenLoad hL _ s).trans ho)
    have m : some (a, sk) ∈ (PMF.pure o).support := by
      erw [← this, eval_map]; exact (PMF.mem_support_map_iff ..).2 ⟨_, e, rfl⟩
    exact h.key _ _ _ _ (ho.trans (congrArg some ((PMF.mem_support_pure_iff ..).1 m).symm))
  validate b := (h.wValidate b).map _
  load b := by
    refine SameLaw.map ?_ _
    unfold loadShort; split
    · exact .pure _
    refine (Near.lift (h.near.hsh _)).bind fun r => ?_
    split
    · exact (h.near.kidFrom ..).bind fun _ => .pure _
    · exact .pure _
  blind k t xs r := by
    change SameLaw _ _ (Leak.blind L W k t xs r)
    unfold Leak.blind; split
    swap; · exact .pure _
    refine SameLaw.bind ((h.near.x _).bind fun _ => (SameLaw.forFin fun a => h.near.x (.bseed a _)).bind
      fun σ => .forFin fun a => h.near.x (.btape (σ a))) fun ts =>
        .map (Near.lift ((h.near.hsh _).bind fun r => ?_)) _
    split
    swap; · exact .pure _
    refine (SameLaw.forFin fun _ => (h.near.hsh _).map _).bind fun x => ?_
    split
    · exact .pure _
    exact (Near.liftCl (same_firstL (fun _ => (attemptL n ..).map _) _)).bind fun _ => .pure _
  blindEval k t r := by
    refine SameLaw.map ?_ _
    unfold Seeding.wEvaluate; split
    · rename_i e; exact (Near.lift (h.near.evaluate _ _ (h.req _ _ (partialInv_eq e)))).map _
    · exact .pure _
  finalize st r := by
    refine SameLaw.map ?_ _
    unfold Seeding.wFinalize; split
    · exact Near.lift (h.near.finalize ..)
    · exact .pure _
  evaluate k t x := by
    change SameLaw _ _ (Leak.evaluate W k t x)
    unfold Leak.evaluate; split
    swap; · exact .pure _
    refine Near.lift ((h.near.hsh _).bind fun r => ?_)
    dsimp only
    split
    swap; · exact .pure _
    split
    swap; · exact .pure _
    refine (h.near.hsh _).bind fun _ => ?_
    split_ifs
    exacts [.pure _, .pure _, (h.near.hsh _).map _]
  verify k t x y := by
    change SameLaw _ _ (Leak.verify W k t x y)
    unfold Leak.verify; split
    swap; · exact .pure _
    refine (Near.lift (h.near.hsh _)).bind fun r => ?_
    split
    exacts [(h.wPrf ..).bind fun _ => .pure _, .pure _]
  upkeep k b := (h.loadSk _).bind fun l => by
    split
    exacts [(h.keyGenL hL n _).bind fun _ => .pure _, .pure _]

omit hL
variable (Good : P.PkWit → Prop)

theorem clientSimL : (Leak.clientSim L W Good).Stable H H' where
  start k t l := by
    simp only [Leak.clientSim]; split
    swap; · exact .pure _
    split
    · exact .pure _
    refine (SameLaw.liftR (Near.lift ((h.near.hsh _).bind fun r => ?_))).map _
    split
    swap; · exact .pure _
    exact (SameLaw.coin _).bind fun _ =>
      (Near.liftCl (same_firstL (fun _ => (attemptL n ..).map _) _)).bind fun _ => .pure _
  finish st r := ((h.clientSim Good).finish st r).map _
  fn := (h.clientSim Good).fn

omit n

theorem afterTag (r t m l) : SameLaw H H' (Leak.afterTag W r t m l) := by
  unfold Leak.afterTag; split
  exacts [(SameLaw.liftR (Near.lift (h.near.hsh _))).map _, .pure _]

theorem lastL : (Leak.lastT L W Good).Stable H H' where
  name := (h.lastT Good).name
  point := (h.lastT Good).point
  permit _ _ _ := h.afterTag ..
  verdict r t m k b := by
    simp only [Leak.lastT]; split
    exacts [(h.afterTag ..).map _, .pure _]

end Alike
end Final
end Sylvanite
