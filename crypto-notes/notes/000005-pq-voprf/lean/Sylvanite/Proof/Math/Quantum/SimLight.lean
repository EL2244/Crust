import Sylvanite.Proof.Math.Quantum.LazyInst
import Sylvanite.Proof.Math.Final.LazyCosts
import Sylvanite.Spec.QuantumSeek
import Sylvanite.Proof.Math.Quantum.PrfPwKey
import Sylvanite.Proof.Math.Quantum.PrfOuter
/-! The strings that the public programs and KeyGen read lazily, counted query by query. -/
set_option linter.unusedSectionVars false
namespace Sylvanite.Final
open Quantum Suite Seeding Bridge Nizk Consts
open Sylvanite.Comp hiding pure

section Spend
variable {Q α : Type} {R : Q → Type} [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

def ticks : ℕ → Comp Unit (fun _ => Unit) Unit
  | 0 => .pure ()
  | n + 1 => .query () fun _ => ticks n

/-- Makes `z q` queries and returns any answer. -/
noncomputable def spend (z : Q → ℕ) (q : Q) : Comp Unit (fun _ => Unit) (R q) :=
  ticks (z q) >>= fun _ => coin (unif R q)

theorem spend_cost {z : Q → ℕ} {q n} (h : z q ≤ n) : (spend (R := R) z q).QBound n := by
  have : ∀ m, (ticks m).QBound m := fun m => by
    induction m with
    | zero => exact .pure ..
    | succ m ih => exact Cost.query' (fun _ => ih) (by omega)
  exact (this _).bind' (m := 0) (fun _ => Cost.coin ..) h

theorem of_ticks {k : Unit → Comp Unit (fun _ => Unit) α} {m n} (h : (ticks m >>= k).QBound n) :
    m ≤ n ∧ (k ()).QBound (n - m) := by
  induction m generalizing n with
  | zero => exact ⟨Nat.zero_le _, h⟩
  | succ m ih =>
    have := Cost.of_query h
    have t := ih (this.2 ())
    exact ⟨by omega, t.2.mono (by omega)⟩

theorem Asks.cost {z : Q → ℕ} {c : Comp Q R α} {n} (h : Asks (spend z) c n) : c.Cost z n := by
  unfold Asks at h
  induction c generalizing n with
  | pure a => exact .pure ..
  | sample p k ih => exact .sample _ _ _ fun b => ih b (h.of_sample b)
  | query q k ih =>
    rw [subst_query] at h
    erw [spend, bind_assoc'] at h
    have := of_ticks h
    exact Cost.query' (fun r => ih r (this.2.of_sample r)) (by omega)
end Spend

theorem findNonce_le {St Wit Coins Msg Part Leaf X D B : Type} {RB : B → Type}
    {ι : ∀ q, Comp B RB (Ans St Msg Leaf D X q)} {b} (hq : ∀ h n, (ι (.inr (.query h n))).QBound b)
    (T : Iop St Wit Coins Msg Part Leaf X) (h r s) :
    Asks ι (T.findNonce romOracle h r s) (r * b) := by
  induction r generalizing s with
  | zero => exact .pure ..
  | succ r ih =>
    refine Asks.bind (m := r * b) (Asks.ask (hq ..)) (fun x => ?_) (by ring_nf; omega)
    split
    exacts [.pure .., ih _]

theorem iop_static {St Wit Coins Msg Part Leaf Y : Type} {RY : Y → Type} {B l : ℕ}
    (T : Iop St Wit Coins Msg Part Leaf (Raw B))
    (hm : T.maxNonce = 2 ^ 32) (hl : ∀ x S, T.pos x = some S → S.length ≤ l)
    {ι : ∀ q, Comp Y RY (Ans St Msg Leaf Digest (Raw B) q)}
    (h1 : ∀ q, (ι (.inl q)).QBound 1) (h2 : ∀ i d, (ι (.inr (.chal i d))).QBound (2 * B))
    (h3 : ∀ h n, (ι (.inr (.query h n))).QBound num(nonceBlocks + 1)) :
    (∀ st w r, Asks ι (T.prove romOracle st w r) (provePrice T.logN T.n B + num(nonceBlocks) * 2 ^ 32)) ∧
    ∀ st π, Asks ι (if π.msgs.length = T.n then T.verify romOracle st π else pure false)
      (verifyPrice T.logN T.n B l) := by
  refine ⟨fun st w r => Asks.mono (weighted_prove (G := gradedAsks ι) (O := romOracle)
    (b := 2 ^ 32 * num(nonceBlocks + 1)) (fun q => Asks.ask (h1 q)) (fun i d => Asks.ask (h2 i d)) T
    (fun d => hm ▸ findNonce_le h3 T d _ 0) ..) (by simp only [provePrice]; omega), fun st π => ?_⟩
  split
  · rename_i e
    exact Asks.mono (weighted_verify (G := gradedAsks ι) (O := romOracle) (b := num(nonceBlocks + 1))
      (fun q => Asks.ask (h1 q)) (fun i d => Asks.ask (h2 i d)) T (fun d n => Asks.ask (h3 d n)) hl st π)
      (by rw [e]; rfl)
  · exact .pure ..

variable {P : Params} {C : Consts P}

/-- KeyGen in strings, and the public programs at the weights `sz`. -/
structure Setting.Light {N : Proofs P C.hashes} (T : Setting C N)
    (ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q))
    (sz : (C.seeding N).Q → ℕ) : Prop where
  key : ((QPrf.mk₂ T).subst (QPrf.via₂ ρ)).QBound (2 ^ 42)
  validate : ∀ pk r, (T.sch.validate pk r).Cost (Sum.elim (fun _ => 1) sz) (2 ^ 30)
  start : ∀ k t l, (T.sim.start k t l).Cost (Sum.elim (fun _ => 1) sz) (7 * 2 ^ 43)
  finish : ∀ st r, (T.sim.finish st r).Cost (Sum.elim (fun _ => 1) sz) 1
  reply : ∀ st, ((echo T.W T.Good).reply st).Cost (Sum.elim (fun _ => 1) sz) 1
  again : ∀ pk t r r', ((echo T.W T.Good).again pk t r r').Cost (Sum.elim (fun _ => 1) sz) (2 ^ 31)

variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P}
  (h : C.Fits) (f : ProofFits c k)

theorem size_le (q) {n} (e : lazySize (bridge h (proofBytes h f)) q =
    Fintype.card ((bridge h (proofBytes h f)).I q)) {I : Type}
    (e' : (bridge h (proofBytes h f)).I q = I) (hn : Nat.card I ≤ n) :
    (spend (R := (C.seeded c k).R) (lazySize (bridge h (proofBytes h f))) q).QBound n :=
  spend_cost (by rw [e, ← Nat.card_eq_fintype_card, e']; exact hn)

open Classical in
theorem static_prices :
    Prices (Z := C.seeded c k) (spend (lazySize (bridge h (proofBytes h f))))
    (P.n * P.n * C.B) (P.e * 64 + 1) (1 + (8 + P.e) * C.B) ((4 + (4 + P.e) * P.G) * C.B)
    (provePrice c.logN (c.μ + 3) c.B + num(nonceBlocks) * 2 ^ 32) (verifyPrice c.logN (c.μ + 3) c.B c.l)
    (provePrice k.logD 3 k.B + num(nonceBlocks) * 2 ^ 32) (verifyPrice k.logD 3 k.B k.l) := by
  have cl := fun key : P.FullKey => iop_static
    (ι := onCl (Z := C.seeded c k) (spend (lazySize (bridge h (proofBytes h f)))))
    ((c.tail C.hashes).iop.comap (·, key)) rfl (fun _ _ e => (Sampler.run_queries e).2.2.le)
    (fun q => size_le h f (.inl (.inr (.inl (.inl q)))) rfl rfl card_unit)
    (fun i d => size_le h f (.inl (.inr (.inl (.inr (.chal i d))))) rfl
      (I := Fin 2 × Fin c.B) rfl (by simp)) fun _ _ => spend_cost le_rfl
  have pk := fun A : P.MatA => iop_static
    (ι := onPk (Z := C.seeded c k) (spend (lazySize (bridge h (proofBytes h f)))))
    ((k.tail C.hashes).iop.comap (·, A)) rfl (fun _ _ e => (Sampler.run_queries e).2.2.le)
    (fun q => size_le h f (.inl (.inr (.inr (.inl q)))) rfl rfl card_unit)
    (fun i d => size_le h f (.inl (.inr (.inr (.inr (.chal i d))))) rfl
      (I := Fin 2 × Fin k.B) rfl (by simp)) fun _ _ => spend_cost le_rfl
  exact {
    expA _ := size_le h f _ rfl (I := (Fin P.n × Fin P.n) × Fin C.B) rfl (by simp)
    ht _ _ := size_le h f _ rfl (I := Option (Fin P.e × Fin 64)) rfl (by simp)
    h1 _ _ _ := size_le h f _ rfl rfl card_unit
    hc _ _ _ _ _ := size_le h f _ rfl rfl card_unit
    h2 _ _ _ _ := size_le h f _ rfl rfl card_unit
    kid0 _ _ := size_le h f _ rfl rfl card_unit
    kid1 _ := size_le h f _ rfl rfl card_unit
    kid2 _ := size_le h f _ rfl rfl card_unit
    kseed _ _ := size_le h f _ rfl rfl card_unit
    hedge _ _ _ _ := size_le h f _ rfl rfl card_unit
    bseed _ _ := size_le h f _ rfl rfl card_unit
    ktape _ := size_le h f _ rfl (I := Unit ⊕ KeyId P × Fin C.B) rfl (by simp; ring_nf; rfl)
    btape _ := size_le h f _ rfl (I := BlindId P × Fin C.B) rfl (by simp; ring_nf; rfl)
    proveCl st key w y r := (cl key).1 st _ r
    prove st key w y := (Asks.coin _).bind (fun r => (cl key).1 st _ r) (zero_add _).le
    verifyCl st key := (cl key).2 st
    provePk st A w y r := (pk A).1 st _ r
    verifyPk st A := (pk A).2 st }

/-- The prices when the client proof's queries are answered without reading. -/
theorem Prices.noCl {N : Proofs P C.hashes}
    {ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q)}
    {aA aT aK aB cp cv cpk cvk} (p : Prices ρ aA aT aK aB cp cv cpk cvk) :
    Prices (Z := C.seeding N) (fun q => (QPrf.ask₂ C N (.inr q)).subst (QPrf.via₂ ρ))
      aA aT aK aB 0 0 cpk cvk := by
  have e : ∀ q, ((ask (R := QPrf.R₂ C N) q).subst (QPrf.via₂ ρ)) = QPrf.via₂ ρ q := fun _ => subst_ask ..
  have z : ∀ {α} (c : Comp _ (C.suite N).cl.R α), Asks (onCl (Z := C.seeding N)
      fun q => (QPrf.ask₂ C N (.inr q)).subst (QPrf.via₂ ρ)) c 0 := fun c =>
    Cost.subst (w := fun _ => 0) (fun _ => .pure ..) (Cost.zero _)
  have k : (onPk (Z := C.seeding N) fun q => (QPrf.ask₂ C N (.inr q)).subst (QPrf.via₂ ρ)) = onPk ρ :=
    funext fun _ => e _
  exact ⟨fun _ => e _ ▸ p.expA _, fun _ _ => e _ ▸ p.ht .., fun _ _ _ => e _ ▸ p.h1 ..,
    fun _ _ _ _ _ => e _ ▸ p.hc .., fun _ _ _ _ => e _ ▸ p.h2 .., fun _ _ => e _ ▸ p.kid0 ..,
    fun _ => e _ ▸ p.kid1 _, fun _ => e _ ▸ p.kid2 _, fun _ _ => e _ ▸ p.kseed ..,
    fun _ _ _ _ => e _ ▸ p.hedge .., fun _ _ => e _ ▸ p.bseed .., fun _ => e _ ▸ p.ktape _,
    fun _ => e _ ▸ p.btape _, fun _ _ _ _ _ => z _, fun _ _ _ _ => z _, fun _ _ _ => z _,
    k ▸ p.provePk, k ▸ p.verifyPk⟩

theorem light_lazy (z : LazySizes C c k) {T : Setting C (proofs C.hashes c k)}
    (eβ : T.β = bridge h (proofBytes h f)) : T.Light (lazyTyped T.β) (lazySize T.β) := by
  obtain ⟨kB, cB, B, n, G, main, ⟨bt, kt⟩, ⟨c1, c2, c3⟩, k1, k2⟩ := z
  have e := h.e
  have a1 : P.n * P.n * C.B ≤ 81 * 2 ^ 20 := Nat.mul_le_mul n B
  have a2 : (8 + P.e) * C.B ≤ 9 * 2 ^ 20 := Nat.mul_le_mul (by omega) B
  have a4 : (c.μ + 3) * (2 * c.B + 1) ≤ 12 * (2 * 2 ^ 18 + 1) := Nat.mul_le_mul (by omega) (by omega)
  have p := static_prices h f
  have p' := (lazy_prices h f).noCl
  rw [eβ]
  have up : ∀ {α n} {x : (C.seeded c k).M α},
      Asks (spend (lazySize (bridge h (proofBytes h f)))) x n → (liftR x : Comp (TQ C _) (TR C _) _).Cost
        (Sum.elim (fun _ => 1) (lazySize (bridge h (proofBytes h f)))) n := fun a => Cost.liftR a.cost
  refine ⟨?_, fun _ _ => ((up ((p.wValidate T.W _).map _)).map _).mono ?_, fun ck t l => ?_, ?_, ?_,
    fun pk t r resp => ((up ?_).map _)⟩
  · unfold QPrf.mk₂
    erw [subst_subst]
    refine Asks.bind (n := 0) (m := 2 ^ 42) (.coin _) (fun s => ?_) le_rfl
    show Asks _ (match Function.partialInv encD s with | none => _ | some s => _) _
    split
    · exact .pure ..
    refine Asks.subst ?_
    simp only [subst_ask]
    refine .bind (m := 1) ((p'.keyGen _).map _) ?_ ((Nat.add_le_add_right (Nat.mul_le_mul kt
      (?_ : _ ≤ 2 ^ 33)) 1).trans (by norm_num))
    · rintro ⟨l, _ | ⟨a, k⟩⟩
      exacts [.pure .., .bind (asks_extra (p'.kid2 _)) (fun _ => .pure _ 0) le_rfl]
    · simp only [provePrice]; omega
  · simp only [verifyPrice]; omega
  · dsimp only [Setting.sim, clientSim]
    split
    · split_ifs
      · exact .pure ..
      · refine ((up (asks_lift (p.dummyBlind ..))).map _).mono ((Nat.add_le_add_left
          (Nat.mul_le_mul bt (?_ : _ ≤ num(nonceBlocks + 2) * 2 ^ 32)) _).trans (by omega))
        simp only [provePrice]; omega
    · exact .pure ..
  · rintro (_ | ⟨kid, t, ct, y⟩) r
    · exact .pure ..
    dsimp only [Setting.sim, clientSim]
    split
    exacts [.pure .., (up (asks_lift (p.simAccept ..))).map _]
  · rintro (_ | ⟨kid, t, ct, y⟩)
    · exact .pure ..
    refine up ((asks_lift ?_).map _)
    unfold respond
    dsimp only
    split_ifs
    exacts [.pure .., .bind (p.hHc ..) (fun _ => .pure _ 0) le_rfl]
  · unfold again; split
    swap; · exact .pure ..
    refine .bind (m := 2 ^ 30) (p.wValidate T.W _) (fun o => ?_) (by simp only [verifyPrice]; omega)
    split
    swap; · exact .pure ..
    refine asks_lift (.bind (m := 2 ^ 29) (p.hHt ..) (fun r => ?_) (by omega))
    split
    exacts [((asks_cl (p.verifyCl ..)).map _).mono (by simp only [verifyPrice]; omega), .pure ..]

end Sylvanite.Final
