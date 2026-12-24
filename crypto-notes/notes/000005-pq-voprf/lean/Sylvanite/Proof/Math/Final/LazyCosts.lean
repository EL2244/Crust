import Sylvanite.Spec.Suite
import Sylvanite.Spec.Lemmas.Math.Final.LazyCosts
import Sylvanite.Proof.Math.Final.LazyCount
import Sylvanite.Proof.Math.Final.Core
import Sylvanite.Spec.Final.Lazy
import Sylvanite.Proof.Math.Protocol.WireTheorems
/-! How many strings the parties of `lazy` hash, how long these are, and which they avoid. -/
namespace Sylvanite.Final
open Sylvanite.Comp hiding pure
open Suite Seeding Nizk Bridge Hash Consts

/-! ### Reading strings -/

theorem askUsed_cost {v : Bytes → ℕ} {b : Bytes} {n} (h : Used b → v b ≤ n) : (askUsed b).Cost v n := by
  unfold askUsed; split
  exacts [(Cost.ask _).mono (h ‹_›), .pure ..]

theorem askBlocks_cost {v : Bytes → ℕ} {s : ℕ → Bytes} {a} (h : ∀ j, Used (s j) → v (s j) ≤ a) (n) :
    (askBlocks s n).Cost v (n * a) := by
  induction n with
  | zero => exact .pure ..
  | succ n ih => exact ih.bind' (fun _ => (askUsed_cost (h n)).map _) (by ring_nf; rfl)

/-- The strings of a nonce. -/
abbrev nonceStr (dom : ℕ) (h : Digest) (nonce j : ℕ) : Bytes :=
  streamIn (tag (dom + 6) 0) h (BitVec.ofNat 64 nonce) (BitVec.ofNat 64 j)

theorem askNonce_cost {v : Bytes → ℕ} {B dom g h n a}
    (hv : ∀ j, Used (nonceStr dom h n j) → v (nonceStr dom h n j) ≤ a) :
    (askNonce B dom g h n).Cost v (num(nonceBlocks + 1) * a) := by
  refine (askUsed_cost (hv 0)).bind' (m := num(nonceBlocks) * a) (fun b => ?_) (by omega)
  dsimp only
  split
  · exact (askBlocks_cost hv num(nonceBlocks)).bind (m := 0) fun _ => .pure ..
  · exact .pure ..

section
variable {Q : Type} {R : Q → Type} (β : Bridge Bytes Block Q R)

theorem readList_used {v : Bytes → ℕ} {a} (q : Q) (is : List (β.I q))
    (h : ∀ i ∈ is, Used (β.enc ⟨q, i⟩) → v (β.enc ⟨q, i⟩) ≤ a) :
    ((β.readList q is).subst askUsed).Cost v (is.length * a) := by
  induction is with
  | nil => exact .pure ..
  | cons i is ih =>
    rw [readList, subst_query]
    refine (askUsed_cost (h i (by simp))).bind' (m := is.length * a) (fun b => ?_)
      (by simp [Nat.add_mul, add_comm])
    rw [subst_map]; exact (ih fun j hj => h j (by simp [hj])).map _

theorem read_used {v : Bytes → ℕ} {a} (q : Q) (h : ∀ i, Used (β.enc ⟨q, i⟩) → v (β.enc ⟨q, i⟩) ≤ a) :
    ((β.read q).subst askUsed).Cost v (Nat.card (β.I q) * a) := by
  rw [Bridge.read, subst_map]
  refine Cost.map ((readList_used β q _ fun i _ => h i).mono ?_) _
  simp [Nat.card_eq_fintype_card]

theorem read_count (q : Q) {n} (h : Nat.card (β.I q) ≤ n) : ((β.read q).subst askUsed).QBound n :=
  (read_used β (a := 1) q fun _ _ => le_rfl).mono (by omega)

end

/-- A nonce that fails the grinding test costs one string. -/
theorem findNonce_asks {St Wit Coins Msg Part Leaf : Type} {B dom g : ℕ} (hB : B ≠ 0)
    (P : Iop St Wit Coins Msg Part Leaf (Raw B)) (hg : P.grind = Raw.grind g)
    {ι : ∀ q, Comp Bytes (RB Bytes Block) (Ans St Msg Leaf Digest (Raw B) q)}
    (hι : ∀ h n, ι (.inr (.query h n)) = askNonce B dom g h n) (h r s) :
    Asks ι (P.findNonce romOracle h r s) (r + num(nonceBlocks)) := by
  induction r generalizing s with
  | zero => exact .pure ..
  | succ r ih =>
    unfold Asks
    rw [Iop.findNonce, Comp.subst_bind, show (romOracle.xof (.query h s)).subst ι = _ from
      (subst_ask ..).trans (hι h s), askNonce, bind_assoc]
    refine (askUsed_cost (n := 1) fun _ => le_rfl).bind' (m := r + num(nonceBlocks)) (fun b => ?_) (by omega)
    have e : ∀ f : ℕ → Block, P.grind (fun _ j => Function.update f 0 b j) =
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
      exact ih _

variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P}

section
variable (β : Bridge Bytes Block (C.seeding (proofs C.hashes c k)).Q
  (C.seeding (proofs C.hashes c k)).R)

/-- A typed query is a nonce's stream or is read class by class. -/
theorem lazyRead_cases (q) : (∃ B sys g h n, (sys = 0x40 ∨ sys = 0x80) ∧
      ∀ v m, (askNonce B (domOf C sys) g h n).Cost v m → (lazyRead β (.inr q)).Cost v m) ∨
    lazyRead β (.inr q) = (β.read q).subst askUsed := by
  rcases q with (q | (q | q) | (q | q)) | q
  · exact .inr rfl
  · exact .inr rfl
  · cases q
    exacts [.inr rfl, .inl ⟨_, _, _, _, _, .inl rfl, fun _ _ h => h⟩]
  · exact .inr rfl
  · cases q
    exacts [.inr rfl, .inl ⟨_, _, _, _, _, .inr rfl, fun _ _ h => h⟩]
  · exact .inr rfl

/-- Typed queries are answered from used strings only. -/
theorem lazyRead_unused {v : Bytes → ℕ} (hv : ∀ b, Used b → v b = 0) (q) :
    (lazyRead β (.inr q)).Cost v 0 := by
  rcases lazyRead_cases β q with ⟨_, _, _, _, _, -, h⟩ | h
  · exact h _ _ (askNonce_cost (a := 0) fun _ u => (hv _ u).le)
  · exact h ▸ read_used β (a := 0) q fun _ u => (hv _ u).le

end

/-! ### Counts -/

/-- Strings per attempt of a prover and per run of a verifier, for `n` rounds. -/
def provePrice (logN n B : ℕ) : ℕ := 2 * 2 ^ logN + n * (2 * B + 1) + (2 ^ 32 + num(nonceBlocks)) + 1
def verifyPrice (logN n B l : ℕ) : ℕ := n * (2 * B + 1) + l * (logN + 1) + num(nonceBlocks + 1) + 2

theorem iop_prices {St Wit Coins Msg Part Leaf : Type} {B dom g l : ℕ} (hB : B ≠ 0)
    (T : Iop St Wit Coins Msg Part Leaf (Raw B)) (hg : T.grind = Raw.grind g)
    (hm : T.maxNonce = 2 ^ 32) (hl : ∀ x S, T.pos x = some S → S.length ≤ l)
    {ι : ∀ q, Comp Bytes (RB Bytes Block) (Ans St Msg Leaf Digest (Raw B) q)}
    (h1 : ∀ q, (ι (.inl q)).QBound 1) (h2 : ∀ i d, (ι (.inr (.chal i d))).QBound (2 * B))
    (h3 : ∀ h n, ι (.inr (.query h n)) = askNonce B dom g h n) :
    (∀ st w r, Asks ι (T.prove romOracle st w r) (provePrice T.logN T.n B)) ∧
    ∀ st π, Asks ι (if π.msgs.length = T.n then T.verify romOracle st π else pure false)
      (verifyPrice T.logN T.n B l) := by
  refine ⟨fun st w r => weighted_prove (G := gradedAsks ι) (O := romOracle) (fun q => Asks.ask (h1 q))
    (fun i d => Asks.ask (h2 i d)) T (fun d => hm ▸ findNonce_asks hB T hg h3 d _ 0) ..,
    fun st π => ?_⟩
  split
  · rename_i e
    refine Asks.mono (weighted_verify (G := gradedAsks ι) (O := romOracle) (b := num(nonceBlocks + 1)) (fun q => Asks.ask (h1 q))
      (fun i d => Asks.ask (h2 i d)) T (fun d n => Asks.ask ?_) hl st π) (by rw [e]; rfl)
    exact h3 d n ▸ askNonce_cost (a := 1) fun _ _ => le_rfl
  · exact .pure ..

section
variable (h : C.Fits) (f : ProofFits c k)

theorem lazy_count (q) {n}
    (e : lazyRead (bridge h (proofBytes h f)) (.inr q) =
      ((bridge h (proofBytes h f)).read q).subst askUsed)
    {I : Type} (e' : (bridge h (proofBytes h f)).I q = I) (hn : Nat.card I ≤ n) :
    (lazyRead (bridge h (proofBytes h f)) (.inr q)).QBound n := e ▸ read_count _ q (e' ▸ hn)

theorem card_unit : Nat.card Unit ≤ 1 := by simp

open Classical in
theorem lazy_cl (key : P.FullKey) :
    let ι := onCl (Z := C.seeded c k) fun q => lazyRead (bridge h (proofBytes h f)) (.inr q)
    (∀ st w y r, Asks ι ((C.seeded c k).proveCl st key w y r) (provePrice c.logN (c.μ + 3) c.B)) ∧
    ∀ st π, Asks ι ((C.full c k).cl.verify st key π) (verifyPrice c.logN (c.μ + 3) c.B c.l) := by
  intro ι
  have := iop_prices (ι := ι) (dom := domOf C 0x40) f.Bc ((c.tail C.hashes).iop.comap (·, key))
    rfl rfl (fun _ _ e => (Sampler.run_queries e).2.2.le)
    (fun q => lazy_count h f (.inl (.inr (.inl (.inl q)))) rfl rfl card_unit)
    (fun i d => lazy_count h f (.inl (.inr (.inl (.inr (.chal i d))))) rfl
      (I := Fin 2 × Fin c.B) rfl (by simp)) fun _ _ => rfl
  exact ⟨fun st w y r => this.1 st _ r, this.2⟩

open Classical in
theorem lazy_pk (A : P.MatA) :
    let ι := onPk (Z := C.seeded c k) fun q => lazyRead (bridge h (proofBytes h f)) (.inr q)
    (∀ st w y r, Asks ι ((C.seeded c k).provePk st A w y r) (provePrice k.logD 3 k.B)) ∧
    ∀ st π, Asks ι ((C.full c k).pk.verify st A π) (verifyPrice k.logD 3 k.B k.l) := by
  intro ι
  have := iop_prices (ι := ι) (dom := domOf C 0x80) f.Bk ((k.tail C.hashes).iop.comap (·, A))
    rfl rfl (fun _ _ e => (Sampler.run_queries e).2.2.le)
    (fun q => lazy_count h f (.inl (.inr (.inr (.inl q)))) rfl rfl card_unit)
    (fun i d => lazy_count h f (.inl (.inr (.inr (.inr (.chal i d))))) rfl
      (I := Fin 2 × Fin k.B) rfl (by simp)) fun _ _ => rfl
  exact ⟨fun st w y r => this.1 st _ r, this.2⟩

theorem lazy_prices :
    Prices (Z := C.seeded c k) (fun q => lazyRead (bridge h (proofBytes h f)) (.inr q))
    (P.n * P.n * C.B) (P.e * 64 + 1) (1 + (8 + P.e) * C.B) ((4 + (4 + P.e) * P.G) * C.B)
    (provePrice c.logN (c.μ + 3) c.B) (verifyPrice c.logN (c.μ + 3) c.B c.l)
    (provePrice k.logD 3 k.B) (verifyPrice k.logD 3 k.B k.l) where
  expA _ := lazy_count h f _ rfl (I := (Fin P.n × Fin P.n) × Fin C.B) rfl (by simp)
  ht _ _ := lazy_count h f _ rfl (I := Option (Fin P.e × Fin 64)) rfl (by simp)
  h1 _ _ _ := lazy_count h f _ rfl rfl card_unit
  hc _ _ _ _ _ := lazy_count h f _ rfl rfl card_unit
  h2 _ _ _ _ := lazy_count h f _ rfl rfl card_unit
  kid0 _ _ := lazy_count h f _ rfl rfl card_unit
  kid1 _ := lazy_count h f _ rfl rfl card_unit
  kid2 _ := lazy_count h f _ rfl rfl card_unit
  kseed _ _ := lazy_count h f _ rfl rfl card_unit
  hedge _ _ _ _ := lazy_count h f _ rfl rfl card_unit
  bseed _ _ := lazy_count h f _ rfl rfl card_unit
  ktape _ := lazy_count h f _ rfl (I := Unit ⊕ KeyId P × Fin C.B) rfl (by simp; ring_nf; rfl)
  btape _ := lazy_count h f _ rfl (I := BlindId P × Fin C.B) rfl (by simp; ring_nf; rfl)
  proveCl st key := (lazy_cl h f key).1 st
  prove st key w y := (Asks.coin _).bind ((lazy_cl h f key).1 st w y) (zero_add _).le
  verifyCl st key := (lazy_cl h f key).2 st
  provePk st A := (lazy_pk h f A).1 st
  verifyPk st A := (lazy_pk h f A).2 st
end

section
variable {N : Proofs P C.hashes} {ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C N q)}
  {aA aT aK aB cp cv cpk cvk : ℕ}

theorem asks_liftR {α} {p : (C.seeding N).M α} {n} (h : Asks (fun q => ι (.inr q)) p n) :
    Asks ι (liftR p) n := by
  refine .subst ?_
  convert h using 2
  exact subst_ask ..

variable (p : Prices (Z := C.seeding N) (fun q => ι (.inr q)) aA aT aK aB cp cv cpk cvk)
  (hs : ∀ b, (ι (.inl b)).QBound 1) (W : (C.suite N).Codec) (Good : P.PkWit → Prop)
include p

theorem asks_keyFn (ck δ t x) : Asks (fun q => ι (.inr q)) (keyFn W Good ck δ t x) (aT + 2) := by
  unfold keyFn; split
  swap; · exact .pure ..
  refine asks_lift (.bind (m := 2) (p.hHt ..) (fun r => ?_) le_rfl)
  split
  swap; · exact .pure ..
  refine .bind (m := 1) (p.hH1 ..) (fun r => ?_) le_rfl
  dsimp only
  split_ifs
  exacts [.pure .., (p.hH2 ..).map _]

include hs in
/-- The counts of a scheme whose typed queries have these prices. -/
theorem costs_of_prices : ((typed W (attempts W) Good).lower ι).Costs ((clientSim W Good).lower ι)
    (P.keyTries * (1 + aK + aA + cpk + 3) + 1) (aA + cvk + 3)
    (1 + aT + P.nMain + P.blindTries * (1 + aB + cp)) (aT + cv + 1) (1 + P.nMain) (aT + 2) where
  derive m l := ((Asks.ask (hs _)).map _).map _
  keyGen s := by
    show Asks ι (match Function.partialInv encD s with | none => _ | some s => _) _
    split
    · exact .pure ..
    refine asks_liftR (.bind (m := 1) ((p.keyGen _).map _) ?_ le_rfl)
    rintro ⟨l, _ | ⟨a, k⟩⟩
    exacts [.pure .., .bind (asks_extra (p.kid2 _)) (fun _ => .pure _ 0) le_rfl]
  upkeep _ := Cost.pure ..
  validate _ _ := (asks_liftR ((p.wValidate W _).map _)).map _
  shorten b := by
    show Asks ι ((typed W (attempts W) Good).shorten b) _
    dsimp only [typed]
    split
    · exact .pure ..
    refine .bind (m := 1) (asks_liftR (asks_lift (p.hExpA _))) (fun r => ?_) (by omega)
    split
    exacts [((Asks.ask (hs _)).map _).map _, .pure ..]
  stored sh _ := by
    refine (asks_liftR (Asks.map (c := loadShort C N sh) ?_ _)).map _
    unfold loadShort; split
    · exact .pure ..
    refine .bind (m := 2) (asks_lift (p.hExpA _)) (fun r => ?_) (by omega)
    split
    exacts [.bind (p.kidFrom ..) (fun _ => .pure _ 0) le_rfl, .pure ..]
  blind _ _ _ := (Asks.coin _).bind (fun _ => (asks_liftR (p.wBlind W ..)).map _) (zero_add _).le
  start ck t l := by
    show Asks ι ((clientSim W Good).start ck t l) _
    dsimp only [clientSim]
    split
    · split_ifs
      · exact .pure ..
      · refine ((asks_liftR (asks_lift (p.dummyBlind ..))).map _).mono ?_
        show aT + P.blindTries * cp ≤ _
        have : P.blindTries * cp ≤ P.blindTries * (1 + aB + cp) := Nat.mul_le_mul_left _ (by omega)
        omega
    · exact .pure ..
  blindEval _ _ _ := asks_liftR ((p.wEvaluate W ..).map _)
  finalize
    | none, _ => .pure ..
    | some _, _ => (asks_liftR ((p.wFinalize W ..).map _)).map _
  finish
    | none, _ => .pure ..
    | some (kid, t, ct, z), r => by
      show Asks ι ((clientSim W Good).finish (some (kid, t, ct, z)) r) _
      dsimp only [clientSim]
      split
      exacts [.pure .., ((asks_liftR (asks_lift (p.simAccept ..))).map _).mono (by omega)]
  evaluate _ _ _ := (asks_liftR ((p.wPrf W ..).map _)).map _
  verify _ _ _ _ := asks_liftR ((p.wPrf W ..).map _)
  xfn _ _ _ _ := asks_liftR (asks_keyFn p ..)
  fn _ _ _ _ := asks_liftR (.bind (p.wValidate W _) (fun o => by
    cases o; exacts [.pure .., asks_keyFn p ..]) le_rfl)
end

private theorem Scheme.Costs.raise {Q R Leak} {S : Scheme Q R Leak} {X : S.ClientSim}
    {a₁ a₂ a₃ a₄ a₅ a₆ b₁ b₂ b₃ b₄ b₅ b₆ : ℕ} (h : S.Costs X a₁ a₂ a₃ a₄ a₅ a₆) (h₁ : a₁ ≤ b₁)
    (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃) (h₄ : a₄ ≤ b₄) (h₅ : a₅ ≤ b₅) (h₆ : a₆ ≤ b₆) :
    S.Costs X b₁ b₂ b₃ b₄ b₅ b₆ :=
  ⟨h.derive, fun _ => (h.keyGen _).mono h₁, fun _ => (h.upkeep _).mono h₁,
    fun _ _ => (h.validate ..).mono h₂, fun _ => (h.shorten _).mono h₂,
    fun _ _ => (h.stored ..).mono h₂, fun _ _ _ => (h.blind ..).mono h₃,
    fun _ _ _ => (h.start ..).mono h₃, fun _ _ _ => (h.blindEval ..).mono h₄,
    fun _ _ => (h.finalize ..).mono h₅, fun _ _ => (h.finish ..).mono h₅,
    fun _ _ _ => (h.evaluate ..).mono h₆, fun _ _ _ _ => (h.verify ..).mono h₆,
    fun _ _ _ _ => (h.xfn ..).mono h₆, fun _ _ _ _ => (h.fn ..).mono (by omega)⟩

/-- Strings per KeyGen, key load, Blind, BlindEvaluate, Finalize and evaluation. -/
theorem lazy_costs_le (z : LazySizes C c k) {h : C.Fits} {f : ProofFits c k} (W Good) :
    (lazy (bridge h (proofBytes h f)) W (attempts W) Good).Costs
      ((clientSim W Good).lower (lazyRead (bridge h (proofBytes h f))))
      (2 ^ 41) (2 ^ 30) (2 ^ 38) (2 ^ 23) 32 67 := by
  obtain ⟨kB, cB, B, n, G, main, ⟨bt, kt⟩, ⟨c1, c2, c3⟩, k1, k2⟩ := z
  have e := h.e
  have a1 : P.n * P.n * C.B ≤ 81 * 2 ^ 20 := Nat.mul_le_mul n B
  have a2 : (8 + P.e) * C.B ≤ 9 * 2 ^ 20 := Nat.mul_le_mul (by omega) B
  have a3 : (4 + (4 + P.e) * P.G) * C.B ≤ (4 + 5 * 4) * 2 ^ 20 :=
    Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul (by omega) G) _) B
  have a4 : (c.μ + 3) * (2 * c.B + 1) ≤ 12 * (2 * 2 ^ 18 + 1) := Nat.mul_le_mul (by omega) (by omega)
  refine (costs_of_prices (lazy_prices h f) (fun _ => Cost.ask _) W Good).raise
    ((Nat.add_le_add_right (Nat.mul_le_mul kt (?_ : _ ≤ 2 ^ 33 - 1)) 1).trans (by norm_num)) ?_
    ((Nat.add_le_add (?_ : _ ≤ 100) (Nat.mul_le_mul bt (?_ : _ ≤ 2 ^ 33 - 100))).trans (by norm_num))
    ?_ ?_ ?_ <;> (try simp only [provePrice, verifyPrice]) <;> omega

/-! ### Lengths -/

/-- Weight one on strings of at least `n` bytes. -/
def wLong (n : ℕ) (b : Bytes) : ℕ := if n ≤ b.length then 1 else 0

section
variable (β : Bridge Bytes Block (C.seeding (proofs C.hashes c k)).Q
  (C.seeding (proofs C.hashes c k)).R)

/-- A program hashes no longer strings than it asks for itself, or than 2^22 bytes. -/
theorem lazy_short {α n} (hn : 2 ^ 22 ≤ n)
    {p : Comp (TQ C (proofs C.hashes c k)) (TR C (proofs C.hashes c k)) α}
    (h : p.Cost (Sum.elim (wLong n) fun _ => 0) 0) : (p.subst (lazyRead β)).Cost (wLong n) 0 := by
  refine Cost.subst ?_ h
  rintro (b | q)
  · exact Cost.ask _
  · exact lazyRead_unused β (fun b u => if_neg (by have := u.2; omega)) q

theorem length_deriveIn (m l : Bytes) : (deriveIn C m l).length = 32 + m.length + l.length := by
  have : "Sylvanite-v1-DeriveKey".toList.length = 22 := by decide +kernel
  unfold deriveIn
  generalize "Sylvanite-v1-DeriveKey".toList = d at this
  simp [this]; omega

theorem hashStr_long {N : Proofs P C.hashes} {b : Bytes} {n} (h : b.length < n) :
    (hashStr (N := N) b).Cost (Sum.elim (wLong n) fun _ => 0) 0 :=
  Cost.map ((Cost.ask (w := Sum.elim (wLong n) fun _ => 0) (R := TR C N) (.inl b)).mono
    (le_of_eq (if_neg h.not_ge))) _

variable {Leak : Type} (W) (Y : Parties C (proofs C.hashes c k) Leak) (Good : P.PkWit → Prop)

/-- Every call hashes strings below 2^22 bytes only; `derive` hashes its arguments and 32 bytes. -/
structure ShortCalls (S : Scheme Bytes (RB Bytes Block) Leak) : Prop where
  derive : ∀ m l, (S.derive m l).Cost (wLong (33 + m.length + l.length)) 0
  keyGen : ∀ s, (S.keyGen s).Cost (wLong (2 ^ 22)) 0
  blindEval : ∀ k t r, (S.blindEval k t r).Cost (wLong (2 ^ 22)) 0
  evaluate : ∀ k t x, (S.evaluate k t x).Cost (wLong (2 ^ 22)) 0
  verify : ∀ k t x y, (S.verify k t x y).Cost (wLong (2 ^ 22)) 0
  upkeep : ∀ k, (S.upkeep k).Cost (wLong (2 ^ 22)) 0
  validate : ∀ pk r, (S.validate pk r).Cost (wLong (2 ^ 22)) 0
  shorten : ∀ pk, (S.shorten pk).Cost (wLong (2 ^ 22)) 0
  stored : ∀ sh r, (S.stored sh r).Cost (wLong (2 ^ 22)) 0
  blind : ∀ k t xs, (S.blind k t xs).Cost (wLong (2 ^ 22)) 0
  finalize : ∀ st r, (S.finalize st r).Cost (wLong (2 ^ 22)) 0
  fn : ∀ pk r t x, (S.fn pk r t x).Cost (wLong (2 ^ 22)) 0

theorem lazy_shortCalls : ShortCalls (lazy β W Y Good) := by
  have r : ∀ {α} (p : (C.seeding (proofs C.hashes c k)).M α),
      (liftR p : Comp (TQ C _) (TR C _) α).Cost (Sum.elim (wLong (2 ^ 22)) fun _ => 0) 0 :=
    fun p => Cost.liftR (Cost.zero p)
  refine ⟨fun m l => ?_, fun s => lazy_short β le_rfl ?_, fun _ _ _ => lazy_short β le_rfl (r _),
    fun _ _ _ => lazy_short β le_rfl ((r _).map _), fun _ _ _ _ => lazy_short β le_rfl (r _),
    fun _ => lazy_short β le_rfl ((r _).map _), fun _ _ => lazy_short β le_rfl ((r _).map _),
    fun b => lazy_short β le_rfl ?_, fun _ _ => lazy_short β le_rfl ((r _).map _),
    fun _ _ _ => lazy_short β le_rfl ((Cost.coin _ 0).bind (m := 0) fun _ => (r _).map _),
    fun st _ => lazy_short β le_rfl ?_, fun _ _ _ _ => lazy_short β le_rfl (r _)⟩
  · show ((encD <$> hashStr (deriveIn C m l)).subst (lazyRead β)).Cost _ _
    rw [hashStr, subst_map, subst_map, subst_ask]
    refine (((Cost.ask (R := RB Bytes Block) (deriveIn C m l)).mono (le_of_eq (if_neg ?_))).map _).map _
    rw [length_deriveIn]; omega
  · dsimp only [typed]; split
    exacts [.pure .., r _]
  · dsimp only [typed]; split
    · exact .pure ..
    rename_i pk π e
    have e := partialInv_some e
    refine (r _).bind (m := 0) fun _ => ?_
    split
    · refine Cost.map (hashStr_long ?_) _
      have l := congrArg List.length e
      have : (cut b).length < 2 ^ 20 := by unfold cut; split; exacts [‹_›, by simp]
      simp [encPk, hashIn, header] at l ⊢
      omega
    · exact .pure ..
  · cases st
    exacts [.pure .., (r _).map _]
end

end Sylvanite.Final

namespace Sylvanite.Suites
open Final Nizk

protected theorem _root_.Sylvanite.SuiteId.lazy_costs (s : SuiteId) (Good) : (lazy s.bridge s.codec (attempts s.codec) Good).Costs
    ((clientSim s.codec Good).lower (lazyRead s.bridge))
    (2 ^ 41) (2 ^ 30) (2 ^ 38) (2 ^ 23) 32 67 := lazy_costs_le s.lazySizes _ _

end Sylvanite.Suites
