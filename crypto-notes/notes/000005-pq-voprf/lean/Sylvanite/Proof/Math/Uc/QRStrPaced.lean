import Sylvanite.Proof.Math.Uc.QRStrGen
import Sylvanite.Proof.Math.Uc.InstLazy
/-! The costs of the parties under a tariff, when their queries are answered by programs. -/
namespace Sylvanite.Final
open Sylvanite.Comp hiding pure
open Suite Seeding Nizk Merkle Bridge Hash Consts

theorem runs_forFin {X Kl α : Type} {RX : X → Type} {τ : Tariff X Kl} {m l : ℕ} {c : Fin l → Comp X RX α}
    (h : ∀ i, Runs τ none (c i) m) : Runs τ none (forFin c) (l * m) := by
  induction l with
  | zero => exact .pure ..
  | succ l ih =>
    exact (h _).bind' (m := l * m) (fun _ => (ih fun _ => h _).bind (m := 0) fun _ => .pure ..) (by ring_nf; rfl)

section
variable {Q B : Type} {R : Q → Type} {RB : B → Type} {α β Kl : Type} {τ : Tariff B Kl}

/-- `c`, with its queries answered by `ι`, costs at most `n`. -/
def Paced (τ : Tariff B Kl) (ι : ∀ q, Comp B RB (R q)) (c : Comp Q R α) (n : ℕ) : Prop :=
  Runs τ none (c.subst ι) n

namespace Paced
variable {ι : ∀ q, Comp B RB (R q)} {c : Comp Q R α} {n m k : ℕ}

theorem pure (a : α) (n) : Paced τ ι (Pure.pure a : Comp Q R α) n := Runs.pure ..
theorem coin (p : PMF α) : Paced τ ι (Comp.coin p : Comp Q R α) 0 := Runs.coin _
theorem mono (h : Paced τ ι c n) (hn : n ≤ m) : Paced τ ι c m := Runs.mono h hn
theorem bind {f : α → Comp Q R β} (h : Paced τ ι c n) (hf : ∀ a, Paced τ ι (f a) m)
    (hk : n + m ≤ k) : Paced τ ι (c >>= f) k := by
  unfold Paced; rw [Comp.subst_bind]; exact Runs.bind' h hf hk
theorem map (h : Paced τ ι c n) (f : α → β) : Paced τ ι (f <$> c) n :=
  h.bind (fun _ => pure _ 0) le_rfl
theorem ask {q : Q} (h : Runs τ none (ι q) n) : Paced τ ι (Comp.ask q) n := by
  unfold Paced; rwa [Comp.subst_ask]
theorem subst {Q' : Type} {R' : Q' → Type} {g : ∀ q, Comp Q R (R' q)} {c : Comp Q' R' α}
    (h : Paced τ (fun q => (g q).subst ι) c n) : Paced τ ι (c.subst g) n := by
  unfold Paced; rwa [Comp.subst_subst]

theorem forFin {l : ℕ} {c : Fin l → Comp Q R α} (h : ∀ i, Paced τ ι (c i) m) :
    Paced τ ι (forFin c) (l * m) := by
  unfold Paced; rw [subst_forFin]; exact runs_forFin h

theorem firstSome {T : Type} {c : T → Comp Q R (Option α)} (h : ∀ t, Paced τ ι (c t) m) (l : List T) :
    Paced τ ι (firstSome c l) (l.length * m) ∧ Paced τ ι (firstSomeN c l) (l.length * m) := by
  induction l with
  | nil => exact ⟨pure .., pure ..⟩
  | cons t l ih =>
    constructor <;>
      refine .bind (m := l.length * m) (h t) (fun o => ?_) (by simp [Nat.succ_mul, add_comm]) <;>
      cases o
    exacts [ih.1, pure .., ih.2.map _, pure ..]

theorem retryN {c : Comp Q R (Option α)} (h : Paced τ ι c m) (l : ℕ) :
    Paced τ ι (retryN c l) (l * m) := by
  induction l with
  | zero => exact pure ..
  | succ l ih =>
    refine h.bind (m := l * m) (fun o => ?_) (by simp [Nat.succ_mul, add_comm])
    cases o
    exacts [ih.map _, pure ..]

end Paced

def gradedPaced (τ : Tariff B Kl) (ι : ∀ q, Comp B RB (R q)) : Graded (Comp Q R) where
  le x k := Paced τ ι x k
  pure := Paced.pure
  bind h hf := h.bind hf le_rfl
  mono := Paced.mono
end

section
/-! ### The parties -/

variable {S : Suite} {Z : Seeding S} {B : Type} {RB : B → Type} {Kl : Type} (τ : Tariff B Kl) (ι : ∀ q : Z.Q, Comp B RB (Z.R q))

/-- What each kind of query and each prover and verifier cost. -/
structure Rates (aA aT aK aB cp cv cpk cvk : ℕ) : Prop where
  expA : ∀ s, Runs τ none (ι (.inl (.inl (.expA s)))) aA
  ht : ∀ k t, Runs τ none (ι (.inl (.inl (.ht k t)))) aT
  h1 : ∀ k t x, Runs τ none (ι (.inl (.inl (.h1 k t x)))) 1
  hc : ∀ k t c y z, Runs τ none (ι (.inl (.inl (.hc k t c y z)))) 1
  h2 : ∀ k t x F, Runs τ none (ι (.inl (.inl (.h2 k t x F)))) 1
  kid0 : ∀ d d', Runs τ none (ι (.inr (.kid0 d d'))) 1
  kid1 : ∀ pk, Runs τ none (ι (.inr (.kid1 pk))) 1
  kid2 : ∀ π, Runs τ none (ι (.inr (.kid2 π))) 1
  kseed : ∀ a s, Runs τ none (ι (.inr (.kseed a s))) 1
  hedge : ∀ r k t x, Runs τ none (ι (.inr (.hedge r k t x))) 1
  bseed : ∀ a s, Runs τ none (ι (.inr (.bseed a s))) 1
  ktape : ∀ s, Runs τ none (ι (.inr (.ktape s))) aK
  btape : ∀ s, Runs τ none (ι (.inr (.btape s))) aB
  proveCl : ∀ st K w m r, Paced τ (onCl ι) (Z.proveCl st K w m r) cp
  prove : ∀ st K w m, Paced τ (onCl ι) (S.cl.prove st K w m) cp
  verifyCl : ∀ st K π, Paced τ (onCl ι) (S.cl.verify st K π) cv
  provePk : ∀ st K w m r, Paced τ (onPk ι) (Z.provePk st K w m r) cpk
  verifyPk : ∀ st K π, Paced τ (onPk ι) (S.pk.verify st K π) cvk

variable {τ ι} {α : Type} {n : ℕ}

theorem paced_lift {c : S.M α} (h : Paced τ (onS ι) c n) : Paced τ ι (Z.lift c) n := h.subst

theorem paced_cl {c : Comp S.cl.Q S.cl.R α} (h : Paced τ (onCl ι) c n) : Paced τ (onS ι) (liftCl c) n := by
  refine .subst ?_
  convert h using 2
  exact (subst_ask ..).trans (subst_ask ..)

theorem paced_pk {c : Comp S.pk.Q S.pk.R α} (h : Paced τ (onPk ι) c n) : Paced τ (onS ι) (liftPk c) n := by
  refine .subst ?_
  convert h using 2
  exact (subst_ask ..).trans (subst_ask ..)

theorem paced_extra {q : Z.XQ} (h : Runs τ none (ι (.inr q)) n) : Paced τ ι (extra q) n := .ask h

theorem paced_hash {q : S.HQ} (e : Z.base (.inl q) = Comp.ask (Q := Z.Q) (R := Z.R) (.inl (.inl q)))
    (h : Runs τ none (ι (.inl (.inl q))) n) : Paced τ (onS ι) (hash q) n :=
  .ask (by rw [onS, e]; exact Paced.ask h)

namespace Rates
variable {aA aT aK aB cp cv cpk cvk : ℕ} (p : Rates τ ι aA aT aK aB cp cv cpk cvk)
include p

theorem hExpA (s) : Paced τ (onS ι) (hash (.expA s)) aA := paced_hash rfl (p.expA s)
theorem hHt (k t) : Paced τ (onS ι) (hash (.ht k t)) aT := paced_hash rfl (p.ht k t)
theorem hH1 (k t x) : Paced τ (onS ι) (hash (.h1 k t x)) 1 := paced_hash rfl (p.h1 k t x)
theorem hHc (k t c y z) : Paced τ (onS ι) (hash (.hc k t c y z)) 1 := paced_hash rfl (p.hc ..)
theorem hH2 (k t x F) : Paced τ (onS ι) (hash (.h2 k t x F)) 1 := paced_hash rfl (p.h2 ..)
theorem hKid (pk π) : Paced τ (onS ι) (hash (.kid pk π)) 3 :=
  .ask (Paced.bind (paced_extra (p.kid1 pk)) (fun _ => .bind (paced_extra (p.kid2 π))
    (fun _ => paced_extra (p.kid0 ..)) (Nat.le_refl 2)) le_rfl)

theorem checkKey (pk π) : Paced τ (onS ι) (S.checkKey pk π) (aA + cvk + 3) := by
  refine .bind (m := cvk + 3) (p.hExpA _) (fun r => ?_) (by omega)
  split
  · refine .bind (paced_pk (p.verifyPk ..)) (fun b => ?_) le_rfl
    split_ifs
    exacts [.bind (p.hKid ..) (fun _ => .pure _ 0) le_rfl, .pure ..]
  · exact .pure ..

theorem keyGen (s) :
    Paced τ ι (Z.keyGen s) (S.P.keyTries * (1 + aK + aA + cpk + 3)) := by
  refine .bind (m := (List.finRange S.P.keyTries).length * (aA + cpk + 3))
    (.bind (.forFin fun _ => paced_extra (p.kseed ..))
      (fun _ => .forFin fun _ => paced_extra (p.ktape _)) le_rfl)
    (fun ts => paced_lift (Paced.firstSome (fun a => .map ?_ _) _).1) (by simp; ring_nf; omega)
  refine .bind (m := cpk + 3) (p.hExpA _) (fun r => ?_) (by omega)
  dsimp only
  split
  · split_ifs
    · split
      · refine .bind (paced_pk (p.provePk ..)) (fun π => ?_) le_rfl
        split
        exacts [.bind (p.hKid ..) (fun _ => .pure _ 0) le_rfl, .pure ..]
      · exact .pure ..
    · exact .pure ..
  · exact .pure ..

theorem blindN (ck t xs r) : Paced τ ι (Z.blindN ck t xs r)
    (1 + aT + S.P.nMain + S.P.blindTries * (1 + aB + cp)) := by
  refine .bind (m := aT + (S.P.nMain * 1 + S.P.blindTries * cp))
    (.bind (paced_extra (p.hedge ..)) (fun _ => .bind (.forFin fun _ => paced_extra (p.bseed ..))
      (fun _ => .forFin fun _ => paced_extra (p.btape _)) le_rfl) le_rfl)
    (fun ts => paced_lift (.bind (p.hHt ..) (fun r => ?_) le_rfl)) (by ring_nf; omega)
  split
  swap; · exact .pure ..
  refine .bind (.forFin fun _ => (p.hH1 ..).map _) (fun x => ?_) le_rfl
  split_ifs
  · exact .pure ..
  refine paced_cl ((Paced.firstSome (m := cp) (fun t => ?_) _).2.mono (by simp))
  unfold Seeding.blindAttempt
  dsimp only
  split
  · split
    · refine .bind (m := 0) (p.proveCl ..) (fun o => ?_) le_rfl
      split
      · split_ifs <;> exact .pure ..
      · exact .pure ..
    · exact .pure ..
  · exact .pure ..

theorem dummyBlind (ck t) : Paced τ (onS ι) (S.dummyBlind ck t) (aT + S.P.blindTries * cp) := by
  refine .bind (p.hHt ..) (fun r => ?_) le_rfl
  split
  swap; · exact .pure ..
  refine paced_cl (.retryN (.bind (m := cp) (.coin _) (fun o => ?_) (by omega)) _)
  split
  · refine .bind (m := 0) (p.prove ..) (fun o => ?_) le_rfl
    split
    · split_ifs <;> exact .pure ..
    · exact .pure ..
  · exact .pure ..

theorem evaluate (sk t r) : Paced τ (onS ι) (S.evaluate sk t r) (aT + cv + 1) := by
  refine .bind (m := cv + 1) (p.hHt ..) (fun r => ?_) (by omega)
  split
  swap; · exact .pure ..
  refine .bind (paced_cl (p.verifyCl ..)) (fun b => ?_) le_rfl
  split_ifs
  · refine .map ?_ _
    unfold respond
    dsimp only
    split_ifs
    exacts [.pure .., .bind (p.hHc ..) (fun _ => .pure _ 0) le_rfl]
  · exact .pure ..

theorem finalize (st r) : Paced τ (onS ι) (S.finalize st r) (1 + S.P.nMain) := by
  refine .bind (n := 1) (m := S.P.nMain * 1) ?_ (fun b => ?_) (by omega)
  · unfold accept
    split_ifs
    exacts [.pure .., .pure .., .bind (p.hHc ..) (fun _ => .pure _ 0) le_rfl]
  · split_ifs
    exacts [(Paced.forFin fun i => p.hH2 _ _ (st.inputs i) _).map _, .pure ..]

theorem simAccept (kid t ct z r) : Paced τ (onS ι) (S.simAccept kid t ct z r) 1 := by
  unfold Suite.simAccept
  split_ifs
  exacts [.pure .., .pure .., .bind (.coin _)
    (fun _ => .bind (p.hHc ..) (fun _ => .pure _ 0) le_rfl) le_rfl]

theorem prf (kid k t x) : Paced τ (onS ι) (S.prf kid k t x) (aT + 2) := by
  refine .bind (m := 2) (p.hHt ..) (fun r => ?_) le_rfl
  split
  swap; · exact .pure ..
  refine .bind (m := 1) (p.hH1 ..) (fun r => ?_) le_rfl
  dsimp only
  split_ifs
  exacts [.pure .., (p.hH2 ..).map _]

theorem kidFrom (pk d) : Paced τ ι (Z.kidFrom pk d) 2 :=
  .bind (paced_extra (p.kid1 pk)) (fun _ => paced_extra (p.kid0 ..)) le_rfl

variable (W : S.Codec)

theorem wValidate (b) : Paced τ ι (Z.wValidate W b) (aA + cvk + 3) := by
  unfold Seeding.wValidate; split
  exacts [paced_lift (p.checkKey ..), .pure ..]

theorem wBlind (ck t xs r) : Paced τ ι (Z.wBlind W ck t xs r)
    (1 + aT + S.P.nMain + S.P.blindTries * (1 + aB + cp)) := by
  unfold Seeding.wBlind; split
  exacts [(p.blindN ..).map _, .pure ..]

theorem wEvaluate (sk t r) : Paced τ ι (Z.wEvaluate W sk t r) (aT + cv + 1) := by
  unfold Seeding.wEvaluate; split
  exacts [(paced_lift (p.evaluate ..)).map _, .pure ..]

theorem wFinalize (st r) : Paced τ ι (Z.wFinalize W st r) (1 + S.P.nMain) := by
  unfold Seeding.wFinalize; split
  exacts [paced_lift (p.finalize ..), .pure ..]

theorem wPrf (kid k t x) : Paced τ ι (Z.wPrf W kid k t x) (aT + 2) := by
  unfold Seeding.wPrf; split
  exacts [paced_lift (p.prf ..), .pure ..]

end Rates
end

variable {P : Params} {C : Consts P}

section
variable {N : Proofs P C.hashes} {ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C N q)}
  {aA aT aK aB cp cv cpk cvk : ℕ} {Kl : Type} {τ : Tariff Bytes Kl}

theorem paced_liftR {α} {p : (C.seeding N).M α} {n} (h : Paced τ (fun q => ι (.inr q)) p n) :
    Paced τ ι (liftR p) n := by
  refine .subst ?_
  convert h using 2
  exact subst_ask ..

variable (p : Rates (Z := C.seeding N) τ (fun q => ι (.inr q)) aA aT aK aB cp cv cpk cvk)
  (hs : ∀ b, Runs τ none (ι (.inl b)) 1) (W : (C.suite N).Codec) (Good : P.PkWit → Prop)
include p

theorem paced_keyFn (ck δ t x) : Paced τ (fun q => ι (.inr q)) (keyFn W Good ck δ t x) (aT + 2) := by
  unfold keyFn; split
  swap; · exact .pure ..
  refine paced_lift (.bind (m := 2) (p.hHt ..) (fun r => ?_) le_rfl)
  split
  swap; · exact .pure ..
  refine .bind (m := 1) (p.hH1 ..) (fun r => ?_) le_rfl
  dsimp only
  split_ifs
  exacts [.pure .., (p.hH2 ..).map _]

include hs in
/-- The counts of a scheme whose typed queries have these prices. -/
theorem paces_of_rates : ((typed W (attempts W) Good).lower ι).Paces ((clientSim W Good).lower ι) τ
    (P.keyTries * (1 + aK + aA + cpk + 3) + 1) (aA + cvk + 3)
    (1 + aT + P.nMain + P.blindTries * (1 + aB + cp)) (aT + cv + 1) (1 + P.nMain) (aT + 2) where
  derive m l := ((Paced.ask (hs _)).map _).map _
  keyGen s := by
    show Paced τ ι (match Function.partialInv encD s with | none => _ | some s => _) _
    split
    · exact .pure ..
    refine paced_liftR (.bind (m := 1) ((p.keyGen _).map _) ?_ le_rfl)
    rintro ⟨l, _ | ⟨a, k⟩⟩
    exacts [.pure .., .bind (paced_extra (p.kid2 _)) (fun _ => .pure _ 0) le_rfl]
  upkeep _ := Runs.pure ..
  validate _ _ := (paced_liftR ((p.wValidate W _).map _)).map _
  shorten b := by
    show Paced τ ι ((typed W (attempts W) Good).shorten b) _
    dsimp only [typed]
    split
    · exact .pure ..
    refine .bind (m := 1) (paced_liftR (paced_lift (p.hExpA _))) (fun r => ?_) (by omega)
    split
    exacts [((Paced.ask (hs _)).map _).map _, .pure ..]
  stored sh _ := by
    refine (paced_liftR (Paced.map (c := loadShort C N sh) ?_ _)).map _
    unfold loadShort; split
    · exact .pure ..
    refine .bind (m := 2) (paced_lift (p.hExpA _)) (fun r => ?_) (by omega)
    split
    exacts [.bind (p.kidFrom ..) (fun _ => .pure _ 0) le_rfl, .pure ..]
  blind _ _ _ := (Paced.coin _).bind (fun _ => (paced_liftR (p.wBlind W ..)).map _) (zero_add _).le
  start ck t l := by
    show Paced τ ι ((clientSim W Good).start ck t l) _
    dsimp only [clientSim]
    split
    · split_ifs
      · exact .pure ..
      · refine ((paced_liftR (paced_lift (p.dummyBlind ..))).map _).mono ?_
        show aT + P.blindTries * cp ≤ _
        have : P.blindTries * cp ≤ P.blindTries * (1 + aB + cp) := Nat.mul_le_mul_left _ (by omega)
        omega
    · exact .pure ..
  blindEval _ _ _ := paced_liftR ((p.wEvaluate W ..).map _)
  finalize
    | none, _ => .pure ..
    | some _, _ => (paced_liftR ((p.wFinalize W ..).map _)).map _
  finish
    | none, _ => .pure ..
    | some (kid, t, ct, z), r => by
      show Paced τ ι ((clientSim W Good).finish (some (kid, t, ct, z)) r) _
      dsimp only [clientSim]
      split
      exacts [.pure .., ((paced_liftR (paced_lift (p.simAccept ..))).map _).mono (by omega)]
  evaluate _ _ _ := (paced_liftR ((p.wPrf W ..).map _)).map _
  verify _ _ _ _ := paced_liftR ((p.wPrf W ..).map _)
  xfn _ _ _ _ := paced_liftR (paced_keyFn p ..)
  fn _ _ _ _ := paced_liftR (.bind (p.wValidate W _) (fun o => by
    cases o; exacts [.pure .., paced_keyFn p ..]) le_rfl)
theorem paced_again (pk t r a) :
    Paced τ ι ((echo W Good).again pk t r a) (aA + cvk + 3 + (aT + cv)) := by
  refine (paced_liftR ?_).map _
  unfold again; split
  swap; · exact .pure ..
  refine .bind (p.wValidate W _) (fun o => ?_) le_rfl
  split
  swap; · exact .pure ..
  refine paced_lift (.bind (p.hHt ..) (fun r => ?_) le_rfl)
  split
  exacts [(paced_cl (p.verifyCl ..)).map _, .pure ..]
end

end Sylvanite.Final
