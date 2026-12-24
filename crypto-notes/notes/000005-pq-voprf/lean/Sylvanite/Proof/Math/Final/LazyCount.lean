import Sylvanite.Proof.Math.Nizk.Natural
import Sylvanite.Proof.Math.Oracle.Loops
import Sylvanite.Spec.WireGames
import Sylvanite.Proof.Math.Sampler.Uniform
import Sylvanite.Proof.Math.Ring.Params
import Sylvanite.Spec.BytesKey
import Sylvanite.Spec.GamesObserve
import Sylvanite.Spec.Lemmas.Eqns.Spec.Seeded
/-! The number of queries that the parties make when their own queries are answered by programs. -/
namespace Sylvanite.Final
open Sylvanite.Comp hiding pure
open Suite Seeding Nizk Merkle

section
variable {Q B : Type} {R : Q → Type} {RB : B → Type} {α β : Type}

/-- `c`, with its queries answered by `ι`, asks at most `n` queries. -/
def Asks (ι : ∀ q, Comp B RB (R q)) (c : Comp Q R α) (n : ℕ) : Prop := (c.subst ι).QBound n

namespace Asks
variable {ι : ∀ q, Comp B RB (R q)} {c : Comp Q R α} {n m k : ℕ}

theorem pure (a : α) (n) : Asks ι (Pure.pure a : Comp Q R α) n := Cost.pure ..
theorem coin (p : PMF α) : Asks ι (Comp.coin p : Comp Q R α) 0 := Cost.coin ..
theorem mono (h : Asks ι c n) (hn : n ≤ m) : Asks ι c m := Cost.mono h hn
theorem bind {f : α → Comp Q R β} (h : Asks ι c n) (hf : ∀ a, Asks ι (f a) m)
    (hk : n + m ≤ k) : Asks ι (c >>= f) k := by
  unfold Asks; rw [Comp.subst_bind]; exact Cost.bind' h hf hk
theorem map (h : Asks ι c n) (f : α → β) : Asks ι (f <$> c) n :=
  h.bind (fun _ => pure _ 0) le_rfl
theorem ask {q : Q} (h : (ι q).QBound n) : Asks ι (Comp.ask q) n := by
  unfold Asks; rwa [Comp.subst_ask]
theorem subst {Q' : Type} {R' : Q' → Type} {g : ∀ q, Comp Q R (R' q)} {c : Comp Q' R' α}
    (h : Asks (fun q => (g q).subst ι) c n) : Asks ι (c.subst g) n := by
  unfold Asks; rwa [Comp.subst_subst]

theorem forFin {l : ℕ} {c : Fin l → Comp Q R α} (h : ∀ i, Asks ι (c i) m) :
    Asks ι (forFin c) (l * m) := by
  unfold Asks; rw [subst_forFin]; exact cost_forFin h

theorem firstSome {T : Type} {c : T → Comp Q R (Option α)} (h : ∀ t, Asks ι (c t) m) (l : List T) :
    Asks ι (firstSome c l) (l.length * m) ∧ Asks ι (firstSomeN c l) (l.length * m) := by
  induction l with
  | nil => exact ⟨pure .., pure ..⟩
  | cons t l ih =>
    constructor <;>
      refine .bind (m := l.length * m) (h t) (fun o => ?_) (by simp [Nat.succ_mul, add_comm]) <;>
      cases o
    exacts [ih.1, pure .., ih.2.map _, pure ..]

theorem retryN {c : Comp Q R (Option α)} (h : Asks ι c m) (l : ℕ) :
    Asks ι (retryN c l) (l * m) := by
  induction l with
  | zero => exact pure ..
  | succ l ih =>
    refine h.bind (m := l * m) (fun o => ?_) (by simp [Nat.succ_mul, add_comm])
    cases o
    exacts [ih.map _, pure ..]

end Asks

def gradedAsks (ι : ∀ q, Comp B RB (R q)) : Graded (Comp Q R) where
  le x k := Asks ι x k
  pure := Asks.pure
  bind h hf := h.bind hf le_rfl
  mono := Asks.mono
end

/-! ### The proof systems -/
section
variable {St Wit Coins Msg Part Leaf X D : Type} {m : Type → Type*} [Monad m] [LawfulMonad m]
  {G : Graded m} {O : Oracle m St Msg Leaf D X} {a b : ℕ} (hh : ∀ q, G.le (O.hash q) 1)
  (hc : ∀ i h, G.le (O.xof (.chal i h)) a) (P : Iop St Wit Coins Msg Part Leaf X)
include hh hc

omit [LawfulMonad m] in
theorem weighted_rounds (st w c r h₀ ms xs) :
    G.le (P.rounds O st w c r h₀ ms xs) (r * (a + 1)) := by
  induction r generalizing h₀ ms xs with
  | zero => exact G.pure ..
  | succ r ih =>
    refine G.mono (G.bind (k := 1 + r * (a + 1)) (hc _ _) fun x => ?_) (by ring_nf; omega)
    dsimp only
    split
    · exact G.bind (hh _) fun _ => ih ..
    · exact G.pure ..

omit [LawfulMonad m] P in
theorem weighted_replay (h₀ xs ms) : G.le (Iop.replay O h₀ xs ms) (ms.length * (a + 1)) := by
  induction ms generalizing h₀ xs with
  | nil => exact G.pure ..
  | cons mi ms ih =>
    exact G.mono (G.bind (hc _ _) fun _ => G.bind (hh _) fun _ => ih ..) (by simp; ring_nf; omega)

theorem weighted_prove [Inhabited D] (hn : ∀ h, G.le (P.findNonce O h P.maxNonce 0) b) (st w c) :
    G.le (P.prove O st w c) (2 * 2 ^ P.logN + P.n * (a + 1) + b + 1) := by
  have : 1 ≤ 2 ^ P.logN := Nat.one_le_two_pow
  refine G.mono (G.bind (hh _) fun _ => graded_mapM G (fun _ => hh _) _ fun _ _ =>
    G.bind (G.build (fun _ _ _ => hh _) ..) fun _ => G.bind (hh _) fun _ =>
    G.bind (k := b + 0) (weighted_rounds hh hc P ..) fun o => ?_) (by simp; omega)
  rcases o with _ | ⟨h₁, ms, xs⟩
  · exact G.pure ..
  refine G.bind (hn _) fun o => ?_
  rcases o with _ | ⟨nonce, x⟩
  · exact G.pure ..
  dsimp only
  split <;> exact G.pure ..

theorem weighted_verify [DecidableEq D] {l : ℕ} (hq : ∀ h n, G.le (O.xof (.query h n)) b)
    (hl : ∀ x S, P.pos x = some S → S.length ≤ l) (st π) :
    G.le (P.verify O st π) (π.msgs.length * (a + 1) + l * (P.logN + 1) + b + 2) := by
  refine G.mono (G.bind (hh _) fun _ => G.bind (hh _) fun _ =>
    G.bind (weighted_replay hh hc ..) fun _ =>
    G.bind (k := l * (P.logN + 1)) (hq _ _) fun x => ?_) (by omega)
  split
  · exact G.pure ..
  · rename_i S hS
    have h1 : (S.zip π.parts).length ≤ l := (by simp : _ ≤ S.length).trans (hl x S hS)
    refine G.mono (graded_mapM G (k := (S.zip π.parts).length * P.logN + 0)
      (fun _ => G.bind (k := 0) (hh _) fun _ => G.pure ..) _ fun r hr =>
      G.bind (hr ▸ G.root (fun _ _ _ => hh _) ..) fun _ => G.pure ..) ?_
    nlinarith [Nat.mul_le_mul_right P.logN h1]
end

/-! ### The parties -/

variable {S : Suite} {Z : Seeding S} {B : Type} {RB : B → Type} (ι : ∀ q : Z.Q, Comp B RB (Z.R q))

/-- The programs that answer the suite's queries, those of the client proof and those of the key
proof. -/
abbrev onS : ∀ q : S.Q, Comp B RB (S.R q) := fun q => (Z.base q).subst ι
abbrev onCl : ∀ q : S.cl.Q, Comp B RB (S.cl.R q) := fun q => ι (.inl (.inr (.inl q)))
abbrev onPk : ∀ q : S.pk.Q, Comp B RB (S.pk.R q) := fun q => ι (.inl (.inr (.inr q)))

/-- What each kind of query and each prover and verifier cost. -/
structure Prices (aA aT aK aB cp cv cpk cvk : ℕ) : Prop where
  expA : ∀ s, (ι (.inl (.inl (.expA s)))).QBound aA
  ht : ∀ k t, (ι (.inl (.inl (.ht k t)))).QBound aT
  h1 : ∀ k t x, (ι (.inl (.inl (.h1 k t x)))).QBound 1
  hc : ∀ k t c y z, (ι (.inl (.inl (.hc k t c y z)))).QBound 1
  h2 : ∀ k t x F, (ι (.inl (.inl (.h2 k t x F)))).QBound 1
  kid0 : ∀ d d', (ι (.inr (.kid0 d d'))).QBound 1
  kid1 : ∀ pk, (ι (.inr (.kid1 pk))).QBound 1
  kid2 : ∀ π, (ι (.inr (.kid2 π))).QBound 1
  kseed : ∀ a s, (ι (.inr (.kseed a s))).QBound 1
  hedge : ∀ r k t x, (ι (.inr (.hedge r k t x))).QBound 1
  bseed : ∀ a s, (ι (.inr (.bseed a s))).QBound 1
  ktape : ∀ s, (ι (.inr (.ktape s))).QBound aK
  btape : ∀ s, (ι (.inr (.btape s))).QBound aB
  proveCl : ∀ st K w m r, Asks (onCl ι) (Z.proveCl st K w m r) cp
  prove : ∀ st K w m, Asks (onCl ι) (S.cl.prove st K w m) cp
  verifyCl : ∀ st K π, Asks (onCl ι) (S.cl.verify st K π) cv
  provePk : ∀ st K w m r, Asks (onPk ι) (Z.provePk st K w m r) cpk
  verifyPk : ∀ st K π, Asks (onPk ι) (S.pk.verify st K π) cvk

variable {ι} {α : Type} {n : ℕ}

theorem asks_lift {c : S.M α} (h : Asks (onS ι) c n) : Asks ι (Z.lift c) n := h.subst

theorem asks_cl {c : Comp S.cl.Q S.cl.R α} (h : Asks (onCl ι) c n) : Asks (onS ι) (liftCl c) n := by
  refine .subst ?_
  convert h using 2
  exact (subst_ask ..).trans (subst_ask ..)

theorem asks_pk {c : Comp S.pk.Q S.pk.R α} (h : Asks (onPk ι) c n) : Asks (onS ι) (liftPk c) n := by
  refine .subst ?_
  convert h using 2
  exact (subst_ask ..).trans (subst_ask ..)

theorem asks_extra {q : Z.XQ} (h : (ι (.inr q)).QBound n) : Asks ι (extra q) n := .ask h

theorem asks_hash {q : S.HQ} (e : Z.base (.inl q) = Comp.ask (Q := Z.Q) (R := Z.R) (.inl (.inl q)))
    (h : (ι (.inl (.inl q))).QBound n) : Asks (onS ι) (hash q) n :=
  .ask (by rw [onS, e]; exact Asks.ask h)

namespace Prices
variable {aA aT aK aB cp cv cpk cvk : ℕ} (p : Prices ι aA aT aK aB cp cv cpk cvk)
include p

theorem hExpA (s) : Asks (onS ι) (hash (.expA s)) aA := asks_hash rfl (p.expA s)
theorem hHt (k t) : Asks (onS ι) (hash (.ht k t)) aT := asks_hash rfl (p.ht k t)
theorem hH1 (k t x) : Asks (onS ι) (hash (.h1 k t x)) 1 := asks_hash rfl (p.h1 k t x)
theorem hHc (k t c y z) : Asks (onS ι) (hash (.hc k t c y z)) 1 := asks_hash rfl (p.hc ..)
theorem hH2 (k t x F) : Asks (onS ι) (hash (.h2 k t x F)) 1 := asks_hash rfl (p.h2 ..)
theorem hKid (pk π) : Asks (onS ι) (hash (.kid pk π)) 3 :=
  .ask (Asks.bind (asks_extra (p.kid1 pk)) (fun _ => .bind (asks_extra (p.kid2 π))
    (fun _ => asks_extra (p.kid0 ..)) (Nat.le_refl 2)) le_rfl)

theorem checkKey (pk π) : Asks (onS ι) (S.checkKey pk π) (aA + cvk + 3) := by
  refine .bind (m := cvk + 3) (p.hExpA _) (fun r => ?_) (by omega)
  split
  · refine .bind (asks_pk (p.verifyPk ..)) (fun b => ?_) le_rfl
    split_ifs
    exacts [.bind (p.hKid ..) (fun _ => .pure _ 0) le_rfl, .pure ..]
  · exact .pure ..

theorem keyGen (s) :
    Asks ι (Z.keyGen s) (S.P.keyTries * (1 + aK + aA + cpk + 3)) := by
  refine .bind (m := (List.finRange S.P.keyTries).length * (aA + cpk + 3))
    (.bind (.forFin fun _ => asks_extra (p.kseed ..))
      (fun _ => .forFin fun _ => asks_extra (p.ktape _)) le_rfl)
    (fun ts => asks_lift (Asks.firstSome (fun a => .map ?_ _) _).1) (by simp; ring_nf; omega)
  refine .bind (m := cpk + 3) (p.hExpA _) (fun r => ?_) (by omega)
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

theorem blindN (ck t xs r) : Asks ι (Z.blindN ck t xs r)
    (1 + aT + S.P.nMain + S.P.blindTries * (1 + aB + cp)) := by
  refine .bind (m := aT + (S.P.nMain * 1 + S.P.blindTries * cp))
    (.bind (asks_extra (p.hedge ..)) (fun _ => .bind (.forFin fun _ => asks_extra (p.bseed ..))
      (fun _ => .forFin fun _ => asks_extra (p.btape _)) le_rfl) le_rfl)
    (fun ts => asks_lift (.bind (p.hHt ..) (fun r => ?_) le_rfl)) (by ring_nf; omega)
  split
  swap; · exact .pure ..
  refine .bind (.forFin fun _ => (p.hH1 ..).map _) (fun x => ?_) le_rfl
  split_ifs
  · exact .pure ..
  refine asks_cl ((Asks.firstSome (m := cp) (fun t => ?_) _).2.mono (by simp))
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

theorem dummyBlind (ck t) : Asks (onS ι) (S.dummyBlind ck t) (aT + S.P.blindTries * cp) := by
  refine .bind (p.hHt ..) (fun r => ?_) le_rfl
  split
  swap; · exact .pure ..
  refine asks_cl (.retryN (.bind (m := cp) (.coin _) (fun o => ?_) (by omega)) _)
  split
  · refine .bind (m := 0) (p.prove ..) (fun o => ?_) le_rfl
    split
    · split_ifs <;> exact .pure ..
    · exact .pure ..
  · exact .pure ..

theorem evaluate (sk t r) : Asks (onS ι) (S.evaluate sk t r) (aT + cv + 1) := by
  refine .bind (m := cv + 1) (p.hHt ..) (fun r => ?_) (by omega)
  split
  swap; · exact .pure ..
  refine .bind (asks_cl (p.verifyCl ..)) (fun b => ?_) le_rfl
  split_ifs
  · refine .map ?_ _
    unfold respond
    dsimp only
    split_ifs
    exacts [.pure .., .bind (p.hHc ..) (fun _ => .pure _ 0) le_rfl]
  · exact .pure ..

theorem finalize (st r) : Asks (onS ι) (S.finalize st r) (1 + S.P.nMain) := by
  refine .bind (n := 1) (m := S.P.nMain * 1) ?_ (fun b => ?_) (by omega)
  · unfold accept
    split_ifs
    exacts [.pure .., .pure .., .bind (p.hHc ..) (fun _ => .pure _ 0) le_rfl]
  · split_ifs
    exacts [(Asks.forFin fun i => p.hH2 _ _ (st.inputs i) _).map _, .pure ..]

theorem simAccept (kid t ct z r) : Asks (onS ι) (S.simAccept kid t ct z r) 1 := by
  unfold Suite.simAccept
  split_ifs
  exacts [.pure .., .pure .., .bind (.coin _)
    (fun _ => .bind (p.hHc ..) (fun _ => .pure _ 0) le_rfl) le_rfl]

theorem prf (kid k t x) : Asks (onS ι) (S.prf kid k t x) (aT + 2) := by
  refine .bind (m := 2) (p.hHt ..) (fun r => ?_) le_rfl
  split
  swap; · exact .pure ..
  refine .bind (m := 1) (p.hH1 ..) (fun r => ?_) le_rfl
  dsimp only
  split_ifs
  exacts [.pure .., (p.hH2 ..).map _]

theorem kidFrom (pk d) : Asks ι (Z.kidFrom pk d) 2 :=
  .bind (asks_extra (p.kid1 pk)) (fun _ => asks_extra (p.kid0 ..)) le_rfl

variable (W : S.Codec)

theorem wValidate (b) : Asks ι (Z.wValidate W b) (aA + cvk + 3) := by
  unfold Seeding.wValidate; split
  exacts [asks_lift (p.checkKey ..), .pure ..]

theorem wBlind (ck t xs r) : Asks ι (Z.wBlind W ck t xs r)
    (1 + aT + S.P.nMain + S.P.blindTries * (1 + aB + cp)) := by
  unfold Seeding.wBlind; split
  exacts [(p.blindN ..).map _, .pure ..]

theorem wEvaluate (sk t r) : Asks ι (Z.wEvaluate W sk t r) (aT + cv + 1) := by
  unfold Seeding.wEvaluate; split
  exacts [(asks_lift (p.evaluate ..)).map _, .pure ..]

theorem wFinalize (st r) : Asks ι (Z.wFinalize W st r) (1 + S.P.nMain) := by
  unfold Seeding.wFinalize; split
  exacts [asks_lift (p.finalize ..), .pure ..]

theorem wPrf (kid k t x) : Asks ι (Z.wPrf W kid k t x) (aT + 2) := by
  unfold Seeding.wPrf; split
  exacts [asks_lift (p.prf ..), .pure ..]

end Prices
end Sylvanite.Final
