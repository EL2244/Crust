import Sylvanite.Proof.Math.Uc.BindDetLog
import Sylvanite.Proof.Math.Final.LawsLast
/-! What the parties leave in the log. -/
namespace Sylvanite.Final.Uc.Bind
open Function (partialInv)
open Nizk Consts Seeding Suite
open _root_.Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P}
  {L L' : TLog C c k} {H : ∀ q, ZR C c k q}

/-- The log is a table of `H`. -/
def Good (H : ∀ q, ZR C c k q) (L : TLog C c k) : Prop := L.NodupKeys ∧ ∀ e ∈ L, e.2 = H e.1

theorem val_of_evalLog {Q : Type} {R : Q → Type} [DecidableEq Q] {L : Log Q R} {H : ∀ q, R q}
    (hH : ∀ q r, L.get q = some r → r = H q) {α} {p : Comp Q R α} {a : α}
    (e : L.evalLog p = some a) : p.val H = some a := by
  induction p with
  | pure b => exact e
  | query q k ih =>
    simp only [Log.evalLog_query, Option.bind_eq_some_iff] at e
    obtain ⟨r, hr, e⟩ := e
    cases hH q r hr; exact ih _ e
  | sample p k ih => cases e

theorem Good.val (h : Good H L) {α} {p : (C.seeding (proofs C.hashes c k)).M α} {a}
    (e : L.evalLog p = some a) : p.val H = some a :=
  val_of_evalLog (fun _ _ e => h.2 _ (Log.mem_of_get e)) e

theorem get_pkPart (q) : Log.get (pkPart L) q = L.get (.inl (.inr (.inr q))) :=
  (Log.get_right ..).trans ((Log.get_right ..).trans (Log.get_left ..))

theorem evalLog_liftPk {α} (p : Comp (proofs C.hashes c k).pk.Q (proofs C.hashes c k).pk.R α) :
    L.evalLog ((C.seeding _).lift (liftPk (S := C.suite (proofs C.hashes c k)) p)) =
      Log.evalLog (pkPart L) p := by
  induction p with
  | pure a => rfl
  | query q f ih =>
    rw [Log.evalLog_query, get_pkPart]
    exact congrArg (Option.bind _) (funext ih)
  | sample p f ih => rfl

theorem evalLog_kid {pk π κ} (h : L.evalLog ((C.seeding (proofs C.hashes c k)).lift
    (Suite.hash (.kid pk π))) = some κ) : Chain L κ pk π := by
  have h' : (L.get (.inr (.kid1 pk))).bind (fun d => (L.get (.inr (.kid2 π))).bind fun d' =>
    (L.get (.inr (.kid0 d d'))).bind some) = some κ := h
  obtain ⟨d, a, h'⟩ := Option.bind_eq_some_iff.1 h'
  obtain ⟨d', b, h'⟩ := Option.bind_eq_some_iff.1 h'
  obtain ⟨_, e, h'⟩ := Option.bind_eq_some_iff.1 h'
  cases h'
  exact ⟨d, d', Log.mem_of_get e, Log.mem_of_get a, Log.mem_of_get b⟩

theorem lift_bind {S : Suite} {Z : Seeding S} {α β} (p : S.M α) (f : α → S.M β) :
    Z.lift (p >>= f) = Z.lift p >>= fun a => Z.lift (f a) := Comp.subst_bind ..

theorem log_checkKey {pk π ck} (h : L.evalLog ((C.seeding (proofs C.hashes c k)).lift
    ((C.suite _).checkKey pk π)) = some (some ck)) :
    Chain L ck.kid pk π ∧ ∃ r A, L.get (.inl (.inl (.expA pk.seed))) = some r ∧ C.toA r = some A ∧
      ck.K = ⟨pk.mat, A⟩ ∧
      Log.evalLog (pkPart L) ((proofs C.hashes c k).pk.verify pk A π) = some true := by
  simp only [checkKey, lift_bind, Log.evalLog_bind, Option.bind_eq_some_iff] at h
  obtain ⟨r, hr, h⟩ := h
  split at h
  swap; · cases h
  rename_i A hA
  simp only [checkKeyWith, lift_bind, Log.evalLog_bind, Option.bind_eq_some_iff] at h
  obtain ⟨b, hb, h⟩ := h
  split_ifs at h with e
  swap; · cases h
  simp only [lift_bind, Log.evalLog_bind, Option.bind_eq_some_iff] at h
  obtain ⟨κ, hκ, h⟩ := h
  cases h; subst e
  exact ⟨evalLog_kid hκ, r, A, (Log.evalLog_ask ..).symm.trans hr, hA, rfl,
    (evalLog_liftPk _).symm.trans hb⟩

theorem log_firstSome {α τ} {f : τ → (C.suite (proofs C.hashes c k)).M (Option α)} {l a}
    (h : L.evalLog ((C.seeding _).lift (firstSome f l)) = some (some a)) :
    ∃ t, L.evalLog ((C.seeding _).lift (f t)) = some (some a) := by
  induction l with
  | nil => cases h
  | cons t l ih =>
    simp only [firstSome, lift_bind, Log.evalLog_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_ | b, hb, h⟩ := h
    · exact ih h
    · cases h; exact ⟨t, hb⟩

theorem log_keyGen {s a sk} (h : L.evalLog ((C.seeding (proofs C.hashes c k)).keyGen s) =
    some (some (a, sk))) : Chain L sk.kid sk.pk sk.π ∧ ∃ σ t,
      ⟨.inr (.kseed a s), σ⟩ ∈ L ∧ ⟨.inr (.ktape σ), t⟩ ∈ L ∧ t.1 = sk.pk.seed := by
  simp only [Seeding.keyGen, keyTapes, Log.evalLog_bind, Option.bind_eq_some_iff, evalLog_forFin] at h
  obtain ⟨ts, ⟨σ, h1, h2⟩, h⟩ := h
  replace h := log_firstSome h
  obtain ⟨a', h⟩ := h
  simp only [Seeding.lift, subst_map, Log.evalLog_map, Option.map_eq_some_iff] at h
  obtain ⟨_, h, sk', rfl, e⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  have m1 := Log.mem_of_get ((Log.evalLog_ask ..).symm.trans (h1 a'))
  have m2 := Log.mem_of_get ((Log.evalLog_ask ..).symm.trans (h2 a'))
  suffices Chain L sk'.kid sk'.pk sk'.π ∧ (ts a').1 = sk'.pk.seed from ⟨this.1, _, _, m1, m2, this.2⟩
  generalize ts a' = t at h
  change L.evalLog ((C.seeding _).lift _) = _ at h
  simp only [Seeding.keyAttempt, lift_bind, Log.evalLog_bind, Option.bind_eq_some_iff] at h
  obtain ⟨r, -, h⟩ := h
  split at h
  swap; · cases h
  split_ifs at h
  swap; · cases h
  split at h
  swap; · cases h
  simp only [lift_bind, Log.evalLog_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_ | π, -, h⟩ := h
  · cases h
  simp only [lift_bind, Log.evalLog_bind, Option.bind_eq_some_iff] at h
  obtain ⟨κ, hκ, h⟩ := h
  cases h
  exact ⟨evalLog_kid hκ, rfl⟩

theorem log_loadShort {b ck} (h : L.evalLog (loadShort C (proofs C.hashes c k) b) = some (some ck)) :
    ∃ pk d d' r A, ⟨.inr (.kid0 d d'), ck.kid⟩ ∈ L ∧ ⟨.inr (.kid1 pk), d⟩ ∈ L ∧
      L.get (.inl (.inl (.expA pk.seed))) = some r ∧ C.toA r = some A ∧ ck.K = ⟨pk.mat, A⟩ := by
  unfold loadShort at h
  split at h
  · cases h
  rename_i pk d' _
  simp only [Log.evalLog_bind, Option.bind_eq_some_iff] at h
  obtain ⟨r, hr, h⟩ := h
  split at h
  swap; · cases h
  rename_i A hA
  simp only [kidFrom, Log.evalLog_bind, Option.bind_eq_some_iff] at h
  obtain ⟨κ, ⟨d, h1, h0⟩, h⟩ := h
  cases h
  exact ⟨pk, d, d', r, A, Log.mem_of_get ((Log.evalLog_ask ..).symm.trans h0),
    Log.mem_of_get ((Log.evalLog_ask ..).symm.trans h1), (Log.evalLog_ask ..).symm.trans hr, hA, rfl⟩

/-! ### The extractor -/

theorem replay_prefix {St Msg Leaf D X} (O : Oracle Option St Msg Leaf D X) {h xs ms o}
    (e : Iop.replay O h xs ms = some o) : xs <+: o.2 := by
  induction ms generalizing h xs with
  | nil => cases e; exact List.prefix_refl _
  | cons m ms ih =>
    simp only [Iop.replay, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨x, -, h', -, e⟩ := e
    exact (List.prefix_append _ _).trans (ih e)

theorem extRows_congr {F ι : Type} [Field F] [DecidableEq F] [Fintype ι] {η d N : ℕ} {pt : ℕ → F}
    {f f' : ℕ → Option (Leaf F ι η)} (h : ∀ i < N, f i = f' i) (Γ) (Cm : Polys F η d) (r) :
    extRows N pt f Γ Cm r = extRows N pt f' Γ Cm r := by
  classical
  have e : goodSet N pt f Γ Cm = goodSet N pt f' Γ Cm :=
    Finset.filter_congr fun i hi => by rw [h i (Finset.mem_range.1 hi)]
  rw [extRows, extRows, e]
  refine Lagrange.interpolate_eq_of_values_eq_on _ _ fun i hi => ?_
  have := Finset.mem_range.1 (Finset.mem_filter.1 (nodes_subset _ _ hi)).1
  rw [rowVal, rowVal, h i this]

variable (T : Final.Setting C (proofs C.hashes c k)) {lam a : ℕ} (ok : k.Ok lam a)

theorem val_extract (hg : Good H L) (hl : ¬ Late L) {pk A π}
    (hv : Log.evalLog (pkPart L) ((proofs C.hashes c k).pk.verify pk A π) = some true) :
    ((ent L).extract T.W (T.W.pk (pk, π))).val H =
      some (some (KeyCfg.ext ok C.hashes (pkPart L) pk A π).key) := by
  let _ : DecidableEq (Nizk.Q (PubKey C.hashes)
    (TailB.Msg (ZMod P.q) (k.k + k.l) k.η (k.J + 0) k.ρ k.dq)
    (Leaf (ZMod P.q) (TailB.Row k.nr k.ρ k.nb) k.η) Digest) := (proofs C.hashes c k).pk.decQ
  have hn : π.msgs.length = 3 := by
    by_contra h
    cases (congrArg (Log.evalLog (pkPart L)) (if_neg h)).symm.trans hv
  replace hv := (congrArg (Log.evalLog (pkPart L)) (if_pos hn)).symm.trans hv
  erw [evalLog_verify] at hv
  simp only [Iop.verify, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨h₀, e0, h₁, e1, hx, e2, -⟩ := hv
  obtain ⟨m, ms, em⟩ := List.exists_cons_of_length_pos (l := π.msgs) (by omega)
  have e3 := e2
  rw [em] at e3
  simp only [Iop.replay, Option.bind_eq_bind, Option.bind_eq_some_iff] at e3
  obtain ⟨x, ex, h', -, e3⟩ := e3
  obtain ⟨t, ht⟩ := replay_prefix _ e3
  have val : ∀ q r, Log.get (pkPart L) q = some r → H (.inl (.inr (.inr q))) = r := fun q r e =>
    (hg.2 _ (Log.mem_of_get ((get_pkPart q).symm.trans e))).symm
  have tab : Tab L (hashes (pkPart L)) := fun q d =>
    ⟨fun e => Log.mem_of_get ((get_pkPart (.inl q)).symm.trans e),
      fun e => (get_pkPart (.inl q)).trans (Log.get_of_mem hg.1 e)⟩
  have lc : loggedChallenges (pkPart L) pk π = x :: t := by
    have a0 : hashes (pkPart L) (.init pk) = some h₀ := e0
    have a1 : hashes (pkPart L) (.root h₀ π.rt) = some h₁ := e1
    have a2 : Iop.replay (m := Option) ⟨hashes (pkPart L), streams (pkPart L)⟩ h₁ [] π.msgs = some hx := e2
    simp only [loggedChallenges, a0, a1, a2, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Option.getD_some, ← ht]
    rfl
  rw [Entries.extract, Function.partialInv_left T.pk_inj]
  have v0 := val (.inl (.init pk)) h₀ e0
  have v1 := val (.inl (.root h₀ π.rt)) h₁ e1
  have v2 := val (.inr (.chal 0 h₁)) x ex
  subst v0 v1 v2
  refine congrArg (fun W => some (some (k.wit W).key)) ?_
  change _ = (k.tail C.hashes).extW (committed (pkPart L) k.logD π.rt) π.msgs
    (loggedChallenges (pkPart L) pk π)
  rw [lc]
  funext i j
  exact congrArg (Polynomial.eval _) (extRows_congr (fun i hi => leaf_eq tab hl hi) ..)

end Sylvanite.Final.Uc.Bind
