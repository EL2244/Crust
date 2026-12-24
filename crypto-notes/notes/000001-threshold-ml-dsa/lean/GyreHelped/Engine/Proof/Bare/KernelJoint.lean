import GyreHelped.Engine.Proof.Bare.KernelFind
/-! # The joint run, one ask at a time

Each step of `toLayer` above the signing layer (with round 3 reading any table `own` first), written as its draws and its
result. -/
noncomputable section
namespace GyreHelped.Engine.Bare
open Classical Finset Function Common
open GyreHelped.Layer (LockField dot sigma pubPart Share KeyShare Third packE packMask highOfPacked point weight padAt
  oracleAt lockOf NonceRec W realHost viewOf putAt padLaw fill putAt_self putAt_ne putAt_of_some lawW_pure lawW_bind
  lawW_sample lawW_map law_padAt law_oracleAt_put)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {ν : Type}

section Joint
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ} (T : ℕ) (a : Rho × Mat) (s : Pair)
  (C : Finset (Fin N)) (K : Fin N → Fin L.ℓ → L.F) (key : Fin N → KeyShare L N)
  (own : Late ν L N → Layer.D3 × Fin N × L.F → Option (Fin 640 → Fq)) {u : Joint ν L N} {name : ν} {n : ℕ}
  {hd : Handed ν N} {r : NonceRec L N}

/-- What the honest signers, the corrupt ones and the coordinator hold together after a hand-off. -/
def totalAt (d : Vec 6 Fq) (xi : Vec 5 Fq) (w : Vec 6 (ZMod 16)) (e : Pair) : Share L N :=
  (xi, scaled a.2 xi (image a.2 e) w, packE (digits d (rounded d (scaled a.2 xi (image a.2 e) w) w)), packMask (modq e.1),
    fun i => dot L (K i) (L.pack (packE (digits d (rounded d (scaled a.2 xi (image a.2 e) w) w)), xi,
      scaled a.2 xi (image a.2 e) w)))

theorem joint_keys (named : Fin N → Fin L.ℓ → L.F) :
    jointHost H expandA L T a s C K key own (.inr (.keys named)) u = PMF.pure ((), u) := by
  simp only [jointHost, late, lawWith_pure, PMF.pure_map]

section Handoff
variable (d : Vec 6 Fq) (S : Finset (Fin N)) (named : Fin N → Share L N) (coord : Share L N)
theorem joint_handoff_used (hi : u.1.idx name = some n) :
    jointHost H expandA L T a s C K key own (.inr (.handoff name d S named coord)) u = PMF.pure (false, u) := by
  obtain ⟨hd, hh, -⟩ := Late.idx_spec hi
  simp only [jointHost, late, Late.find_some hi hh, Option.isSome_some, if_true, lawWith_pure, PMF.pure_map]
theorem joint_handoff_refused (hS : S.card ≠ T) :
    jointHost H expandA L T a s C K key own (.inr (.handoff name d S named coord)) u = PMF.pure (false, u) := by
  cases hi : u.1.idx name with
  | some n => exact joint_handoff_used H expandA L T a s C K key own d S named coord hi
  | none =>
    simp only [jointHost, late, Late.find_none hi, Option.isSome_none, Bool.false_eq_true, if_false]
    rw [lawWith_call_seq]
    simp only [partiesMid, Layer.parties, if_pos hS, lawW_pure, PMF.pure_bind, lawWith_pure, PMF.pure_map,
      Bool.false_eq_true, if_false]
theorem joint_handoff (hi : u.1.idx name = none) (hS : S.card = T) :
    jointHost H expandA L T a s C K key own (.inr (.handoff name d S named coord)) u =
      (unif (Vec 5 Fq)).bind fun xi => (unif (Vec 6 (ZMod 16))).bind fun w => maskKey.bind fun e =>
        (fill (S \ C) (totalAt L a K d xi w e - (∑ c ∈ S ∩ C, named c) - coord)).map fun share =>
          (true, { u.1 with handed := u.1.handed ++ [⟨name, d, S, fun _ => none, fun _ => none⟩] },
            { u.2 with nonces := u.2.nonces ++ [⟨d, S, share, fun _ => none, fun _ => none, fun _ => none⟩] }) := by
  simp only [jointHost, late, Late.find_none hi, Option.isSome_none, Bool.false_eq_true, if_false]
  rw [lawWith_call_seq]
  simp only [partiesMid, Layer.parties, if_neg (not_not.2 hS), lawW_pure, lawW_bind, lawW_sample, PMF.pure_bind,
    PMF.bind_bind, lawWith_pure, PMF.pure_map, PMF.map_bind, if_true]
  rfl
end Handoff

section Round1
variable (j : Fin N) (msg : Bytes)
theorem joint_round1_none (hi : u.1.idx name = none) :
    jointHost H expandA L T a s C K key own (.inr (.round1 name j msg)) u = PMF.pure (none, u) := by
  simp only [jointHost, late, Late.find_none hi, lawWith_pure, PMF.pure_map]
theorem joint_round1_refused (hi : u.1.idx name = some n) (hh : u.1.handed[n]? = some hd) (hr : u.2.nonces[n]? = some r)
    (g : ¬ (j ∈ r.S ∧ j ∉ C ∧ r.msg1 j = none)) :
    jointHost H expandA L T a s C K key own (.inr (.round1 name j msg)) u = PMF.pure (none, u) := by
  simp only [jointHost, late, Late.find_some hi hh]
  rw [lawWith_call_seq]
  simp only [partiesMid, Layer.parties, hr, if_neg g, lawW_pure, PMF.pure_bind, lawWith_pure, PMF.pure_map,
    Option.isSome_none, Bool.false_eq_true, if_false]
theorem joint_round1 (hi : u.1.idx name = some n) (hh : u.1.handed[n]? = some hd) (hr : u.2.nonces[n]? = some r)
    (g : j ∈ r.S ∧ j ∉ C ∧ r.msg1 j = none) :
    jointHost H expandA L T a s C K key own (.inr (.round1 name j msg)) u =
      (padLaw (r.S \ C) (u.2.pads1 (n, msg))).map fun p => (some ((r.share j).2.2.1 + p j),
        { u.1 with handed := u.1.handed.set n { hd with msg1 := update hd.msg1 j (some msg) } },
        { u.2 with nonces := u.2.nonces.set n { r with msg1 := update r.msg1 j (some msg) },
                   pads1 := putAt u.2.pads1 (n, msg) p }) := by
  simp only [jointHost, late, Late.find_some hi hh]
  rw [lawWith_call_seq]
  simp only [partiesMid, Layer.parties, hr, if_pos g, lawW_pure, lawW_bind, law_padAt, PMF.bind_map, PMF.pure_bind,
    PMF.bind_bind, lawWith_pure, PMF.pure_map, PMF.map_bind, Function.comp_def, Option.isSome_some, if_true]
  rfl
end Round1

section Round2
variable (j : Fin N) (e : Fin 308 → Fq)
theorem joint_round2_none (hi : u.1.idx name = none) :
    jointHost H expandA L T a s C K key own (.inr (.round2 name j e)) u = PMF.pure (none, u) := by
  simp only [jointHost, late, Late.find_none hi, lawWith_pure, PMF.pure_map]
theorem joint_round2_refused (hi : u.1.idx name = some n) (hh : u.1.handed[n]? = some hd) (hr : u.2.nonces[n]? = some r)
    (g : r.msg1 j = none ∨ r.e2 j ≠ none) :
    jointHost H expandA L T a s C K key own (.inr (.round2 name j e)) u = PMF.pure (none, u) := by
  simp only [jointHost, late, Late.find_some hi hh]
  rw [lawWith_call_seq]
  have : law (partiesMid H expandA L T a s C K key (own u.1) (.inr (.round2 n j e)) u.2) = PMF.pure (none, u.2) := by
    cases hm : r.msg1 j with
    | none => simp only [partiesMid, Layer.parties, hr, hm, lawW_pure]
    | some msg =>
      have g' : r.e2 j ≠ none := g.resolve_left (by simp [hm])
      simp only [partiesMid, Layer.parties, hr, hm, if_neg g', lawW_pure]
  rw [this]
  simp only [PMF.pure_bind, lawWith_pure, PMF.pure_map]
theorem joint_round2 {msg : Bytes} (hi : u.1.idx name = some n) (hh : u.1.handed[n]? = some hd)
    (hr : u.2.nonces[n]? = some r) (hm' : hd.msg1 j = some msg) (hm : r.msg1 j = some msg) (g : r.e2 j = none) :
    jointHost H expandA L T a s C K key own (.inr (.round2 name j e)) u =
      (padLaw (r.S \ C) (u.2.pads2 (n, msg, e))).map fun p =>
        (some ((((r.share j).1 + 8 • scale (chalAt H L a s r msg e) (weight r.S j • (key j).1),
            (r.share j).2.1 + 16 • a.2.app (scale (chalAt H L a s r msg e) (weight r.S j • (key j).1))) + p j) +
            if (hd.S \ C).min = (j : WithTop (Fin N)) then added2 a.2 C hd.S (viewOf C key)
              (Wrapped.chal H (Layer.muOf H (PK.of a (image a.2 s)) msg) (highOfPacked hd.d e)) else 0),
        { u.1 with handed := u.1.handed.set n { hd with e2 := update hd.e2 j (some e) } },
        { u.2 with nonces := u.2.nonces.set n { r with e2 := update r.e2 j (some e) },
                   pads2 := putAt u.2.pads2 (n, msg, e) p }) := by
  simp only [jointHost, late, Late.find_some hi hh]
  rw [lawWith_call_seq]
  simp only [partiesMid, Layer.parties, hr, hm, hm', if_pos g, Layer.digest_fixed, pure_bind, lawW_pure, lawW_bind,
    law_padAt, PMF.bind_map, PMF.pure_bind, PMF.bind_bind, lawWith_pure, PMF.pure_map, PMF.map_bind, Function.comp_def]
  rfl
end Round2

section Round3
variable (j : Fin N) (psi : Vec 5 Fq) (psi' : Vec 6 Fq)
theorem joint_round3_none (hi : u.1.idx name = none) :
    jointHost H expandA L T a s C K key own (.inr (.round3 name j psi psi')) u = PMF.pure (none, u) := by
  simp only [jointHost, late, Late.find_none hi, lawWith_pure, PMF.pure_map]
theorem joint_round3_refused (hi : u.1.idx name = some n) (hh : u.1.handed[n]? = some hd) (hr : u.2.nonces[n]? = some r)
    (g : r.msg1 j = none ∨ r.e2 j = none ∨ r.v3 j ≠ none) :
    jointHost H expandA L T a s C K key own (.inr (.round3 name j psi psi')) u = PMF.pure (none, u) := by
  simp only [jointHost, late, Late.find_some hi hh]
  rw [lawWith_call_seq]
  have : law (partiesMid H expandA L T a s C K key (own u.1) (.inr (.round3 n j psi psi')) u.2) =
      PMF.pure (none, u.2) := by
    rw [partiesMid]
    simp only [hr]
    split
    · rename_i hm he
      rw [if_neg fun hv => by simp [hm, he, hv] at g]
      exact lawW_pure _
    · exact lawW_pure _
  rw [this]
  simp only [PMF.pure_bind, lawWith_pure, PMF.pure_map]
variable {msg : Bytes} {e : Fin 308 → Fq}
theorem joint_round3_fail (hi : u.1.idx name = some n) (hh : u.1.handed[n]? = some hd) (hr : u.2.nonces[n]? = some r)
    (hm : r.msg1 j = some msg) (he : r.e2 j = some e) (hv : r.v3 j = none)
    (hp : ¬ Passes r.d (image a.2 s) (chalAt H L a s r msg e) (highOfPacked r.d e, psi, psi')) :
    jointHost H expandA L T a s C K key own (.inr (.round3 name j psi psi')) u = PMF.pure (none, u.1,
      { u.2 with nonces := u.2.nonces.set n { r with v3 := update r.v3 j (some (psi, psi')) } }) := by
  simp only [jointHost, late, Late.find_some hi hh]
  rw [lawWith_call_seq, partiesMid]
  unfold chalAt at hp
  simp only [hr, hm, he, if_pos hv, Layer.digest_fixed, pure_bind, if_neg hp]
  erw [lawW_pure]
  simp only [PMF.pure_bind, lawWith_pure, PMF.pure_map]
/-- The value of `G` that an honest signer reads at round 3: from `own`, else from the table, else the fresh `v`. -/
def readG (own tab : Layer.D3 × Fin N × L.F → Option (Fin 640 → Fq)) (k : Layer.D3 × Fin N × L.F) (v : Fin 640 → Fq) :
    Fin 640 → Fq := ((own k).or (tab k)).getD v
theorem joint_round3 (hi : u.1.idx name = some n) (hh : u.1.handed[n]? = some hd) (hr : u.2.nonces[n]? = some r)
    (hm' : hd.msg1 j = some msg) (he' : hd.e2 j = some e)
    (hm : r.msg1 j = some msg) (he : r.e2 j = some e) (hv : r.v3 j = none)
    (hp : Passes r.d (image a.2 s) (chalAt H L a s r msg e) (highOfPacked r.d e, psi, psi')) :
    jointHost H expandA L T a s C K key own (.inr (.round3 name j psi psi')) u =
      (unif L.F).bind fun g => (unif (Fin 640 → Fq)).bind fun v =>
        (padLaw (r.S \ C) (u.2.pads3 (n, msg, e, psi, psi'))).map fun p =>
          (some ((r.share j).2.2.2.1 + readG L (own u.1) u.2.table ((n, msg, e, psi, psi'), j, g) v + (p j).1,
            lockOf L r.S j (r.share j) (key j) (K j) g (chalAt H L a s r msg e) (image a.2 s) (L.pack (e, psi, psi')) +
              (p j).2 + if (hd.S \ C).min = (j : WithTop (Fin N)) then added3 C hd.S (viewOf C key)
                (Wrapped.chal H (Layer.muOf H (PK.of a (image a.2 s)) msg) (highOfPacked hd.d e)) else 0), u.1,
          ⟨u.2.nonces.set n { r with v3 := update r.v3 j (some (psi, psi')) }, u.2.pads1, u.2.pads2,
            putAt u.2.pads3 (n, msg, e, psi, psi') p, putAt u.2.table ((n, msg, e, psi, psi'), j, g)
              (readG L (own u.1) u.2.table ((n, msg, e, psi, psi'), j, g) v)⟩) := by
  simp only [jointHost, late, Late.find_some hi hh]
  rw [lawWith_call_seq, partiesMid]
  unfold chalAt at hp
  simp only [hr, hm, he, if_pos hv, Layer.digest_fixed, pure_bind, if_pos hp]
  simp only [lawW_bind, lawW_sample, PMF.bind_bind, PMF.map_bind]
  congr 1; funext g
  cases ho : own u.1 ((n, msg, e, psi, psi'), j, g) with
  | none =>
    simp only [law_oracleAt_put, law_padAt, lawW_pure, lawW_bind, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, hm', he',
      Function.comp_def, lawWith_pure, PMF.pure_map, readG, ho, Option.none_or, pure_bind]
    rfl
  | some v₀ =>
    simp only [law_padAt, lawW_pure, lawW_bind, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, hm', he',
      Function.comp_def, lawWith_pure, PMF.pure_map, readG, ho, Option.some_or, Option.getD_some, pure_bind,
      update_eq_putAt, PMF.bind_const]
    rfl
end Round3

section Oracle
variable (b : Bytes × (Fin 308 → Fq) × Vec 5 Fq × Vec 6 Fq) (j : Fin N) (g : L.F)
theorem joint_oracle_own {v : Fin 640 → Fq} (h : u.1.table ((name, b), j, g) = some v) :
    jointHost H expandA L T a s C K key own (.inr (.oracle (name, b) j g)) u = PMF.pure (v, u) := by
  simp only [jointHost, late, h, lawWith_pure, PMF.pure_map]
theorem joint_oracle_num (h : u.1.table ((name, b), j, g) = none) (hi : u.1.idx name = some n) :
    jointHost H expandA L T a s C K key own (.inr (.oracle (name, b) j g)) u = (unif (Fin 640 → Fq)).map fun v =>
      ((u.2.table ((n, b), j, g)).getD v, u.1,
        { u.2 with table := putAt u.2.table ((n, b), j, g) ((u.2.table ((n, b), j, g)).getD v) }) := by
  obtain ⟨hd, hh, -⟩ := Late.idx_spec hi
  simp only [jointHost, late, h, Late.find_some hi hh]
  rw [lawWith_call_seq]
  simp only [partiesMid, Layer.parties, lawW_pure, lawW_bind, law_oracleAt_put, PMF.bind_map, PMF.pure_bind,
    PMF.bind_bind, lawWith_pure, PMF.pure_map, PMF.map_bind, Function.comp_def]
  rfl
theorem joint_oracle_new (h : u.1.table ((name, b), j, g) = none) (hi : u.1.idx name = none) :
    jointHost H expandA L T a s C K key own (.inr (.oracle (name, b) j g)) u = (unif (Fin 640 → Fq)).map fun v =>
      (v, { u.1 with table := putAt u.1.table ((name, b), j, g) v }, u.2) := by
  simp only [jointHost, late, h, Late.find_none hi, oracleAt, bind_assoc, pure_bind]
  rw [lawWith_sample_seq]
  simp only [lawWith_pure, PMF.map_bind, PMF.pure_map, update_eq_putAt]
  rfl
end Oracle
end Joint
end GyreHelped.Engine.Bare
