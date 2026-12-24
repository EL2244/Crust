import Sylvanite.Proof.Impl.NizkDecsDefs
import Sylvanite.Proof.Impl.NizkProjDefs
import Sylvanite.Proof.Math.Projection.Front
import Sylvanite.Proof.Math.Nizk.Wire
/-!
Well-formed parameters for tail B, the tail with the guard projection `p₀` and its layout on words, and the prover's
three rounds.
-/
open Aeneas Aeneas.Std Result sylvanite_core Finset Sylvanite.Hash
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk
variable {q : ℕ} [Fact q.Prime] {z : zq.Zq} {t : ntt.Ntt} {p : nizk_pk.ParamsPk} {st : nizk_pk.PkStmt}
  {St Grp : Type} [Fintype Grp] {B logk logq m k l η J c ρ nb dq nc logN g bits zb₁ : ℕ} {ψ ψk ψq : ZMod q}
  {p₀ : Nizk.Proj q St m k J c} {p₁ : Nizk.Proj q St m k 0 0} {quad : Quad (ZMod q) St (Fin nc) Grp m k}

/-- The parameters `p` are well formed and have the sizes of the specification. -/
structure PkCfgOk (z : zq.Zq) (p : nizk_pk.ParamsPk) (B logk logq : ℕ) (ψ ψk ψq : ZMod q)
    (m k l η J c ρ nb dq logN g bits : ℕ) {St : Type} (p₀ : Nizk.Proj q St m k J c) : Prop where
  zq : Zq.WF z q
  b : ParamsB.WF q p.b B logk logq ψk ψq
  guard : Proj.WF q p.guard B
  dims : ParamsB.Dims p.b m k l η ρ nb dq
  J_eq : p.guard.rows.val = J
  c_eq : p.guard.cols.val = c
  test : p₀.T2 = p.guard.zsq.val ∧ p₀.zb = p.guard.zb.val
  logN_eq : p.b.decs.logn.val = logN
  g_eq : p.b.decs.grind.val = g
  bits_eq : z.bits.val = bits
  ψ_eq : (p.b.decs.psi.val : ZMod q) = ψ

/-- Tail B with the guard projection `p₀`. -/
noncomputable abbrev pkTail (B bits logN logk l η ρ nb dq g : ℕ) (ψ ψk : ZMod q) (p₀ : Nizk.Proj q St m k J c)
    (p₁ : Nizk.Proj q St m k 0 0) (quad : Quad (ZMod q) St (Fin nc) Grp m k) :=
  TailB.ofStreams B bits logN l η ρ nb dq g (nttPoint logN ψ) (fun i : Fin k => nttPoint logk ψk i)
    (Front.ofProj p₀ p₁) quad

/-- Its layout on words. -/
abbrev pkCodec (p : nizk_pk.ParamsPk) (enc : St → Option (List Byte)) (m k l η J ρ nb dq bits zb₀ zb₁ : ℕ) :=
  TailB.codec (q := q) (m := m) (d := k + l) (η := η) (J₀ := J) (J₁ := 0) (ρ := ρ) (nb := nb) (dq := dq)
    (Decs.dom p.b.decs) enc bits l zb₀ zb₁

omit [Fact q.Prime] in
theorem zok_left (s : St) (zf : Fin (J + 0) → ZMod q) :
    (Front.ofProj (B := B) p₀ p₁).zok s zf = p₀.zok zf := by
  have : p₁.zok (fun i => zf (Fin.natAdd _ i)) = true := by simp [Nizk.Proj.zok]
  simp only [Front.ofProj, this, Bool.and_true]; rfl

omit [Fact q.Prime] in
theorem encZ_left {zb : ℕ} {zf : Fin (J + 0) → ZMod q} (h : Fits zb zf) : encZ zb zb₁ zf = some (packZ zb zf) := by
  have : packZ zb₁ (fun i : Fin 0 => zf (Fin.natAdd _ i)) = [] := by simp [packZ, words, pack, digitsN, packedWords]
  rw [encZ, if_pos ⟨h, fun i => i.elim0⟩, this, List.append_nil]; rfl

omit [Fact q.Prime] in
theorem fits_of_zok {zf : Fin J → ZMod q} (h : p₀.zok zf = true) : Fits p₀.zb zf := by
  simp only [Nizk.Proj.zok, decide_eq_true_eq] at h; exact h.1

variable (T : TailB (ZMod q) St (Raw B) (Fin nc) Grp m k l η (J + 0) ρ nb dq) (enc : St → Option (List Byte))

/-- The three rounds of the prover. -/
theorem rounds_b (hT : T.front = Front.ofProj p₀ p₁) (hB : B ≤ 2 ^ 64) (s W cs h1) :
    let cd := pkCodec (q := q) p enc m k l η J ρ nb dq bits p₀.zb zb₁
    let dom := Decs.dom p.b.decs
    (T.iop.rounds (m := Id) (cd.oracle B hashFn) s W cs 3 h1 [] []).map (fun r => (r.1, cd.encMsgs 0 r.2.1)) =
    (T.decΓ (rawChal dom B 0 h1)).bind fun Γ =>
      let wc := packF bits (rowMajor (degMsg Γ (T.rows W cs) cs.M))
      let x₁ := rawChal dom B 1 (hAbs dom 0 h1 wc)
      let zf := T.front.proj s x₁ W
      let h3 := hAbs dom 1 (hAbs dom 0 h1 wc) (packZ p₀.zb zf)
      if p₀.zok zf then (T.decβ (rawChal dom B 2 h3)).map fun β =>
        let wq := packF bits (rowMajor fun j => Polynomial.toFn (dq + 1) (T.rowA cs j + T.shifted (TailB.rowB cs j) +
          T.body s x₁ (β j) (T.rowW W cs.r)))
        (hAbs dom 2 h3 wq, wc ++ (packZ p₀.zb zf ++ wq))
      else none := by
  intro cd dom
  obtain ⟨x₀, hx₀⟩ : ∃ x, x = rawChal dom B 0 h1 := ⟨_, rfl⟩
  rw [← hx₀]
  cases hΓ : T.decΓ x₀ with
  | none =>
    rw [show T.iop.rounds (m := Id) (cd.oracle B hashFn) s W cs 3 h1 [] [] = if (T.decΓ x₀).isSome then _ else none
      from rounds_succ cd T.iop s W cs 2 h1 [] [] (x := x₀) (by simp) hB hx₀ rfl, hΓ]
    rfl
  | some Γ =>
    simp only [Option.bind_some]
    generalize hC : degMsg Γ (T.rows W cs) cs.M = Cm
    have m0 : TailB.Msg.c Cm = T.iop.msg s W cs [x₀] := by
      change _ = TailB.Msg.c (degMsg ((T.decΓ x₀).getD 0) _ _)
      rw [hΓ, ← hC]; rfl
    rw [show T.iop.rounds (m := Id) (cd.oracle B hashFn) s W cs 3 h1 [] [] = if (T.decΓ x₀).isSome then
        T.iop.rounds (m := Id) (cd.oracle B hashFn) s W cs 2 ((cd.oracle B hashFn).hash (.absorb 0 h1 (.c Cm)))
          [.c Cm] [x₀] else none
      from rounds_succ cd T.iop s W cs 2 h1 [] [] (x := x₀) (by simp) hB hx₀ m0, hΓ, if_pos (by rfl),
      oracle_absorb cd.toWire _ (by simp) (show cd.msg 0 (.c Cm) = some (packF bits (rowMajor Cm)) from rfl)]
    generalize hh2 : hAbs dom 0 h1 _ = h2
    rw [show hAbs cd.dom 0 h1 (packF bits (rowMajor Cm)) = h2 from hh2]
    obtain ⟨x₁, hx₁⟩ : ∃ x, x = rawChal dom B 1 h2 := ⟨_, rfl⟩
    rw [← hx₁]
    generalize hzf : T.front.proj s x₁ W = zf
    rw [show T.iop.rounds (m := Id) (cd.oracle B hashFn) s W cs 2 h2 [.c Cm] [x₀] = if T.front.zok s zf then
        T.iop.rounds (m := Id) (cd.oracle B hashFn) s W cs 1 ((cd.oracle B hashFn).hash (.absorb 1 h2 (.z zf)))
          [.c Cm, .z zf] [x₀, x₁] else none
      from rounds_succ cd T.iop s W cs 1 h2 [.c Cm] [x₀] (x := x₁) (mi := .z zf) (by simp) hB hx₁ (hzf ▸ rfl),
      show T.front.zok s zf = p₀.zok zf by rw [hT]; exact zok_left ..]
    split_ifs with hz
    swap; · rfl
    have ez : cd.msg 1 (.z zf) = some (packZ p₀.zb zf) := encZ_left (fits_of_zok hz)
    rw [oracle_absorb cd.toWire _ (by simp) ez]
    generalize hh3 : hAbs dom 1 h2 _ = h3
    rw [show hAbs cd.dom 1 h2 (packZ p₀.zb zf) = h3 from hh3]
    obtain ⟨x₂, hx₂⟩ : ∃ x, x = rawChal dom B 2 h3 := ⟨_, rfl⟩
    rw [← hx₂]
    cases hβ : T.decβ x₂ with
    | none =>
      rw [show T.iop.rounds (m := Id) (cd.oracle B hashFn) s W cs 1 h3 [.c Cm, .z zf] [x₀, x₁] =
        if (T.decβ x₂).isSome then _ else none
        from rounds_succ cd T.iop s W cs 0 h3 _ _ (x := x₂) (by simp) hB hx₂ rfl, hβ]
      rfl
    | some β =>
      simp only [Option.map_some]
      generalize hQ : (fun j => Polynomial.toFn (dq + 1) (T.rowA cs j + T.shifted (TailB.rowB cs j) +
          T.body s x₁ (β j) (T.rowW W cs.r))) = Qm
      have m2 : TailB.Msg.q Qm = T.iop.msg s W cs [x₀, x₁, x₂] := by
        change _ = TailB.Msg.q (fun j => Polynomial.toFn _ (_ + T.body s x₁ ((T.decβ x₂).getD 0 j) _))
        rw [hβ, ← hQ]; rfl
      rw [show T.iop.rounds (m := Id) (cd.oracle B hashFn) s W cs 1 h3 [.c Cm, .z zf] [x₀, x₁] =
        if (T.decβ x₂).isSome then some ((cd.oracle B hashFn).hash (.absorb 2 h3 (.q Qm)),
          [.c Cm, .z zf, .q Qm], [x₀, x₁, x₂]) else none
        from rounds_succ cd T.iop s W cs 0 h3 _ _ (x := x₂) (by simp) hB hx₂ m2, hβ, if_pos (by rfl),
        oracle_absorb cd.toWire _ (by simp) (show cd.msg 2 (.q Qm) = some (packF bits (rowMajor Qm)) from rfl)]
      simp only [Option.map_some, Codec.encMsgs, zero_add, ez, List.append_nil, Option.getD_some]
      rfl

end Sylvanite.Impl
