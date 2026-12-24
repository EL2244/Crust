import Sylvanite.Proof.Impl.NizkBCfg
/-! The verifier of tail B on words, section by section. -/
open Aeneas Aeneas.Std Result sylvanite_core Finset Sylvanite.Hash
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk
variable {q : ℕ} [Fact q.Prime] {z : zq.Zq} {t : ntt.Ntt} {p : nizk_pk.ParamsPk} {st : nizk_pk.PkStmt}
  {St Grp : Type} [Fintype Grp] {B logk logq m k l η J c ρ nb dq nc logN g bits zb₁ : ℕ} {ψ ψk ψq : ZMod q}
  {p₀ : Nizk.Proj q St m k J c} {p₁ : Nizk.Proj q St m k 0 0} {quad : Quad (ZMod q) St (Fin nc) Grp m k}

theorem section_some {b n bd ws v r} (h : section_ b n bd ws = some (v, r)) :
    r = ws.drop (packedWords b n) ∧ packedWords b n ≤ ws.length := by
  simp only [section_, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨v', h1, -, rfl⟩ := h
  refine ⟨rfl, ?_⟩
  unfold unpack at h1
  dsimp only at h1
  split_ifs at h1 with c
  have := c.1
  simp at this; omega

omit [Fact q.Prime] in
theorem secM_some {b a a' ws M r} (h : secM q b a a' ws = some (M, r)) :
    r = ws.drop (packedWords b (a * a')) ∧ packedWords b (a * a') ≤ ws.length := by
  simp only [secM, secF, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
  obtain ⟨_, _, ⟨_, _, h, -, rfl⟩, -, rfl⟩ := h
  exact section_some h

omit [Fact q.Prime] in
theorem secZ_some {b n ws M r} (h : secZ q b n ws = some (M, r)) :
    r = ws.drop (packedWords b n) ∧ packedWords b n ≤ ws.length := by
  simp only [secZ, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
  obtain ⟨_, _, h, -, rfl⟩ := h
  exact section_some h

theorem eq_take {α} {ws s : List α} {n} (h : ws = s ++ ws.drop n) : s = ws.take n :=
  List.append_cancel_right (h.symm.trans (List.take_append_drop n ws).symm)

theorem secM_words {b a a' ws M r} (hq : q ≤ 2 ^ b) (h : secM q b a a' ws = some (M, r)) :
    packF b (rowMajor M) = ws.take (packedWords b (a * a')) := by
  obtain ⟨_, e, e'⟩ := (parses_secM hq a a' _ _ _).1 h
  rw [(secM_some h).1, ← Option.some.inj e] at e'
  exact eq_take e'

theorem secZ_words {b n ws M r} (hz : 1 ≤ b ∧ 2 ^ b < q) (h : secZ q b n ws = some (M, r)) :
    Fits b M ∧ packZ b M = ws.take (packedWords b n) := by
  obtain ⟨_, e, e'⟩ := (parses_secZ (Or.inr hz) _ _ _).1 h
  beta_reduce at e
  split_ifs at e with c
  rw [(secZ_some h).1, ← Option.some.inj e] at e'
  exact ⟨c, eq_take e'⟩

omit [Fact q.Prime] in
theorem decZ_left (zb : ℕ) (ws) : decZ q (J₀ := J) (J₁ := 0) zb zb₁ ws = secZ q zb J ws := by
  have : ∀ r, secZ q zb₁ 0 r = some (Fin.elim0, r) := fun r => by
    simp [secZ, section_, packedWords, unpack, digitsN]; exact Subsingleton.elim _ _
  unfold decZ
  cases secZ q zb J ws with
  | none => rfl
  | some o => simp only [Option.bind_some, this, Option.map_some, Fin.append_elim0]; rfl

variable (T : TailB (ZMod q) St (Raw B) (Fin nc) Grp m k l η (J + 0) ρ nb dq) (enc : St → Option (List Byte))

/-- The order of the opened rows. -/
abbrev ixo (m ρ nb : ℕ) : Fin m ⊕ Fin ρ × Fin nb ≃ Fin (m + ρ * nb) :=
  ((Equiv.refl _).sumCongr finProdFinEquiv).trans finSumFinEquiv

/-- The verifier's leaf at the point `y` from an opened column. -/
noncomputable def leafB (s : St) (x : Raw B) (β : Fin ρ → Fin (J + 0) ⊕ Fin nc → ZMod q)
    (Γ : Fin η → TailB.Row m ρ nb → ZMod q) (Cm : Polys (ZMod q) η (k + l)) (Q : Polys (ZMod q) ρ dq) (y : ZMod q)
    (col : Fin (m + ρ * nb) → ZMod q) : Leaf (ZMod q) (TailB.Row m ρ nb) η :=
  fillLeaf Γ Cm y (Sum.elim (fun a => col (ixo _ _ _ a)) fun j =>
    (Polynomial.ofFn _ (Q j)).eval y - ∑ u, y ^ T.shift u * col (ixo _ _ _ (.inr (j, u)))
      - T.bodyAt s x (β j) y fun a => col (ixo _ _ _ (.inl a)))

theorem verify_b_iff (hT : T.front = Front.ofProj p₀ p₁) (hN : T.logN ≤ 16) (hB : B ≤ 2 ^ 64)
    (hg : T.grind = Raw.grind g) (hpos : T.pos = Raw.pos g T.logN l) (hq : q ≤ 2 ^ bits)
    (hz : 1 ≤ p₀.zb ∧ 2 ^ p₀.zb < q) (s : St) (ws : List Word) {h0 h1 h2 h3 h4 : Digest} {w0 w1 w2 w3}
    (e0 : h0 = ((pkCodec (q := q) p enc m k l η J ρ nb dq bits p₀.zb zb₁).oracle B hashFn).hash (.init s))
    (a0 : w0 = ws.drop num(digestWords)) (a1 : w1 = w0.drop (packedWords bits (η * (k + l + 1))))
    (a2 : w2 = w1.drop (packedWords p₀.zb J)) (a3 : w3 = w2.drop (packedWords bits (ρ * (dq + 1))))
    (e1 : h1 = hRoot (Decs.dom p.b.decs) h0 (rootOf ws))
    (e2 : h2 = hAbs (Decs.dom p.b.decs) 0 h1 (w0.take (packedWords bits (η * (k + l + 1)))))
    (e3 : h3 = hAbs (Decs.dom p.b.decs) 1 h2 (w1.take (packedWords p₀.zb J)))
    (e4 : h4 = hAbs (Decs.dom p.b.decs) 2 h3 (w2.take (packedWords bits (ρ * (dq + 1))))) :
    (pkCodec p enc m k l η J ρ nb dq bits p₀.zb zb₁).verify T.iop hashFn s ws = true ↔ num(digestWords) ≤ ws.length ∧
      ∃ Cm zf Q nonce rest cols sw S Γ β, secM q bits η (k + l + 1) w0 = some (Cm, w1) ∧
        secZ q p₀.zb J w1 = some (zf, w2) ∧ secM q bits ρ (dq + 1) w2 = some (Q, w3) ∧ w3 = nonce :: rest ∧
        nonce.toNat < 2 ^ 32 ∧ secM q bits l (m + ρ * nb) rest = some (cols, sw) ∧ p₀.zok zf = true ∧
        (rawQuery (Decs.dom p.b.decs) B h4 nonce.toNat).pos g T.logN l = some S ∧
        T.decΓ (rawChal (Decs.dom p.b.decs) B 0 h1) = some Γ ∧ T.decβ (rawChal (Decs.dom p.b.decs) B 2 h3) = some β ∧
        (∀ j, T.sumΩ (Polynomial.ofFn _ (Q j)) = T.formT s (rawChal (Decs.dom p.b.decs) B 1 h2) (β j) zf) ∧
        num(digestWords) ∣ sw.length ∧ Merkle.root (m := Id) (hNode (Decs.dom p.b.decs)) T.logN
          ((S.zip (List.ofFn cols)).map fun ip => (ip.1, hLeaf (Decs.dom p.b.decs) (2 ^ T.logN + ip.1)
            (encLeaf bits (TailB.rowIx m ρ nb)
              (leafB T s (rawChal (Decs.dom p.b.decs) B 1 h2) β Γ Cm Q (T.pt ip.1) ip.2)))) (digests sw) =
          some (rootOf ws) := by
  generalize hcd : pkCodec (q := q) p enc m k l η J ρ nb dq bits p₀.zb zb₁ = cd at *
  have hd : cd.dom = Decs.dom p.b.decs := by rw [← hcd]; rfl
  generalize Decs.dom p.b.decs = dom at *
  have dec : ∀ ms r, cd.decMsgs 0 cd.n w0 = some (ms, r) ↔ ∃ Cm zf Q, secM q bits η (k + l + 1) w0 = some (Cm, w1) ∧
      secZ q p₀.zb J w1 = some (zf, w2) ∧ secM q bits ρ (dq + 1) w2 = some (Q, w3) ∧
      ms = [.c Cm, .z zf, .q Q] ∧ r = w3 := by
    intro ms r
    rw [← hcd]
    change Codec.decMsgs _ 0 3 w0 = _ ↔ _
    simp only [Codec.decMsgs, pkCodec, TailB.codec, TailB.decMsg, zero_add, Nat.reduceAdd, reduceIte,
      Nat.reduceEqDiff, one_ne_zero, decZ_left, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, Option.some.injEq,
      Prod.mk.injEq]
    constructor
    · rintro ⟨_, _, ⟨Cm, r1, c1, rfl, rfl⟩, _, _, ⟨_, _, ⟨zf, r2, c2, rfl, rfl⟩, _, _, ⟨_, _, ⟨Q, r3, c3, rfl, rfl⟩,
        _, _, ⟨rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩
      obtain rfl := (secM_some c1).1.trans a1.symm
      obtain rfl := (secZ_some c2).1.trans a2.symm
      obtain rfl := (secM_some c3).1.trans a3.symm
      exact ⟨_, _, _, c1, c2, c3, rfl, rfl⟩
    · rintro ⟨Cm, zf, Q, c1, c2, c3, rfl, rfl⟩
      exact ⟨_, _, ⟨_, _, c1, rfl, rfl⟩, _, _, ⟨_, _, ⟨_, _, c2, rfl, rfl⟩, _, _, ⟨_, _, ⟨_, _, c3, rfl, rfl⟩,
        _, _, ⟨rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩
  have rep : ∀ Cm zf Q, secM q bits η (k + l + 1) w0 = some (Cm, w1) → secZ q p₀.zb J w1 = some (zf, w2) →
      secM q bits ρ (dq + 1) w2 = some (Q, w3) →
      Iop.replay (m := Id) (cd.oracle B hashFn) h1 [] [.c Cm, .z zf, .q Q] =
        (h4, [rawChal dom B 0 h1, rawChal dom B 1 h2, rawChal dom B 2 h3]) := by
    intro Cm zf Q c1 c2 c3
    have m0 : cd.msg 0 (.c Cm) = some (w0.take (packedWords bits (η * (k + l + 1)))) := by rw [← hcd, ← secM_words hq c1]; rfl
    have m1 : cd.msg 1 (.z zf) = some (w1.take (packedWords p₀.zb J)) := by
      rw [← hcd, ← (secZ_words hz c2).2]; exact encZ_left (secZ_words hz c2).1
    have m2 : cd.msg 2 (.q Q) = some (w2.take (packedWords bits (ρ * (dq + 1)))) := by rw [← hcd, ← secM_words hq c3]; rfl
    rw [replay_cons cd _ _ _ _ (by simp) hB, List.length_nil, oracle_absorb cd.toWire _ (by simp) m0, hd, ← e2,
      replay_cons cd _ _ _ _ (by simp) hB, List.nil_append, List.length_singleton,
      oracle_absorb cd.toWire _ (by simp) m1, hd, ← e3, replay_cons cd _ _ _ _ (by simp) hB]
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil]
    rw [oracle_absorb cd.toWire _ (by simp) m2, hd, ← e4, replay_nil]
  have parts : ∀ r ps sw, cd.decParts r = some (ps, sw) ↔ ∃ cols, secM q bits l (m + ρ * nb) r = some (cols, sw) ∧
      ps = (List.ofFn cols).map fun col a => col (ixo _ _ _ a) := by
    intro r ps sw
    rw [← hcd]
    change Option.map _ (secM q bits l (m + ρ * nb) r) = _ ↔ _
    simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq, List.map_ofFn]
    exact ⟨fun ⟨a, _, c, e, e'⟩ => ⟨a, e' ▸ c, e.symm⟩, fun ⟨a, c, e⟩ => ⟨a, _, c, e.symm, rfl⟩⟩
  have chk : ∀ Cm zf Q x₀ x₁ x₂, T.iop.check s [.c Cm, .z zf, .q Q] [x₀, x₁, x₂] = true ↔
      (T.decΓ x₀).isSome ∧ p₀.zok zf = true ∧ (T.decβ x₂).isSome ∧
        ∀ j, T.sumΩ (Polynomial.ofFn _ (Q j)) = T.formT s x₁ ((T.decβ x₂).getD 0 j) zf := by
    intro Cm zf Q x₀ x₁ x₂
    change (((T.decΓ x₀).isSome && (T.front.zok s zf && ((T.decβ x₂).isSome && true))) &&
      decide (∀ j, T.sumΩ (Polynomial.ofFn _ (Q j)) = T.formT s x₁ ((T.decβ x₂).getD 0 j) zf)) = true ↔ _
    rw [show T.front.zok s zf = p₀.zok zf by rw [hT]; exact zok_left ..]
    simp [and_assoc]
  have lf : ∀ Cm zf Q x₀ x₁ x₂ Γ β, T.decΓ x₀ = some Γ → T.decβ x₂ = some β → ∀ i col,
      cd.leaf (T.iop.derive s [.c Cm, .z zf, .q Q] [x₀, x₁, x₂] i fun a => col (ixo _ _ _ a)) =
        encLeaf bits (TailB.rowIx m ρ nb) (leafB T s x₁ β Γ Cm Q (T.pt i) col) := by
    intro Cm zf Q x₀ x₁ x₂ Γ β c1 c2 i col
    rw [← hcd]
    change encLeaf _ _ (leafB T s x₁ ((T.decβ x₂).getD 0) ((T.decΓ x₀).getD 0) Cm Q (T.pt i) col) = _
    rw [c1, c2]; rfl
  rw [verify_iff cd T.iop hN hB hg hpos, ← a0, ← e0, hd, ← e1]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨ms, nonce, rest, ps, sw, S, h, xs, c1, c2, c3, c4, c5, c6, -, -, c9, c10⟩
    obtain ⟨Cm, zf, Q, d1, d2, d3, rfl, d5⟩ := (dec _ _).1 c1
    obtain ⟨cols, d6, rfl⟩ := (parts _ _ _).1 c3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((rep _ _ _ d1 d2 d3).symm.trans c5)
    obtain ⟨k1, k2, k3, k4⟩ := (chk ..).1 c10
    obtain ⟨Γ, hΓ⟩ := Option.isSome_iff_exists.1 k1
    obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.1 k3
    refine ⟨Cm, zf, Q, nonce, rest, cols, sw, S, Γ, β, d1, d2, d3, d5.symm, c2, d6, k2, c6, hΓ, hβ,
      by simpa only [hβ, Option.getD_some] using k4, c4, ?_⟩
    rw [← c9, List.zip_map_right, List.map_map]
    simp only [Function.comp_def, Prod.map, id, lf _ _ _ _ _ _ _ _ hΓ hβ]
    rfl
  · rintro ⟨Cm, zf, Q, nonce, rest, cols, sw, S, Γ, β, d1, d2, d3, d5, c2, d6, k2, c6, hΓ, hβ, k4, c4, c9⟩
    refine ⟨_, nonce, rest, _, sw, S, _, _, (dec _ _).2 ⟨_, _, _, d1, d2, d3, rfl, d5.symm⟩, c2,
      (parts _ _ _).2 ⟨cols, d6, rfl⟩, c4, rep _ _ _ d1 d2 d3, c6, rfl, by simp [(Raw.pos_some c6).2.1], ?_,
      (chk ..).2 ⟨by simp [hΓ], k2, by simp [hβ], by simpa only [hβ, Option.getD_some] using k4⟩⟩
    rw [← c9, List.zip_map_right, List.map_map]
    simp only [Function.comp_def, Prod.map, id, lf _ _ _ _ _ _ _ _ hΓ hβ]
    rfl

end Sylvanite.Impl
