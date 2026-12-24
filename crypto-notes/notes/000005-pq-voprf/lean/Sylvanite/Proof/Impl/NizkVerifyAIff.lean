import Sylvanite.Proof.Impl.NizkVerifyAMath
import Sylvanite.Proof.Impl.NizkVerifyARounds
import Sylvanite.Proof.Impl.NizkVerifyAOpen
/-! The verifier of tail A on words, section by section. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Hash
variable {q : ℕ} [Fact q.Prime] {B : ℕ} (p : nizk_a.ParamsA) [NeZero p.e.val]
  [Fact (Irreducible (Polynomial.X ^ p.e.val - Polynomial.C (p.beta.val : ZMod q)))]
  {St : Type}

/-- The number of words of message `i`. -/
def lenA (bits i : ℕ) : ℕ :=
  if i = 0 then packedWords bits (p.decs.eta.val * (p.k.val + p.decs.ell.val + 1))
  else if i = 1 then packedWords p.p1.zb.val p.p1.rows.val + packedWords p.p2.zb.val p.p2.rows.val
  else if i < 2 + p.mu.val then packedWords bits (2 * p.e.val)
  else packedWords bits (p.e.val * (p.k.val + p.decs.ell.val + 1))

/-- The offset of message `i`. -/
def offA (bits : ℕ) : ℕ → ℕ
  | 0 => num(digestWords)
  | i + 1 => offA bits i + lenA p bits i

omit [NeZero p.e.val] in
theorem offA_round (bits j : ℕ) (h : j ≤ p.mu.val) :
    offA p bits (2 + j) = offA p bits 2 + j * packedWords bits (2 * p.e.val) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, offA, ih (by omega), lenA, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; ring

noncomputable abbrev codecA (enc : St → Option (List Byte)) (bits : ℕ) :=
  TailA.codec (m := p.m.val) (d := p.k.val + p.decs.ell.val) (η := p.decs.eta.val) (J₀ := p.p1.rows.val)
    (J₁ := p.p2.rows.val) (Decs.dom p.decs) enc (Kx.basis p.e.val (p.beta.val : ZMod q)) bits p.mu.val
    p.decs.ell.val p.p1.zb.val p.p2.zb.val

/-- The messages with the given section contents. -/
noncomputable def msgA {K : Type} [Field K] [Algebra (ZMod q) K] {e d η nz : ℕ} (b : Module.Basis (Fin e) (ZMod q) K)
    (μ : ℕ) (C : Polys (ZMod q) η d) (zf : Fin nz → ZMod q) (S : ℕ → Fin (e + e) → ZMod q)
    (V : Fin e → Fin (d + 1) → ZMod q) (i : ℕ) : TailA.Msg (ZMod q) K d η nz :=
  if i = 0 then .c C else if i = 1 then .z zf else if i < 2 + μ then
    .s (b.equivFun.symm fun t => S (i - 2) (Fin.castAdd _ t), b.equivFun.symm fun t => S (i - 2) (Fin.natAdd _ t))
  else .v fun j => b.equivFun.symm (V · j)

variable {p} [DecidableEq (Kx p.e.val (p.beta.val : ZMod q))]
  {p₀ : Nizk.Proj q St p.m.val p.k.val p.p1.rows.val p.p1.cols.val}
  {p₁ : Nizk.Proj q St p.m.val p.k.val p.p2.rows.val p.p2.cols.val} {bits : ℕ} {enc : St → Option (List Byte)}
  {s : St} {ws : List Word} {H : ℕ → Digest}

theorem verifyA_off (hp : ParamsA.WF q p B) (hq : q ≤ 2 ^ bits) (h2 : q % 2 = 1)
    (hH : H = chainH (Decs.dom p.decs) ws (offA p bits) (hRoot (Decs.dom p.decs)
      (((codecA (q := q) p enc bits).oracle B hashFn).hash (.init s)) (rootOf ws))) {on xs}
    (hon : on = offA p bits (p.mu.val + 3))
    (hx : xs = (List.range (p.mu.val + 3)).map fun j => rawChal (Decs.dom p.decs) B j (H j)) :
    (codecA p enc bits).verify (ParamsA.tail p bits B p₀ p₁).iop hashFn s ws = true ↔
      on + 1 + packedWords bits (p.decs.ell.val * (p.m.val + p.e.val)) ≤ ws.length ∧ ∃ ms parts S,
      ms.length = p.mu.val + 3 ∧
      (∀ i < p.mu.val + 3, ((codecA (q := q) p enc bits).decMsg i (ws.drop (offA p bits i))).map (·.1) = ms[i]?) ∧
      (ws.getD on 0).toNat < 2 ^ 32 ∧
      ((codecA (q := q) p enc bits).decParts (ws.drop (on + 1))).map (·.1) = some parts ∧
      num(digestWords) ∣ (ws.drop (on + 1 + packedWords bits (p.decs.ell.val * (p.m.val + p.e.val)))).length ∧
      (rawQuery (Decs.dom p.decs) B (H (p.mu.val + 3)) (ws.getD on 0).toNat).pos p.decs.grind.val p.decs.logn.val
        p.decs.ell.val = some S ∧ parts.length = S.length ∧
      Merkle.root (m := Id) (hNode (Decs.dom p.decs)) p.decs.logn.val ((S.zip parts).map fun ip =>
        (ip.1, hLeaf (Decs.dom p.decs) (2 ^ p.decs.logn.val + ip.1) (encLeaf bits (TailA.rowIx p.m.val p.e.val)
          ((ParamsA.tail p bits B p₀ p₁).derive s ms xs ip.1 ip.2))))
        (digests (ws.drop (on + 1 + packedWords bits (p.decs.ell.val * (p.m.val + p.e.val))))) = some (rootOf ws) ∧
      (ParamsA.tail p bits B p₀ p₁).iop.check s ms xs = true := by
  have lt : ∀ n, 1 ≤ n → 2 ^ n ≤ q → 2 ^ n < q := fun n a b => lt_of_le_of_ne b fun e => by
    have : 2 ^ n % 2 = 0 := by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' a; omega
    omega
  have hmu := hp.mu
  subst hon
  refine verify_off (codecA p enc bits) (len := lenA p bits) (n := p.mu.val + 3) _ hp.decs.logn hp.decs.blocks.2.2 rfl rfl
    (TailA.parses_msg _ _ hq (.inr ⟨hp.p1.zb.1, lt _ hp.p1.zb.1 hp.p1.zb.2⟩) (.inr ⟨hp.p2.zb.1, lt _ hp.p2.zb.1 hp.p2.zb.2⟩))
    rfl rfl rfl (fun _ _ => rfl) (fun i hi => ?_) (Sized.map' (sized_secM q bits _ _) _) (by omega) s ws hH hx
  show Sized (TailA.decMsg _ _ _ _ _ i) _
  unfold TailA.decMsg lenA
  split_ifs
  · exact Sized.map' (sized_secM q bits _ _) _
  · exact Sized.map' (sized_decZ q _ _) _
  · rw [two_mul]; exact Sized.map' (sized_secF q bits _) _
  · exact Sized.map' (sized_secM q bits _ _) _
  · omega

/-- What an accepted proof must satisfy before the root and the last equation are looked at. -/
theorem verifyA_needs (hp : ParamsA.WF q p B) (hq : q ≤ 2 ^ bits) (h2 : q % 2 = 1)
    (hH : H = chainH (Decs.dom p.decs) ws (offA p bits) (hRoot (Decs.dom p.decs)
      (((codecA (q := q) p enc bits).oracle B hashFn).hash (.init s)) (rootOf ws))) {on}
    (hon : on = offA p bits (p.mu.val + 3))
    (hv : (codecA p enc bits).verify (ParamsA.tail p bits B p₀ p₁).iop hashFn s ws = true) :
    on + 1 + packedWords bits (p.decs.ell.val * (p.m.val + p.e.val)) ≤ ws.length ∧
    ((decZ q p.p1.zb.val p.p2.zb.val (ws.drop (offA p bits 1))).filter
      fun o => (Front.ofProj (B := B) p₀ p₁).zok s o.1).isSome ∧
    (∀ j < p.mu.val, ∃ S r, RoundOk (q := q) p B bits ws (offA p bits 2) H j S r) ∧
    (secF q bits (p.e.val * (p.k.val + p.decs.ell.val + 1)) (ws.drop (offA p bits (2 + p.mu.val)))).isSome ∧
    (ws.getD on 0).toNat < 2 ^ 32 ∧
    ((rawQuery (Decs.dom p.decs) B (H (p.mu.val + 3)) (ws.getD on 0).toNat).pos p.decs.grind.val p.decs.logn.val
      p.decs.ell.val).isSome ∧
    (secM q bits p.decs.ell.val (p.m.val + p.e.val) (ws.drop (on + 1))).isSome ∧
    (secM q bits p.decs.eta.val (p.k.val + p.decs.ell.val + 1) (ws.drop num(digestWords))).isSome ∧
    ((rawChal (Decs.dom p.decs) B 0 (H 0)).mat q bits p.decs.eta.val (TailA.rowIx p.m.val p.e.val)).isSome ∧
    ((ParamsA.tail p bits B p₀ p₁).decγ (rawChal (Decs.dom p.decs) B 2 (H 2))).isSome := by
  obtain ⟨a, ms, parts, S, l, d, b1, b2, -, b3, -, -, b4⟩ := (verifyA_off hp hq h2 hH hon rfl).1 hv
  obtain ⟨c1, c2, c3, c4, -⟩ := (check_iff (ParamsA.tail p bits B p₀ p₁) _ s ms).1 b4
  have some' : ∀ i < p.mu.val + 3, ((codecA (q := q) p enc bits).decMsg i (ws.drop (offA p bits i))).isSome :=
    fun i hi => by rw [← Option.isSome_map (f := (·.1)), d i hi]; simp [l, hi]
  refine ⟨a, ?_, fun j hj => ?_, ?_, b1, by rw [b3]; rfl, ?_, ?_, c1, c3⟩
  · have := d 1 (by omega)
    have e := some' 1 (by omega)
    simp only [TailA.codec, TailA.decMsg, one_ne_zero, if_false, if_true, Option.isSome_map] at this e
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 e
    rw [ho] at this ⊢
    simp only [TailA.getZ, ← this, Option.map_some] at c2
    rw [Option.filter, if_pos (by exact c2)]; rfl
  · have e := some' (2 + j) (by omega)
    simp only [TailA.codec, TailA.decMsg] at e
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), Option.isSome_map, offA_round _ _ _ hj.le] at e
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 e
    obtain ⟨r, hr⟩ := c4 j hj
    exact ⟨o.1, r, by rw [ho]; rfl, hr⟩
  · have e := some' (2 + p.mu.val) (by omega)
    simp only [TailA.codec, TailA.decMsg] at e
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos trivial] at e
    simpa [secM] using e
  · have := congrArg Option.isSome b2
    simpa [TailA.codec, decParts] using this
  · simpa [TailA.codec, TailA.decMsg, offA] using some' 0 (by omega)

/-- The verdict, once every section has parsed, the test on `z` has passed, and every challenge has decoded, those of
the rounds to values other than 0 and 1. -/
theorem verifyA_iff (hp : ParamsA.WF q p B) (hq : q ≤ 2 ^ bits) (h2 : q % 2 = 1)
    (hH : H = chainH (Decs.dom p.decs) ws (offA p bits) (hRoot (Decs.dom p.decs)
      (((codecA (q := q) p enc bits).oracle B hashFn).hash (.init s)) (rootOf ws))) {on}
    (hon : on = offA p bits (p.mu.val + 3))
    (hl : on + 1 + packedWords bits (p.decs.ell.val * (p.m.val + p.e.val)) ≤ ws.length) {C zf S r V pos cols Γ}
    (hC : (secM q bits p.decs.eta.val (p.k.val + p.decs.ell.val + 1) (ws.drop num(digestWords))).map (·.1) = some C)
    (hz : (decZ q p.p1.zb.val p.p2.zb.val (ws.drop (offA p bits 1))).map (·.1) = some zf)
    (hzok : (Front.ofProj (B := B) p₀ p₁).zok s zf = true)
    (hS : ∀ j < p.mu.val, RoundOk (q := q) p B bits ws (offA p bits 2) H j (S j) (r j))
    (hV : (secM q bits p.e.val (p.k.val + p.decs.ell.val + 1) (ws.drop (offA p bits (2 + p.mu.val)))).map (·.1) = some V)
    (hn : (ws.getD on 0).toNat < 2 ^ 32)
    (hpos : (rawQuery (Decs.dom p.decs) B (H (p.mu.val + 3)) (ws.getD on 0).toNat).pos p.decs.grind.val
      p.decs.logn.val p.decs.ell.val = some pos)
    (hcols : (secM q bits p.decs.ell.val (p.m.val + p.e.val) (ws.drop (on + 1))).map (·.1) = some cols)
    (hΓ : (rawChal (Decs.dom p.decs) B 0 (H 0)).mat q bits p.decs.eta.val (TailA.rowIx p.m.val p.e.val) = some Γ) :
    (codecA p enc bits).verify (ParamsA.tail p bits B p₀ p₁).iop hashFn s ws = true ↔
      (num(digestWords) ∣ (ws.drop (on + 1 + packedWords bits (p.decs.ell.val * (p.m.val + p.e.val)))).length ∧
      Merkle.root (m := Id) (hNode (Decs.dom p.decs)) p.decs.logn.val
        ((pos.zip (List.ofFn fun i r => cols i (finSumFinEquiv r))).map fun ip =>
          (ip.1, hLeaf (Decs.dom p.decs) (2 ^ p.decs.logn.val + ip.1) (encLeaf bits (TailA.rowIx p.m.val p.e.val)
            (leafA (Kx.basis _ _) p.mu.val (eqv p.mu.val ((List.range p.mu.val).map r))
              (fun j => (Kx.basis _ _).equivFun.symm (V · j)) Γ C
              (nttPoint p.decs.logn.val (p.decs.psi.val : ZMod q) ip.1) ip.2))))
        (digests (ws.drop (on + 1 + packedWords bits (p.decs.ell.val * (p.m.val + p.e.val))))) = some (rootOf ws)) ∧
      ∃ γ, (ParamsA.tail p bits B p₀ p₁).decγ (rawChal (Decs.dom p.decs) B 2 (H 2)) = some γ ∧
        TailA.dot (foldAll p.mu.val ((List.range p.mu.val).map r) (TailA.tabA p.mu.val
          ((ParamsA.tail p bits B p₀ p₁).formA s (rawChal (Decs.dom p.decs) B 1 (H 1)) γ)) 0)
          (Polynomial.ofFn _ fun j => (Kx.basis _ _).equivFun.symm (V · j)) =
        TailA.claim ((ParamsA.tail p bits B p₀ p₁).formT s (rawChal (Decs.dom p.decs) B 1 (H 1)) γ zf)
          ((List.range (p.mu.val + 3)).map (msgA (Kx.basis _ _) p.mu.val C zf S V)) ((List.range p.mu.val).map r)
          p.mu.val := by
  rw [verifyA_off hp hq h2 hH hon rfl]
  set T := ParamsA.tail p bits B p₀ p₁ with hT
  set x := fun j => rawChal (Decs.dom p.decs) B j (H j) with hx
  set ms := (List.range (p.mu.val + 3)).map (msgA (Kx.basis p.e.val (p.beta.val : ZMod q)) p.mu.val C zf S V) with hms
  have get : ∀ i < p.mu.val + 3, ms[i]? = some (msgA (Kx.basis _ _) p.mu.val C zf S V i) := fun i hi => by
    simp [hms, hi]
  have d : ∀ i < p.mu.val + 3,
      ((codecA (q := q) p enc bits).decMsg i (ws.drop (offA p bits i))).map (·.1) = ms[i]? := fun i hi => by
    rw [get i hi]
    simp only [TailA.codec, TailA.decMsg, msgA]
    split_ifs with h0 h1 h3 h4
    · subst h0; obtain ⟨o, e, rfl⟩ := Option.map_eq_some_iff.1 hC; rw [offA, e]; rfl
    · subst h1; obtain ⟨o, e, rfl⟩ := Option.map_eq_some_iff.1 hz; rw [e]; rfl
    · obtain ⟨j, rfl⟩ : ∃ j, i = 2 + j := ⟨i - 2, by omega⟩
      obtain ⟨o, e, e'⟩ := Option.map_eq_some_iff.1 (hS j (by omega)).1
      rw [offA_round _ _ _ (by omega), e, Nat.add_sub_cancel_left, ← e']; rfl
    · subst h4; obtain ⟨o, e, rfl⟩ := Option.map_eq_some_iff.1 hV; rw [e]; rfl
    · omega
  have gC : TailA.getC ms = C := by simp [TailA.getC, get 0 (by omega), msgA]
  have gZ : TailA.getZ ms = zf := by simp [TailA.getZ, get 1 (by omega), msgA]
  have gV : TailA.getV p.mu.val ms = fun j => (Kx.basis _ _).equivFun.symm (V · j) := by
    simp only [TailA.getV, get (2 + p.mu.val) (by omega), msgA]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have cr : T.chalr ((List.range (p.mu.val + 3)).map x) = (List.range p.mu.val).map r := by
    refine (chalr_range T x).trans (List.map_congr_left fun j hj => ?_)
    rw [show T.decr (x (3 + j)) = some (r j) from (hS j (List.mem_range.1 hj)).2.1]; rfl
  have cΓ : T.chalΓ ((List.range (p.mu.val + 3)).map x) = Γ := by
    rw [TailA.chalΓ, getD_chals x (by omega), show T.decΓ (x 0) = some Γ from hΓ]; rfl
  have dv : ∀ i w, T.derive s ms ((List.range (p.mu.val + 3)).map x) i w = leafA (Kx.basis _ _) p.mu.val
      (eqv p.mu.val ((List.range p.mu.val).map r)) (fun j => (Kx.basis _ _).equivFun.symm (V · j)) Γ C
      (nttPoint p.decs.logn.val (p.decs.psi.val : ZMod q) i) w := fun i w => by
    unfold TailA.derive
    rw [cr, cΓ, gC, show TailA.getV T.μ ms = _ from gV]; rfl
  have fin : ∀ γ, T.decγ (x 2) = some γ → (T.final s ms ((List.range (p.mu.val + 3)).map x) = true ↔
      TailA.dot (foldAll p.mu.val ((List.range p.mu.val).map r) (TailA.tabA p.mu.val (T.formA s (x 1) γ)) 0)
        (Polynomial.ofFn _ fun j => (Kx.basis _ _).equivFun.symm (V · j)) =
      TailA.claim (T.formT s (x 1) γ zf) ms ((List.range p.mu.val).map r) p.mu.val) := fun γ hγ => by
    unfold TailA.final
    rw [decide_eq_true_iff, cr, gZ, show TailA.getV T.μ ms = _ from gV, TailA.chalγ, getD_chals x (by omega),
      getD_chals x (by omega), hγ]
    rfl
  have hparts : ((codecA (q := q) p enc bits).decParts (ws.drop (on + 1))).map (·.1) =
      some (List.ofFn fun i r => cols i (finSumFinEquiv r)) := by
    obtain ⟨o, e, rfl⟩ := Option.map_eq_some_iff.1 hcols
    simp only [TailA.codec, decParts]; rw [e]; rfl
  constructor
  · rintro ⟨-, ms', parts, S', l, d', -, b2, b3, b4, -, b5, b6⟩
    obtain rfl : ms' = ms := List.ext_getElem? fun i => by
      by_cases hi : i < p.mu.val + 3
      · rw [← d' i hi, d i hi]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp [hms]; omega)]
    obtain rfl := Option.some.inj (b2.symm.trans hparts)
    obtain rfl := Option.some.inj (b4.symm.trans hpos)
    obtain ⟨-, -, c3, -, c5⟩ := (check_iff T x s _).1 b6
    obtain ⟨γ, hγ⟩ := Option.isSome_iff_exists.1 c3
    exact ⟨⟨b3, by simpa only [dv] using b5⟩, γ, hγ, (fin γ hγ).1 c5⟩
  · rintro ⟨⟨b3, b5⟩, γ, hγ, e⟩
    refine ⟨hl, ms, _, pos, by simp [hms], d, hn, hparts, b3, hpos, by simp [(Raw.pos_some hpos).2.1],
      by simpa only [dv] using b5, (check_iff T x s _).2 ⟨?_, gZ ▸ hzok, ?_, fun j hj => ⟨r j, (hS j hj).2⟩,
        (fin γ hγ).2 e⟩⟩
    · rw [show T.decΓ (x 0) = some Γ from hΓ]; rfl
    · rw [show T.decγ (x 2) = some γ from hγ]; rfl

end Sylvanite.Impl
