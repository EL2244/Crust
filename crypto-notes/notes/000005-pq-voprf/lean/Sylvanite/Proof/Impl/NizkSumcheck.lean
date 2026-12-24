import Sylvanite.Proof.Impl.NizkTables
import Sylvanite.Proof.Impl.NizkChal
import Sylvanite.Proof.Impl.NizkEq
/-! The prover's sumcheck rounds. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Hash

theorem encMsgs_append {St Msg Leaf Part : Type} (c : Codec St Msg Leaf Part) (i : ℕ) (ms : List Msg) (m : Msg) :
    c.encMsgs i (ms ++ [m]) = c.encMsgs i ms ++ (c.msg (i + ms.length) m).getD [] := by
  induction ms generalizing i with
  | nil => simp [Codec.encMsgs]
  | cons a l ih => simp [Codec.encMsgs, ih, add_assoc, add_comm 1]

theorem foldAll_nil {K V : Type} [Field K] [AddCommGroup V] [Module K V] (μ : ℕ) (T : ℕ → V) :
    foldAll μ ([] : List K) T = T := by cases μ <;> rfl

variable {q : ℕ} [Fact q.Prime] {z : zq.Zq} {B : ℕ}

omit [Fact q.Prime] in
theorem Zq.WF.bits48 (h : Zq.WF z q) : z.bits.val ≤ 48 := by
  have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (h.bits_lo.trans_lt h.lt48); omega

variable {p : nizk_a.ParamsA} [NeZero p.e.val]
  [Fact (Irreducible (Polynomial.X ^ p.e.val - Polynomial.C (p.beta.val : ZMod q)))]
  [DecidableEq (Kx p.e.val (p.beta.val : ZMod q))]
  {St : Type} {p₀ : Nizk.Proj q St p.m.val p.k.val p.p1.rows.val p.p1.cols.val}
  {p₁ : Nizk.Proj q St p.m.val p.k.val p.p2.rows.val p.p2.cols.val}

/-- The word layout of tail A for the parameters `p`; `enc` gives the bytes of a statement. -/
noncomputable abbrev ParamsA.codec (p : nizk_a.ParamsA) [NeZero p.e.val]
    [Fact (Irreducible (Polynomial.X ^ p.e.val - Polynomial.C (p.beta.val : ZMod q)))] (bits : ℕ)
    (enc : St → Option (List Byte)) :=
  TailA.codec (K := Kx p.e.val (p.beta.val : ZMod q)) (m := p.m.val) (d := p.k.val + p.decs.ell.val)
    (η := p.decs.eta.val) (J₀ := p.p1.rows.val) (J₁ := p.p2.rows.val) (Decs.dom p.decs) enc
    (Kx.basis p.e.val (p.beta.val : ZMod q)) bits p.mu.val p.decs.ell.val p.p1.zb.val p.p2.zb.val

variable (z p B p₀ p₁) (enc : St → Option (List Byte)) (s : St) (W : Fin p.m.val → Fin p.k.val → ZMod q)
  (co : TailA.Coins (ZMod q) (Kx p.e.val (p.beta.val : ZMod q)) p.m.val p.k.val p.decs.ell.val p.decs.eta.val)

/-- The remaining rounds of the specification's prover. -/
noncomputable abbrev restA (r : ℕ) (h : Digest) ms xs :=
  (ParamsA.tail p z.bits.val B p₀ p₁).iop.rounds (m := Id) ((ParamsA.codec p z.bits.val enc).oracle B hashFn)
    s W co r h ms xs

/-- After `j` sumcheck rounds: `R` is what the remaining rounds give, the challenges extend `ys`, the newest
one passes its test, `out` holds the messages and `rs` the sumcheck challenges. -/
def ScState (R : Option (Digest × List (TailA.Msg (ZMod q) (Kx p.e.val (p.beta.val : ZMod q))
    (p.k.val + p.decs.ell.val) p.decs.eta.val (p.p1.rows.val + p.p2.rows.val)) × List (Raw B)))
    (ys : List (Raw B)) (pre : List Word) (L j : ℕ) (h : Digest) (out : List U64)
    (rs : List (Kx p.e.val (p.beta.val : ZMod q))) : Prop :=
  ∃ ms xs tl, xs.length = 2 + j ∧ ms.length = 2 + j ∧
    xs ++ [rawChal (Decs.dom p.decs) B (2 + j) h] = ys ++ tl ∧
    (∀ ms', (ParamsA.tail p z.bits.val B p₀ p₁).ok s ms' (ys ++ tl) = true) ∧
    R = restA z B p p₀ p₁ enc s W co (p.mu.val + 1 - j) h ms xs ∧
    wordsV out = pre ++ (ParamsA.codec p z.bits.val enc).encMsgs 0 ms ∧ out.length ≤ L + 16 * j ∧
    rs = (ParamsA.tail p z.bits.val B p₀ p₁).chalr (ys ++ tl) ∧ rs.length = j

variable {z p B p₀ p₁ enc s W co}

theorem isK_list {e : ℕ} [NeZero e] {β : ZMod q} (x y : Kx e β) :
    (List.range (e + e)).map (fun i => if i < e then kco x i else kco y (i - e)) =
      List.ofFn ((Kx.basis e β).repr x) ++ List.ofFn ((Kx.basis e β).repr y) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_append, List.length_ofFn, List.getElem_ofFn]
  have : i < e + e := by simpa using h1
  split_ifs with c
  · simp [kco, c]
  · simp [kco, show i - e < e by omega]

/-- One sumcheck round of the specification. -/
theorem ScState.step (hp : ParamsA.WF q p B) {R ys pre L j h out rs} (hy : ys.length = 3) (hj : j < p.mu.val)
    (hs : ScState z B p p₀ p₁ enc s W co R ys pre L j h out rs) {mw : List U64} {m} (hl : mw.length ≤ 16)
    (hm : m = TailA.roundMsg p.mu.val (TailA.tabA p.mu.val ((ParamsA.tail p z.bits.val B p₀ p₁).formA s
      (ys.getD 1 default) ((ParamsA.tail p z.bits.val B p₀ p₁).chalγ ys)))
      (TailA.tabW p.mu.val (TailA.rowW W co.ρ) (TailA.U₀ co) (TailA.U₁ co)) rs)
    (hw : wordsV mw = packF z.bits.val (List.ofFn ((Kx.basis _ _).repr m.1) ++ List.ofFn ((Kx.basis _ _).repr m.2)))
    {h'} (hh : h' = hAbs (Decs.dom p.decs) (2 + j) h (wordsV mw)) {d}
    (hd : d = (Raw.unif q z.bits.val p.e.val (rawChal (Decs.dom p.decs) B (3 + j) h')).map
        (Kx.basis p.e.val (p.beta.val : ZMod q)).equivFun.symm) :
    ((∀ c, d = some c → c = 0 ∨ c = 1) → R = none) ∧ ∀ c, d = some c → c ≠ 0 → c ≠ 1 →
      ScState z B p p₀ p₁ enc s W co R ys pre L (j + 1) h' (out ++ mw) (rs ++ [c]) := by
  obtain ⟨ms, xs, tl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hs
  have hmu := hp.mu.2
  have hB := hp.decs.blocks.2.2
  have hlen : (ys ++ tl).length = 3 + j := by rw [← h3]; simp; omega
  have hmsg : (ParamsA.tail p z.bits.val B p₀ p₁).iop.msg s W co (ys ++ tl) = .s m := by
    show TailA.msg _ _ _ _ _ = _
    unfold TailA.msg
    rw [if_neg (by omega), if_neg (by omega), if_pos (by show _ < p.mu.val + 3; omega), hm, h8]
    simp only [TailA.chalγ, List.getD_append _ _ _ _ (show 1 < ys.length by omega),
      List.getD_append _ _ _ _ (show 2 < ys.length by omega)]
    rfl
  have henc : (ParamsA.codec p z.bits.val enc).msg (2 + j) (.s m) = some (wordsV mw) := by
    rw [hw]; exact if_pos (by omega)
  have e1 : R = restA z B p p₀ p₁ enc s W co (p.mu.val - j) h' (ms ++ [.s m]) (ys ++ tl) := by
    rw [h5, show p.mu.val + 1 - j = p.mu.val - j + 1 by omega, restA,
      rounds_succ _ _ _ _ _ _ _ _ _ (by omega) hB (x := rawChal (Decs.dom p.decs) B (2 + j) h) (mi := .s m)
        (by rw [h1]; rfl) (by rw [h3, hmsg]), h3, if_pos (show (ParamsA.tail p z.bits.val B p₀ p₁).iop.ok s _ _ = true from h4 _), h1, oracle_absorb _ _ (by omega) henc, hh]
    rfl
  have hok : ∀ ms', (ParamsA.tail p z.bits.val B p₀ p₁).ok s ms' (ys ++ tl ++ [rawChal (Decs.dom p.decs) B (3 + j) h']) =
      d.elim false fun r => decide (r ≠ 0 ∧ r ≠ 1) := fun ms' => by
    unfold TailA.ok
    simp only [List.length_append, List.length_singleton, List.getLastD_concat] at hlen ⊢
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
      show TailA.decr _ (rawChal (Decs.dom p.decs) B (3 + j) h') = d from hd.symm]
    cases d <;> rfl
  constructor
  · intro hc
    rw [e1, show p.mu.val - j = p.mu.val - j - 1 + 1 by omega, restA,
      rounds_succ _ _ _ _ _ _ _ _ _ (by omega) hB (x := rawChal (Decs.dom p.decs) B (3 + j) h') (by rw [hlen]; rfl) rfl,
      if_neg]
    show ¬ TailA.ok _ _ _ _ = true
    rw [hok]
    cases d with
    | none => simp
    | some c => have := hc c rfl; simp; tauto
  · rintro c rfl c0 c1
    refine ⟨ms ++ [.s m], ys ++ tl, tl ++ [rawChal (Decs.dom p.decs) B (3 + j) h'], by omega, by simp; omega,
      by rw [List.append_assoc, show 2 + (j + 1) = 3 + j by omega], fun ms' => ?_, ?_, ?_, ?_, ?_, by simp [h9]⟩
    · rw [← List.append_assoc, hok]; simp [c0, c1]
    · rw [e1]; congr 1; omega
    · rw [encMsgs_append, zero_add, h2, henc, ← List.append_assoc, ← h6]; simp [wordsV]
    · simp; omega
    · rw [h8, ← List.append_assoc]
      unfold TailA.chalr
      rw [List.drop_append_of_le_length (l₁ := ys ++ tl) (by omega), List.map_append]
      congr 2
      show c = Option.getD (Option.map _ _) 0
      rw [← hd]; rfl

theorem sumcheck_spec (hz : Zq.WF z q) (hp : ParamsA.WF q p B) {R ys pre L} (hy : ys.length = 3) (hL : L ≤ 2 ^ 29)
    (h0 : Array U64 num(digestWords)#usize) (a0 w0 : alloc.vec.Vec VecK) (out : VecU) {A Wt}
    (hA : A = TailA.tabA p.mu.val ((ParamsA.tail p z.bits.val B p₀ p₁).formA s
      (ys.getD 1 default) ((ParamsA.tail p z.bits.val B p₀ p₁).chalγ ys)))
    (hW : Wt = TailA.tabW p.mu.val (TailA.rowW W co.ρ) (TailA.U₀ co) (TailA.U₁ co))
    (ha : IsCube (2 ^ p.mu.val) p.k.val a0.val fun i => ext0 (A i))
    (hw : IsCube (2 ^ p.mu.val) p.k.val w0.val fun i c => (Wt i).coeff c)
    (hs : ScState z B p p₀ p₁ enc s W co R ys pre L 0 (digestV h0) out.val []) :
    nizk_a.sumcheck z p h0 a0 w0 out ⦃ r out' => match r with
      | none => R = none
      | some x => ∃ rs, IsKList x.1.val rs ∧
          ScState z B p p₀ p₁ enc s W co R ys pre L p.mu.val (digestV x.2) out'.val rs ⦄ := by
  unfold nizk_a.sumcheck nizk_a.sumcheck_loop
  have hmu := hp.mu
  have he := hp.ext.le
  have := usize_max_ge
  have hb := hz.bits48
  simp only [lift, bind_tc_ok]
  have key : loop (fun (x : VecU × Array U64 num(digestWords)#usize × alloc.vec.Vec VecK × alloc.vec.Vec VecK ×
      alloc.vec.Vec VecU × Bool × U32) => nizk_a.sumcheck_loop.body z p.decs p.k p.m p.mu p.e p.beta p.ext p.nw p.ne
        p.p1 p.p2 p.shape x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
      (out, h0, a0, w0, alloc.vec.Vec.with_capacity VecU (UScalar.cast .Usize p.mu), true, 0#u32)
      ⦃ o h r ok => if ok then ∃ rs, IsKList r.val rs ∧
          ScState z B p p₀ p₁ enc s W co R ys pre L p.mu.val (digestV h) o.val rs else R = none ⦄ := by
    apply loop.spec_decr_nat (fun x => p.mu.val - x.2.2.2.2.2.2.val)
      (fun x => x.2.2.2.2.2.2.val ≤ p.mu.val ∧ if x.2.2.2.2.2.1 then ∃ rs, IsKList x.2.2.2.2.1.val rs ∧
          ScState z B p p₀ p₁ enc s W co R ys pre L x.2.2.2.2.2.2.val (digestV x.2.1) x.1.val rs ∧
          IsCube (2 ^ (p.mu.val - x.2.2.2.2.2.2.val)) p.k.val x.2.2.1.val (fun i => ext0 (foldAll p.mu.val rs A i)) ∧
          IsCube (2 ^ (p.mu.val - x.2.2.2.2.2.2.val)) p.k.val x.2.2.2.1.val
            (fun i c => (foldAll p.mu.val rs Wt i).coeff c) else R = none)
    · rintro ⟨o, h, av, wv, r, ok, j⟩ ⟨a1, a2⟩
      dsimp only at a1 a2 ⊢
      unfold nizk_a.sumcheck_loop.body
      split
      · have hj : j.val < p.mu.val := by scalar_tac
        split
        · rename_i hok
          rw [if_pos hok] at a2
          obtain ⟨rs, b1, b2, b3, b4⟩ := a2
          have hrs : rs.length = j.val := by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ := b2; exact h
          have hol : o.val.length ≤ L + 16 * j.val := by obtain ⟨_, _, _, _, _, _, _, _, _, h, _⟩ := b2; exact h
          have hc := cast_u32 j
          step as ⟨i7, e7⟩
          step as ⟨i8, e8⟩
          step with shl32 as ⟨n, hn⟩
          have hn' : n.val = 2 ^ (p.mu.val - rs.length - 1) := by rw [hn]; congr 1; omega
          have hn2 : 2 ^ (p.mu.val - j.val) = n.val + n.val := by
            rw [hn, ← two_mul, ← pow_succ']; congr 1; omega
          have hn3 := pow_le_2048 (n := p.mu.val - j.val) (by omega)
          rw [hn2, ← deref_val] at b3 b4
          step with diffs_spec hz _ n b3 as ⟨da, hda⟩
          step with diffs_spec hz _ n b4 as ⟨dw, hdw⟩
          rw [← deref_val] at hda hdw
          step with cube_dot_spec hz hp _ _ n b3 b4 as ⟨m0, hm0⟩
          step with cube_dot_spec hz hp _ _ n hda hdw as ⟨m2, hm2⟩
          have l0 := IsVec.len hm0
          have l2 := IsVec.len hm2
          have l2' := (deref_val m2).symm ▸ l2
          step with extend_u64 m0 m2.deref (by omega) as ⟨m1, hm1⟩
          rw [deref_val] at hm1
          have hv := IsVec.append hm0 hm2
          rw [← hm1, ← deref_val] at hv
          step with packedF_spec hz _ hv as ⟨mw, hmw, hml⟩
          have hml' : mw.val.length ≤ 16 := by
            have : (p.e.val + p.e.val) * z.bits.val ≤ 16 * 48 := Nat.mul_le_mul (by omega) hb
            rw [hml, packedWords]; omega
          rw [isK_list] at hmw
          have := (deref_val mw).symm ▸ hml'
          step with extend_u64 o mw.deref (by omega) as ⟨o1, ho1⟩
          simp only [lift, bind_tc_ok]
          step as ⟨i10, e10⟩
          step with absorb_spec hp.decs as ⟨h1, hh1⟩
          step as ⟨i12, e12⟩
          step with challenge_spec hz p hp as ⟨oc, hoc⟩
          rw [deref_val] at ho1 hh1
          rw [e10, hc] at hh1
          rw [e12, hc] at hoc
          have st := b2.step hp hy hj hml' rfl (by
            rw [hmw, ← hA, ← hW]
            simp only [TailA.roundMsg, ← hn', TailA.dot, Finset.sum_range (n := p.k.val), ext0, Fin.is_lt, _root_.dite_true,
              Pi.sub_apply, Polynomial.coeff_sub, Fin.eta]) hh1 rfl
          cases oc with
          | none =>
            simp only [bind_tc_ok]
            step as ⟨j1, ej⟩
            exact ⟨by omega, st.1 hoc, by omega⟩
          | some c =>
            obtain ⟨x, hx, x0, x1, hK⟩ := hoc
            simp only [bind_assoc, bind_tc_ok]
            step with kmat_spec hz hp.ext _ ((deref_val c).symm ▸ hK) as ⟨mr, hmr⟩
            rw [← deref_val] at hmr
            step with folds_spec hz he _ _ _ p.k hmr b3 hda as ⟨av2, hav⟩
            step with folds_spec hz he _ _ _ p.k hmr b4 hdw as ⟨wv2, hwv⟩
            have := b1.1
            step as ⟨r2, hr2⟩
            step as ⟨j1, ej⟩
            refine ⟨by omega, ⟨rs ++ [x], ?_, ?_, ?_, ?_⟩, by omega⟩
            · rw [hr2]
              refine ⟨by simp [b1.1], fun i hi => ?_⟩
              rw [get_append]
              split_ifs with hc
              · rw [List.getD_append _ _ _ _ (by omega)]; exact b1.2 i (by omega)
              · obtain rfl : i = rs.length := by simp at hi; omega
                simpa [b1.1] using hK
            · rw [ej, ho1]; exact st.2 x hx x0 x1
            · rw [show p.mu.val - j1.val = p.mu.val - rs.length - 1 by omega, foldAll_snoc (by omega), ← hn']
              exact hav.congr fun i _ c hc => by simp [ext0, hc, Nizk.fold]
            · rw [show p.mu.val - j1.val = p.mu.val - rs.length - 1 by omega, foldAll_snoc (by omega), ← hn']
              exact hwv.congr fun i _ c hc => by simp [Nizk.fold]
        · rename_i hok
          rw [if_neg hok] at a2
          simpa using a2
      · have : j.val = p.mu.val := by scalar_tac
        simp only [WP.spec_ok, WP.uncurry']
        split_ifs at a2 ⊢
        · obtain ⟨rs, b1, b2, -⟩ := a2; exact ⟨rs, b1, this ▸ b2⟩
        · exact a2
    · refine ⟨by simp, ?_⟩
      rw [if_pos rfl]
      exact ⟨[], ⟨rfl, by simp⟩, hs, by simpa [foldAll_nil] using ha, by simpa [foldAll_nil] using hw⟩
  step with key as ⟨o, h, r, ok, hk⟩
  split_ifs at hk ⊢ <;> simpa using hk

end Sylvanite.Impl
