import Sylvanite.Proof.Leak.Code.Decs
import Sylvanite.Proof.Impl.NizkProveA
/-! What the sumcheck of the client's prover declassifies. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.LeakCode
open Impl Nizk Hash
open Leak (Dec.loop Pubs)
open Leak.Of.sylvanite_core
variable {q : ℕ} [Fact q.Prime] {z : zq.Zq} {B : ℕ} {p : nizk_a.ParamsA} [NeZero p.e.val]
  [Fact (Irreducible (Polynomial.X ^ p.e.val - Polynomial.C (p.beta.val : ZMod q)))]
  [DecidableEq (Kx p.e.val (p.beta.val : ZMod q))]
  {St : Type} {p₀ : Nizk.Proj q St p.m.val p.k.val p.p1.rows.val p.p1.cols.val}
  {p₁ : Nizk.Proj q St p.m.val p.k.val p.p2.rows.val p.p2.cols.val}

/-- `inv x l`: from state `x` the loop still declassifies `l`. -/
theorem loop_rel {α β : Type} (measure : α → ℕ) (inv : α → Pubs → Prop)
    (body : α → Result (ControlFlow α β)) (db : α → Result Pubs) (x : α) (l : Pubs)
    (h : ∀ x l, inv x l → db x ⦃ d => body x ⦃ r => match r with
      | .done _ => l = d
      | .cont y => measure y < measure x ∧ ∃ l', inv y l' ∧ l = d ++ l' ⦄ ⦄)
    (hx : inv x l) : Dec.loop body db x ⦃ d => d = l ⦄ := by
  refine Std.loop.spec_decr_nat (fun s => measure s.1) (fun s => ∃ l', inv s.1 l' ∧ s.2 ++ l' = l) _ _ _
    ?_ ⟨l, hx, rfl⟩
  rintro ⟨y, acc⟩ ⟨l', hy, e⟩
  obtain ⟨d, hd, hb⟩ := WP.spec_imp_exists (h y l' hy)
  obtain ⟨r, hr, hp⟩ := WP.spec_imp_exists hb
  simp only [hd, hr, bind_tc_ok]
  cases r with
  | done z => exact (WP.spec_ok _).2 (by rw [← e, hp])
  | cont z =>
    obtain ⟨h1, l2, h2, h3⟩ := hp
    exact (WP.spec_ok _).2 ⟨⟨l2, h2, by rw [← e, h3, List.append_assoc]⟩, h1⟩

variable (z p B) in
open Classical in
/-- What drawing a sumcheck challenge shows: the sampler's rejections, and whether the challenge is 0 or 1. -/
noncomputable def chalW (x : Raw B) : Words :=
  Sampler.rejects q z.bits.val p.e.val (x.stream 0) ++
    ((x.unif q z.bits.val p.e.val).map (Kx.basis p.e.val (p.beta.val : ZMod q)).equivFun.symm).elim []
      fun r => Words.bit (r = 0 ∨ r = 1)

variable (z p B p₀ p₁) in
/-- `ClientCfg.shown` for the parameters `p`. -/
noncomputable def shownA (_ : St) (ms : List (TailA.Msg (ZMod q) (Kx p.e.val (p.beta.val : ZMod q))
    (p.k.val + p.decs.ell.val) p.decs.eta.val (p.p1.rows.val + p.p2.rows.val))) (xs : List (Raw B)) : Words :=
  let x := xs.getLastD default
  let unif n := Sampler.rejects q z.bits.val n (x.stream 0)
  let z₀ := p₀.zok fun i => TailA.getZ ms (Fin.castAdd _ i)
  let z₁ := p₁.zok fun i => TailA.getZ ms (Fin.natAdd _ i)
  if xs.length = 1 then unif (p.decs.eta.val * (p.m.val + p.e.val + p.e.val))
  else if xs.length = 2 then x.binWords p.p1.rows.val p.p1.cols.val 0 ++
    x.binWords p.p2.rows.val p.p2.cols.val 1 ++ Words.bit z₀ ++ if z₀ then Words.bit z₁ else []
  else if xs.length = 3 then unif (p.e.val * (p.p1.rows.val + p.p2.rows.val))
  else chalW (q := q) z B p x

variable (z p B p₀ p₁) (enc : St → Option (List Byte)) (s : St) (W : Fin p.m.val → Fin p.k.val → ZMod q)
  (co : TailA.Coins (ZMod q) (Kx p.e.val (p.beta.val : ZMod q)) p.m.val p.k.val p.decs.ell.val p.decs.eta.val)

noncomputable abbrev restW (r : ℕ) (h : Digest) ms xs :=
  roundsW (ParamsA.codec p z.bits.val enc) (ParamsA.tail p z.bits.val B p₀ p₁).iop (shownA z B p p₀ p₁) s W co r h ms xs

/-- After `j` sumcheck rounds the remaining rounds show `l`, apart from the newest challenge. -/
def ScL (ys : List (Raw B)) (l : Words) (j : ℕ) (h : Digest) (rs : List (Kx p.e.val (p.beta.val : ZMod q))) : Prop :=
  ∃ ms xs tl, xs.length = 2 + j ∧ xs ++ [rawChal (Decs.dom p.decs) B (2 + j) h] = ys ++ tl ∧
    (∀ ms', (ParamsA.tail p z.bits.val B p₀ p₁).ok s ms' (ys ++ tl) = true) ∧
    restW z B p p₀ p₁ enc s W co (p.mu.val + 1 - j) h ms xs = shownA z B p p₀ p₁ s [] (ys ++ tl) ++ l ∧
    rs = (ParamsA.tail p z.bits.val B p₀ p₁).chalr (ys ++ tl) ∧ rs.length = j

variable {z p B p₀ p₁ enc s W co}

omit [DecidableEq (Kx p.e.val (p.beta.val : ZMod q))] in
theorem shownA_ms {xs} (h : 3 ≤ xs.length) (ms) : shownA z B p p₀ p₁ s ms xs = shownA z B p p₀ p₁ s [] xs := by
  simp only [shownA]
  simp only [show xs.length ≠ 1 by omega, show xs.length ≠ 2 by omega, if_false]

theorem ScL.last (hp : ParamsA.WF q p B) {ys l h rs} (hy : ys.length = 3)
    (hs : ScL z B p p₀ p₁ enc s W co ys l p.mu.val h rs) : l = [] := by
  obtain ⟨ms, xs, tl, h1, h3, h4, h5, -⟩ := hs
  have hmu := hp.mu.2
  rw [show p.mu.val + 1 - p.mu.val = 0 + 1 by omega, restW,
    roundsW_succ _ _ _ _ _ _ _ _ _ _ (by omega) hp.decs.blocks.2.2
      (x := rawChal (Decs.dom p.decs) B (2 + p.mu.val) h) (by rw [h1]; rfl) rfl, h3,
    shownA_ms (by simp; omega), roundsW_zero, ite_self] at h5
  exact (List.append_cancel_left h5).symm

theorem ScL.step (hp : ParamsA.WF q p B) {ys l j h rs} (hy : ys.length = 3) (hj : j < p.mu.val)
    (hs : ScL z B p p₀ p₁ enc s W co ys l j h rs) {mw : List U64} {m}
    (hm : m = TailA.roundMsg p.mu.val (TailA.tabA p.mu.val ((ParamsA.tail p z.bits.val B p₀ p₁).formA s
      (ys.getD 1 default) ((ParamsA.tail p z.bits.val B p₀ p₁).chalγ ys)))
      (TailA.tabW p.mu.val (TailA.rowW W co.ρ) (TailA.U₀ co) (TailA.U₁ co)) rs)
    (hw : wordsV mw = packF z.bits.val (List.ofFn ((Kx.basis _ _).repr m.1) ++ List.ofFn ((Kx.basis _ _).repr m.2)))
    {h'} (hh : h' = hAbs (Decs.dom p.decs) (2 + j) h (wordsV mw)) {d}
    (hd : d = (Raw.unif q z.bits.val p.e.val (rawChal (Decs.dom p.decs) B (3 + j) h')).map
        (Kx.basis p.e.val (p.beta.val : ZMod q)).equivFun.symm) :
    ∃ l', l = chalW (q := q) z B p (rawChal (Decs.dom p.decs) B (3 + j) h') ++ l' ∧
      ((∀ c, d = some c → c = 0 ∨ c = 1) → l' = []) ∧ ∀ c, d = some c → c ≠ 0 → c ≠ 1 →
      ScL z B p p₀ p₁ enc s W co ys l' (j + 1) h' (rs ++ [c]) := by
  obtain ⟨ms, xs, tl, h1, h3, h4, h5, h8, h9⟩ := hs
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
  have e1 : l = restW z B p p₀ p₁ enc s W co (p.mu.val - j) h' (ms ++ [.s m]) (ys ++ tl) := by
    rw [show p.mu.val + 1 - j = p.mu.val - j + 1 by omega, restW,
      roundsW_succ _ _ _ _ _ _ _ _ _ _ (by omega) hB (x := rawChal (Decs.dom p.decs) B (2 + j) h) (mi := .s m)
        (by rw [h1]; rfl) (by rw [h3, hmsg]), h3,
      if_pos (show (ParamsA.tail p z.bits.val B p₀ p₁).iop.ok s _ _ = true from h4 _), h1,
      oracle_absorb _ _ (by omega) henc, shownA_ms (by omega)] at h5
    rw [hh]; exact (List.append_cancel_left h5).symm
  set x' := rawChal (Decs.dom p.decs) B (3 + j) h'
  have hok : ∀ ms', (ParamsA.tail p z.bits.val B p₀ p₁).ok s ms' (ys ++ tl ++ [x']) =
      d.elim false fun r => decide (r ≠ 0 ∧ r ≠ 1) := fun ms' => by
    unfold TailA.ok
    simp only [List.length_append, List.length_singleton, List.getLastD_concat] at hlen ⊢
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show TailA.decr _ x' = d from hd.symm]
    cases d <;> rfl
  have hsh : ∀ ms', shownA z B p p₀ p₁ s ms' (ys ++ tl ++ [x']) = chalW (q := q) z B p x' := fun ms' => by
    simp only [shownA, List.length_append, List.length_singleton, List.getLastD_concat] at hlen ⊢
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have e2 := e1
  rw [show p.mu.val - j = p.mu.val - j - 1 + 1 by omega, restW,
    roundsW_succ _ _ _ _ _ _ _ _ _ _ (by omega) hB (x := x') (by rw [hlen]; rfl) rfl, hsh] at e2
  refine ⟨_, e2, fun hc => if_neg ?_, ?_⟩
  · show ¬ TailA.ok _ _ _ _ = true
    rw [hok]
    cases d with
    | none => simp
    | some c => have := hc c rfl; simp; tauto
  · rintro c rfl c0 c1
    refine ⟨ms ++ [.s m], ys ++ tl, tl ++ [x'], by omega,
      by rw [List.append_assoc, show 2 + (j + 1) = 3 + j by omega], fun ms' => ?_, ?_, ?_, by simp [h9]⟩
    · rw [← List.append_assoc, hok]; simp [c0, c1]
    · rw [← List.append_assoc, hsh, ← e2, e1]; congr 1; omega
    · rw [h8, ← List.append_assoc]
      unfold TailA.chalr
      rw [List.drop_append_of_le_length (l₁ := ys ++ tl) (by omega), List.map_append]
      congr 2
      show c = Option.getD (Option.map _ _) 0
      rw [← hd]; rfl

theorem sumcheck_dec (hz : Zq.WF z q) (hp : ParamsA.WF q p B) {ys l} (hy : ys.length = 3)
    (h0 : Array U64 num(digestWords)#usize) (a0 w0 : alloc.vec.Vec VecK) (out : VecU) (hL : out.val.length ≤ 2 ^ 29) {A Wt}
    (hA : A = TailA.tabA p.mu.val ((ParamsA.tail p z.bits.val B p₀ p₁).formA s
      (ys.getD 1 default) ((ParamsA.tail p z.bits.val B p₀ p₁).chalγ ys)))
    (hW : Wt = TailA.tabW p.mu.val (TailA.rowW W co.ρ) (TailA.U₀ co) (TailA.U₁ co))
    (ha : IsCube (2 ^ p.mu.val) p.k.val a0.val fun i => ext0 (A i))
    (hw : IsCube (2 ^ p.mu.val) p.k.val w0.val fun i c => (Wt i).coeff c)
    (hs : ScL z B p p₀ p₁ enc s W co ys l 0 (digestV h0) []) :
    nizk_a.sumcheck.dec z p h0 a0 w0 out ⦃ d => d = l ⦄ := by
  unfold nizk_a.sumcheck.dec nizk_a.sumcheck_loop.dec
  have hmu := hp.mu
  have he := hp.ext.le
  have := usize_max_ge
  have hb := hz.bits48
  simp only [lift, bind_tc_ok]
  apply loop_rel (fun (x : VecU × Array U64 num(digestWords)#usize × alloc.vec.Vec VecK × alloc.vec.Vec VecK ×
      alloc.vec.Vec VecU × Bool × U32) => p.mu.val - x.2.2.2.2.2.2.val)
    (fun x l => x.2.2.2.2.2.2.val ≤ p.mu.val ∧ if x.2.2.2.2.2.1 then ∃ rs, IsKList x.2.2.2.2.1.val rs ∧
      ScL z B p p₀ p₁ enc s W co ys l x.2.2.2.2.2.2.val (digestV x.2.1) rs ∧
      x.1.val.length ≤ 2 ^ 29 + 16 * x.2.2.2.2.2.2.val ∧
      IsCube (2 ^ (p.mu.val - x.2.2.2.2.2.2.val)) p.k.val x.2.2.1.val (fun i => ext0 (foldAll p.mu.val rs A i)) ∧
      IsCube (2 ^ (p.mu.val - x.2.2.2.2.2.2.val)) p.k.val x.2.2.2.1.val
        (fun i c => (foldAll p.mu.val rs Wt i).coeff c) else l = [])
  · rintro ⟨o, h, av, wv, r, ok, j⟩ l ⟨a1, a2⟩
    dsimp only at a1 a2 ⊢
    unfold nizk_a.sumcheck_loop.body nizk_a.sumcheck_loop.body.dec
    split
    · have hj : j.val < p.mu.val := by scalar_tac
      split
      · rename_i hok
        rw [if_pos hok] at a2
        obtain ⟨rs, b1, b2, hol, b3, b4⟩ := a2
        have hrs : rs.length = j.val := by obtain ⟨_, _, _, _, _, _, _, _, h⟩ := b2; exact h
        have hc := cast_u32 j
        refine both ?_
        step as ⟨i7, e7⟩
        refine both ?_
        step as ⟨i8, e8⟩
        refine both ?_
        step with shl32 as ⟨n, hn⟩
        have hn' : n.val = 2 ^ (p.mu.val - rs.length - 1) := by rw [hn]; congr 1; omega
        have hn2 : 2 ^ (p.mu.val - j.val) = n.val + n.val := by
          rw [hn, ← two_mul, ← pow_succ']; congr 1; omega
        have hn3 := pow_le_2048 (n := p.mu.val - j.val) (by omega)
        rw [hn2, ← deref_val] at b3 b4
        refine both ?_
        step with diffs_spec hz _ n b3 as ⟨da, hda⟩
        refine both ?_
        step with diffs_spec hz _ n b4 as ⟨dw, hdw⟩
        rw [← deref_val] at hda hdw
        refine both ?_
        step with cube_dot_spec hz hp _ _ n b3 b4 as ⟨m0, hm0⟩
        refine both ?_
        step with cube_dot_spec hz hp _ _ n hda hdw as ⟨m2, hm2⟩
        have l0 := IsVec.len hm0
        have l2 := IsVec.len hm2
        have l2' := (deref_val m2).symm ▸ l2
        refine both ?_
        step with extend_u64 m0 m2.deref (by omega) as ⟨m1, hm1⟩
        rw [deref_val] at hm1
        have hv := IsVec.append hm0 hm2
        rw [← hm1, ← deref_val] at hv
        refine both ?_
        step with packedF_spec hz _ hv as ⟨mw, hmw, hml⟩
        have hml' : mw.val.length ≤ 16 := by
          have : (p.e.val + p.e.val) * z.bits.val ≤ 16 * 48 := Nat.mul_le_mul (by omega) hb
          rw [hml, packedWords]; omega
        rw [isK_list] at hmw
        have := (deref_val mw).symm ▸ hml'
        refine both ?_
        step with extend_u64 o mw.deref (by omega) as ⟨o1, ho1⟩
        simp only [lift, bind_tc_ok]
        refine both ?_
        step as ⟨i10, e10⟩
        refine both ?_
        step with absorb_spec hp.decs as ⟨h1, hh1⟩
        refine both ?_
        step as ⟨i12, e12⟩
        refine WP.spec_mono (challenge_dec hz p hp i12 (by omega) h1) ?_
        rintro _ rfl
        step with challenge_spec hz p hp as ⟨oc, hoc⟩
        rw [deref_val] at ho1 hh1
        rw [e10, hc] at hh1
        rw [e12, hc] at hoc ⊢
        obtain ⟨l', hl', st1, st2⟩ := b2.step hp hy hj rfl (by
          rw [hmw, ← hA, ← hW]
          simp only [TailA.roundMsg, ← hn', TailA.dot, Finset.sum_range (n := p.k.val), ext0, Fin.is_lt, _root_.dite_true,
            Pi.sub_apply, Polynomial.coeff_sub, Fin.eta]) hh1 rfl
        cases oc with
        | none =>
          simp only [bind_tc_ok]
          step as ⟨j1, ej⟩
          exact ⟨by omega, l', by omega, st1 hoc, hl'⟩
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
          refine ⟨by omega, l', by omega, ⟨rs ++ [x], ?_, ?_, by rw [ho1]; simp; omega, ?_, ?_⟩, hl'⟩
          · rw [hr2]
            refine ⟨by simp [b1.1], fun i hi => ?_⟩
            rw [get_append]
            split_ifs with hc
            · rw [List.getD_append _ _ _ _ (by omega)]; exact b1.2 i (by omega)
            · obtain rfl : i = rs.length := by simp at hi; omega
              simpa [b1.1] using hK
          · rw [ej]; exact st2 x hx x0 x1
          · rw [show p.mu.val - j1.val = p.mu.val - rs.length - 1 by omega, foldAll_snoc (by omega), ← hn']
            exact hav.congr fun i _ c hc => by simp [ext0, hc, Nizk.fold]
          · rw [show p.mu.val - j1.val = p.mu.val - rs.length - 1 by omega, foldAll_snoc (by omega), ← hn']
            exact hwv.congr fun i _ c hc => by simp [Nizk.fold]
      · rename_i hok
        rw [if_neg hok] at a2
        simpa using a2
    · have : j.val = p.mu.val := by scalar_tac
      simp only [WP.spec_ok]
      split_ifs at a2
      · obtain ⟨rs, -, b2, -⟩ := a2; exact (this ▸ b2).last hp hy
      · exact a2
  · refine ⟨by simp, ?_⟩
    rw [if_pos rfl]
    exact ⟨[], ⟨rfl, by simp⟩, hs, by simpa using hL, by simpa [Impl.foldAll_nil] using ha, by simpa [Impl.foldAll_nil] using hw⟩

end Sylvanite.LeakCode
