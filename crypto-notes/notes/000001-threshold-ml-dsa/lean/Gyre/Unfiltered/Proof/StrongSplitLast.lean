import Gyre.Unfiltered.Proof.CarryDigits
import Gyre.Unfiltered.Proof.End
import Gyre.Unfiltered.Proof.EndSolve
import Gyre.Unfiltered.Proof.StrongPlan
import Gyre.Unfiltered.Proof.StrongSplitDraw
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.StrongSplit
open Classical Finset Gyre.Unfiltered.Ending Gyre.Unfiltered.Signs
open scoped ENNReal

def Keeps (T T' : Table) : Prop := ∀ x o, T x = some o → T' x = some o
def Knows (s : St) (T : Table) (y : Bytes) (o : Out) : Prop := s.set y = some o ∨ s.set y = none ∧ T y = some o

theorem Keeps.refl (T : Table) : Keeps T T := fun _ _ h => h
theorem Keeps.trans {T T' T'' : Table} (h : Keeps T T') (h' : Keeps T' T'') : Keeps T T'' :=
  fun x o hx => h' x o (h x o hx)
theorem Knows.mono {s : St} {T T' : Table} {y : Bytes} {o : Out} (h : Knows s T y o) (hk : Keeps T T') :
    Knows s T' y o := h.imp id fun h => ⟨h.1, hk _ _ h.2⟩
theorem Knows.table {s : St} {T : Table} {y : Bytes} {o : Out} (h : Knows s T y o) (hs : s.set y = none) :
    T y = some o := h.elim (fun h => by rw [hs] at h; cases h) fun h => h.2
theorem Knows.hash {s : St} {T : Table} {y : Bytes} {o : Out} (h : Knows s T y o) (f : Out → Coin.P Bool) :
    prob (s.hash y >>= f) T = prob (f o) T := by
  rcases h with h | ⟨h, h'⟩
  · rw [hash_some h, ret_bind]
  · rw [hash_none h, call_bind, prob_ask_some h']

theorem known_le {s : St} {T : Table} {L : Log} (hA : Apart L) (hT : Held T L) (hS : Held s.set L) (y : Bytes)
    {f g : Out → Coin.P Bool} {ε : ℝ≥0∞} (h : ∀ o T', Apart ((y, o) :: L) → Held T' ((y, o) :: L) → Keeps T T' →
      Knows s T' y o → prob (f o) T' ≤ prob (g o) T' + ε) :
    prob (s.hash y >>= f) T ≤ prob (s.hash y >>= g) T + (ε + L.length * 2⁻¹ ^ 512) := by
  cases hs : s.set y with
  | some o =>
    rw [hash_some hs, ret_bind, ret_bind, ← add_assoc]
    exact le_add_right (h o T (hA.again (hS _ _ hs)) (hT.cons _) (.refl T) (.inl hs))
  | none =>
    rw [hash_none hs, call_bind, call_bind]
    cases hy : T y with
    | some o =>
      rw [prob_ask_some hy, prob_ask_some hy, ← add_assoc]
      exact le_add_right (h o T (hA.again (hT _ _ hy)) (hT.cons _) (.refl T) (.inr ⟨hs, hy⟩))
    | none =>
      rw [prob_ask_none hy, prob_ask_none hy]
      refine mean_fresh L (fun o => prob_le_one _ _) fun o ho =>
        h o _ (hA.cons fun b hb _ => ho b hb) (hT.update y o) (fun x o' hx => ?_) (.inr ⟨hs, Function.update_self ..⟩)
      rw [Function.update_of_ne (by rintro rfl; rw [hy] at hx; cases hx), hx]

def Listed (A : Mat) (t : Vec 6 Fq) (tr : Bytes) (set : Table) (made : List Forgery) (T : Table) (L : Log) : Prop :=
  ∀ x out, set x = some out → x.length = 832 ∧ ∃ m o1 w1 z o, (tr ++ m, o1) ∈ L ∧ x = take 64 o1 ++ w1Encode w1 ∧
    T (take 48 out) = some o ∧ Near A t w1 z o ∧ triple A t m w1 z out o ∈ made

variable {A : Mat} {t : Vec 6 Fq} {tr : Bytes} {made : List Forgery} {T : Table} {L : Log}

theorem Listed.mono {set T' : Table} {made' : List Forgery} {L' : Log} (h : Listed A t tr set made T L)
    (hm : made ⊆ made') (hT : Keeps T T') (hL : L ⊆ L') : Listed A t tr set made' T' L' := fun x out hx =>
  let ⟨h0, m, o1, w1, z, o, h1, h2, h3, h4, h5⟩ := h x out hx
  ⟨h0, m, o1, w1, z, o, hL h1, h2, hT _ _ h3, h4, hm h5⟩
theorem Listed.unset {set : Table} (h : Listed A t tr set made T L) (out : Out) : set (take 48 out) = none := by
  cases hc : set (take 48 out) with
  | none => rfl
  | some o =>
    have := (h _ _ hc).1
    rw [length_take (by norm_num)] at this
    omega

def found (A : Mat) (f : Forgery) (made : List Forgery) : Vec 5 Fq :=
  ((made.map fun g => f.z - g.z).find? fun z => decide (short A z)).getD 0

theorem short_found {f g : Forgery} (hg : g ∈ made) (h : short A (f.z - g.z)) : short A (found A f made) := by
  unfold found
  cases hf : (made.map fun g => f.z - g.z).find? fun z => decide (short A z) with
  | none => exact absurd (decide_eq_true h) (List.find?_eq_none.1 hf _ (List.mem_map_of_mem hg))
  | some z => simpa using List.find?_some hf

theorem useHint_ne (r : Fq) : useHint true r ≠ useHint false r := by
  have key : ∀ x : ZMod 16, x + 1 ≠ x ∧ x - 1 ≠ x := by decide
  have step (c : Prop) [Decidable c] (x : ZMod 16) : (if c then x + 1 else x - 1) ≠ x := by
    split
    exacts [(key x).1, (key x).2]
  (rewrite [useHint_fun]; beta_reduce)
  simp only [if_true, Bool.false_eq_true, if_false]
  exact step _ _

theorem size_sub_le (x y : Fq) : (x - y).valMinAbs.natAbs ≤ x.valMinAbs.natAbs + y.valMinAbs.natAbs := by
  rw [sub_eq_add_neg, ← ZMod.natAbs_valMinAbs_neg y]
  exact size_add_le _ _

theorem listed_or_short {f : Forgery} {w1 : Vec 6 (ZMod 16)} {z : Vec 5 Fq} {out o : Out}
    (hz : infNorm f.z < 524288 - 196) (hct : f.ct = take 48 out) (hw : hinted A t f o = w1) (hn : Near A t w1 z o) :
    f = triple A t f.msg w1 z out o ∨ short A (f.z - z) := by
  by_cases e : f.z = z
  · left
    obtain ⟨msg, ct, z', h⟩ := f
    obtain rfl : z' = z := e
    obtain rfl : ct = take 48 out := hct
    refine congrArg (Forgery.mk msg (take 48 out) z') (funext fun k => ?_)
    have hk : useHint (h k) (resid A t z' o k) = w1 k := congrFun hw k
    cases hh : h k with
    | false => rw [hh] at hk; exact (decide_eq_false (not_not.2 hk)).symm
    | true => rw [hh] at hk; exact (decide_eq_true (hk ▸ (useHint_ne _).symm)).symm
  · refine .inr ⟨sub_ne_zero.2 e, infNorm_le_iff.2 fun i => ?_, infNorm_le_iff.2 fun k => ?_⟩
    · have h1 := infNorm_le_iff.1 (show infNorm f.z ≤ 524091 by omega) i
      have h2 := infNorm_le_iff.1 hn.1 i
      exact (size_sub_le _ _).trans (by omega)
    · obtain ⟨g, g0, g1, hg⟩ := hn.2 k
      have hk : useHint (f.h k) (resid A t f.z o k) = w1 k := congrFun hw k
      have h1 := useHint_near (f.h k) (resid A t f.z o k)
      have h2 : (-(g : Fq)).valMinAbs.natAbs ≤ 470652 := size_le (e := -g) (by simp) (by omega)
      have e : A.app (f.z - z) k = -(g : Fq) - (523776 * ((w1 k).val : Fq) - resid A t f.z o k) := by
        have : A.app (f.z - z) k = resid A t f.z o k - resid A t z o k := by
          simp only [resid, app_sub, Pi.sub_apply]; ring
        rw [this, hg]; ring
      rw [hk] at h1
      rw [e]
      exact (size_sub_le _ _).trans (by omega)

def either (A : Mat) (rho : Fin 32 → Fin 256) (t : Vec 6 Fq) (f : Forgery) (s : St × List Forgery) : Coin.P Bool :=
  passesFree A rho t f s.1 >>= fun b => pure (b || decide (short A (found A f s.2)))

variable {rho : Fin 32 → Fin 256} {f : Forgery} {s : St}

theorem winsStrongly_eq : winsStrongly A rho t f (s, made) =
    s.hash (pkEncode rho t) >>= fun tr => s.hash (take 64 tr ++ f.msg) >>= fun mu => s.hash f.ct >>= fun o =>
    s.hash (take 64 mu ++ w1Encode (hinted A t f o)) >>= fun out =>
    .ret (decide (infNorm f.z < 524288 - 196 ∧ f.ct = take 48 out) && decide (f ∉ made)) := by
  simp only [winsStrongly, verify, recompute, bind_assoc, pure_bind]; rfl
theorem either_eq : either A rho t f (s, made) =
    s.hash (pkEncode rho t) >>= fun tr => s.hash (take 64 tr ++ f.msg) >>= fun mu => s.hash f.ct >>= fun o =>
    s.hash (pkEncode rho t) >>= fun tr => s.hash (take 64 tr ++ f.msg) >>= fun mu' => s.hash f.ct >>= fun o' =>
    s.hash (take 64 mu' ++ w1Encode (hinted A t f o')) >>= fun out =>
    .ret ((decide (infNorm f.z < 524288 - 196 ∧ f.ct = take 48 out) &&
      (s.set (take 64 mu ++ w1Encode (hinted A t f o))).isNone) || decide (short A (found A f made))) := by
  simp only [either, passesFree, verify, recompute, bind_assoc, pure_bind]; rfl

theorem prob_ret_le {b b' : Bool} (h : b = true → b' = true) (T : Table) : prob (.ret b) T ≤ prob (.ret b') T := by
  cases b
  · rw [prob_false]; exact zero_le
  · rw [h rfl]

theorem last_call {tr' : Bytes} {mu o : Out} (htr : tr.length = 64) (htr' : tr'.length = 64) (hA : Apart L)
    (hP : Listed A t tr s.set made T L) (hmu : (tr' ++ f.msg, mu) ∈ L) (ho : Knows s T f.ct o) :
    prob (s.hash (take 64 mu ++ w1Encode (hinted A t f o)) >>= fun out =>
      .ret (decide (infNorm f.z < 524288 - 196 ∧ f.ct = take 48 out) && decide (f ∉ made))) T ≤
    prob (s.hash (take 64 mu ++ w1Encode (hinted A t f o)) >>= fun out =>
      .ret ((decide (infNorm f.z < 524288 - 196 ∧ f.ct = take 48 out) &&
        (s.set (take 64 mu ++ w1Encode (hinted A t f o))).isNone) || decide (short A (found A f made)))) T := by
  cases hs : s.set (take 64 mu ++ w1Encode (hinted A t f o)) with
  | none =>
    rw [← add_zero (prob (_ >>= fun out => .ret (_ || _)) T)]
    refine prob_bind_le fun r _ => ?_
    rw [add_zero]
    exact prob_ret_le (by simp only [Bool.and_eq_true, Bool.or_eq_true]; exact fun h => .inl ⟨h.1, rfl⟩) _
  | some out =>
    rw [hash_some hs, ret_bind, ret_bind]
    refine prob_ret_le (fun h => ?_) _
    obtain ⟨⟨hz, hct⟩, hf⟩ : (infNorm f.z < 524288 - 196 ∧ f.ct = take 48 out) ∧ f ∉ made := by simpa using h
    obtain ⟨-, m, o1, w1, z, o', h1, h2, h3, h4, h5⟩ := hP _ _ hs
    obtain ⟨e1, e2⟩ := List.append_inj h2 (by rw [length_take (by norm_num), length_take (by norm_num)])
    have e := hA _ hmu _ h1 (by simp [htr']) (by simp [htr]) e1
    obtain rfl : f.msg = m := (List.append_inj e (htr'.trans htr.symm)).2
    obtain rfl : o = o' := by
      have := ho.table (hct ▸ hP.unset out)
      rw [hct, h3] at this
      exact (Option.some.inj this).symm
    rcases listed_or_short hz hct (encodings.2.1 e2) h4 with e | e
    · exact absurd (e ▸ h5) hf
    · rw [decide_eq_true (short_found h5 e), Bool.or_true]

theorem last_le {D : ℕ} (htr : tr.length = 64) (hA : Apart L) (hT : Held T L) (hS : Held s.set L)
    (hP : Listed A t tr s.set made T L) (hD : L.length + 3 ≤ D) :
    prob (winsStrongly A rho t f (s, made)) T ≤ prob (either A rho t f (s, made)) T + cost D 3 := by
  rw [winsStrongly_eq, either_eq]
  refine (known_le (ε := cost D 2) hA hT hS _ fun tr' T1 hA1 hT1 k1 n1 => ?_).trans
    (add_le_add le_rfl (cost_succ (by omega)))
  refine (known_le (ε := cost D 1) hA1 hT1 (hS.cons _) _ fun mu T2 hA2 hT2 k2 n2 => ?_).trans
    (add_le_add le_rfl (cost_succ (by simp; omega)))
  refine (known_le (ε := cost D 0) hA2 hT2 ((hS.cons _).cons _) _ fun o T3 hA3 _ k3 n3 => ?_).trans
    (add_le_add le_rfl (cost_succ (by simp; omega)))
  rw [((n1.mono k2).mono k3).hash, (n2.mono k3).hash, n3.hash]
  refine le_add_right (last_call htr (length_take (by norm_num) tr') hA3
    (hP.mono (List.Subset.refl _) ((k1.trans k2).trans k3) fun a ha => ?_) (by simp) n3)
  simp [ha]

end Gyre.Unfiltered.StrongSplit
