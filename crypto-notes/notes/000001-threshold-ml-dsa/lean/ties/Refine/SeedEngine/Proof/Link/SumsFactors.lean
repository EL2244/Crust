import Refine.SeedEngine.Proof.Link.Factors
/-! # The factors of one word of numbers -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Link
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof hiding cell
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf)
open Common (Bytes)
variable {P : Plan} {y : Linked} {st : link.State}

theorem copied {row v s : List U32} {lo here hi : ℕ} (hr : row.length = 64) (h0 : ∀ a < 64, (row[a]!).val = 0)
    (hh : here = min (v.length - lo) 64) (hl : lo ≤ v.length) (e : hi = lo + here) (hs : s = List.slice lo hi v) :
    ∀ a < 64, ((row.setSlice! 0 s)[a]!).val = (v[lo + a]!).val := fun a ha => by
  have g1 : s.length = hi - lo := by subst hs; simp [List.slice]; omega
  have g2 : ∀ k < hi - lo, s[k]! = v[lo + k]! := fun k hk => by subst hs; simp [List.slice, List.getElem!_eq_getElem?_getD, hk]
  by_cases c : a < here
  · rw [← g2 a (by omega)]; simp_lists
  · rw [getElem!_neg v _ (by omega), show (default : U32).val = 0 from rfl]
    refine Eq.trans (congrArg _ ?_) (h0 a ha)
    simp_lists

theorem scale_spec (n : Usize) (a : U32) (i t : Usize) (out : Array (Array U32 64#usize) 20#usize) (hn : n.val ≤ 64)
    (ht : t.val < 20) (ha : a.val < modValue i.val) (hr : ∀ l < 64, ((out.val[t.val]!).val[l]!).val < modValue i.val) :
    link.State.exponents_loop0_loop0 ⟨0#usize, n⟩ a i out t ⦃ r => (∀ u ≠ t.val, r.val[u]! = out.val[u]!) ∧ ∀ l < 64,
      ((r.val[t.val]!).val[l]!).val = if l < n.val then ((out.val[t.val]!).val[l]!).val * a.val % modValue i.val else ((out.val[t.val]!).val[l]!).val ⦄ := by
  unfold link.State.exponents_loop0_loop0
  refine index_loop _ (fun k (r : Array (Array U32 64#usize) 20#usize) => (∀ u ≠ t.val, r.val[u]! = out.val[u]!) ∧ ∀ l < 64,
      ((r.val[t.val]!).val[l]!).val = if l < k then ((out.val[t.val]!).val[l]!).val * a.val % modValue i.val else ((out.val[t.val]!).val[l]!).val)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro l it it' o hl e ⟨g1, g2⟩
    simp only [link.State.exponents_loop0_loop0.body, e, bind_tc_ok]
    have lt : t.val < o.val.length := by have := o.property; scalar_tac
    have ez : ((o.val[t.val]!).val[l.val]!).val = ((out.val[t.val]!).val[l.val]!).val := by rw [g2 _ (by omega), if_neg (by omega)]
    apply spec_bind (Pₘ := fun m : U32 => m.val = ((out.val[t.val]!).val[l.val]!).val * a.val % modValue i.val)
    · have := mulMod_spec i ((o.val[t.val]!).val[l.val]!) a (ez ▸ hr _ (by omega)) ha
      rw [ez] at this
      split <;> rename_i c <;> simp only [c, if_true, if_false] at this
      all_goals
        refine spec_bind (Residue.at_spec o t (by scalar_tac)) fun a1 h1 => spec_bind (Residue.at_spec a1 l (by scalar_tac)) fun z hz => ?_
        subst h1 hz
        simpa only [c] using this
    intro m hm
    step as ⟨a2, back, h2, hb⟩
    step as ⟨a3, h3⟩
    have e2 : a2 = o.val[t.val]! := by rw [h2, getElem!_pos o.val _ lt]
    have ll : l.val < a2.val.length := by have := a2.property; scalar_tac
    refine ⟨_, rfl, fun u hu => ?_, fun j hj => ?_⟩
    · rw [hb, Residue.set_other _ _ _ (Ne.symm hu), g1 u hu]
    · rw [hb, Residue.set_same _ _ _ (by scalar_tac), h3, Array.set_val_eq, Groups.get_set ll]
      by_cases c : j = l.val
      · rw [if_pos c, if_pos (by omega), hm, c]
      · rw [if_neg c, e2, g2 j hj]
        split_ifs <;> first | rfl | omega
  · rintro it it' o e g
    simp only [link.State.exponents_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩

theorem exponents_spec (W : Words64) (h : LinkOk P) (hk : Known P st y) {n : ℕ} (hn : n < P.numbers.val.length) (word : Usize)
    (hw : word.val < wordsN P n) : link.State.exponents st (numbersAt P n) word ⦃ r =>
      ∀ t < sumCount (numbersAt P n).modulus.val, ∀ a < 64, ((r.val[t]!).val[a]!).val = factor P y n t (64 * word.val + a) ⦄ := by
  unfold link.State.exponents
  have hm := umax W
  have hc := (numbersOk h hn).2.1
  have hL := lanes_val
  have sz := (sizes (numbersOk h hn).1).2.1
  unfold wordsN at hw
  step as ⟨lo, hlo⟩
  rw [hL] at hlo
  step as ⟨i, hi⟩
  have key : ∀ here : Usize, here.val = min ((numbersAt P n).count.val - lo.val) 64 →
      (do let m ← Array.index_usize program.MODULI (numbersAt P n).modulus
          link.State.exponents_loop0 ⟨0#usize, m.sums⟩ st (numbersAt P n).factors (numbersAt P n).modulus
            (Array.repeat 20#usize (Array.repeat 64#usize 0#u32)) lo here)
      ⦃ r => ∀ t < sumCount (numbersAt P n).modulus.val, ∀ a < 64, ((r.val[t]!).val[a]!).val = factor P y n t (64 * word.val + a) ⦄ := fun here he => by
    step with moduli_spec _ (numbersOk h hn).1 as ⟨m, _, _, m9, _, _⟩
    unfold link.State.exponents_loop0
    have zero : ∀ t < 20, ∀ a : ℕ, (((Array.repeat 20#usize (Array.repeat 64#usize 0#u32)).val[t]!).val[a]!).val = 0 := fun t ht a => by
      rw [Array.repeat_val, getElem!_pos _ t (by simp; omega), List.getElem_replicate, Array.repeat_val]
      exact Residue.replicate_zero rfl _ _
    refine index_loop _ (fun k (x : Factors × Array (Array U32 64#usize) 20#usize) => x.1 = (numbersAt P n).factors ∧
      (∀ t < k, ∀ a < 64, ((x.2.val[t]!).val[a]!).val = factor P y n t (64 * word.val + a)) ∧
      ∀ t < 20, k ≤ t → ∀ a < 64, ((x.2.val[t]!).val[a]!).val = 0) _ _ _ _ (by simp) ⟨rfl, by simp, fun t ht _ a _ => zero t ht a⟩ ?_ ?_
    · rintro t it it' ⟨f, o⟩ ht e ⟨hf, g1, g2⟩
      dsimp only at hf g1 g2
      rw [m9] at ht
      have lt20 : t.val < (20#usize : Usize).val := by show t.val < 20; omega
      have lt : t.val < o.val.length := o.property ▸ lt20
      have next : ∀ r : Array (Array U32 64#usize) 20#usize, (∀ u ≠ t.val, r.val[u]! = o.val[u]!) →
          (∀ a < 64, ((r.val[t.val]!).val[a]!).val = factor P y n t.val (64 * word.val + a)) →
          (∀ u < t.val + 1, ∀ a < 64, ((r.val[u]!).val[a]!).val = factor P y n u (64 * word.val + a)) ∧
            ∀ u < 20, t.val + 1 ≤ u → ∀ a < 64, ((r.val[u]!).val[a]!).val = 0 := fun r r1 r2 =>
        ⟨fun u hu => if c : u = t.val then c ▸ r2 else by rw [r1 u c]; exact g1 u (by omega),
          fun u hu hu' => by rw [r1 u (by omega)]; exact g2 u hu (by omega)⟩
      simp only [link.State.exponents_loop0.body, e, bind_tc_ok]
      cases f with
      | Given j =>
        obtain ⟨h1, h2, h3, h4, h5⟩ := given_source h hk.at hn hf.symm ht
        dsimp only
        step as ⟨a1, back, e1, hb⟩
        step as ⟨s, back1, s1, s2, s3⟩
        step as ⟨v, hv⟩
        subst hv
        step as ⟨v1, hv1⟩
        subst hv1
        step as ⟨i1, hi1⟩
        step as ⟨z, z1, z2⟩
        have hlen : s.length = z.length := by rw [s2, z2]; omega
        step as ⟨z', hz⟩
        refine ⟨_, rfl, hf, next _ (fun u hu => ?_) fun a ha => ?_⟩
        · rw [hb, Residue.set_other _ _ _ (Ne.symm hu)]
        · rw [hb, Residue.set_same _ _ _ lt20, s3, hz, copied a1.property
            (fun a ha => by rw [e1, ← getElem!_pos o.val _ lt]; exact g2 _ lt20 le_rfl a ha) (h3 ▸ he) (by omega) hi1 z1 a ha, h5,
            show lo.val + a = 64 * word.val + a by omega]
      | Direct j a =>
        obtain ⟨h1, h2, h3, h4, hq, h5⟩ := direct_source h hk.at hn hf.symm ht
        dsimp only
        step as ⟨a1, back, e1, hb⟩
        step as ⟨s, back1, s1, s2, s3⟩
        step as ⟨v, hv⟩
        subst hv
        step as ⟨v1, hv1⟩
        subst hv1
        step as ⟨i1, hi1⟩
        step as ⟨z, z1, z2⟩
        have hlen : s.length = z.length := by rw [s2, z2]; omega
        step as ⟨z', hz⟩
        have row : ∀ l < 64, (((back (back1 z')).val[t.val]!).val[l]!).val =
            (((st.weights.val[j.val]).val[t.val]).val[64 * word.val + l]!).val := fun l hl => by
          rw [hb, Residue.set_same _ _ _ lt20, s3, hz, copied a1.property
            (fun a ha => by rw [e1, ← getElem!_pos o.val _ lt]; exact g2 _ lt20 le_rfl a ha) (h3 ▸ he) (by omega) hi1 z1 l hl,
            show lo.val + l = 64 * word.val + l by omega]
        have rq : ∀ l < 64, (((back (back1 z')).val[t.val]!).val[l]!).val < modValue (numbersAt P n).modulus.val :=
          fun l hl => row l hl ▸ under_get (modValue_pos _) h4 _
        have other : ∀ u ≠ t.val, (back (back1 z')).val[u]! = o.val[u]! := fun u hu => by rw [hb, Residue.set_other _ _ _ (Ne.symm hu)]
        split
        · simp only [bind_tc_ok]
          step with scale_spec _ a _ t _ (le_of_eq hL) lt20 hq rq as ⟨r, r1, r2⟩
          exact ⟨_, rfl, hf, next _ (fun u hu => (r1 u hu).trans (other u hu)) fun l hl => by
            rw [r2 l hl, if_pos (by omega), row l hl, h5]⟩
        · rename_i c
          have a1 : a.val = 1 := by simpa using c
          simp only [bind_tc_ok]
          step with scale_spec 0#usize a _ t _ (by simp) lt20 hq rq as ⟨r, r1, r2⟩
          exact ⟨_, rfl, hf, next _ (fun u hu => (r1 u hu).trans (other u hu)) fun l hl => by
            rw [r2 l hl, if_neg (by simp), h5, a1, Nat.mul_one, ← row l hl, Nat.mod_eq_of_lt (rq l hl)]⟩
    · rintro it it' ⟨f, o⟩ e ⟨-, g, -⟩
      simp only [link.State.exponents_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, m9 ▸ g⟩
  split
  · step as ⟨e, he⟩
    exact key _ (by scalar_tac)
  · simp only [bind_tc_ok]
    exact key _ (by scalar_tac)

end Refine.SeedEngine.Batch.Proof.Link
