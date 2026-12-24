import Refine.Gyre.Proof.BandVerdict
import Refine.Gyre.Proof.Signed
/-! # What the responses leave in doubt -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust Classical
open _root_.Gyre.Circuit (nth)
open Mldsa (Poly)
variable {key : finish.Key} {rho : Rho} {t : Vec 6 Fq} {ch : finish.Challenge} {mu : Bytes} {w1 : Vec 6 (ZMod 16)}
  {D P M M' O : ℕ → Fq} {W : ℕ → ZMod 16} {E' : ℕ → ℤ} {x : finish.Doubt}

structure DoubtIs (x : finish.Doubt) (D P : ℕ → Fq) (W : ℕ → ZMod 16) (E : ℕ → ℤ) : Prop where
  (d : Reads x.d.val 1536 D) (w : Highs x.w1.val W) (e : Ints x.e.val E) (psi : Reads x.psi.val 2816 P)
  (z : Lists x.band.z.val 1280 (DoubtZ P)) (r : Lists x.band.r.val 1536 (DoubtR D P W E))
/-- The count of masks on the band. -/
def countOf (x : finish.Doubt) : ℕ := x.band.z.val.length + x.band.r.val.length
def Built (w : List U32) (e : List I64) (n : ℕ) (W : ℕ → ZMod 16) (E : ℕ → ℤ) : Prop :=
  w.length = n ∧ e.length = n ∧ ∀ k < n, (w[k]!).val = (W k).val ∧ (e[k]!).val = E k
theorem get_push {T : Type} [Inhabited T] (l : List T) (a : T) (k : ℕ) (hk : k ≤ l.length) :
    (l ++ [a])[k]! = if k < l.length then l[k]! else a := by
  split_ifs with c
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left c, ← List.getElem!_eq_getElem?_getD]
  · rw [List.getElem!_eq_getElem?_getD, show k = l.length by omega, List.getElem?_concat_length]; rfl
theorem Built.push {w : List U32} {e : List I64} {n : ℕ} (h : Built w e n W E') {a : U32} {c : I64} (ha : a.val = (W n).val)
    (hc : c.val = E' n) : Built (w ++ [a]) (e ++ [c]) (n + 1) W E' := by
  refine ⟨by simp [h.1], by simp [h.2.1], fun k hk => ?_⟩
  rw [get_push _ _ _ (by have := h.1; omega), get_push _ _ _ (by have := h.2.1; omega), h.1, h.2.1]
  split_ifs with c
  · exact h.2.2 k c
  · rw [show k = n by omega]; exact ⟨ha, hc⟩
theorem to_vec32 (s : Slice U32) : alloc.slice.Slice.to_vec core.clone.CloneU32 s ⦃ r => r.val = s.val ⦄ := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec core.clone.CloneU32 s fun _ _ => rfl)
  simp [e]
theorem doubt_new_spec (hk : KeyIs key rho t) (hc : ChallengeIs ch mu w1) {d psi : Slice U32} (hd : Reads d.val 1536 D)
    (hp : Reads psi.val 2816 P) :
    finish.Doubt.new key ch d psi ⦃ x => DoubtIs x D P (nth w1) (nth (scale (cOf mu w1) (low t))) ⦄ := by
  unfold finish.Doubt.new finish.Doubt.new_loop0
  set E' := nth (scale (cOf mu w1) (low t)) with hE
  refine spec_bind (index_loop _ (fun i (s : alloc.vec.Vec U32 × alloc.vec.Vec I64) => Built s.1.val s.2.val (256 * i) (nth w1) E')
    (fun s => Built s.1.val s.2.val 1536 (nth w1) E') _ _ _ (by simp) ⟨rfl, rfl, fun _ h => absurd h (by simp)⟩ ?_ ?_) ?_
  · rintro i it it' ⟨w, e⟩ hi en h
    have hi : i.val < 6 := hi
    simp only [finish.Doubt.new_loop0.body, en, bind_tc_ok, finish.Doubt.new_loop0_loop0]
    refine spec_bind (Mldsa.read_spec _ i hi) fun a ea => ?_
    rw [ea]
    refine spec_bind (low_spec hk hc hi) fun ct h0 => spec_bind (index_loop _
      (fun j (s : alloc.vec.Vec U32 × alloc.vec.Vec I64) => Built s.1.val s.2.val (256 * i.val + j) (nth w1) E')
      (fun s => Built s.1.val s.2.val (256 * (i.val + 1)) (nth w1) E') _ _ _ (by simp) h ?_ ?_)
      fun ⟨w', e'⟩ h' => (spec_ok _).2 ⟨_, rfl, h'⟩
    · rintro j it it' ⟨w, e⟩ hj en h
      have hj : j.val < 256 := hj
      have l1 := h.1; have l2 := h.2.1
      dsimp only at l1 l2
      simp only [finish.Doubt.new_loop0_loop0.body, en, bind_tc_ok, lift]
      refine spec_bind (Mldsa.read_spec _ i hi) fun a1 e1 => spec_bind (Mldsa.read_spec _ j hj) fun y ey => ?_
      step as ⟨w', ew⟩
      refine spec_bind (Mldsa.read_spec _ j hj) fun u eu => spec_bind (Mldsa.centre_spec u (eu ▸ (h0 _ hj).1)) fun c ec => ?_
      step as ⟨e', ee⟩
      refine ⟨_, rfl, ?_⟩
      show Built w'.val e'.val _ _ _
      rw [ew, ee]
      refine h.push (by rw [ey, e1]; exact hc.high _ hi _ hj) ?_
      rw [hE, ← (h0 _ hj).2, ← eu, ← ec]; simp
    · rintro it it' ⟨w, e⟩ en h
      simp only [finish.Doubt.new_loop0_loop0.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro it it' ⟨w, e⟩ en h
    simp only [finish.Doubt.new_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  rintro ⟨w, e⟩ ⟨h1, h2, h3⟩
  have hw : Highs w.val (nth w1) := ⟨h1.ge, fun k hk => (h3 k hk).1⟩
  have he : Ints e.val E' := ⟨h2.ge, fun k hk => ⟨(h3 k hk).2, (low_bound _ t k).trans (by norm_num)⟩⟩
  refine spec_bind (of_spec (w1 := w.deref) (e := e.deref) hd (deref_val w ▸ hw) (deref_val e ▸ he) hp) fun b hb => spec_bind (to_vec32 d) fun v hv =>
    spec_bind (to_vec32 psi) fun v1 hv1 => (spec_ok _).2 ⟨hv ▸ hd, hw, he, hv1 ▸ hp, hb.1, hb.2⟩
theorem goes_on_spec (h : DoubtIs x D P W E') : finish.Doubt.goes_on x ⦃ s => s = true ↔ countOf x ≤ 120 ⦄ := opens_spec h.z h.r
theorem doubt_opens_spec (h : DoubtIs x D P W E') :
    finish.Doubt.opens x ⦃ n => n.val = if countOf x ≤ 120 then countOf x else 0 ⦄ := by
  unfold finish.Doubt.opens
  refine spec_bind (goes_on_spec h) fun s hs => ?_
  cases s
  · rw [if_neg (mt hs.2 (by simp))]; exact (spec_ok _).2 rfl
  · rw [if_pos (hs.1 rfl)]; exact len_spec h.z h.r
theorem masks_spec (h : DoubtIs x D P W E') {ready : circuit.Ready} (hm : Reads ready.m.val 1280 M) (hm2 : Reads ready.m2.val 1536 M') :
    finish.Doubt.masks x ready ⦃ r => if countOf x ≤ 120 then
      Holds r.val (x.band.z.val.map (fun i => M i.val) ++ x.band.r.val.map fun k => M' k.val) else r.val = [] ⦄ := by
  unfold finish.Doubt.masks
  refine spec_bind (goes_on_spec h) fun s hs => ?_
  cases s
  · simp only [if_neg (mt hs.2 (by simp))]; exact zeros_spec 0#usize
  · simp only [if_pos (hs.1 rfl)]; exact shares_spec h.z h.r (by rwa [deref_val]) (by rwa [deref_val])
theorem doubt_refuses (h : DoubtIs x D P W E') (hn : ¬ countOf x ≤ 120) (o : Slice U32) :
    finish.Doubt.accepts x o ⦃ pass => pass = false ⦄ := by
  unfold finish.Doubt.accepts
  refine spec_bind (goes_on_spec h) fun s hs => ?_
  rw [if_neg (mt hs.1 hn)]; exact (spec_ok _).2 rfl
theorem doubt_accepts (h : DoubtIs x D P W E') (hn : countOf x ≤ 120) {o : Slice U32} (ho : Has o.val (countOf x) O) :
    let low k := Gyre.Band.verdict (D k) (W k) (E' k)
      (P (1280 + k) - 16 * maskOn (x.band.r.val.map (·.val)) O x.band.z.val.length 8192 k).val
    finish.Doubt.accepts x o ⦃ r => r = true ↔
      (∀ i < 1280, Gyre.Band.Inside (P i - 8 * maskOn (x.band.z.val.map (·.val)) O 0 32768 i).val) ∧
      (∀ k < 1536, low k ≠ none) ∧ ((Finset.range 1536).filter fun k => low k = some true).card ≤ 55 ⦄ := by
  unfold finish.Doubt.accepts
  refine spec_bind (goes_on_spec h) fun s hs => ?_
  rw [if_pos (hs.2 hn)]
  exact band_accepts_spec h.z h.r (by rw [deref_val]; exact h.d) (by rw [deref_val]; exact h.w) (by rw [deref_val]; exact h.e)
    (by rw [deref_val]; exact h.psi) ho
theorem doubt_signature (hk : KeyIs key rho t) (hc : ChallengeIs ch mu w1) (h : DoubtIs x D P W E') {m : Slice U32}
    (hm : Reads m.val 1280 M) (v : Gyre.Online.View) (hv : v.1 = w1)
    (hv' : ∀ i, v.2.1 i = P i - 8 * (((M i).val % 32768 : ℕ) : Fq)) :
    finish.Doubt.signature x key ch m ⦃ Signed key ch (Gyre.Online.signature (E rho) t (ctOf mu w1) (cOf mu w1) v 0) ⦄ := by
  unfold finish.Doubt.signature finish.Doubt.signature_loop
  refine spec_bind (response_spec (P := P) (by rw [deref_val]; exact h.psi.mono (by omega)) hm) fun flat hf => ?_
  generalize hF : (fun i => (((P i - 8 * (((M i).val % 32768 : ℕ) : Fq)).val / 8 : ℕ) : Fq) - 523776) = F at hf
  refine spec_bind (fill_loop _ (fun i (p : Poly) => ∀ j < 256, Is p.val[j]! (F (256 * i + j))) _ _ _ (by simp) (by simp) ?_ ?_)
    fun z hz => signed_tail hk hc z (fun c hc' => ?_) v hv 0 rfl
  · intro i it it' z _ hi en _ _
    have hi : i.val < 5 := hi
    simp only [finish.Doubt.signature_loop.body, en, bind_tc_ok]
    refine spec_bind (element_spec (n := 1280) (f := F) (by rw [deref_val]; exact hf.reads) (by omega)) fun p hp => ?_
    step as ⟨y, hy⟩
    exact ⟨p, hp, by rw [hy]⟩
  · intro it it' z en
    simp [finish.Doubt.signature_loop.body, en]
  · have := hz.1 (c / 256) (by simp) (show c / 256 < 5 by omega) (c % 256) (Nat.mod_lt _ (by norm_num))
    rw [Nat.div_add_mod] at this
    refine Is.of_eq this ?_
    rw [Gyre.Circuit.nth_lt _ (show c < 5 * 256 from hc'), ← hF]
    show _ = (((v.2.1 ⟨c, hc'⟩).val / 8 : ℕ) : Fq) - 523776 - ((0 : ℤ) : Fq)
    rw [hv', Int.cast_zero, sub_zero]
end Refine.Gyre
