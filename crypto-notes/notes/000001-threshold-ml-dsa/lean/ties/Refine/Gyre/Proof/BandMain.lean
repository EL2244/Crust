import Refine.Gyre.Proof.BandDoubt
import Refine.Gyre.Statement.Circuit
import Gyre.Band.Circuit.Proof.Finish
/-! # Completion with wide masks -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust Classical
open _root_.Gyre.Circuit (nth nth_lt nth_val nth_fun Circ opens pack unpack matAct scaleAct)
open _root_.Gyre.Band (bandZ bandR Accepts Opened)
variable {α : Type} {n : ℕ}

theorem opens_intro {v : ℕ → Fq} {f : (ℕ → Fq) → Circ Fq α} {call : Result field.Shares} {P : Slice U32 → List Fq → Circ Fq α → Prop}
    {k : ℕ} (hk : k = n) (hc : call ⦃ r => Has r.val n v ⦄)
    (hP : ∀ (o : Slice U32) (w : List Fq), Has o.val n (w.getD · 0) → P o w (f (w.getD · 0))) :
    Opens (opens 0 0 n v >>= f) k call P :=
  ⟨(List.range n).map v, fun w => f (w.getD · 0), rfl, by simp [hk], spec_mono hc fun _ h => holds_range.2 h,
    fun o w ho hw => hP o w (hk ▸ hw ▸ holds_iff.1 ho)⟩
theorem sort_val (B : Finset (Fin n)) {p : ℕ → Prop} (h : ∀ i : Fin n, i ∈ B ↔ p i) :
    (B.sort (· ≤ ·)).map Fin.val = (List.range n).filter fun i => decide (p i) := by
  rw [Gyre.Band.Circuit.sort_eq, ← List.map_coe_finRange_eq_range, List.filter_map]
  exact congrArg _ (List.filter_congr fun i _ => by simp [h])
theorem idxOf_val (I : List (Fin n)) (i : Fin n) : (I.map Fin.val).idxOf i.val = I.idxOf i := by
  induction I with
  | nil => rfl
  | cons a I ih => simp only [List.map_cons, List.idxOf_cons, ih, Fin.val_inj, beq_iff_eq, Bool.cond_eq_ite]
theorem maskOn_val (I : List (Fin n)) (O : ℕ → Fq) (s w : ℕ) [NeZero w] (i : Fin n) : maskOn (I.map Fin.val) O s w i =
    (((if i ∈ I then some (Fin.ofNat w (O (s + I.idxOf i)).val) else none).getD 0).val : ℕ) := by
  rw [maskOn, idxOf_val]
  by_cases c : i ∈ I
  · rw [if_pos c, if_pos (List.mem_map_of_mem c)]; rfl
  · rw [if_neg c, if_neg fun h => c ((List.mem_map_of_injective Fin.val_injective).1 h)]; simp
theorem card_val (p : ℕ → Prop) [DecidablePred p] : (Finset.univ.filter fun k : Fin n => p k).card = ((Finset.range n).filter p).card := by
  rw [← Finset.card_map Fin.valEmbedding]
  refine congrArg _ (Finset.ext fun k => ?_)
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_range]
  exact ⟨fun ⟨i, h, e⟩ => e ▸ ⟨i.2, h⟩, fun h => ⟨⟨k, h.1⟩, h.2, rfl⟩⟩
theorem places_map {z : List Usize} {I : List (Fin n)} (h : z.map (·.val) = I.map Fin.val) (m : Fin n → Fq) :
    z.map (fun i => nth m i.val) = I.map m := by
  have := congrArg (List.map (nth m)) h
  simpa only [List.map_map, Function.comp_def, nth_val] using this
/-- The flat verdict is the model's. -/
theorem accepts_iff (d : Vec 6 Fq) (e : Vec 6 ℤ) (w1 : Vec 6 (ZMod 16)) (P O : ℕ → Fq) (I : List (Fin (5 * 256)))
    (J : List (Fin (6 * 256))) :
    let low k := Gyre.Band.verdict (nth d k) (nth w1 k) (nth e k) (P (1280 + k) - 16 * maskOn (J.map Fin.val) O I.length 8192 k).val
    ((∀ i < 1280, Gyre.Band.Inside (P i - 8 * maskOn (I.map Fin.val) O 0 32768 i).val) ∧ (∀ k < 1536, low k ≠ none) ∧
      ((Finset.range 1536).filter fun k => low k = some true).card ≤ 55) ↔
    Accepts d e (w1, fun i => P i, fun k => P (1280 + k))
      (fun i => if i ∈ I then some (.ofNat _ (O (I.idxOf i)).val) else none,
        fun k => if k ∈ J then some (.ofNat _ (O (I.length + J.idxOf k)).val) else none) := by
  intro low
  have e1 (k : Fin (6 * 256)) : low k = Gyre.Band.verdict (d k) (w1 k) (e k) (P (1280 + k) - 16 *
      ((((if k ∈ J then some (Fin.ofNat 8192 (O (I.length + J.idxOf k)).val) else none).getD 0).val : ℕ) : Fq)).val := by
    simp only [low, nth_val, maskOn_val]
  unfold Accepts
  dsimp only
  simp only [← e1]
  rw [card_val (n := 6 * 256) fun k => low k = some true]
  refine and_congr ⟨fun h i => ?_, fun h i hi => ?_⟩ (and_congr ⟨fun h k => h k k.2, fun h k hk => h ⟨k, hk⟩⟩ Iff.rfl)
  · have := h i i.2
    rwa [maskOn_val, zero_add] at this
  · have := h ⟨i, hi⟩
    rwa [← zero_add (I.idxOf _), ← maskOn_val] at this

attribute [local irreducible] List.range opens bandZ bandR Accepts Gyre.Online.signature Finset.sort sampleInBall take w1Encode
  scale Mat.app E
theorem finishesWide : FinishesWide := by
  intro key rho t share s1 hk hs
  refine spec_mono (transformed_spec hk (holds_ofFn.1 hs).reads) fun hat hh ready r mu ⟨hxi, hm, hm2, hx, he, hd⟩ => ?_
  rw [holds_ofFn] at hxi hm hm2 hx he hd
  have hd' : Reads ready.d.deref.val 1536 (nth r.d) := by rw [deref_val]; exact hd.reads
  unfold Gyre.Band.Circuit.finish
  refine opens_intro rfl (digits_spec he.reads) fun o₁ l₁ h₁ => spec_mono (challenge_spec mu hd' h₁.reads) fun ch hc => ?_
  simp only [nth_val] at hc
  generalize (fun k : Fin (6 * 256) => ((unpack 5 16 (l₁.getD · 0) k : ℕ) : ZMod 16) + 1 - (r.d k).val) = w1 at hc ⊢
  refine opens_intro rfl ?_ fun o₂ l₂ h₂ => ?_
  · refine spec_bind (responses_spec hc (by rw [deref_val]; exact hh.reads) hxi.reads hx.reads) fun own ho =>
      spec_bind (masked_spec (by rw [deref_val]; exact ho) (by rw [deref_val]; exact hm.reads)
        (by rw [deref_val]; exact hm2.reads)) fun own' ho' => (spec_ok _).2 (ho'.congr fun i hi => ?_)
    unfold joined
    have hs2 : ((fun k => t k • (1 : Fq)) - matAct (E rho) s1) = t - (E rho).app s1 := by
      funext k; simp [Gyre.Circuit.matAct_eq]
    split_ifs with c
    · simp only [nth_lt _ (show i < 5 * 256 from c), Gyre.Circuit.scaleAct_eq, Pi.add_apply, nsmul_eq_mul]; rfl
    · simp only [nth_lt _ (show i - 1280 < 6 * 256 by omega), Gyre.Circuit.scaleAct_eq, hs2, Pi.add_apply, nsmul_eq_mul]; rfl
  generalize (fun i => l₂.getD i 0) = P at h₂ ⊢
  refine spec_mono (doubt_new_spec hk hc hd' h₂.reads) fun x hx' => spec_mono (goes_on_spec hx') fun small hsm =>
    spec_mono (doubt_opens_spec hx') fun n hn => ?_
  dsimp only
  have hI := hx'.z.trans (sort_val (bandZ (w1, fun i => P i, fun k => P (1280 + k))) (p := DoubtZ P) fun i => by
    unfold bandZ DoubtZ; simp).symm
  have hJ := hx'.r.trans (sort_val (bandR r.d (scale (cOf (bytes mu.val) w1) (low t)) (w1, fun i => P i, fun k => P (1280 + k)))
    (p := DoubtR (nth r.d) P (nth w1) (nth (scale (cOf (bytes mu.val) w1) (low t)))) fun i => by
    unfold bandR DoubtR; simp only [nth_val, Finset.mem_filter, Finset.mem_univ, true_and]).symm
  generalize (bandZ (w1, fun i => P i, fun k => P (1280 + k))).sort (· ≤ ·) = I at hI ⊢
  generalize (bandR r.d (scale (cOf (bytes mu.val) w1) (low t)) (w1, fun i => P i, fun k => P (1280 + k))).sort (· ≤ ·) = J at hJ ⊢
  have lI : x.band.z.val.length = I.length := by simpa using congrArg List.length hI
  have lJ : x.band.r.val.length = J.length := by simpa using congrArg List.length hJ
  have lc : countOf x = I.length + J.length := by rw [countOf, lI, lJ]
  have hmask := masks_spec hx' hm.reads hm2.reads
  by_cases c : countOf x ≤ 120
  · rw [if_pos (hsm.2 c), if_pos (lc ▸ c)]
    rw [if_pos c] at hn
    simp only [if_pos c, places_map hI, places_map hJ] at hmask
    refine ⟨hn ▸ c, opens_intro (hn.trans lc) (spec_mono hmask fun v hv => by simpa using holds_iff.1 hv) fun o₃ l₃ h₃ => ?_⟩
    have ha := doubt_accepts hx' c (lc ▸ h₃)
    rw [hI, hJ, lI] at ha
    refine spec_mono ha fun pass hp => ?_
    replace hp := hp.trans (accepts_iff r.d _ w1 P _ I J)
    cases pass
    · rw [if_neg (by simp), if_neg (mt hp.2 (by simp))]; rfl
    · rw [if_pos rfl, if_pos (hp.1 rfl)]
      refine opens_intro rfl ((spec_ok _).2 hm) fun o₄ l₄ h₄ => ⟨_, rfl, ?_⟩
      exact doubt_signature hk hc hx' h₄.reads _ rfl fun i => rfl
  · rw [if_neg (mt hsm.1 c), if_neg (lc ▸ c)]
    rw [if_neg c] at hn
    simp only [if_neg c] at hmask
    exact ⟨hn, rfl, hmask, doubt_refuses hx' c⟩
end Refine.Gyre
