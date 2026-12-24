import Ml87.Glaze.Moulin.Proof.Engine.SoundOpenLin
import Ml87.Glaze.Moulin.Proof.Engine.SoundRing
-- A copy of `Moulin.Proof.Engine.SoundOpenFrac`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Sound
open Classical Finset
variable {G : Setup} {D : Scene G} {j : Party G} {V : Field G → O} {γ γ' : O} {z z' : Part G → O}
attribute [local irreducible] strand low fold lift Z onCo uncell invQ

theorem cong_miss (l : Relation G) : Cong Q0 (miss D V γ z l) (γ * V (.line l) - D.plain z l) := cong_cen _ _
theorem cong_diff (hγ : Gap γ) (hγ' : Gap γ') (l : Relation G) :
    Cong Q0 (D.plain (fun p => γ' * z p - γ * z' p) l + (γ' * miss D V γ z l - γ * miss D V γ' z' l)) 0 := by
  have hL := lin_plain D l
  rw [show (fun p => γ' * z p - γ * z' p) = (fun p => γ' * z p) - (fun p => γ * z' p) from rfl, hL.sub,
    hL.mul _ hγ'.in128, hL.mul _ hγ.in128]
  refine ((Cong.refl Q0 _).add (((Cong.refl Q0 γ').mul (cong_miss l)).sub ((Cong.refl Q0 γ).mul (cong_miss l)))).trans
    (cong_of_eq ?_)
  ring
theorem size_diff (hγ : Gap γ) (hγ' : Gap γ') (x x' : O) {b : ℕ} (hx : size x ≤ b) (hx' : size x' ≤ b) :
    size (γ' * x - γ * x') ≤ 128 * b := by
  have := hγ'.size_mul x; have := hγ.size_mul x'; have := size_sub (γ' * x) (γ * x'); omega
theorem In.line {l : Relation G} (hV : ∀ f : Field G, f.step = 1 → In f.stride (V f)) (hl : l.stride = 16)
    (hs : (Field.line l).step = 1) : In 16 (V (.line l)) := by
  have := hV _ hs; rwa [show (Field.line l).stride = 16 from hl] at this

theorem one_fraction (hD : Fit D j) (hV : ∀ f : Field G, f.step = 1 → In f.stride (V f))
    (ho : Opening D V γ z) (ho' : Opening D V γ' z') (p : Part G) (hp : Fixed D p) : γ' * z p = γ * z' p := by
  have hg := ho.gap; have hg' := ho'.gap
  have i16 : In 16 γ ∧ In 16 γ' := ⟨In.mono (by norm_num) (by norm_num) hg.in128, In.mono (by norm_num) (by norm_num) hg'.in128⟩
  set d : Part G → O := fun p => γ' * z p - γ * z' p with hd
  set f : Relation G → O := fun l => γ' * miss D V γ z l - γ * miss D V γ' z' l with hf
  have cd (l : Relation G) : Cong Q0 (D.plain d l + f l) 0 := cong_diff hg hg' l
  have hrk : ∀ i ∈ D.t.old, ∀ e, d (.rk i e) = 0 := by
    intro i hi
    have inm (z : Part G → O) (γ : O) (h : In 16 γ) (hz : ∀ e, In 16 (z (.rk i e))) (e : Fin 6) :
        In 16 (miss D V γ z (.ua i e)) :=
      in_cen (by norm_num) _ (In.sub (by norm_num) (In.mul (by norm_num) h (In.line hV rfl rfl))
        (In_sum (by norm_num) _ _ fun e' _ => In.mul (by norm_num) (hD.rings.1 e e') (hz e')))
    have hz := ho.ua i hi; have hz' := ho'.ua i hi
    have := hD.binding.1 (fun e => d (.rk i e)) (fun e => f (.ua i e)) (fun e => ⟨
      In.sub (by norm_num) (In.mul (by norm_num) i16.2 (hz e).1) (In.mul (by norm_num) i16.1 (hz' e).1),
      In.sub (by norm_num) (In.mul (by norm_num) i16.2 (inm z γ i16.1 (fun e => (hz e).1) e))
        (In.mul (by norm_num) i16.1 (inm z' γ' i16.2 (fun e => (hz' e).1) e)),
      (size_diff hg hg' _ _ (hz e).2.1 (hz' e).2.1).trans (by norm_num),
      (size_diff hg hg' _ _ ((hz e).2.2) ((hz' e).2.2)).trans (by norm_num)⟩) fun e => cen_eq_zero (cd (.ua i e))
    exact fun e => congrFun this.1 e
  have hsum : ∀ g : Fin 32, (∑ i ∈ D.t.old, ∑ e, D.s.W i g e * d (.rk i e)) = 0 := fun g =>
    sum_eq_zero fun i hi => sum_eq_zero fun e _ => by rw [hrk i hi e, mul_zero]
  have gap (a x : O) (ha : size a ≤ 128 * (256 * 4600)) (hx : size x ≤ 128 * (256 * 4600))
      (h : Cong Q0 (Θ • a + x) 0) : a = 0 := by
    have e : Θ = ((2 ^ 40 : ℕ) : ℤ) := by norm_num
    have h' : Cong Q0 (((2 ^ 40 : ℕ) : ℤ) • a) (-x) := by
      have := h.sub (Cong.refl Q0 x); rwa [add_sub_cancel_right, zero_sub, e] at this
    refine zero_of_gap h' ?_ ?_
    · rw [size_neg]; exact lt_of_le_of_lt hx (by norm_num)
    · rw [size_neg]
      have h1 : 2 ^ 40 * size a ≤ 2 ^ 40 * (128 * (256 * 4600)) := Nat.mul_le_mul_left _ ha
      have h2 : 2 ^ 40 * (128 * (256 * 4600)) + 128 * (256 * 4600) < Q0 := by norm_num
      omega
  have hkey : ∀ g : Fin 32, strand 16 (g % 16) (if g.val < 16 then d .sk else d .uk) = 0 := by
    intro g
    have h := cd (.ub g)
    rw [show D.plain d (.ub g) = (∑ i ∈ D.t.old, ∑ e, D.s.W i g e * d (.rk i e)) +
      Θ • strand 16 (g % 16) (if g.val < 16 then d .sk else d .uk) from rfl, hsum, zero_add] at h
    refine gap _ (f (.ub g)) ((size_strand (by norm_num) _ _).trans ?_) ?_ h
    · split_ifs
      exacts [size_diff hg hg' _ _ ho.keys.1 ho'.keys.1, size_diff hg hg' _ _ ho.keys.2.1 ho'.keys.2.1]
    · exact size_diff hg hg' _ _ (ho.ub _) (ho'.ub _)
  have hs (k : O) (hk : ∀ i < 16, strand 16 i k = 0) : k = 0 := by
    rw [← sum_strand (d := 16) (by norm_num) k]; exact sum_eq_zero fun i hi => by rw [hk i (mem_range.1 hi), mul_zero]
  have hsk : d .sk = 0 := hs _ fun i hi => by simpa [Nat.mod_eq_of_lt hi, hi] using hkey ⟨i, by omega⟩
  have huk : d .uk = 0 := hs _ fun i hi => by
    have := hkey ⟨16 + i, by omega⟩; simp only [show (16 + i) % 16 = i by omega, show ¬ 16 + i < 16 by omega] at this
    simpa using this
  have hck : d .ck = 0 := (hD.binding.2 (d .ck) (f .ca) ((size_diff hg hg' _ _ ho.keys.2.2 ho'.keys.2.2).trans (by norm_num))
    ((size_diff hg hg' _ _ ho.ca ho'.ca).trans (by norm_num)) (cen_eq_zero (cd .ca))).1
  have hcn : ∀ k, d (.cn k) = 0 := by
    intro k
    have h := cd (.cb k)
    have h0 : low (D.s.cb * d .ck) k = 0 := by
      rw [hck, mul_zero]; have := (lin1_low k).add 0 0; rw [add_zero] at this; simpa using this
    rw [show D.plain d (.cb k) = low (D.s.cb * d .ck) k + Θ • d (.cn k) from rfl, h0, zero_add] at h
    exact gap _ (f (.cb k)) (size_diff hg hg' _ _ (ho.cb k).1 (ho'.cb k).1)
      (size_diff hg hg' _ _ (ho.cb k).2 (ho'.cb k).2) h
  have hp0 : d p = 0 := by
    cases p with
    | rk i e => exact hrk i hp e
    | sk => exact hsk
    | uk => exact huk
    | ck => exact hck
    | cn k => exact hcn k
    | lk r => exact hp.elim
  exact sub_eq_zero.1 hp0

theorem fraction : Fraction := by
  intro G D j V hD hV
  by_cases h : ∃ γ z, Opening D V γ z
  · obtain ⟨γ0, z0, h0⟩ := h
    obtain ⟨δ, -, hδ⟩ := h0.gap.inv
    refine ⟨fun p => δ * z0 p, fun γ z ho p hp => ?_⟩
    have e := one_fraction hD hV h0 ho p hp
    have := hδ.mul (Cong.refl Q (z p))
    rw [one_mul] at this
    refine (cong_of_eq ?_).trans this
    rw [show γ * (δ * z0 p) = δ * (γ * z0 p) by ring, e]; ring
  · exact ⟨0, fun γ z ho => (h ⟨γ, z, ho⟩).elim⟩

theorem first_ua (D : Scene G) (x : FirstDraws G) (i : Party G) (e : Fin 6) :
    D.first x 0 (.line (.ua i e)) = pos Q0 (D.plain x.w (.ua i e) + x.e (.ua i e)) := by
  unfold Scene.first; exact congrArg _ (add_zero _)
theorem answer_honest {i : Party G} {x : FirstDraws G} (hD : Fit D j) (ho : Opening D V γ z)
    (hi : i ∈ D.t.old) (hx : Small i x) (hV : ∀ e, V (.line (.ua i e)) = D.first x 0 (.line (.ua i e))) (e : Fin 6) :
    z (.rk i e) = γ * x.w (.rk i e) := by
  have hg := ho.gap
  have i16 : In 16 γ := In.mono (by norm_num) (by norm_num) hg.in128
  have hrk (e : Fin 6) : In 16 (x.w (.rk i e)) ∧ size (x.w (.rk i e)) ≤ 48 := hx.w (.rk i e)
  have hua (e : Fin 6) : In 16 (x.e (.ua i e)) ∧ size (x.e (.ua i e)) ≤ 48 := hx.e (.ua i e)
  have hVe (e : Fin 6) : V (.line (.ua i e)) = pos Q0 (D.plain x.w (.ua i e) + x.e (.ua i e)) := by
    rw [hV e, first_ua]
  have hpl (z : Part G → O) (hz : ∀ e, In 16 (z (.rk i e))) (e : Fin 6) : In 16 (D.plain z (.ua i e)) :=
    In_sum (by norm_num) _ _ fun e' _ => In.mul (by norm_num) (hD.rings.1 e e') (hz e')
  have inV (e : Fin 6) : In 16 (V (.line (.ua i e))) := by
    rw [hVe e]; exact in_pos (by norm_num) _ (In.add (by norm_num) (hpl _ (fun e => (hrk e).1) e) (hua e).1)
  let dd : Fin 6 → O := fun e => z (.rk i e) - γ * x.w (.rk i e)
  let ff : Fin 6 → O := fun e => miss D V γ z (.ua i e) - γ * x.e (.ua i e)
  have hdd (e : Fin 6) : In 16 (dd e) ∧ size (dd e) ≤ 256 * 4600 := by
    refine ⟨In.sub (by norm_num) (ho.ua i hi e).1 (In.mul (by norm_num) i16 (hrk e).1), (size_sub _ _).trans ?_⟩
    have := (ho.ua i hi e).2.1; have := hg.size_mul (x.w (.rk i e)); have := (hrk e).2; omega
  have hff (e : Fin 6) : In 16 (ff e) ∧ size (ff e) ≤ 256 * 4600 := by
    refine ⟨In.sub (by norm_num) (in_cen (by norm_num) _ (In.sub (by norm_num) (In.mul (by norm_num) i16 (inV e))
      (hpl z (fun e => (ho.ua i hi e).1) e))) (In.mul (by norm_num) i16 (hua e).1), (size_sub _ _).trans ?_⟩
    have := (ho.ua i hi e).2.2; have := hg.size_mul (x.e (.ua i e)); have := (hua e).2; omega
  have hc (e' : Fin 6) : Cong Q0 (D.plain (fun p => z p - γ * x.w p) (.ua i e') + ff e') 0 := by
    have hV' : Cong Q0 (V (.line (.ua i e'))) (D.plain x.w (.ua i e') + x.e (.ua i e')) := by
      rw [hVe e']; exact cong_pos _ _
    have hL : D.plain (fun p => z p - γ * x.w p) (.ua i e') = D.plain z (.ua i e') - γ * D.plain x.w (.ua i e') := by
      rw [show (fun p => z p - γ * x.w p) = z - (fun p => γ * x.w p) from rfl, (lin_plain D _).sub,
        (lin_plain D _).mul _ hg.in128]
    rw [hL]
    exact ((Cong.refl Q0 _).add ((cong_miss (D := D) (V := V) (γ := γ) (z := z) (.ua i e')).sub (Cong.refl Q0 _))).trans
      (((Cong.refl Q0 _).add ((((Cong.refl Q0 γ).mul hV').sub (Cong.refl Q0 _)).sub (Cong.refl Q0 _))).trans
        (cong_of_eq (by ring)))
  have key := hD.binding.1 dd ff (fun e => ⟨(hdd e).1, (hff e).1, (hdd e).2, (hff e).2⟩) fun e' => cen_eq_zero (hc e')
  exact sub_eq_zero.1 (congrFun key.1 e)

theorem honestKeys : HonestKeys := by
  intro G D j V w γ z i x hD hw ho hi hx hV e
  exact ho.gap.cancel dvd_rfl ((hw γ z ho (.rk i e) hi).trans (cong_of_eq (answer_honest hD ho hi hx hV e)))
end Moulin.Engine.Sound
