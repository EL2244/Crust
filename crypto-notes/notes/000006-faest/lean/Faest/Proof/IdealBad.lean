import Faest.Proof.IdealBadB
/-! The probability that a hidden key is tested. -/
namespace Faest.Ideal
open Prog hiding pure bind
variable {κ : Nat} {S : Sig} {α σ : Type} {H : Handler S (ChalSig κ) σ} {I : σ → Prop} {wrong isCall : S.Q → Bool}
  {ν b n p qs : Nat} {s : σ} {D : Draw} {ρ : Rat}
namespace BadP

/-- Entries made while their key had fewer than `2^127` entries. -/
def lights : Tab κ 128 → Tab κ 128
  | [] => []
  | e :: t => if cnt e.k t < 2 ^ 127 then e :: lights t else lights t

theorem cnt_cons (k : BitVec κ) (e : Ent κ 128) (t) : cnt k (e :: t) = cnt k t + if e.k = k then 1 else 0 := by
  simp [cnt, List.countP_cons]

theorem light_or {t : Tab κ 128} {e} (h : e ∈ t) : e ∈ lights t ∨ 2 ^ 127 ≤ cnt e.k t := by
  induction t with
  | nil => nomatch h
  | cons a t ih =>
    rw [cnt_cons, lights]
    rcases List.mem_cons.1 h with rfl | h
    · split
      · exact .inl List.mem_cons_self
      · right; omega
    · rcases ih h with h | h
      · left; split
        · exact List.mem_cons_of_mem _ h
        · exact h
      · right; omega

theorem lights_length (t : Tab κ 128) : (lights t).length ≤ t.length := by
  induction t with
  | nil => exact Nat.le_refl _
  | cons a t ih => rw [lights]; split <;> simp only [List.length_cons] <;> omega

theorem sum_pick (k : BitVec κ) (x : Rat) : lsum Enum.elems (fun k' => ind (k = k') * x) = x := by
  rw [lsum_mul_right]
  have := lsum_ind_eq_of_nodup (Enum.nodup (α := BitVec κ)) k
  rw [ind_true (Enum.complete k)] at this
  rw [lsum_congr fun a _ => ind_congr (eq_comm (a := k)), this, Rat.one_mul]

theorem sum_cnt (t : Tab κ 128) : lsum Enum.elems (fun k => (cnt k t : Rat)) = t.length := by
  induction t with
  | nil => exact lsum_zero _
  | cons e t ih =>
    have := sum_pick e.k 1
    rw [lsum_congr (g := fun k => cnt k t + ind (e.k = k) * 1) fun k _ => by
      rw [cnt_cons]; by_cases h : e.k = k
      · simp [h, ind_true]
      · simp [h, ind_false], lsum_add, ih, this]
    simp

theorem heavy_le (t : Tab κ 128) : lsum Enum.elems (fun k => ind (2 ^ 127 ≤ cnt k t)) ≤ 2 * t.length / 2 ^ 128 := by
  have : lsum Enum.elems (fun k => ind (2 ^ 127 ≤ cnt k t)) ≤ lsum Enum.elems fun k => 1 / 2 ^ 127 * (cnt k t : Rat) :=
    lsum_mono fun k _ => by
      have z : (0 : Rat) ≤ cnt k t := Rat.natCast_nonneg
      refine ind_le_of (by grind) fun h => ?_
      have := Rat.natCast_le_natCast.2 h
      push_cast at this; grind
  rw [lsum_mul_left, sum_cnt] at this; grind

def other (e : Ent κ 128) (cs : List (Chal κ)) : Rat := if e.fwd then mOut cs e.y else mIn cs e.x
def late (t : Tab κ 128) (cs : List (Chal κ)) : Rat := lsum (lights t) (other · cs)

noncomputable def hit (t : Tab κ 128) (a o : List Block) (k : BitVec κ) : Rat :=
  ind (∃ e ∈ t, e.k = k ∧ (e.x ∈ a ∨ e.y ∈ o))

theorem hits_le (t : Tab κ 128) (cs : List (Chal κ)) :
    lsum cs (fun c => lsum Enum.elems (hit t c.ins c.outs)) ≤
      chosen t cs + late t cs + cs.length * (2 * t.length / 2 ^ 128) := by
  have e : late t cs = lsum cs fun c => lsum (lights t) fun e => ind (if e.fwd then e.y ∈ c.outs else e.x ∈ c.ins) := by
    rw [late, lsum_comm]
    refine lsum_congr fun e _ => ?_
    unfold other; cases e.fwd
    · simp [mIn_eq]
    · simp [mOut_eq]
  rw [e, chosen, ← lsum_const, ← lsum_add, ← lsum_add]
  refine lsum_mono fun c _ => ?_
  have h1 := heavy_le t
  have h2 : (lsum Enum.elems fun k => lsum (lights t) fun e =>
      ind (e.k = k) * ind (if e.fwd then e.y ∈ c.outs else e.x ∈ c.ins)) =
      lsum (lights t) fun e => ind (if e.fwd then e.y ∈ c.outs else e.x ∈ c.ins) := by
    rw [lsum_comm]; exact lsum_congr fun e _ => sum_pick _ _
  rw [← h2]
  refine Rat.le_trans ?_ (Rat.add_le_add_left.2 h1)
  rw [← lsum_add, ← lsum_add]
  refine lsum_mono fun k _ => ?_
  have z1 := ind_nonneg (∃ e ∈ t, e.k = k ∧ if e.fwd then e.x ∈ c.ins else e.y ∈ c.outs)
  have z0 : ∀ e ∈ lights t, 0 ≤ ind (e.k = k) * ind (if e.fwd then e.y ∈ c.outs else e.x ∈ c.ins) :=
    fun _ _ => Rat.mul_nonneg (ind_nonneg _) (ind_nonneg _)
  have z2 := lsum_nonneg z0
  have z3 := ind_nonneg (2 ^ 127 ≤ cnt k t)
  refine ind_le_of (by grind) ?_
  rintro ⟨e, he, rfl, h⟩
  by_cases h1 : if e.fwd then e.x ∈ c.ins else e.y ∈ c.outs
  · rw [ind_true ⟨e, he, rfl, h1⟩]; grind
  · have h2 : if e.fwd then e.y ∈ c.outs else e.x ∈ c.ins := by
      cases hf : e.fwd <;> simp [hf] at h1 ⊢ <;> simpa [h1] using h
    rcases light_or he with hl | hl
    · have := le_lsum_of_mem z0 hl
      rw [ind_true h2, ind_true rfl] at this; grind
    · rw [ind_true hl]; grind

theorem sum_mem_le {l : List Block} (hl : l.Nodup) (a : List Block) : lsum l (fun x => ind (x ∈ a)) ≤ a.length :=
  lsum_ind_le_length hl fun _ _ h => h

theorem sum_other {l : List Block} (hl : l.Nodup) (c : CipherQ κ 128) {cs : List (Chal κ)} (he : Even cs) :
    lsum l (fun a => other (mk c a) cs) ≤ len cs := by
  have key (F : Chal κ → List Block) (hF : ∀ c ∈ cs, (F c).length = c.ins.length) :
      lsum l (fun a => lsum cs fun c => ind (a ∈ F c)) ≤ len cs := by
    rw [lsum_comm]
    clear he
    induction cs with
    | nil => exact Rat.le_refl
    | cons c cs ih =>
      have := ih fun c h => hF c (List.mem_cons_of_mem _ h)
      have h2 := sum_mem_le hl (F c)
      rw [hF c List.mem_cons_self] at h2
      rw [lsum_cons, len_cons]; push_cast; grind
  unfold other mk
  cases c.fwd
  · simpa [mIn_eq] using key (·.ins) fun _ _ => rfl
  · simpa [mOut_eq] using key (·.outs) he

theorem late_step {t : Tab κ 128} (ht : WF t) (c : CipherQ κ 128) {cs : List (Chal κ)} (he : Even cs) :
    (lazyE c t).expect (fun r => late r.2 cs) ≤ late t cs + 2 * len cs / 2 ^ 128 := by
  have l0 : (0 : Rat) ≤ len cs := Rat.natCast_nonneg
  have hk (a) : (mk c a).k = c.key := by unfold mk; split <;> rfl
  cases hf : find c t with
  | some a => rw [lazyE_hit hf, expect_pure]; grind
  | none =>
    by_cases hl : cnt c.key t < 2 ^ 127
    · have e : (lazyE c t).expect (fun r => late r.2 cs) =
          (lazyE c t).expect fun r => other (mk c r.1) cs + late t cs :=
        expect_congr_on (all_lazyE ht c) fun r hr => by
          rcases hr.2.2 with e | ⟨-, -, e⟩
          · have := hr.2.1; rw [e, hf] at this; nomatch this
          · rw [e, late, lights, hk, ite_eq_left hl]; rfl
      rw [e, expect_add, expect_const, expect_lazyE_fresh ht hf]
      have h1 := sum_other (nodup_unusedG 128 (used c t)) c he
      have h0 : 0 ≤ lsum (unusedG 128 (used c t)) fun a => other (mk c a) cs := lsum_nonneg fun a _ => by
        unfold other; split <;> exact Rat.natCast_nonneg
      generalize (lsum (unusedG 128 (used c t)) fun a => other (mk c a) cs) = X at *
      have h2 := Rat.natCast_le_natCast.2 (Nat.le_of_lt hl)
      push_cast at h2
      have hp : (0 : Rat) < 2 ^ 128 - cnt c.key t := by grind
      have i0 := Rat.le_of_lt (Rat.inv_pos.2 hp)
      have i1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hp)
      have i2 := Rat.mul_le_mul_of_nonneg_right (show (2 : Rat) ^ 127 ≤ 2 ^ 128 - cnt c.key t by grind) i0
      rw [i1] at i2
      have i3 := Rat.mul_le_mul_of_nonneg_right h1 i0
      have i4 := Rat.mul_le_mul_of_nonneg_left i2 l0
      rw [Rat.div_def]; grind
    · refine expect_le_on (all_lazyE ht c) fun r hr => ?_
      rcases hr.2.2 with e | ⟨-, -, e⟩
      · rw [e]; grind
      · rw [e, late, lights, hk, ite_eq_right hl]; unfold late; grind

theorem late_append (t : Tab κ 128) (a cs : List (Chal κ)) : late t (a ++ cs) = late t a + late t cs := by
  unfold late; rw [← lsum_add]
  refine lsum_congr fun e _ => ?_
  unfold other; split <;> simp [mIn, mOut, List.countP_append]

theorem hits_bound (hD : DrawOK D) (h : Sized H I wrong isCall ν b n) (hρ : Spread H D I wrong ρ)
    (h2 : 2 * b / 2 ^ 128 ≤ ρ) {B : Prog (S.cipher κ 128) α} (hB : B.Asks wrong 0)
    (hq : B.Asks isCall qs) (hp : B.Calls p) (hs : I s) :
    eWorld H D B s (fun _ t cs => lsum cs (fun c => lsum Enum.elems (hit t c.ins c.outs)) - chosen t cs) ≤
      p * (qs * ρ + 2 * ν * qs / 2 ^ 128) := by
  have b0 : (0 : Rat) ≤ b := Rat.natCast_nonneg
  have ρ0 : 0 ≤ ρ := by grind
  have := pot3 (h := world H D)
    (Φ := fun z r m => late z.2.1 z.2.2 + z.2.1.length * r * ρ + m * qs * ρ + p * (2 * ν * qs / 2 ^ 128))
    (f := fun z => lsum z.2.2 (fun c => lsum Enum.elems (hit z.2.1 c.ins c.outs)) - chosen z.2.1 z.2.2)
    (inv_step (p := p) (qs := qs) hD h) ?_ ?_ hB hq hp (inv_init hs)
  · refine Rat.le_trans this ?_
    simp [late, lights]; grind
  · rintro q ⟨s, t, cs⟩ r m hz hw h1 h3
    cases q with
    | inr c =>
      obtain ⟨m, rfl⟩ : ∃ r', m = r' + 1 := ⟨m - 1, by have := h3 rfl; omega⟩
      simp only [world, expect_bind, expect_pure, lft, Sum.elim_inr, Sum.isRight_inr, ite_true, Nat.add_sub_cancel,
        Bool.false_eq_true, ite_false]
      have r0 : (0 : Rat) ≤ r := Rat.natCast_nonneg
      have a := late_step hz.wf c hz.even
      have l := Rat.natCast_le_natCast.2 hz.len
      have u := Rat.natCast_le_natCast.2 hz.rem
      have v := Rat.mul_le_mul_of_nonneg_left h2 (show (0 : Rat) ≤ qs - r by grind)
      refine Rat.le_trans (expect_mono_on (all_lazyE hz.wf c) (g := fun x => late x.2 cs +
        ((t.length + 1) * r * ρ + m * qs * ρ + p * (2 * ν * qs / 2 ^ 128))) fun x hx => ?_) ?_
      · have : (x.2.length : Rat) ≤ t.length + 1 := by
          rcases hx.2.2 with e | ⟨-, -, e⟩
          · rw [e]; dsimp only; grind
          · rw [e]; simp
        have := Rat.mul_le_mul_of_nonneg_right this (Rat.mul_nonneg r0 ρ0)
        grind
      · rw [expect_add, expect_const]; push_cast at l ⊢
        dsimp only at a l; grind
    | inl q =>
      simp only [world, expect_bind, expect_pure]
      cases e : isCall q
      · refine expect_le_on (call_all hD h hw hz.inv) fun x hx => ?_
        have : x.2 = [] := by simpa [e] using hx.1.2.2.1
        simp [this, e]
      · obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := h1 e; omega⟩
        simp only [lft, Sum.elim_inl, e, ite_true, Nat.add_sub_cancel, Sum.isRight_inl, Bool.false_eq_true, ite_false,
          late_append, expect_add, expect_const]
        have a : (call H D q s).expect (fun x => late t x.2) ≤ (lights t).length * ρ := by
          unfold late; rw [expect_lsum]
          refine lsum_le_length_mul fun e _ => ?_
          unfold other; split
          · exact Rat.le_trans (call_out hD h hw hz.inv _) (by grind)
          · exact call_in hD h hw hz.inv hρ _
        have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (lights_length t)) ρ0
        push_cast; grind
  · rintro ⟨s, t, cs⟩ r m hz
    have a := hits_le t cs
    have n1 : (cs.length * t.length : Nat) ≤ qs * ν * p :=
      Nat.mul_le_mul (by have := hz.num; dsimp only at this; omega) (by have := hz.tab; dsimp only at this; omega)
    have n1 := Rat.natCast_le_natCast.2 n1
    have n2 := Rat.mul_nonneg (Rat.natCast_nonneg (a := t.length * r)) ρ0
    have n3 := Rat.mul_nonneg (Rat.natCast_nonneg (a := m * qs)) ρ0
    push_cast at n1 n2 n3
    dsimp only; grind

end BadP
open BadP

theorem bad_bound (hD : DrawOK D) (h : Sized H I wrong isCall ν b n) (hρ : Spread H D I wrong ρ) (h2 : 2 * b / 2 ^ 128 ≤ ρ)
    (hk : Hidden H D I wrong b) {B : Prog (S.cipher κ 128) α} (hB : B.Asks wrong 0) (hq : B.Asks isCall qs)
    (hp : B.Calls p) (hs : I s) :
    eWorld H D B s (fun _ t cs => ind (Bad t cs)) ≤ (eWorld H D B s (fun _ t cs => chosen t cs) +
      p * (qs * ρ + 2 * ν * qs / 2 ^ 128) + qs * b * (qs * ρ)) / 2 ^ κ := by
  have a := meets_bound hD h hρ h2 hk hB hq hp hs
  have c := hits_bound hD h hρ h2 hB hq hp hs
  have d := resample h hk (g := hit) (fun _ _ _ _ => ind_nonneg _) hB hs []
  unfold eWorld at *
  generalize B.simulate (world H D) (s, [], []) = P at *
  have e1 : P.expect (fun r => ind (Bad r.2.2.1 r.2.2.2)) ≤
      P.expect fun r => lsum r.2.2.2 (fun c => hit r.2.2.1 c.ins c.outs c.k) + meets r.2.2.2 :=
    expect_mono _ fun r => by
      have u := meets_ge r.2.2.2
      have v := ind_exists_le r.2.2.2 fun c => ∃ e ∈ r.2.2.1, e.k = c.k ∧ (e.x ∈ c.ins ∨ e.y ∈ c.outs)
      have w := ind_mono (p := ∃ e ∈ r.2.2.1, ∃ c ∈ r.2.2.2, Hit e c)
        (q := ∃ c ∈ r.2.2.2, ∃ e ∈ r.2.2.1, e.k = c.k ∧ (e.x ∈ c.ins ∨ e.y ∈ c.outs))
        fun ⟨e, he, c, hc, h⟩ => ⟨c, hc, e, he, h⟩
      refine Rat.le_trans (ind_or_le _ _) ?_
      unfold hit; grind
  have e2 : P.expect (fun r => lsum r.2.2.2 fun c => avg (hit r.2.2.1 c.ins c.outs)) =
      P.expect fun r => (2 ^ κ)⁻¹ * ((lsum r.2.2.2 (fun c => lsum Enum.elems (hit r.2.2.1 c.ins c.outs)) -
        chosen r.2.2.1 r.2.2.2) + chosen r.2.2.1 r.2.2.2) := by
    congr 1; funext r
    simp only [avg, lsum_div, card_bitVec]; push_cast
    rw [Rat.div_def]; grind
  rw [expect_add] at e1
  rw [e2, expect_mul_left, expect_add] at d
  have := Rat.mul_le_mul_of_nonneg_left c (Rat.le_of_lt (Rat.inv_pos.2 (two_pos κ)))
  simp only [Rat.div_def] at *; grind

end Faest.Ideal
