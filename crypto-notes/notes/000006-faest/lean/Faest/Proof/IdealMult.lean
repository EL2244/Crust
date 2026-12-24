import Faest.Proof.IdealCore
import Faest.Proof.MultPot
/-! How many challenges share a block. -/
namespace Faest.Ideal
open Prog hiding pure bind
namespace Mu
open Mult (ch ch_zero)

theorem ch_one (n : Nat) : ch n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ch, ch_zero, ih]; omega
theorem le_ch_two (n : Nat) : n ≤ 1 + ch n 2 := by
  cases n with
  | zero => omega
  | succ n => simp only [ch, ch_one]; omega
theorem le_ch_three (n : Nat) : n ≤ 2 + ch n 3 := by
  cases n with
  | zero => omega
  | succ n => have := le_ch_two n; simp only [ch]; omega

variable {γ : Type} [Enum γ]

noncomputable def psi (j : Nat) (m : γ → Nat) : Rat := lsum Enum.elems fun v => (ch (m v) j : Rat)

theorem psi_nonneg (j) (m : γ → Nat) : 0 ≤ psi j m := lsum_nonneg fun _ _ => Rat.natCast_nonneg
theorem ch_le_psi (j) (m : γ → Nat) (v) : (ch (m v) j : Rat) ≤ psi j m :=
  le_lsum_of_mem (f := fun v => (ch (m v) j : Rat)) (fun _ _ => Rat.natCast_nonneg) (Enum.complete v)
theorem psi_zero (j) : psi (j + 1) (fun _ : γ => 0) = 0 := by unfold psi; simp [ch, lsum_zero]

variable [DecidableEq γ]

def add (m : γ → Nat) (L : List γ) : γ → Nat := fun v => m v + if v ∈ L then 1 else 0

theorem psi_add (j) (m : γ → Nat) (L) : psi (j + 1) (add m L) = psi (j + 1) m + lsum Enum.elems fun v => ind (v ∈ L) * ch (m v) j := by
  unfold psi
  rw [← lsum_add]
  refine lsum_congr fun v _ => ?_
  by_cases h : v ∈ L
  · simp only [add, ite_eq_left h, ind_true h, ch]; push_cast; grind
  · simp only [add, ite_eq_right h, ind_false h, Nat.add_zero]; grind

variable {β : Type} {p : Prog Sig.empty β} {L : β → List γ} {ρ B u r : Rat} {m : γ → Nat}

theorem psi_step (hv : ∀ v, p.expect (fun a => ind (v ∈ L a)) ≤ ρ) (j) :
    p.expect (fun a => psi (j + 1) (add m (L a))) ≤ psi (j + 1) m + ρ * psi j m := by
  simp only [psi_add]
  rw [expect_add, expect_const, expect_lsum, psi, psi, ← lsum_mul_left]
  refine Rat.add_le_add_left.2 (lsum_mono fun v _ => ?_)
  simp only [Rat.mul_comm (ind _)]
  rw [expect_mul_left, Rat.mul_comm ρ]
  exact Rat.mul_le_mul_of_nonneg_left (hv v) Rat.natCast_nonneg

theorem psi_one_step (hl : All (fun a => ((L a).length : Rat) ≤ B) p) :
    p.expect (fun a => psi 1 (add m (L a))) ≤ psi 1 m + B := by
  refine expect_le_on hl fun a ha => ?_
  rw [psi_add]
  simp only [ch_zero]
  have := lsum_ind_le_length (l := (Enum.elems : List γ)) (s := L a) Enum.nodup (p := (· ∈ L a)) fun _ _ h => h
  have e : (lsum Enum.elems fun v : γ => ind (v ∈ L a) * ((1 : Nat) : Rat)) = lsum Enum.elems fun v => ind (v ∈ L a) :=
    lsum_congr fun _ _ => by simp
  grind

/-- Bounds the expected number of pairs or triples on one block after `r` more units. -/
noncomputable def G (three : Bool) (ρ B : Rat) (m : γ → Nat) (r : Rat) : Rat :=
  if three then psi 3 m + ρ * r * psi 2 m + ρ * ρ * (r * r / 2) * psi 1 m + ρ * ρ * B * (r * r * r / 6)
  else psi 2 m + ρ * r * psi 1 m + ρ * B * (r * r / 2)

theorem G_step (hρ : 0 ≤ ρ) (hB : 0 ≤ B) (hu : 0 ≤ u) (hr : 0 ≤ r) (hl : All (fun a => ((L a).length : Rat) ≤ u * B) p)
    (hv : ∀ v, p.expect (fun a => ind (v ∈ L a)) ≤ u * ρ) (three) :
    p.expect (fun a => G three ρ B (add m (L a)) r) ≤ G three ρ B m (r + u) := by
  have h1 := psi_one_step (m := m) hl
  have h2 := psi_step (m := m) hv 1
  have h3 := psi_step (m := m) hv 2
  have n1 := psi_nonneg 1 m
  have mn := @Rat.mul_nonneg
  have ρr := mn hρ hr
  have uu := mn hu hu
  have ρρ := mn hρ hρ
  cases three
  · simp only [G, Bool.false_eq_true, ite_false, expect_add, expect_const, expect_mul_left]
    have a := Rat.mul_le_mul_of_nonneg_left h1 ρr
    have b := mn (mn hρ hB) uu
    grind
  · simp only [G, ite_true, expect_add, expect_const, expect_mul_left]
    have a := Rat.mul_le_mul_of_nonneg_left h2 ρr
    have b := Rat.mul_le_mul_of_nonneg_left h1 (c := ρ * ρ * (r * r / 2)) (mn ρρ (by have := mn hr hr; grind))
    have c := mn (mn ρρ uu) n1
    have d := mn (mn (mn ρρ hB) uu) hr
    have e := mn (mn (mn ρρ hB) uu) hu
    grind

omit [Enum γ] in
theorem add_nil (m : γ → Nat) : add m [] = m := by funext v; simp [add]

theorem G_mono (hρ : 0 ≤ ρ) (hB : 0 ≤ B) (hr : 0 ≤ r) {r'} (h : r ≤ r') (three) : G three ρ B m r ≤ G three ρ B m r' := by
  have hu : 0 ≤ r' - r := by grind
  have := G_step (p := .pure ()) (L := fun _ => []) (m := m) hρ hB hu hr
    (by simpa using Rat.mul_nonneg hu hB) (fun v => by simpa [ind_false] using Rat.mul_nonneg hu hρ) three
  simp only [expect_pure, add_nil] at this
  rwa [show r + (r' - r) = r' by grind] at this

theorem all_exists {P : β → Prop} {p : Prog Sig.empty β} (h : All P p) : ∃ a, P a := by
  induction p with
  | pure a => exact ⟨a, h⟩
  | unif n k ih => exact ih 0 (h 0)
  | query q => exact nomatch q

end Mu

variable {κ : Nat} {S : Sig} {α σ : Type} {H : Handler S (ChalSig κ) σ} {I : σ → Prop} {wrong isCall : S.Q → Bool}
  {ν b n p qs : Nat} {s : σ} {D : Draw} {ρ : Rat}

namespace Mu

theorem perm_mem (y : Block) (xs : List Block) (t : List (Block × Block)) (hd : xs.Nodup)
    (hf : ∀ x ∈ xs, t.lookup x = none) (hu : (t.map (·.2)).Nodup) (hl : t.length + xs.length ≤ 2 ^ 128) :
    ((mapList (ask (S := PrpSig)) xs).simulate lazyPerm t).expect (fun r => ind (y ∈ r.1)) ≤
      ind (y ∉ t.map (·.2)) * (xs.length / (2 ^ 128 - t.length)) := by
  induction xs generalizing t with
  | nil => simp [mapList, ind_false, Rat.div_def]
  | cons x xs ih =>
    rw [List.length_cons] at hl
    have ⟨hd1, hd2⟩ := List.nodup_cons.1 hd
    have ht : t.length < 2 ^ 128 := by omega
    simp only [mapList, simulate_bind, simulate_ask (S := PrpSig) lazyPerm, expect_bind, simulate_pure, expect_pure]
    rw [expect_lazyPerm_fresh (hf x (by simp)) hu ht]
    have hlen := length_unusedG hu
    rw [List.length_map] at hlen
    have hnd := nodup_unusedG 128 (t.map (·.2))
    have hmem := @mem_unusedG 128 (t.map (·.2))
    generalize unusedG 128 (t.map (·.2)) = U at hlen hnd hmem
    have hN : ((2 ^ 128 : Nat) : Rat) = 2 ^ 128 := Rat.natCast_pow _ _
    have hU : (U.length : Rat) = 2 ^ 128 - t.length := by
      have : U.length + t.length = 2 ^ 128 := by omega
      have := congrArg (Nat.cast : Nat → Rat) this
      rw [Rat.natCast_add, hN] at this; grind
    have hl' : (t.length : Rat) + xs.length + 1 ≤ 2 ^ 128 := by
      have := Rat.natCast_le_natCast.2 hl
      rw [hN] at this; push_cast at this; grind
    generalize (2 : Rat) ^ 128 = N at *
    have xn : (0 : Rat) ≤ xs.length := Rat.natCast_nonneg
    have step : lsum U (fun z => ((mapList (ask (S := PrpSig)) xs).simulate lazyPerm ((x, z) :: t)).expect
        fun r => ind (y ∈ z :: r.1)) ≤ lsum U fun z => ind (z = y) +
          ind (y ∉ t.map (·.2)) * (xs.length / (N - t.length - 1)) * (1 - ind (z = y)) := by
      refine lsum_mono fun z hz => ?_
      by_cases e : z = y
      · rw [ind_true e]
        exact Rat.le_trans (expect_le _ fun _ => ind_le_one _) (by grind)
      · have := ih ((x, z) :: t) hd2 (fun w hw => by
          rw [List.lookup_cons, beq_false_of_ne fun e : w = x => hd1 (e ▸ hw)]; exact hf w (by simp [hw]))
          (List.nodup_cons.2 ⟨hmem.1 hz, hu⟩) (by rw [List.length_cons]; omega)
        have e1 : ∀ r : List Block, ind (y ∈ z :: r) = ind (y ∈ r) := fun r => ind_congr (by simp [Ne.symm e])
        have e2 : ind (y ∉ ((x, z) :: t).map (·.2)) = ind (y ∉ t.map (·.2)) := ind_congr (by simp [Ne.symm e])
        rw [e2, List.length_cons] at this
        simp only [e1, ind_false e]
        push_cast at this
        rw [show N - (t.length + 1) = N - t.length - 1 by grind] at this
        grind
    refine Rat.le_trans (div_le_div_right' (by grind) step) ?_
    have e3 : lsum U (fun z => 1 - ind (z = y)) = U.length - lsum U fun z => ind (z = y) := by
      have := lsum_add U (fun z => 1 - ind (z = y)) fun z => ind (z = y)
      rw [lsum_congr (g := fun _ => 1) fun _ _ => by grind, lsum_const] at this; grind
    rw [lsum_add, lsum_mul_left, e3, lsum_ind_eq_of_nodup hnd, hU, ind_congr hmem, List.length_cons]
    by_cases hy : y ∈ t.map (·.2)
    · rw [ind_false (fun h => h hy)]; simp [Rat.div_def]
    · rw [ind_true hy]
      push_cast
      have : (xs.length : Rat) / (N - t.length - 1) * (N - t.length - 1) ≤ xs.length := by
        by_cases z : N - t.length - 1 = 0
        · rw [z, Rat.mul_zero]; exact xn
        · rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ z, Rat.mul_one]; exact Rat.le_refl
      rw [Rat.one_mul, Rat.one_mul]
      exact div_le_div_right' (by grind) (by grind)

end Mu
open Mu

theorem drawPerm_ok : DrawOK drawPerm := fun xs h => by
  refine ⟨all_bind.2 ((all_mapList_length _ xs).simulate _ _), fun y => ?_⟩
  have hl := length_le_card h
  rw [card_bitVec] at hl
  have := perm_mem y xs [] h (fun _ _ => rfl) List.nodup_nil (by rw [List.length_nil, Nat.zero_add]; exact hl)
  rw [ind_true (by simp), Rat.one_mul, List.length_nil] at this
  rw [drawPerm, expect_bind]
  generalize (2 : Rat) ^ 128 = N at *
  simpa [Rat.sub_eq_add_neg] using this

theorem drawUnif_ok : DrawOK drawUnif := fun xs h => by
  refine ⟨all_mapList_length _ xs, fun y => ?_⟩
  clear h
  induction xs with
  | nil => simp [drawUnif, mapList, ind_false, Rat.div_def]
  | cons x xs ih =>
    simp only [drawUnif, mapList, expect_bind, expect_pure, expect_bits] at *
    refine Rat.le_trans (avg_mono (g := fun a => ind (a = y) + xs.length / 2 ^ 128) fun a => ?_) ?_
    · refine Rat.le_trans (expect_mono _ (g := fun r => ind (a = y) + ind (y ∈ r)) fun r =>
        Rat.le_trans (ind_mono fun h => ?_) (ind_or_le _ _)) ?_
      · rcases List.mem_cons.1 h with h | h
        · exact .inl h.symm
        · exact .inr h
      · rw [expect_add, expect_const]; exact Rat.add_le_add_left.2 ih
    · rw [avg_add, avg_const, avg_ind_eq, card_bitVec, List.length_cons, Rat.natCast_pow]
      show 1 / (2 : Rat) ^ 128 + _ ≤ _
      generalize (2 : Rat) ^ 128 = N
      push_cast; grind

namespace Mu

/-- A potential in the log and the number of calls left. -/
theorem run_le (h : Sized H I wrong isCall ν b n) (Ψ : List (Chal κ) → Nat → Rat)
    (mono : ∀ cs r, Ψ cs 0 ≤ Ψ cs r)
    (step : ∀ q s cs r, wrong q = false → I s → (call H D q s).expect (fun o => Ψ (o.2 ++ cs) r) ≤ Ψ cs (r + 1))
    {B : Prog (S.cipher κ 128) α} (hB : B.Asks wrong 0) (hq : B.Asks isCall qs) (hs : I s) (t cs) :
    (B.simulate (world H D) (s, t, cs)).expect (fun r => Ψ r.2.2.2 0) ≤ Ψ cs qs := by
  induction B generalizing qs s t cs with
  | pure a => exact mono _ _
  | unif m k ih => rw [simulate_unif, expect_unif]; exact avg_le fun i => ih i (hB i) (hq i) hs t cs
  | query q k ih =>
    have ⟨b1, b2⟩ := atMost_query.1 hB
    have ⟨q1, q2⟩ := atMost_query.1 hq
    cases q with
    | inr c =>
      simp only [simulate_query, world, expect_bind, expect_pure]
      exact expect_le _ fun r => ih _ (b2 _) (q2 _) hs _ _
    | inl q =>
      have hw : wrong q = false := by
        cases e : wrong q
        · rfl
        · exact absurd (b1 e) (by decide)
      simp only [simulate_query, world, expect_bind, expect_pure]
      simp only [Sum.elim_inl, hw, Bool.false_eq_true, ite_false] at b2 q1 q2
      cases e : isCall q
      · simp only [e, Bool.false_eq_true, ite_false] at q2
        refine expect_le_on (h.all D q s hw hs) fun r hr => ?_
        have : r.2 = [] := List.length_eq_zero_iff.1 (by simpa [e] using hr.2.2.1)
        rw [this]
        exact ih _ (b2 _) (q2 _) hr.1 _ _
      · simp only [e, ite_true] at q2
        have := q1 e
        refine Rat.le_trans (expect_mono_on (h.all D q s hw hs) fun r hr => ih _ (b2 _) (q2 _) hr.1 _ _) ?_
        have := step q s cs (qs - 1) hw hs
        rwa [show qs - 1 + 1 = qs by omega] at this

theorem mIn_append {new : List (Chal κ)} (h : (new.flatMap (·.ins)).Nodup) (cs) :
    mIn (new ++ cs) = add (mIn cs) (new.flatMap (·.ins)) := by
  funext x
  simp only [mIn, add, List.countP_append]
  rw [Nat.add_comm]
  congr 1
  induction new with
  | nil => simp
  | cons c new ih =>
    rw [List.flatMap_cons, List.nodup_append] at h
    rw [List.countP_cons, ih h.2.1]
    by_cases h1 : x ∈ c.ins
    · have : x ∉ new.flatMap (·.ins) := fun h2 => h.2.2 x h1 x h2 rfl
      simp [h1, this]
    · simp [h1]

theorem mOut_cons (c : Chal κ) (cs) : mOut (c :: cs) = add (mOut cs) c.outs := by
  funext x; simp [mOut, add, List.countP_cons]

def len (cs : List (Chal κ)) : Nat := (cs.flatMap (·.ins)).length

theorem len_le {β : Type} (P : Prog (ChalSig κ) β) {pre} (h : All (fun r => len r.2 ≤ b) (P.simulate (logged D) pre)) :
    len pre ≤ b := by
  have := all_simulate (h := logged (κ := κ) D) (I := fun cs => len pre ≤ len cs) (fun q cs hc =>
    all_bind.2 (all_of_forall (fun ys => by simp only [all_pure, len, List.flatMap_cons, List.length_append] at *; omega) _))
    P (Nat.le_refl _)
  obtain ⟨a, h1, h2⟩ := all_exists (this.and h)
  omega

theorem out_step (hD : DrawOK D) {N R : Rat} (hN : N = 1 / 2 ^ 128) (hR : 0 ≤ R) (three cs) {β : Type} (P : Prog (ChalSig κ) β)
    (h0 : P.AtMost (S := ChalSig κ) (fun c => !(decide c.2.Nodup && decide (c.2.length ≤ n))) 0) {pre}
    (h : All (fun r => len r.2 ≤ b) (P.simulate (logged D) pre)) :
    (P.simulate (logged D) pre).expect (fun r => G three N 1 (mOut (r.2 ++ cs)) R) ≤
      G three N 1 (mOut (pre ++ cs)) (R + (b - len pre)) := by
  have N0 : 0 ≤ N := by rw [hN]; decide +kernel
  induction P generalizing pre with
  | pure a =>
    have := Rat.natCast_le_natCast.2 (show len pre ≤ b from h)
    exact G_mono N0 (by decide) hR (by grind) _
  | unif m k ih => rw [simulate_unif, expect_unif]; exact avg_le fun i => ih i (h0 i) (h i)
  | query q k ih =>
    have ⟨a1, a2⟩ := atMost_query.1 h0
    have hn : q.2.Nodup := by
      by_cases e : q.2.Nodup
      · exact e
      · exact absurd (a1 (by simp [e])) (by decide)
    simp only [Nat.zero_sub, ite_self] at a2
    simp only [simulate_query, logged, bind_assoc', pure_bind', expect_bind] at h ⊢
    rw [all_bind] at h
    obtain ⟨ys, hys⟩ := all_exists h
    have l := len_le _ hys
    have e ys : len (⟨q.1, q.2, ys⟩ :: pre) = q.2.length + len pre := by simp [len]
    rw [e] at l
    have l := Rat.natCast_le_natCast.2 l
    refine Rat.le_trans (expect_mono_on h fun ys hy => ih ys (a2 _) hy) ?_
    simp only [e, List.cons_append, mOut_cons]
    push_cast at l ⊢
    have := G_step (p := D q.2) (L := fun a => a) (m := mOut (pre ++ cs)) (ρ := N) (B := 1) (u := q.2.length)
      (r := R + (b - (q.2.length + len pre))) N0 (by decide) Rat.natCast_nonneg (by grind)
      ((hD _ hn).1.mono fun a ha => by rw [ha, Rat.mul_one]; exact Rat.le_refl)
      (fun v => by rw [hN, Rat.div_def, Rat.one_mul, ← Rat.div_def]; exact (hD _ hn).2 v) three
    rwa [show R + (b - (q.2.length + len pre)) + q.2.length = R + (b - len pre) by grind] at this

end Mu

theorem mult_bound (hD : DrawOK D) (h : Sized H I wrong isCall ν b n) (hρ : Spread H D I wrong ρ) (h2 : 2 * b / 2 ^ 128 ≤ ρ)
    {B : Prog (S.cipher κ 128) α} (hB : B.Asks wrong 0) (hq : B.Asks isCall qs) (hs : I s) :
    ∃ Φ : List (Chal κ) → Rat, (∀ cs x, mIn cs x ≤ Φ cs ∧ mOut cs x ≤ Φ cs) ∧
      eWorld H D B s (fun _ _ cs => Φ cs) ≤ 1 + min 1 (qs * b * (qs * ρ)) + qs * b * (qs * ρ) ^ 2 := by
  obtain ⟨N, hN⟩ : ∃ N : Rat, N = 1 / 2 ^ 128 := ⟨_, rfl⟩
  have N0 : 0 ≤ N := by rw [hN]; decide +kernel
  have b0 : (0 : Rat) ≤ b := Rat.natCast_nonneg
  have q0 : (0 : Rat) ≤ qs := Rat.natCast_nonneg
  have h2 : 2 * (b * N) ≤ ρ := by rw [hN]; grind
  have bN := Rat.mul_nonneg b0 N0
  have ρ0 : 0 ≤ ρ := by grind
  have main three : eWorld H D B s (fun _ _ cs => G three ρ b (mIn cs) (0 : Nat) + G three N 1 (mOut cs) ((0 : Nat) * b)) ≤
      G three ρ b (fun _ : Block => 0) qs + G three N 1 (fun _ : Block => 0) (qs * b) := by
    refine run_le h (fun cs r => G three ρ b (mIn cs) r + G three N 1 (mOut cs) (r * b)) (fun cs r => ?_)
      (fun q s cs r hw hs => ?_) hB hq hs [] []
    · have r0 : ((0 : Nat) : Rat) ≤ r := Rat.natCast_nonneg
      have a := G_mono (m := mIn cs) ρ0 b0 (Rat.natCast_nonneg (a := 0)) r0 three
      have c := G_mono (m := mOut cs) (B := 1) N0 (by decide) (Rat.mul_nonneg (Rat.natCast_nonneg (a := 0)) b0)
        (Rat.mul_le_mul_of_nonneg_right r0 b0) three
      exact Rat.le_trans (Rat.add_le_add_right.2 a) (Rat.add_le_add_left.2 c)
    · have r0 : (0 : Rat) ≤ r := Rat.natCast_nonneg
      have ha := h.all D q s hw hs
      have a := G_step (p := call H D q s) (L := fun o => o.2.flatMap (·.ins)) (m := mIn cs) (u := 1) ρ0 b0 (by decide) r0
        (ha.mono fun o ho => by rw [Rat.one_mul]; exact Rat.natCast_le_natCast.2 ho.2.2.2)
        (fun v => by rw [Rat.one_mul]; exact hρ q s hw hs v) three
      have c := out_step hD hN (Rat.mul_nonneg r0 b0) three cs (H q s) (h.small q s hw hs) (ha.mono fun o ho => ho.2.2.2)
      rw [← expect_congr_on ha fun o ho => congrArg (G three ρ b · r) (mIn_append ho.2.1 cs)] at a
      rw [show (r : Rat) * b + (b - len ([] : List (Chal κ))) = (r + 1 : Nat) * b by simp [len]; grind] at c
      rw [expect_add, Rat.natCast_add]
      rw [Rat.natCast_add] at c
      exact Rat.le_trans (Rat.add_le_add_right.2 a) (Rat.add_le_add_left.2 c)
  have mn := @Rat.mul_nonneg
  have qb := mn q0 b0
  have qq := mn qb q0
  have t1 := mn qq ρ0
  have t2 := mn (mn t1 q0) ρ0
  have pt (m : Block → Nat) (x) : (m x : Rat) ≤ 1 + psi 2 m ∧ (m x : Rat) ≤ 2 + psi 3 m := by
    have a := ch_le_psi 2 m x
    have b := ch_le_psi 3 m x
    have c := Rat.natCast_le_natCast.2 (le_ch_two (m x))
    have d := Rat.natCast_le_natCast.2 (le_ch_three (m x))
    push_cast at c d
    generalize psi 2 m = u at *; generalize psi 3 m = v at *; grind
  have z : ((0 : Nat) : Rat) = 0 := rfl
  by_cases c : (qs : Rat) * b * (qs * ρ) ≤ 1
  · refine ⟨fun cs => 1 + (psi 2 (mIn cs) + psi 2 (mOut cs)), fun cs x => ?_, ?_⟩
    · have := pt (mIn cs) x; have := pt (mOut cs) x
      have := psi_nonneg 2 (mIn cs); have := psi_nonneg 2 (mOut cs)
      dsimp only
      generalize psi 2 (mIn cs) = u at *; generalize psi 2 (mOut cs) = v at *
      generalize psi 3 (mIn cs) = u' at *; generalize psi 3 (mOut cs) = v' at *
      clear main pt; grind
    · have m := main false
      simp only [G, Bool.false_eq_true, ite_false, psi_zero, z, Rat.zero_mul, Rat.mul_zero, Rat.add_zero,
        Rat.div_def] at m
      have := Rat.mul_le_mul_of_nonneg_left h2 qq
      unfold eWorld at m ⊢
      rw [expect_add, expect_const, Rat.pow_succ, Rat.pow_one]
      generalize Prog.expect _ _ = X at m ⊢
      clear main pt hN
      grind
  · refine ⟨fun cs => 2 + (psi 3 (mIn cs) + psi 3 (mOut cs)), fun cs x => ?_, ?_⟩
    · have := pt (mIn cs) x; have := pt (mOut cs) x
      have := psi_nonneg 3 (mIn cs); have := psi_nonneg 3 (mOut cs)
      dsimp only
      generalize psi 2 (mIn cs) = u at *; generalize psi 2 (mOut cs) = v at *
      generalize psi 3 (mIn cs) = u' at *; generalize psi 3 (mOut cs) = v' at *
      clear main pt; grind
    · have m := main true
      simp only [G, ite_true, psi_zero, z, Rat.zero_mul, Rat.mul_zero, Rat.add_zero, Rat.div_def] at m
      have a := Rat.mul_le_mul_of_nonneg_left h2 (mn (mn qq q0) bN)
      have a' := Rat.mul_le_mul_of_nonneg_left h2 (mn (mn qq q0) ρ0)
      unfold eWorld at m ⊢
      rw [expect_add, expect_const, Rat.pow_succ, Rat.pow_one]
      generalize Prog.expect _ _ = X at m ⊢
      clear main pt hN
      grind

theorem chosen_le {Φ : Rat} (t : Tab κ 128) {cs : List (Chal κ)} (h : ∀ x, mIn cs x ≤ Φ ∧ mOut cs x ≤ Φ) :
    chosen t cs ≤ t.length * Φ := by
  have key {K : Type} [Enum K] [DecidableEq K] (k : Ent κ 128 → K) (P : Ent κ 128 → Prop) :
      lsum Enum.elems (fun v => ind (∃ e ∈ t, k e = v ∧ P e)) ≤ lsum t fun e => ind (P e) := by
    refine Rat.le_trans (lsum_mono fun v _ => ind_exists_le t _) ?_
    rw [lsum_comm]
    refine lsum_mono fun e _ => ?_
    simp only [ind_and]
    rw [Mult.lsum_pick (k e) fun _ => ind (P e)]
    exact Rat.le_refl
  refine Rat.le_trans (lsum_mono fun c _ => key (·.k) _) ?_
  rw [lsum_comm]
  refine lsum_le_length_mul fun e _ => ?_
  cases e.fwd
  · refine Rat.le_trans ?_ (h e.y).2
    rw [mOut, ← lsum_ind_eq_countP]; simp
  · refine Rat.le_trans ?_ (h e.x).1
    rw [mIn, ← lsum_ind_eq_countP]; simp

theorem Mu.world_length {B : Prog (S.cipher κ 128) α} (hp : B.Calls p) (s t cs) :
    All (fun r => r.2.2.1.length ≤ t.length + p) (B.simulate (world H D) (s, t, cs)) := by
  induction B generalizing p s t cs with
  | pure a => exact Nat.le_add_right _ _
  | unif m k ih => exact fun i => ih i (hp i) _ _ _
  | query q k ih =>
    have ⟨a1, a2⟩ := atMost_query.1 hp
    cases q with
    | inl q =>
      simp only [simulate_query, world, bind_assoc', pure_bind']
      exact all_bind.2 (all_of_forall (fun r => ih _ (a2 _) _ _ _) _)
    | inr c =>
      simp only [simulate_query, world, bind_assoc', pure_bind']
      have := a1 rfl
      have hl : All (fun r => r.2.length ≤ t.length + 1) (lazyE c t) := by
        unfold lazyE; split
        · exact Nat.le_succ _
        · exact all_bind.2 (all_of_forall (fun _ => Nat.le_refl _) _)
      exact hl.bind fun r hr => (ih _ (p := p - 1) (a2 _) _ _ _).mono fun _ h => by omega

theorem chosen_bound (hD : DrawOK D) (h : Sized H I wrong isCall ν b n) (hρ : Spread H D I wrong ρ) (h2 : 2 * b / 2 ^ 128 ≤ ρ)
    {B : Prog (S.cipher κ 128) α} (hB : B.Asks wrong 0) (hq : B.Asks isCall qs) (hp : B.Calls p) (hs : I s) :
    eWorld H D B s (fun _ t cs => chosen t cs) ≤ p * (1 + min 1 (qs * b * (qs * ρ)) + qs * b * (qs * ρ) ^ 2) := by
  obtain ⟨Φ, h1, h3⟩ := mult_bound hD h hρ h2 hB hq hs
  refine Rat.le_trans ?_ (Rat.mul_le_mul_of_nonneg_left h3 Rat.natCast_nonneg)
  unfold eWorld
  rw [← expect_mul_left]
  refine expect_mono_on (world_length hp s [] []) fun r hr => Rat.le_trans (chosen_le _ (h1 _)) ?_
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (by simpa using hr))
    (Rat.le_trans Rat.natCast_nonneg (h1 _ 0).1)

end Faest.Ideal
