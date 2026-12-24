import Gyre.Reshare.Proof.Moves
/-! # The bijection of Carries -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header walk together
  programIn batch notesBefore spend readyIn prepareAll keyRest forget)
open Gyre.Engine (nth_lt nth_ge)
variable {p : Setup} {Γ : Suite} (G : Γ.Good) (H : Bytes → Out) (E : Rho → Mat) {N : ℕ}

/-- A polynomial of degree at most `f` with value 1 at 0, written from its higher coefficients. -/
theorem one_add_sum {L : Fq[X]} {f : ℕ} (hL : L.natDegree ≤ f) (h0 : L.eval 0 = 1) (x : Fq) :
    1 + ∑ k ∈ range f, L.coeff (k + 1) * x ^ (k + 1) = L.eval x := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hL) x, sum_range_succ', pow_zero, mul_one, coeff_zero_eq_eval_zero, h0, add_comm]
theorem move_size {π : Record p} (hπ : π.Formed (Γ := Γ) H E N) {b : Used p} (hb : b ∈ π.batches) {D h V}
    (hV : b.view = .dealt D h :: V) {old new} (hk : b.sid.1.kind = .reshare old new) : 1280 * new.f ≤ size b.sid D := by
  obtain ⟨D', h', V', hV', -, -, l1, -⟩ := hπ.head b hb
  by_contra hn
  rw [hV, skeleton, hk, program_reshare, if_neg hn, Plan.stop_run] at l1
  cases l1
theorem clear_move_true (ω : Coins p) {sid : Sid p} {old new} (hk : sid.1.kind = .reshare old new) (D h s1) (V : View p) :
    (clear Γ H E ω sid D h s1).True V := by
  rw [clear, hk, program_reshare]
  split
  · exact moveRest_true _ V
  · induction V with
    | nil => trivial
    | cons e V ih => exact ⟨by simp, by rw [Plan.stop_after]; exact ih⟩

theorem thetaExists : ThetaExists := by
  intro p Γ G H E N π hπ
  obtain ⟨U, hU⟩ := all_moves G H E hπ
  obtain ⟨Θ, hΘ⟩ := all_others G H E hπ
  refine ⟨U.symm.trans (Θ.trans U), fun x => ?_⟩
  obtain ⟨y, rfl⟩ := U.surjective x
  rw [Equiv.trans_apply, Equiv.trans_apply, U.symm_apply_apply]
  obtain ⟨u1, u2, u3⟩ := hU y
  obtain ⟨t1, t2⟩ := hΘ y
  obtain ⟨w1, w2, w3⟩ := hU (Θ y)
  have apart {b b' : Used p} (hb : b ∈ π.batches) (hb' : b' ∈ π.batches) (hm : ¬ b.IsMove) (hm' : b'.IsMove)
      (c : ℕ ⊕ Unit ⊕ Fin N) (h : touches π b c) : ¬ deals b' c := by
    rcases c with m | _ | j
    · exact fun h' => hm (touches_apart H E hπ hb hb' (.inl m) h h' ▸ hm')
    · exact id
    · exact id
  have fact {b : Used p} (hb : b ∈ π.batches) (hm : ¬ b.IsMove) : Fact G H E π b (U y) (U (Θ y)) :=
    Fact.congr G H E hπ hb (fun c hc => (u1 c fun b' hb' hm' => apart hb hb' hm hm' c hc).symm)
      (fun c hc => (w1 c fun b' hb' hm' => apart hb hb' hm hm' c hc).symm) (t2 b hb hm)
  have still {b : Used p} (hb : b ∈ π.batches) (hm : b.IsMove) (i m) (hd : b.Deals i m) : (Θ y).1.of m = y.1.of m :=
    Sum.inl.inj (t1 (.inl m) fun b' hb' hm' hc => apart hb' hb hm' hm (.inl m) hc ⟨i, hd⟩)
  have padded : ∀ b ∈ π.batches, ∀ i m, b.Deals i m → ∀ t, ∀ c ∈ b.sid.1.com.padded,
      b.sid.1.com.at (dealt (U (Θ y)).1 b.sid.1.com m t) c = b.sid.1.com.at (dealt (U y).1 b.sid.1.com m t) c := by
    intro b hb i m hd t c hc
    obtain ⟨D, h, V, hV, -⟩ := hπ.head b hb
    by_cases hm : b.IsMove
    · rw [(w2 b hb hm D h V hV).2.1 i m hd t c hc, (u2 b hb hm D h V hV).2.1 i m hd t c hc, dealt_congr (still hb hm i m hd)]
    · exact (fact hb hm D h V hV).2.1 i m hd t c hc
  refine ⟨fun m hm => ?_, padded, fun b hb n hs hv i c hc => ?_, fun b hb D h V hV i m hd k hk => ?_,
    fun b hb D h V s1 hV ht s2 => ?_, fun b hb ht hs => ?_, fun b hb ht name w B hk => ?_⟩
  · have a1 := w1 (.inl m) fun b hb _ ⟨i, hi⟩ => hm b hb i hi
    have a2 := t1 (.inl m) fun b hb _ ⟨i, hi⟩ => hm b hb i hi
    have a3 := u1 (.inl m) fun b hb _ ⟨i, hi⟩ => hm b hb i hi
    exact Sum.inl.inj (a1.trans (a2.trans a3.symm))
  · obtain ⟨D, h, V, hV, -, -, -, -, hh, hC⟩ := hπ.head b hb
    cases n with
    | born c₀ r M W rho t =>
      obtain ⟨W', rfl⟩ : ∃ W', W = .dealt D h :: W' := view_of_head hV hv.symm
      refine keyPoly_born_at_eq G (fun z => ?_) i
      have := tapePoly_at_eq (ω₁ := (U (Θ y)).1) (ω₂ := (U y).1) (sid := b.sid) (D := D) (h := h) (a := c) (fun j hj hn t => by
        have hjC : j ∉ p.C := fun hjC => by
          obtain ⟨k, hk, hk'⟩ := hC j hj hjC
          rw [Option.mem_def.1 hk, Option.bind_some] at hn; simp [hn] at hk'
        obtain ⟨-, m, hm, -⟩ := hh j hj hjC
        rw [Option.mem_def.1 hm, Option.getD_some]
        exact padded b hb j m ⟨_, _, _, hV, hj, hjC, hm⟩ t c (by rw [← hs]; exact hc)) z
      rw [← hs] at this
      exact this
    | moved old new r M W =>
      obtain ⟨W', rfl⟩ : ∃ W', W = .dealt D h :: W' := view_of_head hV hv.symm
      have hk : b.sid.1.kind = .reshare old new := by rw [← hs]; rfl
      have hm : b.IsMove := ⟨old, new, hk⟩
      obtain ⟨hok, -, hfit⟩ := hπ.fit b hb
      have hnew : new.Ok := by have := hok.2; rwa [hk] at this
      have hfit := hfit old new hk
      have hsz := move_size H E hπ hb hV hk
      have hon := hπ.onRecord H E hb (n := old) (by simp only [Task.name, hk])
      have s1 := secret_congr H E hπ w3 hon i
      have s2 := secret_congr H E hπ u3 hon i
      have τ0 := tape_of_deals H E hπ hb hV (still hb hm)
      have hi := i.isLt
      have amt (ω : Coins p) (k : ℕ) : amount Γ H E ω old new (1280 * k + i) =
          (keyPoly Γ H E ω old i).eval 0 * new.offPoly.coeff (k + 1) := by
        rw [amount, show (1280 * k + i.val) % 1280 = i.val by omega, show (1280 * k + i.val) / 1280 = k by omega, nth_lt _ _ hi]
      have τ1 (k) (hk' : k ∈ range new.f) := (w2 b hb hm D h V hV).2.2 old new hk (1280 * k + i)
        (by have := mem_range.1 hk'; omega)
      have τ2 (k) (hk' : k ∈ range new.f) := (u2 b hb hm D h V hV).2.2 old new hk (1280 * k + i)
        (by have := mem_range.1 hk'; omega)
      have hL := one_add_sum (Committee.offPoly_natDegree hnew hfit) new.offPoly_zero (new.point c)
      rw [Committee.offPoly_padded hnew hfit hc] at hL
      have e : b.sid = (⟨.reshare old new, r⟩, M) := hs.symm
      rw [keyPoly_moved, keyPoly_moved, ← e]
      simp only [eval_add, eval_C, eval_finsetSum, eval_monomial]
      show _ + ∑ k ∈ range new.f, _ * new.point c ^ (k + 1) = _ + ∑ k ∈ range new.f, _ * new.point c ^ (k + 1)
      rw [sum_congr rfl fun k hk' => by rw [τ1 k hk', amt, τ0, add_mul, mul_assoc],
        sum_congr (s₂ := range new.f) (f := fun k => tapeClear (U y).1 b.sid D h (1280 * k + i) * new.point c ^ (k + 1)) rfl
          fun k hk' => by rw [τ2 k hk', amt, add_mul, mul_assoc],
        sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, s1, s2]
      linear_combination ((keyPoly Γ H E (Θ y).1 old i).eval 0 - (keyPoly Γ H E y.1 old i).eval 0) * hL
  · by_cases hm : b.IsMove
    · rw [(w2 b hb hm D h V hV).1 i m hd k hk, (u2 b hb hm D h V hV).1 i m hd k hk, dealt_congr (still hb hm i m hd)]
    · exact (fact hb hm D h V hV).1 i m hd k hk
  · by_cases hm : b.IsMove
    · obtain ⟨old, new, hk⟩ := hm
      exact clear_move_true H E _ hk D h s2 V
    · exact ((fact hb hm D h V hV).2.2 s1 ht).1 s2
  · obtain ⟨b₀, c, h0, hc⟩ := hπ.key
    obtain rfl : b = b₀ := by simpa [h0] using hb.symm
    have hb' : b ∈ π.batches := List.mem_append_left _ (by simp [h0])
    obtain ⟨D, h, V, hV, -⟩ := hπ.head b hb'
    rw [hV] at ht
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hs
    rw [hm, ((fact hb' (by rintro ⟨_, _, e⟩; simp [hc] at e) D h V hV).2.2 _ ht).2.1 (by simp only [Task.name, hc]) m hm]
  · have hb' : b ∈ π.batches := List.mem_append_right _ hb
    obtain ⟨D, h, V, hV, -⟩ := hπ.head b hb'
    rw [hV] at ht
    exact ((fact hb' (by rintro ⟨_, _, e⟩; simp [hk] at e) D h V hV).2.2 _ ht).2.2 name w B hk
end Gyre.Reshare
