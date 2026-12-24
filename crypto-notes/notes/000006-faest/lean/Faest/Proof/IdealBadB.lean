import Faest.Proof.IdealBadA
/-! Two hidden keys that agree and share a block. -/
namespace Faest.Ideal.BadP
open Prog hiding pure bind
variable {κ : Nat} {S : Sig} {α σ : Type} {H : Handler S (ChalSig κ) σ} {I : σ → Prop} {wrong isCall : S.Q → Bool}
  {ν b n p qs : Nat} {s : σ} {D : Draw} {ρ : Rat}

structure Inv (I : σ → Prop) (ν b p qs : Nat) (z : σ × Tab κ 128 × List (Chal κ)) (r m : Nat) : Prop where
  inv : I z.1
  wf : WF z.2.1
  even : Even z.2.2
  len : len z.2.2 + r * b ≤ qs * b
  num : z.2.2.length + r * ν ≤ qs * ν
  tab : z.2.1.length + m ≤ p
  rem : r ≤ qs

abbrev lft (P : S.Q → Bool) : (S.cipher κ 128).Q → Bool := Sum.elim P fun _ => false

theorem inv_step (hD : DrawOK D) (h : Sized H I wrong isCall ν b n) (q : (S.cipher κ 128).Q) (z r m)
    (hz : Inv I ν b p qs z r m) (hw : lft wrong q = false) (h1 : lft isCall q → 1 ≤ r) (h2 : Sum.isRight q → 1 ≤ m) :
    All (fun x => Inv I ν b p qs x.2 (if lft isCall q then r - 1 else r) (if Sum.isRight q then m - 1 else m))
      (world H D q z) := by
  obtain ⟨s, t, cs⟩ := z
  cases q with
  | inr c =>
    have h2 := h2 rfl
    refine (all_lazyE hz.wf c).bind fun x hx => ⟨hz.inv, hx.1, hz.even, hz.len, hz.num, ?_, hz.rem⟩
    have := hz.tab
    rcases hx.2.2 with e | ⟨-, -, e⟩ <;> simp [e] at * <;> omega
  | inl q =>
    refine (call_all hD h hw hz.inv).bind fun x hx => ?_
    have hl := hz.len; have hn := hz.num; have hr := hz.rem
    have ev : Even (x.2 ++ cs) := fun c hc => (List.mem_append.1 hc).elim (hx.2 c) (hz.even c)
    cases e : isCall q
    · have : x.2 = [] := by simpa [e] using hx.1.2.2.1
      simp only [all_pure, lft, Sum.elim_inl, e, this, List.nil_append]
      exact ⟨hx.1.1, hz.wf, hz.even, hl, hn, hz.tab, hr⟩
    · have h1 := h1 e
      have a := hx.1.2.2.1
      have c := hx.1.2.2.2
      obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      simp only [e, ite_true] at a
      simp only [all_pure, lft, Sum.elim_inl, e, ite_true, Nat.add_sub_cancel]
      simp only [Nat.add_mul] at hl hn
      exact ⟨hx.1.1, hz.wf, ev, by simp only [len_append]; omega, by simp only [List.length_append]; omega, hz.tab, by omega⟩

theorem inv_init (hs : I s) : Inv I ν b p qs (s, ([] : Tab κ 128), []) qs p :=
  ⟨hs, WF.nil, fun _ h => (nomatch h), by simp [len], by simp, by simp, Nat.le_refl _⟩

theorem pairSum_append {β : Type} (f : β → β → Rat) (a cs : List β) :
    pairSum f (a ++ cs) = pairSum f a + lsum a (fun c => lsum cs (f c)) + pairSum f cs := by
  induction a with
  | nil => simp [pairSum]
  | cons c a ih => simp only [List.cons_append, pairSum, lsum_append, ih, lsum_cons]; grind

noncomputable def meets (cs : List (Chal κ)) : Rat := pairSum (fun c c' => ind (Meet c c')) cs

theorem meets_ge (cs : List (Chal κ)) : ind (¬cs.Pairwise fun c c' => ¬Meet c c') ≤ meets cs := by
  induction cs with
  | nil => rw [ind_false (by simp)]; exact Rat.le_refl
  | cons c cs ih =>
    have h1 := ind_exists_le cs (Meet c)
    have h2 := ind_or_le (∃ a ∈ cs, Meet c a) (¬cs.Pairwise fun c c' => ¬Meet c c')
    have h3 := ind_mono (p := ¬(c :: cs).Pairwise fun c c' => ¬Meet c c')
      (q := (∃ a ∈ cs, Meet c a) ∨ ¬cs.Pairwise fun c c' => ¬Meet c c') (by
        rw [List.pairwise_cons]; intro h
        refine Classical.byContradiction fun h' => h ⟨fun a ha hm => h' (.inl ⟨a, ha, hm⟩), ?_⟩
        exact Classical.byContradiction fun h'' => h' (.inr h''))
    simp only [meets, pairSum] at *; grind

noncomputable def outs2 (c c' : Chal κ) : Rat := ind (c.k = c'.k) * lsum c'.outs fun y => ind (y ∈ c.outs)

theorem meets_le {cs : List (Chal κ)} (h : (cs.flatMap (·.ins)).Nodup) : meets cs ≤ pairSum outs2 cs := by
  induction cs with
  | nil => exact Rat.le_refl
  | cons c cs ih =>
    rw [List.flatMap_cons] at h
    have h := List.nodup_append.1 h
    have ih := ih h.2.1
    have : lsum cs (fun c' => ind (Meet c c')) ≤ lsum cs (outs2 c) := lsum_mono fun c' hc => by
      refine ind_le_of (Rat.mul_nonneg (ind_nonneg _) (lsum_nonneg fun _ _ => ind_nonneg _)) ?_
      rintro ⟨hk, ⟨x, h1, h2⟩ | ⟨y, h1, h2⟩⟩
      · exact absurd rfl (h.2.2 x h1 x (List.mem_flatMap.2 ⟨c', hc, h2⟩))
      · have := le_lsum_of_mem (f := fun y => ind (y ∈ c.outs)) (fun _ _ => ind_nonneg _) h2
        rw [ind_true h1] at this
        rw [outs2, ind_true hk, Rat.one_mul]; exact this
    simp only [meets, pairSum] at *; grind

theorem two_pos (n : Nat) : (0 : Rat) < 2 ^ n := Rat.pow_pos (by decide)

section
variable (hD : DrawOK D) (h : Sized H I wrong isCall ν b n) {q : S.Q} (hw : wrong q = false) (hs : I s)
  (hk : Hidden H D I wrong b)
include hD h hw hs hk

theorem call_same : (call H D q s).expect (fun r => meets r.2) ≤ b * b / 2 / 2 ^ κ / 2 ^ 128 := by
  have h1 := log_pot (κ := κ) hD (ψ := fun cs => pairSum outs2 cs -
      pairSum (fun c c' => ind (c.k = c'.k) * c.ins.length * c'.ins.length) cs / 2 ^ 128) (fun cs k xs he hn => by
    have a : (D xs).expect (fun ys => lsum cs (outs2 ⟨k, xs, ys⟩)) ≤
        lsum cs (fun c' => ind (k = c'.k) * xs.length * c'.ins.length) / 2 ^ 128 := by
      rw [expect_lsum, ← lsum_div]
      refine lsum_mono fun c hc => ?_
      simp only [outs2]
      rw [expect_mul_left, expect_lsum]
      have := Rat.mul_le_mul_of_nonneg_left (lsum_le_length_mul (l := c.outs) fun y _ => (hD xs hn).2 y)
        (ind_nonneg (k = c.k))
      rw [he c hc] at this
      grind
    have e : ∀ ys, pairSum outs2 (⟨k, xs, ys⟩ :: cs) - pairSum (fun c c' : Chal κ =>
        ind (c.k = c'.k) * c.ins.length * c'.ins.length) (⟨k, xs, ys⟩ :: cs) / 2 ^ 128 =
        lsum cs (outs2 ⟨k, xs, ys⟩) + (pairSum outs2 cs - pairSum (fun c c' : Chal κ =>
        ind (c.k = c'.k) * c.ins.length * c'.ins.length) cs / 2 ^ 128 -
          lsum cs (fun c' => ind (k = c'.k) * xs.length * c'.ins.length) / 2 ^ 128) := fun ys => by
      simp only [pairSum]; grind
    simp only [e, expect_add, expect_const]; grind) (h.small q s hw hs)
  have h2 : (call H D q s).expect (fun r => meets r.2) ≤ (call H D q s).expect (fun r => (pairSum outs2 r.2 -
      pairSum (fun c c' => ind (c.k = c'.k) * c.ins.length * c'.ins.length) r.2 / 2 ^ 128) + 1 / 2 ^ 128 *
      pairSum (fun c c' => ind (c.k = c'.k) * c.ins.length * c'.ins.length) r.2) :=
    expect_mono_on (call_all hD h hw hs) fun r hr => by have := meets_le hr.1.2.1; grind
  rw [expect_add, expect_mul_left] at h2
  have h3 := hk.pair q s hw hs
  simp only [pairSum] at h1
  unfold call at *; grind

theorem call_cross (hρ : Spread H D I wrong ρ) (h2 : 2 * b / 2 ^ 128 ≤ ρ) {cs : List (Chal κ)} (he : Even cs) :
    (call H D q s).expect (fun r => lsum r.2 fun c => lsum cs fun c' => ind (Meet c c')) ≤
      3 / 2 * (ρ / 2 ^ κ) * len cs := by
  let G (a o : List Block) (c' : Chal κ) : Rat := lsum c'.ins (fun x => ind (x ∈ a)) + lsum c'.outs fun y => ind (y ∈ o)
  have G0 (a o c') : 0 ≤ G a o c' :=
    Rat.add_nonneg (lsum_nonneg fun _ _ => ind_nonneg _) (lsum_nonneg fun _ _ => ind_nonneg _)
  have h1 := hk.key q s hw hs (fun _ a o k => lsum cs fun c' => ind (k = c'.k) * G a o c')
    fun _ _ _ _ => lsum_nonneg fun _ _ => Rat.mul_nonneg (ind_nonneg _) (G0 ..)
  refine Rat.le_trans (expect_mono _ fun r => lsum_mono fun c _ => lsum_mono fun c' _ => ?_) (Rat.le_trans h1 ?_)
  · refine ind_le_of (Rat.mul_nonneg (ind_nonneg _) (G0 ..)) ?_
    have a : 0 ≤ lsum c'.ins (fun x => ind (x ∈ c.ins)) := lsum_nonneg fun _ _ => ind_nonneg _
    have a' : 0 ≤ lsum c'.outs (fun x => ind (x ∈ c.outs)) := lsum_nonneg fun _ _ => ind_nonneg _
    rintro ⟨hk, ⟨x, h1, h2⟩ | ⟨y, h1, h2⟩⟩
    · have := le_lsum_of_mem (f := fun y => ind (y ∈ c.ins)) (fun _ _ => ind_nonneg _) h2
      rw [ind_true h1] at this
      rw [ind_true hk]; simp only [G]; grind
    · have := le_lsum_of_mem (f := fun y => ind (y ∈ c.outs)) (fun _ _ => ind_nonneg _) h2
      rw [ind_true h1] at this
      rw [ind_true hk]; simp only [G]; grind
  · have e (r : List (Chal κ)) : (lsum r fun c => avg fun k => lsum cs fun c' => ind (k = c'.k) * G c.ins c.outs c') =
        1 / 2 ^ κ * lsum cs fun c' => lsum c'.ins (fun x => (mIn r x : Rat)) + lsum c'.outs fun y => (mOut r y : Rat) := by
      simp only [avg_lsum, avg_mul_right, avg_ind_eq, card_bitVec, lsum_mul_left, mIn_eq, mOut_eq, G]
      rw [lsum_comm]; push_cast
      congr 1
      refine lsum_congr fun c' _ => ?_
      rw [lsum_add, lsum_comm, lsum_comm r]
    simp only [e]
    rw [expect_mul_left, expect_lsum]
    have a : (lsum cs fun c' => (call H D q s).expect fun r => lsum c'.ins (fun x => (mIn r.2 x : Rat)) +
        lsum c'.outs fun y => (mOut r.2 y : Rat)) ≤ lsum cs fun c' => 3 / 2 * ρ * c'.ins.length :=
      lsum_mono fun c' hc => by
        rw [expect_add, expect_lsum, expect_lsum]
        have u := lsum_le_length_mul (l := c'.ins) fun x _ => call_in hD h hw hs hρ x
        have v := lsum_le_length_mul (l := c'.outs) (c := ρ / 2) fun x _ =>
          Rat.le_trans (call_out hD h hw hs x) (by grind)
        rw [he c' hc] at v; grind
    have l : (lsum cs fun c' => (c'.ins.length : Rat)) = len cs := by
      clear a e h1 he
      induction cs with
      | nil => rfl
      | cons c cs ih => rw [lsum_cons, ih, len_cons]; push_cast; rfl
    rw [lsum_mul_left, l] at a
    have := Rat.mul_le_mul_of_nonneg_left a (show (0 : Rat) ≤ 1 / 2 ^ κ from
      Rat.le_of_lt (by rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.2 (two_pos κ)))
    grind
end

theorem meets_bound (hD : DrawOK D) (h : Sized H I wrong isCall ν b n) (hρ : Spread H D I wrong ρ)
    (h2 : 2 * b / 2 ^ 128 ≤ ρ) (hk : Hidden H D I wrong b) {B : Prog (S.cipher κ 128) α} (hB : B.Asks wrong 0)
    (hq : B.Asks isCall qs) (hp : B.Calls p) (hs : I s) :
    eWorld H D B s (fun _ _ cs => meets cs) ≤ qs * b * (qs * ρ) / 2 ^ κ := by
  have b0 : (0 : Rat) ≤ b := Rat.natCast_nonneg
  have ρ0 : 0 ≤ ρ := by grind
  have i0 : (0 : Rat) ≤ (2 ^ κ)⁻¹ := Rat.le_of_lt (Rat.inv_pos.2 (two_pos κ))
  have w0 : 0 ≤ ρ / 2 ^ κ := Rat.mul_nonneg ρ0 i0
  have := pot3 (h := world H D) (Φ := fun z r _ => meets z.2.2 + 3 / 2 * (ρ / 2 ^ κ) * len z.2.2 * r + ρ / 2 ^ κ * b * r * r)
    (f := fun z => meets z.2.2) (inv_step (p := p) (qs := qs) hD h) ?_ ?_ hB hq hp (inv_init hs)
  · refine Rat.le_trans this ?_
    simp [meets, pairSum, len]; grind
  · rintro q ⟨s, t, cs⟩ r m hz hw h1 -
    cases q with
    | inr c => simp [world, expect_bind]
    | inl q =>
      simp only [world, expect_bind, expect_pure]
      cases e : isCall q
      · refine expect_le_on (call_all hD h hw hz.inv) fun x hx => ?_
        have : x.2 = [] := by simpa [e] using hx.1.2.2.1
        simp [this, e]
      · obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := h1 e; omega⟩
        simp only [lft, Sum.elim_inl, e, ite_true, Nat.add_sub_cancel]
        have r0 : (0 : Rat) ≤ r := Rat.natCast_nonneg
        have a := call_same hD h hw hz.inv hk
        have c := call_cross hD h hw hz.inv hk hρ h2 hz.even
        have bw := Rat.mul_nonneg w0 b0
        have bwr := Rat.mul_nonneg bw r0
        have a' : (b : Rat) * b / 2 / 2 ^ κ / 2 ^ 128 ≤ ρ / 2 ^ κ * b / 4 := by
          have := Rat.mul_le_mul_of_nonneg_left h2 (Rat.mul_nonneg b0 i0)
          simp only [Rat.div_def] at *; grind
        refine Rat.le_trans (expect_mono_on (call_all hD h hw hz.inv) (g := fun x => meets x.2 +
          (lsum x.2 fun c => lsum cs fun c' => ind (Meet c c')) + (meets cs +
            3 / 2 * (ρ / 2 ^ κ) * (len cs + b) * r + ρ / 2 ^ κ * b * r * r)) fun x hx => ?_) ?_
        · have := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 hx.1.2.2.2) (Rat.mul_nonneg w0 r0)
          simp only [meets, pairSum_append, len_append]; push_cast; grind
        · rw [expect_add, expect_add, expect_const]; push_cast
          dsimp only at c ⊢
          generalize ρ / 2 ^ κ = w at *
          grind
  · intro z r _ _
    have r0 : (0 : Rat) ≤ r := Rat.natCast_nonneg
    have l0 : (0 : Rat) ≤ len z.2.2 := Rat.natCast_nonneg
    have := Rat.mul_nonneg (Rat.mul_nonneg w0 l0) r0
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg w0 b0) r0) r0
    grind

end Faest.Ideal.BadP
