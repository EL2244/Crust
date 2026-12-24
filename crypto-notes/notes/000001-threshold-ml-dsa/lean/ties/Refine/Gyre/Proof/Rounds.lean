import Refine.Gyre.Proof.Factors
/-! # Rounds 4 to 10 -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre.Circuit (Circ held twoBits cell opens products rounding number orVoid)
variable {s : circuit.Attempt} {β d τ x : ℕ → Fq} {slot : ℕ → ℕ} {ub g ga : ℕ} {G : ℕ → ℕ → Fq}

theorem follows_opens {σ ρ B : Type} {ask take ready} {Is : ρ → B → Prop} {m n k : ℕ} {ns : List ℕ} {F : ℕ → Fq × Fq × Fq}
    {v : ℕ → Fq} {f : (ℕ → Fq) → Circ Fq (Option B)} {s : σ} (hm : n + k = m)
    (ha : ask s ⦃ r => RoundIs r ⟨(List.range n).map F, (List.range k).map v⟩ ⦄)
    (ht : ∀ (o : Slice U32) (w : ℕ → Fq), Has o.val m w →
      take s o ⦃ live s' => if live then Follows ask take ready Is ns (f w) s' else f w = .ret none ⦄) :
    Follows ask take ready Is (m :: ns) (opens n F k v >>= f) s :=
  ⟨by simpa using hm, ha, fun o w ho hw => ht o _ (hw ▸ holds_iff.1 ho)⟩
theorem number_shift (β : ℕ → Fq) (a len : ℕ) : number (fun i => β (a + i)) 0 len = number β a len := by
  simp [Gyre.Circuit.number]

/-- The tape from place `ga` on holds the masks of the groups. -/
def Masks (s : circuit.Attempt) (τ : ℕ → Fq) (ga : ℕ) : Prop :=
  s.at.group_at.val = ga ∧ ga < 2 ^ 20 ∧ Reads s.tape.val (ga + 36864) τ
theorem grouped_spec (h : Mid s β slot ub g G d) (hm : Masks s τ ga) {a n : Usize} (hn : g + n.val ≤ 24) (ha : a.val = g)
    (hs : ∀ k < n.val, start (g + k) ≤ g) : circuit.Attempt.grouped s a n ⦃ r => Gates r (n.val * 1536) fun i =>
      ((fac (d (i % 1536)) (uAt β ub (i % 1536)) (bAt β slot (i % 1536)) (G · (i % 1536)) (g + i / 1536)).1,
        (fac (d (i % 1536)) (uAt β ub (i % 1536)) (bAt β slot (i % 1536)) (G · (i % 1536)) (g + i / 1536)).2,
        τ (ga + (g * 1536 + i))) ⦄ := by
  unfold circuit.Attempt.grouped circuit.Attempt.grouped_loop0
  obtain ⟨h1, h2, h3⟩ := hm
  have := N2_val
  generalize hF : (fun i => ((fac (d (i % 1536)) (uAt β ub (i % 1536)) (bAt β slot (i % 1536)) (G · (i % 1536)) (g + i / 1536)).1,
    (fac (d (i % 1536)) (uAt β ub (i % 1536)) (bAt β slot (i % 1536)) (G · (i % 1536)) (g + i / 1536)).2,
    τ (ga + (g * 1536 + i)))) = F
  step as ⟨i, _⟩
  refine spec_bind (round_room i F) fun r hr => ?_
  step as ⟨b, he⟩
  refine index_loop _ (fun k (y : circuit.Attempt × circuit.Round) => g ≤ k ∧ y.1 = s ∧ Gates y.2 ((k - g) * 1536) F) _ _ _ _
    (by omega) ⟨by omega, rfl, by simpa [ha] using hr⟩ ?_ ?_
  · rintro k it it' ⟨s', r⟩ hk e ⟨h4, h0, h5⟩
    obtain rfl : s = s' := h0.symm
    simp only [circuit.Attempt.grouped_loop0.body, e, bind_tc_ok, circuit.Attempt.grouped_loop0_loop0]
    dsimp only at h5
    refine spec_bind (index_loop _ (fun c (y : circuit.Round) => Gates y ((k.val - g) * 1536 + c) F)
      (fun y : circuit.Attempt × circuit.Round => y.1 = s ∧ Gates y.2 ((k.val - g) * 1536 + 1536) F) _ _ _ (by simp)
      (by rw [show (0#usize).val = 0 from rfl, Nat.add_zero]; exact h5) ?_ ?_) ?_
    · intro c it it' r hc e h6
      simp only [circuit.Attempt.grouped_loop0_loop0.body, e, bind_tc_ok]
      have hc : c.val < 1536 := by omega
      refine spec_bind (factors_spec h hc (by omega) (by simpa [show g + (k.val - g) = k.val by omega] using hs (k.val - g) (by omega))) ?_
      rintro ⟨u, v⟩ ⟨hu, hv⟩
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      have eF : F ((k.val - g) * 1536 + c.val) = ((fac (d c.val) (uAt β ub c.val) (bAt β slot c.val) (G · c.val) k.val).1,
          (fac (d c.val) (uAt β ub c.val) (bAt β slot c.val) (G · c.val) k.val).2, τ (ga + (k.val * 1536 + c.val))) := by
        rw [← hF]
        simp only [show ((k.val - g) * 1536 + c.val) % 1536 = c.val by omega,
          show g + ((k.val - g) * 1536 + c.val) / 1536 = k.val by omega,
          show g * 1536 + ((k.val - g) * 1536 + c.val) = k.val * 1536 + c.val by omega]
      rw [N2_val] at e1
      exact spec_bind (read_vec h3 (k := ga + (k.val * 1536 + c.val)) (by omega) (by omega)) fun w hw =>
        spec_bind (round_push h6 (eF ▸ hu) (eF ▸ hv) (eF ▸ hw) (by omega)) fun r' hr' => (spec_ok _).2 ⟨_, rfl, by rw [← Nat.add_assoc]; exact hr'⟩
    · intro it it' r e h6
      simp only [circuit.Attempt.grouped_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, N2_val ▸ h6⟩
    rintro ⟨s', r'⟩ ⟨h0, h7⟩
    obtain rfl : s = s' := h0.symm
    exact (spec_ok _).2 ⟨_, rfl, by omega, rfl, by rwa [show (k.val + 1 - g) * 1536 = (k.val - g) * 1536 + 1536 by omega]⟩
  · rintro it it' ⟨_, r⟩ e ⟨-, -, h5⟩
    simp only [circuit.Attempt.grouped_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [show b.val - g = n.val by omega] at h5⟩
theorem plain_spec (h : Mid s β slot ub g G d) (hx : Has s.ready.x.val 1536 x) {v : field.Shares} (hv : v.val = []) :
    circuit.Attempt.ask_loop { start := 0#usize, «end» := circuit.N2 } s.bits s.kept s.ready v ⦃ r =>
      Has r.val 1536 fun c => x c - number (bAt β slot c) 0 23 ⦄ := by
  unfold circuit.Attempt.ask_loop
  have := N1_val; have := N2_val; have := h.low
  refine index_loop _ (fun k (y : field.Shares × field.Shares) => y.1 = s.bits ∧ Has y.2.val k fun c => x c - number (bAt β slot c) 0 23)
    _ _ _ _ (by simp) ⟨rfl, hv ▸ has_nil⟩ ?_ ?_
  · rintro c it it' ⟨_, r⟩ hc e ⟨rfl, h1⟩
    simp only [circuit.Attempt.ask_loop.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    exact spec_bind (kept_spec h.kept (k := 1280 + c.val) (by omega) (by omega)) fun p hp =>
      spec_bind (number_spec h.bits.deref hp.1 (by decide) (by have := hp.2; show _ + 23 ≤ _; omega)) fun y hy =>
      spec_bind (read_vec hx.reads rfl (by omega)) fun z hz => spec_bind (sub_is hz hy) fun w hw =>
      spec_bind (push_has h1 (hw.of_eq (congrArg _ (number_shift _ _ _).symm)) (by omega)) fun r' hr => (spec_ok _).2 ⟨_, rfl, rfl, hr⟩
  · rintro it it' ⟨_, r⟩ e ⟨-, h1⟩
    simp only [circuit.Attempt.ask_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, N2_val ▸ h1⟩
/-- The products after a round that opened `w`. -/
def grown (G : ℕ → ℕ → Fq) (g : ℕ) (w l : ℕ → Fq) (k c : ℕ) : Fq :=
  if k < g then G k c else held (w ((k - g) * 1536 + c)) (l (k * 1536 + c))
theorem take_groups_loop_spec (h : Mid s β slot ub g G d) (hm : Masks s τ ga) {o : Slice U32} {m : ℕ} {w : ℕ → Fq} (ho : Reads o.val m w)
    {a e : Usize} {n : ℕ} (ha : a.val = g) (he : e.val = n * 1536) (hn : g + n ≤ 24) (hm' : n * 1536 ≤ m) :
    circuit.Attempt.take_groups_loop { start := 0#usize, «end» := e } s.at s.tape s.groups o a ⦃ r => r.1 = s.at ∧ r.2.1 = s.tape ∧
      Has r.2.2.val ((g + n) * 1536) fun j => grown G g w (fun i => τ (ga + i)) (j / 1536) (j % 1536) ⦄ := by
  unfold circuit.Attempt.take_groups_loop
  obtain ⟨h1, h2, h3⟩ := hm
  have := N2_val
  have h0 : Has s.groups.val (g * 1536) fun j => grown G g w (fun i => τ (ga + i)) (j / 1536) (j % 1536) :=
    h.groups.congr fun j hj => by rw [grown, if_pos (by omega)]
  refine index_loop _ (fun k (y : field.Shares × field.Shares) => y.1 = s.tape ∧
    Has y.2.val (g * 1536 + k) fun j => grown G g w (fun i => τ (ga + i)) (j / 1536) (j % 1536)) _ _ _ _ (by simp)
    ⟨rfl, by rw [show (0#usize).val = 0 from rfl, Nat.add_zero]; exact h0⟩ ?_ ?_
  · rintro i it it' ⟨_, r⟩ hi e ⟨rfl, h4⟩
    simp only [circuit.Attempt.take_groups_loop.body, e, bind_tc_ok]
    refine spec_bind (read_slice ho rfl (by omega)) fun y hy => ?_
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    rw [N2_val] at e2
    refine spec_bind (read_vec h3 (k := ga + (g * 1536 + i.val)) (by omega) (by omega)) fun z hz => spec_bind (add_is hy hz) fun u hu =>
      spec_bind (push_has h4 (hu.of_eq ?_) (by omega)) fun r' hr => (spec_ok _).2 ⟨_, rfl, rfl, by rw [← Nat.add_assoc]; exact hr⟩
    rw [held_eq, grown, if_neg (by omega), show ((g * 1536 + i.val) / 1536 - g) * 1536 + (g * 1536 + i.val) % 1536 = i.val by omega,
      show (g * 1536 + i.val) / 1536 * 1536 + (g * 1536 + i.val) % 1536 = g * 1536 + i.val by omega]
  · rintro it it' ⟨_, r⟩ e ⟨rfl, h4⟩
    simp only [circuit.Attempt.take_groups_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, by rwa [he, ← add_mul] at h4⟩
theorem attempt_digits_spec (h : Mid s β slot ub 24 G d) : circuit.Attempt.digits s ⦃ r => Has r.val 1536 fun c =>
    number (uAt β ub c) 0 4 - number (bAt β slot c) 0 4 + (wrapAt (d c) (bAt β slot c) (G · c) 6 13 + G 22 c) +
      8 • (G 21 c + signAt (uAt β ub c) (bAt β slot c) (G · c) 3 19) + 16 • G 23 c ⦄ := by
  unfold circuit.Attempt.digits circuit.Attempt.digits_loop
  have := N1_val; have := N2_val; have := h.low; have := h.at_u
  step as ⟨v, hv⟩
  refine index_loop _ (fun k (y : field.Shares) => Has y.val k _) _ _ _ _ (by simp) (hv ▸ has_nil) ?_
    fun it it' r e h1 => by
      simp only [circuit.Attempt.digits_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, N2_val ▸ h1⟩
  intro c it it' r hc e h1
  have hc : c.val < 1536 := by omega
  simp only [circuit.Attempt.digits_loop.body, e, bind_tc_ok]
  refine spec_bind (wrap_spec h hc (by decide) rfl (by decide) rfl (by decide)) fun _ a1 =>
    spec_bind (group_spec h hc rfl (by decide)) fun _ a2 => spec_bind (add_is a1 a2) fun _ a3 => ?_
  step as ⟨i, ei⟩
  refine spec_bind (kept_spec h.kept (k := 1280 + c.val) (by omega) (by omega)) fun p hp =>
    spec_bind (number_spec h.bits.deref hp.1 (by decide) (by have := hp.2; show _ + 4 ≤ _; omega)) fun _ a4 => ?_
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  refine spec_bind (number_spec h.bits.deref (k := ub + 4 * c.val) (by omega) (by decide) (by show _ + 4 ≤ _; omega)) fun _ a5 =>
    spec_bind (sub_is a5 a4) fun _ a6 => spec_bind (add_is a6 a3) fun _ a7 => spec_bind (group_spec h hc rfl (by decide)) fun _ a8 =>
    spec_bind (sign_spec h hc rfl (by decide) rfl (by decide)) fun _ a9 => spec_bind (add_is a8 a9) fun _ b1 =>
    spec_bind (mul_is (is_nat 8#u32 8 rfl (by decide)) b1) fun _ b2 => spec_bind (group_spec h hc rfl (by decide)) fun _ b3 =>
    spec_bind (mul_is (is_nat 16#u32 16 rfl (by decide)) b3) fun _ b4 => spec_bind (add_is b2 b4) fun _ b5 =>
    spec_bind (add_is a7 b5) fun _ b6 => spec_bind (push_has h1 (b6.of_eq ?_) (by omega)) fun r' hr => (spec_ok _).2 ⟨_, rfl, hr⟩
  rw [number_shift, number_shift, nsmul_eq_mul, nsmul_eq_mul, ← add_assoc]; rfl

/-- The state before the round that starts at group `g`, after `t` rounds. -/
structure Late (s : circuit.Attempt) (β τ x : ℕ → Fq) (slot : ℕ → ℕ) (ub ga : ℕ) (r₀ : circuit.Ready) (t g : ℕ) (G : ℕ → ℕ → Fq)
    (d : ℕ → Fq) : Prop where
  mid : Mid s β slot ub g G d
  masks : Masks s τ ga
  taken : s.taken.val = t
  x : Has s.ready.x.val 1536 x
  same : s.ready.xi = r₀.xi ∧ s.ready.m = r₀.m ∧ s.ready.m2 = r₀.m2 ∧ s.ready.x = r₀.x
variable {r₀ : circuit.Ready} {a : mldsa.ring.Matrix}
theorem groups_of_spec {k : Usize} {t g n : ℕ} (e : k.val = t)
    (h : (t, g, n) ∈ [(3, 0, 10), (4, 10, 6), (5, 16, 2), (6, 18, 2), (7, 20, 2), (8, 22, 1), (9, 23, 1)]) :
    circuit.Attempt.groups_of k ⦃ u v => u.val = g ∧ v.val = n ⦄ := by
  unfold circuit.Attempt.groups_of
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;> rw [e] <;> exact (spec_ok _).2 ⟨rfl, rfl⟩
/-- `take` runs the step of its round and counts the round. -/
theorem take_of {o : Slice U32} {P : Bool → circuit.Attempt → Prop} {t : ℕ} (ht : s.taken.val = t) (h9 : t ≤ 9)
    (h : (if t = 0 then circuit.Attempt.take_squares s o else if t = 1 then circuit.Attempt.take_cubes s o
      else if t = 2 then circuit.Attempt.take_tests s a o else do let s' ← circuit.Attempt.take_groups s o; ok (true, s'))
      ⦃ live s' => s'.taken = s.taken ∧ ∀ k : Usize, k.val = t + 1 → P live { s' with taken := k } ⦄) :
    circuit.Attempt.take s a o ⦃ live s' => P live s' ⦄ := by
  unfold circuit.Attempt.take
  split <;> rename_i e
  case h_4 =>
    obtain ⟨n0, n1, n2⟩ : t ≠ 0 ∧ t ≠ 1 ∧ t ≠ 2 := by subst ht; exact ⟨‹_›, ‹_›, ‹_›⟩
    rw [if_neg n0, if_neg n1, if_neg n2] at h
    have e3 : (do let s' ← circuit.Attempt.take_groups s o; ok (s', true) : Result (circuit.Attempt × Bool)) =
        (do let s' ← circuit.Attempt.take_groups s o; ok (true, s')) >>= fun y => ok (y.2, y.1) := by
      simp only [LawfulMonad.bind_assoc, bind_tc_ok]
    rw [e3, LawfulMonad.bind_assoc]
    refine spec_bind h ?_
    rintro ⟨b, s'⟩ ⟨h1, h2⟩
    simp only [bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨k, hk⟩
    exact h2 k (by scalar_tac)
  all_goals
    rw [e] at ht; subst ht
    simp only [if_true, if_false, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at h
    rw [LawfulMonad.bind_assoc]
    refine spec_bind h ?_
    rintro ⟨b, s'⟩ ⟨h1, h2⟩
    simp only [bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨k, hk⟩
    exact h2 k (by scalar_tac)
theorem follows_products {B : Type} {Is : circuit.Ready → B → Prop} {t n k m : ℕ} {ns : List ℕ} {xy : ℕ → ℕ → Fq × Fq} {v : ℕ → Fq}
    {f : (ℕ → ℕ → Fq) × (ℕ → Fq) → Circ Fq (Option B)} (h : Late s β τ x slot ub ga r₀ t g G d)
    (ht : (t, g, n) ∈ [(3, 0, 10), (4, 10, 6), (5, 16, 2), (6, 18, 2), (7, 20, 2), (8, 22, 1), (9, 23, 1)])
    (hk : k = if t = 3 then 1536 else 0) (hm : n * 1536 + k = m)
    (hv : t = 3 → ∀ c < 1536, v c = x c - number (bAt β slot c) 0 23)
    (hxy : ∀ i < n, ∀ c < 1536, xy i c = fac (d c) (uAt β ub c) (bAt β slot c) (G · c) (g + i))
    (hf : ∀ s' G' pr pl, Late s' β τ x slot ub ga r₀ (t + 1) (g + n) G' (if t = 3 then pl else d) → (∀ i < g, G' i = G i) →
      (∀ i c, G' (g + i) c = pr i c) → Attempts a Is ns (f (pr, pl)) s') :
    Attempts a Is (m :: ns) (products (fun i => τ (ga + i)) g n xy k v >>= f) s := by
  have h3 : 3 ≤ t ∧ t ≤ 9 ∧ g + n ≤ 24 ∧ (t = 3 → g = 0 ∧ n = 10) ∧ (t ≠ 3 → 10 ≤ g) ∧ ∀ k < n, start (g + k) ≤ g := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ht
    rcases ht with h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;> decide
  obtain ⟨h3, h9, h24, h30, h10, hst⟩ := h3
  have := N2_val
  refine follows_opens (f := fun o => f (fun i c => held (o (i * 1536 + c)) (τ (ga + ((g + i) * 1536 + c))), fun c => o (n * 1536 + c)))
    hm ?_ fun o w ho => ?_
  · unfold circuit.Attempt.ask
    have := h.taken
    split
    iterate 3 omega
    refine spec_bind (groups_of_spec h.taken ht) ?_
    rintro ⟨u, c⟩ ⟨hu, rfl⟩
    refine spec_bind (grouped_spec h.mid h.masks h24 hu hst) fun r hr => ?_
    replace hr := hr.congr (G' := fun i => ((xy (i / 1536) (i % 1536)).1, (xy (i / 1536) (i % 1536)).2, τ (ga + (g * 1536 + i))))
      fun i hi => by rw [hxy _ (by omega) _ (by omega)]
    have ht' := h.taken
    split
    · have : t = 3 := by scalar_tac
      step as ⟨p, hp⟩
      refine spec_bind (plain_spec h.mid h.x hp) fun p' hp' => (spec_ok _).2 ?_
      rw [hk, if_pos this]
      exact hr.roundIs (hp'.congr fun c hc => (hv this c hc).symm)
    · have : t ≠ 3 := by scalar_tac
      rw [hk, if_neg this]
      exact (spec_ok _).2 hr.roundIs'
  · have key : circuit.Attempt.take_groups s o ⦃ s' => s'.taken = s.taken ∧ ∀ k', Late { s' with taken := k' } β τ x slot ub ga r₀ k'.val
        (g + n) (grown G g w fun i => τ (ga + i)) (if t = 3 then fun c => w (n * 1536 + c) else d) ⦄ := by
      unfold circuit.Attempt.take_groups
      refine spec_bind (groups_of_spec h.taken ht) ?_
      rintro ⟨u, c⟩ ⟨hu, hc⟩
      step as ⟨i, ei⟩
      refine spec_bind (take_groups_loop_spec h.mid h.masks ho.reads hu (by rw [ei, hc, N2_val]) h24 (by omega)) ?_
      rintro ⟨l, tp, gs⟩ ⟨rfl, rfl, hg⟩
      have ht' := h.taken
      show (if s.taken = 3#usize then _ else _ : Result _) ⦃ _ ⦄
      split
      · have e3 : t = 3 := by scalar_tac
        have := ho.1
        rw [if_pos e3] at hk ⊢
        step as ⟨i1, e1⟩
        rw [hc, N2_val] at e1
        step as ⟨s2, e2, _⟩
        obtain ⟨⟨p⟩, ep, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec core.clone.CloneU32 s2 fun _ _ => rfl)
        rw [ep, bind_tc_ok]
        refine (spec_ok _).2 ⟨rfl, fun k' => ⟨⟨h.mid.at_u, h.mid.low, h.mid.bits, h.mid.kept, hg, h24, fun _ => ?_⟩, h.masks, rfl, h.x, h.same⟩⟩
        have hr := ho.reads.drop (n * 1536)
        show Has s2.val 1536 _
        rw [e2, e1]
        exact ⟨by simp; omega, fun j hj => hr.2 j (by omega)⟩
      · have e3 : t ≠ 3 := by scalar_tac
        rw [if_neg e3]
        exact (spec_ok _).2 ⟨rfl, fun k' => ⟨⟨h.mid.at_u, h.mid.low, h.mid.bits, h.mid.kept, hg, h24, fun _ => h.mid.d (h10 e3)⟩,
          h.masks, rfl, h.x, h.same⟩⟩
    refine take_of h.taken h9 ?_
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    refine spec_bind key fun s' ⟨h1, h2⟩ => (spec_ok _).2 ⟨h1, fun i ei => ?_⟩
    rw [if_pos rfl]
    refine hf _ _ _ _ (ei ▸ h2 i) (fun j hj => funext fun c => if_pos hj) fun j c => ?_
    exact (if_neg (by omega)).trans (by rw [Nat.add_sub_cancel_left])
theorem follows_rounding {B : Type} {Is : circuit.Ready → B → Prop} {f : (ℕ → Fq) × (ℕ → Fq) → B}
    (h : Late s β τ x slot ub ga r₀ 3 0 G d)
    (hf : ∀ (r : circuit.Ready) e d, r.xi = r₀.xi → r.m = r₀.m → r.m2 = r₀.m2 → r.x = r₀.x → Has r.e.val 1536 e → Has r.d.val 1536 d →
      Is r (f (e, d))) :
    Attempts a Is [16896, 9216, 3072, 3072, 3072, 1536, 1536] (rounding (fun i => τ (ga + i)) x (fun i c => uAt β ub c i)
      (fun i c => bAt β slot c i) >>= fun y => pure (some (f y))) s := by
  unfold rounding
  simp only [LawfulMonad.bind_assoc]
  refine follows_products h (by simp) rfl rfl (fun _ _ _ => rfl) (fun i hi c _ => by interval_cases i <;> rfl) ?_
  intro s G p d h _ hp
  simp only [zero_add, if_true] at h hp
  obtain rfl : G = p := funext fun i => funext (hp i)
  refine follows_products h (by simp) rfl rfl nofun (fun i hi c _ => by interval_cases i <;> rfl) ?_
  intro s G₅ r₅ _ h a₅ b₅
  replace h : Late s β τ x slot ub ga r₀ 5 16 G₅ d := by simpa using h
  have cm {G' : ℕ → ℕ → Fq} (e : ∀ i < 10, G' i = G i) (c j) (hj : j < 7) (f) :
      cmpAt (d c) (bAt β slot c) (G' · c) f j = cmpAt (d c) (bAt β slot c) (G · c) f j := by simp only [cmpAt, e _ (show 3 + j < 10 by omega)]
  have sm {G' : ℕ → ℕ → Fq} (e : ∀ i < 10, G' i = G i) (c j) (hj : j < 4) :
      sameAt (uAt β ub c) (bAt β slot c) (G' · c) j = sameAt (uAt β ub c) (bAt β slot c) (G · c) j := by
    simp only [sameAt, e _ (show j - 1 < 10 by omega)]
  refine follows_products h (by simp) rfl rfl nofun (fun i hi c _ => ?_) ?_
  · interval_cases i <;> simp (disch := omega) only [fac, wrapAt, signAt, cm a₅ c, sm a₅ c, ← b₅] <;> rfl
  intro s G₆ r₆ _ h a₆ b₆
  replace h : Late s β τ x slot ub ga r₀ 6 18 G₆ d := by simpa using h
  have a₆' (i) (hi : i < 10) : G₆ i = G i := (a₆ i (by omega)).trans (a₅ i hi)
  refine follows_products h (by simp) rfl rfl nofun (fun i hi c _ => ?_) ?_
  · interval_cases i <;> simp (disch := omega) only [fac, wrapAt, signAt, cm a₆' c, sm a₆' c, ← b₆] <;> rfl
  intro s G₇ r₇ _ h a₇ b₇
  replace h : Late s β τ x slot ub ga r₀ 7 20 G₇ d := by simpa using h
  have a₇' (i) (hi : i < 10) : G₇ i = G i := (a₇ i (by omega)).trans (a₆' i hi)
  have c₇ (i) (hi : i < 16) : G₇ i = G₅ i := (a₇ i (by omega)).trans (a₆ i hi)
  refine follows_products h (by simp) rfl rfl nofun (fun i hi c _ => ?_) ?_
  · interval_cases i <;> simp (disch := omega) only [fac, wrapAt, signAt, cm a₇' c, ← b₇, ← b₅, c₇ 12 (by omega)] <;> rfl
  intro s G₈ r₈ _ h a₈ b₈
  replace h : Late s β τ x slot ub ga r₀ 8 22 G₈ d := by simpa using h
  have a₈' (i) (hi : i < 10) : G₈ i = G i := (a₈ i (by omega)).trans (a₇' i hi)
  have c₈ (i) (hi : i < 16) : G₈ i = G₅ i := (a₈ i (by omega)).trans (c₇ i hi)
  refine follows_products h (by simp) rfl rfl nofun (fun i hi c _ => ?_) ?_
  · interval_cases i
    simp (disch := omega) only [fac, wrapAt, cm a₈' c, ← b₈, ← b₅, c₈ 14 (by omega), c₈ 11 (by omega)]; rfl
  intro s G₉ r₉ _ h a₉ b₉
  replace h : Late s β τ x slot ub ga r₀ 9 23 G₉ d := by simpa using h
  have a₉' (i) (hi : i < 10) : G₉ i = G i := (a₉ i (by omega)).trans (a₈' i hi)
  have c₉ (i) (hi : i < 16) : G₉ i = G₅ i := (a₉ i (by omega)).trans (c₈ i hi)
  refine follows_products h (by simp) rfl rfl nofun (fun i hi c _ => ?_) ?_
  · interval_cases i
    simp (disch := omega) only [fac, wrapAt, cm a₉' c, ← b₉, ← b₈, ← b₅, c₉ 13 (by omega), a₉ 21 (by omega)]; rfl
  intro s G₀ r₀' _ h a₀ b₀
  replace h : Late s β τ x slot ub ga r₀ 10 24 G₀ d := by simpa using h
  show circuit.Attempt.impl.ready s ⦃ _ ⦄
  unfold circuit.Attempt.impl.ready
  step as ⟨xi, e1⟩; step as ⟨m, e2⟩; step as ⟨x', e3⟩; step as ⟨m2, e4⟩
  refine spec_bind (attempt_digits_spec h.mid) fun e he => ?_
  rw [clone32, bind_tc_ok]
  refine (spec_ok _).2 (hf _ _ _ (e1.trans h.same.1) (e2.trans h.same.2.1) (e4.trans h.same.2.2.1) (e3.trans h.same.2.2.2)
    (he.congr fun c _ => ?_) (h.mid.d (by omega)))
  simp (disch := omega) only [wrapAt, signAt, cm (fun i hi => (a₀ i (by omega)).trans (a₉' i hi)) c, ← b₀, ← b₉, ← b₈, ← b₇, ← b₅,
    a₀ 13 (by omega), a₀ 22 (by omega), a₀ 21 (by omega), a₀ 19 (by omega), c₉ 13 (by omega), a₉ 21 (by omega), a₉ 19 (by omega),
    a₈ 19 (by omega)]
  rfl
end Refine.Gyre
