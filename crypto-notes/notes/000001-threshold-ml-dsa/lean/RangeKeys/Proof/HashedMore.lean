import RangeKeys.Statement.HashedMore
import RangeKeys.Proof.HashedTop
import RangeKeys.Proof.HashedEuf
import RangeKeys.Proof.TightTop
import RangeKeys.Proof.TightRows
import RangeKeys.Proof.TightQuantum
/-! # One target for names that are digests, and the reductions as quantum programs -/
set_option exponentiation.threshold 1100
noncomputable section
namespace RangeKeys.Hashed
open Common Common.Hop ShortLived RangeKeys.Lists Classical Finset Function
open scoped BigOperators
variable {G : Setting} {B : Book G} {X : Full.Dealing G} {E : Fin G.f ↪ Party G} {w : ℕ} {α : Type}

/-- The side for many signers at the functions `F`. -/
abbrev sideAt (c : Cut G) (F : Pads c) (E : Fin G.f ↪ Party G) (𝒜 : Adversary B X) (W : Widths) (m : ℕ) (v : Rules) : ℝ :=
  Many.sideRules G.signer W Many.sigma0 (1 / 2 ^ 77) (16 / 2 ^ 1000) B.most m
    (Tight.toMany (G := bare (bare G)) E (toStart c F E 𝒜)) v
theorem mean_side (c : Cut G) (𝒜 : Adversary B X) (W : Widths) (m : ℕ) (v : Rules) (hL : G.L ≤ 4640) (hu : B.most ≤ 2 ^ 40) :
    Tight.Sided G B.most m v (𝔼 F, sideAt c F E 𝒜 W m v) (target c E 𝒜 m W 0 1) := by
  intro e f e0 f0 h1 h2
  have c1 : (G.L : ℝ) ≤ 4640 := by exact_mod_cast hL
  have c3 : (B.most : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hu
  have g8 : (G.L * (B.most * G.L) * (16 / 2 ^ 1000) : ℝ) ≤ 1 / 2 ^ 800 :=
    calc _ ≤ (4640 * (2 ^ 40 * 4640) * (16 / 2 ^ 1000) : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  have s := Many.shape_le G.signer hL hu
    (fun j => 𝔼 F, Many.mlweG Many.sigma0 (Many.toKeyG W Many.sigma0 B.most j (Tight.toMany (G := bare (bare G)) E (toStart c F E 𝒜))))
    (y := 𝔼 F, World.rom.stmsis65 (Many.toSisMany W B.most (Tight.toMany (G := bare (bare G)) E (toStart c F E 𝒜))))
    (expect_nonneg fun _ _ => Rows.stmsis_nonneg _) (add_le_add g8 h1) (by positivity) h2 f0
  simp only [sideAt, Many.sideRules, target, Many.mlweG, mlwe_drawn, stmsis_drawn, zero_mul, zero_add, one_mul, expect_add_distrib,
    expect_sum_comm, ← mul_expect, expect_const univ_nonempty, add_assoc] at s ⊢
  linarith
theorem target_eq (c : Cut G) (𝒜 : Adversary B X) (m : ℕ) (W : Widths) (x y : ℝ) :
    target c E 𝒜 m W x y = x * msisTerm c E 𝒜 m + y * target c E 𝒜 m W 0 1 := by simp only [target, zero_mul, zero_add, one_mul]
section
variable (H : Hops) (T : Tight.Together) (C : Tight.ManyCounts) (M : Many.BoundRules) (h : Reduces)
include H T C M h
theorem tightAtRows_of : TightAtRows := by
  intro G B X c E w hB hX r hr hU 𝒜 k n m t hA hk ht ht'
  obtain ⟨fit, sp, hL⟩ := Tight.row_facts hr
  obtain ⟨a, b⟩ := h G B X c E w hB 𝒜 n m _ hA ((rulesMeet _ _ _ _ _).1 𝒜 k hk)
  obtain ⟨m0, -⟩ := le_more (B := B) (w := w) n m
  obtain ⟨z, hz⟩ : ∃ z, z = 2 * (k + B.added w n + ((G.N + 4) * G.Λ + 3 * G.N + 4) * (n + 4)) +
    (bare (bare G)).extra 0 (sent G (n + 2)) m := ⟨_, rfl⟩
  have one (F) : Full.chance (toFixed c F E 𝒜) InSession ≤ ((if m ≤ 1 then 0 else World.rom.msis65 (toMsis (toStart c F E 𝒜))) +
      sideAt c F E 𝒜 r.widths m (.counted z)) + (z ^ 2 / 2 ^ 512 + 2 * z / q ^ 17) := by
    obtain ⟨f, as, -⟩ := b F
    obtain ⟨p, d⟩ := Lists.counts (bare G) _ (bareDealing X) E 0 f _ _ m _ as
      ((rulesMeet _ _ _ _ _).1 _ _ ((counts G B X c F E w hB 𝒜 n m hA).2.2 k hk))
    rw [counted_under, shown_added] at d
    have e := Tight.full_counted (G := bare (bare G)) (X := bareDealing (bareDealing X)) H T C M (bare_fit f.base) hX fit sp
      (session_split _ (Full.toBase_asks (G := bare (bare G)) E p).2) p (Lists.opens (bare G) _ _ E _) d
    rw [hz]
    exact e.trans (add_assoc ..).le
  have e := expect_le_expect (s := univ) fun F _ => one F
  rw [expect_add_distrib, expect_add_distrib, expect_const univ_nonempty, msisTerm_eq] at e
  have s := Tight.counted_core (c := z) hL hU
    (by
      have : (bare (bare G)).extra 0 (sent G (n + 2)) m = (bare G).extra 0 (sent G (n + 2)) m := rfl
      unfold Book.more at ht; omega)
    (hz ▸ (Tight.le_extra (G := bare (bare G)) 0 _ m).trans (Nat.le_add_left _ _)) (mean_side (E := E) c 𝒜 r.widths m _ hL hU)
  have pr := price_counted c (k := k) (n := n) (t := t) (by omega)
  rw [target_eq]
  linarith
theorem tightQuantum_weighed : ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) (c : Cut G) E w, B.Fit E w → X.Fit → ∀ row,
    G.OnRow row → B.most ≤ 2 ^ 40 → ∀ (𝒜 : Adversary B X) (k d h n m t : ℕ),
    ((Rules.quantum k d h).under (max · 1) 0).Bounds Move.isHash 𝒜 →
    Asks 𝒜 n m → k + h + B.more w n m + 30000 * (B.most + 1) ≤ t → d ≤ k → t ≤ 2 ^ 256 →
    chance 𝒜 ≤ forged 𝒜 + target c E 𝒜 m row.widths 1.001 1.003 +
      (t ^ 3 / 2 ^ 502 + (d + 1) * t / 2 ^ 377 + 1 / 2 ^ 149 + t ^ 3 * 2 ^ G.N / 2 ^ 506 + t ^ 3 / 2 ^ 508) := by
  intro G B X c E w hB hX r hr hU 𝒜 k d j n m t caps hA hc hd hc'
  obtain ⟨fit, sp, hL⟩ := Tight.row_facts hr
  obtain ⟨a, b⟩ := h G B X c E w hB _ n m _ hA caps
  rw [price_again] at a
  simp only [under_again] at b
  obtain ⟨m0, -⟩ := le_more (B := B) (w := w) n m
  obtain ⟨x, hx⟩ : ∃ x, x = B.added w n + ((G.N + 4) * G.Λ + 3 * G.N + 4) * (n + 4) := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o, o = (bare (bare G)).extra 0 (sent G (n + 2)) m := ⟨_, rfl⟩
  have hc₁ : k + j + 2 * x + o + 30000 * (B.most + 1) ≤ t := by
    rw [hx, ho]; exact le_of_eq_of_le (congrArg (· + _) (Nat.add_assoc ..)) hc
  let v := ((Rules.quantum k d j).under id x).under (max · 2) o
  have one (F) : Full.chance (toFixed c F E 𝒜) InSession ≤
      (1.001 * (if m ≤ 1 then 0 else World.rom.msis65 (toMsis (toStart c F E 𝒜))) +
        1.001 * 1.001 * sideAt c F E 𝒜 r.widths m v) +
      (1.001 * (t ^ 3 * (299 / 2 ^ 512) + (d + 1) * t * (4004 / 2 ^ 390) + 1.001 / 2 ^ 271) +
        ((d + 1) * t * (4004 / 2 ^ 390) + 1.001 / 2 ^ 271)) := by
    obtain ⟨f, as, u⟩ := b F
    obtain ⟨p, g⟩ := Lists.counts (bare G) _ (bareDealing X) E 0 f _ _ m _ as u
    rw [shown_added] at g
    have e := Tight.full_rules (G := bare (bare G)) (X := bareDealing (bareDealing X)) H T C M (bare_fit f.base) hX fit sp
      (session_split _ (Full.toBase_asks (G := bare (bare G)) E p).2) p (Lists.opens (bare G) _ _ E _) g
    have cs := C (bare (bare G)) E 0 (bare_fit f.base) _ _ m _ (Full.toBase_asks (G := bare (bare G)) E p)
      (Full.toBase_bounds (G := bare (bare G)) (E := E) p g)
    have y0 := (ENNReal.toReal_nonneg : 0 ≤ Many.chance _ B.most _).trans (M _ r.widths _ _ _ B.most fit sp _ m _ cs.2 cs.1)
    rw [Tight.under_twice] at y0
    replace y0 : 0 ≤ sideAt c F E 𝒜 r.widths m v := by
      refine y0.trans (le_of_eq ?_)
      simp only [v, hx, ho, sideAt]
      generalize ((G.N + 4) * G.Λ + 3 * G.N + 4) * (n + 4) = y
      simp only [Many.sideRules, Rules.under, Gains.under, id, max_self,
        show max 2 1 = 2 from rfl, show max 1 2 = 2 from rfl, mul_add, add_assoc, add_comm (2 * y)]
      rfl
    have z : 0 ≤ if m ≤ 1 then 0 else World.rom.msis65 (toMsis (toStart c F E 𝒜)) := by
      split; exacts [le_rfl, ENNReal.toReal_nonneg]
    have hc₂ : k + j + 2 * x + o ≤ t := by omega
    have i := inner_lift hc₂ le_rfl y0 hd
    have l := outer_lift (d := d) hc₂ (add_le_add (le_refl (if m ≤ 1 then 0 else World.rom.msis65 (toMsis (toStart c F E 𝒜)))) i)
      (by positivity)
    refine e.trans ((le_of_eq_of_le ?_ l).trans (le_of_eq (by ring)))
    simp only [v, hx, ho, sideAt]
    generalize ((G.N + 4) * G.Λ + 3 * G.N + 4) * (n + 4) = y
    simp only [liftFew, Tight.inner, Tight.lifted, Many.sideRules, Rules.under, Gains.under, id, max_self,
      show max 2 1 = 2 from rfl, show max 1 2 = 2 from rfl, mul_add, add_assoc, add_comm (1 * y), add_comm (2 * y)]
    rfl
  have e := expect_le_expect (s := univ) fun F _ => one F
  rw [expect_add_distrib, expect_add_distrib, expect_const univ_nonempty, ← mul_expect, ← mul_expect, msisTerm_eq] at e
  have s := Tight.quantum_side hL hU (ho ▸ Tight.le_extra (G := bare (bare G)) 0 _ m) hc₁ hd hc'
    (mean_side (E := E) c 𝒜 r.widths m v hL hU)
  have p : 0 ≤ target c E 𝒜 m r.widths 0 1 := by
    simp only [target, zero_mul, zero_add, one_mul]
    exact add_nonneg (sum_nonneg fun _ _ => le_max_left _ _) (Rows.stmsis_nonneg _)
  have n3 : (0 : ℝ) ≤ t ^ 3 := by positivity
  have dc : (0 : ℝ) ≤ (d + 1) * t := by positivity
  have pr := price_quantum c (h := j) (n := n) (t := t) (by omega) hd
  rw [target_eq]
  linarith
theorem tightQuantum_core : ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) (c : Cut G) E w, B.Fit E w → X.Fit → ∀ row,
    G.OnRow row → B.most ≤ 2 ^ 40 → ∀ (𝒜 : Adversary B X) (k d h n m t : ℕ), (Rules.quantum k d h).Bounds Move.isHash 𝒜 →
    Asks 𝒜 n m → k + h + B.more w n m + 30000 * (B.most + 1) ≤ t → d ≤ k → t ≤ 2 ^ 256 →
    chance 𝒜 ≤ forged 𝒜 + target c E 𝒜 m row.widths 1.001 1.003 +
      (t ^ 3 / 2 ^ 502 + (d + 1) * t / 2 ^ 377 + 1 / 2 ^ 149 + t ^ 3 * 2 ^ G.N / 2 ^ 506 + t ^ 3 / 2 ^ 508) :=
  fun G B X c E w hB hX r hr hU 𝒜 k d j n m t caps =>
    tightQuantum_weighed H T C M h G B X c E w hB hX r hr hU 𝒜 k d j n m t (rules_again caps)
theorem tightAtRowsQuantum_of : TightAtRowsQuantum := fun G B X c E w hB hX r hr hU 𝒜 k d j n m t caps =>
  tightQuantum_core H T C M h G B X c E w hB hX r hr hU _ k d j n m t ((rulesMeet _ _ _ _ _).2 𝒜 k d j caps)
end

/-! ## Quantum programs -/
section
variable {I Q α I' Q' α' I'' Q'' α'' T T' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
/-- A reduction under a layer that answers a call by one call is a reduction at twice its calls for a slot. -/
theorem ready_comp {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} {o o' o''} {data : L.σ → T} {data' : L'.σ → T'}
    {ans ans' fits' kinds kinds' Inv w n k w' m} (reads : L.Reads o o' data ans (max · 1))
    (calls : L.Steps o (Sum.elim o' fun _ => true) Inv w) (sends : L.Steps o (onBelow (!o' ·)) Inv n) (un : Uniform L.ν kinds)
    (h' : Compose.Ready L' o' o'' data' fits' ans' kinds' k w' m) :
    Compose.Ready (L.comp L') o o'' (fun s => (data s.1, data' s.2)) (fun t => fits' t.2)
      (fun t x => (ans t.1 x).via (readsBoth ans' t.2)) (kinds ++ kinds') k (w * k + (n + 1) * w') (2 * k) := by
  obtain ⟨c, Inv', rfl, one, r, s, f, u, sm, -⟩ := h'
  have st := Made.steps _ _ _ _ _ _ _ _ _ _ _ _ L L' o o' o'' c Inv Inv' w n w'
    (Made.solves _ _ _ _ _ _ _ _ _ L' o' o'' data' ans' c r).1 calls sends s
  rw [max_eq_right one] at st
  refine ⟨fun j => max (c j) 1, _, max_eq_left one, one,
    (Made.solves _ _ _ _ _ _ _ _ _ L o o' data ans _ reads).2.1 _ _ _ _ _ L' o'' data' ans' c r, st, fun x hx => f _ hx.2,
    ⟨?_, ?_⟩, sm, .inl le_rfl⟩
  · rintro (z | z); exacts [un.1 z, u.1 z]
  · rintro (z | z); exacts [List.mem_append_left _ (un.2 z), List.mem_append_right _ (u.2 z)]
end
theorem small_hashed : Hop.Small Move.isHash (Move.Reply (B := B) (X := X)) :=
  small_of_kinds [Out, Dig × Cover (bare G), X.Bits × Op, Dig]
    (by simp only [List.forall_mem_cons]; refine ⟨?_, ?_, ?_, ?_, nofun⟩ <;> infer_instance)
    fun x hx => by cases x <;> first | (cases hx; done) | simp
variable (c : Cut G) (F : Pads c)
theorem wrap_steps (h : B.Fit E w) (b : Bool) : (wrap c F B X).Steps Move.isHash
    (Sum.elim (fun y => Lists.Move.isHash y == b) fun _ => b) (fun _ => True) (b.toNat * ((B.n + 1) * w + 1) + 1) := by
  let mk : Lists.Move (shown c F B) (bareDealing X) ⊕ Own B → Bool := Sum.elim (fun y => Lists.Move.isHash y == b) fun _ => b
  have spend {β : Type} {p : Lower c F B X β} {k : ℕ} (hp : p.Calls mk k) : Law.Spends mk p k fun _ _ => True :=
    spends_of hp.law (RangeKeys.leaves_true p)
  have msg (y : Lists.Move (shown c F B) (bareDealing X)) (hy : y.isHash = false) : (send c F y).Calls mk (!b).toNat :=
    ⟨by cases b <;> simp [mk, hy], fun _ => trivial⟩
  have ans (x : Name B) : (answer (X := X) c F x).Calls mk b.toNat := ⟨le_rfl, fun _ => trivial⟩
  have low {β : Type} {p : P β} (u : p.Calls (fun _ => true) w) : (lowH (B := B) (X := X) c F p).Calls mk (b.toNat * w) :=
    .via (fun _ => by cases b <;> exact ⟨le_rfl, fun _ => trivial⟩) u
  have le : b.toNat * w + b.toNat ≤ b.toNat * ((B.n + 1) * w + 1) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by nlinarith)
  have bb : (!b).toNat + b.toNat = 1 := by cases b <;> rfl
  have sg (sk : Fin B.n → G.Γ.SK) (u j x pk terms o) : (signs (fun y => answer (X := X) c F (.list y))
      (fun j m => lowH c F (G.Γ.sign (sk j) m)) u j x pk terms o).Calls mk (b.toNat + b.toNat * w) :=
    .bind (ans _) fun _ => .map (low (h.base.calls.2.1 _ _))
  refine ⟨fun i => spend ?_, fun x u hx _ => spend (.map ?_), fun _ _ _ => trivial⟩
  · exact .map ((Prog.Calls.each fun _ => low h.base.calls.1).mono (by nlinarith [Nat.zero_le (b.toNat * w)]))
  · cases x with
    | hash | commit | draw | name => exact absurd rfl hx
    | «open» x => exact .bind_le (ans _) (fun _ => .bind (ans _) fun _ => .ite (.map (msg _ rfl)) (.pure _ _)) (by omega)
    | turn κ S t => exact .map ((msg _ rfl).mono (by omega))
    | vouch κ i pk =>
      simp only [plays]; split
      · exact .bind_le (msg _ rfl) (fun _ => .ite (sg ..) (.pure _ _)) (by omega)
      · exact .pure _ _
    | other j x pk terms => exact .ite ((sg ..).mono (by omega)) (.pure _ _)
    | sign j m => exact .ite (.map ((low (h.base.calls.2.1 _ _)).mono (by omega))) (.pure _ _)
theorem after_of {Z I' α' T : Type} {V : Z → Type} [Nonempty α'] (h : B.Fit E w)
    {S : RangeKeys.Adversary (bare (bare G)) → I' → Prog Bytes (fun _ => Out) α'} {fits : T → Prop}
    {ans : T → (x : RangeKeys.Move (bare (bare G))) → Prog (Bytes ⊕ Z) (Two (fun _ => Out) V) x.Reply} {k n s}
    (p : Solver.Prepared (fun _ => true) S fits ans k n s) : RunsAfter c F E B X w S fits ans k n := by
  obtain ⟨σ, ν, first, host, last, data, rfl, p⟩ := p
  have r := (relays (G := bare G) (X := bareDealing X) (pool_fit h (places c F B))).comp
    ((Full.relays (G := bare (bare G)) (X := bareDealing (bareDealing X)) E).comp p)
  rw [show 0 * k + (1 + 1) * n = 2 * n by omega] at r
  have s1 := wrap_steps (X := X) c F h true
  have s2 := wrap_steps (X := X) c F h false
  simp only [beq_true, beq_false, Bool.toNat_true, Bool.toNat_false, one_mul, zero_mul, zero_add] at s1 s2
  have u := ready_comp (L := wrap c F B X) (data := fun _ => ()) (ans := routine c F) (kinds := [Fin c.M])
    ⟨fun s x hx => ?_, fun t x k hx => ?_⟩ s1 s2 ⟨?_, ?_⟩ r
  · refine ⟨_, _, _, _, _, _, Eq.subst (motive := fun S => Hop.Reduction _ _ _ S _ _ _ _ _ _ _) (funext fun 𝒜 => ?_)
      (u.reduction small_hashed)⟩
    refine (composes ..).trans ((composes ..).trans ((composes ..).trans (congrArg _ ?_)))
    exact ((Full.toBase_relay (G := bare (bare G)) E _).trans (congrArg _ ((toFull_relay (G := bare G) _).trans
      (congrArg _ (toNamed_eq c F 𝒜))))).symm
  · cases x with
    | hash | commit | draw | name => rfl
    | _ => cases hx
  · cases x with
    | hash | commit | draw => exact weigh_below rfl (le_max_left ..)
    | name y => exact ⟨le_max_right .., fun _ => trivial⟩
    | _ => cases hx
  · exact fun _ => ⟨inferInstanceAs (Fintype (Fin c.M)), inferInstanceAs (Nonempty (Fin c.M)), rfl⟩
  · exact fun _ => List.mem_cons_self

/-! ## The forger of an identity key -/
def eufWrap (B : Book G) (X : Full.Dealing G) (j : Fin B.n) : Layer ((Rho × Mat) × (Fin B.n → G.Γ.PK)) (Move.Reply (B := B) (X := X))
    (Forgery B) G.Γ.PK (Two (fun _ : Bytes => Out) fun _ : Bytes => Option G.Γ.Sig) (Bytes × G.Γ.Sig) where
  σ := ((Rho × Mat) × Ring B) × State B
  Z := Point B X
  V := Point.Ans
  ν := Point.law
  first pk := sample (unif (Rho × Mat)) >>= fun a => (fun k => ((a, update (fun i => (k i).1) j pk), (a, k), .empty)) <$>
    (each B.n fun _ => onH G.Γ.keygen).via forging
  host x u := (fun r => (r.1, u.1, r.2)) <$> (host u.1.1 x u.2).via (asking j u.1.2)
  last f _ := (lidOf f).via forging >>= fun d => pure (B.str d f.pk f.terms, f.vouches (f.slot j))
theorem toEuf_wrap (𝒜 : Adversary B X) (j : Fin B.n) : toEuf 𝒜 j = (eufWrap B X j).run 𝒜 := funext fun pk => by
  rw [toEuf_eq]
  refine congrArg (aside _) (Eq.trans (congrArg (Prog.bind _) (funext fun a => ?_)) (Law.bind_assoc ..).symm)
  refine Eq.trans (congrArg (Prog.bind _) (funext fun k => ?_)) (Law.map_bind ..).symm
  have e := serve_abs (fun s : State B => ((a, k), s)) (h := fun x s => (host a x s).via (asking j k))
    (h' := (eufWrap B X j).host) (fun _ _ => rfl) (𝒜 (a, update (fun i => (k i).1) j pk)) .empty
  refine Eq.trans ?_ (congrArg (Prog.bind · fun r => (eufWrap B X j).last r.1 r.2) e)
  refine Eq.trans ?_ (Law.map_bind _ _ _).symm
  rw [Common.via_serve]; rfl
abbrev markK (B : Book G) (X : Full.Dealing G) : (Bytes ⊕ Bytes) ⊕ Point B X → Bool :=
  Sum.elim Sum.isLeft fun z => true && decide (IsKept z)
theorem lots_calls (j : Fin B.n) (r : Ring B) {p : Full.Code (bare G) (bareDealing X) α} {k : ℕ} (h : p.Calls hashed k) :
    ((lots p).via (asking j r)).Calls (markK B X) k := by
  rw [lots, Common.via_via]
  refine (Prog.Calls.via (k := 1) (fun z => ?_) h).mono (by omega)
  cases z
  case h | g | draw => exact .call_one _
  all_goals exact .call_zero (by simp only [markK, Sum.elim_inr, Bool.true_and]; exact decide_eq_false id) _
theorem sign_calls {p : P α} {k : ℕ} (h : p.Calls (fun _ => true) k) : ((onH (B := B) (X := X) p).via forging).Calls (markK B X) k := by
  rw [onH, Common.via_via]
  exact (Prog.Calls.via (k := 1) (fun _ => .call_one _) h).mono (by omega)
theorem ready_euf (h : B.Fit E w) (j : Fin B.n) : Compose.Ready (Solver.inward (eufWrap B X j) IsKept) Move.isHash Sum.isLeft
    (fun _ => ()) (fun _ => True) eufRoutine [Dig × Cover (bare G), X.Bits × Op, Dig] 1
    ((G.N + 4) * G.Λ + 3 * G.N + 6 + (B.n + 1) * w) 1 := by
  have r : (Solver.inward (eufWrap B X j) IsKept).Reads Move.isHash Sum.isLeft (fun _ => ()) eufRoutine (max · 1) := by
    refine Solver.inward_reads (L := eufWrap B X j) (p := IsKept) (data := fun _ => ()) (fun s x hx => ?_) fun o x k hx => ?_
    · cases x with
      | hash | commit | draw | name => rfl
      | _ => cases hx
    · cases x with
      | hash y => exact weigh_below rfl (le_max_left ..)
      | commit | draw | name => exact weigh_side _ (le_max_right ..)
      | _ => cases hx
  have sg (k : Ring B) (i m) : (asking (X := X) j k (.inr (i, m))).Calls (markK B X) w :=
    .ite (.call_zero rfl _) (sign_calls (h.base.calls.2.1 _ _))
  have sv (k : Ring B) (u i x pk terms o) : ((signs (fun y => named (X := X) (.list y)) (fun j m => call (Sum.inr (j, m)))
      u i x pk terms o).via (asking j k)).Calls (markK B X) (1 + w) := by
    simp only [signs, named, Common.via_bind, Common.via_map, via_call]
    exact .bind (.call_one _) fun _ => .map (sg ..)
  have w1 : w ≤ (B.n + 1) * w := by nlinarith
  have u : Compose.Ready (Solver.inward (eufWrap B X j) IsKept) Move.isHash Sum.isLeft (fun _ => ()) (fun _ => True) eufRoutine
      [Dig × Cover (bare G), X.Bits × Op, Dig] 1 ((G.N + 4) * G.Λ + 3 * G.N + 6 + (B.n + 1) * w) 1 := by
    refine ⟨_, fun _ => True, rfl, le_rfl, r, Solver.inward_steps (b := true) ⟨fun pk => ?_, fun x u hx => .map ?_, fun _ _ => ?_⟩,
      fun _ _ => trivial, ⟨?_, ?_⟩, ?_, .inr (.inr ⟨fun o x hx => ?_, le_rfl⟩)⟩
    · refine .sample_bind fun _ => .map ?_
      rw [via_each]
      exact (Prog.Calls.each fun _ => sign_calls h.base.calls.1).mono (by nlinarith)
    · cases x with
      | hash | commit | draw | name => exact absurd rfl hx
      | «open» x => exact Prog.Calls.mono (a := 1 + 1) (.bind (.call_one _) fun _ => ⟨Bool.toNat_le _, fun _ => trivial⟩) (by omega)
      | turn κ S t =>
        simp only [host, via_ite, Common.via_map]
        refine .ite (.map ((lots_calls _ _ (Prog.Calls.via (k := 1) (fun z => ?_)
          (turn_calls (G := (B.inner κ S).on) h.base.size.1 ..))).mono (by simp [fare]; omega))) (.pure _ _)
        cases z <;> exact (Prog.Calls.call _).mono (by simp [hashed])
      | vouch κ i pk =>
        simp only [host]; split
        · simp only [via_ite, Common.via_map]; exact .ite (.map ((sv ..).mono (by omega))) (.pure _ _)
        · exact .pure _ _
      | other i x pk terms => simp only [host, via_ite, Common.via_map]; exact .ite (.map ((sv ..).mono (by omega))) (.pure _ _)
      | sign i m => simp only [host, via_ite, Common.via_map, via_call]; exact .ite (.map ((sg ..).mono (by omega))) (.pure _ _)
    · exact ⟨(Bool.toNat_le _).trans (by omega), fun _ => trivial⟩
    · rintro ⟨(_ | _ | _ | _ | _ | _) | _, z⟩
      exacts [z.elim, ⟨inferInstanceAs (Fintype (Dig × Cover (bare G))), inferInstanceAs (Nonempty (Dig × Cover (bare G))), rfl⟩,
        ⟨inferInstanceAs (Fintype (X.Bits × Op)), inferInstanceAs (Nonempty (X.Bits × Op)), rfl⟩, z.elim, z.elim, z.elim,
        ⟨inferInstanceAs (Fintype Dig), inferInstanceAs (Nonempty Dig), rfl⟩]
    · rintro ⟨(_ | _ | _ | _ | _ | _) | _, z⟩
      exacts [z.elim, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, z.elim, z.elim, z.elim,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)]
    · exact small_of_kinds [Out] (fun _ h => List.mem_singleton.1 h ▸ inferInstance)
        fun | .inl _, _ => List.mem_singleton_self _ | .inr _, h => nomatch h
    · cases x with
      | hash y => exact .inr ⟨.inl (.inl y), rfl, rfl, rfl⟩
      | commit e op => exact .inr ⟨.inr ⟨.inl (.g e op), trivial⟩, rfl, rfl, rfl⟩
      | draw e σ => exact .inr ⟨.inr ⟨.inl (.draw e σ), trivial⟩, rfl, rfl, rfl⟩
      | name y => exact .inr ⟨.inr ⟨.inr y, trivial⟩, rfl, rfl, rfl⟩
      | _ => cases hx
  exact u
theorem runs_euf (h : B.Fit E w) [Nonempty G.Γ.Sig] (j : Fin B.n) : Runs Sum.isLeft (toEuf (X := X) · j) (fun _ => True) eufRoutine
    [Dig × Cover (bare G), X.Bits × Op, Dig] 1 ((G.N + 4) * G.Λ + 3 * G.N + 6 + (B.n + 1) * w) 1 :=
  ⟨_, _, _, _, _, _, Eq.subst (motive := fun S => Hop.Reduction _ _ _ S _ _ _ _ _ _ _)
    (funext fun 𝒜 => (Solver.inward_run _ _ 𝒜).trans (toEuf_wrap 𝒜 j).symm) ((ready_euf h j).reduction small_hashed)⟩
theorem pointwise (a : Rho × Mat) (sk) :
    Law.Pointwise Move.isHash (fun _ => true) 1 fun x s => (host (B := B) (X := X) a x s).via (below sk) := fun x s hx => by
  cases x with
  | hash y => exact ⟨call (Sum.inl (Full.Point.h y)), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  | commit e op => exact ⟨call (Sum.inl (Full.Point.g e op)), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  | draw e σ => exact ⟨call (Sum.inl (Full.Point.draw e σ)), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  | name y => exact ⟨call (Sum.inr y), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  | _ => cases hx
theorem solves : Solves := by
  intro G B X c F E w h W σ0 u m G'
  have f := pool_fit h (places c F B)
  have b := bare_fit f.base
  exact ⟨pointwise,
    fun 𝒜 n hA => let z := (Full.toBase_asks (G := bare (bare G)) E (n := sent G (n + 2)) (m := m)
        (toFull_asks f (counts G B X c F E w h 𝒜 n m hA).1)).2
      ⟨(Solver.cuts (G := bare (bare G)) (E := E) _ z).1, rank_cut z, Tight.many_cut (G := bare (bare G)) E _ m z⟩,
    fun _ j => runs_euf h j, after_of c F h (Solver.prepared_msis b m),
    fun j => ⟨after_of c F h (rank_key b W m j), after_of c F h (rank_sis b W m j), after_of c F h (Tight.many_key b W σ0 u m j)⟩,
    after_of c F h (Tight.many_sis b W u m)⟩
end RangeKeys.Hashed
