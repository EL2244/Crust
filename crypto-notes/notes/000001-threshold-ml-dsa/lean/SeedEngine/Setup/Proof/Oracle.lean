import SeedEngine.Setup.Proof.OracleGame
import SeedEngine.Setup.Proof.Top
/-! With the keyed function as an oracle, uniform keys give way to a random function at a price for each call. -/
noncomputable section
namespace SeedEngine.Setup.Proof.Asking
open Finset Classical Common Common.Hop Setting Marking
open Function hiding eval
open GyreHelped.Links (eachOf Nil Key)
open GyreHelped.Links.Kem (Seeds seeds)
open scoped ENNReal

section Tools
variable {N K Λ : Type} [Fintype N] [Fintype K] [Nonempty K]
theorem key_rare (a : N ⊕ K) (h : N) :
    mean (Marking.whole N K) (fun κ => ind (a ≠ .inl h ∧ Sum.elim κ id a = κ h)) ≤ (Fintype.card K : ℝ≥0∞)⁻¹ := by
  by_cases ne : a = .inl h
  · exact mean_le _ fun _ _ => (ind_neg fun c => c.1 ne).trans_le zero_le
  rw [Marking.whole, mean_update (V := fun _ => K) h, mean_comm]
  refine mean_le _ fun u _ => le_of_eq ?_
  have (v : K) : Sum.elim (update u h v) id a = Sum.elim u id a := by
    rcases a with y | k
    · exact update_of_ne (fun c : y = h => ne (c ▸ rfl)) ..
    · rfl
  simp only [this, update_self, ne, ne_eq, not_false_eq_true, true_and, eq_comm (a := Sum.elim u id a), mean_ind_eq, unif_apply]

variable {Y : Λ → Type} [∀ l, Fintype (Y l)] [∀ l, Nonempty (Y l)]
omit [Fintype K] [Nonempty K] in
theorem tables_curry [Fintype (K × Λ)] [Fintype (K → (l : Λ) → Y l)] (φ : ((y : K × Λ) → Y y.2) → ℝ≥0∞) :
    mean (tables fun y : K × Λ => Y y.2) φ = mean (unif (K → (l : Λ) → Y l)) fun F => φ fun y => F y.1 y.2 :=
  (@mean_unif_congr (K → (l : Λ) → Y l) ((y : K × Λ) → Y y.2) (_) _ (_) _
    ⟨fun F y => F y.1 y.2, fun u k l => u (k, l), fun _ => rfl, fun _ => rfl⟩ φ).symm
omit [Fintype N] [Fintype K] [Nonempty K] in
theorem tables_split [Fintype (N × Λ)] [Fintype ((N ⊕ K) × Λ)] [Fintype (K → (l : Λ) → Y l)]
    (j : ((y : N × Λ) → Y y.2) → (K → (l : Λ) → Y l) → (y : (N ⊕ K) × Λ) → Y y.2)
    (a : ∀ r F h l, j r F (.inl h, l) = r (h, l)) (b : ∀ r F k l, j r F (.inr k, l) = F k l) (φ : ((y : (N ⊕ K) × Λ) → Y y.2) → ℝ≥0∞) :
    mean (tables fun y : (N ⊕ K) × Λ => Y y.2) φ =
      mean (unif (K → (l : Λ) → Y l)) fun F => mean (tables fun y : N × Λ => Y y.2) fun r => φ (j r F) := by
  let e : (K → (l : Λ) → Y l) × ((y : N × Λ) → Y y.2) ≃ ((y : (N ⊕ K) × Λ) → Y y.2) :=
    ⟨fun x => j x.2 x.1, fun u => (fun k l => u (.inr k, l), fun y => u (.inl y.1, y.2)),
      fun x => Prod.ext (funext fun k => funext fun l => b ..) (funext fun y => a ..),
      fun u => funext fun | (.inl h, l) => a .. | (.inr k, l) => b ..⟩
  exact (@mean_unif_congr _ _ (_) _ (_) _ e φ).symm.trans (@mean_unif_prod _ _ (_) _ (_) _ _)
end Tools

variable {G : Setting} {W : G.Wiring} {α : Type}

/-- The key and label of a call, under the keys `κ`. -/
def keyed (κ : G.Origin × Sym2 G.H → G.K) (y : Point G) : G.K × G.Label := (Sum.elim κ id y.1, y.2)

/-- The honest parties over a random function of calls. -/
abbrev low (G : Setting) := under (ro (V := Point.Ans (G := G)) fun y => unif y.Ans) lower

theorem low_move {c : G.Call (Held G)} {s T r} (hr : r ∈ (low G (.inl c) (s, T)).support) :
    ∃ g U, Move g s c r.1 r.2.1 U ∧ ∀ y, r.2.2 y ≠ none → T y ≠ none ∨ ∃ x ∈ U, y = point x := by
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨g, hg⟩ := exists_fits u.2
  dsimp only [lower] at hu ⊢
  rcases honest_move s c with ⟨m, i, τ, rfl, a, b, d⟩ | ⟨n, k⟩
  · rw [honest_start a b d, via_map, via_sample, mem_lawWith_map] at hu
    obtain ⟨x, hx, rfl⟩ := hu
    exact ⟨fun y => g (point y), ∅, .start m i τ _ a b d, fun y h => .inl (by rwa [(mem_lawWith_sample.1 hx).2] at h)⟩
  · obtain ⟨e, d⟩ := run_eval _ (noDraw_via n noDraw_source) hu hg
    rw [eval_via] at e
    refine ⟨_, _, by rw [e]; exact k _, fun y h => ((d y).1 h).imp_right fun a => ?_⟩
    obtain ⟨x, a, b⟩ := (mem_asked_via ..).1 a
    exact ⟨x, a, List.mem_singleton.1 b⟩

/-- Each entry of the table is a call of the environment or comes from a run. -/
def Traced (q k : ℕ) (u : G.State (Held G) × Tab (Point.Ans (G := G))) : Prop :=
  ∃ E : Finset (G.K × G.Label), #E + k ≤ q ∧
    ∀ y, u.2 y ≠ none → (∃ e ∈ E, y = (.inr e.1, e.2)) ∨ ∃ x, Source u.1 x ∧ y = point x

theorem traced_step (ok : G.Ok) {q : ℕ} (c u k) (le : (Sum.isRight c).toNat ≤ k) (i : Traced q k u) :
    ∀ r ∈ (low G c u).support, Traced q (k - (Sum.isRight c).toNat) r.2 := by
  obtain ⟨s, T⟩ := u
  obtain ⟨E, a, b⟩ := i
  intro r hr
  rcases c with c | e
  · obtain ⟨g, U, mv, d⟩ := low_move hr
    refine ⟨E, a, fun y hy => ?_⟩
    rcases d y hy with old | ⟨x, h, rfl⟩
    · exact (b y old).imp_right fun ⟨x, h, e⟩ => ⟨x, mv.keeps h, e⟩
    · exact .inr ⟨x, mv.source ok h, rfl⟩
  · obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain ⟨v, hv, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hu
    cases mem_lawWith_pure.1 hu
    refine ⟨insert e E, ?_, fun y hy => ?_⟩
    · have := card_insert_le e E
      simp only [Sum.isRight_inr, Bool.toNat_true] at le ⊢; omega
    · by_cases n : y = (.inr e.1, e.2)
      · exact .inl ⟨e, mem_insert_self .., n⟩
      · dsimp only at hy
        rw [(mem_ro _ hv).1, @update_of_ne _ _ (_) _ _ n] at hy
        exact (b y hy).imp_left fun ⟨x, h, k⟩ => ⟨x, mem_insert_of_mem h, k⟩

theorem clash_rare {q k : ℕ} {u : G.State (Held G) × Tab (Point.Ans (G := G))} (i : Traced q k u) (once : ¬ u.1.Twice) :
    mean (Marking.whole (G.Origin × Sym2 G.H) G.K) (fun κ => ind (Clash (V := fun y : G.K × G.Label => Label.Ans G y.2) (keyed κ) u.2)) ≤
      (2 * (q + Fintype.card G.Id * Fintype.card G.H) : ℕ) * (Fintype.card G.K : ℝ≥0∞)⁻¹ := by
  obtain ⟨E, b, g⟩ := i
  let ent (r : G.Live (Held G)) (l : G.H) : ((G.Origin × Sym2 G.H) ⊕ G.K) × G.Dg × Sym2 G.H :=
    (.inl ((r.links l).1, s(r.party, l)), G.hashName r.named, s(r.party, l))
  let D : Finset (((G.Origin × Sym2 G.H) ⊕ G.K) × G.Dg × Sym2 G.H) := E.image (fun e => (.inr e.1, e.2.1, e.2.2.1)) ∪
    univ.biUnion fun p : G.Id × G.H => ((liveOf (u.1 p.1)).map (ent · p.2)).toFinset
  let P (a : G.Dg × Sym2 G.H) (i : G.H) : Finset (G.Origin × Sym2 G.H) := univ.filter fun h =>
    ∃ m r l, liveOf (u.1 m) = some r ∧ r.party = i ∧ ent r l = (.inl h, a)
  let N (a : G.Dg × Sym2 G.H) := P a a.2.out.1 ∪ P a a.2.out.2
  have one (a i) : #(P a i) ≤ 1 := card_le_one.2 fun x hx y hy => by
    obtain ⟨m, r, l, a1, rfl, a3⟩ := (mem_filter.1 hx).2
    obtain ⟨m', r', l', b1, b2, b3⟩ := (mem_filter.1 hy).2
    obtain ⟨e₁, e₂⟩ := a
    simp only [ent, Prod.mk.injEq, Sum.inl.injEq] at a3 b3
    obtain rfl : m = m' := by_contra fun n =>
      once ⟨m, m', r.party, _, _, n, input_of_live a1, b2 ▸ input_of_live b1, a3.2.1.trans b3.2.1.symm⟩
    cases a1.symm.trans b1
    obtain rfl := Sym2.congr_right.1 (a3.2.2.trans b3.2.2.symm)
    exact a3.1.symm.trans b3.1
  have two (a) : #(N a) ≤ 2 := (card_union_le _ _).trans (add_le_add (one ..) (one ..))
  have size : #D ≤ q + Fintype.card G.Id * Fintype.card G.H := (card_union_le _ _).trans (add_le_add
    (card_image_le.trans (by omega)) (card_biUnion_le.trans ((sum_le_sum (g := fun _ => 1) fun p _ => by
      cases liveOf (u.1 p.1) <;> simp).trans (by simp))))
  have run (y h) (hy : u.2 y ≠ none) (e : y.1 = .inl h) : ∃ m r l, liveOf (u.1 m) = some r ∧ ent r l = (.inl h, y.2.1, y.2.2.1) := by
    rcases g y hy with ⟨x, -, rfl⟩ | ⟨_, ⟨m, r, l, w, a, -, rfl, -⟩, rfl⟩
    · cases e
    · refine ⟨m, r, l, a, Prod.ext ?_ rfl⟩
      simp only [point] at e
      split_ifs at e
      exact e
  have inN (y h) (hy : u.2 y ≠ none) (e : y.1 = .inl h) : h ∈ N (y.2.1, y.2.2.1) := by
    obtain ⟨m, r, l, a, d⟩ := run y h hy e
    have : h ∈ P (y.2.1, y.2.2.1) r.party := mem_filter.2 ⟨mem_univ _, m, r, l, a, rfl, d⟩
    have k : r.party ∈ s(y.2.2.1.out.1, y.2.2.1.out.2) := by
      rw [show s(y.2.2.1.out.1, y.2.2.1.out.2) = y.2.2.1 from Quot.out_eq _, ← show s(r.party, l) = y.2.2.1 from congrArg (·.2.2) d]
      simp
    rcases Sym2.mem_iff.1 k with c | c
    exacts [mem_union_left _ (c ▸ this), mem_union_right _ (c ▸ this)]
  have inD (y y' : Point G) (h) (hy : u.2 y ≠ none) (hy' : u.2 y' ≠ none) (e : y'.1 = .inl h) (l : y.2 = y'.2) :
      (y.1, y.2.1, y.2.2.1) ∈ D := by
    rcases g y hy with ⟨x, a, rfl⟩ | ⟨_, ⟨m, r, v, w, a, -, rfl, -⟩, rfl⟩
    · exact mem_union_left _ (mem_image.2 ⟨x, a, rfl⟩)
    · have q : Quiet s(r.party, v) := by
        rcases g y' hy' with ⟨x, -, rfl⟩ | ⟨x, -, rfl⟩
        · cases e
        · by_contra n
          have : x.2.2.1 = s(r.party, v) := (congrArg (·.2.1) l).symm
          simp only [point, this, n, if_false, reduceCtorEq] at e
      refine mem_union_right _ (mem_biUnion.2 ⟨(m, v), mem_univ _, ?_⟩)
      rw [a, Option.map_some, Option.mem_toFinset, Option.mem_def, Option.some.injEq]
      exact Prod.ext (if_pos q).symm rfl
  refine (mean_ind_mono _ (E' := fun κ => ∃ d ∈ D, ∃ h ∈ N d.2, d.1 ≠ .inl h ∧ Sum.elim κ id d.1 = κ h) ?_).trans ?_
  · rintro κ - ⟨x, x', hx, hx', ne, e⟩
    obtain ⟨e₁, e₂⟩ : Sum.elim κ id x.1 = Sum.elim κ id x'.1 ∧ x.2 = x'.2 := Prod.ext_iff.1 e
    have n : x.1 ≠ x'.1 := fun c => ne (Prod.ext c e₂)
    rcases c' : x'.1 with h' | k'
    · exact ⟨_, inD x x' h' hx hx' c' e₂, h', e₂ ▸ inN x' h' hx' c', c' ▸ n, by rw [e₁, c']; rfl⟩
    · rcases c : x.1 with h | k
      · exact ⟨_, inD x' x h hx' hx c e₂.symm, h, e₂ ▸ inN x h hx c, c ▸ n.symm, by rw [← e₁, c]; rfl⟩
      · rw [c, c'] at e₁ n; exact (n (congrArg _ e₁)).elim
  · refine (mean_ind_exists_le ..).trans ((sum_le_card_nsmul _ _ (2 * (Fintype.card G.K : ℝ≥0∞)⁻¹) fun y _ =>
      (mean_ind_exists_le ..).trans ((sum_le_card_nsmul _ _ _ fun y' _ => key_rare ..).trans ?_)).trans ?_)
    · rw [nsmul_eq_mul]; gcongr; exact_mod_cast two y.2
    · rw [nsmul_eq_mul, ← mul_assoc]; gcongr
      exact_mod_cast (by rw [mul_comm]; gcongr : #D * 2 ≤ 2 * (q + Fintype.card G.Id * Fintype.card G.H))

variable (z : Seeds W.κ G.H G.Slot) (t : G.Pairing G.Mark → G.K)

theorem upper_calls {A : Asker W α} {q : ℕ} (h : A.Calls Sum.isRight q) (s) : (A.serve (upper z t) s).Calls Sum.isRight q := by
  rw [← Nat.one_mul q]
  refine Prog.Calls.serve (fun c s => ?_) h s
  rcases c with c | y
  · simp only [upper]
    refine (calls_layer (o := Sum.isRight) (markBox z (fun y => pure (t y)) (fun y => pure (held t y)) _) (d := 0) (u := 0) (v := fun _ => 0) (fun _ => trivial) (fun _ _ => trivial) (fun _ => trivial)
      (fun _ => trivial) (fun _ => calls_ask (k := id) _ le_rfl) (fun _ => calls_ask (k := id) _ le_rfl) c s).mono ?_
    rcases c with (_ | _ | _ | _ | _ | _ | _) | _ <;> simp
  · exact calls_ask _ le_rfl

theorem clash_le (ok : G.Ok) (A : Asker W α) {q : ℕ} (hA : A.Calls Sum.isRight q) :
    mean (Marking.whole (G.Origin × Sym2 G.H) G.K) (fun κ =>
      mean (lawWith (ro (V := Point.Ans) fun y => unif y.Ans) (asks z t A) fun _ => none) fun r =>
        ind (Clash (V := fun y : G.K × G.Label => Label.Ans G y.2) (keyed κ) r.2 ∧ ¬ r.1.2.Twice)) ≤
      (2 * (q + Fintype.card G.Id * Fintype.card G.H) : ℕ) * (Fintype.card G.K : ℝ≥0∞)⁻¹ := by
  rw [mean_comm, asks, mean_lawWith_serve]
  refine mean_le _ fun r hr => ?_
  obtain ⟨k, i⟩ := lawWith_inv_calls (Inv := Traced q) (traced_step ok) (upper_calls z t hA _).law
    (s := (blank G _, fun _ => none)) ⟨∅, by simp, fun _ h => absurd rfl h⟩ r hr
  by_cases once : r.2.1.Twice
  · exact mean_le _ fun _ _ => (ind_neg fun c => c.2 once).trans_le zero_le
  · exact (mean_ind_mono _ fun _ _ c => c.1).trans (clash_rare i once)

instance : Fintype (G.K → G.Known) := inferInstance
instance : Fintype (G.K × G.Label) := inferInstance

/-- For drawn links and a drawn hash. -/
theorem hop_at (ok : G.Ok) (A : Asker W Prop) {q : ℕ} (hA : A.Calls Sum.isRight q) :
    mean (Marking.whole (G.Origin × Sym2 G.H) G.K) (fun κ => mean (unif (G.K → G.Known)) fun F =>
      chance z t (byTable fun y => F (κ y.1) y.2) (linkOf (W.under F) t) (given A F)) ≤
    mean (unif (G.K → G.Known)) (fun F => mean (tables (Keyed.Ans (G := G) (O := G.Origin))) fun r =>
      chance z t (byTable r) (linkOf (W.under F) t) (given A F)) +
      (2 * (q + Fintype.card G.Id * Fintype.card G.H) : ℕ) * (Fintype.card G.K : ℝ≥0∞)⁻¹ := by
  have a (κ : G.Origin × Sym2 G.H → G.K) : mean (unif (G.K → G.Known)) (fun F =>
      chance z t (byTable fun y => F (κ y.1) y.2) (linkOf (W.under F) t) (given A F)) =
      mean (lawWith (ro (V := fun y : G.K × G.Label => Label.Ans G y.2) fun y => unif _)
        ((asks z t A).via fun y => call (keyed κ y)) fun _ => none) fun r => ind (r.1.1.1 ∨ r.1.2.Twice) := by
    rw [ro_tables _ fun r : (Prop × G.Kept G.Mark) × G.State (Held G) => ind (r.1.1 ∨ r.2.Twice), tables_curry]
    refine mean_congr _ fun F _ => ?_
    rw [← asks_eq z t ok]
    refine congrArg (mean · _) (Eq.trans (congrArg (fixed · _) (funext fun y => ?_))
      (fixed_via (V := fun y : G.K × G.Label => Label.Ans G y.2) (R := Point.Ans) (fun y => F y.1 y.2)
        (k := fun y => call (R := fun y : G.K × G.Label => Label.Ans G y.2) (keyed κ y)) (fun _ _ => trivial) (asks z t A)).symm)
    rcases y with ⟨_ | _, _⟩ <;> rfl
  have b : mean (lawWith (ro (V := Point.Ans) fun y => unif y.Ans) (asks z t A) fun _ => none) (fun r => ind (r.1.1.1 ∨ r.1.2.Twice)) =
      mean (unif (G.K → G.Known)) fun F => mean (tables (Keyed.Ans (G := G) (O := G.Origin))) fun r =>
        chance z t (byTable r) (linkOf (W.under F) t) (given A F) := by
    rw [ro_tables _ fun r : (Prop × G.Kept G.Mark) × G.State (Held G) => ind (r.1.1 ∨ r.2.Twice),
      tables_split both (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl]
    simp only [asks_eq z t ok]
  simp only [a]
  refine (mean_mono _ fun κ _ => (through_le (V := fun y : G.K × G.Label => Label.Ans G y.2) (keyed κ) (fun y => unif _) (asks z t A)
    (fun r => r.1.1 ∨ r.2.Twice) (image_none _)).trans (mean_mono _ (g' := fun r : ((Prop × G.Kept G.Mark) × G.State (Held G)) × Tab Point.Ans =>
      ind (r.1.1.1 ∨ r.1.2.Twice) +
      ind (Clash (V := fun y : G.K × G.Label => Label.Ans G y.2) (keyed κ) r.2 ∧ ¬ r.1.2.Twice)) fun r _ =>
      (ind_mono (by tauto)).trans (ind_or_le _ _))).trans ?_
  refine (mean_congr _ fun κ _ => mean_add _ _ _).trans_le ((mean_add _ _ _).trans_le ?_)
  exact add_le_add ((mean_const _ _).trans b).le (clash_le z t ok A hA)

/-- **The hop from keys to a random function, in the mean over the oracle.** -/
theorem hop (ok : G.Ok) (A : Asker W Prop) {q : ℕ} (hA : A.Calls Sum.isRight q) :
    mean (unif (G.K → G.Known)) (fun F => (underKeys F).law (Setting.game (fun r => r.1 ∨ r.2.Twice) (inner (A.at F))) True) ≤
    mean (unif (G.K → G.Known)) (fun F =>
      mean (lawWith top (inner (A.at F)) (blank G _, fun _ => none)) fun r => ind (r.1 ∨ r.2.1.Twice)) +
      (2 * (q + Fintype.card G.Id * Fintype.card G.H) : ℕ) * (Fintype.card G.K : ℝ≥0∞)⁻¹ := by
  simp only [keyed_at, top_at]
  have swap {β γ : Type} (p : PMF β) (p' : PMF γ) (φ : β → γ → Seeds W.κ G.H G.Slot → (G.Pairing G.Mark → G.K) → ℝ≥0∞) :
      (mean p fun a => mean p' fun b => mean (seeds W.κ Slot.host) fun z => mean (Marking.whole (G.Pairing G.Mark) G.K) fun t => φ a b z t) =
      mean (seeds W.κ Slot.host) fun z => mean (Marking.whole (G.Pairing G.Mark) G.K) fun t => mean p fun a => mean p' fun b => φ a b z t := by
    simp only [mean_comm p' (seeds _ _), mean_comm p' (Marking.whole _ _)]
    simp only [mean_comm p (seeds _ _), mean_comm p (Marking.whole (G.Pairing G.Mark) _)]
  rw [mean_comm, swap, swap, ← mean_add_const]
  refine mean_mono _ fun z _ => ?_
  rw [← mean_add_const]
  exact mean_mono _ fun t _ => hop_at z t ok A hA

theorem overF_toReal {x : (G.K → G.Known) → ℝ≥0∞} (h : ∀ F, x F ≠ ⊤) :
    G.overF (fun F => (x F).toReal) = (mean (unif (G.K → G.Known)) x).toReal := by
  rw [mean_unif, ENNReal.toReal_div, ENNReal.toReal_sum fun F _ => h F, ENNReal.toReal_natCast]
  unfold overF; congr!
theorem overF_mono {f g : (G.K → G.Known) → ℝ} (h : ∀ F, f F ≤ g F) : G.overF f ≤ G.overF g :=
  div_le_div_of_nonneg_right (sum_le_sum fun F _ => h F) (Nat.cast_nonneg _)
theorem overF_add (f g : (G.K → G.Known) → ℝ) : G.overF (fun F => f F + g F) = G.overF f + G.overF g := by
  simp only [overF, sum_add_distrib, add_div]
theorem overF_const (c : ℝ) : G.overF (fun _ => c) = c := by
  rw [overF, sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero)

end SeedEngine.Setup.Proof.Asking

namespace SeedEngine.Setup.Proof
open Finset Classical Common Setting Asking
open GyreHelped.Links.Kem (opener)
open scoped ENNReal

theorem fromKemOracle : FromKemOracle := fun G ok W A q q' hq hq' => by
  let U (F : G.K → G.Known) := (underKeys F).law (Setting.game (fun r => r.1 ∨ r.2.Twice) (inner (A.at F))) True
  let T (F : G.K → G.Known) := mean (lawWith top (inner (A.at F)) (blank G _, fun _ => none)) fun r => ind (r.1 ∨ r.2.1.Twice)
  let C (F : G.K → G.Known) := ∑ x, W.κ.kem.cca Env.closed (opener Slot.host (client (W := W.under F) (A.at F)) x)
  have a (F) : wired (A.at F) ≤ C F + (U F).toReal + (Fintype.card G.Slot * W.κ.failure +
      2 * (q + (Fintype.card G.Id * Fintype.card G.H : ℕ)) / 2 ^ 256) := by
    have a := GyreHelped.Links.Kem.provides W.κ G.H G.Slot Slot.host (client (W := W.under F) (A.at F))
    have b := marks ok (W.under F) (A.at F) q (at_calls hq F)
    rw [ahead]
    simp only [C, U, Env.Pr] at b ⊢
    linarith
  have b (F) : C F + (T F).toReal ≤ (wiredIdeal (W.under F)).Pr (A.at F) + C F + bound (inner (A.at F)) := by
    have d := strong_all G ok _ Prop (inner (A.at F)) id
    have e : (wiredIdeal (W.under F)).Pr (A.at F) = (mean ((G.ideal G.Origin).law (inner (A.at F))) fun a => ind (id a)).toReal := by
      rw [Env.Pr, through Prop (A.at F), ← mean_ind_true]; rfl
    rw [e]
    dsimp only [id] at d ⊢
    linarith
  have c : G.overF (fun F => (U F).toReal) ≤ G.overF (fun F => (T F).toReal) +
      2 * (q' + (Fintype.card G.Id * Fintype.card G.H : ℕ)) / Fintype.card G.K := by
    rw [overF_toReal fun _ => PMF.apply_ne_top _ _, overF_toReal fun _ => mean_ind_ne_top _ _]
    refine (toReal_le_add (mean_ne_top _ fun _ => mean_ind_le_one _ _)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp)) (hop ok A hq')).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_mul_inv]
    push_cast; rfl
  have a' := overF_mono a
  have b' := overF_mono b
  rw [overF_add, overF_add, overF_const] at a'
  rw [overF_add] at b'
  dsimp only
  linarith

end SeedEngine.Setup.Proof
