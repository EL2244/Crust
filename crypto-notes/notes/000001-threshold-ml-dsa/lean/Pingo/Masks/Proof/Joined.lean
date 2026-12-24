import Pingo.Masks.Statement.Joined
import Pingo.Masks.Proof.Moment
import Pingo.Masks.Proof.Ahead
import Pingo.Bound.Proof.Sums
/-! # From the table to the hop -/
noncomputable section
namespace Pingo.Masks.Proof
open Common Finset Function Classical
open scoped ENNReal
variable {Q X α σ : Type} {R : Q → Type}

theorem square_nonneg (e : Entry) : 0 ≤ e.square := by unfold Entry.square; split_ifs <;> positivity

/-- The sum of `F` over a collection of entries. -/
def along {M : Type} [AddCommMonoid M] (F : Entry → M) : Multiset Entry →+ M :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom F)
theorem along_one {M : Type} [AddCommMonoid M] (F : Entry → M) (e : Entry) : along F {e} = F e := by simp [along]
theorem along_mono {M : Type} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M] {F : Entry → M} (F0 : ∀ e, 0 ≤ F e)
    {u v : Multiset Entry} (h : u ≤ v) : along F u ≤ along F v := by
  obtain ⟨w, rfl⟩ := Multiset.le_iff_exists_add.1 h
  rw [map_add]
  exact le_add_of_nonneg_right (Multiset.sum_nonneg (Multiset.forall_mem_map_iff.2 fun e _ => F0 e))

theorem priced : Priced := by
  refine fun ρ u => ⟨fun ⟨two, n, known, s, h1, h2, h3⟩ => ?_, fun ⟨two, n, κ, h1, h2, h3⟩ => ?_⟩
  · have k := (Bound.Proof.sums.2.2.2 ρ n two).1 known s h1 h2
    exact ⟨(along_mono (fun _ => Nat.zero_le _) h3).trans (by simpa only [map_sum, along_one] using k.2),
      (along_mono square_nonneg h3).trans (by simpa only [map_sum, along_one] using k.1)⟩
  · have k := (Bound.Proof.sums.2.2.2 ρ n two).2 κ h1 h2
    exact ⟨(along_mono (fun _ => Nat.zero_le _) h3).trans (by simpa only [map_sum, along_one] using k.2.1),
      (along_mono square_nonneg h3).trans (by simpa only [map_sum, along_one] using k.1)⟩

/-! ## Ledgers -/

variable {h : (x : Q) → σ → PMF (R x × σ)} {ok : List X → Prop} {entry : X → Entry}

theorem logs_leaf (p : Masking Q R X α) : ∀ s l, Logs h ok p s l → ∃ l', ok (l' ++ l) := by
  induction p with
  | ret a => exact fun s l m => ⟨[], m⟩
  | draw d k ih => exact fun s l m => d.support_nonempty.elim fun b hb => ih b s l (m b hb)
  | ask x k ih =>
    intro s l m
    rcases x with x | c
    · exact (h x s).support_nonempty.elim fun r hr => ih r.1 r.2 l (m r hr)
    · obtain ⟨l', hl⟩ := ih (0 : ℤ) s _ (m 0)
      exact ⟨l' ++ [c], by simpa using hl⟩

theorem keeps_of_logs {N : ℕ} {t : ℝ} (hok : ∀ l, ok l → (∀ c ∈ l, |(entry c).D| ≤ 2 ^ ((entry c).m + 4)) ∧
    (l.map fun c => (entry c).pieces).sum ≤ N ∧ (l.map fun c => (entry c).square).sum ≤ t) (p : Masking Q R X α) :
    ∀ s l, Logs h ok p s l →
      Keeps entry h p s (N - (l.map fun c => (entry c).pieces).sum) (t - (l.map fun c => (entry c).square).sum) := by
  induction p with
  | ret a => exact fun s l m => sub_nonneg.2 (hok l m).2.2
  | draw d k ih => exact fun s l m b hb => ih b s l (m b hb)
  | ask x k ih =>
    intro s l m
    rcases x with x | c
    · exact fun r hr => ih r.1 r.2 l (m r hr)
    · obtain ⟨l', hl⟩ := logs_leaf _ s _ (m 0)
      obtain ⟨h1, h2, -⟩ := hok _ hl
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h2
      refine ⟨h1 c (by simp), by omega, fun v => ?_⟩
      simpa only [List.map_cons, List.sum_cons, Nat.sub_sub, sub_sub, add_comm] using ih v s _ (m v)

theorem logs_mono {ok' : List X → Prop} (hok : ∀ l, ok l → ok' l) (p : Masking Q R X α) :
    ∀ s l, Logs h ok p s l → Logs h ok' p s l := by
  induction p with
  | ret a => exact fun s l m => hok l m
  | draw d k ih => exact fun s l m b hb => ih b s l (m b hb)
  | ask x k ih =>
    intro s l m
    rcases x with x | c
    · exact fun r hr => ih r.1 r.2 l (m r hr)
    · exact fun v => ih v s _ (m v)

theorem sum_groups {M : Type} [Semiring M] [PartialOrder M] [IsOrderedRing M] (F : Entry → M) {B : List (Multiset Entry)}
    {n : ℕ} {x : M} (x0 : 0 ≤ x) (hn : B.length ≤ n) (hx : ∀ u ∈ B, along F u ≤ x) : along F B.sum ≤ n * x := by
  rw [map_list_sum]
  refine (List.sum_le_card_nsmul _ x (List.forall_mem_map.2 hx)).trans ?_
  rw [List.length_map, nsmul_eq_mul]; gcongr

theorem along_list {M : Type} [AddCommMonoid M] (F : Entry → M) (l : List X) :
    (l.map fun c => F (entry c)).sum = along F (l.map entry : List Entry) := by
  simp [along, Function.comp_def]

theorem counted : Counted := by
  intro Q R X σ α entry h p s Qs Qp n n' x x' x0 x0' m
  refine keeps_of_logs (fun l ⟨h1, B, B', h2, h3, h4, h5, h6⟩ => ⟨h1, ?_, ?_⟩) p s [] m |> fun k => by simpa using k
  all_goals rw [along_list, h2, map_add]
  · exact add_le_add (sum_groups _ n.zero_le h3 fun u hu => (h5 u hu).1) (sum_groups _ n'.zero_le h4 fun u hu => (h6 u hu).1)
  · exact add_le_add (sum_groups _ x0 h3 fun u hu => (h5 u hu).2) (sum_groups _ x0' h4 fun u hu => (h6 u hu).2)

/-! ## One call for each kept piece -/

/-- A size and a shift in range. -/
abbrev Single := {e : ℕ × ℤ // |e.2| ≤ 2 ^ (e.1 + 4)}

theorem half_le {D b : ℤ} (h : |D| ≤ b) : |D / 2| ≤ b ∧ |D - D / 2| ≤ b := by
  rw [abs_le] at h; exact ⟨abs_le.2 (by omega), abs_le.2 (by omega)⟩

/-- The program with the host inside, and with one call for each kept piece. -/
def fold (entry : X → Entry) (h : (x : Q) → σ → PMF (R x × σ)) : Masking Q R X α → σ → Prog Single (fun _ => ℤ) α
  | .ret a, _ => .ret a
  | .draw d k, s => .draw d fun b => fold entry h (k b) s
  | .ask (.inl x) k, s => .draw (h x s) fun r => fold entry h (k r.1) r.2
  | .ask (.inr c) k, s => if hc : |(entry c).D| ≤ 2 ^ ((entry c).m + 4) then
      if (entry c).two then .ask ⟨((entry c).m, (entry c).D / 2), (half_le hc).1⟩ fun v =>
        .ask ⟨((entry c).m, (entry c).D - (entry c).D / 2), (half_le hc).2⟩ fun v' => fold entry h (k (v + v')) s
      else .ask ⟨((entry c).m, (entry c).D), hc⟩ fun v => fold entry h (k v) s
    else fold entry h (k (0 : ℤ)) s

/-- The host for single pieces. -/
def single (law : ℕ → ℤ → PMF ℤ) (x : Single) (s : Unit) : PMF (ℤ × Unit) := (·, s) <$> law x.1.1 x.1.2

theorem fold_law {law : ℕ → ℤ → PMF ℤ} {law' : Entry → PMF ℤ} (both : ∀ e : Entry, law' e =
    if e.two then conv (law e.m (e.D / 2)) (law e.m (e.D - e.D / 2)) else law e.m e.D) (φ : α → ℝ≥0∞) (p : Masking Q R X α) :
    ∀ s N t, Keeps entry h p s N t → mean (lawWith (single law) (fold entry h p s) ()) (fun a => φ a.1) =
      mean (lawWith (host h fun c => law' (entry c)) p s) fun a => φ a.1 := by
  induction p with
  | ret a => intros; simp only [fold, lawWith_ret, mean_pure]
  | draw d k ih =>
    intro s N t m
    simp only [fold, lawWith_draw, mean_bind]
    exact mean_congr _ fun b hb => ih b s N t (m b hb)
  | ask x k ih =>
    intro s N t m
    rcases x with x | c
    · simp only [fold, lawWith_draw, lawWith_ask, mean_bind, host]
      exact mean_congr _ fun r hr => ih r.1 r.2 N t (m r hr)
    · obtain ⟨m1, -, m3⟩ := m
      have ih' (v : ℤ) := ih v s _ _ (m3 v)
      rw [fold, dif_pos m1, lawWith_ask, host, both]
      split_ifs
      · simp only [lawWith_ask, mean_bind, single, mean_map', conv, mean_bind', mean_pure', ih']
      · simp only [lawWith_ask, mean_bind, single, mean_map', ih']

theorem fold_calls (p : Masking Q R X α) : ∀ s N t, Keeps entry h p s N t → Law.Calls (fun _ => true) (fold entry h p s) N := by
  induction p with
  | ret a => intros; trivial
  | draw d k ih => exact fun s N t m b hb => ih b s N t (m b hb)
  | ask x k ih =>
    intro s N t m
    rcases x with x | c
    · exact fun r hr => ih r.1 r.2 N t (m r hr)
    · obtain ⟨m1, m2, m3⟩ := m
      have ih' (v : ℤ) := ih v s _ _ (m3 v)
      rw [fold, dif_pos m1]
      unfold Entry.pieces at m2 ih'
      split_ifs at m2 ih' ⊢
      · exact ⟨le_trans one_le_two m2, fun v => ⟨by show 1 ≤ N - 1; omega, fun v' => ih' _⟩⟩
      · exact ⟨m2, ih'⟩

theorem fold_spends {g : Single → Unit → PMF (ℤ × Unit)} (p : Masking Q R X α) : ∀ s N t t', Keeps entry h p s N t → t ≤ t' →
    Bound.Spends (R := fun _ => ℤ) g (fun x _ => (x.1.2 : ℝ) ^ 2 / 4 ^ (x.1.1 + 43)) (fold entry h p s) () t' := by
  induction p with
  | ret a => exact fun s N t t' m l => le_trans m l
  | draw d k ih => exact fun s N t t' m l b hb => ih b s N t t' (m b hb) l
  | ask x k ih =>
    intro s N t t' m l
    rcases x with x | c
    · exact fun r hr => ih r.1 r.2 N t t' (m r hr) l
    · obtain ⟨m1, -, m3⟩ := m
      have ih' (v : ℤ) (t') := ih v s _ _ t' (m3 v)
      rw [fold, dif_pos m1]
      unfold Entry.square at ih'
      split_ifs at ih' ⊢
      · refine fun v _ v' _ => ih' _ _ ?_
        have e : 2 * ((((entry c).D / 2 : ℤ) : ℝ) ^ 2 + (((entry c).D - (entry c).D / 2 : ℤ) : ℝ) ^ 2) ≤ (entry c).D ^ 2 + 1 := by
          exact_mod_cast (split.1 _).2
        have : ((((entry c).D / 2 : ℤ) : ℝ) ^ 2 + (((entry c).D - (entry c).D / 2 : ℤ) : ℝ) ^ 2) / 4 ^ ((entry c).m + 43) ≤
            ((entry c).D ^ 2 + 1) / 2 / 4 ^ ((entry c).m + 43) := by gcongr; linarith
        rw [add_div] at this
        linarith
      · exact fun v _ => ih' _ _ (by linarith)

theorem hop_of {Ω : Type} (μ : PMF Ω) (entry : X → Entry) (E : Env Q R) (p : Ω → Masking Q R X Prop) {N : ℕ} {t : Bound.Terms}
    (a2 : 2 ≤ t.α₁) (a12 : t.α₁ ≤ 2 ^ 12) (hJ : J ≤ t.J) (hN : (N : ℝ) ≤ 2 ^ (77.6 : ℝ))
    (m : ∀ ω, ∀ s ∈ E.start.support, Keeps entry E.answer (p ω) s N (t.Qs * t.sBlock + t.Qp * t.sPool)) :
    Bound.Masked t (μ.bind fun ω => (masked E fun c => (entry c).real).law (p ω))
      (μ.bind fun ω => (masked E fun c => (entry c).ideal).law (p ω)) := by
  let w : Bound.Swap := ⟨Single, fun _ => ℤ, Unit, .draw μ fun ω => .draw E.start fun s => fold entry E.answer (p ω) s,
    single fun m D => shift D (piece (m + 43)), single fun m _ => bar (m + 43), ()⟩
  have e1 : w.first = μ.bind fun ω => (masked E fun c => (entry c).real).law (p ω) := ext_mean fun φ => by
    simp only [w, Bound.Swap.first, mean_map, lawWith_draw, mean_bind, Env.law, masked]
    refine congrArg _ (funext fun ω => mean_congr _ fun s hs => fold_law (law' := Entry.real)
      (law := fun m D => shift D (piece (m + 43))) (fun e => ?_) φ _ s _ _ (m ω s hs))
    rw [← shift_conv, add_sub_cancel, Entry.real, apply_ite (shift e.D)]
  have e2 : w.second = μ.bind fun ω => (masked E fun c => (entry c).ideal).law (p ω) := ext_mean fun φ => by
    simp only [w, Bound.Swap.second, mean_map, lawWith_draw, mean_bind, Env.law, masked]
    exact congrArg _ (funext fun ω => mean_congr _ fun s hs => fold_law (law' := Entry.ideal)
      (law := fun m _ => bar (m + 43)) (fun _ => rfl) φ _ s _ _ (m ω s hs))
  refine ⟨w, fun x _ => (x.1.2 : ℝ) ^ 2 / 4 ^ (x.1.1 + 43), N, ⟨by rw [e1], by rw [e2]⟩, hN,
    fun ω _ s hs => fold_calls _ s _ _ (m ω s hs), fun ω _ s hs => fold_spends _ s _ _ _ (m ω s hs) le_rfl, fun x s => ?_⟩
  refine (renyi_map (by linarith) _ _ _).trans ((moment _ _ _ (by omega) (near_of_le x.2) a2 a12).trans ?_)
  rw [mul_div_assoc]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (add_le_add le_rfl (by gcongr)))

theorem hop : Hop := fun _ _ _ entry E p _ _ a2 a12 hJ hN m => by
  simpa only [PMF.pure_bind] using hop_of (.pure ()) entry E (fun _ => p) a2 a12 hJ hN fun _ => m

theorem hopFromStreams : HopFromStreams := by
  intro Q R G X _ L P E p N t a2 a12 hJ hN m
  rw [ahead Q R G X _ L P E p fun st s hs => (m st s hs).1]
  exact hop_of _ P.entry (P.plain E) (fun st => p (P.blank st)) a2 a12 hJ hN fun st s hs => (m _ s hs).2

theorem pieces_cap : ∀ ρ ∈ Coin.rows, 2 * (2 ^ 64 * ρ.active * 311 + 2 ^ 62 * ρ.T * Bound.turns ρ * 128) ≤ 5831 * 2 ^ 65 := by
  decide +kernel

theorem onRow : OnRow := by
  intro ρ hρ t Q R G X _ L P E p ht hb hp a2 a12 m
  have c : Bound.pieces ρ t.Qs t.Qp ≤ 5831 * 2 ^ 65 := by
    have := ht.caps.Qs; have := ht.caps.Qp
    refine le_trans ?_ (pieces_cap ρ hρ)
    rw [Bound.pieces, Bound.Proof.sums.2.1]; gcongr
  refine hopFromStreams Q R G X L P E p (Bound.pieces ρ t.Qs t.Qp) t a2 a12 ht.J.ge
    (((Nat.cast_le (α := ℝ)).2 c).trans (le_trans (by norm_num) Bound.Proof.low_77_6)) fun st s hs => ⟨(m st s hs).1, ?_⟩
  have k := counted _ _ _ _ _ P.entry (P.plain E).answer (p st) s t.Qs t.Qp _ _ _ _ (hb ▸ ht.sBlock.1) (hp ▸ ht.sPool.1)
    (logs_mono (fun l ⟨h1, B, B', h2, h3, h4, h5, h6⟩ => ⟨h1, B, B', h2, h3, h4, fun u hu => (priced _ u).1 (h5 u hu),
      fun u hu => (priced _ u).2 (h6 u hu)⟩) _ s _ (m st s hs).2)
  rw [hb, hp]
  convert k using 1
  simp only [Bound.pieces]; ring

end Pingo.Masks.Proof
