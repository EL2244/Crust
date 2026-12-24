import Graupel.Moves.Proof.RareCoinShift
import Graupel.Moves.Proof.RareLook
/-! # A guess at the secret hk on the input of a new coin key is rare -/
noncomputable section
namespace Graupel.Reshare.Moves.Rare
open Classical Finset Common Common.Hop
open Function hiding eval
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {CT : Type}
namespace Hk
section
variable {l t : List (Mark L CT)} {e : Mark L CT} {s s' : Seat L} {k k' y : Key} {a b : Digest}
/-- The machine s was the first to keep a share on the input (a, b). -/
def Owner (l : List (Mark L CT)) (s : Seat L) (k : Key) (a b : Digest) : Prop :=
  ∃ t, .kept s k a b :: t <:+ l ∧ ∀ s' k', .kept s' k' a b ∉ t
/-- Its secret was read on this input while it was honest and no call was odd. -/
def Hit (s : Seat L) (l : List (Mark L CT)) : Prop :=
  ∃ t, t <:+ l ∧ .fell s ∉ t ∧ .odd ∉ t ∧ ∃ k a b, .event (.asked k (.coinKey a b)) ∈ t ∧ Owner t s k a b
/-- The key y was read on such an input of s. -/
def Bet (s : Seat L) (y : Key) (n : List (Event L CT)) (l : List (Mark L CT)) : Prop :=
  ∃ k a b, .asked y (.coinKey a b) ∈ n ∧ Owner l s k a b
theorem Owner.mono (o : Owner t s k a b) (i : t <:+ l) : Owner l s k a b := let ⟨u, j, z⟩ := o; ⟨u, j.trans i, z⟩
theorem Owner.unique (o : Owner l s k a b) (o' : Owner l s' k' a b) : s = s' := by
  obtain ⟨t, i, z⟩ := o; obtain ⟨t', i', z'⟩ := o'
  rcases List.suffix_or_suffix_of_suffix i i' with j | j <;> rcases List.suffix_cons_iff.1 j with j | j
  · cases j; rfl
  · exact absurd (j.subset List.mem_cons_self) (z' _ _)
  · cases j; rfl
  · exact absurd (j.subset List.mem_cons_self) (z _ _)
theorem Bet.mono {n} (o : Bet s y (events l) l) : Bet s y (events (n ++ l)) (n ++ l) :=
  let ⟨k, a, b, m, z⟩ := o; ⟨k, a, b, mem_events.2 (List.mem_append_right _ (mem_events.1 m)), z.mono (List.suffix_append ..)⟩
theorem Hit.used {h x u} (o : Hit s (.event (.used h k x u) :: l)) : Hit s l := by
  obtain ⟨t, i, p, p', k', a, b, m, t', j, z⟩ := o
  rcases List.suffix_cons_iff.1 i with rfl | i
  · exact ⟨l, List.suffix_refl _, fun w => p (List.mem_cons_of_mem _ w), fun w => p' (List.mem_cons_of_mem _ w), k', a, b, by simpa using m,
      t', (List.suffix_cons_iff.1 j).resolve_left nofun, z⟩
  · exact ⟨t, i, p, p', k', a, b, m, t', j, z⟩
theorem Hit.before (o : Hit s l) (i : e :: t <:+ l) (z : e = .odd ∨ e = .fell s) : Hit s t := by
  obtain ⟨u, j, p, p', w⟩ := o
  have n : e ∉ u := by rcases z with rfl | rfl <;> assumption
  rcases List.suffix_or_suffix_of_suffix i j with i | i
  · exact absurd (i.subset List.mem_cons_self) n
  · exact ⟨u, (List.suffix_cons_iff.1 i).resolve_left fun w => n (w ▸ List.mem_cons_self), p, p', w⟩
/-- The first guess of this class is such a read. -/
theorem hit_of (p : ∀ e t, e :: t <:+ l → Past t e) (f : Leads l CoinGuess) : ∃ s, Hit s l := by
  obtain ⟨e, t, i, ⟨c, u⟩, calm⟩ := f
  have no (e' t') (j : e' :: t' <:+ e :: t) : ¬ Clash t' e' := by
    rcases List.suffix_cons_iff.1 j with j | j
    · cases j; exact c
    · exact fun z => (calm.suffix j).head (.inr z)
  have fin {s k a b} (m : .kept s k a b ∈ e :: t) (m' : .event (.asked k (.coinKey a b)) ∈ e :: t) (w : .fell s ∉ e :: t) : ∃ s, Hit s l := by
    obtain ⟨q, t', z⟩ := List.append_of_mem m
    refine ⟨s, _, i, w, fun o => ?_, k, a, b, m', t', ⟨q, z.symm⟩, fun s' k' o => no _ t' ⟨q, z.symm⟩ (.inr ⟨.hk s, k, _, .inl ⟨rfl, rfl, rfl⟩, ?_⟩)⟩
    · obtain ⟨q, t', z⟩ := List.append_of_mem o; exact no _ t' ⟨q, z.symm⟩ (.inl rfl)
    · by_cases j : s' = s
      · subst j; iterate 5 right
        exact .inl ⟨s', a, b, k', a, b, rfl, o⟩
      · exact .inl ⟨id, .hk s', fun z => j (by cases z; rfl), k', _, rfl, _, o, .inl ⟨rfl, rfl, rfl⟩⟩
  rcases u with ⟨k, x, h, x', o, rfl, z, w, e', m, u⟩ | ⟨h, k, x, x', o, u, z, m⟩
  · cases x' <;> try exact o.elim
    obtain rfl := Single.eq (by trivial) z.symm
    obtain ⟨q, t', j⟩ := List.append_of_mem m
    obtain ⟨s, rfl⟩ := ((p e' t' (List.IsSuffix.trans ⟨q, j.symm⟩ ((List.suffix_cons ..).trans i))).shape _ _ _ (.inl u)).2 trivial
    exact fin (List.mem_cons_of_mem _ (calm.kept ⟨e', m, u⟩)) List.mem_cons_self (by simpa [Label.ends] using w.1)
  · cases x <;> try exact o.elim
    obtain rfl := Single.eq (by trivial) z
    obtain ⟨s, rfl⟩ := ((p e t i).shape _ _ _ (.inl u)).2 trivial
    have w := ((p e t i).shut _ _ _ u).1
    unfold Mark.Claims at u
    split at u
    · obtain ⟨rfl, rfl, rfl⟩ := u
      refine fin (s := s) (List.mem_cons_of_mem _ (not_not.1 fun n => c (.inr ⟨_, _, _, .inl ⟨rfl, rfl, rfl⟩, ?_⟩))) (List.mem_cons_of_mem _ m)
        (by simpa [Label.ends] using w)
      iterate 6 right
      exact .inl ⟨s, _, _, rfl, n⟩
    · obtain ⟨⟨⟩, rfl, ⟨⟩⟩ := u; exact fin List.mem_cons_self (List.mem_cons_of_mem _ m) (by simpa [Label.ends] using w)
    · exact u.elim
theorem tsum_ind_le {X : Type} {P : X → Prop} (h : ∀ x x', P x → P x' → x = x') : ∑' x, ind (P x) ≤ 1 := by
  by_cases o : ∃ x, P x
  · obtain ⟨x, o⟩ := o
    rw [tsum_eq_single x fun x' n => ind_neg fun z => n (h _ _ z o)]; exact ind_le_one _
  · simp [ind_neg fun z => o ⟨_, z⟩]
/-- Each read of the public table is a bet on one machine at most. -/
theorem weight {X : Type} (i : Seat L → X) (n : List (Event L kem.CT)) (l : List (Mark L kem.CT)) :
    ∑' x, mean (unif Key) (fun y => ind (∃ s, x = i s ∧ Bet s y n l)) ≤ n.countP isAsked * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  induction n with
  | nil => simp [Bet]
  | cons e n ih =>
    have one : ∑' x, mean (unif Key) (fun y => ind (∃ s, x = i s ∧ Bet s y [e] l)) ≤ (if isAsked e then 1 else 0 : ℕ) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
      by_cases o : ∃ k a b, e = .asked k (.coinKey a b)
      · obtain ⟨k, a, b, rfl⟩ := o
        refine (ENNReal.tsum_le_tsum (g := fun x => ind (∃ s, x = i s ∧ ∃ k, Owner l s k a b) * (2 ^ 256 : ℝ≥0∞)⁻¹) fun x => ?_).trans ?_
        · have : mean (unif Key) (fun y => ind (y = k)) = (2 ^ 256 : ℝ≥0∞)⁻¹ := by
            rw [mean_ind_eq, unif_apply, show Fintype.card Key = 256 ^ 32 by simp [Key, ByteString]]; norm_num
          rw [← this, ← mean_mul]
          refine mean_mono _ fun y _ => (ind_mono ?_).trans (ind_and ..).le
          rintro ⟨s, z, k', a', b', m, w⟩
          cases List.mem_singleton.1 m; exact ⟨⟨s, z, k', w⟩, rfl⟩
        · rw [ENNReal.tsum_mul_right]
          refine mul_le_mul_left ((tsum_ind_le ?_).trans (by simp [isAsked])) _
          rintro _ _ ⟨s, rfl, _, w⟩ ⟨s', rfl, _, w'⟩; rw [w.unique w']
      · have no (x y) : ¬ ∃ s, x = i s ∧ Bet s y [e] l := fun ⟨_, _, _, a, b, m, _⟩ => o ⟨y, a, b, (List.mem_singleton.1 m).symm⟩
        simp only [ind_neg (no _ _), mean_const, tsum_zero, zero_le]
    rw [List.countP_cons, Nat.cast_add, add_mul]
    refine le_trans ?_ (add_le_add ih one)
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun x => ((mean_mono _ fun y _ => (ind_mono ?_).trans (ind_or_le ..)).trans (mean_add ..).le)
    rintro ⟨s, z, k, a, b, m, w⟩
    exact (List.mem_cons.1 m).symm.imp (⟨s, z, k, a, b, ·, w⟩) (⟨s, z, k, a, b, List.mem_singleton.2 ·, w⟩)
end
variable {F : Prims E L kem.CT} {g : Table L kem} {κ : Pairs L kem} {Q : ℕ} {ρ : Room L} {σ : St L kem} {s : Seat L} {y y' : Key}
theorem turn_hk (a : Sane κ Q ρ σ) (x) : ((turn F g .own x σ.1).2.ring s).hk = (σ.1.ring s).hk := by
  rcases x with ⟨b, ek, c⟩ | _ | _ | _ | _ <;> try rfl
  · have : (turn F g .own (.key b ek c) σ.1).2.ring = update σ.1.ring b (ringed F g .own σ.1 b ek c) := by
      cases c <;> try rfl
      simp only [turn, Vault.after]; split <;> rfl
    rw [this]
    by_cases z : s = b
    · subst z; rw [update_self]
      cases c <;> try rfl
      simp only [ringed]; cases (σ.1.ring s).sent _ _ <;> rfl
    · rw [update_of_ne z]
  · exact (a.first s).2.1
theorem bet_of (a : Sane κ Q ρ σ) (e : (σ.1.ring s).hk = y) (h : Hit s σ.2) : Bet s y (events (reSt s y' σ).2) (reSt s y' σ).2 := by
  obtain ⟨t, i, -, -, k, b, c, m, t', j, z⟩ := h
  obtain rfl : k = y := (a.kept _ _ _ _ ((j.trans i).subset List.mem_cons_self)).1.trans e
  refine ⟨_, b, c, mem_events.2 (List.mem_map.2 ⟨_, i.subset m, rfl⟩), _, (j.trans i).map (reMark s y'), fun s' k' o => ?_⟩
  obtain ⟨e, o, w⟩ := List.mem_map.1 o
  cases e <;> cases w; exact z _ _ o
/-- The run with the secret y at s hits only where the run with another secret bets on y. -/
theorem hit_le {p : Prog (Visit L kem) Visit.Reply Bool} (t : Meek ρ p) (a : Sane κ Q ρ σ) (e : (σ.1.ring s).hk = y) (o : .fell s ∉ σ.2)
    (o' : .odd ∉ σ.2) : walk (looked (step F g)) (fun σ => ind (Hit s σ.2)) p σ ≤
      walk (looked (step F g)) (fun τ => ind (Bet s y (events τ.2) τ.2)) p (reSt s y' σ) := by
  refine look_sim (fun ρ σ τ => Sane κ Q ρ σ ∧ τ = reSt s y' σ ∧ (σ.1.ring s).hk = y ∧ .fell s ∉ σ.2 ∧ .odd ∉ σ.2)
    (fun ρ σ τ ⟨a, z, e, _⟩ => ind_mono fun h => z ▸ bet_of a e h) ?_ ?_ t ⟨a, rfl, e, o, o'⟩
  · rintro ρ k x ⟨v, l⟩ _ ⟨a, rfl, -, o, -⟩
    exact .inl (by rw [re_step (x := .ask k x) (mt (a.fell s).2 o) a.link nofun nofun nofun])
  rintro ρ x ⟨v, l⟩ _ lets ⟨a, rfl, e, o, o'⟩
  have ends {e' t} (i : e' :: t <:+ (step F g x (v, l)).2.2) (z : e' = .odd ∨ e' = .fell s) (w : Hit s t → Hit s l) :
      Above Bool (step F g) (step F g) (fun σ => ind (Hit s σ.2)) (fun τ => ind (Bet s y (events τ.2) τ.2)) (ρ.next x)
        (step F g x (v, l)).2 (step F g x (reSt s y' (v, l))).2 := by
    by_cases h : Hit s l
    · exact .won (fun _ => ind_le_one _) (fun τ => Bet s y (events τ.2) τ.2) (fun _ w => (ind_pos w).ge) (fun _ _ w => w.mono) (bet_of a e h).mono
    · exact .dead (fun _ σ => e' :: t <:+ σ.2) (fun _ _ i => ind_neg fun j => h (w (j.before i z)))
        (fun _ _ _ _ i => i.trans (List.suffix_append ..)) i
  by_cases f : ∃ share, x = .fall s share
  · obtain ⟨share, rfl⟩ := f
    refine .inr (ends (t := (news F g .own (.fall s share) v).map .event ++ l) (by simp [step, added, noted, warned]) (.inr rfl) ?_)
    simp only [news]; cases v.origin s; exacts [id, Hit.used]
  by_cases d : .odd ∈ warned l v x
  · refine .inr (ends (t := l) ?_ (.inl rfl) id)
    have : [.odd] <:+ warned l v x := by
      cases x <;> simp only [warned, List.not_mem_nil] at d ⊢
      split_ifs at d ⊢; · exact List.suffix_append ..
      split at d <;> simp at d
    exact (List.suffix_append_inj_of_length_eq rfl |>.2 ⟨this.trans (List.suffix_append ..), rfl⟩ : [.odd] ++ l <:+ added F g x (v, l) ++ l)
  have a' := a.step F g lets
  have h : s ∉ v.fallen := mt (a.fell s).2 o
  rw [re_step h a.link (fun share z => f ⟨share, z⟩) d fun _ z => congrFun (a.blank (by subst z; exact lets.1)).2.1 s]
  refine .inl ⟨rfl, a', rfl, (turn_hk a x).trans e, fun z => ?_, fun z => ?_⟩
  · have := (a'.fallen s).1 ((a'.fell s).1 z)
    refine h ((a.fallen s).2 ?_)
    cases x <;> try exact this
    exact (List.mem_cons.1 this).resolve_left fun w => f ⟨_, by subst w; rfl⟩
  · simp only [step, added, List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false, or_false, d, o'] at z
    unfold noted at z
    split at z <;> (try split at z) <;> simp at z
theorem re_start (f : Early L → Key) : reSt s (f (.inl s)) (start κ (update f (.inl s) y), []) = (start κ f, []) := by
  have (c : Prop) (z : c ↔ s.1 ≠ 0) : update (ringOf κ (update f (.inl s) y)) s (reRing (f (.inl s)) c (ringOf κ (update f (.inl s) y) s)) = ringOf κ f := by
    funext a
    by_cases w : a = s
    · subst w; by_cases u : a.1 = 0 <;> simp [reRing, ringOf, z, u]
    · simp [update_of_ne w, ringOf, w]
  simp only [reSt, reVault, start, Vault.first, this _ Iff.rfl, true_and, List.map_nil]
/-- Bets, for any test of equality on the places of the first draw. -/
theorem bets' {Q Z σ τ α ι K : Type} {R : Q → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    {h' : (x : Q) → τ → Prog Z V (R x × τ)} {p p' : Prog Q R α} [∀ z, Countable (V z)] (n : ∀ x s, NoDraw (h x s)) (n' : ∀ x t, NoDraw (h' x t))
    [i : DecidableEq ι] [Fintype ι] [Fintype K] [Nonempty K] (s : (ι → K) → σ) (t : (ι → K) → τ) (φ : ι ⊕ Z → σ → ℝ≥0∞) (φ' : ι ⊕ Z → τ → ℝ≥0∞)
    (early : ∀ f g i, mean (unif K) (fun y => walk (ev g h) (φ (.inl i)) p (s (update f i y))) ≤ walk (ev g h') (φ' (.inl i)) p' (t f))
    (late : ∀ f g z, mean (ν z) (fun y => walk (ev (update g z y) h) (φ (.inr z)) p (s f)) ≤ walk (ev g h') (φ' (.inr z)) p' (t f)) :
    mean (unif (ι → K)) (fun f => run ν h p (s f) fun s => ∑' x, φ x s) ≤
      mean (unif (ι → K)) fun f => run ν h' p' (t f) fun t => ∑' x, φ' x t := by
  obtain rfl : i = fun _ _ => propDecidable _ := Subsingleton.elim ..
  exact bets n n' s t φ φ' early late
end Hk
open Hk in
/-- **Guesses on the inputs of new coin keys.** -/
theorem coins_share : Share CoinGuess fun _ _ _ q m _ => (q + 128 * m) / 2 ^ 256 := fun E L kem F B _ _ q m n o _ _ => by
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), viewed_eq]
  refine mean_le _ fun κ _ => ?_
  have t := o (publics κ)
  have d := noDraw_looking (noDraw_booked F)
  have b := bets' (ν := Spot.law) (p := B (publics κ)) (p' := B (publics κ)) d d (fun f => (start κ f, [])) (fun f => (start κ f, []))
    (fun x σ => ind (∃ s, x = .inl (.inl s) ∧ Hit s σ.2))
    (fun x τ => mean (unif Key) fun y => ind (∃ s, x = .inl (.inl s) ∧ Bet s y (events τ.2) τ.2))
  refine le_trans (mean_mono _ fun f _ => run_le d d fun g => ?_) (le_trans (b (fun f g i => ?_) fun f g z => ?_)
    (mean_le _ fun f _ => run_le_const d fun g => ?_))
  · rw [ev_looking, ev_booked]
    refine look_inv (Sane κ (q + 128 * m)) (fun ρ σ a => ?_) (fun _ _ _ i a => a.step F g i) t (.start κ f q m n)
    by_cases z : Leads σ.2 CoinGuess
    · obtain ⟨s, h⟩ := hit_of a.past z
      exact (ind_le_one _).trans (le_trans (by exact (ind_pos ⟨s, rfl, h⟩).ge) (ENNReal.le_tsum (.inl (.inl s))))
    · exact (ind_neg z).trans_le zero_le
  · rw [ev_looking, ev_booked, ← mean_walk]
    refine mean_mono _ fun y _ => ?_
    rcases i with s | i
    · simp only [Sum.inl.injEq, exists_eq_left']
      exact re_start f ▸ hit_le t (.start κ _ q m n) (by simp [start, Vault.first, ringOf]) nofun nofun
    · simp [walk_const]
  · simp [walk_const]
  · rw [ev_looking, ev_booked]
    refine look_bound (Sane κ (q + 128 * m)) (fun ρ σ a => (weight _ _ _).trans ?_) (fun _ _ _ i a => a.step F g i) t (.start κ f q m n)
    rw [a.log, ENNReal.ofReal_div_of_pos (by positivity), div_eq_mul_inv, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat,
      show (q + 128 * m : ℝ) = (q + 128 * m : ℕ) by push_cast; rfl, ENNReal.ofReal_natCast]
    exact mul_le_mul_left (Nat.cast_le.2 (by have := a.asked; omega)) _
theorem coins : Coins := coins_share.part
end Graupel.Reshare.Moves.Rare
