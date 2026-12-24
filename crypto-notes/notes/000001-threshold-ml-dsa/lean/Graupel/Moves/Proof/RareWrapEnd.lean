import Graupel.Moves.Proof.RareWrapBets
/-! # Capsules that fail, and capsules that were made or opened before -/
noncomputable section
namespace Graupel.Reshare.Moves.Rare.Wrap
open Classical Finset Common Common.Hop
open Function hiding eval
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {g : Table L kem} {s : St L kem} {x : Door L kem}
  {κ : Pairs L kem} {Q : ℕ} {ρ : Room L}

theorem mean_each_one {β : Type} {n} (p : Fin n → PMF β) (i) (φ : β → ℝ≥0∞) : mean (each n p) (fun v => φ (v i)) = mean (p i) φ := by
  rw [mean_each_update p i]; simp only [update_self, mean_const]
theorem mean_pairs (s : Seat L) (φ : kem.EK × kem.DK → ℝ≥0∞) : mean (pairsLaw L kem) (fun κ => φ (κ s.1 s.2)) = mean kem.keygen φ :=
  (mean_each_one _ s.1 fun v : Party → _ => φ (v s.2)).trans (mean_each_one _ s.2 φ)
theorem pairs_support (m : κ ∈ (pairsLaw L kem).support) (s : Seat L) : κ s.1 s.2 ∈ kem.keygen.support := by
  have := (mean_pairs s fun k => ind (k ∉ kem.keygen.support)).trans ((mean_ind_eq_zero ..).2 fun _ m => not_not.2 m)
  exact not_not.1 ((mean_ind_eq_zero ..).1 this κ m)
theorem cap_sum (q m : ℕ) (n) {c : ℝ} (o : 0 ≤ c) :
    ∑ s, ((Room.first L q m n).cap s : ℝ≥0∞) * .ofReal c = .ofReal (slots L n fun _ _ => c) := by
  rw [slots, ENNReal.ofReal_sum_of_nonneg fun _ _ => sum_nonneg fun _ _ => o, sum_filter]
  refine sum_congr rfl fun s _ => ?_
  simp only [Room.first]
  split <;> simp [ENNReal.ofReal_mul]
theorem slots_nonneg {n} {c : ℝ} (o : 0 ≤ c) : 0 ≤ slots L n fun _ _ => c := sum_nonneg fun _ _ => sum_nonneg fun _ _ => o

/-! ## Capsules that were made or opened before -/
/-- The capsules that were made or opened. -/
def seen (l : List (Mark L kem.CT)) : List kem.CT := l.filterMap fun | .event (.wrapped c ..) | .opened _ c => some c | _ => none
theorem seen_append (l l' : List (Mark L kem.CT)) : seen (l ++ l') = seen l ++ seen l' := List.filterMap_append
theorem seen_key (a ek y) : seen (added F g (.key a ek y) s) = seen (noted F s.1 (turn F g .own (.key a ek y) s.1).2 (.key a ek y)
    (said g .own s.1 a ek y)) ++ seen ((closing g .own s.1 a ek y).map .event) := by
  have w : seen (warned s.2 s.1 (.key a ek y)) = [] := by
    simp only [warned, seen_append]; split <;> split <;> rfl
  have r : seen (((reads F g .own s.1 a y).flatMap fun r => marks s.1 a r.1 r.2.1 r.2.2).map .event) = [] :=
    List.filterMap_eq_nil_iff.2 fun e m => by
      obtain ⟨e, i, rfl⟩ := List.mem_map.1 m
      obtain ⟨r, -, i⟩ := List.mem_flatMap.1 i
      rcases mem_marks i with ⟨rfl, -⟩ | ⟨_, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ <;> rfl
  simp only [added, news_key, List.map_append, seen_append, w, r, List.append_nil]; rfl
theorem seen_noted {v v' : Vault L kem} (y : x.Reply) (n : ∀ a ek r me k tid got, x ≠ .key a ek (.link r me k tid got)) :
    seen (noted F v v' x y) = [] := by
  refine List.filterMap_eq_nil_iff.2 fun e m => ?_
  unfold noted at m
  split at m
  iterate 2 obtain ⟨_, -, rfl⟩ := Option.mem_map.1 (Option.mem_toList.1 m); rfl
  · obtain rfl := List.mem_singleton.1 m; rfl
  · rcases List.mem_cons.1 m with rfl | m; · rfl
    split at m <;> simp at m; subst m; rfl
  · exact absurd rfl (n _ _ _ _ _ _ _)
  iterate 2 obtain rfl := List.mem_singleton.1 m; rfl
  cases m
theorem turn_ring {w : Caps L kem} {v : Vault L kem} (a ek y) : (turn F g w (.key a ek y) v).2.ring = update v.ring a (ringed F g w v a ek y) := by
  cases y <;> try rfl
  simp only [turn, Vault.after]; split <;> rfl
/-- Each capsule that was opened or waits for its answer was sent. -/
def Few (N : ℕ) (ρ : Room L) (s : St L kem) : Prop := ∃ D : Finset (Seat L × ℕ × Number),
  (∀ a r k, ((s.1.ring a).sent r k).isSome → (a, r, k) ∈ D) ∧ (seen s.2).length + #D + 2 * ρ.n ≤ 2 * N
theorem Few.step {N} (a : Sane κ Q ρ s) (o : ρ.Lets x) (i : Few N ρ s) : Few N (ρ.next x) (step F g x s).2 := by
  obtain ⟨D, i, c⟩ := i
  have same (z : seen (added F g x s) = []) (z' : ∀ a r k, (((Rare.step F g x s).2.1.ring a).sent r k).isSome → ((s.1.ring a).sent r k).isSome) :
      Few N (ρ.next x) (Rare.step F g x s).2 :=
    ⟨D, fun a r k m => i a r k (z' a r k m), by simp only [Rare.step, seen_append, z, Room.next, List.nil_append]; omega⟩
  have put' {b r k y b' r' k'} {R : Ring kem} (z : R.sent = put (s.1.ring b).sent r k y) (m : ((update s.1.ring b R b').sent r' k').isSome) :
      (b', r', k') = (b, r, k) ∧ y.isSome ∨ (b', r', k') ≠ (b, r, k) ∧ ((s.1.ring b').sent r' k').isSome := by
    by_cases e : b' = b
    · subst e
      by_cases e : r' = r <;> by_cases e' : k' = k <;> simp_all [put, update_apply]
    · simp_all
  rcases x with ⟨b, ek, y⟩ | _ | ⟨b, _⟩ | _ | _
  · have n := o.2.2.2.1
    rcases y with _ | ⟨_, _, _ | _ | _, _⟩ | ⟨r, me, fresh, k, tid, d⟩ | ⟨r, me, k, tid, got⟩ | _ | _ | ⟨_, _, t⟩ | _
    case send =>
      refine ⟨insert (b, r, k) D, fun a' r' k' m => ?_, ?_⟩
      · rw [Rare.step, turn_ring] at m
        exact (put' rfl m).elim (fun z => z.1 ▸ mem_insert_self ..) fun z => mem_insert_of_mem (i _ _ _ z.2)
      · have := card_insert_le (b, r, k) D
        simp only [Rare.step, seen_append, seen_key, List.length_append, Room.next, Door.sends, Bool.toNat_true] at n ⊢
        change 0 + 1 + _ + _ + _ ≤ _; omega
    case link =>
      cases z : (s.1.ring b).sent r k
      · exact same (by rw [seen_key]; simp only [noted, z]; rfl) fun a' r' k' m => by
          simpa only [Rare.step, turn_ring, ringed, z, Option.elim, update_eq_self] using m
      refine ⟨D.erase (b, r, k), fun a' r' k' m => ?_, ?_⟩
      · simp only [Rare.step, turn_ring, ringed, z, Option.elim] at m
        exact (put' rfl m).elim (fun z => nomatch z.2) fun z => mem_erase.2 ⟨z.1, i _ _ _ z.2⟩
      · have := card_erase_add_one (i b r k (by simp [z]))
        simp only [Rare.step, seen_append, seen_key, List.length_append, Room.next, Door.sends, noted, z, Option.isSome_some, if_true]
        change 1 + 0 + _ + _ + _ ≤ _; omega
    all_goals
      refine same ?_ fun a' r' k' m => ?_
      · rw [seen_key, seen_noted _ (by simp)]; rfl
      · rw [Rare.step, turn_ring, update_apply] at m
        split at m
        · subst a'; exact m
        · exact m
  · exact same rfl fun _ _ _ => id
  · exact same (by simp only [added, news]; cases s.1.origin b <;> rfl) fun _ _ _ => id
  · exact same rfl fun _ _ _ => id
  · exact same rfl fun b r k m => by simp [Rare.step, turn, picked, (a.first b).2.2.1] at m
theorem ind_decide (P : Prop) [Decidable P] : ind P = indB (decide P) := by by_cases o : P <;> simp [ind, indB, o]
theorem spread_le {γ} (h : kem.Spread γ) {k} (m : k ∈ kem.keygen.support) (c) : (unif Key).map (fun u => (kem.encaps k.1 u).1) c ≤ .ofReal γ := by
  have := ENNReal.ofReal_le_ofReal (h k m c)
  rw [odds, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), Hop.fixed_map, map_true] at this
  rw [← mean_ind_eq, mean_map]
  refine le_trans (le_of_eq ?_) this
  rw [show fixed (fun _ => ()) (sample (unif Key) : Closed Key) = unif Key from PMF.bind_pure _]
  exact mean_congr _ fun u _ => ind_decide _

/-! ## Capsules that fail -/
theorem used_added {h k y u} (m : .event (.used h k y u) ∈ added F g x s) :
    (∃ a ek z, x = .key a ek z ∧ ∃ r ∈ reads F g .own s.1 a z, s.1.label a r.1 = some h ∧ k = r.2.1) ∨ ∃ a, h = .hk a := by
  simp only [added, List.mem_append, List.mem_map, Mark.event.injEq, exists_eq_right] at m
  rcases x with ⟨a, ek, x⟩ | _ | ⟨a, _⟩ | _ | _
  · rcases m with (m | m) | m
    · rcases x with _ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _ | _ | _ | _ <;> simp only [noted] at m <;> (try split at m) <;> simp at m
    · rw [news_key, List.mem_append, List.mem_flatMap] at m
      rcases m with m | ⟨r, i, m⟩
      · cases x <;> simp [closing] at m
      · rcases mem_marks m with ⟨z, -⟩ | ⟨_, j, ⟨z, -⟩ | ⟨z, -⟩⟩ <;> cases z <;> exact .inl ⟨a, ek, x, rfl, r, i, j, rfl⟩
    · simp only [warned, List.mem_append] at m
      rcases m with m | m <;> split at m <;> simp at m
  all_goals simp only [noted, news, warned] at m
  · simp at m
  · cases z : s.1.origin a <;> simp [z] at m
    exact .inr ⟨a, m.1⟩
  all_goals simp at m
/-- The secret of a capsule is read by its sender as it was made, or by its receiver as it opens. -/
theorem read_sealed (o : Sane κ Q ρ s) {a z r c a' b} (m : r ∈ reads F g .own s.1 a z) (i : s.1.label a r.1 = some (.capsule c a' b)) :
    .wrapped c r.2.1 a' b true ∈ s.1.log ∨ r.2.1 = kem.decaps (κ b.1 b.2).2 c := by
  have held (j) : s.1.label a (.held j) ≠ some (.capsule c a' b) := by simp only [Vault.label]; split <;> nofun
  have made (n k) : s.1.label a (.made n k) ≠ some (.capsule c a' b) := fun e => by
    obtain ⟨_, _, _, _, e | e⟩ := o.link a n k _ e <;> cases e
  have coin (me) : s.1.label a (coinAt a me) ≠ some (.capsule c a' b) := by unfold coinAt; split; exacts [held _, nofun]
  rcases z with _ | _ | _ | ⟨n, me, k, tid, got⟩ | _ | ⟨_ | _, _⟩ | ⟨_ | _, _, _⟩ | _ <;> simp only [reads] at m
  case link =>
    cases z : (s.1.ring a).sent n k <;> simp only [z, Option.elim, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · obtain ⟨_, _, e, -⟩ := got_spec i
      cases e; exact .inr (o.dk a ▸ rfl)
    · obtain ⟨_, _, d, -, ⟨e, w⟩ | ⟨e, -⟩⟩ := o.sent a n k _ z <;> simp only [Vault.label, e, Option.map_some, Option.map_none] at i <;> cases i
      exact .inl w
  case keep =>
    rcases List.mem_cons.1 m with rfl | m
    · cases i
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 m; exact absurd i (made _ _)
  all_goals
    obtain rfl := List.mem_singleton.1 m
    first | exact absurd i (held _) | exact absurd i (made _ _) | exact absurd i (coin _)
/-- The capsule does not open to its secret. -/
def Broken (κ : Pairs L kem) (_ : List (Mark L kem.CT)) (d : Seat L) (y : kem.CT × Key) : Prop := kem.decaps (κ d.1 d.2).2 y.1 ≠ y.2
theorem broken (o : Sane κ Q ρ s) (i : Leads s.2 Failure → Leads s.2 (Made (Broken κ))) (f : Leads (step F g x s).2.2 Failure) :
    Leads (step F g x s).2.2 (Made (Broken κ)) := by
  rcases ever_append.1 f with f | ⟨p, e, t, z, ⟨c, a, b, k, k', y, u, m, n⟩, calm⟩
  · exact ever_append.2 (.inl (i f))
  have : ∃ u, e = .event (.used (.capsule c a b) k y u) := by
    rcases u with u | u
    · unfold Mark.Claims at u
      split at u
      · obtain ⟨rfl, rfl, rfl⟩ := u; exact ⟨_, rfl⟩
      · cases u.1
      · exact u.elim
    · exact ⟨_, u⟩
  obtain ⟨u, rfl⟩ := this
  obtain ⟨a', ek, z', rfl, r, j, j', rfl⟩ | ⟨_, ⟨⟩⟩ := used_added (F := F) (g := g) (x := x) (s := s) (z ▸ List.mem_append_right p List.mem_cons_self)
  rcases read_sealed o j j' with w | w
  · have := calm.two m (List.mem_append_right _ (o.mem.2 w)) (fun _ i => .inl (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, rfl, .inl i⟩))))
      fun _ i => .inl (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, rfl, .inl i⟩)))
    cases this; exact absurd rfl n
  · obtain ⟨p', t', e⟩ := List.append_of_mem m
    refine ⟨_, t', List.IsSuffix.trans ⟨p', e.symm⟩ ?_, ⟨c, k', a, b, rfl, fun i => n (w.trans i).symm⟩,
      calm.suffix ((List.suffix_cons ..).trans ⟨p', e.symm⟩)⟩
    simp only [step, z, List.append_assoc, List.cons_append]
    exact (List.suffix_cons ..).trans (List.suffix_append ..)
end Graupel.Reshare.Moves.Rare.Wrap
namespace Graupel.Reshare.Moves.Rare
open Classical Finset Common Common.Hop Wrap
open scoped ENNReal
theorem twins_share : Share Twin fun L _ γ _ _ n => slots L n (fun _ _ => 256 * (∑ r, n r : ℕ) * γ) + (256 * (∑ r, n r : ℕ)) ^ 2 * γ :=
    fun E L kem F B δ γ q m N o _ sp => by
  set n := ∑ r, N r
  have p : 0 ≤ γ := le_trans ENNReal.toReal_nonneg (sp _ kem.keygen.support_nonempty.some_mem (Classical.arbitrary _))
  have p' : 0 ≤ 256 * n * γ := by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (slots_nonneg p') (by positivity)), viewed_eq]
  refine mean_le _ fun κ hκ => le_trans (mean_mono _ fun f _ => run_mono (fun s => ind_mono ?_) _)
    ((Wrap.bound (F := F) (κ := κ) (Bad := fun l _ y => y.1 ∈ seen l) (fun b l _ y z i => ?_) (Few (256 * n)) (fun _ => .ofReal (256 * n * γ)) (.ofReal (256 * n * γ))
      (fun f => ⟨∅, by simp [start, Vault.first, ringOf], by simp [seen, Room.first, n]⟩) (fun g ρ x s => Few.step) (fun ρ s d i => ?_) (o _)).trans_eq ?_)
  · rintro ⟨e, t, i, ⟨c, k, a, b, k', a', b', rfl, z⟩, calm⟩
    exact ⟨_, t, i, ⟨c, k, a, b, rfl, z.elim (fun m => List.mem_filterMap.2 ⟨_, m, rfl⟩) fun m => List.mem_filterMap.2 ⟨_, m, rfl⟩⟩, calm⟩
  · refine (List.mem_append.1 (seen_append .. ▸ i)).resolve_left fun m => ?_
    obtain ⟨e, m, u⟩ := List.mem_filterMap.1 m
    split at u; exacts [(z _ m).1 _ _ _ _ _ rfl, (z _ m).2 _ _ rfl, nomatch u]
  · obtain ⟨D, -, i⟩ := i
    have := mean_ind_mem_le _ (spread_le sp (pairs_support hκ d)) {c | c ∈ seen s.2} (256 * n + 256 * n) (by
      rw [← List.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast (List.toFinset_card_le _).trans (by omega))
    rw [mean_map, Nat.cast_add, add_mul] at this
    refine le_trans this (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]; simp
  · rw [cap_sum q m N p', ENNReal.ofReal_add (slots_nonneg p') (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; rw [Nat.cast_mul, Nat.cast_ofNat]; ring
theorem failures_share : Share Failure fun L δ _ _ _ n => slots L n fun _ _ => δ := fun E L kem F B δ γ q m n o fl _ => by
  let ω (k : kem.EK × kem.DK) := mean (unif Key) fun u => ind (kem.decaps k.2 (kem.encaps k.1 u).1 ≠ (kem.encaps k.1 u).2)
  have p : 0 ≤ δ := le_trans ENNReal.toReal_nonneg fl
  have w : mean kem.keygen ω ≤ .ofReal δ := by
    have := ENNReal.ofReal_le_ofReal fl
    rw [odds, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← avg_true] at this
    refine le_trans (le_of_eq ?_) this
    refine Eq.trans ?_ (mean_bind ..).symm
    refine congrArg _ (funext fun k => Eq.trans ?_ (mean_bind ..).symm)
    exact mean_congr _ fun u _ => (ind_decide _).trans (mean_pure _ indB).symm
  rw [← ENNReal.ofReal_le_ofReal_iff (slots_nonneg p), viewed_eq, ← cap_sum q m n p]
  have one (κ f) : run Spot.law (looking (booked F)) (B (publics κ)) (start κ f, []) (fun s => ind (Leads s.2 Failure)) ≤
      run Spot.law (looking (booked F)) (B (publics κ)) (start κ f, []) fun s => ind (Leads s.2 (Made (Broken κ))) :=
    run_le (noDraw_looking (noDraw_booked F)) (noDraw_looking (noDraw_booked F)) fun g => by
      rewrite [ev_looking, ev_booked]
      exact look_inv (fun ρ s => Sane κ (q + 128 * m) ρ s ∧ (Leads s.2 Failure → Leads s.2 (Made (Broken κ)))) (fun _ _ i => ind_mono i.2)
        (fun ρ x s o i => ⟨i.1.step F g o, broken i.1 i.2⟩) (o _) ⟨.start .., fun f => absurd f ever_nil⟩
  have two (κ) := Wrap.bound (F := F) (κ := κ) (Bad := Broken κ) (fun _ _ _ _ _ => id) (fun _ _ => True) (fun d => ω (κ d.1 d.2)) 0
    (fun _ => trivial) (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ => (add_zero _).ge) (o (publics κ))
  refine (mean_mono _ fun κ _ => (mean_mono _ fun f _ => one κ f).trans (two κ)).trans ?_
  simp only [mul_zero, add_zero, mean_sum, mean_mul, mean_pairs _ ω]
  exact sum_le_sum fun s _ => mul_le_mul_right w _
theorem twins : Twins := twins_share.part
theorem failures : Failures := failures_share.part
end Graupel.Reshare.Moves.Rare
