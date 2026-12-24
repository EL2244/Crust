import LowerBounds.Copies.Proof.BurnedRun
/-! # A scheduler that knows the cheater spoils nearly all open blocks

The new cheater lies in a class `X`. The scheduler holds the earlier cheaters and all but one party of a set `W` outside `X`. A
list that leaves out `k` parties of `X` holds more than `k` parties of `W`. The scheduler keeps disjoint *groups* in `W` such that
each round waits for a whole group, and it frees a party outside the groups. -/
noncomputable section
namespace LowerBounds.Copies.Burned
open Classical Finset
variable {N : ℕ} {X W : Finset (Fin N)} {xs : List (Fin N)} {rs : List (Finset (Fin N) × Finset (Fin N))}
  {G : Finset (Finset (Fin N))}

/-- The spoiled rounds, summed over the parties of `X` as the new cheater. -/
def credit (X : Finset (Fin N)) (xs : List (Fin N)) (rs : List (Finset (Fin N) × Finset (Fin N))) : ℕ :=
  ∑ x ∈ X, rs.countP fun r => ∃ y ∈ x :: xs, y ∈ r.1

theorem credit_cons (r) : credit X xs (r :: rs) = credit X xs rs + #{x ∈ X | ∃ y ∈ x :: xs, y ∈ r.1} := by
  simp only [credit, List.countP_cons, decide_eq_true_eq, sum_add_distrib, card_filter]

theorem credit_map (H : Finset (Fin N)) : credit X xs (rs.map fun r => (r.1, r.2 ∩ H)) = credit X xs rs :=
  sum_congr rfl fun _ _ => List.countP_map

theorem inter_le_credit (L : Finset (Fin N)) : #(X ∩ L) ≤ #{x ∈ X | ∃ y ∈ x :: xs, y ∈ L} :=
  card_le_card fun x hx => mem_filter.2 ⟨(mem_inter.1 hx).1, x, List.mem_cons_self, (mem_inter.1 hx).2⟩

structure Good (X W : Finset (Fin N)) (xs : List (Fin N)) (rs : List (Finset (Fin N) × Finset (Fin N)))
    (G : Finset (Finset (Fin N))) : Prop where
  sub : ∀ I ∈ G, I.Nonempty ∧ I ⊆ W
  apart : ∀ I ∈ G, ∀ J ∈ G, I ≠ J → Disjoint I J
  waits : ∀ r ∈ rs, (∃ y ∈ xs, y ∈ r.2) ∨ ∃ I ∈ G, I ⊆ r.2
  count : #G * #X + 1 ≤ credit X xs rs + min (#(G.biUnion id) + 1) #W

/-- A group is replaced by a part of it. -/
theorem Good.shrink (g : Good X W xs rs G) {I I'} (hI : I ∈ G) (sub : I' ⊆ I) (ne : I'.Nonempty) {rs'}
    (waits : ∀ r ∈ rs', r ∈ rs ∨ I' ⊆ r.2)
    (count : ∀ c, c + #(I \ I') = #(G.biUnion id) → #G * #X + 1 ≤ credit X xs rs' + min (c + 1) #W) :
    Good X W xs rs' (insert I' (G.erase I)) ∧ (insert I' (G.erase I)).biUnion id = G.biUnion id \ (I \ I') := by
  have cover : (insert I' (G.erase I)).biUnion id = G.biUnion id \ (I \ I') := by
    ext x
    simp only [mem_biUnion, mem_insert, mem_erase, id, mem_sdiff]
    constructor
    · rintro ⟨J, rfl | ⟨ne, hJ⟩, hx⟩
      · exact ⟨⟨I, hI, sub hx⟩, fun h => h.2 hx⟩
      · exact ⟨⟨J, hJ, hx⟩, fun h => disjoint_left.1 (g.apart J hJ I hI ne) hx h.1⟩
    · rintro ⟨⟨J, hJ, hx⟩, h⟩
      by_cases e : J = I
      · exact ⟨I', .inl rfl, by_contra fun n => h ⟨e ▸ hx, n⟩⟩
      · exact ⟨J, .inr ⟨e, hJ⟩, hx⟩
  refine ⟨⟨fun J hJ => ?_, fun J hJ K hK d => ?_, fun r hr => ?_, ?_⟩, cover⟩
  · rcases mem_insert.1 hJ with rfl | hJ
    · exact ⟨ne, sub.trans (g.sub I hI).2⟩
    · exact g.sub J (mem_of_mem_erase hJ)
  · rcases mem_insert.1 hJ with eJ | hJ' <;> rcases mem_insert.1 hK with eK | hK'
    · exact absurd (eJ.trans eK.symm) d
    · rw [eJ]; exact (g.apart I hI K (mem_of_mem_erase hK') (ne_of_mem_erase hK').symm).mono_left sub
    · rw [eK]; exact (g.apart J (mem_of_mem_erase hJ') I hI (ne_of_mem_erase hJ')).mono_right sub
    · exact g.apart J (mem_of_mem_erase hJ') K (mem_of_mem_erase hK') d
  · rcases waits r hr with hr | hr
    · refine (g.waits r hr).imp_right fun ⟨J, hJ, hs⟩ => ?_
      by_cases e : J = I
      · exact ⟨I', mem_insert_self _ _, sub.trans (e ▸ hs)⟩
      · exact ⟨J, mem_insert_of_mem (mem_erase.2 ⟨e, hJ⟩), hs⟩
    · exact .inr ⟨I', mem_insert_self _ _, hr⟩
  · have le : #(insert I' (G.erase I)) ≤ #G := (card_insert_le _ _).trans (card_erase_add_one hI).le
    refine le_trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ le)) (count _ ?_)
    rw [cover]
    exact card_sdiff_add_card_eq_card (sdiff_subset.trans (subset_biUnion_of_mem id hI))

theorem Good.new (g : Good X W xs rs G) (hW : #W ≤ #X) {L : Finset (Fin N)}
    (hL : (∃ y ∈ xs, y ∈ L) ∨ #X + 1 ≤ #(X ∩ L) + #(W ∩ L)) : ∃ G', Good X W xs ((L, L) :: rs) G' := by
  have cnt := g.count
  have more := credit_cons (X := X) (xs := xs) (rs := rs) (L, L)
  rcases hL with old | room
  · exact ⟨G, g.sub, g.apart, fun r hr => (List.mem_cons.1 hr).elim (fun e => .inl (e ▸ old)) (g.waits r), by omega⟩
  have low := inter_le_credit (X := X) (xs := xs) L
  have top : #(X ∩ L) ≤ #X := card_le_card inter_subset_left
  simp only at more
  by_cases meet : ∃ I ∈ G, (I ∩ L).Nonempty
  · obtain ⟨I, hI, ne⟩ := meet
    refine ⟨_, (g.shrink hI inter_subset_left ne
      (fun r hr => (List.mem_cons.1 hr).elim (fun e => .inr (e ▸ inter_subset_right)) .inl) fun c hc => ?_).1⟩
    have d : Disjoint (I \ (I ∩ L)) (W ∩ L) := disjoint_left.2 fun x hx hx' =>
      (mem_sdiff.1 hx).2 (mem_inter.2 ⟨(mem_sdiff.1 hx).1, (mem_inter.1 hx').2⟩)
    have := card_le_card (union_subset (sdiff_subset.trans (g.sub I hI).2) inter_subset_left :
      I \ (I ∩ L) ∪ W ∩ L ⊆ W)
    rw [card_union_of_disjoint d] at this
    omega
  · have off : ∀ I ∈ G, Disjoint (W ∩ L) I := fun I hI => disjoint_left.2 fun x hx hx' =>
      meet ⟨I, hI, x, mem_inter.2 ⟨hx', (mem_inter.1 hx).2⟩⟩
    refine ⟨insert (W ∩ L) G, fun J hJ => ?_, fun J hJ K hK d => ?_, fun r hr => ?_, ?_⟩
    · rcases mem_insert.1 hJ with rfl | hJ
      · exact ⟨card_pos.1 (by omega), inter_subset_left⟩
      · exact g.sub J hJ
    · rcases mem_insert.1 hJ with rfl | hJ <;> rcases mem_insert.1 hK with rfl | hK
      · exact absurd rfl d
      · exact off K hK
      · exact (off J hJ).symm
      · exact g.apart J hJ K hK d
    · rcases List.mem_cons.1 hr with rfl | hr
      · exact .inr ⟨_, mem_insert_self _ _, inter_subset_right⟩
      · exact (g.waits r hr).imp_right fun ⟨J, hJ, hs⟩ => ⟨J, mem_insert_of_mem hJ, hs⟩
    · have d : Disjoint (W ∩ L) (G.biUnion id) := (disjoint_biUnion_right _ _ _).2 off
      have fit := card_le_card (union_subset inter_subset_left (biUnion_subset.2 fun I hI => (g.sub I hI).2) :
        W ∩ L ∪ G.biUnion id ⊆ W)
      have le := Nat.mul_le_mul_right #X (card_insert_le (W ∩ L) G)
      rw [biUnion_insert, id]
      rw [card_union_of_disjoint d] at fit ⊢
      rw [add_mul, one_mul] at le
      omega

/-- The parties of `W` that the scheduler may free. -/
def free (X W : Finset (Fin N)) (xs : List (Fin N)) (rs : List (Finset (Fin N) × Finset (Fin N))) : Finset (Fin N) :=
  {w ∈ W | ∃ G, Good X W xs rs G ∧ w ∉ G.biUnion id}

theorem Good.step (g : Good X W xs rs G) {w} (hw : w ∉ G.biUnion id) :
    Good X W xs (rs.map fun r => (r.1, r.2 ∩ (xs.toFinset ∪ W.erase w))) G := by
  refine ⟨g.sub, g.apart, fun r hr => ?_, by rw [credit_map]; exact g.count⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
  refine (g.waits q hq).imp (fun ⟨y, hy, h⟩ => ⟨y, hy, mem_inter.2 ⟨h, mem_union_left _ (List.mem_toFinset.2 hy)⟩⟩)
    fun ⟨I, hI, h⟩ => ⟨I, hI, subset_inter h fun x hx => mem_union_right _ (mem_erase.2 ⟨?_, (g.sub I hI).2 hx⟩)⟩
  rintro rfl
  exact hw (mem_biUnion.2 ⟨I, hI, hx⟩)

theorem Good.back {H : Finset (Fin N)} (g : Good X W xs (rs.map fun r => (r.1, r.2 ∩ H)) G) : Good X W xs rs G :=
  ⟨g.sub, g.apart, fun r hr => (g.waits _ (List.mem_map.2 ⟨r, hr, rfl⟩)).imp
    (fun ⟨y, hy, h⟩ => ⟨y, hy, (mem_inter.1 h).1⟩) fun ⟨I, hI, h⟩ => ⟨I, hI, h.trans inter_subset_left⟩,
    credit_map H ▸ g.count⟩

/-- If no party can be freed, each party of `W` is a group of its own. -/
theorem Good.pinned (g : Good X W xs rs G) (none : ¬ (free X W xs rs).Nonempty) : #W * #X + 1 ≤ credit X xs rs + #W := by
  have all : #W ≤ #(G.biUnion id) := card_le_card fun w hw => by_contra fun h => none ⟨w, mem_filter.2 ⟨hw, G, g, h⟩⟩
  have cnt := g.count
  have one : ∀ I ∈ G, #(id I) ≤ 1 := fun I hI => by
    by_contra big
    obtain ⟨w, hw⟩ := (g.sub I hI).1
    have e : I \ I.erase w = {w} := sdiff_erase_self hw
    obtain ⟨g', cover⟩ := g.shrink hI (erase_subset w I) (card_pos.1 (by rw [card_erase_of_mem hw]; simp at big; omega))
      (fun r hr => .inl hr) fun c hc => by rw [e, card_singleton] at hc; omega
    exact none ⟨w, mem_filter.2 ⟨(g.sub I hI).2 hw, _, g', by simp [cover, e]⟩⟩
  have := Nat.mul_le_mul_right #X (all.trans ((card_biUnion_le_card_mul _ _ _ one).trans_eq (mul_one _)))
  omega

/-- Hold the earlier cheaters and all of `W` but the least party that may be freed. -/
def spare (X W : Finset (Fin N)) (xs : List (Fin N)) : Strategy N := fun rs =>
  if h : (free X W xs rs).Nonempty ∧ credit X xs rs + #W < #W * #X + 1 then
    some (xs.toFinset ∪ W.erase ((free X W xs rs).min' h.1)) else none

theorem spare_stage {E : Engine N} {h : ℕ} (hP : Progress E xs.toFinset h) (hW : #W = h + 1) (hX : #W ≤ #X)
    (hE : ∀ s, ∀ L ∈ E s, (∃ y ∈ xs, y ∈ L) ∨ #X + 1 ≤ #(X ∩ L) + #(W ∩ L)) :
    (∀ r ∈ rounds E (schedule (spare X W xs) E), r.2 ≠ ∅) ∧
      #W * #X + 1 ≤ credit X xs (rounds E (schedule (spare X W xs) E)) + #W := by
  have keeps : ∀ n, (∃ G, Good X W xs (rounds E (play (spare X W xs) E n)) G) ∧
      (rounds E (play (spare X W xs) E n)).length ≤ credit X xs (rounds E (play (spare X W xs) E n)) :=
    play_keeps (fun rs => (∃ G, Good X W xs rs G) ∧ rs.length ≤ credit X xs rs)
      ⟨⟨∅, by simp, by simp, by simp, by simp [hW]⟩, Nat.zero_le _⟩
      (fun s L hL rs ⟨⟨G, g⟩, len⟩ => ⟨g.new hX (hE s L hL), by
        have : 0 < #{x ∈ X | ∃ y ∈ x :: xs, y ∈ L} := by
          rcases hE s L hL with ⟨y, hy, hL⟩ | room
          · rw [filter_true_of_mem fun x _ => ⟨y, List.mem_cons_of_mem _ hy, hL⟩]
            omega
          · have := inter_le_credit (X := X) (xs := xs) L
            have : #(W ∩ L) ≤ #W := card_le_card inter_subset_left
            omega
        rw [credit_cons, List.length_cons]
        exact Nat.add_le_add len this⟩)
      fun rs H ⟨_, len⟩ e => by
        unfold spare at e
        split_ifs at e with c
        obtain ⟨G, g, hw⟩ := (mem_filter.1 (min'_mem _ c.1)).2
        cases e
        exact ⟨⟨G, g.step hw⟩, by rwa [credit_map, List.length_map]⟩
  have waits : ∀ n, ∀ r ∈ rounds E (play (spare X W xs) E n), r.2 ≠ ∅ := fun n r hr e => by
    obtain ⟨G, g⟩ := (keeps n).1
    rcases g.waits r hr with ⟨y, -, hy⟩ | ⟨I, hI, hs⟩
    · simp [e] at hy
    · exact (g.sub I hI).1.ne_empty (subset_empty.1 (e ▸ hs))
  refine ⟨waits _, ?_⟩
  have stop := play_stops (σ := spare X W xs) hP (#W * #X) (fun n H e => by
    have len := (keeps n).2
    generalize rounds E (play (spare X W xs) E n) = rs at e len ⊢
    unfold spare at e ⊢
    split_ifs at e with c
    have m := mem_filter.1 (min'_mem _ c.1)
    obtain ⟨G, g, hw⟩ := m.2
    cases e
    have again : _ ∈ free X W xs _ := mem_filter.2 ⟨m.1, G, g.step hw, hw⟩
    refine ⟨?_, by omega, ?_⟩
    · rw [union_sdiff_left]
      exact (card_le_card sdiff_subset).trans (by rw [card_erase_of_mem m.1]; omega)
    · rw [dif_pos ⟨⟨_, again⟩, by rw [credit_map]; exact c.2⟩]
      congr 3
      refine le_antisymm (min'_le _ _ again) (min'_le _ _ ?_)
      obtain ⟨h1, G', g', h2⟩ := mem_filter.1 (min'_mem _ ⟨_, again⟩)
      exact mem_filter.2 ⟨h1, G', g'.back, h2⟩) waits
  obtain ⟨G, g⟩ : ∃ G, Good X W xs (rounds E (schedule (spare X W xs) E)) G := (keeps _).1
  unfold spare at stop
  split_ifs at stop with c
  by_cases some : (free X W xs (rounds E (schedule (spare X W xs) E))).Nonempty
  · exact not_lt.1 fun l => c ⟨some, l⟩
  · exact g.pinned some

/-- A long list that leaves out `k` parties of `X` holds more than `k` parties of `W`. -/
theorem room {Y L : Finset (Fin N)} {ℓ : ℕ} (XW : Disjoint X W) (XY : X ⊆ Yᶜ) (WY : W ⊆ Yᶜ) (hL : ℓ ≤ #L)
    (LY : Disjoint L Y) (hN : N + 1 ≤ ℓ + #W + #Y) : #X + 1 ≤ #(X ∩ L) + #(W ∩ L) := by
  have h1 := card_sdiff_add_card (X ∪ W) L
  have h2 := card_sdiff_add_card_inter (X ∪ W) L
  have h3 := card_le_card (union_subset (union_subset XY WY) (subset_compl_iff_disjoint_right.2 LY) : X ∪ W ∪ L ⊆ Yᶜ)
  have h4 := card_union_le (X ∩ L) (W ∩ L)
  have h5 := card_le_univ Y
  rw [card_union_of_disjoint XW, union_inter_distrib_right] at h2
  rw [card_compl, Fintype.card_fin] at h3
  rw [Fintype.card_fin] at h5
  omega

theorem two_classes {a b c d j f N : ℕ} (ha : (f - j + 1) * a + 1 ≤ c + (f - j + 1))
    (hb : (f - j + 1) * b + 1 ≤ d + (f - j + 1)) (hf : j < f) (hN : N = j + (b + a)) :
    ((f + 1 - j) * (N - j) - 2 * (f - j) : ℝ) ≤ (d + c : ℕ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hf.le
  rw [Nat.add_sub_cancel_left] at ha hb
  have ha : ((k + 1) * a + 1 : ℝ) ≤ c + (k + 1) := by exact_mod_cast ha
  have hb : ((k + 1) * b + 1 : ℝ) ≤ d + (k + 1) := by exact_mod_cast hb
  subst hN
  push_cast
  linarith

theorem sharp : Sharp := fun N ℓ f hN hf => by
  have pick : ∀ xs : List (Fin N), ∃ W W' : Finset (Fin N), xs.Nodup → xs.length < f →
      W ⊆ xs.toFinsetᶜ ∧ W' ⊆ xs.toFinsetᶜ \ W ∧ #W = f - xs.length + 1 ∧ #W' = f - xs.length + 1 := fun xs => by
    by_cases ok : xs.Nodup ∧ xs.length < f
    · have c : #xs.toFinsetᶜ = N - xs.length := by rw [card_compl, List.toFinset_card_of_nodup ok.1, Fintype.card_fin]
      obtain ⟨W, h1, h2⟩ := exists_subset_card_eq (s := xs.toFinsetᶜ) (n := f - xs.length + 1) (by omega)
      have := card_sdiff_add_card_eq_card h1
      obtain ⟨W', h3, h4⟩ := exists_subset_card_eq (s := xs.toFinsetᶜ \ W) (n := f - xs.length + 1) (by omega)
      exact ⟨W, W', fun _ _ => ⟨h1, h3, h2, h4⟩⟩
    · exact ⟨∅, ∅, fun a b => absurd ⟨a, b⟩ ok⟩
  choose W W' hW using pick
  let σ : Fin N → List (Fin N) → Strategy N := fun x xs =>
    if x ∈ W xs then spare (W xs) (W' xs) xs else spare (xs.toFinsetᶜ \ W xs) (W xs) xs
  have each : ∀ D : Design N, Robust D ℓ f (f - ·) → (∀ xs, xs.Nodup → xs.length ≤ f → Quiet D (online σ) xs) ∧
      ∑ j ∈ range f, (f + 1 - j - 2 * (f - j) / (N - j) : ℝ) ≤ mean f (lost D (online σ)) := fun D hD => by
    have one : ∀ xs : List (Fin N), xs.Nodup → xs.length < f → ∀ X V : Finset (Fin N), Disjoint X V → X ⊆ xs.toFinsetᶜ →
        V ⊆ xs.toFinsetᶜ → #V = f - xs.length + 1 → #V ≤ #X → _ := fun xs nd len X V d hX hV c le =>
      spare_stage (X := X) (W := V) (hD.after (S := online σ) len) c le fun s L hL =>
        or_iff_not_imp_left.2 fun no => room d hX hV (hD.lists _ s L hL)
          (disjoint_left.2 fun y hy hy' => no ⟨y, List.mem_toFinset.1 hy', hy⟩)
          (by rw [List.toFinset_card_of_nodup nd]; omega)
    have both := fun xs nd len => And.intro
      (one xs nd len (W xs) (W' xs) (subset_sdiff.1 (hW xs nd len).2.1).2.symm (hW xs nd len).1
        ((hW xs nd len).2.1.trans sdiff_subset) (hW xs nd len).2.2.2 (by rw [(hW xs nd len).2.2.1, (hW xs nd len).2.2.2]))
      (one xs nd len _ (W xs) sdiff_disjoint sdiff_subset (hW xs nd len).1 (hW xs nd len).2.2.1
        (by rw [(hW xs nd len).2.2.1, ← (hW xs nd len).2.2.2]; exact card_le_card (hW xs nd len).2.1))
    refine ⟨quiet_of_nodup fun x xs nd len => ?_, le_trans (le_of_eq (sum_congr rfl fun j hj => ?_))
      (mean_lost (by omega) (fun j => (f + 1 - j) * (N - j) - 2 * (f - j)) fun xs nd len => ?_)⟩
    · simp only [stage, online, σ]
      split_ifs
      · exact (both xs nd len).1.1
      · exact (both xs nd len).2.1
    · have : (N - j : ℝ) ≠ 0 := (sub_pos.2 (Nat.cast_lt.2 (by have := mem_range.1 hj; omega))).ne'
      field_simp
    · obtain ⟨h1, -, h2, h3⟩ := hW xs nd len
      obtain ⟨⟨-, a⟩, -, b⟩ := both xs nd len
      have split := card_sdiff_add_card_eq_card h1
      rw [card_compl, List.toFinset_card_of_nodup nd, Fintype.card_fin] at split
      rw [show ({x | x ∉ xs} : Finset (Fin N)) = xs.toFinsetᶜ by ext; simp, ← sum_sdiff h1,
        sum_congr rfl fun x hx => by rw [stage, online, show σ x xs = _ from if_neg (mem_sdiff.1 hx).2],
        sum_congr (s₁ := W xs) rfl fun x hx => by rw [stage, online, show σ x xs = _ from if_pos hx]]
      rw [h3] at a
      rw [h2] at b
      exact two_classes a b len (by omega)
  refine ⟨σ, fun Ω _ w D hw one hD => ?_⟩
  intro loss
  have low : _ ≤ loss := coins hw one fun ω => (each _ (hD ω)).2
  refine ⟨fun ω => (each _ (hD ω)).1, low, fun e => ⟨le_trans ?_ low, fun e' => le_trans ?_ low, fun e' => le_trans ?_ low⟩⟩
  · rw [slots_real, show (2 * f / 3 : ℝ) = ∑ _j ∈ range f, (2 / 3 : ℝ) by simp; ring, ← sum_sub_distrib]
    refine sum_le_sum fun j hj => ?_
    have hj := mem_range.1 hj
    have lt : (j : ℝ) < f := Nat.cast_lt.2 hj
    have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have : (2 * (f - j) / (N - j) : ℝ) ≤ 2 / 3 := by
      rw [e, div_le_div_iff₀ (by push_cast; linarith) (by norm_num)]
      push_cast
      linarith
    rw [Nat.cast_sub hj.le]
    linarith
  · subst e' e
    norm_num [sum_range_succ]
  · subst e' e
    norm_num [sum_range_succ]
end LowerBounds.Copies.Burned
