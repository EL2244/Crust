import MoulinMajority.Proof.Selection.PickSpec
open MoulinMajority.Check
noncomputable section
namespace MoulinMajority.Packed.Bound
open Classical Finset
variable {G : Setup} {ρ : ℕ}

theorem pick_prefix {p : Selector G} {z : Search G} {W : List (Party G)} (h : (p.pick ρ z).2 = some W) :
    W <+: (p.pick ρ z).1.allowed ∧ (p.pick ρ z).1.allowed.Nodup ∧ (p.pick ρ z).1.allowed.Pairwise (· ≤ ·) ∧
      ∀ i ∈ (p.pick ρ z).1.allowed, i ∈ G.members ρ := by
  obtain ⟨j, U, -, -, hp1, hS⟩ := pick_spec h
  rw [hp1]; dsimp only
  refine ⟨?_, Finset.sort_nodup _ _, Finset.pairwise_sort _ _, fun i hi => (mem_sdiff.1 ((Finset.mem_sort _).1 hi)).1⟩
  rw [hS]; split_ifs
  · exact List.prefix_refl _
  · exact List.take_prefix _ _

theorem prefix_take_of {α : Type} {l W : List α} (h : W <+: l) {n : ℕ} (hn : W.length ≤ n) : W <+: l.take n := by
  have e : (l.take n).take W.length = W := by rw [List.take_take, min_eq_left hn, ← List.prefix_iff_eq_take.1 h]
  rw [← e]; exact List.take_prefix _ _

theorem widen_between (q : Selector G) {W : List (Party G)} (h : W <+: q.allowed) :
    W <+: (q.widen ρ W).1 ∧ (q.widen ρ W).1 <+: q.allowed := by
  unfold Selector.widen; dsimp only
  split_ifs
  · exact ⟨List.prefix_refl _, h⟩
  · exact ⟨prefix_take_of h (le_max_left _ _), List.take_prefix _ _⟩

theorem per_per {m : ℕ} (hm : 2 ≤ m) : 2 ≤ ceilDiv 256 (ceilDiv 256 m) ∧ ceilDiv 256 (ceilDiv 256 m) ≤ m := by
  unfold ceilDiv
  have hd := Nat.div_add_mod (256 + m - 1) m
  have hr := Nat.mod_lt (256 + m - 1) (by omega : m > 0)
  set c := (256 + m - 1) / m with hc
  have hc129 : c < 129 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
  have hc0 : 0 < c := Nat.div_pos (by omega) (by omega)
  refine ⟨(Nat.le_div_iff_mul_le hc0).2 (by omega), Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hc0).2 ?_)⟩
  rw [Nat.succ_mul]; omega

theorem widen_cases (q : Selector G) (W : List (Party G)) : q.widen ρ W = (W, 0, 0) ∨ ∃ k,
    q.widen ρ W = (q.allowed.take (max W.length (2 * (G.f ρ + k) - 1)), k, W.length) ∧ 2 ≤ k ∧
      2 * (G.f ρ + k) - 1 ≤ q.allowed.length := by
  unfold Selector.widen; dsimp only
  split_ifs with hc
  · exact Or.inl rfl
  · right
    simp only [not_or, not_lt] at hc
    obtain ⟨h2, h3⟩ := per_per hc.2
    exact ⟨_, rfl, h2, by omega⟩

theorem min_cons {i : Party G} {l : List (Party G)} (h : (i :: l).Pairwise (· ≤ ·)) : (i :: l).toFinset.min = i := by
  rw [List.toFinset_cons, Finset.min_insert]
  exact min_eq_left (Finset.le_min fun a ha => WithTop.coe_le_coe.2 ((List.pairwise_cons.1 h).1 a (List.mem_toFinset.1 ha)))

theorem widen_least (q : Selector G) {W : List (Party G)} (hW : W ≠ []) (hWA : W <+: q.allowed)
    (hpw : q.allowed.Pairwise (· ≤ ·)) : (q.widen ρ W).1.toFinset.min = W.toFinset.min := by
  obtain ⟨hWS, hSA⟩ := widen_between (ρ := ρ) q hWA
  have hSpw := hpw.sublist hSA.sublist
  obtain ⟨a, W', rfl⟩ := List.exists_cons_of_ne_nil hW
  obtain ⟨T, hT⟩ := hWS
  rw [← hT, List.cons_append] at hSpw ⊢
  rw [min_cons hSpw, min_cons (hSpw.sublist ((List.sublist_append_left W' T).cons_cons a))]

theorem widen_keepers (q : Selector G) {W : List (Party G)} (key : KeyInfo) (K : ℕ) (hWA : W <+: q.allowed)
    (hnd : q.allowed.Nodup) (hpw : q.allowed.Pairwise (· ≤ ·)) :
    (Task.batch (q.widen ρ W).1.toFinset key ⟨K, (q.widen ρ W).2.1, (q.widen ρ W).2.2⟩).signers = W.toFinset := by
  obtain ⟨hWS, hSA⟩ := widen_between (ρ := ρ) q hWA
  have hsort := (List.toFinset_sort (· ≤ ·) (hnd.sublist hSA.sublist)).2 (hpw.sublist hSA.sublist)
  have e : (q.widen ρ W).1.take W.length = W := (List.prefix_iff_eq_take.1 hWS).symm
  rcases widen_cases (ρ := ρ) q W with hx | ⟨k, hx, hk2, -⟩
  · rw [hx]; rfl
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [hx] at hsort e ⊢
    simp only [Task.signers]
    rw [hsort, e]

theorem widen_ok (q : Selector G) {W : List (Party G)} {key : KeyInfo} {K : ℕ} (hWA : W <+: q.allowed)
    (hnd : q.allowed.Nodup) (hon : ∀ i ∈ q.allowed, i ∈ G.members key.committee) (hok : (Task.batch W.toFinset key K).Ok) :
    (Task.batch (q.widen key.committee W).1.toFinset key
      ⟨K, (q.widen key.committee W).2.1, (q.widen key.committee W).2.2⟩).Ok := by
  obtain ⟨hWS, hSA⟩ := widen_between (ρ := key.committee) q hWA
  have hSnd : (q.widen key.committee W).1.Nodup := hnd.sublist hSA.sublist
  have hWnd : W.Nodup := hSnd.sublist hWS.sublist
  have hWl := hWS.length_le
  have hSc := List.toFinset_card_of_nodup hSnd
  have hWc := List.toFinset_card_of_nodup hWnd
  rcases widen_cases (ρ := key.committee) q W with hx | ⟨k, hx, hk2, hklen⟩
  · rw [hx]; exact hok
  · simp only [hx] at hSc hSA hWS hWl ⊢
    simp only [Task.Ok, Task.parties, Task.committee, Task.f] at hok ⊢
    obtain ⟨-, ⟨i, hi⟩, ht, hK4, hK32, hKd, -⟩ := hok
    refine ⟨fun j hj => hon j (hSA.subset (List.mem_toFinset.1 hj)),
      ⟨i, List.mem_toFinset.2 (hWS.subset (List.mem_toFinset.1 hi))⟩, by omega, hK4, hK32, hKd,
      Or.inr ⟨hk2, ?_, by omega, by omega⟩⟩
    rw [hSc, List.length_take]; omega

theorem widen_task {p : Selector G} {z : Search G} {key : KeyInfo} {W : List (Party G)} {K : ℕ}
    (h : (p.pick key.committee z).2 = some W) (hok : (Task.batch W.toFinset key K).Ok) :
    (Task.batch ((p.pick key.committee z).1.widen key.committee W).1.toFinset key
        ⟨K, ((p.pick key.committee z).1.widen key.committee W).2.1, ((p.pick key.committee z).1.widen key.committee W).2.2⟩).Ok ∧
      (Task.batch ((p.pick key.committee z).1.widen key.committee W).1.toFinset key
        ⟨K, ((p.pick key.committee z).1.widen key.committee W).2.1, ((p.pick key.committee z).1.widen key.committee W).2.2⟩).signers =
        W.toFinset ∧
      ((p.pick key.committee z).1.widen key.committee W).1.toFinset.min = W.toFinset.min := by
  obtain ⟨hWA, hnd, hpw, hon⟩ := pick_prefix h
  have hW : W ≠ [] := by
    rintro rfl
    obtain ⟨-, ⟨i, hi⟩, -⟩ := hok
    simp [Task.parties] at hi
  exact ⟨widen_ok _ hWA hnd hon hok, widen_keepers _ key K hWA hnd hpw, widen_least _ hW hWA hpw⟩
end MoulinMajority.Packed.Bound
