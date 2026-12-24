import Refine.Freshet.Proof.Progress.Poly
import Refine.QuorumLock.Proof.Choice
import QuorumLock.Proof.Opening.Search
/-! # What a call to open gives -/
noncomputable section
namespace Refine.Freshet.Progress
open Common Rust Spec Classical _root_.QuorumLock.Opening
open Refine.QuorumLock (turns trim trims loops turns_subset trim_subset card_le)
variable {O : Oracles} {s : Setting}

theorem parties_nodup : s.parties.Nodup := List.nodup_range' 1
theorem card_parties {A : Finset (Fin s.n)} {l : List ℕ} (hl : l.Nodup) (sub : l ⊆ s.parties) (h : ∀ j, j ∈ A ↔ j.val + 1 ∈ l) :
    A.card = l.length := by
  rw [← List.toFinset_card_of_nodup hl,
    ← Finset.card_image_of_injective A (f := fun j => j.val + 1) fun a b e => Fin.ext (Nat.succ_injective e)]
  refine congrArg _ (Finset.ext fun i => ?_)
  rw [Finset.mem_image, List.mem_toFinset]
  refine ⟨fun ⟨j, a, e⟩ => e ▸ (h j).1 a, fun a => ?_⟩
  obtain ⟨h1, h2⟩ := mem_parties.1 (sub a)
  have e : i - 1 + 1 = i := by omega
  exact ⟨⟨i - 1, by omega⟩, (h _).2 (e.symm ▸ a), e⟩

variable [Lock] {x : Tally} {c : Fin s.t → Fin (s.f + 1) → F} {corrupt : List ℕ}
theorem passes_has {i : ℕ} {p : List F} (h : x.Passes O i p) : x.Has i := by
  obtain ⟨b, hb, -⟩ := h
  rw [Tally.Has, Option.mem_def.1 hb]; rfl
theorem mem_present {i : ℕ} : i ∈ x.present s ↔ i ∈ s.parties ∧ x.Has i := by simp [Tally.present]
theorem guess_ne (x : Tally) (J : List ℕ) : x.guess s J ≠ [] := List.ne_nil_of_length_pos (by rw [guess_length]; omega)

theorem search_opened (h : (x.search O s).opened ≠ []) : ∃ J ∈ x.plan O s, x.Keeps O s J ∧ (x.search O s).opened = x.guess s J := by
  simp only [Tally.search] at h ⊢
  cases e : (x.plan O s)[(x.plan O s).findIdx (x.Keeps O s)]? with
  | none => rw [e] at h; exact absurd rfl h
  | some J =>
    obtain ⟨k, rfl⟩ := List.getElem?_eq_some_iff.1 e
    exact ⟨_, List.getElem_mem _, of_decide_eq_true (List.findIdx_getElem (w := k)), rfl⟩
theorem search_opens (h : ∃ J ∈ x.plan O s, x.Keeps O s J) : (x.search O s).opened ≠ [] := by
  obtain ⟨J, a, k⟩ := h
  have := List.findIdx_lt_length_of_exists (p := (x.Keeps O s ·)) ⟨J, a, decide_eq_true k⟩
  simp only [Tally.search]
  rw [List.getElem?_eq_getElem this]
  exact guess_ne _ _

/-- The call keeps the ballots. -/
theorem open_keeps (x : Tally) (order : List ℕ) : (x.open O s order).lock = x.lock ∧ (x.open O s order).dig = x.dig ∧
    (x.open O s order).ballots = x.ballots := by
  simp only [Tally.open]
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩
/-- What a call opens is the polynomial of a tested set that is kept. -/
theorem open_opened {order : List ℕ} (h0 : x.opened = []) (h : (x.open O s order).opened ≠ []) :
    ∃ J ∈ firstOf x.Has s.t order :: x.plan O s, x.Keeps O s J ∧ (x.open O s order).opened = x.guess s J := by
  simp only [Tally.open] at h ⊢
  split_ifs at h ⊢ with h1 h2 h3
  · exact absurd h0 h
  · exact ⟨_, List.mem_cons_self, h3, rfl⟩
  · obtain ⟨J, a, k⟩ := search_opened h
    exact ⟨J, List.mem_cons_of_mem _ a, k⟩
  · obtain ⟨J, a, k⟩ := search_opened h
    exact ⟨J, List.mem_cons_of_mem _ a, k⟩
theorem open_opens {order : List ℕ} (h0 : x.opened = []) (ht : s.t ≤ (x.present s).length) (h : ∃ J ∈ x.plan O s, x.Keeps O s J) :
    (x.open O s order).opened ≠ [] := by
  simp only [Tally.open]
  split_ifs with h1 h2 h3
  · exact absurd h1 (by simp [h0, ht])
  · exact guess_ne _ _
  · exact search_opens h
  · exact search_opens h
theorem open_tests (x : Tally) (order : List ℕ) : (x.open O s order).tests ≤ x.tests + 1 + (x.plan O s).length := by
  simp only [Tally.open]
  split_ifs
  · omega
  · exact Nat.le_add_right ..
  · exact Nat.add_le_add_left (min_le_right ..) _
  · exact Nat.add_le_add (Nat.le_succ _) (min_le_right ..)
theorem open_fits {order J : List ℕ} (h : (x.open O s order).opened = x.guess s J) (i : ℕ) :
    (x.open O s order).Fits O i ↔ x.Passes O i (x.guess s J) := by
  obtain ⟨e1, e2, e3⟩ := open_keeps (O := O) (s := s) x order
  simp only [Tally.Fits, Tally.Passes, Tally.ballot, h, e1, e2, e3, guess_ne, ne_eq, not_false_eq_true, true_and]

/-- A kept polynomial is true, if checks outside the corrupt set pass only at true values. -/
theorem kept_true (hs : s.Ok) {J : List ℕ} (k : x.Keeps O s J) (hc : corrupt.length ≤ s.f)
    (h : ∀ i ∈ s.parties, i ∉ corrupt → x.Passes O i (x.guess s J) → valueAt (x.guess s J) i = lockAt s c 0 i) (a : ℕ) :
    valueAt (x.guess s J) a = lockAt s c 0 a := by
  let S := s.parties.filter fun i => i ∉ corrupt ∧ x.Passes O i (x.guess s J)
  have : s.parties.filter (x.Passes O · (x.guess s J)) ⊆ S ++ corrupt := fun i hi => by
    by_cases e : i ∈ corrupt <;> simp_all [S]
  have := (List.subperm_of_subset (parties_nodup.filter _) this).length_le
  have := hs.sizes
  rw [Tally.Keeps] at k
  refine true_of_many hs (guess_length ..) c (S := S) (parties_nodup.filter _) (List.filter_sublist.subset)
    (by rw [List.length_append] at *; omega) (fun i hi => ?_) a
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hi
  exact h i h1 (of_decide_eq_true h2).1 (of_decide_eq_true h2).2

theorem opensTrue' (O : Oracles) (s : Setting) : OpensTrue O s := by
  intro x c corrupt order hs h0 y hc hy h
  obtain ⟨J, -, k, e⟩ := open_opened h0 hy
  refine ⟨k.trans_eq (congrArg _ (List.filter_congr fun i _ => decide_eq_decide.2 (open_fits e i).symm)), fun a => ?_⟩
  rw [e] at h ⊢
  exact kept_true hs k hc (fun i _ n p => h i n ((open_fits e i).2 p)) a

/-- The plan is short, and one of its sets holds true rows alone. -/
theorem plan_finds (hs : s.Ok) (hc : corrupt.length ≤ s.f) (ht : s.t ≤ ((x.present s).filter (· ∉ corrupt)).length)
    (casts : ∀ i ∈ (x.present s).filter (· ∉ corrupt), Casts O s x c i)
    (tags : ∀ j ∈ x.present s, ¬ TrueRow s x c j →
      (((x.present s).filter (· ∉ corrupt)).filter fun i => ¬ x.Refuses O i j).length + (s.f / 2 + 1) ≤ s.t) :
    (x.plan O s).length ≤ (s.f + 1) / 2 + 1 ∧
      ∃ J ∈ x.plan O s, J.Nodup ∧ J ⊆ s.parties ∧ J.length = s.t ∧ ∀ j ∈ J, TrueRow s x c j := by
  obtain ⟨-, -, -, -, hn, -⟩ := hs.sizes
  let R (i j : Fin s.n) := x.Refuses O (i + 1) (j + 1)
  let W : Finset (Fin s.n) := Finset.univ.filter fun i => x.Has (i + 1)
  let B : Finset (Fin s.n) := Finset.univ.filter fun i => i.val + 1 ∈ corrupt
  have party (i : Fin s.n) : i.val + 1 ∈ s.parties := mem_parties.2 ⟨by omega, i.isLt⟩
  have nd : (x.present s).Nodup := parties_nodup.filter _
  have sub : x.present s ⊆ s.parties := List.filter_sublist.subset
  have cast (i : Fin s.n) (h1 : x.Has (i + 1)) (h2 : i ∉ B) : Casts O s x c (i + 1) :=
    casts _ (by simpa [mem_present, party, h1, B] using h2)
  have w : Premises R s.t (s.f / 2 + 1) W B (fun j => x.Has (j + 1) ∧ ¬ TrueRow s x c (j + 1)) s.f := by
    refine ⟨?_, (card_le W).trans hn.ge, ?_, fun j hj ⟨h1, h2⟩ => h2 (cast j h1 hj).1, ?_, fun j _ ⟨h1, h2⟩ => ?_⟩
    · rw [card_parties (l := s.parties.filter (· ∈ corrupt)) (parties_nodup.filter _) List.filter_sublist.subset
        fun j => by simp [B, party]]
      exact (List.subperm_of_subset (parties_nodup.filter _) fun i hi => by simp_all).length_le.trans hc
    · rwa [card_parties (nd.filter (· ∉ corrupt)) (List.Subset.trans List.filter_sublist.subset sub) fun j => by simp [B, W, party, mem_present]]
    · rintro i j hi hj ⟨b, hb, r, hr, ne⟩
      obtain ⟨-, b', hb', -, e⟩ := cast i (by rw [Tally.Has, Option.mem_def.1 hb]; rfl) hi
      obtain ⟨r', hr', e'⟩ := not_not.1 (not_and.1 hj (by rw [Tally.Has, Option.mem_def.1 hr]; rfl))
      obtain rfl := Option.mem_unique hb hb'
      obtain rfl := Option.mem_unique hr hr'
      exact ne (by rw [e _ (party j), e', valueAt_row])
    · rw [card_parties ((nd.filter (· ∉ corrupt)).filter fun i => ¬ x.Refuses O i (j + 1))
        (List.Subset.trans (List.filter_sublist.trans List.filter_sublist).subset sub) fun i => by
          simp only [B, W, R, party, mem_present, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, List.mem_filter, true_and,
            decide_eq_true_eq]]
      exact tags _ (mem_present.2 ⟨party j, h1⟩) h2
  have k := trims (R := R) (T := s.t) s.n W (card_le _)
  have lp := loops (R := R) (T := s.t) (ρ := s.f / 2 + 1) s.n (trim R s.t s.n W) (card_le _)
  obtain ⟨J, a, card, good⟩ := loop_good w (by omega) lp (trim_good w ⟨Finset.sdiff_subset, subset_rfl⟩ k.1) k.2
  have room := card_le (trim R s.t s.n W)
  refine ⟨?_, _, List.mem_map_of_mem a, parties_nodup.filter _, List.filter_sublist.subset, ?_, fun j hj => ?_⟩
  · rw [Tally.plan, List.length_map]
    rcases loop_len lp k.2 with h | h
    exacts [h.trans (by omega), Nat.le_of_add_le_add_right (b := s.t + (s.f / 2 + 1)) ((Nat.add_assoc ..).ge.trans (h.trans (by omega)))]
  · rw [← card]
    refine (card_parties (parties_nodup.filter _) List.filter_sublist.subset fun j => ?_).symm
    simp [party, Fin.val_inj]
  · obtain ⟨i, hi, rfl⟩ := of_decide_eq_true (List.mem_filter.1 hj).2
    exact not_not.1 (not_and.1 (good i hi) (Finset.mem_filter.1 (trim_subset _ _ (turns_subset _ _ J a hi))).2)

theorem opens' (O : Oracles) (s : Setting) : Opens O s := by
  intro x c corrupt order hs h0 honest hc ht casts tags checks _ _ y
  obtain ⟨len, J, a, nd, sub, hl, rows⟩ := plan_finds hs hc ht casts tags
  have kept : x.Keeps O s J := by
    refine ht.trans (List.subperm_of_subset ((parties_nodup.filter _).filter _) fun i hi => ?_).length_le
    obtain ⟨-, b, hb, e, -⟩ := casts i hi
    exact List.mem_filter.2 ⟨(mem_present.1 (List.mem_filter.1 hi).1).1,
      decide_eq_true ⟨b, hb, by rw [guess_true hs nd sub hl.ge rows, e]⟩⟩
  obtain ⟨K, m, k, e⟩ := open_opened h0 (open_opens (order := order) h0 (ht.trans (List.length_filter_le ..)) ⟨J, a, kept⟩)
  have := open_tests (O := O) (s := s) x order
  refine ⟨by rw [e, guess_length], fun i => ?_, this.trans (by omega)⟩
  rw [e]
  exact kept_true hs k hc (fun i h1 h2 p => checks K m i
    (List.mem_filter.2 ⟨mem_present.2 ⟨h1, passes_has p⟩, decide_eq_true h2⟩) p) i

end Refine.Freshet.Progress
