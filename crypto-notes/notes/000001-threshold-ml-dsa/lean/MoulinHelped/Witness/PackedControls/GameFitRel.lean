import MoulinHelped.Witness.PackedControls.GameFitCopy
import MoulinHelped.Witness.PackedControls.GameFitFree
import MoulinHelped.Witness.PackedControls.GameFitText
import MoulinHelped.Witness.PackedControls.WalkText
open Common MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.Ablation.Game.Fit
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {t : Task G} (r : ℕ → Broadcast G) (T : Table G) (K : Party G → Party G → PairStreams × PairStreams) (δ : Party G → ℕ → Pair)

def bumpAt (t : Task G) (i : Party G) : ℕ → Party G → Bool → Vals := fun n j b =>
  if n = 2 ∧ j = i ∧ b = false then Pi.single ((count t false).1 - 8) ((1, 0) : Twin) else 0

abbrev Bf (t : Task G) (r : ℕ → Broadcast G) (T : Table G) (K : Party G → Party G → PairStreams × PairStreams) (δ : Party G → ℕ → Pair) (i : Party G)
    (n : ℕ) := Walk.buildS t r T K δ (bumpAt t i) (Walk.saidC t fitCopy) (Walk.textGives t) n
abbrev Bt (t : Task G) (r : ℕ → Broadcast G) (T : Table G) (K : Party G → Party G → PairStreams × PairStreams) (δ : Party G → ℕ → Pair)
    (n : ℕ) := Walk.buildS t r T K δ (fun _ _ _ => 0) (Walk.saidC t textCopy) (Walk.textGives t) n

theorem buildS_zero' (bump : ℕ → Party G → Bool → Vals) (S : Walk.Says G) (Gv : Walk.Gives G) :
    Walk.buildS t r T K δ bump S Gv 0 = (r, Walk.own₀C T K δ) := rfl
theorem buildS_succ' (bump : ℕ → Party G → Bool → Vals) (S : Walk.Says G) (Gv : Walk.Gives G) (n : ℕ) :
    Walk.buildS t r T K δ bump S Gv (n + 1) =
      (Function.update (Walk.buildS t r T K δ bump S Gv n).1 (n + 1)
        (Walk.replyS t r S (Walk.buildS t r T K δ bump S Gv n).1 (Walk.buildS t r T K δ bump S Gv n).2 (n + 1)),
       Walk.fillS t bump S Gv (Function.update (Walk.buildS t r T K δ bump S Gv n).1 (n + 1)
        (Walk.replyS t r S (Walk.buildS t r T K δ bump S Gv n).1 (Walk.buildS t r T K δ bump S Gv n).2 (n + 1)))
        (Walk.buildS t r T K δ bump S Gv n).2 (n + 1)) := rfl
theorem buildS_succ_snd (bump : ℕ → Party G → Bool → Vals) (S : Walk.Says G) (Gv : Walk.Gives G) (n : ℕ) :
    (Walk.buildS t r T K δ bump S Gv (n + 1)).2 =
      Walk.fillS t bump S Gv (Walk.buildS t r T K δ bump S Gv (n + 1)).1 (Walk.buildS t r T K δ bump S Gv n).2 (n + 1) := rfl
theorem fillS_congr {bump bump' : ℕ → Party G → Bool → Vals} {S S' : Walk.Says G} {Gv : Walk.Gives G} {γ : ℕ → Broadcast G}
    {o o' : Party G → PartyState G} {n : ℕ} {j : Party G} (ho : o j = o' j)
    (hd : ∀ b, Walk.dueS S Gv γ o n b j + bump n j b = Walk.dueS S' Gv γ o' n b j + bump' n j b) :
    Walk.fillS t bump S Gv γ o n j = Walk.fillS t bump' S' Gv γ o' n j := by
  unfold Walk.fillS
  rw [ho]
  have e : (fun b i => if i = j then Walk.dueS S Gv γ o n b j + bump n j b else 0) =
      fun b i => if i = j then Walk.dueS S' Gv γ o' n b j + bump' n j b else 0 := by
    funext b i; split_ifs
    · exact hd b
    · rfl
  rw [e]
theorem buildS_audited (bump : ℕ → Party G → Bool → Vals) (S : Walk.Says G) (Gv : Walk.Gives G) :
    ∀ n e, ((Walk.buildS t r T K δ bump S Gv n).1 e).audited = (r e).audited
  | 0, _ => rfl
  | n + 1, e => by
    simp only [Walk.buildS, Function.update]
    split
    · subst_vars; rfl
    · exact buildS_audited bump S Gv n e

theorem hands_congr {n : ℕ} (hk : t.slots ≠ 0) {old old' new new' : Bool → Party G → Vals} {b : Bool} {j : Party G} {x : ℕ}
    (ho : old' b j x = old b j x) (hn : ∀ g, place t b (n + 1) + g = x → x < place t b (n + 2) → new' b j g = new b j g) :
    t.receives n old' new' b j x = t.receives n old new b j x := by
  simp only [Task.receives, if_neg hk]
  split_ifs with h
  · exact hn _ (by omega) h.2
  · exact ho

theorem fit_rel (ok : Ok t) (hr3 : #(r 3).audited = t.audits ∧ (r 3).audited ⊆ range t.candidates) (i : Party G) :
    ∀ n ≤ 16, (Bf t r T K δ i n).1 = (Bt t r T K δ n).1 ∧ (∀ j, j ≠ i → (Bf t r T K δ i n).2 j = (Bt t r T K δ n).2 j) ∧
      OffBlind t i ((Bt t r T K δ n).2 i) ((Bf t r T K δ i n).2 i) ∧
      (2 ≤ n → ((Bf t r T K δ i n).2 i).received false i ((count t false).1 - 8) =
        ((Bt t r T K δ n).2 i).received false i ((count t false).1 - 8) + ((1, 0) : Twin)) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp only [Bf, Bt, buildS_zero']
    exact ⟨trivial, fun _ _ => trivial, ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩, fun h => absurd h (by omega)⟩
  | succ n ih =>
    intro hn
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    have hk : t.slots ≠ 0 := ok.packed
    have ht3 : ∀ γ : ℕ → Broadcast G, (∀ e, (γ e).audited = (r e).audited) → Test t γ 3 := fun γ hγ => by
      rw [test_three, hγ]; exact hr3
    have hs : ∀ (γ : ℕ → Broadcast G) m, m ≤ n + 1 → m ≠ 17 → (∀ e, (γ e).audited = (r e).audited) → ∀ j,
        Walk.saidC t fitCopy γ (Bf t r T K δ i n).2 m j = Walk.saidC t textCopy γ (Bt t r T K δ n).2 m j := by
      intro γ m hm h17 hγ j
      simp only [Walk.saidC, fitCopy, textCopy]
      split_ifs with hj
      · by_cases hji : j = i
        · subst hji
          rw [blindFree shapes G t ok γ j m _ _ (fun _ => ht3 γ hγ) h3, sentAtG_ne t γ j h17]
        · rw [h2 j hji, sentAtG_ne t γ j h17]
      · rfl
    have hγn : ∀ e, ((Bt t r T K δ n).1 e).audited = (r e).audited := buildS_audited r T K δ _ _ _ n
    have hγn1 : ∀ e, ((Bt t r T K δ (n + 1)).1 e).audited = (r e).audited := buildS_audited r T K δ _ _ _ (n + 1)
    have hr : Walk.replyS t r (Walk.saidC t fitCopy) (Bf t r T K δ i n).1 (Bf t r T K δ i n).2 (n + 1) =
        Walk.replyS t r (Walk.saidC t textCopy) (Bt t r T K δ n).1 (Bt t r T K δ n).2 (n + 1) := by
      rw [h1]
      have e1 := funext (hs (Bt t r T K δ n).1 (n + 1) le_rfl (by omega) hγn)
      by_cases h11 : n + 1 = 11
      · have f : ∀ m, 1 ≤ m → m ≤ 3 → Walk.saidC t fitCopy (Bt t r T K δ n).1 (Bf t r T K δ i n).2 m =
            Walk.saidC t textCopy (Bt t r T K δ n).1 (Bt t r T K δ n).2 m := fun m _ hm3 =>
          funext (hs _ m (by omega) (by omega) hγn)
        have ep : Walk.pastS (Walk.saidC t fitCopy) (Bt t r T K δ n).1 (Bf t r T K δ i n).2 =
            Walk.pastS (Walk.saidC t textCopy) (Bt t r T K δ n).1 (Bt t r T K δ n).2 := by
          simp only [Walk.pastS, List.map_cons, List.map_nil, f 1 le_rfl (by omega), f 2 (by omega) (by omega),
            f 3 (by omega) le_rfl]
        simp only [Walk.replyS, e1, ep]
        rw [← h11]; rw [show Walk.saidC t fitCopy (Bt t r T K δ n).1 (Bf t r T K δ i n).2 (n + 1) = _ from e1]
      · simp only [Walk.replyS, e1, h11, if_false]
    have h1' : (Bf t r T K δ i (n + 1)).1 = (Bt t r T K δ (n + 1)).1 := by
      simp only [Bf, Bt] at hr h1 ⊢
      rw [buildS_succ', buildS_succ', hr, h1]
    have hd : n + 1 ≠ 1 → ∀ b j, Walk.dueS (Walk.saidC t fitCopy) (Walk.textGives t) (Bt t r T K δ (n + 1)).1
        (Bf t r T K δ i n).2 (n + 1) b j =
        Walk.dueS (Walk.saidC t textCopy) (Walk.textGives t) (Bt t r T K δ (n + 1)).1 (Bt t r T K δ n).2 (n + 1) b j := by
      intro hn1 b j
      have f : ∀ m, 1 ≤ m → m ≤ n + 1 → Walk.saidC t fitCopy (Bt t r T K δ (n + 1)).1 (Bf t r T K δ i n).2 m =
          Walk.saidC t textCopy (Bt t r T K δ (n + 1)).1 (Bt t r T K δ n).2 m := fun m _ hm =>
        funext (hs _ m hm (by omega) hγn1)
      have hp : ∀ m < 3, m + 1 < n + 1 →
          (Walk.pastS (Walk.saidC t fitCopy) (Bt t r T K δ (n + 1)).1 (Bf t r T K δ i n).2).rounds[m]? =
          (Walk.pastS (Walk.saidC t textCopy) (Bt t r T K δ (n + 1)).1 (Bt t r T K δ n).2).rounds[m]? := by
        intro m hm hmn
        interval_cases m
        · simp only [Walk.pastS, List.map_cons, List.map_nil, List.getElem?_cons_zero, f 1 le_rfl (by omega)]
        · simp only [Walk.pastS, List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
            f 2 (by omega) (by omega)]
        · simp only [Walk.pastS, List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
            f 3 (by omega) (by omega)]
      show Walk.textGives t (Walk.pastS _ _ _) (n + 1) (Walk.saidC t fitCopy _ _ (n + 1)) b j =
        Walk.textGives t (Walk.pastS _ _ _) (n + 1) (Walk.saidC t textCopy _ _ (n + 1)) b j
      rw [f (n + 1) (by omega) le_rfl]
      exact congrFun (congrFun (Walk.gvAlike_text t _ _ (n + 1) _ (by omega) hp) b) j
    have ef : (Bf t r T K δ i (n + 1)).2 = Walk.fillS t (bumpAt t i) (Walk.saidC t fitCopy) (Walk.textGives t)
        (Bt t r T K δ (n + 1)).1 (Bf t r T K δ i n).2 (n + 1) := by
      simp only [Bf, Bt] at h1' ⊢; rw [buildS_succ_snd, h1']
    have et : (Bt t r T K δ (n + 1)).2 = Walk.fillS t (fun _ _ _ => 0) (Walk.saidC t textCopy) (Walk.textGives t)
        (Bt t r T K δ (n + 1)).1 (Bt t r T K δ n).2 (n + 1) := buildS_succ_snd r T K δ _ _ _ n
    have hc4 : 4 ≤ (count t false).1 := by simp only [count, Bool.false_eq_true, if_false]; omega
    refine ⟨h1', fun j hji => ?_, ?_, fun h2n => ?_⟩
    · rw [ef, et]
      by_cases hn1 : n = 0
      · subst hn1; simp only [Walk.fillS, zero_add, Nat.sub_self, Task.hands_zero, h2 j hji]
      · refine fillS_congr (h2 j hji) fun b => ?_
        rw [hd (by omega) b j]
        simp only [bumpAt, show ¬ (n + 1 = 2 ∧ j = i ∧ b = false) from fun h => hji h.2.1, if_false]
    · rw [ef, et]
      refine ⟨h3.1, h3.2.1, ?_, fun j x hx => ?_⟩
      · funext j' x
        simp only [Walk.fillS, Nat.add_sub_cancel]
        refine hands_congr hk (congrFun (congrFun h3.2.2.1 j') x) fun g hg hx2 => ?_
        split_ifs with hij
        · by_cases hn1 : n = 0
          · subst hn1; exfalso; rw [place_two] at hx2; omega
          · rw [hd (by omega) true i]; simp [bumpAt]
        · rfl
      · simp only [Walk.fillS, Nat.add_sub_cancel]
        refine hands_congr hk (h3.2.2.2 j x hx) fun g hg hx2 => ?_
        split_ifs with hij
        · subst hij
          by_cases hn1 : n = 0
          · subst hn1; exfalso; rw [place_two] at hx2; omega
          · rw [hd (by omega) false j]
            congr 1
            simp only [bumpAt]
            split_ifs with hb
            · obtain ⟨h2', -, -⟩ := hb
              have hp2 : place t false (n + 1) = 0 := by rw [show n + 1 = 2 by omega]; exact place_two
              by_cases hgc : g = (count t false).1 - 8
              · exact absurd ⟨rfl, by omega, by omega⟩ hx
              · simp [Pi.single_apply, hgc]
            · rfl
        · rfl
    · rw [ef, et]
      simp only [Walk.fillS, Nat.add_sub_cancel]
      by_cases hn2 : n + 1 = 2
      · obtain rfl : n = 1 := by omega
        have hg : (count t false).1 - 8 < gives t false (1 + 1) := by
          rw [show gives t false (1 + 1) = (count t false).1 from if_pos rfl]; omega
        have hp : place t false (1 + 1) + ((count t false).1 - 8) = (count t false).1 - 8 := by
          rw [show place t false (1 + 1) = 0 from place_two]; omega
        rw [← hp, hands_at hk hg, hands_at hk hg]
        simp only [if_true]
        rw [hd (by omega) false i]
        simp [bumpAt, Pi.single_apply]
      · have hx : (count t false).1 - 8 < place t false (n + 1) := by
          have h3p : place t false 3 = (count t false).1 := place_three
          have := place_le_of (t := t) (b := false) (show 3 ≤ n + 1 by omega)
          omega
        rw [hands_keep hk (.inl hx), hands_keep hk (.inl hx)]
        exact h4 (by omega)
end MoulinHelped.Packed.Ablation.Game.Fit
