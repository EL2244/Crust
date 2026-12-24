import Freshet.Dealing.Proof.Bare
import Common.Tools.OracleTable
/-! # The tables of the two games across the second layer

The table of the game with no name in the digests and that of the views game agree, but that a block's digest stands at
the renamed input (`Tabs`). A call at another point keeps this for sure, and so does a call of a block's digest. A fresh
`tab` keeps it unless it is in use, as an earlier `tab` or in front of an earlier input of a block's digest. -/
set_option exponentiation.threshold 600
noncomputable section
namespace Freshet.Dealing.Naming
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting} {α : Type}
abbrev TV (G : Setting) := (z : Views.Point G.views) → Option z.Ans
abbrev roV : (z : Views.Point G.views) → TV G → PMF (z.Ans × TV G) := ro Views.Point.law
abbrev digestAt (G : Setting) (x : Bytes) : Views.Point G.views := .g (.digest x)
abbrev tableAt (extra : Bytes) (ents : Ents G) : Views.Point G.views := .g (.table extra ents)
/-- The digests of blocks and of tables. -/
def marked : Views.Point G.views → Bool | .g (.digest _) => true | .g (.table ..) => true | _ => false

/-! ## The map of inputs -/
theorem namedInput_tab (names : Bytes → ℕ) (d : Dig) (M : Bytes) :
    namedInput names (List.ofFn d ++ M) = List.ofFn d ++ Names.named (names (List.ofFn d)) M := by
  have h : (List.ofFn d).length = 64 := List.length_ofFn
  rw [namedInput, if_neg (by rw [List.length_append, h]; omega), List.take_left' h, List.drop_left' h]
theorem namedInput_take (names : Bytes → ℕ) (x : Bytes) : (namedInput names x).take 64 = x.take 64 := by
  unfold namedInput
  split_ifs with h
  · rfl
  · exact List.take_left' (by rw [List.length_take]; omega)
theorem namedInput_short (names : Bytes → ℕ) (x : Bytes) : (namedInput names x).length < 64 ↔ x.length < 64 := by
  unfold namedInput
  split_ifs with h
  · rfl
  · rw [List.length_append, List.length_take]; omega
theorem namedInput_inj {names : Bytes → ℕ} {x y : Bytes} (e : namedInput names x = namedInput names y) : x = y := by
  have h1 : x.take 64 = y.take 64 := by rw [← namedInput_take names x, e, namedInput_take]
  have h2 : x.length < 64 ↔ y.length < 64 := by rw [← namedInput_short names x, e, namedInput_short]
  unfold namedInput at e
  by_cases h : x.length < 64
  · rwa [if_pos h, if_pos (h2.1 h)] at e
  · rw [if_neg h, if_neg (mt h2.2 h), h1] at e
    rw [← List.take_append_drop 64 x, h1, (Names.named_inj (List.append_cancel_left e)).2, List.take_append_drop]
theorem namedInput_congr {names names' : Bytes → ℕ} {x : Bytes} (h : names' (x.take 64) = names (x.take 64)) :
    namedInput names' x = namedInput names x := by rw [namedInput, namedInput, h]

/-! ## The relation -/
/-- The values of 64 bytes in use: in front of an input of a block's digest, or as a `tab`. -/
def Used (T : TV G) : Set Dig :=
  {d | (∃ x, T (digestAt G x) ≠ none ∧ x.take 64 = List.ofFn d) ∨ ∃ extra ents, T (tableAt extra ents) = some d}
/-- The two tables, with `m` of `n` draws of digests left. -/
structure Tabs (n m : ℕ) (names : Bytes → ℕ) (T T' : TV G) : Prop where
  off : ∀ z, (∀ x, z ≠ digestAt G x) → T z = T' z
  dig : ∀ x, T (digestAt G x) = T' (digestAt G (namedInput names x))
  only : ∀ y, T' (digestAt G y) ≠ none → ∃ x, T (digestAt G x) ≠ none ∧ y = namedInput names x
  noted : ∀ extra ents tab, T (tableAt extra ents) = some tab → names (List.ofFn tab) = G.owner ents
  size : (Used T).encard + m ≤ n

variable {n m : ℕ} {names : Bytes → ℕ} {T T' : TV G}
theorem Tabs.mono (h : Tabs n m names T T') {m' : ℕ} (l : m' ≤ m) : Tabs n m' names T T' :=
  ⟨h.off, h.dig, h.only, h.noted, le_trans (by gcongr) h.size⟩
theorem size_step {S S' : Set Dig} (h : S.encard + m ≤ n) (hm : 1 ≤ m) {A : Set Dig} (hA : A.Subsingleton) (e : S' ⊆ S ∪ A) :
    S'.encard + (m - 1 : ℕ) ≤ n := by
  refine le_trans ?_ h
  calc S'.encard + (m - 1 : ℕ) ≤ S.encard + 1 + (m - 1 : ℕ) := by
        gcongr
        exact (Set.encard_le_encard e).trans ((Set.encard_union_le _ _).trans (by gcongr; exact Set.encard_le_one_iff_subsingleton.2 hA))
    _ = S.encard + m := by rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' hm]

/-- **A call at another point.** -/
theorem call_quiet (h : Tabs n m names T T') (z : Views.Point G.views) (hz : marked z = false) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Tabs n m names r.2 r'.2 ∧ Used r.2 = Used T) 1 0 (roV z T) (roV z T') := by
  have n1 : ∀ x, digestAt G x ≠ z := fun x e => by subst e; cases hz
  have n2 : ∀ extra ents, tableAt extra ents ≠ z := fun _ _ e => by subst e; cases hz
  have e := h.off z fun x c => n1 x c.symm
  rcases hT : T z with _ | v
  · rw [roV, ro_none _ hT, ro_none _ (e ▸ hT)]
    refine Coupled.map ((Coupled.refl _).mono (fun v v' c => ?_) le_rfl le_rfl)
    subst c
    have u : Used (update T z (some v)) = Used T := by
      ext d; simp only [Used, Set.mem_ofPred_eq, update_of_ne (n1 _), update_of_ne (n2 _ _)]
    refine ⟨rfl, ⟨fun y hy => ?_, fun x => ?_, fun y => ?_, fun extra ents tab => ?_, by rw [u]; exact h.size⟩, u⟩
    · by_cases c : y = z
      · subst c; simp only [update_self]
      · simp only [update_of_ne c]; exact h.off y hy
    · simp only [update_of_ne (n1 _)]; exact h.dig x
    · simp only [update_of_ne (n1 _)]; exact h.only y
    · simp only [update_of_ne (n2 _ _)]; exact h.noted extra ents tab
  · rw [roV, ro_some _ hT, ro_some _ (e ▸ hT)]
    exact Coupled.pure ⟨rfl, h, rfl⟩
/-- **A program that calls neither digest.** -/
theorem run_quiet (h : Tabs n m names T T') {p : Views.O G.views α} (hp : p.Calls marked 0) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Tabs n m names r.2 r'.2 ∧ Used r.2 = Used T) 1 0 (lawWith roV p T) (lawWith roV p T') := by
  have := Coupled.run (h := roV) (h' := roV) (Inv := fun k U U' => k = 0 ∧ Tabs n m names U U' ∧ Used U = Used T)
    (c := fun z => (marked z).toNat) (κ := 1) (δ := 0) le_rfl (fun z U U' k hk i => by
      obtain ⟨rfl, i1, i2⟩ := i
      have hz : marked z = false := by cases e : marked z <;> simp_all
      exact (call_quiet i1 z hz).mono (fun r r' e => ⟨e.1, Nat.zero_sub _, e.2.1, e.2.2.trans i2⟩) (by simp) (by simp))
    (Prog.Spent.of_calls hp) (s := T) (t := T') ⟨rfl, h, rfl⟩
  exact this.mono (fun r r' ⟨e, _, i⟩ => ⟨e, i.2⟩) (by simp) (by simp)

/-- **A call of a block's digest.** -/
theorem call_digest (h : Tabs n m names T T') (hm : 1 ≤ m) (x : Bytes) :
    Coupled (fun (r r' : Dig × TV G) => r.1 = r'.1 ∧ Tabs n (m - 1) names r.2 r'.2 ∧ Used T ⊆ Used r.2) 1 0
      (roV (digestAt G x) T) (roV (digestAt G (namedInput names x)) T') := by
  have e := h.dig x
  have n2 : ∀ y extra ents, tableAt extra ents ≠ digestAt G y := fun _ _ _ e => by cases e
  have ne : ∀ {y y'}, y ≠ y' → digestAt G y ≠ digestAt G y' := fun c e => c (by cases e; rfl)
  rcases hT : T (digestAt G x) with _ | v
  · rw [roV, ro_none _ hT, ro_none _ (e ▸ hT)]
    refine Coupled.map ((Coupled.refl (unif Dig)).mono (fun v v' c => ?_) le_rfl le_rfl)
    subst c
    have grow : ∀ y, T (digestAt G y) ≠ none → update T (digestAt G x) (some v) (digestAt G y) ≠ none := fun y c => by
      by_cases e : y = x
      · subst e; simp
      · rwa [update_of_ne (ne e)]
    refine ⟨rfl, ⟨fun y hy => ?_, fun y => ?_, fun y c => ?_, fun extra ents tab => ?_, ?_⟩, fun d c => ?_⟩
    · simp only [update_of_ne (hy _)]; exact h.off y hy
    · by_cases c : y = x
      · subst c; simp only [update_self]
      · simp only [update_of_ne (ne c), update_of_ne (ne fun e => c (namedInput_inj e))]; exact h.dig y
    · by_cases c' : y = namedInput names x
      · exact ⟨x, by simp, c'⟩
      · simp only [update_of_ne (ne c')] at c
        obtain ⟨x', e1, e2⟩ := h.only y c
        exact ⟨x', grow x' e1, e2⟩
    · simp only [update_of_ne (n2 _ _ _)]; exact h.noted extra ents tab
    · refine size_step h.size hm (A := {d | x.take 64 = List.ofFn d})
        (fun d c d' c' => List.ofFn_injective (c.symm.trans c')) ?_
      rintro d (⟨y, e1, e2⟩ | ⟨extra, ents, e1⟩)
      · by_cases c : y = x
        · exact .inr (c ▸ e2)
        · simp only [update_of_ne (ne c)] at e1; exact .inl (.inl ⟨y, e1, e2⟩)
      · simp only [update_of_ne (n2 _ _ _)] at e1; exact .inl (.inr ⟨extra, ents, e1⟩)
    · rcases c with ⟨y, e1, e2⟩ | ⟨extra, ents, e1⟩
      · exact .inl ⟨y, grow y e1, e2⟩
      · exact .inr ⟨extra, ents, by simp only [update_of_ne (n2 _ _ _)]; exact e1⟩
  · rw [roV, ro_some _ hT, ro_some _ (e ▸ hT)]
    exact Coupled.pure ⟨rfl, h.mono (Nat.sub_le _ _), fun _ c => c⟩

/-- What a call of a table's digest gives: related tables under the new names, which keep those of the values in use. -/
structure Noted (n m : ℕ) (names : Bytes → ℕ) (T : TV G) (ents : Ents G) (r r' : Dig × TV G) : Prop where
  same : r.1 = r'.1
  tabs : Tabs n m (update names (List.ofFn r.1) (G.owner ents)) r.2 r'.2
  sub : Used T ⊆ Used r.2
  mem : r.1 ∈ Used r.2
  keep : ∀ d ∈ Used T, update names (List.ofFn r.1) (G.owner ents) (List.ofFn d) = names (List.ofFn d)
theorem unif_dig (d : Dig) : unif Dig d ≤ 1 / 2 ^ 512 := by
  rw [PMF.uniformOfFintype_apply, one_div]
  refine le_of_eq (congrArg _ ?_)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  norm_num
/-- **A call of a table's digest.** -/
theorem call_table (h : Tabs n m names T T') (hm : 1 ≤ m) (extra : Bytes) (ents : Ents G) :
    Coupled (Noted n (m - 1) names T ents) 1 (n * (1 / 2 ^ 512)) (roV (tableAt extra ents) T) (roV (tableAt extra ents) T') := by
  have n2 : ∀ y, digestAt G y ≠ tableAt extra ents := fun _ e => by cases e
  have e := h.off (tableAt extra ents) fun x c => n2 x c.symm
  rcases hT : T (tableAt extra ents) with _ | v
  swap
  · rw [roV, ro_some _ hT, ro_some _ (e ▸ hT)]
    have u : update names (List.ofFn v) (G.owner ents) = names := update_eq_self_iff.2 (h.noted _ _ _ hT).symm
    exact (Coupled.pure ⟨rfl, by rw [u]; exact h.mono (Nat.sub_le _ _), fun _ c => c, .inr ⟨extra, ents, hT⟩,
      fun d _ => by rw [u]⟩).mono (fun _ _ c => c) le_rfl zero_le
  rw [roV, ro_none _ hT, ro_none _ (e ▸ hT)]
  intro F F' h1 hF
  rw [mean_map, mean_map, one_mul]
  have good : ∀ v : Dig, v ∉ Used T → Noted n (m - 1) names T ents (v, update T (tableAt extra ents) (some v))
      (v, update T' (tableAt extra ents) (some v)) := fun v hv => by
    have keep : ∀ d ∈ Used T, update names (List.ofFn v) (G.owner ents) (List.ofFn d) = names (List.ofFn d) :=
      fun d hd => update_of_ne (fun c => hv (by rwa [← List.ofFn_injective c])) _ _
    have fix : ∀ x, T (digestAt G x) ≠ none → namedInput (update names (List.ofFn v) (G.owner ents)) x = namedInput names x :=
      fun x c => namedInput_congr (update_of_ne (fun e => hv (.inl ⟨x, c, e⟩)) _ _)
    have old : ∀ ex en d, update T (tableAt extra ents) (some v) (tableAt ex en) = some d →
        (tableAt ex en = tableAt extra ents ∧ d = v) ∨ T (tableAt ex en) = some d := fun ex en d c => by
      by_cases c' : tableAt ex en = tableAt extra ents
      · cases c'; rw [update_self] at c; exact .inl ⟨rfl, (Option.some.inj c).symm⟩
      · rw [update_of_ne c'] at c; exact .inr c
    refine ⟨rfl, ⟨fun y hy => ?_, fun x => ?_, fun y c => ?_, fun ex en d c => ?_, ?_⟩, fun d c => ?_,
      .inr ⟨extra, ents, by simp only [update_self]⟩, keep⟩
    · by_cases c : y = tableAt extra ents
      · subst c; simp only [update_self]
      · simp only [update_of_ne c]; exact h.off y hy
    · simp only [update_of_ne (n2 _)]
      by_cases c : x.take 64 = List.ofFn v
      · have e1 : T (digestAt G x) = none := by_contra fun c' => hv (.inl ⟨x, c', c⟩)
        rw [e1]
        by_contra c'
        obtain ⟨x', e2, e3⟩ := h.only (namedInput (update names (List.ofFn v) (G.owner ents)) x) fun e => c' e.symm
        exact hv (.inl ⟨x', e2, by rw [← namedInput_take names x', ← e3, namedInput_take, c]⟩)
      · rw [namedInput_congr (update_of_ne c _ _)]; exact h.dig x
    · simp only [update_of_ne (n2 _)] at c ⊢
      obtain ⟨x, e1, e2⟩ := h.only y c
      exact ⟨x, e1, by rw [fix x e1]; exact e2⟩
    · rcases old ex en d c with ⟨e1, rfl⟩ | e1
      · cases e1; exact update_self ..
      · rw [keep d (.inr ⟨ex, en, e1⟩)]; exact h.noted ex en d e1
    · refine size_step h.size hm (A := {v}) Set.subsingleton_singleton ?_
      rintro d (⟨y, e1, e2⟩ | ⟨ex, en, e1⟩)
      · simp only [update_of_ne (n2 _)] at e1; exact .inl (.inl ⟨y, e1, e2⟩)
      · rcases old ex en d e1 with ⟨-, rfl⟩ | e2
        exacts [.inr rfl, .inl (.inr ⟨ex, en, e2⟩)]
    · rcases c with ⟨y, e1, e2⟩ | ⟨ex, en, e1⟩
      · exact .inl ⟨y, by simp only [update_of_ne (n2 _)]; exact e1, e2⟩
      · refine .inr ⟨ex, en, ?_⟩
        have c' : tableAt ex en ≠ tableAt extra ents := fun c' => by cases c'; rw [hT] at e1; cases e1
        simp only [update_of_ne c']; exact e1
  calc mean (unif Dig) (fun v => F (v, update T (tableAt extra ents) (some v)))
      ≤ mean (unif Dig) (fun v => F' (v, update T' (tableAt extra ents) (some v)) + ind (v ∈ Used T)) :=
        mean_mono _ fun v _ => by
          by_cases c : v ∈ Used T
          · exact (h1 _).trans ((ind_pos c).symm ▸ le_add_self)
          · exact (hF _ _ (good v c)).trans le_self_add
    _ ≤ _ := by
        rw [mean_add]
        exact add_le_add le_rfl (mean_ind_mem_le _ unif_dig _ n (le_self_add.trans h.size))
end Freshet.Dealing.Naming
