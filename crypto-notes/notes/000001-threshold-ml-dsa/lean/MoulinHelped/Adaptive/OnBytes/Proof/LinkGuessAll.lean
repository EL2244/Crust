-- Counterpart under static corruption: `MoulinHelped.Proof.LinkGuessAll`.
import MoulinMajority.Proof.LinkGuessBase
import MoulinHelped.Proof.ByteGauss
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlan
open Common Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Guess
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss
open Moulin.Engine (nth)
open MoulinMajority.Linking.Guess
open scoped ENNReal
variable {G : Setup} (k : Kit G) (s : HiddenStore G)

theorem guess (τ : Bytes) : avg (unif Stream) (fun u => indB (decide (τ = u.read 0 32))) ≤ .ofReal (1 / 2 ^ 256) := by
  let e : Fin 32 → Fin (2 ^ 25) := fun i => ⟨i, i.2.trans (by norm_num)⟩
  have m := Byte.marginal (β := Fin 256) (inst := inferInstanceAs (Fintype Stream)) (inst' := inferInstance) e
    fun a b h => Fin.ext (congrArg Fin.val h :)
  let w : Fin 32 → Fin 256 := fun i => τ.getD i 0
  calc _ ≤ avg (unif Stream) ((fun v => indB (decide (v = w))) ∘ fun u i => u (e i)) := avg_le_avg fun u _ => by
        by_cases h : τ = u.read 0 32
        · have : (fun i => u (e i)) = w := funext fun i => by
            simp [w, h, Stream.read, nth, e, List.getD, i.2.trans (show 32 < 33554432 by norm_num)]
          simp [indB, this, h]
        · simp [indB, h]
    _ = avg (unif (Fin 32 → Fin 256)) fun v => indB (decide (v = w)) := by rw [← avg_map, m]
    _ = unif (Fin 32 → Fin 256) w := by unfold avg; rw [tsum_eq_single w fun v h => by simp [indB, h]]; simp [indB]
    _ = _ := by
      rw [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
        show (2 : ℝ) ^ 256 = ((256 ^ 32 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast]
def tags : SecretCall G → List (ℕ × Bytes)
  | .tag n y => s.tagged ++ (s.pairs.getD n (.inr [])).getLeft?.toList.map (·, encode y) | _ => s.tagged
/-- A cell of a tag is read only if the tag was made or its key is shown. -/
def Known (l : List (ℕ × Bytes)) (p : List ℕ) (z : Cell ⊕ Names) : Prop := ∀ c y, z = .inl (.own (1, c, label "echo", y)) → (c, y) ∈ l ∨ c ∈ p
abbrev shown : List ℕ := s.shownPairs.map (·.1)
variable {l : List (ℕ × Bytes)} {p : List ℕ}
theorem known_name (x : Names) : Only (Known l p) (bytesOf x) := by cases x <;> exact ⟨fun _ _ h => (nomatch h), fun _ => trivial⟩
theorem known_cells {β : Type} {q : Sh β} (h : Only (fun z => Known l p (.inl z)) q) : Only (Known l p) (cells q) :=
  h.via fun _ a => ⟨a, fun _ => trivial⟩
theorem pub_only (f : Fun) : Only (fun z => Known l p (.inl z)) (call (Cell.pub f) : Sh _) := ⟨fun _ _ h => (nomatch h), fun _ => trivial⟩
theorem raw_only {x : Place} (h : ∀ c y, x = (1, c, label "echo", y) → (c, y) ∈ l ∨ c ∈ p) :
    Only (fun z => Known l p (.inl z)) (call (Cell.own x) : Sh _) := ⟨fun c y e => h c y (by cases e; rfl), fun _ => trivial⟩
theorem own_only {x : Place} (h : ∀ c y, x = (1, c, label "echo", y) → (c, y) ∈ l ∨ c ∈ p) :
    Only (fun z => Known l p (.inl z)) (s.own x) := by
  unfold HiddenStore.own; split
  · exact (raw_only h).map _
  · exact ⟨fun _ _ h => (nomatch h), fun _ => trivial⟩
  · exact ⟨fun _ _ h => (nomatch h), fun _ => trivial⟩
  · exact (raw_only h).map _
  · exact raw_only h
theorem off_kind {a : Fin 4} {n : ℕ} {w y : Bytes} (h : a ≠ 1) : ∀ c y', ((a, n, w, y) : Place) = (1, c, label "echo", y') → (c, y') ∈ l ∨ c ∈ p :=
  fun _ _ e => (h (congrArg (·.1) e)).elim
theorem off_label {a : Fin 4} {n : ℕ} {w y : Bytes} (h : w ≠ label "echo") :
    ∀ c y', ((a, n, w, y) : Place) = (1, c, label "echo", y') → (c, y') ∈ l ∨ c ∈ p := fun _ _ e => (h (congrArg (·.2.2.1) e)).elim
theorem ask_only (f : Fun) : Only (fun z => Known l (shown s) (.inl z)) (s.ask f) := by
  rcases f with y | ⟨w, y⟩ | ⟨key, w, y⟩
  · exact pub_only _
  · simp only [HiddenStore.ask]; split
    · exact own_only s (off_kind (by decide))
    · split
      · exact own_only s (off_kind (by decide))
      · exact pub_only _
  · simp only [HiddenStore.ask]; split
    · rename_i x e
      refine own_only s fun c y' u => ?_
      split_ifs at e
      · obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 e
        exact absurd (congrArg (·.1) u) (by dsimp only; decide)
      · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 e
        exact .inr (List.mem_map.2 ⟨a, List.mem_of_find?_eq_some ha, congrArg (·.2.1) u⟩)
    · exact pub_only _
theorem kem_only (e y) : Only (fun z => Known l (shown s) (.inl z)) (s.kemAt e y) := by
  cases e
  · simp only [HiddenStore.kemAt, Sum.elim_inl]; split_ifs
    exacts [ask_only s (.prf ..), raw_only (off_kind (by decide))]
  · exact ask_only s (.prf ..)
theorem known_askAt (f : Fun) : Only (Known l (shown s)) (askAt 5 s f) := by
  rcases f with y | ⟨w, y⟩ | ⟨key, w, y⟩
  · exact known_cells (ask_only s _)
  · exact known_cells (ask_only s _)
  · simp only [askAt, show ¬ 5 < 4 by decide, false_and, if_false]; exact known_cells (ask_only s _)
theorem known_hidden (c) {w : String} (y) (h : label w ≠ label "echo") : Only (Known l p) (pairAt 5 s (.inl c) w y) :=
  known_cells (own_only s (off_label h))
theorem known_pair (e) {w : String} (y) (h : label w ≠ label "echo") : Only (Known l (shown s)) (pairAt 5 s e w y) := by
  cases e
  · exact known_hidden s _ _ h
  · exact known_askAt s (.prf ..)
theorem known_nameOf (c) : Only (Known l p) (nameOf 5 s c) := by
  unfold nameOf; cases s.made.find? _
  · exact known_name (.name c)
  · exact (known_hidden s _ _ (by decide +kernel)).map _
theorem known_g (e w y) : Only (Known l (shown s)) (gAt 5 s e w y) := by
  refine Only.bind ?_ fun _ => known_askAt s _
  cases e
  exacts [known_nameOf s _, trivial]
section
variable {Z α β : Type} {V : Z → Type}
theorem only_foldlM {P : Z → Prop} {f : β → α → Prog Z V β} (h : ∀ b a, Only P (f b a)) (L : List α) : ∀ b, Only P (L.foldlM f b) := by
  induction L with
  | nil => exact fun _ => trivial
  | cons a L ih => exact fun b => by rw [List.foldlM_cons]; exact (h b a).bind ih
theorem only_mapM {P : Z → Prop} {f : α → Prog Z V β} (h : ∀ a, Only P (f a)) (L : List α) : Only P (L.mapM f) := by
  induction L with
  | nil => trivial
  | cons a L ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => trivial
theorem lv_bind {P : α → Prop} {P' : β → Prop} {q : Prog Z V α} {f : α → Prog Z V β} (a : Leaves P q) (b : ∀ x, P x → Leaves P' (f x)) :
    Leaves P' (q >>= f) := by
  show Leaves P' (q.bind f)
  induction q with
  | ret x => exact b x a
  | draw q k ih => exact fun y => ih y (a y)
  | ask z k ih => exact fun v => ih v (a v)
theorem lv_true (q : Prog Z V α) : Leaves (fun _ => True) q := by
  induction q with
  | ret x => trivial
  | draw q k ih => exact ih
  | ask z k ih => exact ih
theorem lv_map {P : β → Prop} (q : Prog Z V α) {f : α → β} (h : ∀ a, P (f a)) : Leaves P (f <$> q) := lv_bind (lv_true q) fun a _ => h a
theorem lv_foldlM {P : β → Prop} {f : β → α → Prog Z V β} (h : ∀ b a, P b → Leaves P (f b a)) (L : List α) : ∀ b, P b → Leaves P (L.foldlM f b) := by
  induction L with
  | nil => exact fun _ u => u
  | cons a L ih => exact fun b u => by rw [List.foldlM_cons]; exact lv_bind (h b a u) ih
end
theorem known_item (e : ℕ ⊕ Bytes) : Only (Known l p) (e.elim (nameOf 5 s) pure) := by
  cases e
  exacts [known_nameOf s _, trivial]
theorem known_fall (h : Party G) : Only (Known l p) (fallAt 5 s h) := by
  unfold fallAt
  refine (only_foldlM (fun s e => ?_) _ _).bind fun s => (only_foldlM (fun s x => ?_) _ _).bind fun s => (only_mapM (known_item s) _).map _
  · simp only [show ¬ 5 < 3 by decide, show ¬ 5 < 4 by decide, if_false]
    split_ifs
    · trivial
    · exact fun _ => trivial
  · exact (only_mapM (known_item s) _).bind fun _ _ => trivial
theorem level_only (x : SecretCall G) : Only (Known (tags s x) (shown s)) (level k 5 s x) := by
  cases x with
  | ask f => exact (known_askAt s f).map _
  | hash y => exact ⟨fun _ _ h => (nomatch h), fun _ => trivial⟩
  | hedge | source | seed => trivial
  | nonce => exact fun _ => trivial
  | enc h =>
    rcases h with h | h
    · refine known_cells ?_; simp only [HiddenStore.answer]; cases s.owner
      exacts [trivial, fun _ => trivial]
    · exact fun _ => trivial
  | pair h ct n x y =>
    refine known_cells (Only.map _ ?_); split
    · exact (kem_only _ _ _).bind fun _ => (kem_only _ _ _).bind fun _ => trivial
    · split_ifs
      exacts [trivial, (kem_only _ _ _).map _]
  | outside h ct y => exact known_cells ((kem_only s _ _).map _)
  | run n y =>
    simp only [level]; split_ifs with u
    · obtain ⟨c, e, u⟩ := u
      refine known_cells ?_; simp only [HiddenStore.answer, e, if_neg u]; trivial
    · exact (known_pair s _ _ (by decide +kernel)).map _
  | tag n y =>
    refine Only.map _ ?_
    simp only [tags]; generalize s.pairs.getD n (.inr []) = e; cases e
    · exact known_cells (own_only s fun c y h => by cases h; simp)
    · exact known_askAt s (.prf ..)
  | check n y τ =>
    refine known_cells ?_; simp only [HiddenStore.answer]; split_ifs with h
    · trivial
    · refine Only.map _ ?_
      generalize s.pairs.getD n (.inr []) = e at h; cases e
      · refine raw_only fun c y e => ?_
        cases e
        by_contra u
        exact h ⟨_, rfl, fun v => u (.inr v), fun v => u (.inl v)⟩
      · exact ask_only s (.prf ..)
  | commitHash n key y => exact (known_g s _ _ _).map _
  | onlinePad n y h => exact (known_pair s _ _ (by decide +kernel)).map _
  | draws n x =>
    simp only [level]; cases x.input
    exacts [trivial, (known_g s _ _ _).map _]
  | dither n y r => exact (Only.each fun _ => known_g s _ _ _).map _
  | wide n => exact (Only.each fun _ => known_g s _ _ _).map _
  | disclose n f => exact (known_item s _).map _
  | refused n x =>
    rcases x with x | ⟨y, h⟩
    · simp only [level]; cases x.input
      exacts [trivial, (known_g s _ _ _).map _]
    · exact (known_pair s _ _ (by decide +kernel)).map _
  | fall h a b => exact known_fall s h
theorem leaves_cells {β : Type} {P : β → Prop} {q : Sh β} (h : Leaves P q) : Leaves P (cells q) := by
  induction q with
  | ret a => exact h
  | draw q f ih => exact fun b => ih b (h b)
  | ask z f ih => exact fun v => ih v (h v)
/-- Nothing is fixed under a pair key. -/
def Plain : Prop := ∀ x ∈ s.fixed, x.1.1 ≠ 1
/-- The log of tags is l, shown keys stay shown, and nothing gets fixed under a pair key. -/
def Grown (l : List (ℕ × Bytes)) (s' : HiddenStore G) : Prop := s'.tagged = l ∧ shown s ⊆ shown s' ∧ (Plain s → Plain s')
theorem Grown.of {s s' : HiddenStore G} (a : s'.tagged = l) (b : s'.shownPairs = s.shownPairs) (c : s'.fixed = s.fixed) : Grown s l s' :=
  ⟨a, fun _ m => by unfold shown; rwa [b], fun u => by unfold Plain; rwa [c]⟩
theorem grown_note {s s' : HiddenStore G} (h : Grown s l s') (n x) : Grown s l (s'.note n x) := by
  unfold HiddenStore.note; split_ifs <;> exact h
theorem fall_grown (h : Party G) : Leaves (fun r => Grown s s.tagged r.2) (fallAt 5 s h) := by
  unfold fallAt
  refine lv_bind (lv_foldlM (P := Grown s s.tagged) (fun t e u => ?_) _ _ (.of rfl rfl rfl)) fun t u =>
    lv_bind (lv_foldlM (P := Grown s s.tagged) (fun t x u => ?_) _ _ u) fun t u => lv_map _ fun _ => u
  · simp only [show ¬ 5 < 3 by decide, show ¬ 5 < 4 by decide, if_false]
    split_ifs
    · exact u
    refine lv_map _ fun b => ⟨u.1, fun c m => ?_, fun v x m => ?_⟩
    · simp only [shown, HiddenStore.showPair, List.map_append]; exact List.mem_append_left _ (u.2.1 m)
    · rcases List.mem_append.1 m with m | m
      · exact u.2.2 v x m
      · rw [List.mem_singleton.1 m]; dsimp only; decide
  · refine lv_bind (lv_true _) fun b _ => lv_map _ fun c => ⟨u.1, u.2.1, fun v x m => ?_⟩
    rcases List.mem_append.1 m with m | m
    · exact u.2.2 v x m
    · rw [List.mem_singleton.1 m]; dsimp only; decide
theorem level_grown (x : SecretCall G) : Leaves (fun r => Grown s (tags s x) r.2) (level k 5 s x) := by
  have z {l} {s' : HiddenStore G} (a : s'.tagged = l) (b : s'.shownPairs = s.shownPairs) (c : s'.fixed = s.fixed) : Grown s l s' := .of a b c
  cases x with
  | ask | tag | commitHash | onlinePad | dither | wide | disclose => exact lv_map _ fun _ => z rfl rfl rfl
  | outside => exact leaves_cells (lv_map _ fun _ => z rfl rfl rfl)
  | hash => exact fun _ => z rfl rfl rfl
  | nonce => exact fun _ => grown_note (z rfl rfl rfl) _ _
  | hedge | source => exact z rfl rfl rfl
  | seed => refine grown_note ?_ _ _; exact z rfl rfl rfl
  | enc h =>
    rcases h with h | h
    · refine leaves_cells ?_; simp only [HiddenStore.answer]; cases s.owner
      · exact z rfl rfl rfl
      · refine fun m => grown_note ?_ _ _
        split_ifs <;> exact z rfl rfl rfl
    · refine fun _ => grown_note ?_ _ _; exact z rfl rfl rfl
  | pair h ct n x y =>
    refine leaves_cells (lv_bind (P := Grown s s.tagged) ?_ fun _ u => u); split
    · exact lv_bind (lv_true _) fun _ _ => lv_bind (lv_true _) fun _ _ => z rfl rfl rfl
    · split_ifs
      exacts [z rfl rfl rfl, lv_map _ fun _ => z rfl rfl rfl]
  | run n y =>
    simp only [level]; split_ifs with u
    · obtain ⟨c, e, u⟩ := u
      refine leaves_cells ?_; simp only [HiddenStore.answer, e, if_neg u]; exact z rfl rfl rfl
    · exact lv_map _ fun _ => z rfl rfl rfl
  | check n y τ =>
    refine leaves_cells ?_; simp only [HiddenStore.answer]; split_ifs
    exacts [z rfl rfl rfl, lv_map _ fun _ => z rfl rfl rfl]
  | draws n x =>
    simp only [level]; cases x.input
    exacts [z rfl rfl rfl, lv_map _ fun _ => z rfl rfl rfl]
  | refused n x =>
    rcases x with x | ⟨y, h⟩
    · simp only [level]; cases x.input
      exacts [z rfl rfl rfl, lv_map _ fun _ => z rfl rfl rfl]
    · exact lv_map _ fun _ => z rfl rfl rfl
  | fall h a b => exact fall_grown s h
def Fresh (x : SecretCall G) : Prop := ∃ n y τ c, x = .check n y τ ∧ s.pairs.getD n (.inr []) = .inl c ∧ c ∉ shown s ∧ (c, encode y) ∉ s.tagged
theorem own_plain (u : Plain s) (c : ℕ) (w y : Bytes) : s.own (1, c, w, y) = call (Cell.own (1, c, w, y)) := by
  have : s.fixed.lookup ((1, c, w, y) : Place) = none := List.lookup_eq_none_iff.2 fun x m => by
    have := u x m
    simpa using fun e : ((1, c, w, y) : Place) = x.1 => this (e ▸ rfl)
  simp only [HiddenStore.own, this]
theorem askAt_eq (f : Fun) : askAt 4 s f = askAt 5 s f := by cases f <;> simp [askAt]
theorem pairAt_eq : pairAt 4 s = pairAt 5 s := by funext e w y; cases e; exacts [rfl, askAt_eq s (.prf ..)]
theorem nameOf_eq : nameOf (G := G) 4 = nameOf 5 := by funext s c; rfl
theorem gAt_eq : gAt 4 s = gAt 5 s := by funext e w y; simp only [gAt, askAt_eq, nameOf_eq]; rfl
theorem level_eq (u : Plain s) {x : SecretCall G} (h : ¬ Fresh s x) : level k 4 s x = level k 5 s x := by
  cases x with
  | check n y τ =>
    have : ¬ ∃ c, s.pairs.getD n (.inr []) = .inl c ∧ c ∉ s.shownPairs.map (·.1) ∧ (c, encode y) ∉ s.tagged := fun ⟨c, a⟩ => h ⟨n, y, τ, c, rfl, a⟩
    simp only [level, HiddenStore.answer, if_neg this]
    cases s.pairs.getD n (.inr [])
    · simp only [pairAt, Sum.elim_inl, own_plain s u]; rfl
    · simp only [pairAt, Sum.elim_inr, askAt, show ¬ 4 < 4 by decide, false_and, if_false, show 4 < 5 by decide, if_true, show ¬ 5 < 5 by decide,
        cells, HiddenStore.prfAt]
      exact (Common.via_map ..).symm
  | refused n x => rcases x with x | ⟨y, h⟩ <;> simp only [level, gAt_eq, pairAt_eq]
  | ask f => simp only [level, askAt_eq]
  | run | tag | commitHash | onlinePad | draws | dither | wide => simp only [level, gAt_eq, pairAt_eq]
  | _ => rfl
def Rel (s : HiddenStore G × Log) (T : Tab (Two Cell.Ans Names.Ans)) (t : HiddenStore G × Log) (T' : Tab (Two Cell.Ans Names.Ans)) : Prop :=
  s = t ∧ T = T' ∧ Plain s.1 ∧ ∀ z, T z ≠ none → Known s.1.tagged (shown s.1) z
theorem priced : Priced (laws Cell.law Names.law) (laws Cell.law Names.law) (noted k (level k 4)) (noted k (level k 5)) Rel
    (!Sec.isOra ·) (.ofReal (1 / 2 ^ 256)) := by
  rintro x s T _ _ W W' d ⟨rfl, rfl, pl, inv⟩ ih
  by_cases h : Fresh s.1 x
  · obtain ⟨n, y, τ, c, rfl, e, f', f⟩ := h
    have z0 : T (.inl (.own (1, c, label "echo", encode y))) = none := by
      by_contra u; exact (inv _ u c _ rfl).elim f f'
    have l4 : noted k (level k 4) (.check n y τ) s >>= W = .ask (.inl (.own (1, c, label "echo", encode y))) fun u =>
        W (decide (τ = u.read 0 32), s) := by simp only [noted, level, e, pairAt, Sum.elim_inl, own_plain s.1 pl]; rfl
    have l5 : noted k (level k 5) (.check n y τ) s >>= W' = W' (false, s) := by
      have u : ∃ c, s.1.pairs.getD n (.inr []) = .inl c ∧ c ∉ s.1.shownPairs.map (·.1) ∧ (c, encode y) ∉ s.1.tagged := ⟨c, e, f', f⟩
      simp only [noted, level, HiddenStore.answer]; rw [if_neg (by decide), if_pos u]; rfl
    rw [l4, l5, lazy_new _ z0]
    calc _ ≤ avg (unif Stream) fun u => lazy (laws Cell.law Names.law) (W (false, s))
            (put T (.inl (.own (1, c, label "echo", encode y))) u) true + indB (decide (τ = u.read 0 32)) :=
          avg_le_avg fun u _ => by
            by_cases g : τ = u.read 0 32
            · exact le_add_left ((PMF.coe_le_one _ _).trans (by simp [indB, g]))
            · rw [decide_eq_false g]; exact le_self_add
      _ ≤ _ := by
        rw [avg_sum, ← add_assoc]
        refine add_le_add (le_trans (le_of_eq ?_) (ih false s T s T ⟨rfl, rfl, pl, inv⟩)) ((guess τ).trans (le_of_eq ?_))
        · exact fill_true (ν := laws Cell.law Names.law) _ z0
        · simp only [Sec.isOra, Bool.not_false, Bool.toNat_true, Nat.cast_one, one_mul]
  · unfold noted
    rw [level_eq k s.1 pl h, map_eq_bind, then_assoc, then_assoc, lazy_then, lazy_then, ← avg_plus]
    refine avg_le_avg fun r m => ?_
    have t := leaves_of_path (level_grown k s.1 x) r m
    refine (ih _ _ _ _ _ ⟨rfl, rfl, t.2.2 pl, fun z u c y e => ?_⟩).trans (add_le_add le_rfl le_self_add)
    show _ ∈ r.1.2.tagged ∨ _ ∈ shown r.1.2
    rw [t.1]
    refine ((level_only k s.1 x).table r m z u).elim (fun a => ?_) fun a => (a c y e).imp_right fun v => t.2.1 v
    refine (inv z a c y e).imp (fun v => ?_) fun v => t.2.1 v
    unfold tags; split
    exacts [List.mem_append_left _ v, v]
end MoulinHelped.Adaptive.OnBytes.Linking.Guess
namespace MoulinHelped.Adaptive.OnBytes.Linking
open Shared.Games MoulinMajority.Linking.Guess MoulinHelped.Adaptive.OnBytes.Linking.Guess
theorem guessed : Guessed := fun G k C N c => by
  have := counted_chance (by positivity) (priced k) (l := Log.verdict) (l' := Log.verdict) (fun _ _ _ _ _ r => r.1 ▸ rfl) (unif (Party G → Common.Dig))
    (fun x h => (k.K.gen (x h)).1) (fun x => ({ seeds := x }, {})) (fun x => ({ seeds := x }, {}))
    (fun _ => ⟨rfl, rfl, fun _ m => (nomatch m), fun _ u => (u rfl).elim⟩) C N c
  rw [mul_one_div] at this; exact this
end MoulinHelped.Adaptive.OnBytes.Linking
