import OutsideTables.Proof.Ideal.Tells
import OutsideTables.Proof.Ideal.Counts
import OutsideTables.Proof.Ideal.Ruled
import Common.Tools.Ring

/-! # The adapter on Frazil's vault is the vault of the ideal steps, until seeds are guessed -/
noncomputable section
namespace OutsideTables.Ideal
open Common Common.KeyOnly Function Classical
open MoulinCores (bits)
open MoulinCores.Hash (fixed_served)
open MoulinTables (Name Plus Toss KeyTest lookUp)
open MoulinTables.Ruled
open scoped ENNReal
variable {p : Profile} {α : Type} {C : Finset p.Helper} {g : Bytes → Out} {key : Key}

abbrev Point (p : Profile) := Seeds p × Listing p × ℕ
/-- The calls of `H₊` at lists whose coin has no complete list. -/
def pending (u : Used) (asked : List (Point p)) : ℕ := asked.countP fun z => u.lists z.2.1.coin = none

/-- The table with one more value. -/
def put {X : Type} (T : X → Option Plus) (z : X) (y : Plus) : X → Option Plus := update T z (some y)
theorem put_self {X : Type} (T : X → Option Plus) (z y) : put T z y z = some y := update_self ..
theorem put_ne {X : Type} {T : X → Option Plus} {z z' y} (h : z' ≠ z) : put T z y z' = T z' := update_of_ne h ..
theorem mean_lookUp {X : Type} (T : X → Option Plus) (z : X) (φ : Plus × (X → Option Plus) → ℝ≥0∞) :
    mean (lookUp T z) φ = mean ((T z).elim (unif Plus) .pure) fun y => φ (y, put T z y) := by
  unfold lookUp put
  cases e : T z with
  | none => rw [Option.elim_none, Option.elim_none, PMF.monad_map_eq_map, mean_map]
  | some y => rw [Option.elim_some, Option.elim_some, mean_pure, ← e, update_eq_self]; exact mean_pure ..

/-- One coordinate of uniform seeds meets a list of `k` values with a chance of at most `k 2^-256`. -/
theorem seed_guess (t : p.Place) (S : List Word) : mean (unif (Seeds p)) (fun u => ind (u t ∈ S)) ≤ (S.length : ℝ≥0∞) / 2 ^ 256 := by
  have c : (Fintype.card Word : ℝ≥0∞) = 2 ^ 256 := by rw [show Fintype.card Word = 2 ^ 256 by simp]; norm_num
  have e := mean_unif_congr (Equiv.funSplitAt t Word) fun y => ind (y.1 ∈ S)
  rw [mean_unif_prod] at e
  refine (le_of_eq e).trans ?_
  simp only [mean_const]
  rw [← c]
  refine mean_unif_set {w | w ∈ S} _ ?_
  rw [← List.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast List.toFinset_card_le _
theorem guess_le (T : Point p → Option Plus) (asked : List (Point p)) (l : Listing p) (named) {u u' : Used} {t : p.Place}
    (ht : p.keeper (.coin l.coin) t ∉ C) (now : u.lists l.coin = none) (after : ∀ n, u'.lists n = none → n ≠ l.coin ∧ u.lists n = none)
    (inv : ∀ e i, T (e, l, i) ≠ none → (e, l, i) ∈ asked) :
    mean (unif (Seeds p)) (fun v => ind (∃ i, T (l.mix C named v, l, i) ≠ none)) + pending u' asked / 2 ^ 256 ≤ (pending u asked : ℝ≥0∞) / 2 ^ 256 := by
  let mine := asked.filter fun z => z.2.1 = l
  have a : mean (unif (Seeds p)) (fun v => ind (∃ i, T (l.mix C named v, l, i) ≠ none)) ≤ (mine.length : ℝ≥0∞) / 2 ^ 256 := by
    refine le_trans (mean_ind_mono _ ?_) ((seed_guess t (mine.map (·.1 t))).trans_eq (by rw [List.length_map]))
    rintro v - ⟨i, e⟩
    exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨inv _ i e, by simp⟩, if_neg ht⟩
  have b : mine.length + pending u' asked ≤ pending u asked := by
    simp only [mine, pending, ← List.countP_eq_length_filter]
    clear a inv mine
    induction asked with
    | nil => simp
    | cons z asked ih =>
      simp only [List.countP_cons, decide_eq_true_eq]
      by_cases e : z.2.1 = l
      · rw [if_pos e, if_neg (fun d => (after _ d).1 (by rw [e])), if_pos (e ▸ now)]; omega
      · rw [if_neg e]
        by_cases d : u'.lists z.2.1.coin = none
        · rw [if_pos d, if_pos (after _ d).2]; omega
        · rw [if_neg d]; split_ifs <;> omega
  refine (add_le_add_left a _).trans ?_
  rw [← ENNReal.add_div, ← Nat.cast_add]
  gcongr

variable (key) in
/-- The two vaults hold the same values, and the tables of `H₊` agree. -/
structure Rel (u : Used) (k : Prop) (V : Vault p) (s : Link p) (W : MoulinTables.Vault p.helpers) (asked : List (Point p)) : Prop where
  (nonces : V.items.nonces = W.nonces) (kits : V.items.kits = W.kits)
  keyed : k → KeyTest key.2 ∧ s.A = key.1.2
  made : ∀ a ∈ u.committed, .attempt a ∈ u.made ∧ s.sums a + (W.nonces a).mask = V.noise a
  listed : ∀ n l, u.lists n = some l → ∀ x ∈ l, x.attempt ∈ u.committed
  tied : ∀ e l i κ, s.tossed l = some (e, κ) → V.shifts (e, l, i) = W.shifts (κ, l.inner, i)
  own : ∀ e l i, (∀ κ, s.tossed l ≠ some (e, κ)) → V.shifts (e, l, i) = s.shifts (e, l, i)
  tossed : ∀ l, s.tossed l ≠ none → u.lists l.coin ≠ none ∧ ∀ l', s.tossed l' ≠ none → l'.coin = l.coin → l' = l
  below : ∀ z, W.shifts z ≠ none → u.lists z.2.1.coin ≠ none
  asked : ∀ z, V.shifts z ≠ none → u.lists z.2.1.coin = none → z ∈ asked

variable (g key) in
abbrev left := withHash g (Vault.answer (p := p) key)
variable (g key) in
abbrev below := withHash g (MoulinTables.Vault.answer (p := p.helpers) key)
def isPlus : Bytes ⊕ Ask p → Bool | .inr (.plus ..) => true | _ => false

theorem mean_step {β : Type} {q : PMF β} {f f' : β → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ b ∈ q.support, f b ≤ f' b + c) : mean q f ≤ mean q f' + c :=
  (mean_mono _ h).trans_eq (mean_add_const ..)
theorem mean_bad {β : Type} {q : PMF β} {f f' : β → ℝ≥0∞} (B : β → Prop) (c : ℝ≥0∞) {d : ℝ≥0∞} (one : ∀ b, f b ≤ 1)
    (h : ∀ b ∈ q.support, ¬ B b → f b ≤ f' b + c) (hd : mean q (fun b => ind (B b)) + c ≤ d) : mean q f ≤ mean q f' + d := by
  refine (mean_le_add_bad _ one h).trans ?_
  rw [mean_add_const, add_assoc, add_comm c]
  exact add_le_add_right hd _
theorem adapt_le (keepers : ∀ n, ∃ t, p.keeper (.coin n) t ∉ C) {φ : α → ℝ≥0∞} (hφ : ∀ a, φ a ≤ 1) {P} (c : Code p α) {u k log V s W asked n}
    (obeys : Obeys c u) (tracks : Tracks C P c k log) (calls : Law.Calls isPlus c n) (rel : Rel key u k V s W asked) :
    mean (lawWith (left g key) c V) (φ ·.1) ≤ mean (lawWith (below g key) (c.serve adapt s) W) (φ ·.1.1) + (pending u asked + n : ℕ) / 2 ^ 256 := by
  induction c generalizing u k log V s W asked n with
  | ret a => simp only [lawWith, Prog.serve, mean_pure]; exact le_self_add
  | draw q f ih =>
    simp only [lawWith, Prog.serve, mean_bind]
    exact mean_step fun b hb => ih b (obeys b) (tracks b) (calls b hb) rel
  | ask x f ih =>
    rw [Prog.serve, ← bind_eq, mean_lawWith_seq, lawWith, mean_bind]
    have hk := tracks.1
    rcases x with x | x
    · simp only [adapt, MoulinTables.hash, mean_lawWith_map, lawWith_call, withHash, mean_pure]
      exact ih _ (obeys _) (tracks.2 _) (calls.2 _) { rel with keyed := fun i => rel.keyed (i.resolve_right id) }
    have next (r V s W asked) := @ih r (u.note x r) (k ∨ shows (.inr x) r) (logs (.inr x) ++ log) V s W asked _ (obeys.2 r) (tracks.2 r) (calls.2 r)
    have quiet (h : ∀ r, ¬ shows (.inr x) r) (r) (i : k ∨ shows (.inr x) r) := rel.keyed (i.resolve_right (h r))
    cases x with
    | key =>
      simp only [adapt, MoulinTables.vault, mean_lawWith_map, lawWith_call, withHash, Vault.answer, MoulinTables.Vault.answer, pure, mean_pure]
      refine next _ _ _ _ asked ?_
      refine { rel with keyed := fun i => ?_ }
      by_cases t : KeyTest key.2
      · exact ⟨t, by rw [if_pos t]; rfl⟩
      · exact (t (rel.keyed (i.resolve_right fun e => e (if_neg t))).1).elim
    | nonce a known =>
      simp only [adapt, MoulinTables.vault, mean_lawWith_map, lawWith_call, withHash, Vault.answer, MoulinTables.Vault.answer, bind, pure,
        PMF.monad_map_eq_map, mean_map, mean_bind, mean_pure]
      refine mean_step fun x _ => mean_step fun r _ => mean_step fun μ _ => next _ _ _ _ asked ?_
      refine { rel with nonces := by simp only [rel.nonces], keyed := quiet (fun _ => id) _, made := fun b hb => ?_ }
      have ne : b ≠ a := fun e => obeys.1 (e ▸ (rel.made b hb).1)
      exact ⟨.inr (rel.made b hb).1, by simpa only [update_of_ne ne] using (rel.made b hb).2⟩
    | kit κ known =>
      simp only [adapt, MoulinTables.vault, mean_lawWith_map, lawWith_call, withHash, Vault.answer, MoulinTables.Vault.answer, bind, pure,
        PMF.monad_map_eq_map, mean_map, mean_bind, mean_pure]
      refine mean_step fun _ _ => mean_step fun _ _ => mean_step fun _ _ => mean_step fun _ _ => next _ _ _ _ asked ?_
      exact { rel with
        kits := by simp only [rel.kits]
        keyed := quiet (fun _ => id) _, made := fun b hb => ⟨.inr (rel.made b hb).1, (rel.made b hb).2⟩ }
    | commit a D split =>
      simp only [adapt, MoulinTables.vault, mean_lawWith_map, lawWith_call, withHash, Vault.answer, MoulinTables.Vault.answer, bind, pure,
        mean_bind, mean_pure, rel.nonces]
      refine mean_step fun y _ => ?_
      have e : modq (∑ j, y j).2 + key.1.2.app (W.nonces a).mask + s.A.app (modq (∑ j, y j).1 - (W.nonces a).mask) = image key.1.2 (∑ j, y j) := by
        rw [(rel.keyed hk).2, app_sub, image]; abel
      rw [e]
      refine next _ _ _ _ asked ?_
      refine { rel with
        keyed := quiet (fun _ => id) _, made := fun b hb => ?_, listed := fun m l h x hx => .inr (rel.listed m l h x hx) }
      by_cases ne : b = a
      · subst ne; exact ⟨obeys.1.1, by simp⟩
      · exact ⟨(rel.made b (hb.resolve_left ne)).1, by simpa only [update_of_ne ne] using (rel.made b (hb.resolve_left ne)).2⟩
    | mask a κ c =>
      simp only [adapt, MoulinTables.vault, mean_lawWith_map, lawWith_call, withHash, Vault.answer, MoulinTables.Vault.answer, pure, mean_pure,
        rel.nonces, rel.kits]
      refine next _ _ _ _ asked ?_
      exact { rel with keyed := quiet (fun _ => id) _ }
    | verdict a κ c v =>
      simp only [adapt, MoulinTables.vault, mean_lawWith_map, lawWith_call, withHash, Vault.answer, MoulinTables.Vault.answer, pure, mean_pure,
        rel.nonces, rel.kits]
      obtain ⟨-, -, m, l, i, ⟨-, hl, -, x, hx, rfl, -⟩, -⟩ := obeys.1
      have e := (rel.made _ (rel.listed m l hl x (List.mem_of_getElem? hx))).2
      have e' : Option.map (· + s.sums x.attempt) (if (W.kits κ).Passes .three (MoulinTables.index p.seeds v) then
          some ((W.nonces x.attempt).mask + modq (scale c key.2.1)) else none) =
          if (W.kits κ).Passes .three (MoulinTables.index p.seeds v) then some (V.noise x.attempt + modq (scale c key.2.1)) else none := by
        split_ifs
        · rw [Option.map_some, ← e]; congr 1; abel
        · rfl
      rw [e']
      refine next _ _ _ _ asked ?_
      exact { rel with keyed := quiet (fun _ => id) _ }
    | plus e l i =>
      have one : 1 ≤ n := calls.1
      have room : ((pending u ((e, l, i) :: asked) + (n - 1) : ℕ) : ℝ≥0∞) / 2 ^ 256 ≤ (pending u asked + n : ℕ) / 2 ^ 256 := by
        refine ENNReal.div_le_div_right (Nat.cast_le.2 ?_) _
        simp only [pending, List.countP_cons]; split_ifs <;> omega
      have seen (y : Plus) (z) (h : put V.shifts (e, l, i) y z ≠ none) (h' : u.lists z.2.1.coin = none) : z ∈ (e, l, i) :: asked := by
        by_cases d : z = (e, l, i)
        · exact d ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (rel.asked z (by rwa [put_ne d] at h) h')
      simp only [withHash, Vault.answer, PMF.monad_map_eq_map, mean_map, mean_lookUp]
      by_cases t : ∃ κ, s.tossed l = some (e, κ)
      · obtain ⟨κ, t⟩ := t
        simp only [adapt, t, if_true, MoulinTables.vault, mean_lawWith_map, lawWith_call, withHash, MoulinTables.Vault.answer, PMF.monad_map_eq_map,
          mean_map, mean_lookUp, rel.tied e l i κ t]
        refine mean_step fun y _ => le_trans (next _ _ _ _ ((e, l, i) :: asked) ?_) (add_le_add_right room _)
        refine { rel with
          keyed := quiet (fun _ => id) _, tied := fun e' l' i' κ' t' => ?_, own := fun e' l' i' t' => ?_, below := fun z hz => ?_
          asked := seen y }
        · by_cases d : (e', l', i') = (e, l, i)
          · cases d; cases t.symm.trans t'; simp only [put_self]
          · have d' : (κ', l'.inner, i') ≠ (κ, l.inner, i) := fun h => d (by
              have hl : l' = l := (rel.tossed l (by simp [t])).2 l' (by simp [t']) (congrArg (·.2.1.coin) h)
              subst hl; cases t.symm.trans t'; cases h; rfl)
            simp only [put_ne d, put_ne d', rel.tied e' l' i' κ' t']
        · have d : (e', l', i') ≠ (e, l, i) := fun h => by cases h; exact t' κ t
          simp only [put_ne d, rel.own e' l' i' t']
        · by_cases d : z = (κ, l.inner, i)
          · exact d ▸ (rel.tossed l (by simp [t])).1
          · exact rel.below z fun h => hz ((put_ne d).trans h)
      · have h : adapt (.inr (.plus e l i)) s = (fun r => (r.1, { s with shifts := r.2 })) <$> sample (lookUp s.shifts (e, l, i)) := by
          simp only [adapt]
          split
          · rename_i e' κ t'; exact if_neg fun d : e = e' => t ⟨κ, d ▸ t'⟩
          · rfl
        have t' : ∀ κ, s.tossed l ≠ some (e, κ) := fun κ d => t ⟨κ, d⟩
        simp only [h, mean_lawWith_map, mean_lawWith_sample, mean_lookUp, rel.own e l i t']
        refine mean_step fun y _ => le_trans (next _ _ _ _ ((e, l, i) :: asked) ?_) (add_le_add_right room _)
        refine { rel with keyed := quiet (fun _ => id) _, tied := fun e' l' i' κ' d => ?_, own := fun e' l' i' d => ?_, asked := seen y }
        · have d' : (e', l', i') ≠ (e, l, i) := fun h => by cases h; exact t' κ' d
          simp only [put_ne d', rel.tied e' l' i' κ' d]
        · by_cases d' : (e', l', i') = (e, l, i)
          · simp only [d', put_self]
          · simp only [put_ne d', rel.own e' l' i' d]
    | complete l D named =>
      obtain ⟨hk, rfl⟩ := hk
      have now : u.lists l.coin = none := obeys.1.1
      have lists (r m) : (u.note (.complete l D named) r).lists m = if m = l.coin then some l.positions else u.lists m := update_apply ..
      have after (r m) (h : (u.note (.complete l D named) r).lists m = none) : m ≠ l.coin ∧ u.lists m = none := by
        rw [lists] at h; split_ifs at h with d; exact ⟨d, h⟩
      have stays (r m) (h : u.lists m ≠ none) : (u.note (.complete l D named) r).lists m ≠ none := fun d => h (after r m d).2
      have listed (r m L) (h : (u.note (.complete l D named) r).lists m = some L) : ∀ x ∈ L, x.attempt ∈ u.committed := by
        rw [lists] at h
        split_ifs at h
        · cases h; exact fun x hx => (obeys.1.2.2 x hx).1
        · exact rel.listed m L h
      obtain ⟨t, ht⟩ := keepers l.coin
      have guess := guess_le V.shifts asked l named ht now (after 0) fun e i h => rel.asked _ h now
      simp only [adapt, withHash, Vault.answer, PMF.monad_map_eq_map, mean_map, mean_lawWith_sample_seq]
      refine mean_bad (fun v => ∃ i, V.shifts (l.mix D named v, l, i) ≠ none) ((pending (u.note (.complete l D named) 0) asked + n : ℕ) / 2 ^ 256)
        (fun _ => mean_le _ fun _ _ => hφ _) (fun v _ new => ?_) ?_
      swap
      · rw [Nat.cast_add, Nat.cast_add, ENNReal.add_div, ENNReal.add_div, ← add_assoc]
        exact add_le_add_left guess _
      split_ifs with none'
      · rw [mean_lawWith_pure]
        refine next _ _ _ _ asked ?_
        exact { rel with
          keyed := quiet (fun _ => id) _, listed := listed _, tossed := fun l' h => ⟨stays _ _ (rel.tossed l' h).1, (rel.tossed l' h).2⟩
          below := fun z h => stays _ _ (rel.below z h), asked := fun z h h' => rel.asked z h (after _ _ h').2 }
      · simp only [MoulinTables.vault, mean_lawWith_call_seq, mean_lawWith_pure]
        simp only [withHash, MoulinTables.Vault.answer, bind, pure, mean_bind, mean_pure]
        refine le_trans (mean_const (unif Toss) _).ge (mean_step fun κ _ => ?_)
        refine next _ _ _ _ asked ?_
        refine { rel with
          keyed := quiet (fun _ => id) _, listed := listed _, tied := fun e' l' i κ' d => ?_, own := fun e' l' i d => ?_, tossed := fun l' h => ?_
          below := fun z h => stays _ _ (rel.below z h), asked := fun z h h' => rel.asked z h (after _ _ h').2 }
        · by_cases o : l' = l
          · subst o
            dsimp only at d; rw [update_self] at d; cases d
            exact (not_not.1 fun h => new ⟨i, h⟩).trans (not_not.1 fun h => rel.below _ h now).symm
          · exact rel.tied e' l' i κ' ((update_of_ne o ..).symm.trans d)
        · by_cases o : l' = l
          · exact rel.own e' l' i fun κ' h => (rel.tossed l' (by simp [h])).1 (o ▸ now)
          · exact rel.own e' l' i fun κ' h => d κ' ((update_of_ne o ..).trans h)
        · have old (L) (o : L ≠ l) {y} (h : update s.tossed l y L ≠ none) : s.tossed L ≠ none := by rwa [update_of_ne o] at h
          by_cases o : l' = l
          · subst o
            exact ⟨by rw [lists, if_pos rfl]; simp, fun L hL d => by_contra fun o => (rel.tossed L (old L o hL)).1 (d ▸ now)⟩
          · refine ⟨stays _ _ (rel.tossed l' (old l' o h)).1, fun L hL d => ?_⟩
            by_cases o' : L = l
            · exact ((rel.tossed l' (old l' o h)).1 (d ▸ o' ▸ now)).elim
            · exact (rel.tossed l' (old l' o h)).2 L (old L o' hL) d

theorem fixed_game (Cs Q) (A : Adversary p (Bytes × Sig)) : fixed (V := fun _ => Out) g (game C Cs Q A) True = mean (ideal Stock.key) fun key =>
    mean (lawWith (left g key) (around C Cs Q A) {}) fun r => ind (acc g key.pub.pk r.1.1.1 r.1.1.2 ∧ r.1.2.key ≠ none ∧ r.1.1.1 ∉ r.1.2.signed) := by
  have e (key : Key) : (fun x s => fixed (V := fun _ => Out) g (keeper (p := p) key x s)) = left g key := by
    funext x s; rcases x with x | x
    · rfl
    · exact fixed_sample g _
  simp only [game, fixed_bind, fixed_sample, bind_true, fixed_served, e, fixed_accepts (g := g) (h := call) (f := g) (fun _ => rfl),
    PMF.pure_bind, fixed_pure, pure_true]

theorem stepAdapt (use : OneUse) : StepAdapt := by
  intro p C Cs Q A h m ok calls
  have keepers (n) : ∃ t, p.keeper (.coin n) t ∉ C := by
    by_contra all
    have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := C) (p.keeper (.coin n)) (fun t _ => not_not.1 fun d => all ⟨t, d⟩)
      (ok.1.keepers.1 _).injOn
    rw [Finset.card_univ, Fintype.card_fin] at this
    have := ok.2.1; omega
  have := Whole.lift (fun _ : Bytes => unif Out) (game C Cs Q A) (flagged (adapted C Cs Q A)) (pure False) (pure False) 1
    ((m : ℝ≥0∞) / 2 ^ 256) fun g => by
      rw [fixed_false, add_zero, add_zero, one_mul, fixed_game, fixed_flagged, ← mean_add_const]
      refine mean_mono _ fun key _ => ?_
      have := adapt_le (g := g) (key := key) keepers
        (φ := fun r : (Bytes × Sig) × Book p => ind (acc g key.pub.pk r.1.1 r.1.2 ∧ r.2.key ≠ none ∧ r.1.1 ∉ r.2.signed)) (fun _ => ind_le_one _)
        (around C Cs Q A) (use p C Cs Q _ A ok) (tracks_around A) (plus_calls calls) (V := {}) (s := {}) (W := {}) (asked := [])
        ⟨rfl, rfl, False.elim, nofun, nofun, nofun, fun _ _ _ _ => rfl, fun _ e => (e rfl).elim, fun _ e => (e rfl).elim, fun _ e => (e rfl).elim⟩
      rw [adapted, mean_lawWith_map]
      simpa only [pending, List.countP_nil, zero_add] using this
  rw [one_mul, show lazy _ (pure False) _ True = 0 from (pure_true False).trans (ind_neg not_false), add_zero, add_zero, ← law_eq_lazy,
    ← law_eq_lazy] at this
  have e : (m : ℝ≥0∞) / 2 ^ 256 = .ofReal (m * bits 256) := by
    rw [MoulinCores.Join.bits_ofNat 256, ENNReal.ofReal_mul (by positivity), div_eq_mul_inv]
    simp only [one_div, ENNReal.ofReal_inv_of_pos (show (0 : ℝ) < 2 ^ 256 by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_natCast]
  rw [e] at this
  rw [add_comm]
  have b := MoulinCores.Join.bits_pos 256
  exact toReal_le_add_ofReal (PMF.apply_ne_top _ _) (by positivity) this

end OutsideTables.Ideal
