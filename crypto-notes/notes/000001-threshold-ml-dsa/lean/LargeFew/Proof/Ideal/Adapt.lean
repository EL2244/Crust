import LargeFew.Proof.Ideal.Tells
import LargeFew.Proof.Ideal.Pairs
import LargeFew.Proof.Ideal.Later
import LargeFew.Proof.Ideal.Ruled
import LargeTables.Proof.Signer.Fixed
import MoulinCores.Proof.Matrices

/-! # The adapter on the vault for large groups is the vault of the ideal steps, but for later names and until seeds are guessed -/
noncomputable section
namespace LargeFew.Ideal
open Common Common.KeyOnly Function Classical
open MoulinCores (bits Good smoothFactor)
open MoulinCores.Hash (fixed_served)
open MoulinTables (Name Plus KeyTest lookUp)
open LargeTables.Signer.Ruled (withHash)
open scoped ENNReal
variable {p : Profile} {α : Type} {C : Finset p.Helper} {g : Bytes → Out} {key : Key} {Q : ℕ}

/-- The named pairs at lists whose coin has no complete list. -/
def pending (u : Used p) (asked : List (Asked p)) : ℕ := asked.countP fun z => u.lists z.2.coin = none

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

theorem seed_guess (S : List Word) : mean (unif Word) (fun u => ind (u ∈ S)) ≤ (S.length : ℝ≥0∞) / 2 ^ 256 := by
  have c : (Fintype.card Word : ℝ≥0∞) = 2 ^ 256 := by rw [show Fintype.card Word = 2 ^ 256 by simp]; norm_num
  rw [← c]
  refine mean_unif_set {w | w ∈ S} _ ?_
  rw [← List.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast List.toFinset_card_le _
theorem guess_le (T : Seeds p × Listing p × ℕ → Option Plus) (asked : List (Asked p)) (l : Listing p) (j) (e : Seeds p) {u u' : Used p}
    (now : u.lists l.coin = none) (after : ∀ n, u'.lists n = none → n ≠ l.coin ∧ u.lists n = none) (inv : ∀ e i, T (e, l, i) ≠ none → (e, l) ∈ asked) :
    mean (unif Word) (fun v => ind (∃ i, T (update e j v, l, i) ≠ none)) + pending u' asked / 2 ^ 256 ≤ (pending u asked : ℝ≥0∞) / 2 ^ 256 := by
  let mine := asked.filter fun z => z.2 = l
  have a : mean (unif Word) (fun v => ind (∃ i, T (update e j v, l, i) ≠ none)) ≤ (mine.length : ℝ≥0∞) / 2 ^ 256 := by
    refine le_trans (mean_ind_mono _ ?_) ((seed_guess (mine.map (·.1 j))).trans_eq (by rw [List.length_map]))
    rintro v - ⟨i, e⟩
    exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨inv _ i e, by simp⟩, update_self ..⟩
  have b : mine.length + pending u' asked ≤ pending u asked := by
    simp only [mine, pending, ← List.countP_eq_length_filter]
    clear a inv mine
    induction asked with
    | nil => simp
    | cons z asked ih =>
      simp only [List.countP_cons, decide_eq_true_eq]
      by_cases e : z.2 = l
      · rw [if_pos e, if_neg (fun d => (after _ d).1 (by rw [e])), if_pos (e ▸ now)]; omega
      · rw [if_neg e]
        by_cases d : u'.lists z.2.coin = none
        · rw [if_pos d, if_pos (after _ d).2]; omega
        · rw [if_neg d]; split_ifs <;> omega
  refine (add_le_add_left a _).trans ?_
  rw [← ENNReal.add_div, ← Nat.cast_add]
  gcongr

variable (key) in
/-- The two vaults hold the same values, the sums of first names fit, and the tables of H₊ agree. -/
structure Rel (u : Used p) (k : Prop) (V : Vault p) (s : Link p) (W : LargeTables.Vault p.makers) (asked : List (Asked p)) (S : Finset Name) : Prop where
  (nonces : V.nonces = W.nonces) (kits : V.kits = W.kits)
  keyed : k → KeyTest key.2 ∧ s.A = key.1.2
  begun : ∀ a, (s.sums a = none ↔ u.names a = []) ∧ (a ∈ S ↔ u.names a ≠ [])
  made : ∀ a, u.names a ≠ [] → .attempt a ∈ u.made
  first : ∀ a x, (u.names a).getLast? = some x → (s.sums a).getD 0 + W.masks a = modq (∑ t, V.noise x a t).1
  listed : ∀ n l, u.lists n = some l → ∀ y ∈ l, (u.names y.attempt).getLast? = some n.1
  tied : ∀ e l i κ, s.tossed l = some (e, κ) → V.shifts (e, l, i) = W.shifts (κ, l.inner, i)
  own : ∀ e l i, (∀ κ, s.tossed l ≠ some (e, κ)) → V.shifts (e, l, i) = s.shifts (e, l, i)
  tossed : ∀ l, s.tossed l ≠ none → u.lists l.coin ≠ none ∧ ∀ l', s.tossed l' ≠ none → l'.coin = l.coin → l' = l
  below : ∀ z, W.shifts z ≠ none → ∃ n, u.lists n ≠ none ∧ z.2.1.coin = n.1.code n.2
  asked : ∀ e l i, V.shifts (e, l, i) ≠ none → u.lists l.coin = none → (e, l) ∈ asked

variable (g key) in
abbrev left := withHash g (Vault.answer (p := p) key)
variable (g key) in
abbrev below := withHash g (LargeTables.Vault.answer (p := p.makers) key)

theorem mean_step {β : Type} {q : PMF β} {f f' : β → ℝ≥0∞} {K c : ℝ≥0∞} (h : ∀ b ∈ q.support, f b ≤ K * (f' b + c)) : mean q f ≤ K * (mean q f' + c) :=
  (mean_mono _ h).trans_eq (by rw [mean_mul, mean_add_const])
theorem mean_bad {β : Type} {q : PMF β} {f f' : β → ℝ≥0∞} (B : β → Prop) (c : ℝ≥0∞) {K d : ℝ≥0∞} (hK : 1 ≤ K) (one : ∀ b, f b ≤ 1)
    (h : ∀ b ∈ q.support, ¬ B b → f b ≤ K * (f' b + c)) (hd : mean q (fun b => ind (B b)) + c ≤ d) : mean q f ≤ K * (mean q f' + d) := by
  refine (mean_le_add_bad _ one h).trans ?_
  rw [mean_mul, mean_add_const]
  calc _ ≤ K * (mean q f' + c) + K * mean q (fun b => ind (B b)) := add_le_add_right (le_mul_of_one_le_left' hK) _
    _ = K * (mean q f' + (mean q (fun b => ind (B b)) + c)) := by ring
    _ ≤ _ := by gcongr
theorem one_le_factor (n : ℕ) : (1 : ℝ≥0∞) ≤ .ofReal smoothFactor ^ n :=
  one_le_pow₀ (ENNReal.one_le_ofReal.2 MoulinCores.one_le_smoothFactor)

theorem adapt_le (ok : p.Ok) (hC : C.card ≤ p.f) (good : Good key.1.2) {φ : α → ℝ≥0∞} (hφ : ∀ a, φ a ≤ 1) {P} (c : Code p α) {u k log V s W asked S n}
    (obeys : Obeys Q c u) (tracks : Tracks C P c k log) (calls : Names c asked n) (rel : Rel key u k V s W asked S) :
    mean (lawWith (left g key) c V) (φ ·.1) ≤ .ofReal smoothFactor ^ room Q S u *
      (mean (lawWith (below g key) (c.serve adapt s) W) (φ ·.1.1) + (pending u asked + n : ℕ) / 2 ^ 256) := by
  induction c generalizing u k log V s W asked S n with
  | ret a => simp only [lawWith, Prog.serve, mean_pure]; exact le_self_add.trans (le_mul_of_one_le_left' (one_le_factor _))
  | draw q f ih =>
    simp only [lawWith, Prog.serve, mean_bind]
    exact mean_step fun b hb => ih b (obeys b) (tracks b) (calls b hb) rel
  | ask x f ih =>
    rw [Prog.serve, ← bind_eq, mean_lawWith_seq, lawWith, mean_bind]
    have hk := tracks.1
    rcases x with x | x
    · simp only [adapt, LargeTables.hash, mean_lawWith_map, lawWith_call, withHash, mean_pure]
      exact ih _ (obeys _) (tracks.2 _) (calls.2 _) { rel with keyed := fun i => rel.keyed (i.resolve_right id) }
    have next (r V s W S) := @ih r (u.note x r) (k ∨ shows (.inr x) r) (logs (.inr x) ++ log) V s W _ S _ (obeys.2 r) (tracks.2 r) (calls.2 r)
    have quiet (h : ∀ r, ¬ shows (.inr x) r) (r) (i : k ∨ shows (.inr x) r) := rel.keyed (i.resolve_right (h r))
    cases x with
    | key =>
      simp only [adapt, LargeTables.vault, mean_lawWith_map, lawWith_call, withHash, Vault.answer, LargeTables.Vault.answer, pure, mean_pure]
      refine next _ _ _ _ S ?_
      refine { rel with keyed := fun i => ?_ }
      by_cases t : KeyTest key.2
      · exact ⟨t, by rw [if_pos t]; rfl⟩
      · exact (t (rel.keyed (i.resolve_right fun e => e (if_neg t))).1).elim
    | nonce a =>
      simp only [adapt, LargeTables.vault, mean_lawWith_map, lawWith_call, withHash, Vault.answer, LargeTables.Vault.answer, bind, pure,
        PMF.monad_map_eq_map, mean_map, mean_bind, mean_pure]
      refine mean_step fun x _ => le_trans (mean_const (unif (Vec 5 Fq)) _).ge (mean_step fun μ _ => next _ _ _ _ S ?_)
      refine { rel with
        nonces := by simp only [rel.nonces], keyed := quiet (fun _ => id) (), made := fun b hb => .inr (rel.made b hb), first := fun b y hb => ?_ }
      have ne : b ≠ a := fun e => obeys.1 (e ▸ rel.made b fun e' => by simp [Used.note, e'] at hb)
      simpa only [update_of_ne ne] using rel.first b y hb
    | kit κ =>
      simp only [adapt, LargeTables.vault, mean_lawWith_map, lawWith_call, withHash, Vault.answer, LargeTables.Vault.answer, bind, pure,
        PMF.monad_map_eq_map, mean_map, mean_bind, mean_pure]
      refine mean_step fun _ _ => next _ _ _ _ S ?_
      exact { rel with kits := by simp only [rel.kits], keyed := quiet (fun _ => id) (), made := fun b hb => .inr (rel.made b hb) }
    | seed =>
      simp only [adapt, mean_lawWith_map, mean_lawWith_sample, withHash, Vault.answer, PMF.monad_map_eq_map, mean_map]
      exact mean_step fun v _ => next _ _ _ _ S { rel with keyed := quiet (fun _ => id) v }
    | commit x a D split =>
      obtain ⟨hk, rfl, split, rfl⟩ := hk
      have few : (corrupt C x a).card ≤ p.f :=
        le_trans (Finset.card_le_card_of_injOn (p.maker x a) (fun t ht => (Finset.mem_filter.1 ht).2) (ok.distinct x a).injOn) hC
      have names (r b) : (u.note (.commit x a (corrupt C x a) (split.fixed (corrupt C x a) a)) r).names b =
          if b = a then x :: u.names a else u.names b := update_apply ..
      have made (r b) (hb : (u.note (.commit x a (corrupt C x a) (split.fixed (corrupt C x a) a)) r).names b ≠ []) : .attempt b ∈ u.made := by
        rw [names] at hb
        split_ifs at hb with d
        exacts [d ▸ obeys.1.1, rel.made b hb]
      have last (r b y) (h : (u.names b).getLast? = some y) :
          ((u.note (.commit x a (corrupt C x a) (split.fixed (corrupt C x a) a)) r).names b).getLast? = some y := by
        rw [names]
        split_ifs with d
        · subst d; rw [List.getLast?_cons, h]; rfl
        · exact h
      have other (b y) (h : (u.names b).getLast? = some y) (w) : update V.noise x (update (V.noise x) a w) y b = V.noise y b := by
        by_cases d : y = x
        · subst d
          rw [update_self, update_of_ne]
          rintro rfl
          exact obeys.1.2.1 (List.mem_of_getLast? h)
        · rw [update_of_ne d]
      by_cases e : u.names a = []
      · have new : a ∉ S := fun h => ((rel.begun a).2.1 h) e
        simp only [adapt, if_pos ((rel.begun a).1.2 e), LargeTables.vault, mean_lawWith_map, lawWith_call, withHash, Vault.answer,
          LargeTables.Vault.answer, bind, pure, mean_bind, mean_pure, rel.nonces, (rel.keyed hk).2, image_eq]
        refine mean_step fun y _ => ?_
        rw [← room_first (x := x) (r := image key.1.2 (∑ t, y t)) new e (obeys.1.2.2.2 e)]
        refine next _ _ _ _ (insert a S) ?_
        refine { rel with
          nonces := rfl, keyed := fun i => ⟨(rel.keyed hk).1, rfl⟩, begun := fun b => ?_, made := made _, first := fun b z hb => ?_
          listed := fun m l h z hz => last _ _ _ (rel.listed m l h z hz) }
        · rw [names]
          by_cases d : b = a
          · subst d; simp
          · simpa only [update_of_ne d, if_false, Finset.mem_insert, d, false_or] using rel.begun b
        · rw [names] at hb
          by_cases d : b = a
          · subst d
            rw [if_pos rfl, e] at hb
            cases hb
            simp
          · rw [if_neg d] at hb
            simpa only [update_of_ne d, other b z hb] using rel.first b z hb
      · have old : a ∈ S := (rel.begun a).2.2 e
        simp only [adapt, if_neg fun h => e ((rel.begun a).1.1 h), mean_lawWith_map, mean_lawWith_sample, withHash, Vault.answer, bind, pure,
          mean_bind, mean_pure]
        rw [← room_later (x := x) (D := corrupt C x a) (s := split.fixed (corrupt C x a) a) (r := 0) old e obeys.1.2.2.1, pow_succ', mul_assoc,
          ← mean_add_const, ← mean_mul]
        refine le_trans (mean_mono _ fun y _ => next _ _ _ _ S ?_) (le_of_eq_of_le (by rfl) (later_ratio ok.base good few (LargeTables.Split.fixed_sums ok.base few split a) _ _))
        refine { rel with
          keyed := quiet (fun _ => id) 0, begun := fun b => ?_, made := made _, first := fun b z hb => ?_
          listed := fun m l h z hz => last _ _ _ (rel.listed m l h z hz) }
        · rw [names]
          by_cases d : b = a
          · subst d; simpa [old] using fun h => e ((rel.begun b).1.1 h)
          · simpa only [if_neg d] using rel.begun b
        · have hb' : (u.names b).getLast? = some z := by
            rw [names] at hb
            split_ifs at hb with d
            · subst d; rwa [List.getLast?_cons_of_ne_nil e] at hb
            · exact hb
          simpa only [other b z hb'] using rel.first b z hb'
    | number a κ c =>
      simp only [adapt, LargeTables.vault, mean_lawWith_map, lawWith_call, withHash, Vault.answer, LargeTables.Vault.answer, pure, mean_pure,
        rel.nonces, rel.kits]
      refine next _ _ _ _ S ?_
      exact { rel with keyed := quiet (fun _ => id) 0 }
    | verdict x a κ c v =>
      simp only [adapt, LargeTables.vault, mean_lawWith_map, lawWith_call, withHash, Vault.answer, LargeTables.Vault.answer, pure, mean_pure,
        rel.kits]
      obtain ⟨-, -, m, l, i, rfl, ⟨-, hl, -, y, hy, rfl, -⟩, -⟩ := obeys.1
      have e := rel.first _ _ (rel.listed m l hl y (List.mem_of_getElem? hy))
      have e' : Option.map (· + (s.sums y.attempt).getD 0) (if (W.kits κ).Passes (LargeTables.index v) then
          some (W.masks y.attempt + modq (scale c key.2.1)) else none) =
          if (W.kits κ).Passes (LargeTables.index v) then some (modq (∑ t, V.noise m.1 y.attempt t).1 + modq (scale c key.2.1)) else none := by
        split_ifs
        · rw [Option.map_some, ← e]; congr 1; abel
        · rfl
      rw [e']
      refine next _ _ _ _ S ?_
      exact { rel with keyed := quiet (fun _ => id) none }
    | plus e l i =>
      have le := calls.1
      have more : ((pending u (fresh (.inr (.plus e l i)) asked ++ asked) + (n - (fresh (.inr (.plus e l i)) asked).length) : ℕ) : ℝ≥0∞) / 2 ^ 256 ≤
          (pending u asked + n : ℕ) / 2 ^ 256 := by
        refine ENNReal.div_le_div_right (Nat.cast_le.2 ?_) _
        have := List.countP_le_length (p := fun z : Asked p => u.lists z.2.coin = none) (l := fresh (.inr (.plus e l i)) asked)
        simp only [pending, List.countP_append]; omega
      have seen (y : Plus) (e' l' i') (h : put V.shifts (e, l, i) y (e', l', i') ≠ none) (h' : u.lists l'.coin = none) :
          (e', l') ∈ fresh (.inr (.plus e l i)) asked ++ asked := by
        by_cases d : (e', l', i') = (e, l, i)
        · cases d
          by_cases m : (e, l) ∈ asked <;> simp [fresh, pairOf, m]
        · exact List.mem_append_right _ (rel.asked _ _ _ (by rwa [put_ne d] at h) h')
      simp only [withHash, Vault.answer, PMF.monad_map_eq_map, mean_map, mean_lookUp]
      by_cases t : ∃ κ, s.tossed l = some (e, κ)
      · obtain ⟨κ, t⟩ := t
        simp only [adapt, t, if_true, LargeTables.vault, mean_lawWith_map, lawWith_call, withHash, LargeTables.Vault.answer, PMF.monad_map_eq_map,
          mean_map, mean_lookUp, rel.tied e l i κ t]
        refine mean_step fun y _ => le_trans (next _ _ _ _ S ?_) (mul_le_mul_right (add_le_add_right more _) _)
        refine { rel with
          keyed := quiet (fun _ => id) y, tied := fun e' l' i' κ' t' => ?_, own := fun e' l' i' t' => ?_, below := fun z hz => ?_
          asked := seen y }
        · by_cases d : (e', l', i') = (e, l, i)
          · cases d; cases t.symm.trans t'; simp only [put_self]
          · have d' : (κ', l'.inner, i') ≠ (κ, l.inner, i) := fun h => d (by
              have hl : l' = l := (rel.tossed l (by simp [t])).2 l' (by simp [t']) (code_inj (congrArg (·.2.1.coin) h))
              subst hl; cases t.symm.trans t'; cases h; rfl)
            simp only [put_ne d, put_ne d', rel.tied e' l' i' κ' t']
        · have d : (e', l', i') ≠ (e, l, i) := fun h => by cases h; exact t' κ t
          simp only [put_ne d, rel.own e' l' i' t']
        · by_cases d : z = (κ, l.inner, i)
          · exact ⟨l.coin, (rel.tossed l (by simp [t])).1, d ▸ rfl⟩
          · exact rel.below z fun h => hz ((put_ne d).trans h)
      · have h : adapt (.inr (.plus e l i)) s = (fun r => (r.1, { s with shifts := r.2 })) <$> sample (lookUp s.shifts (e, l, i)) := by
          simp only [adapt]
          split
          · rename_i e' κ t'; exact if_neg fun d : e = e' => t ⟨κ, d ▸ t'⟩
          · rfl
        have t' : ∀ κ, s.tossed l ≠ some (e, κ) := fun κ d => t ⟨κ, d⟩
        simp only [h, mean_lawWith_map, mean_lawWith_sample, mean_lookUp, rel.own e l i t']
        refine mean_step fun y _ => le_trans (next _ _ _ _ S ?_) (mul_le_mul_right (add_le_add_right more _) _)
        refine { rel with keyed := quiet (fun _ => id) y, tied := fun e' l' i' κ' d => ?_, own := fun e' l' i' d => ?_, asked := seen y }
        · have d' : (e', l', i') ≠ (e, l, i) := fun h => by cases h; exact t' κ' d
          simp only [put_ne d', rel.tied e' l' i' κ' d]
        · by_cases d' : (e', l', i') = (e, l, i)
          · simp only [d', put_self]
          · simp only [put_ne d', rel.own e' l' i' d]
    | complete l j known =>
      have now : u.lists l.coin = none := obeys.1.1
      have lists (r m) : (u.note (.complete l j known) r).lists m = if m = l.coin then some l.positions else u.lists m := update_apply ..
      have after (r m) (h : (u.note (.complete l j known) r).lists m = none) : m ≠ l.coin ∧ u.lists m = none := by
        rw [lists] at h; split_ifs at h with d; exact ⟨d, h⟩
      have stays (r m) (h : u.lists m ≠ none) : (u.note (.complete l j known) r).lists m ≠ none := fun d => h (after r m d).2
      have listed (r m L) (h : (u.note (.complete l j known) r).lists m = some L) : ∀ y ∈ L, (u.names y.attempt).getLast? = some m.1 := by
        rw [lists] at h
        split_ifs at h with d
        · cases h; exact fun y hy => by rw [(obeys.1.2.2.2 y hy).1, d]; rfl
        · exact rel.listed m L h
      have guess := guess_le V.shifts asked l j (known.getD 0) now (after 0) fun e i h => rel.asked _ _ _ h now
      simp only [adapt, withHash, Vault.answer, PMF.monad_map_eq_map, mean_map, mean_lawWith_sample_seq]
      refine mean_bad (fun v => ∃ i, V.shifts (update (known.getD 0) j v, l, i) ≠ none) ((pending (u.note (.complete l j known) 0) asked + n : ℕ) / 2 ^ 256)
        (one_le_factor _) (fun _ => mean_le _ fun _ _ => hφ _) (fun v _ new => ?_) ?_
      swap
      · rw [Nat.cast_add, Nat.cast_add, ENNReal.add_div, ENNReal.add_div, ← add_assoc]
        exact add_le_add_left guess _
      have low (z) (h : W.shifts z ≠ none) : ∃ m, (u.note (.complete l j known) v).lists m ≠ none ∧ z.2.1.coin = m.1.code m.2 :=
        (rel.below z h).imp fun m i => ⟨stays _ _ i.1, i.2⟩
      cases known with
      | none =>
        rw [Option.elim_none, mean_lawWith_pure]
        refine next _ _ _ _ S ?_
        exact { rel with
          keyed := quiet (fun _ => id) v, listed := listed _, tossed := fun l' h => ⟨stays _ _ (rel.tossed l' h).1, (rel.tossed l' h).2⟩
          below := low, asked := fun e' l' i h h' => rel.asked _ _ _ h (after _ _ h').2 }
      | some e =>
        simp only [Option.elim_some, LargeTables.vault, mean_lawWith_call_seq, mean_lawWith_pure]
        simp only [withHash, LargeTables.Vault.answer, bind, pure, mean_bind, mean_pure, update_self]
        refine le_trans (mean_const (unif Digest) _).ge (mean_step fun κ _ => ?_)
        refine next _ _ _ _ S ?_
        refine { rel with
          keyed := quiet (fun _ => id) v, listed := listed _, tied := fun e' l' i κ' d => ?_, own := fun e' l' i d => ?_, tossed := fun l' h => ?_
          below := low, asked := fun e' l' i h h' => rel.asked _ _ _ h (after _ _ h').2 }
        · by_cases o : l' = l
          · subst o
            dsimp only at d; rw [update_self] at d; cases d
            refine (not_not.1 fun h => new ⟨i, h⟩).trans (Eq.symm (not_not.1 fun h => ?_))
            obtain ⟨m, hm, em⟩ := rel.below _ h
            exact hm (code_inj em ▸ now)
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
  set K : ℝ≥0∞ := .ofReal smoothFactor ^ ((p.N - 1) * Q) with hK
  have := Whole.lift (fun _ : Bytes => unif Out) (game C Cs Q A) (flagged (adapted C Cs Q A)) (pure False) (pure False) K
    (K * ((m : ℝ≥0∞) / 2 ^ 256) + 1 / 2 ^ 217) fun g => by
      rw [fixed_false, add_zero, add_zero, fixed_game, fixed_flagged, ← add_assoc, ← mul_add, ← mean_add_const, ← mean_mul]
      refine le_trans (mean_le_add_bad _ (fun _ => mean_ind_le_one ..) fun key _ good => ?_)
        (add_le_add_right (MoulinCores.Hash.bad_matrices MoulinCores.goodMatrices) _)
      have := adapt_le (g := g) (key := key) ok.1 ok.2.1 (not_not.1 good)
        (φ := fun r : (Bytes × Sig) × Book p => ind (acc g key.pub.pk r.1.1 r.1.2 ∧ r.2.key ≠ none ∧ r.1.1 ∉ r.2.signed)) (fun _ => ind_le_one _)
        (around C Cs Q A) (use p C Cs Q _ A ok) (tracks_around A) (names_around calls.2) (V := {}) (s := {}) (W := {}) (S := ∅)
        ⟨rfl, rfl, False.elim, fun _ => ⟨by simp, by simp⟩, fun _ e => (e rfl).elim, nofun, nofun, nofun, fun _ _ _ _ => rfl, fun _ e => (e rfl).elim,
          fun _ e => (e rfl).elim, fun _ _ _ e => (e rfl).elim⟩
      rw [adapted, mean_lawWith_map]
      simpa only [pending, List.countP_nil, zero_add, room, Finset.sum_empty, add_zero, Nat.sub_zero, mul_comm Q] using this
  rw [show lazy _ (pure False) _ True = 0 from (pure_true False).trans (ind_neg not_false), add_zero, add_zero, ← law_eq_lazy, ← law_eq_lazy] at this
  have s0 : 0 ≤ smoothFactor := zero_le_one.trans MoulinCores.one_le_smoothFactor
  have top : K ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have e := toReal_le_mul_add (PMF.apply_ne_top _ _) top (by finiteness) this
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, hK, ENNReal.toReal_pow, ENNReal.toReal_ofReal s0] at e
  rw [MoulinCores.Join.bits_ofNat 256, MoulinCores.Join.bits_ofNat 217]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one] at e
  unfold Pr
  rw [mul_one_div]
  linarith

end LargeFew.Ideal
