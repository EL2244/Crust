import RobustTables.Proof.Run.BareLink
import RobustTools.Proof.WordsLaw

/-! # The run for `u`: a message under words, from opened values -/
noncomputable section
namespace RobustTables.Run.Bare
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding room extend)
open Firm Firm.Course
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {U : Sets p.Party p.f}
  {val : Under → Under} {P : Pub Y C} {S : Priv Y C} {N : Notes Y C} {K : Stock Y} {b : Name} {j l : p.Party} {u : Y.Sight} {G : Y.Ground}

section
variable {H : Type} [Fintype H] {f : ℕ} {W : Wording H f} {L : W.Log} {c : W.Send} {x : W.Pos} {E O : Finset H} {t t₀ m : H → W.Msg}
theorem extend_both {R S : Type} [CommRing R] {π : Points H R} (T : Slots π S) (σ : Finset S) {τ τ' : S → R} {E : Finset H} {y y' : H → R}
    (h : ∀ s ∈ σ, τ s = τ' s) (h' : ∀ l ∈ E, y l = y' l) (j : H) : extend T σ τ E y j = extend T σ τ' E y' j := by
  refine RobustTools.Proof.Word.lagrange_congr _ _ (fun u hu => ?_) _
  rcases u with s | l
  · exact h s (by simpa using hu)
  · exact h' l (by simpa using hu)
/-- The log holds messages `m` of the honest senders `E` on the terms `t`, which are `t₀` for corrupt senders. -/
structure Holds (L : W.Log) (c : W.Send) (O E : Finset H) (t t₀ m : H → W.Msg) : Prop where
  own : c.j ∈ O ∧ c.j ∉ W.corrupt ∧ L.sent c.g c.j = none ∧ c.t = t c.j
  earlier : ∀ l, l ∈ E ↔ (l ∈ O ∧ l ∉ W.corrupt) ∧ L.sent c.g l ≠ none
  terms : ∀ l y, L.sent c.g l = some y → y.2.1 = t l ∧ l ∉ W.corrupt
  msgs : ∀ l, m l = orZero W ((L.sent c.g l).map (·.2.2))
  known : ∀ l ∈ W.corrupt, t l = t₀ l
theorem Holds.set (h : Holds L c O E t t₀ m) (crew : (c.frame x).P = O) : L.earlier c x = E := by
  ext l; simp [Wording.Log.earlier, crew, h.earlier]
theorem Holds.gap (h : Holds L c O E t t₀ m) {l} (hl : l ∈ W.corrupt ∨ l ∈ E) : L.gap c x l = if l ∈ W.corrupt then 0 else m l x - t l x := by
  rw [Wording.Log.gap, h.msgs]
  cases e : L.sent c.g l with
  | none => rw [if_pos (hl.resolve_right fun k => ((h.earlier l).1 k).2 e)]; rfl
  | some y => rw [if_neg (h.terms l y e).2, ← (h.terms l y e).1]; rfl
theorem Holds.early (h : Holds L c O E t t₀ m) (crew : (c.frame x).P = O) (few : #E < room (c.frame x).P (c.frame x).σ W.corrupt) (w) :
    L.message c w x = w x := (if_pos (crew ▸ h.own.1)).trans (if_pos (h.set crew ▸ few))
/-- A late packed message. -/
theorem Holds.packed [i : DecidableEq H] (h : Holds L c O E t t₀ m) (crew : (c.frame x).P = O) {σ} (how : (c.frame x).how = .inl σ)
    (full : ¬ #E < room (c.frame x).P (c.frame x).σ W.corrupt) (w) {τ} (hτ : ∀ s ∈ σ, (W.slots x).decode O (t · x) s = τ s) :
    L.message c w x = extend (W.slots x) σ τ (W.corrupt ∩ O ∪ E) (fun l => if l ∈ W.corrupt then t₀ l x else m l x) c.j := by
  obtain rfl : i = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim ..
  have hσ : (c.frame x).σ = σ := by simp [RobustTools.Shape.σ, how]
  have sub : E ⊆ O \ W.corrupt := fun l hl => mem_sdiff.2 ((h.earlier l).1 hl).1
  have k := (RobustTools.Proof.wordLater H (W.R x) W.S (W.pts x) (W.slots x) W.corrupt O E σ (t · x) (m · x) c.j sub h.own.1).1
    (by rw [crew, hσ] at full; exact not_lt.1 full)
  simp only [Wording.Log.message, h.set crew, if_neg full, how, Sum.elim_inl, h.own.2.2.2]
  rw [crew, if_pos h.own.1]
  refine (congrArg _ (extend_both _ _ (fun _ _ => rfl) (fun l hl => h.gap (by simp at hl; tauto)) _)).trans (k.trans ?_)
  refine extend_both _ _ hτ (fun l _ => ?_) _
  split_ifs with hl
  · rw [h.known l hl]
  · rfl
/-- The last unpacked message. -/
theorem Holds.sum [i : DecidableEq H] (h : Holds L c O E t t₀ m) (crew : (c.frame x).P = O) {s} (how : (c.frame x).how = .inr s)
    (few : #W.corrupt ≤ f) (many : 2 * f + 1 ≤ #O) (full : ¬ #E < room (c.frame x).P (c.frame x).σ W.corrupt) (w) :
    E = (O \ W.corrupt).erase c.j ∧ L.message c w x = ∑ l ∈ O, t l x - ∑ l ∈ W.corrupt ∩ O, t₀ l x - ∑ l ∈ E, m l x := by
  obtain rfl : i = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim ..
  have hσ : (c.frame x).σ = {s} := by simp [RobustTools.Shape.σ, how]
  have hj : c.j ∈ O \ W.corrupt := mem_sdiff.2 ⟨h.own.1, h.own.2.1⟩
  have cnt := (RobustTools.Proof.wordCount H W.S f W.corrupt O {s} few (by simpa using many)).2 (by simp)
  have le : E ⊆ (O \ W.corrupt).erase c.j := fun l hl =>
    mem_erase.2 ⟨fun e => ((h.earlier l).1 hl).2 (e ▸ h.own.2.2.1), mem_sdiff.2 ((h.earlier l).1 hl).1⟩
  have all : E = (O \ W.corrupt).erase c.j := eq_of_subset_of_card_le le (by rw [card_erase_of_mem hj]; rw [crew, hσ] at full; omega)
  have k := (RobustTools.Proof.wordLater H (W.R x) W.S (W.pts x) (W.slots x) W.corrupt O E ∅ (t · x) (m · x) c.j
    (le.trans (erase_subset ..)) h.own.1).2 all h.own.2.1
  refine ⟨all, ?_⟩
  simp only [Wording.Log.message, h.set crew, if_neg full, how, Sum.elim_inr, h.own.2.2.2]
  rw [crew, if_pos h.own.1, sum_congr rfl fun l hl => (h.gap (.inr hl)).trans (if_neg ((h.earlier l).1 hl).1.2), ← sub_eq_add_neg, k,
    sum_congr rfl fun l hl => congrFun (h.known l (mem_inter.1 hl).1) x]
end

omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
theorem frame_crew {x} (h : j ∈ (u.frame b x).P) : (u.frame b x).P = X.crew b := by
  rcases x with x | m | s <;> simp only [Sight.frame] at h ⊢ <;> split_ifs at h ⊢ <;> simp_all

/-- All other honest preparers have sent on this view, at a level or at Open. -/
def Last (N : Notes Y C) (b : Name) (j : p.Party) (u : Y.Sight) : Prop := u.said ≠ [] ∧ ∀ l ∈ (X.crew b \ C).erase j, N.msgs u.label l ≠ none

theorem msg_eq (fit : Fit Y C U) (hN : Named Y C U) (hS : Sums Y C U) (hv : ∀ v, reply (val v) = reply v) (good : Good U val P S) (hc : P.Clean)
    (link : Link val P S N K) (hG : P.ground b = some G) (hj : j ∈ X.crew b \ C) (hu : Reach P b u) (first : S.wl.sent u.label j = none)
    (w : (Y.words C).Msg) {o : Y.Masks} (ho : Last N b j u → o = part Y (cell u b) (opens u (val G.under) (S.masks b) b)) :
    S.wl.message (u.sending C U.1 (S.fill val b G) b j) w = bareMsg U N G b j u w o := by
  obtain ⟨sub, few, many⟩ := sizes fit b
  obtain ⟨s₁, s₂, s₃⟩ := hS fit (S.fill val b G) b u
  have h : Holds (W := Y.words C) S.wl (u.sending C U.1 (S.fill val b G) b j) (X.crew b) {l ∈ X.crew b \ C | N.msgs u.label l ≠ none}
      (fun l => (u.sending C U.1 (S.fill val b G) b l).t) (fun l => (u.sending C U.1 (plain G) b l).t) fun l => orZero (Y.words C) (N.msgs u.label l) := by
    refine ⟨⟨(mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2, first, rfl⟩, fun l => ?_, fun l y e => ?_, fun l => congrArg _ (link.msgs _ _),
      fun l hl => congrArg (·.t) (hN G _ _ b u l (sub hl)).1⟩
    · rw [mem_filter, mem_sdiff, link.msgs, Ne, Option.map_eq_none_iff]; rfl
    · obtain ⟨G', hG', -, h₂, u', ph, r, -⟩ := sent_view good hc hu e
      obtain rfl : G = G' := Option.some.inj (hG.symm.trans hG')
      exact ⟨h₂, (mem_sdiff.1 (good.runs _ _ _ _ r).1).2⟩
  funext x
  by_cases hx : j ∈ (u.frame b x).P
  swap
  · exact (if_neg hx).trans (if_neg hx).symm
  have crew := frame_crew hx
  by_cases full : #{l ∈ X.crew b \ C | N.msgs u.label l ≠ none} < room (u.frame b x).P (u.frame b x).σ C
  · exact (h.early crew full w).trans ((if_pos hx).trans (if_pos full)).symm
  refine Eq.trans ?_ ((if_pos hx).trans (if_neg full)).symm
  have ne : (u.frame b x).P ≠ ∅ := ne_empty_of_mem hx
  have last (said : 0 < u.said.length) (all : {l ∈ X.crew b \ C | N.msgs u.label l ≠ none} = (X.crew b \ C).erase j) :
      o = part Y (cell u b) (opens u (val G.under) (S.masks b) b) :=
    ho ⟨List.length_pos_iff.1 said, fun l hl => by rw [← all] at hl; exact (mem_filter.1 hl).2⟩
  rcases x with y | k | s
  · exact h.packed crew rfl full w fun s hs => (s₁ y ne s hs).trans (congrArg (slotted Y · b y s) (hv _))
  · have due : 1 ≤ u.said.length ∧ u.said.length ≤ (levels Y b).length := by
      by_contra n; exact ne (if_neg fun h => n ⟨h.1, h.2.1⟩)
    obtain ⟨all, e⟩ := h.sum crew rfl few many full w
    rw [e, last due.1 all, cell, if_pos due.2]
    exact congrArg (· - _ - _) ((s₂ k ne).trans (maskAt_part _ _ _).symm)
  · have due : u.said.length = (levels Y b).length + 1 := by
      by_contra n; exact ne (if_neg fun h => n h.1)
    obtain ⟨all, e⟩ := h.sum crew rfl few many full w
    rw [e, last (by omega) all, cell, if_neg (by omega)]
    exact congrArg (· - _ - _) (s₃ s ne)

theorem say_twin (fit : Fit Y C U) (hN : Named Y C U) (hS : Sums Y C U) (hM : Masked Y C U) (hv : ∀ v, reply (val v) = reply v) (good : Good U val P S)
    (hc : P.Clean) (link : Link val P S N K) (hG : P.ground b = some G) (hj : j ∈ X.crew b \ C) (hu : Reach P b u)
    (short : u.said.length < Sight.rounds Y b) (fair : Fair u b) (new : ∀ u' ph, P.runs j b = some (u', ph) → u'.said.length < u.said.length) :
    Twin (fun r r' => r.1 = r'.1 ∧ Link val P r.2 r'.2.1 r'.2.2) (valued U val (.say G b j u) S) (bareOps U val (.say G b j u) (N, K)) := by
  have first : S.wl.sent u.label j = none := not_sent good hc hu new le_rfl
  have old (said : u.said ≠ []) (u') (d : Done P S b u') : cell u' b ≠ cell u b ∧ cell u' b ≠ none :=
    not_or.1 fun e => d.2.2.2 j hj (not_sent good hc d.1 new (cell_le said short d.2.1 e))
  have msgs (y : (_ × _) × (Y.words C).Msg) (g l) : update N.msgs u.label (update (N.msgs u.label) j (some y.2)) g l =
      (update S.wl.sent u.label (update (S.wl.sent u.label) j (some (y.1.1, y.1.2, y.2))) g l).map (·.2.2) := by
    by_cases e : g = u.label
    · subst e; simp only [update_self]
      by_cases e : l = j
      · subst e; simp only [update_self, Option.map_some]
      · simp only [update_of_ne e, link.msgs]
    · simp only [update_of_ne e, link.msgs]
  have done (y foul b' u') (d : Done P { S with wl := ⟨update S.wl.sent u.label (update (S.wl.sent u.label) j (some y)), foul⟩ } b' u') :
      Done P S b' u' ∨ (b' = b ∧ u' = u ∧ Last N b j u) := by
    by_cases e : u'.label = u.label
    · obtain ⟨rfl, rfl⟩ := reach_unique hc d.1 hu (congrArg Prod.snd e)
      refine .inr ⟨rfl, rfl, d.2.1, fun l hl => ?_⟩
      have := d.2.2.2 l (mem_erase.1 hl).2
      simp only [update_self, update_of_ne (mem_erase.1 hl).1] at this
      rw [link.msgs]; simpa using this
    · exact .inl ⟨d.1, d.2.1, d.2.2.1, fun l hl => by simpa only [update_of_ne e] using d.2.2.2 l hl⟩
  have keep (y foul b' u') (d : Done P S b' u') :
      Done P { S with wl := ⟨update S.wl.sent u.label (update (S.wl.sent u.label) j (some y)), foul⟩ } b' u' := by
    refine ⟨d.1, d.2.1, d.2.2.1, fun l hl => ?_⟩
    have := d.2.2.2 l hl
    by_cases e : u'.label = u.label
    · simp only [e, update_self] at this ⊢
      by_cases e' : l = j
      · subst e'; simp
      · simpa only [update_of_ne e'] using this
    · simpa only [update_of_ne e] using this
  set c := u.sending C U.1 (S.fill val b G) b j with hcdef
  have e' : valued U val (.say G b j u) S = (drawMsg (Y.words C)).map fun w => (S.wl.message c w, { S with wl :=
      ⟨update S.wl.sent u.label (update (S.wl.sent u.label) j (some (c.frame, c.t, S.wl.message c w))), S.wl.foul ∨ S.wl.Fouls c⟩ }) := by
    simp only [valued, Wording.ideal, PMF.map_comp, comp_def, drawMsg]
    congr!
  by_cases last : Last N b j u
  · obtain ⟨-, near, hides⟩ := hM fit u (val G.under) b last.1 short
    have st₁ := link.stock b (cell u b) (ground_offers hG) fun u' d => (old last.1 u' d).1
    have st₂ := link.stock b none (ground_offers hG) fun u' d => (old last.1 u' d).2
    have ho := near _ _ st₁.2 st₂.2
    set o := part Y (cell u b) (opens u (val G.under) (K.1 b) b) with hdef
    have e : bareOps U val (.say G b j u) (N, K) = (drawMsg (Y.words C)).map fun w => (bareMsg U N G b j u w o,
        ⟨update N.msgs u.label (update (N.msgs u.label) j (some (bareMsg U N G b j u w o))), update N.shown b (N.shown b - part Y (cell u b) (N.shown b) + o)⟩,
        update K.1 b (K.1 b - part Y (cell u b) (K.1 b)), K.2 \ {(b, cell u b)}) := by
      have last' : u.said ≠ [] ∧ ∀ l ∈ (X.crew b \ C).erase j, N.msgs u.label l ≠ none := last
      have cond : (b, cell u b) ∈ K.2 ∧ Hides (part Y) (cell u b) (looked val (G.under, b, u)) := ⟨st₁.1, hides fair⟩
      simp only [bareOps, under, bared, lawWith_sample_seq, if_pos last', lawWith_call_seq, eager, if_pos cond, PMF.pure_bind, lawWith_pure,
        PMF.map_bind, PMF.pure_map]
      refine congrArg (PMF.bind _) (funext fun w => congrArg PMF.pure ?_)
      congr!
    rw [e, e']
    refine Twin.same_map _ fun w _ => ?_
    have em := msg_eq fit hN hS hv good hc link hG hj hu first w (o := o) fun _ => ho
    refine ⟨em, fun g l => by rw [← em]; exact msgs ((_, _), _) g l, fun b' G' u' hG' d => ?_, fun b' k hb nd => ?_⟩
    · rcases done _ _ _ _ d with d' | ⟨rfl, rfl, -⟩
      · refine Eq.trans ?_ (link.shown b' G' u' hG' d')
        by_cases eb : b' = b
        · subst eb; simp only [update_self, map_add, map_sub, hdef, part_other (old last.1 u' d').1, sub_zero, add_zero]
        · simp only [update_of_ne eb]
      · obtain rfl : G = G' := Option.some.inj (hG.symm.trans hG')
        simp only [update_self, map_add, map_sub, part_part, sub_self, zero_add, ho]
    · have st := link.stock b' k hb fun u' d => nd u' (keep _ _ _ _ d)
      by_cases eb : b' = b
      · subst eb
        have ne : cell u b' ≠ k := nd u ⟨hu, last.1, short, fun l hl => by
          by_cases e' : l = j
          · subst e'; simp
          · have := last.2 l (mem_erase.2 ⟨e', hl⟩)
            rw [link.msgs] at this
            simpa [update_of_ne e'] using this⟩
        refine ⟨⟨st.1, fun h => ne (Prod.mk.inj h).2.symm⟩, ?_⟩
        simp only [update_self, map_sub, part_other ne.symm, sub_zero]; exact st.2
      · exact ⟨⟨st.1, fun h => eb (Prod.mk.inj h).1⟩, by simp only [update_of_ne eb]; exact st.2⟩
  · have e : bareOps U val (.say G b j u) (N, K) = (drawMsg (Y.words C)).map fun w => (bareMsg U N G b j u w 0,
        ⟨update N.msgs u.label (update (N.msgs u.label) j (some (bareMsg U N G b j u w 0))), N.shown⟩, K) := by
      have last' : ¬ (u.said ≠ [] ∧ ∀ l ∈ (X.crew b \ C).erase j, N.msgs u.label l ≠ none) := last
      simp only [bareOps, under, bared, lawWith_sample_seq, if_neg last', pure_bind, lawWith_pure, PMF.map_bind, PMF.pure_map]
      congr!
    rw [e, e']
    refine Twin.same_map _ fun w _ => ?_
    have em := msg_eq fit hN hS hv good hc link hG hj hu first w (o := 0) fun h => absurd h last
    exact ⟨em, fun g l => by rw [← em]; exact msgs ((_, _), _) g l, fun b' G' u' hG' d => link.shown b' G' u' hG' ((done _ _ _ _ d).resolve_right fun h => last h.2.2),
      fun b' k hb nd => link.stock b' k hb fun u' d => nd u' (keep _ _ _ _ d)⟩

end RobustTables.Run.Bare
