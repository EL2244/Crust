-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagStay`.
import MoulinHelped.Adaptive.Static.Proof.Fast.TagBlindBase
import MoulinHelped.Adaptive.Static.Proof.Fast.TagBumpLaws
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Tags
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Hand
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {s s' : State G} {Γ : Ghost G} {w w' : World G} {ds : List (Due G)} {C : Crowd G} {no : Option ℕ}

section
variable (dr : s'.fast.drawn = s.fast.drawn)
include dr
theorem drew_same : drew s' = drew s := by unfold drew; rw [dr]
theorem notes_same : notes s' = notes s := by unfold notes; rw [drew_same dr]
theorem errs_same : first s' = first s ∧ errs s' = errs s := by
  have : first s' = first s := by unfold first; rw [drew_same dr]
  exact ⟨this, by unfold errs; rw [this]⟩
theorem filled_same : keyGap s' = keyGap s ∧ filled s' = filled s := by
  have : keyGap s' = keyGap s := by unfold keyGap; rw [drew_same dr]
  exact ⟨this, by unfold filled; rw [this]⟩
theorem crowds_same (h : w'.committed = w.committed) : crowds s' w' ds = crowds s w ds :=
  crowds_passed ((virt_passed h s').trans (by unfold virt; rw [notes_same dr]))
end
theorem reached_mono {i d} (sub : s.tags ⊆ s'.tags) (r : s.Reached C i d) : s'.Reached C i d :=
  ⟨r.1, r.2, r.3, fun n hn j hj => let ⟨τ, hτ, x⟩ := r.4 n hn j hj; ⟨τ, sub hτ, x⟩, r.5, r.6⟩
theorem elim_congr {α β : Type} {o : Option α} {b : β} {f f' : α → β} (h : ∀ a, o = some a → f a = f' a) : o.elim b f = o.elim b f' := by
  cases o
  exacts [rfl, h _ rfl]
theorem Calm.sub (h : Calm s Γ w ds s' no) : s.tags ⊆ s'.tags := by
  rcases h.2 with h | ⟨τ, h, -⟩ <;> rw [h]
  exact List.subset_cons_self ..
theorem Calm.shut (h : Calm s Γ w ds s' no) (hC : C ∈ crowds s w ds) (ne : some C.no ≠ no) : Shut s' C Γ ↔ Shut s C Γ := by
  refine ⟨fun x => ⟨x.1, x.2.1, fun ⟨τ, hτ, y⟩ => x.2.2 ⟨τ, h.sub hτ, y⟩⟩, fun x => ⟨x.1, x.2.1, fun ⟨τ, hτ, y⟩ => ?_⟩⟩
  rcases h.2 with e | ⟨τ', e, k⟩ <;> rw [e] at hτ
  · exact x.2.2 ⟨τ, hτ, y⟩
  · rcases List.mem_cons.1 hτ with rfl | hτ
    exacts [ne ((k C hC x.1).1 y x), x.2.2 ⟨τ, hτ, y⟩]
variable (hG : G.Ok) (good : Good s Γ g w ds) (T : s'.Tidy g (crowds s w ds)) (h : Calm s Γ w ds s' no)
include hG good T h
theorem coin_same (hC : C ∈ crowds s w ds) {k} (hk : k ≠ 0) (x : (drew s C.no k).isSome) : C.rep (coinDigest s' C) 1 = C.rep (coinDigest s C) 1 := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 x
  obtain ⟨m, t, i, d, re, st, -⟩ := good.drawn hC hk hv
  have l : C.lag 2 < C.at d := st.2 ▸ lag_lt (by decide) (mem_Icc.1 m).1
  exact (rep_coin hG T hC t (reached_mono h.sub re) l).trans (rep_coin hG good.well.tidy hC t re l).symm
theorem loc_same (hC : C ∈ crowds s w ds) (n : Noise G) : loc s' C Γ n = loc s C Γ n ∧ mend s' C Γ = mend s C Γ ∧ (Fooled s' C ↔ Fooled s C) := by
  unfold loc mend Fooled
  rw [drew_same h.1, notes_same h.1, (errs_same h.1).1, (errs_same h.1).2]
  by_cases x : ∃ k ≠ 0, (drew s C.no k).isSome
  · obtain ⟨k, hk, x⟩ := x
    have e := coin_same hG good T h hC hk x
    simp only [first_congr e, l_congr e, y_congr e, z_congr e, errs_congr e, and_self]
  · have z (k) (hk : k ≠ 0) : ¬ (drew s C.no k).isSome := fun c => x ⟨k, hk, c⟩
    simp only [z 3 (by decide), z 4 (by decide), z 5 (by decide), Bool.false_eq_true, if_false, false_and, and_self]
theorem realGap_same (n : Noise G) : realGap s' Γ (crowds s w ds) n = realGap s Γ (crowds s w ds) n := by
  have e {m C} (e : (crowds s w ds)[m]? = some C) := loc_same hG good T h (List.mem_of_getElem? e) n
  unfold realGap
  refine congr (congr (congrArg Gap.mk (funext fun m => ?_)) (funext₂ fun m j => ?_)) (by rw [(filled_same h.1).1])
  · exact elim_congr fun C x => by rw [(e x).1]
  · exact elim_congr fun C x => by rw [(filled_same h.1).2, notes_same h.1, (e x).1, (e x).2.1]
theorem good_same (W : Well (virt w' s') g s' ds) (ps : w'.committed = w.committed) (pt : ∀ d i j, w.Parted d i j → w'.Parted d i j) : Good s' Γ g w' ds := by
  have cs := crowds_same (ds := ds) h.1 ps
  have bar {d j} (b : Barred d w j) : Barred d w' j := ⟨b.1, let ⟨i, hi, x⟩ := b.2; ⟨i, hi, x.imp (pt _ _ _) (pt _ _ _)⟩⟩
  have N := good.noted
  refine ⟨W, good.len, cs ▸ ⟨?_, fun C hC t τ hτ k hk st => ?_, ?_, fun C hC m v hv => ?_, ?_, ?_⟩, cs ▸ fun C hC => ?_⟩
  · rw [drew_same h.1, (errs_same h.1).2]
    exact fun no k v x => (N.drawn no k v x).imp_right fun ⟨a, C, b, t, i, d, re, y⟩ => ⟨a, C, b, t, i, d, reached_mono h.sub re, y⟩
  · rw [drew_same h.1]
    rcases h.2 with e | ⟨τ', e, x⟩ <;> rw [e] at hτ
    · exact N.sent C hC t τ hτ k hk st
    · rcases List.mem_cons.1 hτ with rfl | hτ
      exacts [(x C hC t).2 k hk st, N.sent C hC t τ hτ k hk st]
  · rw [notes_same h.1]; exact N.zero
  · rw [drew_same h.1] at hv ⊢
    obtain ⟨a, b⟩ := N.base C hC m v hv
    exact ⟨a, b.trans (by rw [record_congr (coin_same hG good T h hC (by decide) a)])⟩
  · rw [drew_same h.1]; exact N.based
  · rw [drew_same h.1]; exact N.made
  · have H := good.hides C hC
    split_ifs at H ⊢
    swap
    · exact H
    refine ⟨?_, ?_, ?_, ?_, H.prod, fun x => let ⟨j, hj, b⟩ := H.stuck x; ⟨j, hj, bar b⟩⟩
    · rw [(filled_same h.1).2, notes_same h.1]; exact fun x j hj b => H.sum x j hj fun c => b (bar c)
    · rw [(filled_same h.1).2]; exact H.make
    · rw [(filled_same h.1).1, (filled_same h.1).2, drew_same h.1]; exact H.hand
    · rw [(filled_same h.1).2]; exact H.test
theorem bad_back (ps : w'.committed = w.committed) (b : Bad s' Γ w' ds) : Bad s Γ w ds ∨ ∃ C ∈ crowds s w ds, some C.no = no ∧ Rooted s' C := by
  obtain ⟨C, hC, st, x⟩ := b
  rw [crowds_same h.1 ps] at hC
  rcases x with x | x
  · by_cases e : some C.no = no
    · exact .inr ⟨C, hC, e, x⟩
    refine .inl ⟨C, hC, st, .inl ⟨x.1, not_not.1 fun c => ((h.shut hC e).2 ⟨x.1, st, c⟩).2.2 x.2.1, fun τ hτ y => ?_⟩⟩
    have := x.2.2 τ (h.sub hτ) y
    rwa [RootAt, (errs_same h.1).2] at this
  · exact .inl ⟨C, hC, st, .inr ((loc_same hG good T h hC 0).2.2.1 x)⟩
omit hG good T h in
theorem stays : Stays := by
  intro G g s s' Γ w w' ds hG good W ps pt
  have tidy {no} (h : Calm s Γ w ds s' no) : s'.Tidy g (crowds s w ds) := crowds_same (ds := ds) h.1 ps ▸ W.tidy
  have idx {m : ℕ} {C : Crowd G} (e : (crowds s w ds)[m]? = some C) : C.no = m := (good.well.tidy.crowds.2 m C e).1
  refine ⟨fun h => ⟨good_same hG good (tidy h) h W ps pt, add_le_add ?_ (le_of_eq ?_), fun n => ?_⟩, fun C j d v hC sh st tags h un =>
    ⟨good_same hG good (tidy h) h W ps pt, ?_, fun n => ?_⟩⟩
  · split_ifs with x y
    exacts [le_rfl, absurd ((bad_back hG good (tidy h) h ps x).resolve_right fun ⟨_, _, e, _⟩ => nomatch e) y, zero_le, le_rfl]
  · unfold budget
    rw [crowds_same h.1 ps, drew_same h.1]
    congr 3
    refine sum_congr rfl fun m _ => ?_
    rcases e : (crowds s w ds)[m]? with _ | C
    · rfl
    · simp only [Option.elim, h.shut (List.mem_of_getElem? e) nofun]
  · rw [crowds_same h.1 ps]
    refine ⟨realGap_same hG good (tidy h) h n, funext fun m => ?_⟩
    unfold mask
    rcases e : (crowds s w ds)[m]? with _ | C
    · rfl
    · simp only [Option.elim, h.shut (List.mem_of_getElem? e) nofun]
  all_goals have op : ¬ Shut s' C Γ := fun x => x.2.2 ⟨(j, d, v), tags ▸ List.mem_cons_self, st⟩
  · have count : budget s' Γ w' ds + 192 = budget s Γ w ds := by
      unfold budget
      rw [crowds_same h.1 ps, drew_same h.1, add_assoc]
      have lt : C.no ∈ range ds.length := mem_range.2 (by simpa [World.crowds] using (List.getElem?_eq_some_iff.1 hC).1)
      rw [← add_sum_erase _ _ lt, ← add_sum_erase _ _ lt, hC]
      simp only [Option.elim, if_neg op, if_pos sh]
      rw [sum_congr rfl fun m hm => (?_ : _ = (crowds s w ds)[m]?.elim 0 fun C =>
        (if Shut s C Γ then 192 else 0) + if Tests C ∧ ¬ Γ.stuck C.no ∧ drew s m 5 = none then 2 else 0)]
      · simp only [Option.elim]; omega
      · rcases e : (crowds s w ds)[m]? with _ | C'
        · rfl
        · simp only [h.shut (List.mem_of_getElem? e) fun c => ne_of_mem_erase hm ((idx e).symm.trans (Option.some.inj c)), Option.elim]
    rw [pot, pot, if_neg un, zero_add, ← count, Nat.cast_add, add_mul, add_assoc, Nat.cast_ofNat, mul_one_div (192 : ℝ≥0∞)]
    refine add_le_add ?_ le_rfl
    split_ifs with x y
    · rfl
    · obtain ⟨C', hC', e, rt⟩ := (bad_back hG good (tidy h) h ps x).resolve_left un
      obtain rfl := Option.some.inj ((good.at hC').symm.trans (Option.some.inj e ▸ hC))
      have := rt.2.2 (j, d, v) (tags ▸ List.mem_cons_self) st
      rw [RootAt, (errs_same h.1).2] at this
      exact absurd this y
    all_goals exact zero_le
  · rw [crowds_same h.1 ps]
    refine ⟨realGap_same hG good (tidy h) h n, funext fun m => ?_⟩
    by_cases c : m = C.no
    · subst c; rw [update_self, mask, hC]; exact if_neg op
    rw [update_of_ne c]
    unfold mask
    rcases e : (crowds s w ds)[m]? with _ | C'
    · rfl
    · simp only [Option.elim, h.shut (List.mem_of_getElem? e) fun x => c ((idx e).symm.trans (Option.some.inj x))]
end MoulinHelped.Adaptive.Tags
