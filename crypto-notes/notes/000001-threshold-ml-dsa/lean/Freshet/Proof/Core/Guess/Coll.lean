import Freshet.Proof.Core.Guess.StepB
/-! # Another slot with slot `n`'s message and salt

Salts are drawn uniformly at each binding, by the game for the other slots and by the simulating adversary for slot `n`.
For each other slot below `cap - 1`, the salt drawn last meets the other with chance `2^{-384}`, so another slot has slot
`n`'s message and salt with chance at most `(cap - 1) / 2^384`. The proof is a potential: the pairs of slot `n` and
another slot not yet both bound, each worth `2^{-384}`. -/
noncomputable section
namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Freshet.Core.Games Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- A slot's message and salt, once bound. -/
def bindOf (o : Option Slot) : Option (Bytes × Salt) := o.bind fun e => e.bound.map fun b => (b.msg, b.salt)

/-- The pairs of slot `n` and another slot below `cap - 1` that are not both bound. -/
def Ucount (S : Signer) (u : WS × State S) : ℕ :=
  ((range (S.cap - 1)).filter fun j => ¬ (u.1.nB.isSome ∧ (bindOf (u.2.slots j)).isSome)).card

/-- The potential. -/
def Ψc (S : Signer) (u : WS × State S) : ℝ≥0∞ := ind (CollS S u) + (Ucount S u : ℝ≥0∞) / 2 ^ 384

theorem collS_iff (u : WS × State S) :
    CollS S u ↔ ∃ j < S.cap - 1, ∃ p, bindOf (u.2.slots j) = some p ∧ u.1.nB = some p := by
  unfold CollS bindOf
  constructor
  · rintro ⟨j, e, b, hj, hs, hb, hn⟩; exact ⟨j, hj, _, by simp [hs, hb], hn⟩
  · rintro ⟨j, hj, p, hp, hn⟩
    rcases hs : u.2.slots j with _ | e
    · rw [hs] at hp; cases hp
    · rw [hs] at hp
      rcases hb : e.bound with _ | b
      · simp [hb] at hp
      · simp [hb] at hp; subst hp; exact ⟨j, e, b, hj, hs, hb, hn⟩

theorem Ψc_congr {u u' : WS × State S} (hn : u'.1.nB = u.1.nB) (hb : ∀ j, bindOf (u'.2.slots j) = bindOf (u.2.slots j)) :
    Ψc S u' = Ψc S u := by
  have h1 : CollS S u' ↔ CollS S u := by rw [collS_iff, collS_iff]; simp [hn, hb]
  have h2 : Ucount S u' = Ucount S u := by unfold Ucount; simp [hn, hb]
  unfold Ψc; rw [h2]; congr 1; unfold ind; simp [h1]
end Freshet.Core.Guess

namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Freshet.Core.Games Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem mean_eq_of_support {α : Type} {p : PMF α} {g : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ a ∈ p.support, g a = c) :
    mean p g = c := by
  rw [show mean p g = mean p (fun _ => c) from mean_congr _ h, mean_const]

theorem bindOf_upd_ne {sl : ℕ → Option Slot} {j i : ℕ} (h : i ≠ j) (e : Option Slot) :
    bindOf (update sl j e i) = bindOf (sl i) := by rw [update_of_ne h]

/-- Steps that keep every binding and slot `n`'s binding keep the potential. -/
def KeepBind (u u' : WS × State S) : Prop := u'.1.nB = u.1.nB ∧ ∀ j, bindOf (u'.2.slots j) = bindOf (u.2.slots j)

theorem step_show_keepBind (a : Rho × Mat) (j : ℕ) (g : ZMod 512) (st : State S) :
    Leaves (fun r => ∀ i, bindOf (r.2.slots i) = bindOf (st.slots i)) (step S a (.show j g) st) := by
  simp only [step]
  split
  · rename_i t hs
    split_ifs
    · refine fun y i => ?_
      by_cases c : i = j
      · subst c; simp [bindOf, hs]
      · exact bindOf_upd_ne c _
    · exact fun _ => rfl
  · exact fun _ => rfl

theorem step_answer_keepBind (a : Rho × Mat) (j : ℕ) (st : State S) :
    Leaves (fun r => ∀ i, bindOf (r.2.slots i) = bindOf (st.slots i)) (step S a (.answer j) st) := by
  show Leaves _ (pure _)
  split
  · rename_i e hs
    split
    · split_ifs
      · intro i
        by_cases c : i = j
        · subst c; simp [bindOf, hs]
        · exact bindOf_upd_ne c _
      · exact fun _ => rfl
    · exact fun _ => rfl
  · exact fun _ => rfl
end Freshet.Core.Guess

namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Freshet.Core.Games Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem mean_keep {n : ℕ} {a : Rho × Mat} {x : Move S.X S.Off} {u : WS × State S} (T : Tab fun _ : Bytes => Out)
    (h : Leaves (fun r => KeepBind u r.2) (cB n a x u)) :
    mean (lawWith roH (cB n a x u) T) (fun r => Ψc S r.1.2) ≤ Ψc S u :=
  le_of_eq (mean_eq_of_support fun r hr => by
    obtain ⟨h1, h2⟩ := lawWith_leaves h T r hr
    exact Ψc_congr h1 h2)

theorem card_salt : (Fintype.card Salt : ℝ≥0∞) = 2 ^ 384 := by
  have : Fintype.card Salt = 256 ^ 48 := by simp [Salt]
  rw [this, Nat.cast_pow, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]

/-- **No step raises the potential in the mean.** -/
theorem Ψc_step (n : ℕ) (a : Rho × Mat) (x : Move S.X S.Off) (u : WS × State S) (T : Tab fun _ : Bytes => Out) :
    mean (lawWith roH (cB n a x u) T) (fun r => Ψc S r.1.2) ≤ Ψc S u := by
  obtain ⟨w, st⟩ := u
  cases x with
  | hash y =>
    refine mean_keep T ?_
    simp only [cB, wrap, serve_map, serve_call, step, Functor.map_map]
    exact leaves_map _ fun _ => ⟨rfl, fun _ => rfl⟩
  | key r o =>
    refine mean_keep T ?_
    simp only [cB, wrap, serve_seq, serve_call, serve_pure, step, map_eq_bind_pure_comp, LawfulMonad.bind_assoc,
      pure_bind, Function.comp]
    rcases st.t with _ | t <;> exact ⟨by cases (some _ : Option (Vec 6 Fq)) <;> rfl, fun _ => rfl⟩
  | «show» k g =>
    refine mean_keep T ?_
    simp only [cB, wrap]
    split_ifs with hk hc
    · split
      · simp only [serve_seq, serve_sample, serve_pure, map_eq_bind_pure_comp, LawfulMonad.bind_assoc, pure_bind,
          Function.comp]
        exact fun _ => ⟨rfl, fun _ => rfl⟩
      · exact ⟨rfl, fun _ => rfl⟩
    · exact ⟨rfl, fun _ => rfl⟩
    · simp only [serve_seq, serve_call, serve_pure, map_eq_bind_pure_comp, LawfulMonad.bind_assoc, pure_bind,
        Function.comp]
      exact ShortLived.Steps.leaves_seq (step_show_keepBind a _ g st) fun r h => ⟨by split <;> rfl, h⟩
  | answer k =>
    refine mean_keep T ?_
    simp only [cB, wrap]
    split_ifs
    · exact ⟨rfl, fun _ => rfl⟩
    · exact ⟨rfl, fun _ => rfl⟩
    · exact ⟨rfl, fun _ => rfl⟩
    · simp only [serve_seq, serve_call, serve_pure, map_eq_bind_pure_comp, LawfulMonad.bind_assoc, pure_bind,
        Function.comp]
      exact ShortLived.Steps.leaves_seq (step_answer_keepBind a _ st) fun r h => ⟨rfl, h⟩
  | bind k msg w1 =>
    by_cases hkn : k = n
    · subst hkn
      rcases hkey : w.key with _ | t
      · refine mean_keep T ?_
        simp only [cB, wrap, if_true, hkey, serve_pure, map_pure]
        exact ⟨rfl, fun _ => rfl⟩
      rcases hg : w.nG with _ | g0
      · refine mean_keep T ?_
        simp only [cB, wrap, if_true, hkey, hg, serve_pure, map_pure]
        exact ⟨rfl, fun _ => rfl⟩
      rcases hb : w.nB with _ | bb
      swap
      · refine mean_keep T ?_
        simp only [cB, wrap, if_true, hkey, hg, hb, serve_pure, map_pure]
        exact ⟨rfl, fun _ => rfl⟩
      -- the active binding of slot n
      have hprog : cB k a (.bind k msg w1) (w, st) = sample (unif Salt) >>= fun salt =>
          (fun r : Out × State S => ((some salt : Option Salt), (({ w with nB := some (msg, salt) } : WS), st))) <$>
            (call (PK.of a t).encode >>= fun h0 => (·, st) <$> call (take 64 h0 ++ formatted salt msg)) := by
        simp only [cB, wrap, if_true, hkey, hg, hb, serve_seq, serve_sample, serve_call, serve_pure, step,
          map_eq_bind_pure_comp, LawfulMonad.bind_assoc, pure_bind, Function.comp]
      rw [hprog, lawWith_sample_seq, mean_bind]
      have inner : ∀ salt, mean (lawWith roH ((fun r : Out × State S => ((some salt : Option Salt),
          (({ w with nB := some (msg, salt) } : WS), st))) <$>
            (call (PK.of a t).encode >>= fun h0 => (·, st) <$> call (take 64 h0 ++ formatted salt msg))) T)
          (fun r => Ψc S r.1.2) = Ψc S (({ w with nB := some (msg, salt) } : WS), st) := fun salt => by
        refine mean_eq_of_support fun r hr => ?_
        rw [lawWith_map, PMF.mem_support_map_iff] at hr
        obtain ⟨r0, -, rfl⟩ := hr
        rfl
      simp only [inner]
      set F := (range (S.cap - 1)).filter fun j => (bindOf (st.slots j)).isSome with hF
      set G := (range (S.cap - 1)).filter fun j => ¬ (bindOf (st.slots j)).isSome with hG
      have hFG : F.card + G.card = S.cap - 1 := by
        rw [hF, hG, Finset.card_filter_add_card_filter_not, Finset.card_range]
      have hU0 : Ucount S (w, st) = S.cap - 1 := by
        unfold Ucount; simp [hb]
      have hU1 : ∀ salt, Ucount S (({ w with nB := some (msg, salt) } : WS), st) = G.card := fun salt => by
        unfold Ucount; simp [hG]
      have hC0 : ¬ CollS S (w, st) := by rw [collS_iff]; rintro ⟨j, -, p, -, hp⟩; simp [hb] at hp
      have hC1 : ∀ salt, CollS S (({ w with nB := some (msg, salt) } : WS), st) →
          salt ∈ {s : Salt | ∃ j < S.cap - 1, bindOf (st.slots j) = some (msg, s)} := fun salt h => by
        rw [collS_iff] at h
        obtain ⟨j, hj, p, hp, hn⟩ := h
        simp only [Option.some.injEq] at hn
        exact ⟨j, hj, by rw [hp, hn]⟩
      have hSet : ({s : Salt | ∃ j < S.cap - 1, bindOf (st.slots j) = some (msg, s)}).encard ≤ F.card := by
        let f : ℕ → Salt := fun j => ((bindOf (st.slots j)).getD (msg, fun _ => 0)).2
        calc _ ≤ ((F.image f : Finset Salt) : Set Salt).encard := by
              refine Set.encard_le_encard fun s ⟨j, hj, hjs⟩ => ?_
              simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, hF, Finset.mem_filter, Finset.mem_range]
              exact ⟨j, ⟨hj, by rw [hjs]; rfl⟩, by simp [f, hjs]⟩
          _ = (F.image f).card := Set.encard_coe_eq_coe_finsetCard _
          _ ≤ F.card := by exact_mod_cast Finset.card_image_le
      unfold Ψc
      rw [ind_neg hC0, zero_add, hU0]
      simp only [hU1]
      rw [mean_add, mean_const]
      calc mean (unif Salt) (fun salt => ind (CollS S (({ w with nB := some (msg, salt) } : WS), st))) +
            (G.card : ℝ≥0∞) / 2 ^ 384
          ≤ (F.card : ℝ≥0∞) / 2 ^ 384 + (G.card : ℝ≥0∞) / 2 ^ 384 := by
            gcongr
            calc _ ≤ mean (unif Salt) (fun salt => ind (salt ∈ {s : Salt | ∃ j < S.cap - 1, bindOf (st.slots j) =
                  some (msg, s)})) := mean_mono _ fun salt _ => ind_mono (hC1 salt)
              _ ≤ (F.card : ℝ≥0∞) / Fintype.card Salt := mean_unif_set _ _ hSet
              _ = _ := by rw [card_salt]
        _ = ((S.cap - 1 : ℕ) : ℝ≥0∞) / 2 ^ 384 := by rw [← ENNReal.add_div, ← Nat.cast_add, hFG]
    · set j := idx n k with hj
      rcases ht : st.t with _ | t
      · refine mean_keep T ?_
        simp only [cB, wrap, if_neg hkn, serve_seq, serve_call, serve_pure, step, ht, map_eq_bind_pure_comp,
          LawfulMonad.bind_assoc, pure_bind, Function.comp]
        exact ⟨rfl, fun _ => rfl⟩
      rcases hs : st.slots j with _ | e
      · refine mean_keep T ?_
        simp only [cB, wrap, if_neg hkn, serve_seq, serve_call, serve_pure, step, ht, ← hj, hs,
          map_eq_bind_pure_comp, LawfulMonad.bind_assoc, pure_bind, Function.comp]
        exact ⟨rfl, fun _ => rfl⟩
      rcases hb : e.bound with _ | bb
      swap
      · refine mean_keep T ?_
        simp only [cB, wrap, if_neg hkn, serve_seq, serve_call, serve_pure, step, ht, ← hj, hs, hb,
          map_eq_bind_pure_comp, LawfulMonad.bind_assoc, pure_bind, Function.comp]
        exact ⟨rfl, fun _ => rfl⟩
      -- the active binding of another slot
      set stS : Salt → State S := fun salt =>
        { st with slots := update st.slots j (some { e with bound := some ⟨msg, w1, salt, [], 0⟩ }) } with hstS
      simp only [cB, wrap, if_neg hkn, serve_seq, serve_call, serve_pure, step, ht, ← hj, hs, hb,
        map_eq_bind_pure_comp, LawfulMonad.bind_assoc, pure_bind, Function.comp]
      rw [lawWith_sample_seq, mean_bind]
      refine le_trans (mean_mono _ fun salt _ => le_of_eq (mean_eq_of_support (c := Ψc S (w, stS salt))
        fun r hr => ?_)) ?_
      · refine lawWith_leaves (P := fun r : Option Salt × (WS × State S) => Ψc S r.2 = Ψc S (w, stS salt)) ?_ T r hr
        refine ShortLived.Steps.leaves_seq' _ fun mu => ShortLived.Steps.leaves_seq' _ fun c => ?_
        show Ψc S _ = Ψc S _
        refine Ψc_congr rfl fun i => ?_
        by_cases ci : i = j
        · subst ci; simp [bindOf, stS]
        · simp [stS, bindOf_upd_ne ci]
      set m := S.cap - 1 with hm
      set D : ℕ := if j < m ∧ w.nB.isSome then 1 else 0 with hD
      have hbj : bindOf (st.slots j) = none := by simp [bindOf, hs, hb]
      have hU : ∀ salt, Ucount S (w, stS salt) + D = Ucount S (w, st) := fun salt => by
        unfold Ucount
        simp only [Finset.card_filter]
        by_cases hjm : j < m
        · have hmem : j ∈ range m := Finset.mem_range.2 hjm
          rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
          have hrest : ∑ x ∈ (range m).erase j, (if ¬ (w.nB.isSome ∧ (bindOf ((stS salt).slots x)).isSome) then 1 else 0) =
              ∑ x ∈ (range m).erase j, (if ¬ (w.nB.isSome ∧ (bindOf (st.slots x)).isSome) then 1 else 0) :=
            Finset.sum_congr rfl fun x hx => by
              have : x ≠ j := Finset.ne_of_mem_erase hx
              simp only [stS, bindOf_upd_ne this]
          rw [hrest]
          have h1 : (bindOf ((stS salt).slots j)).isSome = true := by simp [stS, bindOf]
          simp only [h1, hbj, hD, hjm, true_and, Option.isSome_none, and_false, not_false_eq_true, if_true]
          rcases w.nB with _ | p <;> simp <;> omega
        · have hrest : ∑ x ∈ range m, (if ¬ (w.nB.isSome ∧ (bindOf ((stS salt).slots x)).isSome) then 1 else 0) =
              ∑ x ∈ range m, (if ¬ (w.nB.isSome ∧ (bindOf (st.slots x)).isSome) then 1 else 0) :=
            Finset.sum_congr rfl fun x hx => by
              have : x ≠ j := fun c => hjm (c ▸ Finset.mem_range.1 hx)
              simp only [stS, bindOf_upd_ne this]
          rw [hrest]; simp only [hD, hjm, false_and, if_false, add_zero]
          rfl
      have hC : ∀ salt, CollS S (w, stS salt) → CollS S (w, st) ∨ (j < m ∧ w.nB = some (msg, salt)) := fun salt h => by
        rw [collS_iff] at h
        obtain ⟨i, hi, p, hp, hn⟩ := h
        by_cases ci : i = j
        · subst ci
          simp [stS, bindOf] at hp
          exact .inr ⟨hi, by rw [hn, ← hp]⟩
        · refine .inl ((collS_iff _).2 ⟨i, hi, p, ?_, hn⟩)
          simpa [stS, bindOf_upd_ne ci] using hp
      have hmeanD : mean (unif Salt) (fun salt => ind (j < m ∧ w.nB = some (msg, salt))) ≤ (D : ℝ≥0∞) / 2 ^ 384 := by
        by_cases hjm : j < m ∧ w.nB.isSome
        · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hjm.2
          have hDv : D = 1 := by simp [hD, hjm]
          rw [hDv, Nat.cast_one, ← card_salt]
          calc _ ≤ mean (unif Salt) (fun salt => ind (salt ∈ ({p.2} : Set Salt))) :=
                mean_mono _ fun salt _ => ind_mono fun h => by
                  rw [hp] at h; simp only [Option.some.injEq] at h; rw [Set.mem_singleton_iff, h.2]
            _ ≤ ((1 : ℕ) : ℝ≥0∞) / Fintype.card Salt := mean_unif_set _ _ (by simp)
            _ = _ := by simp
        · have : ∀ salt, ¬ (j < m ∧ w.nB = some (msg, salt)) := fun salt c => hjm ⟨c.1, by rw [c.2]; rfl⟩
          simp [this]
      unfold Ψc
      calc mean (unif Salt) (fun salt => ind (CollS S (w, stS salt)) + (Ucount S (w, stS salt) : ℝ≥0∞) / 2 ^ 384)
          ≤ mean (unif Salt) (fun salt => (ind (CollS S (w, st)) + ind (j < m ∧ w.nB = some (msg, salt))) +
              (Ucount S (w, stS salt) : ℝ≥0∞) / 2 ^ 384) := by
            refine mean_mono _ fun salt _ => ?_
            gcongr
            by_cases h : CollS S (w, stS salt)
            · rcases hC salt h with h' | h'
              · rw [ind_pos h, ind_pos h']; exact le_self_add
              · rw [ind_pos h, ind_pos h']; exact le_add_self
            · rw [ind_neg h]; exact bot_le
        _ = ind (CollS S (w, st)) + mean (unif Salt) (fun salt => ind (j < m ∧ w.nB = some (msg, salt))) +
              ((Ucount S (w, st) - D : ℕ) : ℝ≥0∞) / 2 ^ 384 := by
            rw [mean_add, mean_add, mean_const]
            congr 1
            rw [show (fun salt => (Ucount S (w, stS salt) : ℝ≥0∞) / 2 ^ 384) =
              fun _ => ((Ucount S (w, st) - D : ℕ) : ℝ≥0∞) / 2 ^ 384 from funext fun salt => by
                rw [← hU salt, Nat.add_sub_cancel], mean_const]
        _ ≤ ind (CollS S (w, st)) + (D : ℝ≥0∞) / 2 ^ 384 + ((Ucount S (w, st) - D : ℕ) : ℝ≥0∞) / 2 ^ 384 := by
            gcongr
        _ = ind (CollS S (w, st)) + (Ucount S (w, st) : ℝ≥0∞) / 2 ^ 384 := by
            rw [add_assoc, ← ENNReal.add_div, ← Nat.cast_add]
            congr 3
            have := hU 0; omega
end Freshet.Core.Guess

namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Freshet.Core.Games Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- **Another slot has slot `n`'s message and salt with chance at most `(cap - 1) / 2^384`.** -/
theorem collB_le (n : ℕ) (𝒜 : Adversary S) : collB n 𝒜 ≤ ((S.cap - 1 : ℕ) : ℝ≥0∞) / 2 ^ 384 := by
  unfold collB
  refine mean_le _ fun a _ => mean_le _ fun s _ => ?_
  have hpot := mean_lawWith_le_potential (h := under roH (cB n a)) (Ψ := fun v => Ψc S v.1)
    (fun x v => by
      obtain ⟨u, T⟩ := v
      unfold under
      rw [mean_map]
      exact Ψc_step n a x u T) (𝒜 a) ((WS.start, ⟨s, none, 0, fun _ => none⟩), fun _ => none)
  refine le_trans (mean_mono _ fun r _ => ?_) (hpot.trans (le_of_eq ?_))
  · unfold Ψc; exact le_self_add
  · unfold Ψc
    have h1 : ¬ CollS S (WS.start, (⟨s, none, 0, fun _ => none⟩ : State S)) := by
      rintro ⟨j, e, b, -, hj, -⟩; simp at hj
    have h2 : Ucount S (WS.start, (⟨s, none, 0, fun _ => none⟩ : State S)) = S.cap - 1 := by
      unfold Ucount; simp [WS.start]
    simp only [ind_neg h1, zero_add, h2]
end Freshet.Core.Guess
