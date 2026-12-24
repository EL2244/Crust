import Freshet.Statement.Opened
import Freshet.Proof.Views.CoreRun
import Freshet.Proof.Views.Count
import Freshet.Proof.Views.HideBad
import Freshet.Proof.Views.HideA
/-! # The sum over numbers of keys is a sum over the keys that are made

Until its key is made, the reduction for a number plays as the reduction for no key, and leaves the core's key unset. So at each move
that makes a key, one term of the sum over numbers goes on as the first term of the sum over places, and the others wait. -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting} {σ τ α β : Type}
/-- The table of G, the core's state and the table of H. -/
abbrev Low (St : Setting) := (GTab St × Core.State St.S) × Tab (fun _ : Bytes => Out)
def tabCore (a : Rho × Mat) (c : Call St) (u : GTab St × Core.State St.S) : Prg (c.Reply × GTab St × Core.State St.S) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (tabHost St c u.1).serve (Core.step St.S a) u.2
def lowH (a : Rho × Mat) : (c : Call St) → Low St → PMF (c.Reply × Low St) := under (ro fun _ : Bytes => unif Out) (tabCore a)
variable (consent : (ℕ → Option Core.Slot) → Bytes → Prop) (a : Rho × Mat)
def mass (f : Forgery) (u : Low St) : ℝ≥0∞ :=
  mean (lawWith (ro fun _ : Bytes => unif Out) (Core.wins consent a (St.body f.M, f.salt, f.sig) u.1.2) u.2) fun r => ind r.1
/-- The chance that the core's test passes after the program P. -/
def worth (P : Prog (Call St) Call.Reply (Forgery × σ)) (u : Low St) : ℝ≥0∞ :=
  mean (lawWith (lowH a) P u) fun r => mass consent a r.1.1 r.2

theorem chance_worth (P : Rho × Mat → Prog (Call St) Call.Reply (Forgery × σ)) :
    ENNReal.ofReal (Core.chance St.S consent fun a => (P a).serve (tabHost St) (fun _ => none) >>= fun r =>
      pure (St.body r.1.1.M, r.1.1.salt, r.1.1.sig)) =
      mean (unif (Rho × Mat)) fun a => mean St.S.share fun sh =>
        worth consent a (P a) ((fun _ => none, ⟨sh, none, 0, fun _ => none⟩), fun _ => none) := by
  rw [Core.chance, Common.Pr, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), law_eq_lazy, ← mean_ind_true,
    lazy_eq_lawWith, mean_map]
  show mean (lawWith (ro fun _ : Bytes => unif Out) (Core.game St.S consent _) fun _ => none) (fun r => ind r.1) = _
  rw [Core.game, mean_lawWith_sample_seq]
  refine congrArg _ (funext fun a => ?_)
  rw [mean_lawWith_sample_seq]
  refine congrArg _ (funext fun sh => ?_)
  have hY := serve_serve_pair (tabHost St) (Core.step St.S a) (P a) (fun _ => none : GTab St)
    (⟨sh, none, 0, fun _ => none⟩ : Core.State St.S)
  rw [serve_seq, hY, mean_lawWith_seq, mean_lawWith_seq]
  simp only [mean_lawWith_map]
  rw [mean_lawWith_serve]
  simp only [serve_pure, mean_lawWith_pure]
  rfl

theorem worth_seq (p : Prog (Call St) Call.Reply α) (f : α → Prog (Call St) Call.Reply (Forgery × σ)) (u : Low St) :
    worth consent a (p >>= f) u = mean (lawWith (lowH a) p u) fun r => worth consent a (f r.1) r.2 := mean_lawWith_seq ..
theorem worth_map (g : σ → τ) (P : Prog (Call St) Call.Reply (Forgery × σ)) (u : Low St) :
    worth consent a ((fun r => (r.1, g r.2)) <$> P) u = worth consent a P u := mean_lawWith_map ..
theorem mass_unset (f : Forgery) (u : Low St) (h : u.1.2.t = none) : mass consent a f u = 0 := by
  simp [mass, Core.wins, h]

/-! ## Steps that leave the core alone -/
/-- A move of the core that is no call of H. -/
def touches : Call St → Bool | .core m => !m.isHash | _ => false
theorem tabCore_keeps (c : Call St) (hc : touches c = false) (u : GTab St × Core.State St.S) :
    Leaves (fun r => r.2.2 = u.2) (tabCore a c u) := by
  cases c with
  | core m =>
    cases m with
    | hash x => exact fun _ => rfl
    | _ => simp [touches, Core.Move.isHash] at hc
  | g z =>
    simp only [tabCore, tabHost]
    split
    · exact rfl
    · exact fun _ => rfl
  | write z v => exact rfl
theorem low_keeps {p : Prog (Call St) Call.Reply α} (hp : p.Calls touches 0) (u : Low St) :
    ∀ r ∈ (lawWith (lowH a) p u).support, r.2.1.2 = u.1.2 := by
  induction p generalizing u with
  | ret x => intro r hr; rw [mem_lawWith_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hp b) u r hb
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have hx : touches x = false := by simpa using hp.1
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    rw [ih _ (by simpa using hp.2 _) _ r hb]
    exact lawWith_leaves (tabCore_keeps a x hx u.1) _ w hw

theorem bind_congr_leaves {Q : Type} {R : Q → Type} {P : α → Prop} {p : Prog Q R α} {f g : α → Prog Q R β} (hp : Leaves P p)
    (e : ∀ x, P x → f x = g x) : (p >>= f) = p >>= g := by
  induction p with
  | ret x => exact e x hp
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hp b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun r => ih r (hp r))
theorem lift_untouched {p : O St (α × State St)} (e : Extra St) : (lift p e).Calls touches 0 := by
  have := Prog.Calls.via (o := fun _ => false) (o' := touches) (k := 0) (g := ofPoint)
    (fun z => by cases z <;> exact Prog.Calls.call_zero rfl _) (Prog.Calls.none p 0)
  exact Prog.Calls.map this
/-- The keys after the move x: those before, and the key that x names if its number is below U. -/
def Made (x : Move St) (s s' : State St) : Prop := ∀ j, s'.keys j = none ↔ s.keys j = none ∧ ¬ (x.keyName = some j ∧ j < St.U)
theorem step_made (x : Move St) (s : State St) : Leaves (fun r => Made x s r.2) (step St a x s) := by
  have same : ∀ {y : Move St} {s' : State St}, y.keyName = none → s'.keys = s.keys → Made y s s' := fun h e j => by simp [h, e]
  cases x with
  | key κ r o =>
    simp only [step]
    split_ifs with hc
    · refine hlv_bind_all _ fun _ => hlv_bind_all _ fun _ => hlv_pure fun j => ?_
      by_cases e : j = κ
      · subst e; simp [Move.keyName, hc.1]
      · simp [Move.keyName, update_of_ne e, Ne.symm e]
    · refine hlv_pure fun j => ⟨fun h => ⟨h, fun ⟨e, l⟩ => hc ?_⟩, And.left⟩
      obtain rfl : κ = j := by simpa [Move.keyName] using e
      exact ⟨l, h⟩
  | hash y => exact hlv_map _ fun _ => same rfl rfl
  | oracle z => exact hlv_map _ fun _ => same rfl rfl
  | _ =>
    simp only [step]
    repeat (first
      | exact hlv_pure (same rfl rfl)
      | refine hlv_ite ?_ ?_
      | refine hlv_bind_all _ fun _ => ?_
      | split)
theorem lift_made (x : Move St) (s : State St) (e : Extra St) : Leaves (fun r => Made x s r.2.1) (lift (step St a x s) e) := by
  rw [lift, ← bind_pure_comp]
  exact leaves_bind (leaves_mono (leaves_via _ (step_made a x s)) fun _ h => h)

/-- The number κ has no key, and the move x does not make it. -/
def Waits (κ : ℕ) (x : Move St) (s : State St) : Prop := s.keys κ = none ∧ ¬ (x.keyName = some κ ∧ κ < St.U)
/-- Such a number sees the game's own step, but for a notarize vote. -/
theorem red_waits {κ : ℕ} {x : Move St} {s : State St} (h : Waits κ x s) (e : Extra St) (hx : ∀ i v M, x ≠ .notarize i v M) :
    redStep St a κ x (s, e) = lift (step St a x s) e := by
  cases x with
  | notarize i v M => exact absurd rfl (hx i v M)
  | key κ' r o =>
    simp only [redStep]
    split_ifs with h1 h2
    · rfl
    · exact absurd ⟨by rw [not_not.1 h1]; rfl, h2.1⟩ h.2
    · rw [not_not.1 h1]; simp only [step, if_neg h2]; rfl
  | table κ' g =>
    simp only [redStep]
    split_ifs with h1 h2
    · rfl
    · simp [h.1] at h2
    · rw [not_not.1 h1]; simp only [step, if_neg h2]; rfl
  | finalize i v M φ listed chks =>
    by_cases h1 : v / St.L = κ
    · simp only [redStep, step, h1, h.1, ne_eq, not_true_eq_false, if_false]
      cases s.locks v <;> rfl
    · simp only [redStep, if_pos h1]
  | _ => rfl
theorem red_same {κ κ' : ℕ} {x : Move St} {s : State St} (h : Waits κ x s) (h' : Waits κ' x s) (e : Extra St) :
    redStep St a κ x (s, e) = redStep St a κ' x (s, e) := by
  by_cases hx : ∀ i v M, x ≠ .notarize i v M
  · rw [red_waits a h e hx, red_waits a h' e hx]
  · push Not at hx
    obtain ⟨i, v, M, rfl⟩ := hx
    simp only [redStep]
    refine bind_congr_leaves (lift_made a _ s e) fun r hr => ?_
    have n1 := (hr κ).2 h
    have n2 := (hr κ').2 h'
    split
    · rename_i hk _
      have e1 : v / St.L ≠ κ := fun e => by rw [e, n1] at hk; cases hk
      have e2 : v / St.L ≠ κ' := fun e => by rw [e, n2] at hk; cases hk
      simp only [if_neg e1, if_neg e2]
    · rfl
theorem red_idle {κ : ℕ} {x : Move St} {s : State St} (h : Waits κ x s) (e : Extra St) :
    (redStep St a κ x (s, e)).Calls touches 0 ∧ Leaves (fun r => Made x s r.2.1) (redStep St a κ x (s, e)) := by
  by_cases hx : ∀ i v M, x ≠ .notarize i v M
  · rw [red_waits a h e hx]; exact ⟨lift_untouched e, lift_made a x s e⟩
  · push Not at hx
    obtain ⟨i, v, M, rfl⟩ := hx
    simp only [redStep]
    constructor
    · refine calls_bind_leaves (B := fun _ => 0) (lift_untouched e) (lift_made a _ s e) le_rfl (fun r hr => ?_) fun _ _ => le_rfl
      have n1 := (hr κ).2 h
      split
      · rename_i hk _
        have e1 : v / St.L ≠ κ := fun e => by rw [e, n1] at hk; cases hk
        simp only [if_neg e1, tabG, coreH, digest, challengeOf]
        repeat (first
          | exact Prog.Calls.pure _ _
          | exact Prog.Calls.call_zero rfl _
          | refine Prog.Calls.ite ?_ ?_
          | refine ck_zero ?_ fun _ => ?_
          | split)
      · exact Prog.Calls.pure _ _
    · refine leaves_bind (leaves_mono (lift_made a _ s e) fun r hr => ?_)
      repeat (first
        | exact hlv_pure hr
        | refine hlv_ite ?_ ?_
        | refine hlv_bind_all _ fun _ => ?_
        | split)

/-! ## The sum -/
theorem nth_after (κ : ℕ) (p : Prog (Move St) Move.Reply Forgery) (u : State St × Extra St) :
    (fun r => (r.1, r.2.2)) <$> p.serve (nthStep St a) (.inr κ, u) = p.serve (redStep St a κ) u := by
  induction p using Prog.induction_do generalizing u with
  | hp x => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x k ih => simp only [serve_seq, serve_call, nthStep, target, Sum.elim_inr, id, bind_map_left, _root_.map_bind, ih]

theorem sum_le {m : ℕ} (p : Prog (Move St) Move.Reply Forgery) : ∀ (S T : Finset ℕ) (s : State St) (e : Extra St) (u : Low St),
    NamesAtMost Move.keyName m p S → T ⊆ S → St.U ∉ T → (∀ j, s.keys j = none ↔ j ∉ T) → u.1.2.t = none →
    ∑ κ ∈ range St.U \ T, worth consent a (p.serve (redStep St a κ) (s, e)) u ≤
      ∑ n ∈ range (m - #T), worth consent a (p.serve (nthStep St a) (.inl n, s, e)) u := by
  induction p using Prog.induction_do with
  | hp x =>
    intro S T s e u _ _ _ _ hu
    refine (Finset.sum_eq_zero fun κ _ => ?_).trans_le zero_le
    exact (mean_lawWith_pure ..).trans (mass_unset consent a _ _ hu)
  | hs β l k ih =>
    intro S T s e u hp hT hU hk hu
    have one : ∀ {σ : Type} (h : (x : Move St) → σ → Prog (Call St) Call.Reply (x.Reply × σ)) (t : σ),
        worth consent a ((sample l >>= k).serve h t) u = mean l fun b => worth consent a ((k b).serve h t) u :=
      fun h t => mean_lawWith_sample_seq ..
    simp only [one, ← mean_sum]
    exact mean_mono _ fun b _ => ih b S T s e u (hp b) hT hU hk hu
  | hc x k ih =>
    intro S T s e u hp hT hU hk hu
    have wU : Waits St.U x s := ⟨(hk _).2 hU, fun h => lt_irrefl _ h.2⟩
    obtain ⟨quiet, made⟩ := red_idle a wU e
    -- the terms that wait, with the keys T' after the move
    have wait : ∀ (T' : Finset ℕ) (d : ℕ), T' ⊆ S ∪ x.keyName.toFinset → St.U ∉ T' →
        (∀ j, j ∉ T' ↔ s.keys j = none ∧ ¬ (x.keyName = some j ∧ j < St.U)) → (∀ n, target x s (.inl (n + d)) = .inl n) →
        ∑ κ ∈ range St.U \ T', worth consent a ((call x >>= k).serve (redStep St a κ) (s, e)) u ≤
          ∑ n ∈ range (m - #T'), worth consent a ((call x >>= k).serve (nthStep St a) (.inl (n + d), s, e)) u := by
      intro T' d h1 h2 h3 h4
      have l : ∀ κ ∈ range St.U \ T', worth consent a ((call x >>= k).serve (redStep St a κ) (s, e)) u =
          mean (lawWith (lowH a) (redStep St a St.U x (s, e)) u) fun r =>
            worth consent a ((k r.1.1).serve (redStep St a κ) r.1.2) r.2 := fun κ hκ => by
        rw [serve_seq, serve_call, red_same a ((h3 κ).1 (Finset.mem_sdiff.1 hκ).2) wU, worth_seq]
      have r : ∀ n, worth consent a ((call x >>= k).serve (nthStep St a) (.inl (n + d), s, e)) u =
          mean (lawWith (lowH a) (redStep St a St.U x (s, e)) u) fun r =>
            worth consent a ((k r.1.1).serve (nthStep St a) (.inl n, r.1.2)) r.2 := fun n => by
        rw [serve_seq, serve_call, nthStep]
        simp only [h4, Sum.elim_inl, bind_map_left, worth_seq]
      rw [Finset.sum_congr rfl l]
      simp only [r, ← mean_sum]
      refine mean_mono _ fun y hy => ih y.1.1 _ T' y.1.2.1 y.1.2.2 y.2 (hp.2 _) h1 h2 (fun j => ?_) ?_
      · rw [h3, lawWith_leaves made u y hy j]
      · rw [low_keeps a quiet u y hy, hu]
    by_cases hx : ∃ κ, x.keyName = some κ ∧ κ < St.U ∧ s.keys κ = none
    · obtain ⟨κ, e1, e2, e3⟩ := hx
      have hκ : κ ∉ T := (hk κ).1 e3
      have sub : insert κ T ⊆ S ∪ x.keyName.toFinset := by
        rw [e1]; intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj
        · simp
        · exact Finset.mem_union_left _ (hT hj)
      have card : m - #T = (m - #(insert κ T)) + 1 := by
        have := (Finset.card_le_card sub).trans hp.1
        rw [Finset.card_insert_of_notMem hκ] at *; omega
      have split : range St.U \ T = insert κ (range St.U \ insert κ T) := by
        ext j; by_cases h : j = κ <;> simp [h, e2, hκ]
      rw [card, Finset.sum_range_succ', split, Finset.sum_insert (by simp), add_comm]
      refine add_le_add (wait _ 1 sub (by simp [hU, e2.ne']) (fun j => ?_) fun n => by simp [target, e1, e2, e3]) (le_of_eq ?_)
      · rw [hk, e1]; by_cases h : j = κ
        · simp [h, e2]
        · simp [h, Ne.symm h]
      · rw [← nth_after, worth_map consent a Prod.snd]
        simp only [serve_seq, serve_call, nthStep, target, e1, e2, e3, and_self, if_true]
    · refine wait T 0 (hT.trans Finset.subset_union_left) hU (fun j => ?_) fun n => ?_
      · rw [← hk]; exact ⟨fun h => ⟨h, fun c => hx ⟨j, c.1, c.2, h⟩⟩, And.left⟩
      · simp only [target]
        split
        · rename_i κ e1; exact if_neg fun c => hx ⟨κ, e1, c⟩
        · rfl

theorem renumbers : Renumbers := by
  intro St consent 𝒜 m h
  have nn : ∀ 𝔅, 0 ≤ Core.chance St.S consent 𝔅 := fun _ => ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ => nn _), ENNReal.ofReal_sum_of_nonneg fun _ _ => nn _,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => nn _]
  have l := fun κ => chance_worth consent fun a => (𝒜 a).serve (redStep St a κ) (.empty, .empty)
  have r := fun n => chance_worth consent fun a => (𝒜 a).serve (nthStep St a) (.inl n, .empty, .empty)
  refine ((Finset.sum_congr rfl fun κ _ => l κ).trans_le ?_).trans_eq (Finset.sum_congr rfl fun n _ => (r n).symm)
  simp only [← mean_sum]
  refine mean_mono _ fun a _ => mean_mono _ fun sh _ => ?_
  simpa using sum_le consent a (𝒜 a) ∅ ∅ .empty .empty _ (h a) (by simp) (by simp) (by simp [State.empty]) rfl

theorem toNth_calls (n : ℕ) (𝒜 : Adversary St) (qH qV : ℕ) (hH : ∀ a, (𝒜 a).Calls Move.isH qH)
    (hV : ∀ a, (𝒜 a).Calls Move.isVote qV) (a : Rho × Mat) : (toNth n 𝒜 a).Calls Core.Move.isHash (qH + 4 * qV) := by
  have hin : ((𝒜 a).serve (nthStep St a) (.inl n, .empty, .empty)).Calls isCoreHash (1 * qH + 4 * qV) := by
    have := Prog.Calls.serve_sum (o' := isCoreHash) (univ : Finset Bool)
      (fun b x => if b then Move.isH x else Move.isVote x) (fun b => if b then 1 else 4) (h := nthStep St a)
      (fun x u => by
        refine (redStep_calls a _ x u.2).map.mono ?_
        cases x <;> simp [Move.isH, Move.isVote])
      (p := 𝒜 a) (m := fun b => if b then qH else qV) (fun b _ => by cases b <;> simp [hH a, hV a]) (.inl n, .empty, .empty)
    simpa [Fintype.sum_bool] using this
  have hout := Prog.Calls.serve (o := isCoreHash) (o' := Core.Move.isHash) (k := 1) (h := tabHost St)
    (fun c T => tabHost_calls c T) hin (fun _ => none)
  simp only [toNth]
  exact Prog.Calls.bind_le hout (fun _ => Prog.Calls.pure _ 0) (by omega)
end Freshet.Views
