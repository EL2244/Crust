import Resets.Statement.Keyed
import Resets.Proof.Kept
import Resets.Proof.Guessing
/-! # The keyed game as one program that uses hidden keys through calls -/
noncomputable section
namespace Resets
open Classical Function Common Common.Threshold Finset Keyed
open scoped ENNReal
attribute [local instance 2000] Classical.propDecidable
set_option linter.unusedSectionVars false
variable {τ : Types} {O α β σ : Type} {RO : O → Type} {P : Sessions τ O RO} {U : Headers τ} {K T : Type}
  [Fintype τ.Id] [Fintype K] [Inhabited K] [Fintype T] [Nonempty T] (C : Finset τ.Id)

/-- A key that no corrupt party holds. -/
def Hid (t : Slot τ) : Prop := t.1 ∉ C ∧ ∀ j ∈ t.2, j ∉ C
abbrev Mid (P : Sessions τ O RO) (U : Headers τ) (K T : Type) [Fintype T] [Nonempty T] (C : Finset τ.Id) :=
  D O RO K (P.Node U) (P.val T) (Hid C) (Fintype.card T : ℝ≥0∞)⁻¹
def Mid.call (x : O ⊕ Call K (P.Node U) (P.val T) (Hid C) (Fintype.card T : ℝ≥0∞)⁻¹) : Mid P U K T C (Two RO Call.Ans x) :=
  Common.call x
variable (key : Slot τ → K)
def read (t : Slot τ) (n : P.Node U) : Mid P U K T C (P.Val T t) :=
  if h : Hid C t then Mid.call C (.inr (.priv t h n)) else Mid.call C (.inr (.pub t (key t) n))
def use (i : τ.Id) : (x : O ⊕ P.Use U T) → Mid P U K T C (Two RO Sessions.Use.Ans x)
  | .inl o => Mid.call C (.inl o)
  | .inr (.coins n) => read C key (i, none) n
  | .inr (.give j n) => read C key (i, some j) n
  | .inr (.test j n a) => if h : Hid C (j, some i) then
      Mid.call C (.inr (.test (j, some i) ⟨h, fun a => (unif_apply a).le⟩ n a))
    else (· = a) <$> Mid.call C (.inr (.pub (j, some i) (key (j, some i)) n))
def mid : (x : Move (P.keyed U K T)) → Log (P.keyed U K T) × (τ.Id → P.Core U) →
    Mid P U K T C (x.Reply × Log (P.keyed U K T) × (τ.Id → P.Core U))
  | .oracle (.inl o), s => (·, s) <$> Mid.call C (.inl o)
  | .oracle (.inr z), s => (·, s) <$> Mid.call C (.inr (.pub z.1.1 z.1.2 z.2))
  | .corrupt _, s => pure (none, s)
  | .ideal _ x, _ => x.elim
  | .step i run x, s => if ¬ s.1.Corrupt i ∧ (x.isLeft → ∀ t, ¬ s.1.Started i run t) then
      (fun r => (some r.1, s.1.add (.step i run x r.1.1 r.1.2), update s.2 i r.2)) <$>
        ((s.2 i).act i run x).via (use C key i) else pure (none, s)
def lifted (p : Prog O RO α) : Mid P U K T C α := p.via fun o => Mid.call C (.inl o)
variable (A : Adversary (P.keyed U K T) α) (V : α → τ.Pub → Prog O RO Prop) (Φ : α → Log (P.keyed U K T) → Prop)
  (r : τ.Pub × (τ.Id → P.Store))
/-- The game after the set-up. -/
def whole : Mid P U K T C Prop := do
  let x ← (A (r.1, fun i => if i ∈ C then some (P.first U (r.2 i), holds K key i) else none)).serve (mid C key)
    (⟨r.1, C.toList.map .corrupt⟩, fun i => P.first U (r.2 i))
  (· ∧ Φ x.1 x.2.1) <$> lifted C (V x.1 x.2.1.pub)

theorem whole_congr {key key' : Slot τ → K} (e : ∀ t, ¬ Hid C t → key t = key' t) :
    whole C key A V Φ r = whole C key' A V Φ r := by
  have e0 : ∀ t (n : P.Node U), read (T := T) C key t n = read C key' t n := fun t n => by
    unfold read; split_ifs with c
    exacts [rfl, by rw [e t c]]
  have e1 : use (P := P) (U := U) (T := T) C key = use C key' := by
    funext i x
    rcases x with o | n | ⟨j, n⟩ | ⟨j, n, a⟩
    exacts [rfl, e0 _ _, e0 _ _, by simp only [use]; split_ifs with c; exacts [rfl, by rw [e _ c]]]
  have e2 : mid (P := P) (U := U) (T := T) C key = mid C key' := by
    funext x s
    rcases x with (o | z) | _ | _ | ⟨_, x⟩
    exacts [rfl, rfl, by simp only [mid, e1], rfl, x.elim]
  have e3 : (fun i => if i ∈ C then some (P.first U (r.2 i), holds K key i) else none) =
      fun i => if i ∈ C then some (P.first U (r.2 i), holds K key' i) else none := funext fun i => by
    split_ifs with c
    · congr 2; funext t; unfold holds; split_ifs with d
      · exact e t fun y => d.elim (fun d => y.1 (d ▸ c)) fun d => y.2 i d c
      · rfl
    · rfl
  simp only [whole, e2, e3]

/-! ## Counts of calls -/
theorem act_calls (o : O ⊕ P.Use U T → Bool) (h1 : ∀ x, o (.inl x) = false) (h2 : ∀ n, o (.inr (.coins n)) = false)
    (h3 : ∀ j n, o (.inr (.give j n)) = false) (i run) (s : P.Core U) (x : Command τ ⊕ P.Order' U T) :
    (s.act i run x).Calls o (match x with | .inr (.inr (_, _, some _)) => 1 | _ => 0) := by
  have lift : ∀ {β : Type} (p : Prog O RO β), (onOracles (Ask := P.Use U T) (Ans := Sessions.Use.Ans) p).Calls o 0 := by
    intro β p
    induction p with
    | ret a => trivial
    | draw l k ih => exact ih
    | ask x k ih => exact ⟨(congrArg Bool.toNat (h1 x)).le, fun r => (ih r).mono (Nat.zero_le _)⟩
  rcases x with t | o | ⟨j, n, _ | a⟩ <;> simp only [Sessions.Core.act]
  · trivial
  · repeat' split
    all_goals first | trivial |
      exact ⟨(congrArg Bool.toNat (h2 _)).le, fun _ => (Prog.Calls.bind (lift _) fun _ => Prog.Calls.pure _ 0).mono (Nat.zero_le _)⟩
  · split
    exacts [⟨(congrArg Bool.toNat (h3 _ _)).le, fun _ => trivial⟩, trivial]
  · exact ⟨Bool.toNat_le _, fun _ => by dsimp only [Prog.bind]; split <;> trivial⟩
theorem lifted_calls (o : _ → Bool) (h : ∀ x, o (.inl x) = false) (p : Prog O RO α) :
    (lifted (P := P) (U := U) (K := K) (T := T) C p).Calls o 0 := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨(congrArg Bool.toNat (h x)).le, fun r => (ih r).mono (Nat.zero_le _)⟩
theorem whole_calls {q Q : ℕ} (L : Limited A q Q) : (whole C key A V Φ r).Calls tries q ∧ (whole C key A V Φ r).Calls tests Q := by
  have rd : ∀ t (n : P.Node U), (read (T := T) C key t n).Calls tries 0 ∧ (read (T := T) C key t n).Calls tests 0 := fun t n => by
    unfold read; split_ifs with c
    exacts [⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩, ⟨⟨by simp [tries, c], fun _ => trivial⟩, le_rfl, fun _ => trivial⟩]
  constructor
  · refine (Prog.Calls.bind (Prog.Calls.serve (k := 1) (fun x s => ?_) (L _).1 _) fun _ =>
      (lifted_calls C _ (fun _ => rfl) _).map).mono (by simp)
    rcases x with (o | z) | ⟨i, run, x⟩ | _ | ⟨_, x⟩
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact ⟨Bool.toNat_le _, fun _ => trivial⟩
    · simp only [mid]; split
      · refine ((Prog.Calls.via (k := 0) (o := fun _ => false) (fun x => ?_) (Prog.Calls.none _ 0)).mono (by simp)).map
        rcases x with o | n | ⟨j, n⟩ | ⟨j, n, a⟩
        exacts [⟨le_rfl, fun _ => trivial⟩, (rd _ _).1, (rd _ _).1, by
          simp only [use]; split_ifs with c
          exacts [⟨le_rfl, fun _ => trivial⟩, ⟨by simp [tries, c], fun _ => trivial⟩]]
      · trivial
    · trivial
    · exact x.elim
  · refine (Prog.Calls.bind (Prog.Calls.serve (k := 1) (fun x s => ?_) (L _).2 _) fun _ =>
      (lifted_calls C _ (fun _ => rfl) _).map).mono (by simp)
    rcases x with (o | z) | ⟨i, run, x⟩ | _ | ⟨_, x⟩
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact ⟨le_rfl, fun _ => trivial⟩
    · simp only [mid]; split
      · refine ((Prog.Calls.via (k := 1) (o := fun | .inr (.test ..) => true | _ => false) (fun y => ?_)
          (act_calls _ (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) i run _ x)).mono ?_).map
        · rcases y with o | n | ⟨j, n⟩ | ⟨j, n, a⟩
          exacts [⟨le_rfl, fun _ => trivial⟩, (rd _ _).2, (rd _ _).2, by
            simp only [use]; split_ifs with c
            exacts [⟨le_rfl, fun _ => trivial⟩, ⟨Nat.zero_le _, fun _ => trivial⟩]]
        · rcases x with t | o | ⟨j, n, _ | a⟩ <;> simp
      · trivial
    · trivial
    · exact x.elim

/-! ## The keyed game is this program under the true keys -/
variable {h : (x : O) → σ → PMF (RO x × σ)}
theorem law_lifted (k b) (p : Prog O RO α) (u : Table K (P.Node U) (P.Val T) × σ) :
    lawWith (host h k b) (lifted C p) u = (lawWith h p u.2).map fun r => (r.1, u.1, r.2) := by
  obtain ⟨t, s⟩ := u
  induction p generalizing s with
  | ret a => simp only [lawWith, PMF.pure_map]; rfl
  | draw l k ih => simp only [lifted, Prog.via, lawWith, PMF.map_bind] at ih ⊢; exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    change (PMF.map _ (h x s)).bind _ = PMF.map _ ((h x s).bind _)
    rw [PMF.bind_map, PMF.map_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)
/-- The new oracle beside the protocol's oracles. -/
def both (P : Sessions τ O RO) (U : Headers τ) (K T : Type) [Fintype T] [Nonempty T] (h : (x : O) → σ → PMF (RO x × σ)) :=
  under h (keeps (V := RO) fun z : P.Point U K => P.val T z.1.1)
theorem both_inl (o t s) : both P U K T h (.inl o) (t, s) = (h o s).map fun r => (r.1, t, r.2) := by
  simp only [both, under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem law_both (p : Prog O RO α) (t s) :
    lawWith (both P U K T h) (onOracles p) (t, s) = (lawWith h p s).map fun r => (r.1, t, r.2) := by
  induction p generalizing s with
  | ret a => simp only [lawWith, PMF.pure_map]; rfl
  | draw l k ih => simp only [onOracles, Prog.via, lawWith, PMF.map_bind] at ih ⊢; exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    change (both P U K T h (.inl x) (t, s)).bind _ = PMF.map _ ((h x s).bind _)
    rw [both_inl, PMF.bind_map, PMF.map_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)
def Same (u : Tab (fun z : P.Point U K => P.Val T z.1.1) × σ) (u' : Table K (P.Node U) (P.Val T) × σ) : Prop :=
  u.2 = u'.2 ∧ ∀ t k n, u.1 ((t, k), n) = u'.1 (t, some k, n)
theorem both_inr (t k n) {u u'} (e : Same u u') : Coupled (fun r r' => r.1 = r'.1 ∧ Same r.2 r'.2) 1 0
    (both P U K T h (.inr ((t, k), n)) u) ((rd (P.val T) (t, some k, n) u'.1).map fun r => (r.1, r.2, u'.2)) := by
  obtain ⟨a, s⟩ := u
  obtain ⟨a', s'⟩ := u'
  obtain ⟨rfl, e⟩ : s = s' ∧ ∀ t k n, a ((t, k), n) = a' (t, some k, n) := e
  rcases c : a ((t, k), n) with _ | v
  · simp only [both, under, keeps, c, rd, ro_none _ ((e ..).symm.trans c), lawWith_map, lawWith_sample, PMF.map_comp]
    refine coupled_maps _ _ _ fun v _ => ⟨rfl, rfl, fun t₁ k₁ n₁ => ?_⟩
    by_cases d : ((t₁, k₁), n₁) = ((t, k), n)
    · cases d; simp
    · simp only [comp]
      rw [update_of_ne d, update_of_ne fun y => d (by cases y; rfl), e]
  · simp only [both, under, keeps, c, rd, ro_some _ ((e ..).symm.trans c), lawWith_pure, PMF.pure_map]
    exact Coupled.pure ⟨rfl, rfl, e⟩
theorem Coupled.exact {Q : Type} {R : Q → Type} {σ σ' : Type} {h : (x : Q) → σ → PMF (R x × σ)}
    {h' : (x : Q) → σ' → PMF (R x × σ')} {Inv : σ → σ' → Prop}
    (agree : ∀ x s t, Inv s t → Coupled (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (h x s) (h' x t)) (p : Prog Q R α)
    {s t} (hs : Inv s t) : Coupled (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (lawWith h p s) (lawWith h' p t) :=
  (coupled_run (Bad := fun _ => False) (fun x s t i => (agree x s t i).mono (fun _ _ => .inl) le_rfl le_rfl)
    (fun _ _ b => b.elim) p hs).mono (fun _ _ y => y.resolve_right id) le_rfl le_rfl

theorem real_agree (f) (x : Move (P.keyed U K T)) (u) (v)
    (e : u.1.log = v.1.1 ∧ (∀ i, u.1.state i = (v.1.2 i, holds K key i)) ∧ Same u.2 v.2) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r.2.1.log = r'.2.1.1 ∧ (∀ i, r.2.1.state i = (r'.2.1.2 i, holds K key i)) ∧
        Same r.2.2 r'.2.2) 1 0
      (under (both P U K T h) (Model.static f : Model (P.keyed U K T)).answer x u)
      (under (host h (fun t => some (key t)) false) (mid C key) x v) := by
  obtain ⟨g, a, s⟩ := u
  obtain ⟨⟨w, c⟩, a', s'⟩ := v
  obtain ⟨rfl, e1, e2⟩ : g.log = w ∧ (∀ i, g.state i = (c i, holds K key i)) ∧ Same (a, s) (a', s') := e
  have hk : ∀ i t, t.1 = i ∨ t.2 = some i → (g.state i).2 t = key t := fun i t y => by rw [e1 i]; exact if_pos y
  have rd' : ∀ t n u u', Same u u' → Coupled (fun r r' => r.1 = r'.1 ∧ Same r.2 r'.2) 1 0
      (both P U K T h (.inr ((t, key t), n)) u) (lawWith (host h (fun t => some (key t)) false) (read C key t n) u') := by
    intro t n u u' y
    unfold read; split_ifs <;> rw [Mid.call, lawWith_call] <;> exact both_inr t _ n y
  rcases x with (o | ⟨⟨t, k⟩, n⟩) | ⟨i, run, x⟩ | i | ⟨_, x⟩
  · obtain rfl : s = s' := e2.1
    simp only [under, Model.answer, mid, lawWith_map, Mid.call, lawWith_call, PMF.map_comp, host]
    rw [both_inl, PMF.map_comp]
    exact coupled_maps _ _ _ fun _ _ => ⟨rfl, rfl, e1, rfl, e2.2⟩
  · simp only [under, Model.answer, mid, lawWith_map, Mid.call, lawWith_call, PMF.map_comp]
    refine Coupled.map ((both_inr t k n e2).mono (fun _ _ y => ?_) le_rfl le_rfl)
    exact ⟨y.1, rfl, e1, y.2⟩
  · by_cases d : ¬ g.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t)
    · simp only [under, answer_step f d, mid, if_pos d, lawWith, lawWith_bind, lawWith_map, PMF.pure_bind, e1 i,
        PMF.map_comp, PMF.map_bind, PMF.pure_map]
      rw [serve_onOracles (S := P.keyed U K T)]
      simp only [lawWith_bind, lawWith_map, lawWith, lawWith_via, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, comp_def]
      refine Coupled.map ((Coupled.exact (fun y u u' z => ?_) _ e2).mono (fun r r' y => ?_) le_rfl le_rfl)
      · rcases y with o | n | ⟨j, n⟩ | ⟨j, n, b⟩
        · obtain ⟨_, _⟩ := u
          obtain ⟨_, _⟩ := u'
          obtain ⟨⟨⟩, z⟩ := z
          simp only [use, Mid.call, lawWith_call, both_inl, host]
          exact coupled_maps _ _ _ fun _ _ => ⟨rfl, rfl, z⟩
        · rw [lawWith_call, hk i _ (.inl rfl)]; exact rd' (i, none) n u u' z
        · rw [lawWith_call, hk i _ (.inl rfl)]; exact rd' (i, some j) n u u' z
        · have := both_inr (h := h) (j, some i) (key (j, some i)) n z
          simp only [use, lawWith_map, lawWith_call]
          rw [hk i _ (.inr rfl)]
          split_ifs <;> simp only [Mid.call, lawWith_map, lawWith_call, host, cond_false]
          · rw [← PMF.map_id (both P U K T h _ u)] at this
            refine Coupled.map (this.of_map.mono (fun _ _ y => ?_) le_rfl le_rfl)
            exact ⟨congrArg (· = b) y.1, y.2⟩
          · refine Coupled.map (this.mono (fun _ _ y => ?_) le_rfl le_rfl)
            exact ⟨congrArg (· = b) y.1, y.2⟩
      · rw [y.1]
        refine ⟨rfl, rfl, fun j => ?_, y.2⟩
        by_cases c : j = i
        · subst c; simp
        · simpa [c] using e1 j
    · rw [under_ret (answer_refused f d), under_ret (a := (none, g.log, c)) (by simp only [mid]; rw [if_neg d]; rfl)]
      exact Coupled.pure ⟨rfl, rfl, e1, e2⟩
  · rw [under_ret (a := (none, g)) (by simp [Model.answer, Model.static]; rfl), under_ret (a := (none, g.log, c)) rfl]
    exact Coupled.pure ⟨rfl, rfl, e1, e2⟩
  · exact x.elim
end Resets
