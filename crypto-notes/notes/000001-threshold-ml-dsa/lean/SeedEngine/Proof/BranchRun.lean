import SeedEngine.Proof.BranchTable

/-! # From rounds to calls, with trees and opened coins -/
noncomputable section
namespace SeedEngine.Proof
open Finset Function Classical Common
open scoped ENNReal

namespace Branch
variable {Part Coins Coin : Type} {S : Calling Part} [Fintype Part] [Fintype Coins] [Nonempty Coins] [Fintype Coin] [Nonempty Coin]

/-- Values for all calls of opened coins and for the calls of trees that a check can make. -/
abbrev Fill (S : Calling Part) (Coin : Type) :=
  (S.Dg × S.O → S.Wide) × (S.Dg × S.D × Fin (S.most + 1) × S.Dg × Part → S.Dg × Coin)

/-- The table where it holds a value, and `ω` elsewhere. -/
def fill (T : Tb S Coins Coin) (ω : Fill S Coin) : Side S Coin :=
  (fun rid o => (T (.coin rid o)).getD (ω.1 (rid, o)), fun g p i h b =>
    if hi : i < S.most + 1 then (T (.link g p i h b)).getD (ω.2 (g, p, ⟨i, hi⟩, h, b)) else Classical.arbitrary _)

/-- The values `ω` with the answer `a` at the call `z`. -/
def put (ω : Fill S Coin) : (z : S.Ask) → S.Ans Coins Coin z → Fill S Coin
  | .coin rid o, a => (update ω.1 (rid, o) a, ω.2)
  | .link g p i h b, a => if hi : i < S.most + 1 then (ω.1, update ω.2 (g, p, ⟨i, hi⟩, h, b) a) else ω
  | _, _ => ω

/-- The distribution of a new answer. -/
def answer (Coins Coin : Type) [Fintype Coins] [Nonempty Coins] [Fintype Coin] [Nonempty Coin] :
    (z : S.Ask) → PMF (S.Ans Coins Coin z)
  | .name _ => (unif S.Dg : PMF S.Dg)
  | .chain .. => (unif (S.Dg × Coins) : PMF (S.Dg × Coins))
  | .coin .. => (unif S.Wide : PMF S.Wide)
  | .link .. => (unif (S.Dg × Coin) : PMF (S.Dg × Coin))

omit [Fintype Part] in
theorem oracle_eq : S.oracle Coins Coin = Env.random (answer Coins Coin) :=
  congrArg Env.random (funext fun z => by cases z <;> rfl)

variable {T T' : Tb S Coins Coin} {z : S.Ask} {φ : Side S Coin}

section Filling
omit [Fintype Part] [Fintype Coins] [Nonempty Coins] [Fintype Coin]

theorem fill_update (h : T z = none) (a : S.Ans Coins Coin z) (ω : Fill S Coin) :
    fill (update T z (some a)) ω = fill T (put ω z a) := by
  refine Prod.ext (funext₂ fun rid o => ?_) (funext₃ fun g p i => funext₂ fun k b => ?_) <;> simp only [fill]
  · by_cases e : Calling.Ask.coin rid o = z
    · subst e; simp [h, put]
    · rw [update_of_ne e]
      cases z with
      | coin rid' o' => simp only [put]; rw [update_of_ne fun k => e (by cases k; rfl)]
      | link => simp only [put]; split_ifs <;> rfl
      | _ => rfl
  · split_ifs with hi
    · by_cases e : Calling.Ask.link g p i k b = z
      · subst e; simp [h, put, hi]
      · rw [update_of_ne e]
        cases z with
        | link g' p' i' k' b' =>
          simp only [put]
          split_ifs
          · dsimp only
            rw [update_of_ne fun k => e (by cases k; rfl)]
          · rfl
        | _ => rfl
    · rfl

theorem near_put (T : Tb S Coins Coin) (a : S.Ans Coins Coin z) (ω : Fill S Coin) : Near (fill T ω) (fill T (put ω z a)) z := by
  cases z with
  | name => rfl
  | chain => rfl
  | coin => trivial
  | link g p i h b =>
    simp only [put]
    split_ifs with hi
    · refine ⟨rfl, fun g₁ ne => funext₂ fun p' i' => funext₂ fun k b' => ?_⟩
      simp only [fill]
      split_ifs
      · rw [update_of_ne fun k => ne (by cases k; rfl)]
      · rfl
    · exact ⟨rfl, fun _ _ => rfl⟩

/-- The functions agree with the table at the calls that a check can make. -/
def Fits (T : Tb S Coins Coin) (φ : Side S Coin) : Prop := (∀ rid o a, T (.coin rid o) = some a → φ.1 rid o = a) ∧
  ∀ g p i h b a, i ≤ S.most → T (.link g p i h b) = some a → φ.2 g p i h b = a

theorem fits_fill (T : Tb S Coins Coin) (ω : Fill S Coin) : Fits T (fill T ω) :=
  ⟨fun _ _ _ h => by simp [fill, h], fun _ _ _ _ _ _ hi h => by simp only [fill, h, dif_pos (Nat.lt_succ_of_le hi), Option.getD_some]⟩

omit [Nonempty Coin] in
theorem Fits.anti (f : Fits T' φ) (e : ∀ z a, T z = some a → T' z = some a) : Fits T φ :=
  ⟨fun _ _ _ h => f.1 _ _ _ (e _ _ h), fun _ _ _ _ _ _ hi h => f.2 _ _ _ _ _ _ hi (e _ _ h)⟩
end Filling

theorem mean_put (z : S.Ask) (F : Fill S Coin → ℝ≥0∞) :
    mean (answer Coins Coin z) (fun a => mean (unif (Fill S Coin)) fun ω => F (put ω z a)) = mean (unif (Fill S Coin)) F := by
  cases z with
  | name => exact mean_const _ (mean (unif (Fill S Coin)) F)
  | chain => exact mean_const _ (mean (unif (Fill S Coin)) F)
  | coin rid o =>
    simp only [put, mean_unif_prod]
    exact mean_redraw (rid, o) fun u => mean (unif _) fun v => F (u, v)
  | link g p i h b =>
    simp only [put]
    split_ifs with hi
    · simp only [mean_unif_prod]
      rw [mean_comm]
      exact mean_congr _ fun u _ => mean_redraw (g, p, (⟨i, hi⟩ : Fin (S.most + 1)), h, b) fun v => F (u, v)
    · exact mean_const _ _

omit [Fintype Part] in
theorem mean_old (T : Tb S Coins Coin) (z : S.Ask) :
    mean (answer Coins Coin z) (fun a => ind (∃ g, dig z a = some g ∧ (Holds T g ∨ Names T g))) ≤ 2 * sz T / Fintype.card S.Dg := by
  have two : mean (unif S.Dg) (fun g => ind (Holds T g ∨ Names T g)) ≤ 2 * sz T / Fintype.card S.Dg := by
    refine (mean_ind_or_le _ _ _).trans ?_
    rw [two_mul, ENNReal.add_div]
    refine add_le_add (mean_named T _ ?_ ?_) (mean_named T _ (fun _ _ h => h.1) ?_)
    · rintro z g ⟨a, h, -⟩; simp [h]
    · rintro z g g' ⟨a, h, e⟩ ⟨a', h', e'⟩; rw [h] at h'; cases h'; exact Option.some.inj (e.symm.trans e')
    · rintro z g g' ⟨-, e⟩ ⟨-, e'⟩; exact Option.some.inj (e.symm.trans e')
  cases z with
  | name => simpa [dig, answer] using two
  | chain => simpa [dig, answer, mean_unif_prod] using two
  | coin => simp [dig]
  | link => simpa [dig, answer, mean_unif_prod] using two

variable {Wins : S.Name → S.Dg → S.View Coins Coin → Prop}
  {Proves : S.Name → S.Dg → S.View Coins Coin → S.D → List (Part × Coin) → Prop} {ε : ℝ≥0∞}

omit [Fintype Part] in
theorem mean_lucky (hW : ∀ x g, Rarely (Wins x g) ε) (hP : ∀ x g t p, Rarely (Proves x g t p) ε) (hc : Clean T) (z : S.Ask) :
    mean (answer Coins Coin z) (fun a => ind (Lucky Wins Proves T φ z a)) ≤ ε := by
  cases z with
  | name => exact mean_le _ fun a _ => (ind_neg id).le.trans zero_le
  | coin => exact mean_le _ fun a _ => (ind_neg id).le.trans zero_le
  | chain r g e =>
    refine (mean_unif_prod (fun a : S.Dg × Coins => ind (Lucky Wins Proves T φ (.chain r g e) a))).le.trans
      (mean_le _ fun g' _ => ?_)
    by_cases h : ∃ c, Lucky Wins Proves T φ (.chain r g e) (g', c)
    · obtain ⟨-, x, g₀, t, c, no, -⟩ := h
      refine le_trans (mean_ind_mono _ ?_) ((hW x g₀).2 t (said φ x g₀ (t.length + 1) g e) no)
      rintro k - ⟨x', g₀', t', c', -, h⟩
      obtain ⟨rfl, rfl, rfl⟩ := c'.unique hc c rfl
      exact h
    · exact mean_le _ fun c _ => (ind_neg fun k => h ⟨c, k⟩).le.trans zero_le
  | link g p i h b =>
    refine (mean_unif_prod (fun a : S.Dg × Coin => ind (Lucky Wins Proves T φ (.link g p i h b) a))).le.trans
      (mean_le _ fun g' _ => ?_)
    by_cases k : ∃ c, Lucky Wins Proves T φ (.link g p i h b) (g', c)
    · obtain ⟨-, x, g₀, t, l, c, d, len, no, -⟩ := k
      refine le_trans (mean_ind_mono _ ?_) ((hP x g₀ t p).2 l b no)
      rintro k - ⟨x', g₀', t', l', c', d', len', -, h⟩
      obtain ⟨rfl, rfl, rfl⟩ := c'.unique hc c rfl
      obtain rfl := d'.unique hc d rfl (by omega)
      exact h
    · exact mean_le _ fun c _ => (ind_neg fun j => k ⟨c, j⟩).le.trans zero_le

variable (Wins Proves) in
/-- The chance over the filling that the table is not clean or holds a win. -/
def risk (T : Tb S Coins Coin) : ℝ≥0∞ :=
  mean (unif (Fill S Coin)) fun ω => ind ¬ (Clean T ∧ Safe Wins Proves T (fill T ω))

theorem fresh_call (hW : ∀ x g, Rarely (Wins x g) ε) (hP : ∀ x g t p, Rarely (Proves x g t p) ε) (T : Tb S Coins Coin) (z : S.Ask) :
    mean (ro (answer Coins Coin) z T) (fun r => risk Wins Proves r.2) ≤
      risk Wins Proves T + (ε + 2 * sz T / Fintype.card S.Dg) := by
  cases h : T z with
  | some a => rw [ro_some _ h, mean_pure]; exact le_self_add
  | none =>
    by_cases hc : Clean T
    swap
    · refine le_trans (mean_le _ fun r _ => mean_ind_le_one _ _) (le_trans (le_of_eq ?_) le_self_add)
      exact ((mean_congr _ fun ω _ => ind_pos fun k => hc k.1).trans (mean_const _ 1)).symm
    rw [ro_none _ h, mean_map]
    have step (a : S.Ans Coins Coin z) (ω : Fill S Coin) :
        ind (¬ (Clean (update T z (some a)) ∧ Safe Wins Proves (update T z (some a)) (fill (update T z (some a)) ω))) ≤
          ind (¬ (Clean T ∧ Safe Wins Proves T (fill T (put ω z a)))) + (ind (Lucky Wins Proves T (fill T ω) z a) +
            ind (∃ g, dig z a = some g ∧ (Holds T g ∨ Names T g))) := by
      refine le_trans (ind_mono fun bad => ?_) ((ind_or_le _ _).trans (add_le_add le_rfl (ind_or_le _ _)))
      by_contra n
      rw [not_or, not_or, not_not] at n
      rw [fill_update h] at bad
      exact bad ⟨clean_update hc fun g e k => n.2.2 ⟨g, e, .inl k⟩, safe_update (fun x g => (hW x g).1)
        (fun x g t p => (hP x g t p).1) hc n.1.2 (near_put T a ω) (fun g e k => n.2.2 ⟨g, e, .inr k⟩) n.2.1⟩
    refine (mean_mono _ fun a _ => mean_mono _ fun ω _ => step a ω).trans ?_
    simp only [mean_add, mean_const]
    refine add_le_add (mean_put z fun ω => ind ¬ (Clean T ∧ Safe Wins Proves T (fill T ω))).le (add_le_add ?_ (mean_old T z))
    rw [mean_comm]
    exact mean_le _ fun ω _ => mean_lucky hW hP hc z

theorem run_risk (hW : ∀ x g, Rarely (Wins x g) ε) (hP : ∀ x g t p, Rarely (Proves x g t p) ε) {α : Type}
    (q : Prog S.Ask (S.Ans Coins Coin) α) {m : ℕ} (hq : q.Calls (fun _ => true) m) (T : Tb S Coins Coin) :
    mean (lawWith (ro (answer Coins Coin)) q T) (fun r => risk Wins Proves r.2) ≤
      risk Wins Proves T + (m * ε + m * (2 * sz T + m) / Fintype.card S.Dg) := by
  induction q generalizing m T with
  | ret a => exact (mean_pure _ _).le.trans le_self_add
  | draw p k ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b _ => ih b (hq b) T)
  | ask z k ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := hq.1; simp at this; omega⟩
    refine (mean_bind _ _ _).le.trans ((mean_mono _ (g' := fun r => risk Wins Proves r.2 +
      (m * ε + m * (2 * (sz T + 1) + m) / Fintype.card S.Dg)) fun r hr => ?_).trans ?_)
    · refine (ih r.1 (m := m) (hq.2 r.1) r.2).trans ?_
      have : sz r.2 ≤ sz T + 1 := by rw [(mem_ro _ hr).1]; exact sz_update ..
      gcongr
    · rw [mean_add_const]
      refine (add_le_add_left (fresh_call hW hP T z) _).trans ?_
      rw [add_assoc]
      refine add_le_add le_rfl ?_
      calc _ = (m + 1) * ε + (2 * sz T + m * (2 * (sz T + 1) + m)) / (Fintype.card S.Dg : ℝ≥0∞) := by
            simp only [ENNReal.add_div]; ring
        _ ≤ _ := by
            refine add_le_add (le_of_eq (by push_cast; rfl)) ?_
            gcongr ?_ / _
            exact le_self_add.trans (le_of_eq (show _ + 1 = _ by push_cast; ring))

section Walks
omit [Fintype Part]

theorem run_extends {α : Type} {q : Prog S.Ask (S.Ans Coins Coin) α} {r} (hr : r ∈ (lawWith (ro (answer Coins Coin)) q T).support) :
    ∀ z a, T z = some a → r.2 z = some a := (Chain.support_fixed q T r hr).1

theorem grow_run {g : S.Dg} {p : S.D} (parts : List Part) {h : S.Dg} {l : List (Part × Coin)} {r}
    (hr : r ∈ (lawWith (ro (answer Coins Coin)) (S.grow Coins Coin g p parts h l) T).support) (c : Grown T g p h l)
    (len : l.length + parts.length ≤ S.most) (f : Fits r.2 φ) : (∃ h', Grown r.2 g p h' r.1) ∧ r.1 = grown φ g p parts h l := by
  induction parts generalizing h l T with
  | nil => obtain rfl := mem_lawWith_pure.1 hr; exact ⟨⟨h, c⟩, rfl⟩
  | cons a parts ih =>
    obtain ⟨o, ho, hr⟩ := mem_lawWith_seq.1 hr
    rw [lawWith_call] at ho
    simp only [List.length_cons] at len
    rw [grown, f.2 _ _ _ _ _ o.1 (by omega) (run_extends hr _ _ (Chain.ro_holds ho))]
    exact ih hr (.succ (c.mono (Chain.ro_extends ho)) (Chain.ro_holds ho)) (by simp; omega)

theorem trees_run {g : S.Dg} {lists : S.D → List Part} (len : ∀ p, (lists p).length ≤ S.most) (ps : List S.D) {r}
    (hr : r ∈ (lawWith (ro (answer Coins Coin)) (S.trees Coins Coin g lists ps) T).support) (f : Fits r.2 φ) :
    ∀ p ∈ ps, (∃ h', Grown r.2 g p h' (r.1 p)) ∧ r.1 p = grown φ g p (lists p) g [] := by
  induction ps generalizing T r with
  | nil => simp
  | cons p₀ ps ih =>
    obtain ⟨o, ho, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨o', ho', hr⟩ := mem_lawWith_seq.1 hr
    obtain rfl := mem_lawWith_pure.1 hr
    intro p hp
    by_cases e : p = p₀
    · subst e
      obtain ⟨⟨h', c⟩, e⟩ := grow_run _ ho .zero (by simpa using len p) (Fits.anti (T' := o'.2) f (run_extends ho'))
      simpa only [update_self] using ⟨⟨h', c.mono (run_extends ho')⟩, e⟩
    · simpa only [update_of_ne e] using ih ho' f p (by simpa [e] using hp)

/-- The table leads to the view and holds the trees of each of its rounds. -/
def Whole (T : Tb S Coins Coin) (φ : Side S Coin) (x : S.Name) (g₀ g : S.Dg) (t : S.View Coins Coin) : Prop :=
  Leads T φ x g₀ g t ∧ ∀ before r rest, t = before ++ r :: rest →
    ∃ g₁, Leads T φ x g₀ g₁ before ∧ ∀ p, ∃ h, Grown T g₁ p h (r.1.tree p)

theorem walk_run {x : S.Name} {g₀ : S.Dg} (es : List S.Str) {g : S.Dg} {t : S.View Coins Coin} {r}
    (hr : r ∈ (lawWith (ro (answer Coins Coin)) (S.walk Coins Coin x g₀ es g t) T).support) (f : Fits r.2 φ)
    (c : Whole T φ x g₀ g t) : ∃ g', Whole r.2 φ x g₀ g' r.1 := by
  induction es generalizing g t T with
  | nil => obtain rfl := mem_lawWith_pure.1 hr; exact ⟨g, c⟩
  | cons e es ih =>
    obtain ⟨w, hw, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨z, hz, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    rw [lawWith_call] at ha
    have e₂ := Chain.ro_extends ha
    have e₁ : ∀ y b, T y = some b → a.2 y = some b := fun y b k => e₂ _ _ (run_extends hz _ _ (run_extends hw _ _ k))
    have fz : Fits z.2 φ := (f.anti (run_extends hr)).anti e₂
    have tr := fun p => trees_run (S.short x _ e) _ hz fz p (by simp)
    have wide : w.1 = (S.opens x (t.length + 1) e).map (φ.1 g₀) := by
      cases k : S.opens x (t.length + 1) e with
      | none => rw [k] at hw; obtain rfl := mem_lawWith_pure.1 hw; rfl
      | some o =>
        rw [k] at hw
        obtain ⟨b, hb, hw⟩ := mem_lawWith_seq.1 hw
        obtain rfl := mem_lawWith_pure.1 hw
        rw [lawWith_call] at hb
        exact congrArg some ((fz.anti (run_extends hz)).1 _ _ _ (Chain.ro_holds hb)).symm
    have eq : (⟨e, w.1, z.1⟩ : S.Said Coin) = said φ x g₀ (t.length + 1) g e := by
      rw [said, wide, funext fun p => (tr p).2]
    refine ih hr ⟨eq ▸ .step (c.1.mono e₁) (Chain.ro_holds ha), fun before y rest k => ?_⟩
    rcases rest.eq_nil_or_concat with rfl | ⟨rest, last, rfl⟩
    · obtain ⟨rfl, k'⟩ := List.append_inj' k rfl
      obtain rfl := (List.cons.inj k').1
      exact ⟨g, c.1.mono e₁, fun p => (tr p).1.imp fun _ d => d.mono e₂⟩
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at k
      obtain ⟨g₁, d, d'⟩ := c.2 _ _ _ (List.append_inj' k rfl).1
      exact ⟨g₁, d.mono e₁, fun p => (d' p).imp fun _ d => d.mono e₁⟩
end Walks

/-- The bound for tests that hold only where round-by-round states hold. -/
theorem branched_of_le {Wins' : S.Name → S.Dg → S.View Coins Coin → Prop}
    {Proves' : S.Name → S.Dg → S.View Coins Coin → S.D → List (Part × Coin) → Prop}
    (hW : ∀ x g, Rarely (Wins x g) ε) (hP : ∀ x g t p, Rarely (Proves x g t p) ε) (le : ∀ x g t, Wins' x g t → Wins x g t)
    (le' : ∀ x g t p l, Proves' x g t p l → Proves x g t p l) (A : Prog S.Ask (S.Ans Coins Coin) (S.Name × List S.Str)) (Q : ℕ)
    (hQ : (Calling.cheats Wins' Proves' A).Calls (fun _ => true) Q) :
    (S.oracle Coins Coin).law (Calling.cheats Wins' Proves' A) True ≤ Q * ε + 2 * Q ^ 2 / Fintype.card S.Dg := by
  have run := run_risk hW hP (Calling.cheats Wins' Proves' A) hQ fun _ => none
  have zero : risk Wins Proves (fun _ => none : Tb S Coins Coin) = 0 :=
    (mean_congr _ fun ω _ => ind_neg fun k => k ⟨(fun _ _ _ _ _ h => nomatch h), fun _ _ _ _ c => nomatch c.name⟩).trans
      (mean_const _ 0)
  rw [oracle_eq, Env.law_true]
  refine (mean_pure _ _).le.trans (le_trans (mean_mono _ fun r hr => ?_) (run.trans ?_))
  · by_cases win : r.1
    swap
    · rw [ind_neg win]; exact zero_le
    refine (ind_le_one _).trans (le_mean _ fun ω _ => (ind_pos fun good => ?_).ge)
    obtain ⟨y, -, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨g, h2, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨o, h3, hr⟩ := mem_lawWith_seq.1 hr
    obtain rfl := mem_lawWith_pure.1 hr
    rw [lawWith_call] at h2
    obtain ⟨g', c, c'⟩ := walk_run _ h3 (fits_fill _ ω) ⟨.base (Chain.ro_holds h2), by simp⟩
    rcases win with w | ⟨before, y', rest, p, k, w⟩
    · exact (good.2 _ _ _ _ c).1 (le _ _ _ w)
    · obtain ⟨g₁, d, d'⟩ := c' _ _ _ k
      obtain ⟨h, d'⟩ := d' p
      exact (good.2 _ _ _ _ d).2 _ _ _ d' (le' _ _ _ _ _ w)
  · rw [zero, zero_add, show sz (fun _ => none : Tb S Coins Coin) = 0 by simp [sz, ind], mul_zero, zero_add, ← sq]
    exact add_le_add le_rfl (Chain.sq_le _ _)
end Branch

theorem branched : Branched := fun _ _ _ _ _ _ _ _ _ _ _ _ hW hP A Q hQ =>
  Branch.branched_of_le hW hP (fun _ _ _ h => h) (fun _ _ _ _ _ h => h) A Q hQ

end SeedEngine.Proof
