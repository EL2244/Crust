import Ml87.Glaze.Groups.Proof.Session.TieLight
-- A copy of `Ml87.Glaze.Joined.Proof.Session.TieJoin` for keys on small groups.
/-! # Sessions: Join keeps the tie -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts} {k : Public}
  {d : Deal Γ.ρ} {a : Rho × Mat} {K K' : Party Γ.ρ → Party Γ.ρ → B32} {t : Top Γ} {L : LeftSt Γ} {R : NowSt U Z} {id : Sid}
  {p q : Pool Γ} {i : Party Γ.ρ} {S : Finset (Party Γ.ρ)} {B : Order Γ}

theorem listed_shape (κ : Fin 128 → ℤ) : ∀ e ∈ (listed κ).support, e.1.κ = κ := by
  intro e he
  obtain ⟨_, -, he⟩ := (PMF.mem_support_bind_iff ..).1 he
  obtain ⟨_, -, he⟩ := (PMF.mem_support_bind_iff ..).1 he
  obtain ⟨_, -, he⟩ := (PMF.mem_support_bind_iff ..).1 he
  rw [(PMF.mem_support_pure_iff ..).1 he]
theorem low_list (n) (u : LowSt U Z) : lowHost U Z g N d a (.list id n S B i) u = (listed (Γ.Δ.shape B.row (Γ.Δ.rest d S i))).map fun e =>
    ((), (u.1.1, { u.1.2 with law := update u.1.2.law (.draw id n i) (some (listLaw d S B i)) }), update u.2 (.draw id n i) (some (.listed e))) := by
  simp only [under, celled, cellOp, lawWith_map, lawWith_call, now, listLaw, PMF.map_comp]; rfl
/-- The values that a party lists at Join, beside the cells that the simulator fills. -/
theorem list_tie (n m : ℕ) (u : LowSt U Z) : Coupled (fun v r => r.2.1.1 = u.1.1 ∧ (r.2.1.2.read = u.1.2.read ∧ r.2.1.2.dealt = u.1.2.dealt) ∧
      (∀ x, (∀ l : Fin n, x ≠ .draw id (m + l) i) → r.2.2 x = u.2 x ∧ r.2.1.2.law x = u.1.2.law x) ∧
      ∀ l : Fin n, r.2.2 (.draw id (m + l) i) = some (.listed (v l)) ∧ r.2.1.2.law (.draw id (m + l) i) = some (listLaw d S B i) ∧
        (v l).1.κ = Γ.Δ.shape B.row (Γ.Δ.rest d S i)) 1 0
    (each n fun _ => listed (Γ.Δ.shape B.row (Γ.Δ.rest d S i)))
    (lawWith (lowHost U Z g N d a) ((List.range' m n).forM fun n => low (.list id n S B i)) u) := by
  induction n generalizing m u with
  | zero => exact Coupled.pure ⟨rfl, ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun l => l.elim0⟩
  | succ n ih =>
    rw [List.range'_succ, List.forM_eq_forM, List.forM_cons, lawWith_seq, low, lawWith_call, low_list, PMF.bind_map]
    refine coupled_same _ fun e he => coupled_map_left ((ih (m + 1) _).mono (fun v r ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun x hx => ?_,
      Fin.cases ?_ fun l => ?_⟩) le_rfl le_rfl)
    · have := h3 x fun l => by simpa only [Fin.val_succ, add_assoc, add_comm 1] using hx l.succ
      exact ⟨this.1.trans (update_off (hx 0)), this.2.trans (update_off (hx 0))⟩
    · have := h3 (.draw id m i) fun l c => by have := (Name.draw.inj c).2.1; omega
      exact ⟨this.1.trans (by simp only [update_self, Fin.cons_zero]), this.2.trans (by simp only [update_self]), listed_shape _ e he⟩
    · simpa only [Fin.val_succ, add_assoc, add_comm 1, Fin.cons_succ] using h4 l
theorem Tie.joined (T : Tie U Z d a K K' L R) (H : Sane U Z j g N k t R.1.1 R.2.1.1) (hp : p ∈ L.1.1.1.pools id)
    (hq : q ∈ R.1.1.pools id) (hi : i ∉ U.1) (hm : i ∈ q.set) (hj : i ∉ q.joined) {u : LowSt U Z}
    {v : ℕ → Option (Entry × MeasureTheory.Measure (Vec 257))} (core : u.1.1 = R.2.1.1) (read : u.1.2.read = R.2.1.2.read ∧ u.1.2.dealt = R.2.1.2.dealt)
    (old : ∀ x, (∀ n, x ≠ .draw id n i) → u.2 x = R.2.2 x ∧ u.1.2.law x = R.2.1.2.law x)
    (new : ∀ n < p.order.size, ∃ e ∈ v n, u.2 (.draw id n i) = some (.listed e) ∧
      u.1.2.law (.draw id n i) = some (listLaw d p.set p.order i) ∧ e.1.κ = Γ.Δ.shape p.order.row (Γ.Δ.rest d p.set i)) :
    Tie U Z d a K K' (((⟨update L.1.1.1.vault i { L.1.1.1.vault i with
        listed := fun x => if x.1 = id then v x.2 else (L.1.1.1.vault i).listed x },
        update L.1.1.1.pools id (some (entered p i fun n => (v n).map fun e => ⟨e.1, 0, 0⟩))⟩, L.1.1.2), L.1.2), L.2)
      ((R.1.1.put id (entered q i fun _ => none), R.1.2), u) := by
  have h := (T.pools id).2 p hp q hq
  have ht := (H.pools id q hq).untossed hi hm hj
  have unmade (b l) : R.1.1.made (id, b, l) = none := by_contra fun c => (H.made_tag c hq).1 ht
  refine T.repool (fun l => ?_) (core ▸ .refl _) (fun x _ hx => old x fun n => hx n i) (fun _ _ _ => ⟨congrFun read.1 _, congrFun read.2 _⟩)
    ⟨⟨h.same.1, h.same.2.1, congrArg (insert i) h.same.2.2.1, h.same.2.2.2⟩, fun l => ?_, h.proved,
      fun n => ⟨(h.shares n).1, fun _ _ _ _ τ hτ => absurd ((h.same.2.2.2.1.trans ht).symm.trans hτ) nofun⟩, fun l hl hu b hb n hn => ?_⟩
    fun _ h₀ => Option.mem_unique hq h₀ ▸ ⟨rfl, rfl, fun _ h => h⟩
  · by_cases e : l = i
    · subst e; exact ⟨_, update_on, fun y hy => if_neg hy⟩
    · exact ⟨_, update_off e, fun _ _ => rfl⟩
  · by_cases e : l = i
    · simp [e, hi]
    · simpa [e] using h.entries l
  · by_cases e : l = i
    · subst e
      obtain ⟨e, he, h1, h2, h3⟩ := new _ (p.order.number_lt hb hn)
      exact ⟨e, by simpa using he, h3, by simp [show v _ = some e from he], fun _ => ⟨h1, h2⟩, absurd (unmade ..)⟩
    · obtain ⟨x, hx, h1, h2, h3, -⟩ := h.draws l ((mem_insert.1 hl).resolve_left e) hu b hb n hn
      have := old (.draw id (p.order.number b n) l) fun m c => e (by cases c; rfl)
      exact ⟨x, by simpa [e] using hx, h1, by simpa [e] using h2, fun c => by rw [this.1, this.2]; exact h3 c, absurd (unmade ..)⟩
theorem tie_join (T : Tie U Z d a K K' L R) (H : Sane U Z j g N k t R.1.1 R.2.1.1) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') (hi : i ∉ U.1) :
    Coupled (After U Z j d a K K') 1 0 (leftOp U j g d a i (.join id S B) L) (nowOp U Z j g N d a K i (.join id S B) R) := by
  rw [left_op U j g d a i (.join id S B) nofun, now_op]
  refine Coupled.map ?_
  simp only [operate]
  rw [lawWith_seq, link_ask g i (.join id S B), check]
  rcases T.poolFor (.join id S B) with ⟨h1, h2⟩ | ⟨p, h1, q, h2, T₁⟩
  · rw [midOp_join_no (by simp [h2]), h1, h2]
    simp only [Option.elim_none, lawWith_pure, PMF.pure_map, PMF.pure_bind, Ask.refuse, Bool.false_eq_true, if_false]
    refine Coupled.pure ?_
    simp only [update_eq_self]
    exact .inr ⟨rfl, T⟩
  have h := (T₁.pools id).2 p left_put_mem q put_mem
  obtain ⟨s1, s2, s3, -⟩ := h.same
  rw [show poolFor _ _ = _ from h1]
  simp only [Option.elim_some, Pool.serve, map_pure, lawWith_pure, PMF.pure_map, PMF.pure_bind, Ask.pool]
  by_cases ok : q.set = S ∧ q.order = B ∧ i ∈ S ∧ i ∉ q.joined ∧ q.entries i = none
  swap
  · rw [midOp_join_no fun q' e => Option.mem_unique h2 e ▸ ok, show poolFor _ _ = _ from h2]
    rw [← s1, ← s2, ← s3, ← (h.entries i).2] at ok
    simp only [if_neg ok, Bool.false_eq_true, if_false, lawWith_pure]
    refine Coupled.pure ?_
    simp only [update_eq_self]
    exact .inr ⟨rfl, T₁⟩
  have ok' : p.set = S ∧ p.order = B ∧ i ∈ S ∧ i ∉ p.joined ∧ p.entries i = none := by rwa [s1, s2, s3, (h.entries i).2]
  rw [midOp_join h2 ok]
  simp only [if_pos ok', if_true]
  rw [lawWith_sample_seq, lawWith_map, show Γ.Δ.rest (L.1.1.1.vault i).key S i = Γ.Δ.rest d S i by rw [(T.keys i).1, rest_heldBy],
    List.range_eq_range', ← PMF.bind_pure (PMF.map _ _), PMF.bind_map]
  refine coupled_bind (list_tie B.size 0 R.2) fun v r ⟨e1, e2, e3, e4⟩ => ?_
  rw [lawWith_seq, link_ask g i (.enter ..)]
  simp only [check, poolFor, Ask.pool, update_self, Option.elim_some, Pool.serve, ok'.1, ok'.2.2.1, ok'.2.2.2.2, and_self,
    if_true, map_pure, lawWith_pure, PMF.pure_map, PMF.pure_bind, update_idem]
  have := T₁.joined (id := id) (v := padWith none fun n => some (v n)) (H.poolFor hT h2) left_put_mem put_mem hi
    (ok.1 ▸ ok.2.2.1) ok.2.2.2.1 e1 e2 (fun x hx => e3 x fun l => hx _) fun n hn => by
      rw [ok'.2.1] at hn; rw [ok'.1, ok'.2.1]
      exact ⟨v ⟨n, hn⟩, padWith_lt _ _ hn, by simpa using e4 ⟨n, hn⟩⟩
  simp only [Ask.pool, update_idem, put_put, entered, ok'.1] at this
  exact Coupled.pure (.inr ⟨rfl, this⟩)
theorem tieAt2 : TieAt 2 := by
  intro Γ hρ U Z j g N d a K K' x hx
  rcases x with _ | ⟨i, run, x | x⟩ | i | ⟨c, x⟩
  any_goals cases hx
  cases x <;> try cases hx
  rename_i id S B
  refine keepsTie_step U Z j g N d a K K' i run _ fun t L R hi al H T => ?_
  simp only [control]
  split_ifs
  swap
  · exact Coupled.pure (.inr ⟨rfl, T⟩)
  rw [op, lawWith_call_seq, lawWith_call_seq]
  refine coupled_bind (tie_join T H (rows_T hρ) hi) fun r r' e => e.elim (after_halted U Z j g N d a K K' i _ _) fun e => ?_
  rw [e.1]
  split_ifs <;> exact Coupled.pure (.inr ⟨rfl, e.2⟩)

end Glaze.Game.Joined.Sess
