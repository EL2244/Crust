import Ml87.Glaze.Centred.Game.Proof.Sessions.TieLight
-- A copy of `Glaze.Centred.Game.Proof.Sessions.TieJoin` at the constants of ML-DSA-87.
/-! # Sessions: Join keeps the tie -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts} {k : Public}
  {d : Deal Γ.ρ} {a : Rho × Mat} {K K' : Party Γ.ρ → Party Γ.ρ → B32} {t : Top Γ} {L : LeftSt Γ} {R : NowSt U Z} {id : B32}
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
theorem list_tie (n m : ℕ) (u : LowSt U Z) : Coupled (fun v r => r.2.1.1 = u.1.1 ∧ r.2.1.2.read = u.1.2.read ∧
      (∀ x, (∀ l : Fin n, x ≠ .draw id (m + l) i) → r.2.2 x = u.2 x ∧ r.2.1.2.law x = u.1.2.law x) ∧
      ∀ l : Fin n, r.2.2 (.draw id (m + l) i) = some (.listed (v l)) ∧ r.2.1.2.law (.draw id (m + l) i) = some (listLaw d S B i) ∧
        (v l).1.κ = Γ.Δ.shape B.row (Γ.Δ.rest d S i)) 1 0
    (each n fun _ => listed (Γ.Δ.shape B.row (Γ.Δ.rest d S i)))
    (lawWith (lowHost U Z g N d a) ((List.range' m n).forM fun n => low (.list id n S B i)) u) := by
  induction n generalizing m u with
  | zero => exact Coupled.pure ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, fun l => l.elim0⟩
  | succ n ih =>
    rw [List.range'_succ, List.forM_eq_forM, List.forM_cons, lawWith_seq, low, lawWith_call, low_list, PMF.bind_map]
    refine coupled_same _ fun e he => coupled_map_left ((ih (m + 1) _).mono (fun v r ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun x hx => ?_,
      Fin.cases ?_ fun l => ?_⟩) le_rfl le_rfl)
    · have := h3 x fun l => by simpa only [Fin.val_succ, add_assoc, add_comm 1] using hx l.succ
      exact ⟨this.1.trans (update_off (hx 0)), this.2.trans (update_off (hx 0))⟩
    · have := h3 (.draw id m i) fun l c => by have := (Name.draw.inj c).2.1; omega
      exact ⟨this.1.trans (by simp only [update_self, Fin.cons_zero]), this.2.trans (by simp only [update_self]), listed_shape _ e he⟩
    · simpa only [Fin.val_succ, add_assoc, add_comm 1, Fin.cons_succ] using h4 l
theorem placed_eq (s : Sim Γ) : placed s id B = { s with base := (placed s id B).base, next := (placed s id B).next } := by
  unfold placed; split_ifs <;> rfl
/-- The watch at Join stops, or stays as it is. -/
theorem after_join (T : Tie U Z d a K K' L R) (r : Bool) (s s' : Real Γ) : After U Z j d a K K'
    (r, ((L.1.1.1, L.1.1.2.note U s s' (.act i (.join id S B)) r), L.1.2), L.2) (r, R) := by
  simp only [Watch.note]
  split_ifs
  · exact .inl ⟨.long, by simp [Watch.halt, T.stop.1], trivial⟩
  · exact .inr ⟨rfl, by simpa only [Watch.halt, Option.or_none] using T⟩
theorem Tie.joined (T : Tie U Z d a K K' L R) (H : Sane U Z j g N k t R.1.1 R.2.1.1) (hp : p ∈ L.1.1.1.pools id)
    (hq : q ∈ R.1.1.pools id) (hi : i ∉ U.1) (hm : i ∈ q.set) (hj : i ∉ q.joined) {u : LowSt U Z}
    {v : ℕ → Option (Entry × MeasureTheory.Measure (Vec 257))} (core : u.1.1 = R.2.1.1) (read : u.1.2.read = R.2.1.2.read)
    (old : ∀ x, (∀ n, x ≠ .draw id n i) → u.2 x = R.2.2 x ∧ u.1.2.law x = R.2.1.2.law x)
    (new : ∀ n < p.order.size, ∃ e ∈ v n, u.2 (.draw id n i) = some (.listed e) ∧
      u.1.2.law (.draw id n i) = some (listLaw d p.set p.order i) ∧ e.1.κ = Γ.Δ.shape p.order.row (Γ.Δ.rest d p.set i)) :
    Tie U Z d a K K' (((⟨update L.1.1.1.vault i { L.1.1.1.vault i with
        listed := fun x => if x.1 = id then v x.2 else (L.1.1.1.vault i).listed x },
        update L.1.1.1.pools id (some (entered p i fun n => (v n).map (·.1)))⟩, L.1.1.2), L.1.2), L.2)
      ((placed (R.1.1.put id (entered q i fun _ => none)) id B, R.1.2), u) := by
  have h := (T.pools id).2 p hp q hq
  have ht := (H.pools id q hq).untagged hm hj
  have unmade (b l) : R.1.1.made (id, b, l) = none := by_contra fun c => (H.made_tag c hq).1 ht
  have unsent (n l) : R.1.1.sent (id, n) l = none := by_contra fun c =>
    let ⟨_, _, b, _, _, hv⟩ := H.sent id n l c; H.view_made hv (unmade b l)
  rw [placed_eq]
  refine T.repool (fun l => ?_) (fun _ e => placed_off _ e) (core ▸ .refl _) (fun x _ hx => old x fun n => hx n i)
    (fun _ _ _ => congrFun read _) ⟨⟨h.same.1, h.same.2.1, congrArg (insert i) h.same.2.2.1, h.same.2.2.2⟩, fun l => ?_, h.proved,
      fun n => ⟨(h.shares n).1, fun x hx x' hx' => ?_⟩, fun l hl hu b hb n hn => ?_⟩ (fun _ _ _ _ _ _ e => ⟨q, hq, rfl, e⟩)
    fun _ h₀ => (congrArg Pool.order (Option.mem_unique hq h₀) :)
  · by_cases e : l = i
    · subst e; exact ⟨_, update_on, fun y hy => if_neg hy⟩
    · exact ⟨_, update_off e, fun _ _ => rfl⟩
  · by_cases e : l = i
    · simp [e, hi]
    · simpa [e] using h.entries l
  · obtain ⟨h1, -, h2⟩ := (h.shares n).2 x hx x' hx'
    refine ⟨h1, fun l y e => by simp [unsent] at e, ?_⟩
    rw [(old (.coin id n) nofun).1, (old (.coin id n) nofun).2, read]; exact h2
  · by_cases e : l = i
    · subst e
      obtain ⟨e, he, h1, h2, h3⟩ := new _ (number_lt hb hn)
      exact ⟨e, by simpa using he, h3, by simpa using ⟨_, he⟩, fun _ => ⟨h1, h2⟩, fun x hx => by simp [unmade] at hx⟩
    · obtain ⟨x, hx, h1, h2, h3, -⟩ := h.draws l ((mem_insert.1 hl).resolve_left e) hu b hb n hn
      have := old (.draw id (p.order.number b n) l) fun m c => e (by cases c; rfl)
      exact ⟨x, by simpa [e] using hx, h1, by simpa [e] using h2, fun c => by rw [this.1, this.2]; exact h3 c,
        fun x hx => by simp [unmade] at hx⟩
theorem tie_join (T : Tie U Z d a K K' L R) (H : Sane U Z j g N k t R.1.1 R.2.1.1) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.row t).T') (hi : i ∉ U.1) :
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
    exact after_join T ..
  have h := (T₁.pools id).2 p left_put_mem q put_mem
  obtain ⟨s1, s2, s3, -⟩ := h.same
  rw [show poolFor _ _ = _ from h1]
  simp only [Option.elim_some, Pool.serve, map_pure, lawWith_pure, PMF.pure_map, PMF.pure_bind, Ask.pool]
  by_cases ok : q.set = S ∧ q.order = B ∧ i ∈ S ∧ i ∉ q.joined
  swap
  · rw [midOp_join_no fun q' e => Option.mem_unique h2 e ▸ ok, show poolFor _ _ = _ from h2]
    rw [← s1, ← s2, ← s3] at ok
    simp only [if_neg ok, Bool.false_eq_true, if_false, lawWith_pure]
    refine Coupled.pure ?_
    simp only [update_eq_self]
    exact after_join T₁ ..
  have H₁ := H.poolFor hT h2
  have he : q.entries i = none := by_contra fun c => ok.2.2.2 ((H₁.pools _ q put_mem).entries.1 i c)
  have ok' : p.set = S ∧ p.order = B ∧ i ∈ S ∧ i ∉ p.joined := by rwa [s1, s2, s3]
  rw [midOp_join h2 ok he]
  simp only [if_pos ok', if_true]
  rw [lawWith_sample_seq, lawWith_map, show Γ.Δ.rest (L.1.1.1.vault i).key S i = Γ.Δ.rest d S i by rw [(T.keys i).1, rest_heldBy],
    List.range_eq_range', ← PMF.bind_pure (PMF.map _ _), PMF.bind_map]
  refine coupled_bind (list_tie B.size 0 R.2) fun v r ⟨e1, e2, e3, e4⟩ => ?_
  split_ifs with fits
  · rw [lawWith_seq, link_ask g i (.enter ..)]
    simp only [check, poolFor, Ask.pool, update_self, Option.elim_some, Pool.serve, mem_insert_self, (h.entries i).2.2 he, and_self,
      if_true, map_pure, lawWith_pure, PMF.pure_map, PMF.pure_bind, update_idem]
    have := T₁.joined (id := id) (B := B) (v := fun n => if h : n < B.size then some (v ⟨n, h⟩) else none) H₁ left_put_mem put_mem hi
      (ok.1 ▸ ok.2.2.1) ok.2.2.2 e1 e2 (fun x hx => e3 x fun l => hx _) fun n hn => by
        rw [s2, ok.2.1] at hn; rw [s1, s2, ok.1, ok.2.1]
        exact ⟨v ⟨n, hn⟩, dif_pos hn, by simpa using e4 ⟨n, hn⟩⟩
    simp only [Ask.pool, update_idem, put_put] at this
    exact Coupled.pure (after_join this ..)
  · refine Coupled.pure (.inl ⟨.long, ?_, trivial⟩)
    have no : ¬ joinedIn L.1.1.1.pools id i := fun ⟨y, hy, e⟩ => by
      obtain rfl : y = p := by simpa [poolFor, show L.1.1.1.pools id = some y from hy] using h1
      exact ok.2.2.2 (s3 ▸ e)
    simp only [Watch.note]
    rw [if_pos ⟨no, ⟨_, update_on, mem_insert_self ..⟩, trivial⟩]
    simp [Watch.halt, T.stop.1]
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

end Glaze.Game.Sess
