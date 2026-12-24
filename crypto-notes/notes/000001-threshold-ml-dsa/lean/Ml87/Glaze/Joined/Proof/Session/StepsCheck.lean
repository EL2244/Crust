import Ml87.Glaze.Joined.Proof.Session.StepsPool
import Ml87.Glaze.Joined.Proof.Session.StepsOps
-- A copy of `Glaze.Joined.Proof.Session.StepsCheck` at the constants of ML-DSA-87.
/-! # Sessions: calls of the check keep the simulator's state sane -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts} {k : Public}
  {d : Deal Γ.ρ} {a : Rho × Mat} {t : Top Γ} {s : Sim Γ} {c : Core U Z} {id : Sid} {p : Pool Γ}

variable (U Z) in
/-- The first read of the shares of a coin in the simulator. -/
def dealNow (id : Sid) (p : Pool Γ) (τ : Tossed) (n : ℕ) : OnLow U Z (Party Γ.ρ → Score) := low (.deal id n p.joined (τ.due n) p.order)
theorem midCheck_eq (caller) (x : Ask Γ) : midCheck U Z j s caller x = (poolFor s.pools x).elim (pure (x.refuse, s)) fun p =>
    (fun r => (r.1, s.put x.pool r.2)) <$> p.serve sample (tossing U Z j x.pool) (dealNow U Z x.pool) caller x := rfl
section
variable {M : Type → Type 1} [Monad M] {draw : {α : Type} → PMF α → M α} {tossing : Pool Γ → ℕ → M (Party Γ.ρ → Spin Γ.R)}
  {dealing : Pool Γ → Tossed → ℕ → M (Party Γ.ρ → Score)} {τ : Tossed} {i : Party Γ.ρ}
theorem serve_share (h : p.tossed = some τ) (n) : p.serve draw tossing dealing (some i) (.share id n) = if i ∈ p.joined ∧ n < p.order.size then
    (fun r => (some (r.1 i), { p with shares := r.2 })) <$> cell p.shares n (dealing p τ n) else pure (none, p) := by
  simp only [Pool.serve, h, Option.elim]
theorem serve_share_none (h : p.tossed = none) (n) : p.serve draw tossing dealing (some i) (.share id n) = pure (none, p) := by
  simp only [Pool.serve, h, Option.elim]
/-- The test of a proof, on the toss `ω` of its block and the shares `E` of its coin. -/
def Takes (p : Pool Γ) (τ : Tossed) (x : Claimed Γ) (r : ℤ) (ω : Party Γ.ρ → Spin Γ.R) (E : Party Γ.ρ → Score) : Prop :=
  ∃ u ∈ p.links, ∃ e ∈ (p.entries x.who).bind (· x.n),
    e.entry.Proves p.order.line ((ω x.who).at (x.n % p.order.K)) x.pick.2 r (x.o - if x.who ∈ p.joined then E x.who else e.E (Fin.ofNat _ x.n)) ∧
    x.link = if x.who ∈ p.joined then u (x.n / 4) x.who else linkOf τ.lam e.E e.μ
theorem serve_prove (h : p.tossed = some τ) (x : Claimed Γ) (r) (ok : x.who ∈ p.set ∧ x.n < p.order.size) :
    p.serve draw tossing dealing (some x.who) (.prove id x r) = (do
      let w ← cell p.spins (x.n / p.order.K) (tossing p (x.n / p.order.K)); let E ← cell p.shares x.n (dealing p τ x.n)
      pure (decide (Takes p τ x r w.1 E.1), { p with spins := w.2, shares := E.2, proved := if Takes p τ x r w.1 E.1 then update p.proved x (some r) else p.proved })) := by
  simp only [Pool.serve, h, Option.elim, true_and, if_pos ok]
  refine congrArg _ (funext fun w => congrArg _ (funext fun E => congrArg pure (Prod.ext (decide_eq_decide.2 Iff.rfl) ?_)))
  by_cases c : Takes p τ x r w.1 E.1
  · rw [if_pos c]; exact congrArg (fun y => { p with tossed := some τ, spins := w.2, shares := E.2, proved := y }) (if_pos c)
  · rw [if_neg c]; exact congrArg (fun y => { p with tossed := some τ, spins := w.2, shares := E.2, proved := y }) (if_neg c)
theorem serve_prove_no (x : Claimed Γ) (r) (h : p.tossed = none ∨ ¬ (x.who = i ∧ i ∈ p.set ∧ x.n < p.order.size)) :
    p.serve draw tossing dealing (some i) (.prove id x r) = pure (false, p) := by
  rcases e : p.tossed with _ | τ
  · simp only [Pool.serve, e, Option.elim]
  · simp only [Pool.serve, e, Option.elim, if_neg (h.resolve_left (by simp [e]))]
end
theorem law_toss (h : #p.set = p.order.line.T' ∧ Γ.Δ.listed p.set p.order.row) {b} (hn : c.1.blocks (place id b) = none ∧ c.1.attempts + p.order.K ≤ N.a) (tr st) :
    lawWith (lowHost U Z g N d a) (tossing U Z j id p b) ((c, tr), st) =
      (spun _ Γ.R p.order.K).map fun ω => (ω, (begun c (place id b) ⟨p.set, p.order, h, j⟩ (p.cheating U b) ω, tr), st) := by
  simp only [tossing, dif_pos h]
  rw [low, lawWith_call_seq, low_start, if_pos hn, PMF.bind_map]; rfl
theorem law_cell {Q ι β σ : Type} [DecidableEq ι] {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (T : ι → Option β) (n : ι) (f : Prog Q R β) (u : σ) :
    lawWith h (cell T n f) u = (T n).elim ((lawWith h f u).map fun r => ((r.1, update T n (some r.1)), r.2)) fun v => .pure ((v, T), u) := by
  unfold cell; cases T n
  · refine (lawWith_map ..).trans ?_; rw [Option.elim_none]; congr!
  · rfl
theorem deal_still (q : Pool Γ) (τ n) {u : LowSt U Z} : ∀ r ∈ (lawWith (lowHost U Z g N d a) (dealNow U Z id q τ n) u).support, r.2.1.1 = u.1.1 := by
  intro r hr
  simp only [dealNow, low, lawWith_call] at hr
  exact low_still (x := .deal ..) nofun r hr
section
variable (H : Sane U Z j g N k t s c) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') (hp : p ∈ s.pools id)
include H hT hp
theorem Sane.spinCell {b} (ht : p.tossed ≠ none) (hb : b < p.order.blocks) {tr st} :
    ∀ r ∈ (lawWith (lowHost U Z g N d a) (cell p.spins b (tossing U Z j id p b)) ((c, tr), st)).support,
      r.1.2 b = some r.1.1 ∧ r.2.1.2 = tr ∧ r.2.2 = st ∧ Sane U Z j g N k t (s.put id { p with spins := r.1.2 }) r.2.1.1 ∧
      Frame t s c t (s.put id { p with spins := r.1.2 }) r.2.1.1 := by
  intro r hr
  rw [law_cell] at hr
  cases e : p.spins b <;> simp only [e, Option.elim] at hr
  · rw [law_toss ((H.pools id p hp).team hT ht) (H.free hT hp ht hb e), PMF.map_comp] at hr
    obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨update_on, rfl, rfl, H.spun hT hp ht hb e ω, H.frame_spun hT hp ht hb e _ _ ω⟩
  · rw [(PMF.mem_support_pure_iff ..).1 hr]
    exact ⟨e, rfl, rfl, (put_same hp).symm ▸ H, (put_same hp).symm ▸ .refl ..⟩
theorem Sane.shareCell {n} (ht : p.tossed ≠ none) (hn : n < p.order.size) (q τ) {tr st} :
    ∀ r ∈ (lawWith (lowHost U Z g N d a) (cell p.shares n (dealNow U Z id q τ n)) ((c, tr), st)).support,
      r.1.2 n = some r.1.1 ∧ r.2.1.1 = c ∧ Sane U Z j g N k t (s.put id { p with shares := r.1.2 }) c ∧ Follows p { p with shares := r.1.2 } := by
  intro r hr
  rw [law_cell] at hr
  cases e : p.shares n <;> simp only [e, Option.elim] at hr
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨update_on, deal_still q τ n y hy, H.shared hT hp ht hn e _, follows_shares e _⟩
  · rw [(PMF.mem_support_pure_iff ..).1 hr]
    exact ⟨e, rfl, (put_same hp).symm ▸ H, .refl p⟩
/-- The read of a toss, by any caller. -/
theorem Sane.spin (caller b) {tr st} : ∀ r ∈ (lawWith (lowHost U Z g N d a) (midCheck U Z j s caller (.spin id b)) ((c, tr), st)).support,
    ∃ tw, r.1.2 = s.put id { p with spins := tw } ∧ r.2.1.2 = tr ∧ r.2.2 = st ∧ Sane U Z j g N k t r.1.2 r.2.1.1 ∧
      Frame t s c t r.1.2 r.2.1.1 ∧ (p.tossed ≠ none → b < p.order.blocks → tw b ≠ none ∧ r.1.1 = tw b) := by
  intro r hr
  simp only [midCheck_eq, Joined.poolFor, Ask.pool, show s.pools id = some p from hp, Option.elim_some] at hr
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  have e : p.serve sample (tossing U Z j id) (dealNow U Z id) caller (.spin id b) =
    if p.tossed ≠ none ∧ b < p.order.blocks then (fun r => (some r.1, { p with spins := r.2 })) <$> cell p.spins b (tossing U Z j id p b)
    else pure (none, p) := by cases caller <;> rfl
  rw [e] at hy
  split_ifs at hy with ok
  · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    obtain ⟨h1, h2, h3, h4, h5⟩ := H.spinCell hT hp ok.1 ok.2 w hw
    exact ⟨_, rfl, h2, h3, h4, h5, fun _ _ => ⟨h1.trans_ne (Option.some_ne_none _), h1.symm⟩⟩
  · rw [mem_lawWith_pure.1 hy]
    exact ⟨p.spins, rfl, rfl, rfl, (put_same hp).symm ▸ H, (put_same hp).symm ▸ .refl .., fun h h' => absurd ⟨h, h'⟩ ok⟩
/-- The read of a share, by any caller. -/
theorem Sane.share (caller n) {tr st} : ∀ r ∈ (lawWith (lowHost U Z g N d a) (midCheck U Z j s caller (.share id n)) ((c, tr), st)).support,
    ∃ sh, r.1.2 = s.put id { p with shares := sh } ∧ r.2.1.1 = c ∧ Sane U Z j g N k t r.1.2 c ∧ Follows p { p with shares := sh } ∧
      (∀ i ∈ caller, p.tossed ≠ none → i ∈ p.joined → n < p.order.size → sh n ≠ none) := by
  intro r hr
  simp only [midCheck_eq, Joined.poolFor, Ask.pool, show s.pools id = some p from hp, Option.elim_some] at hr
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  rcases caller with _ | i
  · rw [mem_lawWith_pure.1 hy]; exact ⟨p.shares, rfl, rfl, (put_same hp).symm ▸ H, .refl p, nofun⟩
  by_cases ht : p.tossed = none
  · rw [serve_share_none ht] at hy
    rw [mem_lawWith_pure.1 hy]; exact ⟨p.shares, rfl, rfl, (put_same hp).symm ▸ H, .refl p, fun _ _ h => absurd ht h⟩
  obtain ⟨τ, e⟩ := Option.ne_none_iff_exists'.1 ht
  rw [serve_share e] at hy
  split_ifs at hy with ok
  · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    obtain ⟨h1, h2, h3, h4⟩ := H.shareCell hT hp ht ok.2 _ _ w hw
    exact ⟨_, rfl, h2, h3, h4, fun _ _ _ _ _ => h1.trans_ne (Option.some_ne_none _)⟩
  · rw [mem_lawWith_pure.1 hy]
    exact ⟨p.shares, rfl, rfl, (put_same hp).symm ▸ H, .refl p, fun _ e _ h h' => absurd ⟨Option.mem_some_iff.1 e ▸ h, h'⟩ ok⟩
end
/-- The calls that any party may make with no further condition. -/
def Reads : Ask Γ → Prop | .join .. | .enter .. | .prove .. => False | _ => True
/-- After a toss a false total fits a link. -/
def OffAfter (s : Sim Γ) : Ask Γ → Prop | .toss id .. => ∃ p ∈ s.pools id, Off p | _ => False
theorem not_off (h : p.tossed = none) : ¬ Off p := fun ⟨τ, e, _⟩ => by rw [h] at e; cases e
/-- A call of the check by the adversary, or a read by a hidden party. -/
theorem Sane.check (H : Sane U Z j g N k t s c) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') {caller} {x : Ask Γ} (hc : ∀ i ∈ caller, i ∈ U.1 ∨ Reads x) {tr st} :
    ∀ r ∈ (lawWith (lowHost U Z g N d a) (midCheck U Z j s caller x) ((c, tr), st)).support, OffAfter r.1.2 x ∨ Sane U Z j g N k t r.1.2 r.2.1.1 := by
  intro r hr
  rw [or_iff_not_imp_left]; intro off
  cases hp : Joined.poolFor s.pools x
  · simp only [midCheck_eq, hp, Option.elim_none] at hr; rw [mem_lawWith_pure.1 hr]; exact H
  rename_i p
  have H₁ := H.poolFor hT hp
  have h := H₁.pools _ p put_mem
  have hr₀ := hr
  simp only [midCheck_eq, hp, Option.elim_some] at hr
  obtain ⟨y, hy, e⟩ := mem_lawWith_map.1 hr
  have same {v} (hy : y ∈ (lawWith (lowHost U Z g N d a) (pure (v, p)) ((c, tr), st)).support) :
    Sane U Z j g N k t r.1.2 r.2.1.1 := by rw [← e, mem_lawWith_pure.1 hy]; exact H₁
  cases x with
  | spin id n => obtain ⟨_, -, -, -, h, -⟩ := H.spin hT hp caller n r hr₀; exact h
  | share id n => obtain ⟨_, -, h, h', -⟩ := H.share hT hp caller n r hr₀; rwa [h]
  | tag id => cases caller <;> exact same hy
  | check id x => cases caller <;> exact same hy
  | link id x => cases caller <;> exact same hy
  | join id S B =>
    rcases caller with _ | i
    · exact same hy
    have hi := (hc i rfl).resolve_right fun h => h
    rw [← e, mem_lawWith_pure.1 hy]
    split_ifs with ok
    · have ht : p.tossed = none := by_contra fun c => h.entries.2 c i (ok.1 ▸ ok.2.2.1) ok.2.2.2.2
      have := H₁.early hT put_mem (J := insert i p.joined) (E := p.entries) (T := p.tossed) (li := p.links) (insert_subset (ok.1 ▸ ok.2.2.1) h.size.2.2)
        (fun l hl => ⟨by simp [ne_of_mem_of_not_mem hi hl |>.symm], rfl⟩) (absurd ht) (fun _ => rfl) h.entries fun e => not_off e
      rwa [put_put] at this
    · exact H₁
  | enter id en =>
    rcases caller with _ | i
    · exact same hy
    have hi := (hc i rfl).resolve_right fun h => h
    rw [← e, mem_lawWith_pure.1 hy]
    dsimp only
    split_ifs with ok
    · have ht : p.tossed = none := by_contra fun c => h.entries.2 c i ok.1 ok.2
      have := H₁.early hT put_mem (J := p.joined) (E := update p.entries i (some en)) (T := p.tossed) (li := p.links) h.size.2.2
        (fun l hl => ⟨Iff.rfl, update_off (ne_of_mem_of_not_mem hi hl).symm⟩) (absurd ht) (fun _ => rfl)
        ⟨fun l hl => by_contra fun c => hl ((update_off fun (e : l = i) => c (e ▸ ok.1)).trans (by_contra fun e => c (h.entries.1 l e))), absurd ht⟩ fun e => not_off e
      rwa [put_put] at this
    · exact H₁
  | toss id due due' =>
    rcases caller with _ | i
    swap
    · exact same hy
    simp only [Pool.serve] at hy
    split_ifs at hy with ok
    · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
      subst e
      have := H₁.early hT put_mem (J := p.joined) (E := p.entries) (T := some ⟨w.1.1, w.1.2, due, due'⟩) (li := p.links) h.size.2.2 (fun l hl => ⟨Iff.rfl, rfl⟩)
        (absurd ok.1) (fun _ => rfl) ⟨h.entries.1, fun _ => ok.2⟩ fun _ o => off ⟨_, put_mem, o⟩
      rw [(mem_lawWith_sample.1 hw).2]
      rwa [put_put] at this
    · exact same hy
  | name id u =>
    rcases caller with _ | i
    swap
    · exact same hy
    rw [← e, mem_lawWith_pure.1 hy]
    dsimp only
    split_ifs with ok
    · have := H₁.early hT put_mem (J := p.joined) (E := p.entries) (T := p.tossed) (li := p.links.or (some u)) h.size.2.2 (fun l hl => ⟨Iff.rfl, rfl⟩)
        (fun _ => ⟨rfl, rfl, rfl⟩) (fun c => by cases e : p.links; exacts [absurd e c, rfl]) h.entries (absurd · ok)
      rwa [put_put] at this
    · exact H₁
  | prove id x ρ =>
    rcases caller with _ | i
    · exact same hy
    have hi := (hc i rfl).resolve_right fun h => h
    by_cases no : p.tossed = none ∨ ¬ (x.who = i ∧ i ∈ p.set ∧ x.n < p.order.size)
    · rw [serve_prove_no x ρ no] at hy; exact same hy
    obtain ⟨ht, ok⟩ := not_or.1 no
    obtain ⟨rfl, hm, hn⟩ := not_not.1 ok
    obtain ⟨τ, eτ⟩ := Option.ne_none_iff_exists'.1 ht
    rw [serve_prove eτ x ρ ⟨hm, hn⟩] at hy
    obtain ⟨⟨w, ⟨c₁, tr₁⟩, st₁⟩, hw, hy⟩ := mem_lawWith_seq.1 hy
    obtain ⟨E, hE, hy⟩ := mem_lawWith_seq.1 hy
    obtain ⟨h1, -, -, H₂, -⟩ := H.spinCell hT hp ht (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])) _ hw
    obtain ⟨h2, h3, H₃, -⟩ := H₂.shareCell hT put_mem ht hn _ _ E hE
    rw [← e, mem_lawWith_pure.1 hy]
    dsimp only
    rw [h3]
    rw [put_put] at H₃
    split_ifs with pr
    · obtain ⟨u, hu, en, hen, p1, p2⟩ := pr
      have := H₃.provedBy hT put_mem (r := ρ) hi ⟨τ, eτ, _, h1, h2.trans_ne (Option.some_ne_none _), u, hu, en, hen, by
        simpa only [Pool.part, show E.1.2 x.n = some E.1.1 from h2, show (p.entries x.who).bind (· x.n) = some en from hen, Option.elim_some] using p1, p2⟩
      rwa [put_put] at this
    · exact H₃

end Glaze.Game.Joined.Sess
