import Ml87.Glaze.Centred.Game.Proof.Sessions.StepsPool
import Ml87.Glaze.Centred.Game.Proof.Sessions.StepsOps
-- A copy of `Glaze.Centred.Game.Proof.Sessions.StepsCheck` at the constants of ML-DSA-87.
/-! # Sessions: calls of the check keep the simulator's state sane -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts} {k : Public}
  {d : Deal Γ.ρ} {a : Rho × Mat} {t : Top Γ} {s : Sim Γ} {c : Core U Z} {id : B32} {p : Pool Γ}

variable (U Z j) in
/-- The first read of a toss in the simulator. -/
def tossNow (s : Sim Γ) (id : B32) (p : Pool Γ) (n : ℕ) : OnLow U Z (Party Γ.ρ → Twist Γ.R) := do
  if h : #p.set = (Γ.row p.order.row).T' ∧ Γ.Δ.listed p.set p.order.row then low (.core id n (s.place id n) (.start ⟨p.set, p.order, h, j⟩))
  let ω ← low (.core id n (s.place id n) (.toss (named U p n)))
  ω.elim (sample (tossed Γ.ρ Γ.R)) pure
variable (U Z) in
/-- The first read of the shares of a coin in the simulator. -/
def dealNow (x : Ask Γ) (p : Pool Γ) : OnLow U Z (Party Γ.ρ → Score) := match x with
  | .share id n | .prove id n .. => low (.deal id n p.set p.order)
  | _ => sample (Common.unif _)
theorem midCheck_eq (caller) (x : Ask Γ) : midCheck U Z j s caller x = (poolFor s.pools x).elim (pure (x.refuse, s)) fun p =>
    (fun r => (r.1, s.put x.pool r.2)) <$> p.serve (sample (Common.unif _)) (tossNow U Z j s x.pool) (dealNow U Z x) caller x := rfl
theorem law_toss (h : #p.set = (Γ.row p.order.row).T' ∧ Γ.Δ.listed p.set p.order.row) {n} (hn : c.1.1 (s.place id n) = none ∧ s.place id n < N.a) (tr st) :
    lawWith (lowHost U Z g N d a) (tossNow U Z j s id p n) ((c, tr), st) =
      (tossed Γ.ρ Γ.R).map fun ω => (ω, (begun c (s.place id n) ⟨p.set, p.order, h, j⟩ (named U p n) ω, tr), st) := by
  simp only [tossNow, dif_pos h]
  rw [low, lawWith_call_seq]
  simp only [under, celled, coreBy, route_start hn.1, if_pos hn.2, map_pure, serve_pure, lawWith_pure, PMF.pure_map, PMF.pure_bind]
  rw [low, lawWith_call_seq]
  simp only [under, celled, coreBy]
  rw [route_some update_on, if_pos ⟨⟨rfl, rfl⟩, nofun⟩]
  simp only [actBy, bind_pure_comp, serve_map, serve_sample, lawWith_map, lawWith_sample, PMF.map_comp, PMF.bind_map, update_idem]
  rfl
theorem law_cell {Q ι β σ : Type} [DecidableEq ι] {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (T : ι → Option β) (n : ι) (f : Prog Q R β) (u : σ) :
    lawWith h (cell T n f) u = (T n).elim ((lawWith h f u).map fun r => ((r.1, update T n (some r.1)), r.2)) fun v => .pure ((v, T), u) := by
  unfold cell; cases T n
  · refine (lawWith_map ..).trans ?_; rw [Option.elim_none]; congr!
  · rfl
theorem deal_still (x : Ask Γ) (p : Pool Γ) {u : LowSt U Z} :
    ∀ r ∈ (lawWith (lowHost U Z g N d a) (dealNow U Z x p) u).support, r.2.1.1 = u.1.1 := by
  intro r hr
  cases x <;> simp only [dealNow, low, lawWith_call] at hr
  case share | prove => exact low_still (x := .deal ..) nofun r hr
  all_goals rw [(mem_lawWith_sample.1 hr).2]
section
variable (H : Sane U Z j g N k t s c) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.row t).T') (hp : p ∈ s.pools id)
include H hT hp
theorem Sane.twistCell {n} (ht : p.tag ≠ none) (hn : n < p.order.size) {tr st} :
    ∀ r ∈ (lawWith (lowHost U Z g N d a) (cell p.twists n (tossNow U Z j s id p n)) ((c, tr), st)).support,
      r.1.2 n = some r.1.1 ∧ r.2.1.2 = tr ∧ r.2.2 = st ∧ Sane U Z j g N k t (s.put id { p with twists := r.1.2 }) r.2.1.1 ∧
      Frame t s c t (s.put id { p with twists := r.1.2 }) r.2.1.1 := by
  intro r hr
  rw [law_cell] at hr
  cases e : p.twists n <;> simp only [e, Option.elim] at hr
  · rw [law_toss ((H.pools id p hp).team hT ht) (H.free hT hp ht hn e), PMF.map_comp] at hr
    obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨update_on, rfl, rfl, H.twisted hT hp ht hn e ω, H.frame_twisted hT hp ht hn e _ _ ω⟩
  · rw [(PMF.mem_support_pure_iff ..).1 hr]
    exact ⟨e, rfl, rfl, (put_same hp).symm ▸ H, (put_same hp).symm ▸ .refl ..⟩
theorem Sane.shareCell {n} (hn : n < p.order.size) (x q) {tr st} :
    ∀ r ∈ (lawWith (lowHost U Z g N d a) (cell p.shares n (dealNow U Z x q)) ((c, tr), st)).support,
      r.1.2 n = some r.1.1 ∧ r.2.1.1 = c ∧ Sane U Z j g N k t (s.put id { p with shares := r.1.2 }) c ∧
      Follows p { p with shares := r.1.2 } := by
  intro r hr
  rw [law_cell] at hr
  cases e : p.shares n <;> simp only [e, Option.elim] at hr
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨update_on, deal_still x q y hy, H.shared hT hp hn e _, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl,
      fun m hm => update_off fun (e' : m = n) => hm (e' ▸ e), fun _ h => h⟩
  · rw [(PMF.mem_support_pure_iff ..).1 hr]
    exact ⟨e, rfl, (put_same hp).symm ▸ H, .refl p⟩
/-- The read of a toss, by any caller. -/
theorem Sane.twist (caller n) {tr st} : ∀ r ∈ (lawWith (lowHost U Z g N d a) (midCheck U Z j s caller (.twist id n)) ((c, tr), st)).support,
    ∃ tw, r.1.2 = s.put id { p with twists := tw } ∧ r.2.1.2 = tr ∧ r.2.2 = st ∧ Sane U Z j g N k t r.1.2 r.2.1.1 ∧
      Frame t s c t r.1.2 r.2.1.1 ∧ (p.tag ≠ none → n < p.order.size → tw n ≠ none ∧ r.1.1 = tw n) := by
  intro r hr
  simp only [midCheck_eq, Game.poolFor, Ask.pool, show s.pools id = some p from hp, Option.elim_some] at hr
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  have e : p.serve (sample (Common.unif _)) (tossNow U Z j s id) (dealNow U Z (.twist id n)) caller (.twist id n) =
    if p.tag ≠ none ∧ n < p.order.size then (fun r => (some r.1, { p with twists := r.2 })) <$> cell p.twists n (tossNow U Z j s id p n)
    else pure (none, p) := by cases caller <;> rfl
  rw [e] at hy
  split_ifs at hy with ok
  · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    obtain ⟨h1, h2, h3, h4, h5⟩ := H.twistCell hT hp ok.1 ok.2 w hw
    exact ⟨_, rfl, h2, h3, h4, h5, fun _ _ => ⟨h1.trans_ne (Option.some_ne_none _), h1.symm⟩⟩
  · rw [mem_lawWith_pure.1 hy]
    exact ⟨p.twists, rfl, rfl, rfl, (put_same hp).symm ▸ H, (put_same hp).symm ▸ .refl .., fun h h' => absurd ⟨h, h'⟩ ok⟩
/-- The read of a share, by any caller. -/
theorem Sane.share (caller n) {tr st} : ∀ r ∈ (lawWith (lowHost U Z g N d a) (midCheck U Z j s caller (.share id n)) ((c, tr), st)).support,
    ∃ sh, r.1.2 = s.put id { p with shares := sh } ∧ r.2.1.1 = c ∧ Sane U Z j g N k t r.1.2 c ∧ Follows p { p with shares := sh } ∧
      (∀ i ∈ caller, i ∈ p.joined → n < p.order.size → sh n ≠ none) := by
  intro r hr
  simp only [midCheck_eq, Game.poolFor, Ask.pool, show s.pools id = some p from hp, Option.elim_some] at hr
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  rcases caller with _ | i
  · rw [mem_lawWith_pure.1 hy]; exact ⟨p.shares, rfl, rfl, (put_same hp).symm ▸ H, .refl p, nofun⟩
  simp only [Pool.serve] at hy
  split_ifs at hy with ok
  · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    obtain ⟨h1, h2, h3, h4⟩ := H.shareCell hT hp ok.2 _ _ w hw
    exact ⟨_, rfl, h2, h3, h4, fun _ _ _ _ => h1.trans_ne (Option.some_ne_none _)⟩
  · rw [mem_lawWith_pure.1 hy]
    exact ⟨p.shares, rfl, rfl, (put_same hp).symm ▸ H, .refl p, fun _ e h h' => absurd ⟨Option.mem_some_iff.1 e ▸ h, h'⟩ ok⟩
end
/-- The calls that any party may make with no further condition. -/
def Reads : Ask Γ → Prop | .join .. | .enter .. | .prove .. => False | _ => True
/-- A call of the check by the adversary, or a read by a hidden party. -/
theorem Sane.check (H : Sane U Z j g N k t s c) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.row t).T') {caller} {x : Ask Γ} (hc : ∀ i ∈ caller, i ∈ U.1 ∨ Reads x) {tr st} :
    ∀ r ∈ (lawWith (lowHost U Z g N d a) (midCheck U Z j s caller x) ((c, tr), st)).support, Sane U Z j g N k t r.1.2 r.2.1.1 := by
  intro r hr
  cases hp : Game.poolFor s.pools x
  · simp only [midCheck_eq, hp, Option.elim_none] at hr; rw [mem_lawWith_pure.1 hr]; exact H
  rename_i p
  have H₁ := H.poolFor hT hp
  have h := H₁.pools _ p put_mem
  have hr₀ := hr
  simp only [midCheck_eq, hp, Option.elim_some] at hr
  obtain ⟨y, hy, e⟩ := mem_lawWith_map.1 hr
  have same (hy : y ∈ (lawWith (lowHost U Z g N d a) (pure (x.refuse, p)) ((c, tr), st)).support) :
    Sane U Z j g N k t r.1.2 r.2.1.1 := by rw [← e, mem_lawWith_pure.1 hy]; exact H₁
  cases x with
  | twist id n => obtain ⟨_, -, -, -, h, -⟩ := H.twist hT hp caller n r hr₀; exact h
  | share id n => obtain ⟨_, -, h, h', -⟩ := H.share hT hp caller n r hr₀; rwa [h]
  | tag id => cases caller <;> (rw [← e, mem_lawWith_pure.1 hy]; exact H₁)
  | check id x => cases caller <;> (rw [← e, mem_lawWith_pure.1 hy]; exact H₁)
  | join id S B =>
    rcases caller with _ | i
    · exact same hy
    have hi := (hc i rfl).resolve_right fun h => h
    rw [← e, mem_lawWith_pure.1 hy]
    split_ifs with ok
    · have := H₁.early hT put_mem (J := insert i p.joined) (E := p.entries) (T := p.tag) (insert_subset (ok.1 ▸ ok.2.2.1) h.size.2.2)
        (fun l hl => ⟨by simp [ne_of_mem_of_not_mem hi hl |>.symm], rfl⟩) (fun _ => ⟨rfl, rfl⟩)
        ⟨fun l hl => mem_insert_of_mem (h.entries.1 l hl), h.entries.2⟩
      rwa [put_put] at this
    · exact H₁
  | enter id en =>
    rcases caller with _ | i
    · exact same hy
    have hi := (hc i rfl).resolve_right fun h => h
    rw [← e, mem_lawWith_pure.1 hy]
    dsimp only
    split_ifs with ok
    · have ht : p.tag = none := by_contra fun c => h.entries.2 c i (h.size.2.2 ok.1) ok.2
      have := H₁.early hT put_mem (J := p.joined) (E := update p.entries i (some en)) (T := p.tag) h.size.2.2
        (fun l hl => ⟨Iff.rfl, update_off (ne_of_mem_of_not_mem hi hl).symm⟩) (fun c => absurd ht c)
        ⟨fun l hl => by_contra fun c => hl ((update_off fun (e : l = i) => c (e ▸ ok.1)).trans (by_contra fun e => c (h.entries.1 l e))),
          fun c => absurd ht c⟩
      rwa [put_put] at this
    · exact H₁
  | toss id =>
    rcases caller with _ | i
    swap
    · exact same hy
    simp only [Pool.serve] at hy
    split_ifs at hy with ok
    · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
      have := H₁.early hT put_mem (J := p.joined) (E := p.entries) (T := some w.1) h.size.2.2 (fun l hl => ⟨Iff.rfl, rfl⟩)
        (fun c => absurd ok.1 c) ⟨h.entries.1, fun _ => ok.2⟩
      rw [← e, (mem_lawWith_sample.1 hw).2]
      rwa [put_put] at this
    · exact same hy
  | prove id n ct ch o ρ =>
    rcases caller with _ | i
    · exact same hy
    have hi := (hc i rfl).resolve_right fun h => h
    simp only [Pool.serve] at hy
    split_ifs at hy with ok
    swap
    · exact same hy
    obtain ⟨⟨w, ⟨c₁, tr₁⟩, st₁⟩, hw, hy⟩ := mem_lawWith_seq.1 hy
    obtain ⟨E, hE, hy⟩ := mem_lawWith_seq.1 hy
    obtain ⟨h1, -, -, H₂, -⟩ := H.twistCell hT hp ok.1 ok.2.2 _ hw
    obtain ⟨h2, h3, H₃, -⟩ := H₂.shareCell hT put_mem ok.2.2 _ _ E hE
    rw [← e, mem_lawWith_pure.1 hy]
    dsimp only
    rw [h3]
    rw [put_put] at H₃
    split_ifs with pr
    · have := H₃.provedBy hT put_mem hi ⟨_, h1, _, h2, pr⟩ (ct := ct)
      rwa [put_put] at this
    · exact H₃

end Glaze.Game.Sess
