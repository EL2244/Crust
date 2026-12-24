import Seed.Proof.SessionPath
/-! # The machine's steps, from what the member reads of its posts -/
noncomputable section
namespace Seed.Witness.Session
open Classical Finset Seed.Session
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {τ : Types} {q : Plan p τ} {e : Env p τ} {m : Member p τ}
  {x : Inbox p τ}

theorem body_of {j : F} {b : Body p τ} (h : (x j).map (·.1) = some b) : ∃ a c, x j = some (b, a, c) := by
  obtain ⟨⟨b', a, c⟩, e1, e2⟩ := Option.map_eq_some_iff.1 h
  exact ⟨a, c, e2 ▸ e1⟩

theorem deal_form {J : Joins (F := F) τ} (hx : ∀ j, (x j).map (·.1) = (J j).map fun y => .join y.1 y.2)
    (hJ : ∀ j, (J j).isSome → j ∈ p.committee e.s) (hme : J e.me = some ((q.kem.keygen e.seed).1, e.vk))
    (hT : p.T e.s ≤ #(dom (p := p) e.s J)) :
    let m' := { m with last := some .deal, joins := J }
    deal q e m x = some (m', .run (q.run e.s J), .deal (dealing q e m'), parts q e m', fun _ => none) := by
  obtain ⟨J', h, rfl⟩ : ∃ J', deal q e m x = (let m : Member p τ := { m with last := some .deal, joins := J' }
      if p.T e.s ≤ #(members e m) ∧ m.joins e.me = some ((q.kem.keygen e.seed).1, e.vk) then
        some (m, .run (runOf q e m), .deal (dealing q e m), parts q e m, fun _ => none) else none) ∧ J' = J := by
    refine ⟨_, rfl, funext fun j => ?_⟩
    have h1 := hx j
    have h2 := hJ j
    rcases hj : J j with _ | y <;> rw [hj] at h1 h2
    · rw [Option.map_eq_none_iff.1 h1]
    · obtain ⟨a, c, e1⟩ := body_of h1
      rw [e1]
      exact if_pos (h2 rfl)
  exact h.trans (if_pos ⟨hT, hme⟩)

theorem receive_own {d a c} (hx : x e.me = some (.deal d, a, c)) (hi : e.me ∈ members e m) :
    receive q e m x e.me = some ((d, some (sharing q e m e.me).1), some true) := by
  simp [receive, hx, hi]
theorem receive_other {i d y c r} (hx : x i = some (.deal d, some y, c)) (hi : i ∈ members e m) (hne : i ≠ e.me)
    (hy : q.part (some y) = d.1 e.me)
    (hr : checked q e m i e.me d (q.kem.decaps (q.kem.keygen e.seed).2 y.1) y.2 = some r) :
    receive q e m x i = some ((d, some r), some true) := by
  simp [receive, hx, hi, hne, hy, hr, Option.filter]
theorem receive_none {i} (hx : x i = none) : receive q e m x i = none := by simp [receive, hx]

theorem answer_form {t : F → ℕ × Finset F} (ht : ∀ i, t i = ((m.held i).map fun d =>
      (#(said q e m x i d.1 true), (said q e m x i d.1 false).erase i)).getD (0, ∅)) (h0 : ∀ i, (t i).2 = ∅) :
    answer q e m x = settle q e { m with tally := t } := by
  obtain ⟨t', h, rfl⟩ : ∃ t', (answer q e m x = let m : Member p τ := { m with tally := t' }
      if ∀ i, (m.tally i).2 = ∅ then settle q e m else
        plain { m with last := some .answer } (.run (runOf q e m)) (.answer fun j =>
          if j ∈ (m.tally e.me).2 ∧ #(m.tally e.me).2 ≤ p.f e.s then
            (parts q e m j).map fun y => (e.dealCoins (runOf q e m) j, y.2) else none)) ∧ t' = t := by
    refine ⟨_, rfl, funext fun i => ?_⟩
    rw [ht]
    cases m.held i <;> rfl
  exact h.trans (if_pos h0)
theorem settle_form {c : F → Option (Dealing (F := F) τ)}
    (hc : ∀ i, c i = if p.T e.s ≤ (m.tally i).1 ∧ (m.tally i).2 = ∅ then (m.held i).map (·.1) else none)
    (hT : p.T e.s ≤ #(dealers e { m with counted := c })) :
    let m' := { m with counted := c }
    settle q e m = if missing e m' = ∅ then plain { m' with last := some .echo } (.echoed (echoCtx q e m')) .echo
      else plain { m' with last := some .file } (.counted (countedCtx q e m')) (.file (fileOf q e m')) := by
  have : (fun i => ((m.held i).map (·.1)).filter fun _ => p.T e.s ≤ (m.tally i).1 ∧ (m.tally i).2 = ∅) = c := by
    funext i
    rw [hc]
    cases m.held i <;> split_ifs with h <;> simp [Option.filter, h]
  subst this
  exact if_neg (not_lt.2 hT)

theorem echo_form {y : F → File p τ} {B : Finset F} (hB : B ⊆ members e m) (hT : 2 * p.f e.s + 1 ≤ #B)
    (hy : ∀ h, dom (p := p) e.s (y h) = missing e m)
    (hx : ∀ b, (x b).map (·.1) = if b ∈ B then some (.file (y b)) else none) :
    let m' := { m with last := some .echo, files := fun h => if h ∈ q.low (2 * p.f e.s + 1) B then
      (if h ∈ B then some (y h) else none) else none }
    echo q e m x = plain m' (.echoed (echoCtx q e m')) .echo := by
  obtain ⟨v, h, rfl⟩ : ∃ v : F → Option (File p τ), (echo q e m x =
      let listed := q.low (2 * p.f e.s + 1) (dom (p := p) e.s v)
      let m := { m with last := some .echo, files := fun h => if h ∈ listed then v h else none }
      if #(dom (p := p) e.s v) < 2 * p.f e.s + 1 then none else plain m (.echoed (echoCtx q e m)) .echo) ∧
      v = fun h => if h ∈ B then some (y h) else none := by
    refine ⟨_, rfl, funext fun b => ?_⟩
    have hb := hx b
    split_ifs at hb ⊢ with hb'
    · obtain ⟨a, c, e1⟩ := body_of hb
      rw [e1]
      exact if_pos ⟨hB hb', hy b⟩
    · rw [Option.map_eq_none_iff.1 hb]
  have hd : dom (p := p) e.s (fun b => if b ∈ B then some (y b) else none) = B := by
    ext b
    rw [mem_dom]
    exact ⟨fun a => by by_contra c; simp [c] at a, fun a => ⟨(mem_dom.1 (hB a)).1, by simp [a]⟩⟩
  simp only [h, hd]
  exact if_neg (not_lt.2 hT)

theorem coin_form {B : Finset F} (hB : B ⊆ members e m) (hT : p.T e.s ≤ #B)
    (hx : ∀ b ∈ B, (x b).map (·.1) = some .echo) :
    coin q e m x = plain { m with last := some .coin, passed := true } (.echoed (echoCtx q e m))
      (.coin (if Whole e m then some (∑ i ∈ dealers e m, ((Session.share m i).getD 0).2) else none)) := by
  refine if_neg (not_lt.2 (hT.trans (card_le_card fun b hb => mem_filter.2 ⟨hB hb, ?_⟩)))
  obtain ⟨a, c, e1⟩ := body_of (hx b hb)
  exact ⟨_, e1⟩

variable {B : Finset F}
theorem spread_form {y : F → p.Coin} (hx : ∀ b, (x b).map (·.1) = if b ∈ B then some (.coin (some (y b))) else none)
    {W} (hW : q.decCoin e.s (fun b => if b ∈ B then some (y b) else none) = some W) (hw : Whole e m) :
    spread q e m x = some ({ m with last := some .spread, coin := some (W 0) }, .echoed (echoCtx q e m),
      .spread (some (fun j => q.slice (slices q e m (W 0) j), shownOf q e m (W 0))), fun _ => none,
      slices q e m (W 0)) := by
  unfold spread
  rw [show q.decCoin e.s _ = some W from (congrArg _ (funext fun b => ?_)).trans hW]
  · simp [hw]
  · have hb := hx b
    split_ifs at hb ⊢ with hb'
    · obtain ⟨a, c, e1⟩ := body_of hb
      rw [e1]
    · rw [Option.map_eq_none_iff.1 hb]
theorem gather_form {d : F → F → τ.SliceD} {y : F → Shown p} {c : F → Slice (F := F) τ}
    (hx : ∀ b, x b = if b ∈ B then some (.spread (some (d b, y b)), none, some (c b)) else none)
    (hd : ∀ b, q.slice (some (c b)) = d b e.me) {W W'}
    (hW : (if missing e m = ∅ then some 0 else
      q.decShown e.s (missing e m) fun b => if b ∈ B then some (y b) else none) = some W)
    (hW' : q.decCol e.s (dealers e m) (fun b => if b ∈ B then some (c b) else none) = some W') :
    gather q e m x = plain { m with last := some .gather, shown := W } (.echoed (echoCtx q e m))
      (.gather (some (W' 0))) := by
  unfold gather
  rw [show q.decCol e.s (dealers e m) _ = some W' from (congrArg _ (funext fun b => ?_)).trans hW',
    show (if missing e m = ∅ then some 0 else q.decShown e.s (missing e m) _) = some W from
      (congrArg (fun y => if missing e m = ∅ then some 0 else q.decShown e.s (missing e m) y)
        (funext fun b => ?_)).trans hW]
  · rfl
  · rw [hx]; split_ifs <;> rfl
  · rw [hx]; split_ifs <;> simp [Option.filter, hd]
theorem show_form {y : F → Slice (F := F) τ}
    (hx : ∀ b, (x b).map (·.1) = if b ∈ B then some (.gather (some (y b))) else none) {W g}
    (hW : q.decCol e.s (dealers e m) (fun b => if b ∈ B then some (y b) else none) = some W) (hg : m.coin = some g) :
    let t := tableOf q e m g (q.unflat e.s (dealers e m) fun l => W (-((l.val : F) + 1)))
    «show» q e m x = plain { m with last := some .show, table := some t } (.sid e.s) (.show (q.root t)) := by
  unfold «show»
  rw [show q.decCol e.s (dealers e m) _ = some W from (congrArg _ (funext fun b => ?_)).trans hW, hg]
  · rfl
  · have hb := hx b
    split_ifs at hb ⊢ with hb'
    · obtain ⟨a, c, e1⟩ := body_of hb
      rw [e1]
    · rw [Option.map_eq_none_iff.1 hb]
end Seed.Witness.Session
