import LargeTables.Proof.Engine.Shift.Table
import LargeTables.Proof.Engine.Shift.Stage

/-! Messages, tests and true replies under a shift of the table. -/
noncomputable section
namespace LargeTables.Engine
open Finset Function Classical Common SeedEngine Setting Program
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {η : ℝ} {z : Pub G} {τ : Log G} {rid : G.Dg} {Pr : G.Program}
variable {a b : Bool} {t s : G.Table} {B : G.H → G.Drafts} {e : G.H → Givens G} {δ : G.H → G.Priv} {l₁ : G.H}
variable (h : Shifted C C' X η z τ rid Pr a b t s B e δ l₁)
include h
theorem Shifted.late {j p} (hp : z.past rid j = some p) {k : ℕ} (hk : Pr.depth ≤ k) :
    ((p.upto k).as C' a j).points ((z.last rid Pr).table C C' t) j = (z.last rid Pr).points C C' a t j ∧
    Pr.Same (((p.upto k).as C' b j).points ((z.last rid Pr).table C C' (t + s)) j)
      ((z.last rid Pr).points C C' a t j + Pr.moved (full C C' z rid Pr ((z.last rid Pr).points C C' a t) B e j) (e j)) := by
  have e₁ := h.prog_eq hp
  have a₁ : ((p.upto k).as C' a j).points ((z.last rid Pr).table C C' t) j = (z.last rid Pr).points C C' a t j := by
    rw [last_point hp, Tests.upto_points p (e₁ ▸ h.good) (e₁ ▸ hk)]
  exact ⟨a₁, a₁ ▸ h.points hp k⟩
theorem Shifted.macs : ((z.last rid Pr).table C C' (t + s)).mac = ((z.last rid Pr).table C C' t).mac ∧
    ((z.last rid Pr).table C C' (t + s)).list = ((z.last rid Pr).table C C' t).list := by
  simp only [h.table, Table.add_mac, Table.add_list, h.meets.mac.1, h.meets.mac.2, add_zero, and_self]
theorem Shifted.listed_form {j p} (hp : z.past rid j = some p) (hk : p.L.levels + 1 ≤ p.L.taken) :
    ((p.upto (p.L.levels + 1)).as C' b j).listed ((z.last rid Pr).table C C' (t + s)) j false =
      ((p.upto (p.L.levels + 1)).as C' a j).listed ((z.last rid Pr).table C C' t) j false := by
  have e₁ := h.prog_eq hp
  obtain ⟨a₁, a₂⟩ := h.late hp (k := p.L.levels + 1) (by unfold Live.levels; rw [e₁]; omega)
  have c : (p.upto (p.L.levels + 1)).L.formCoins = (z.view rid (Pr.depth + 1 + Pr.height + 1)).2 := by
    rw [← e₁]; exact (if_pos (Nat.lt_succ_self _)).trans (view_coins h.facts h.kept hp hk).symm
  have e₂ : (p.upto (p.L.levels + 1)).L.prog = Pr := e₁
  simp only [Live.listed, as_prog, as_coins, e₂, c, a₁, a₂.formPoint, formPoint_add, formPoint_full h.base, add_zero, Bool.false_eq_true, if_false]
theorem Shifted.listed_last {j p} (hp : z.past rid j = some p) {k : ℕ} (hk : p.L.levels + 3 ≤ k) (hl : ∀ ρ u, (B j).1 ρ (.last u) = 0) :
    ((p.upto k).as C' b j).listed ((z.last rid Pr).table C C' (t + s)) j true = ((p.upto k).as C' a j).listed ((z.last rid Pr).table C C' t) j true := by
  have e₁ := h.prog_eq hp
  obtain ⟨a₁, a₂⟩ := h.late hp (k := k) (by unfold Live.levels at hk; rw [e₁] at hk; omega)
  have e₂ : (p.upto k).L.prog = Pr := e₁
  have zero : Pr.lastPoint (Pr.moved (full C C' z rid Pr ((z.last rid Pr).points C C' a t) B e j) (e j)) = 0 := by
    funext ρ
    have one (u) : Pr.moved (full C C' z rid Pr ((z.last rid Pr).points C C' a t) B e j) (e j) ρ (.last u) = 0 := hl ρ u
    simp only [lastPoint, one, Kind.glue_zero, ite_self, Pi.zero_apply]
  simp only [Live.listed, as_prog, e₂, a₁, if_true, lastPoint_congr h.good a₂.checked, lastPoint_add, zero, add_zero]
/-- The messages of Blind, with the pads of the shift. -/
theorem Shifted.blinds {j p} (hp : z.past rid j = some p) (hk : p.L.levels + 2 ≤ p.L.taken) : ∃ m : G.Ver,
    ((p.upto (p.L.levels + 2)).as C' a j).message ((z.last rid Pr).table C C' t) j = .blind m ∧
    ((p.upto (p.L.levels + 2)).as C' b j).message ((z.last rid Pr).table C C' (t + s)) j = .blind fun ρ => if ρ ∈ Pr.rings then m ρ +
      (blindGap z rid Pr ((z.last rid Pr).points C C' a t) e (full C C' z rid Pr ((z.last rid Pr).points C C' a t) B e) j ρ +
        padded j (s.blind (p.digest (Pr.height + 2))) ρ) else m ρ := by
  have e₁ := h.prog_eq hp
  obtain ⟨a₁, a₂⟩ := h.late hp (k := p.L.levels + 2) (by unfold Live.levels; rw [e₁]; omega)
  have e₂ : (p.upto (p.L.levels + 2)).L.prog = Pr := e₁
  have n : pubs p.L.prog (p.L.levels + 2) = Pr.height + 2 := by rw [← e₁]; exact Tests.pubs_two _
  have now : (p.upto (p.L.levels + 2)).L.now = p.digest (Pr.height + 2) := congrArg p.digest n
  have seen : (p.upto (p.L.levels + 2)).L.seen = p.L.seen.take (Pr.height + 2) := congrArg (p.L.seen.take ·) n
  have op : (p.upto (p.L.levels + 2)).L.opened = p.L.opened := opened_view rfl (by rw [seen, e₂, List.take_take, min_self])
  refine ⟨_, message_blind _ _ (by rw [as_taken, as_levels]; rfl), ?_⟩
  rw [message_blind _ _ (by rw [as_taken, as_levels]; rfl)]
  congr 1; funext ρ
  simp only [as_prog, as_seen, as_opened, as_now, e₂, now, seen, op, a₁]
  split_ifs with c
  · rw [blindTerm_congr h.good a₂.checked c, blindTerm_take c _ _ _ (by omega), blindTerm_take c _ _ _ (by omega), h.table]
    simp only [Table.add_blind, Pi.add_apply, padded_add, blindGap, if_pos c, seenAt_eq hp, openedAt_eq hp, padded_eval]
    abel
  · rfl
theorem Shifted.blind_pad {j p} (hp : z.past rid j = some p) (hk : p.L.levels + 2 ≤ p.L.taken) : s.blind (p.digest (Pr.height + 2)) =
    solve C (spare C z rid (p.L.levels + 2) (Pr.height + 2) (p.digest (Pr.height + 2)) l₁) fun l => if z.Sent rid (p.L.levels + 2) (Pr.height + 2)
      (p.digest (Pr.height + 2)) l then blindGap z rid Pr ((z.last rid Pr).points C C' a t) e (full C C' z rid Pr ((z.last rid Pr).points C C' a t) B e) l else 0 := by
  have e₁ := h.prog_eq hp
  have le := trail_le h.facts hp hk
  rw [show pubs p.L.prog (p.L.levels + 2) = Pr.height + 2 by rw [← e₁]; exact Tests.pubs_two _] at le
  rw [(h.meets.late j p hp _ le).2, show p.L.levels = Pr.depth + 1 + Pr.height by rw [← e₁]; rfl]; rfl
theorem Shifted.message_level {j p} (hp : z.past rid j = some p) {i : ℕ} (hi : i < Pr.height) (hk : Pr.depth + 1 + i ≤ p.L.taken) :
    ((p.upto (Pr.depth + 1 + i)).as C' b j).message ((z.last rid Pr).table C C' (t + s)) j =
      ((p.upto (Pr.depth + 1 + i)).as C' a j).message ((z.last rid Pr).table C C' t) j := by
  have e₁ := h.prog_eq hp
  obtain ⟨a₁, a₂⟩ := h.late hp (k := Pr.depth + 1 + i) (by omega)
  have e₂ : (p.upto (Pr.depth + 1 + i)).L.prog = Pr := e₁
  have n : pubs p.L.prog (Pr.depth + 1 + i) = i + 1 := by rw [e₁]; exact pubs_level _ hi.le
  have now : (p.upto (Pr.depth + 1 + i)).L.now = p.digest (i + 1) := congrArg p.digest n
  have seen : (p.upto (Pr.depth + 1 + i)).L.seen = p.L.seen.take (i + 1) := congrArg (p.L.seen.take ·) n
  rw [Engine.message_level (i := i) _ _ (by rw [as_taken, as_prog, e₂]; rfl) (by rw [as_prog, e₂]; exact hi),
    Engine.message_level (i := i) _ _ (by rw [as_taken, as_prog, e₂]; rfl) (by rw [as_prog, e₂]; exact hi)]
  congr 1; funext ρ m
  split_ifs with top
  swap; · rfl
  have pad : padded j (s.level (p.digest (i + 1)) · ⟨i, top⟩) = -levelGap Pr ((z.last rid Pr).points C C' a t) e
      (full C C' z rid Pr ((z.last rid Pr).points C C' a t) B e) (z.seenAt rid j) i j := by
    rw [(h.meets.late j p hp _ (n ▸ trail_le h.facts hp hk)).1]
    refine padded_spare (fun l => levelGap Pr _ e _ (z.seenAt rid l) i l) (past_honest h.facts hp) h.honest ⟨p, hp, hk, rfl⟩ fun all => .inr ?_
    funext ρ m
    rw [Finset.sum_apply, Finset.sum_apply]
    refine Eq.trans (sum_congr rfl fun l hl => ?_) (levelGap_sum h.given.ok h.given.sub h.given.card h.good h.base ⟨_, all⟩ ρ m)
    obtain ⟨q, hq, le, -⟩ := all l (mem_compl.1 hl)
    obtain ⟨l', q', hq', -, v⟩ := view_spec hq le
    have same := (full_view h.facts ⟨_, all⟩ hq hq' (by rw [h.prog_eq hq, pubs_level _ hi.le])).2.2.2
    simp only [levelGap, seenAt_eq hq, v, levelTerm_view l _ same]
  have pad' := congrFun (congrFun pad ρ) m
  rw [← padded_eval, ← padded_eval] at pad'
  simp only [as_prog, as_seen, as_now, e₂, now, seen, a₁, levelTerm_congr h.good a₂.checked, levelTerm_take _ _ _ i.lt_succ_self]
  simp only [h.table,
    Table.add_level, Pi.add_apply, padded_add, pad', Pi.neg_apply, levelGap, seenAt_eq hp]
  simp only [levelTerm]
  split_ifs
  · simp only [Option.map_some, Option.getD_some]; exact (fun x y w => by abel : ∀ x y w : G.Λ ρ, x + (w + -(x - y)) = y + w) _ _ _
  · rfl
/-- **Messages stay,** but for the one that completes Blind, and under a condition at Open and at the last list. -/
theorem Shifted.message {j p} (hp : z.past rid j = some p) {k : ℕ} (hk : k ≤ p.L.taken)
    (ho : k = p.L.levels + 1 → ∀ ρ ∈ Pr.rings, let y := (z.last rid Pr).points C C' a t j
      (Pr.final ρ (y + Pr.moved (B j) (e j)) p.L.seen).Y 0 = (Pr.final ρ y p.L.seen).Y 0)
    (hb : k = p.L.levels + 2 → ¬ (z.Full C rid k (Pr.height + 2) ∧ j = l₁)) (hl : p.L.levels + 3 ≤ k → ∀ ρ u, (B j).1 ρ (.last u) = 0) :
    ((p.upto k).as C' b j).message ((z.last rid Pr).table C C' (t + s)) j = ((p.upto k).as C' a j).message ((z.last rid Pr).table C C' t) j := by
  have e₁ := h.prog_eq hp
  have e₂ : (p.upto k).L.prog = Pr := e₁
  obtain ⟨-, -, -, -, -, r⟩ := Tests.past_ok h.facts hp
  have e₃ : (p.upto k).L.rid = rid := r
  have lv : p.L.levels = Pr.depth + 1 + Pr.height := by rw [← e₁]; rfl
  have tk (c) : ((p.upto k).as C' c j).taken = k := as_taken ..
  have pr (c) : ((p.upto k).as C' c j).prog = Pr := (as_prog ..).trans e₂
  have lv' (c) : ((p.upto k).as C' c j).levels = p.L.levels := as_levels ..
  have hj := past_honest h.facts hp
  have two := h.good.depth
  by_cases c₀ : k = 0
  · rw [message_deal _ _ ((tk b).trans c₀), message_deal _ _ ((tk a).trans c₀)]
    simp only [h.macs.1, as_prog, as_rid, e₂, e₃, h.input hp k, map_add, (h.deal j).1, add_zero]
  by_cases c₁ : k + 1 ≤ Pr.depth
  · rw [message_places _ _ (by rwa [tk]) (by rwa [tk, pr]), message_places _ _ (by rwa [tk]) (by rwa [tk, pr])]
    have o₁ : On (Pr.Stands (k + 1 - 1)) (((p.upto k).as C' a j).points ((z.last rid Pr).table C C' t) j) ((z.last rid Pr).points C C' a t j) := by
      rw [last_point hp]; exact e₁ ▸ upto_stands p a j (e₁ ▸ h.good) k (by omega) _
    have o₂ : On (Pr.Stands (k + 1 - 1)) (((p.upto k).as C' b j).points ((z.last rid Pr).table C C' (t + s)) j)
        ((z.last rid Pr).points C C' a t j + Pr.moved (full C C' z rid Pr ((z.last rid Pr).points C C' a t) B e j) (e j)) :=
      fun ρ x u => ((h.points hp k).stands _ ρ x u).trans (congrArg (· + _) (o₁ ρ x u))
    have ag := (h.deal j).2.add_left (((p.upto k).as C' a j).drafts ((z.last rid Pr).table C C' t) j)
    have pad : padded j (s.pad rid) = -valueGap Pr ((z.last rid Pr).points C C' a t) e (full C C' z rid Pr ((z.last rid Pr).points C C' a t) B e) j := by
      rw [h.meets.pad]; simp only [shiftOf, Pi.single_eq_same]
      exact padded_solve_all h.honest hj (by simp only [valueGap_full h.base]; exact h.base.valued)
    simp only [tk, pr, as_rid, e₃, h.macs.1, h.drafts hp k]
    rw [veiled_congr h.good o₂ ag, lifted_congr h.good o₂ ag, valued_congr h.good o₂ ag, veiled_congr h.good o₁ (Agree.refl _),
      lifted_congr h.good o₁ (Agree.refl _), valued_congr h.good o₁ (Agree.refl _)]
    congr 1
    · refine veiled_shift ?_
      rw [moved_full h.base.clean', ← add_assoc, (late_latePart _).veiled]; exact h.base.veiled j hj _
    · funext ρ v
      have pad' := congrFun (congrFun pad ρ) v
      rw [← padded_eval, ← padded_eval] at pad'
      rw [valued_shift, h.table]
      simp only [Table.add_pad, Pi.add_apply, padded_add, pad', Pi.neg_apply, Option.map_map]
      congr 2; funext x; simp only [comp]; abel
    · refine lifted_shift ?_
      rw [moved_full h.base.clean', ← add_assoc, (late_latePart _).lifted]; exact h.base.lifted j hj _
  by_cases c₂ : k = Pr.depth
  · rw [message_note _ _ (by rwa [tk]) (by rwa [tk, pr]), message_note _ _ (by rwa [tk]) (by rwa [tk, pr]), as_note, as_note]
  by_cases c₃ : k < p.L.levels
  · obtain ⟨i, rfl⟩ : ∃ i, k = Pr.depth + 1 + i := ⟨k - Pr.depth - 1, by omega⟩
    exact h.message_level hp (by omega) hk
  by_cases c₄ : k = p.L.levels
  · rw [message_echo _ _ (by rwa [tk, lv']), message_echo _ _ (by rwa [tk, lv']), as_now, as_now, h.macs.1]
  by_cases c₅ : k = p.L.levels + 1
  · rw [Tests.message_form (by rwa [tk, lv']), Tests.message_form (by rwa [tk, lv'])]
    have l := h.listed_form hp (c₅ ▸ hk)
    rw [← c₅] at l
    obtain ⟨a₁, a₂⟩ := h.late hp (k := k) (by omega)
    rw [l, as_now, as_now, h.macs.2, pr, pr, as_seen, as_seen, a₁]
    congr 1
    have seen : (p.upto k).L.seen = p.L.seen.take (Pr.height + 1) :=
      congrArg (p.L.seen.take ·) (show pubs p.L.prog k = _ by rw [c₅, lv, e₁]; exact Tests.pubs_one _)
    rw [openTerm_congr h.good a₂.checked _ (d' := ((p.upto k).as C' a j).drafts ((z.last rid Pr).table C C' t) j) fun ρ hρ u => by
      rw [h.drafts hp k]
      show _ + (Pr.draft rid j (s.deal rid, δ j)).2.1 ρ (.opened u) = _
      rw [((h.deal j).2 ρ).2.1 (.opened u) hρ, full_snd, (h.base.clean j ρ).2.2, add_zero]]
    funext ρ; simp only [openTerm]; split_ifs with hρ
    · have lt := (Tests.length_le_height hρ).trans_lt (Nat.lt_succ_self _)
      have o := ho c₅ ρ hρ
      simp only [final] at o
      simp only [final, seen, Tests.folded_take _ _ _ _ _ lt, moved_full h.base.clean', ← add_assoc, ((late_latePart _).folded _ _ _).2, o]
    · rfl
  by_cases c₆ : k = p.L.levels + 2
  · subst c₆
    obtain ⟨m, e₄, e₅⟩ := h.blinds hp hk
    rw [e₄, e₅, h.blind_pad hp hk, padded_spare _ hj h.honest ⟨p, hp, hk, rfl⟩ fun all => .inl fun c => hb rfl ⟨⟨_, all⟩, c⟩]
    simp only [Pi.neg_apply, add_neg_cancel, add_zero, ite_self]
  · rw [Tests.message_last (by rw [tk, lv']; omega), Tests.message_last (by rw [tk, lv']; omega),
      h.listed_last hp (by omega) (hl (by omega)), as_now, as_now, h.macs.2]
/-- The message that completes Blind moves by the sum of all changes. -/
theorem Shifted.closing {p} (hp : z.past rid l₁ = some p) (full' : z.Full C rid (p.L.levels + 2) (Pr.height + 2)) : ∃ m : G.Ver,
    ((p.upto (p.L.levels + 2)).as C' a l₁).message ((z.last rid Pr).table C C' t) l₁ = .blind m ∧
    ((p.upto (p.L.levels + 2)).as C' b l₁).message ((z.last rid Pr).table C C' (t + s)) l₁ = .blind fun ρ => if ρ ∈ Pr.rings then m ρ +
      ∑ l ∈ Cᶜ, blindGap z rid Pr ((z.last rid Pr).points C C' a t) e (full C C' z rid Pr ((z.last rid Pr).points C C' a t) B e) l ρ else m ρ := by
  have hi : Pr.height + 2 ≤ pubs p.L.prog (p.L.levels + 2) := by rw [← h.prog_eq hp]; exact (Tests.pubs_two _).ge
  have hk := (full_view h.facts full' hp hp hi).1
  obtain ⟨m, e₄, e₅⟩ := h.blinds hp hk
  refine ⟨m, e₄, ?_⟩
  have all : ∀ l ∉ C, z.Sent rid (p.L.levels + 2) (Pr.height + 2) (p.digest (Pr.height + 2)) l := fun l hl => by
    obtain ⟨q, hq, -⟩ := full'.choose_spec l hl
    have v := full_view h.facts full' hp hq hi
    exact ⟨q, hq, v.2.1, v.2.2.1⟩
  rw [e₅, h.blind_pad hp hk, padded_closer _ all]
  congr 1; funext ρ
  rw [Finset.sum_apply, ← add_sum_erase _ _ (mem_compl.2 h.honest)]
/-- On points that fit, this sum is the change of S less that of μ_*. -/
theorem Shifted.closing_sum {j p} (hp : z.past rid j = some p) (full' : z.Full C rid (p.L.levels + 2) (Pr.height + 2))
    (fits : Fit Pr.Checked Cᶜ ((z.last rid Pr).points C C' a t) ((z.last rid Pr).values C C' a t)) {ρ} (hρ : ρ ∈ Pr.rings) :
    let D := full C C' z rid Pr ((z.last rid Pr).points C C' a t) B e; let w := (z.last rid Pr).values C C' a t
    ∑ l ∈ Cᶜ, blindGap z rid Pr ((z.last rid Pr).points C C' a t) e D l ρ = Pr.blindSum (w + slid Pr e D) p.L.seen p.L.opened ρ -
      Pr.blindSum w p.L.seen p.L.opened ρ - (G.kind ρ).glue (slid Pr e D G.base ρ <| .last ·) := by
  intro D w
  have e₁ := h.prog_eq hp
  have hi : Pr.height + 2 ≤ pubs p.L.prog (p.L.levels + 2) := by rw [← e₁]; exact (Tests.pubs_two _).ge
  have f₁ := Fit.spread fits (Tests.honest_lt h.given)
  have f₂ := Fit.plus f₁ (h.fit.1.mono fun _ _ u => u.1)
  rw [sum_congr rfl fun l hl => (show blindGap z rid Pr _ e D l ρ = Pr.blindTerm l (_ + Pr.moved (D l) (e l)) p.L.seen p.L.opened ρ -
      Pr.blindTerm l ((z.last rid Pr).points C C' a t l) p.L.seen p.L.opened ρ from ?_),
    sum_spread (fun l y => Pr.blindTerm l y p.L.seen p.L.opened ρ) fun l hl => h.fit.2 l (h.given.sub hl),
    blind_sum h.given.ok h.good hρ f₂, blind_sum h.given.ok h.good hρ f₁]
  · simp only [Pi.add_apply, Kind.glue_add]; abel
  · obtain ⟨q, hq, -⟩ := full'.choose_spec l (mem_compl.1 hl)
    have v := (full_view h.facts full' hp hq hi).2.2.2
    have o := opened_view (h.facts.one rid _ _ _ _ hp hq) (e₁ ▸ v)
    simp only [blindGap, if_pos hρ, seenAt_eq hq, openedAt_eq hq, ← o]
    rw [← blindTerm_take hρ l _ q.L.seen (n := Pr.height + 2) (by omega), ← blindTerm_take hρ l _ q.L.seen (n := Pr.height + 2) (by omega), ← v,
      blindTerm_take hρ _ _ _ (by omega), blindTerm_take hρ _ _ _ (by omega)]
/-- Tests stay. -/
theorem Shifted.tests {j p} (hp : z.past rid j = some p) {k : ℕ} (hk : k ≤ p.L.taken) {r : G.Reply} (due : Due (p.upto k).L j r)
    (hl : p.L.levels + 3 ≤ k → ∀ ρ u, (B j).1 ρ (.last u) = 0) :
    Tests ((p.upto k).as C' b j) ((z.last rid Pr).table C C' (t + s)) j r ↔ Tests ((p.upto k).as C' a j) ((z.last rid Pr).table C C' t) j r := by
  have cp (c) : ((p.upto k).as C' c j).computed = (p.upto k).L.computed := by cases c <;> rfl
  cases r with
  | slices sum y => simp only [Tests, as_taken, as_rid, h.macs.1]
  | echo sum => simp only [Tests, as_now, h.macs.1]
  | form sum y o =>
    obtain rfl : k = p.L.levels + 1 := due
    simp only [Tests, Live.Holds, cp, as_now, h.macs.2, h.listed_form hp hk]
  | last sum y =>
    have c : p.L.levels + 3 ≤ k := due.1.ge
    simp only [Tests, Live.Holds, cp, as_now, h.macs.2, h.listed_last hp c (hl c)]
  | _ => rfl
/-- On points that fit, the true replies of a level that is complete stay. -/
theorem Shifted.level {j p} (hp : z.past rid j = some p) {i : ℕ} (hi : Pr.depth + 1 + i ≤ p.L.taken) (full' : z.Full C rid (Pr.depth + 1 + i) (i + 1))
    (fits : Fit Pr.Checked Cᶜ ((z.last rid Pr).points C C' a t) ((z.last rid Pr).values C C' a t)) {ρ} (hρ : ρ ∈ Pr.rings) {m : Fin 14}
    (hm : m.val < 2 * (Pr.blocks ρ).getD i 0 - 2) : let w := (z.last rid Pr).values C C' a t
    Pr.trueLevel (w + slid Pr e (full C C' z rid Pr ((z.last rid Pr).points C C' a t) B e)) p.L.seen ρ i m = Pr.trueLevel w p.L.seen ρ i m := by
  intro w
  have lt : i < (Pr.blocks ρ).length := by
    by_contra n; rw [List.getD_eq_default _ _ (not_lt.1 n)] at hm; omega
  have f₁ := Fit.spread fits (Tests.honest_lt h.given)
  have f₂ := Fit.plus f₁ (h.fit.1.mono fun _ _ u => u.1)
  obtain ⟨l', q, hq, -, v⟩ := view_spec hp hi
  have same := (full_view h.facts full' hp hq (by rw [h.prog_eq hp, pubs_level _ (lt.le.trans (Tests.length_le_height hρ))])).2.2.2
  have zero := levelGap_sum h.given.ok h.given.sub h.given.card h.good h.base full' ρ m
  simp only [levelGap, v, ← levelTerm_view _ _ same] at zero
  rw [sum_spread (fun l y => (Pr.levelTerm l y p.L.seen i ρ m).getD 0) fun l hl => h.fit.2 l (h.given.sub hl),
    level_sum h.given.ok h.good hρ f₂ _ hm, level_sum h.given.ok h.good hρ f₁ _ hm] at zero
  exact sub_eq_zero.1 zero

end LargeTables.Engine
