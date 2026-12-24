import RobustTables.Proof.Run.GoodChain

/-! # The run for `u`: changes of state that keep the invariant -/
noncomputable section
namespace RobustTables.Run
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding room extend)
open Firm Firm.Course
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
variable {U : Sets p.Party p.f} {val : Under → Under} {P P' : Pub Y C} {S S' : Priv Y C} {b : Name} {j : p.Party} {u : Y.Sight} {G : Y.Ground}

theorem ground_congr (hk : P'.known = P.known) (ho : P'.offers = P.offers) : P'.ground = P.ground := by
  funext b; simp only [Pub.ground, hk, ho]
theorem ground_offers (h : P.ground b = some G) : P.offers b ≠ none := fun e => by
  simp only [Pub.ground, e] at h
  cases hk : P.known <;> simp [hk] at h
theorem fill_congr (h : S'.masks b = S.masks b) : S'.fill val b G = S.fill val b G := by simp only [Priv.fill, h]
theorem put_runs (P : Pub Y C) (j b u x l b') : (P.put j b u x).runs l b' = if l = j ∧ b' = b then some (u, x) else P.runs l b' := by
  by_cases e : l = j
  · subst e
    by_cases e' : b' = b
    · subst e'; simp [Pub.put]
    · simp [Pub.put, e']
  · simp [Pub.put, e]
theorem Good.seat_iff (g : Good U val P S) (κ l) : P.cs.seat κ l = none ↔ S.tl.made κ l = none := by
  have := g.seats κ l
  constructor <;> intro h <;> simp only [h, Option.map_none] at this
  · exact Option.map_eq_none_iff.1 this.symm
  · exact Option.map_eq_none_iff.1 this

/-- The table may grow, seats may change in what the invariant does not read, and values may change where no batch stands on them. -/
theorem Good.grow (g : Good U val P S) (hg : ∀ b G, P.ground b = some G → P'.ground b = some G ∧ S'.masks b = S.masks b)
    (ho : ∀ b, P.offers b ≠ none → P'.offers b ≠ none) (hk : ∀ b, P'.offers b ≠ none → P'.known ≠ none) (hr : P'.runs = P.runs)
    (he : Extends P.ch P'.ch) (hn : ∀ b x, P'.ch (.name (b, x)) ≠ none → P'.offers b ≠ none)
    (hs : ∀ κ l, (P'.cs.seat κ l).map (fun x => (x.frame, x.m)) = (P.cs.seat κ l).map fun x => (x.frame, x.m))
    (ht : P'.cs.tight = P.cs.tight) (hf : P'.cs.freed = P.cs.freed) (hp : P'.passes = P.passes) (hw : S'.wl = S.wl) (hl : S'.tl = S.tl) :
    Good U val P' S' where
  names := hn
  offers := hk
  runs j b u ph h := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := g.runs j b u ph (hr ▸ h)
    refine ⟨h₁, ho _ h₂, h₃.mono he, h₄, h₅, fun e => ⟨(h₆ e).1, (h₆ e).2.1, fun n => (h₆ e).2.2 ?_⟩⟩
    have := hs u.last j
    rw [n] at this
    exact Option.map_eq_none_iff.1 this.symm
  sent k l y h := by
    obtain ⟨b, u, G, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := g.sent k l y (hw ▸ h)
    exact ⟨b, u, G, (hg _ _ h₁).1, h₂.mono he, h₃, h₄, h₅, h₆, by rw [fill_congr (hg _ _ h₁).2]; exact h₇, hr ▸ h₈⟩
  earlier j b u' ph u h r h₁ h₂ := by
    rw [hr] at h
    exact hw ▸ g.earlier j b u' ph u h (r.back (g.runs _ _ _ _ h).2.2.1 he h₁) h₁ h₂
  made κ l y h := by
    obtain ⟨b, u, G, ph, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := g.made κ l y (hl ▸ h)
    exact ⟨b, u, G, ph, (hg _ _ h₁).1, hr ▸ h₂, h₃, h₄, h₅, h₆, h₇, by rw [fill_congr (hg _ _ h₁).2]; exact h₈⟩
  seats κ l := by rw [hs, hl]; exact g.seats κ l
  shut := by rw [hl, hf]; exact g.shut
  tight κ h := by
    obtain ⟨b, u, G, h₁, h₂, h₃, h₄⟩ := g.tight κ (ht ▸ h)
    exact ⟨b, u, G, (hg _ _ h₁).1, h₂.mono he, h₃, by rw [(hg _ _ h₁).2]; exact h₄⟩
  passes b u h := by
    obtain ⟨G, h₁, h₂, h₃, h₄, h₅⟩ := g.passes b u (hp ▸ h)
    exact ⟨G, (hg _ _ h₁).1, h₂.mono he, h₃, by rw [(hg _ _ h₁).2]; exact h₄, hr ▸ h₅⟩
  fair := by have := g.fair; unfold Priv.Foul at this ⊢; rwa [hw, hl]

/-- A call of the chain, on a name only if its batch has an offer. -/
theorem Good.chained (g : Good U val P S) {z r} (h : r ∈ (chainRo z P.ch).support) (hz : ∀ b x, z = .name (b, x) → P.offers b ≠ none) :
    Good U val { P with ch := r.2 } S :=
  g.grow (fun _ _ e => ⟨e, rfl⟩) (fun _ e => e) g.offers rfl (chainRo_extends h) (fun b x n => by
    by_cases e : SeedEngine.Hashing.name (b, x) = z
    · exact hz b x e.symm
    · exact g.names b x (chainRo_other h e ▸ n)) (fun _ _ => rfl) rfl rfl rfl rfl rfl

/-- The party takes the view `u` as its first one, or as the next one. -/
def Turns (P : Pub Y C) (j : p.Party) (b : Name) (u : Y.Sight) : Prop := (P.runs j b = none ∧ u.said = []) ∨
  ∃ u₁, P.runs j b = some (u₁, .talking) ∧ Before u₁ u ∧ u.said.length = u₁.said.length + 1
theorem Turns.talking (t : Turns P j b u) {u₁ ph} (h : P.runs j b = some (u₁, ph)) :
    ph = .talking ∧ Before u₁ u ∧ u.said.length = u₁.said.length + 1 := by
  rcases t with ⟨n, -⟩ | ⟨u₂, e, k⟩
  · rw [n] at h; cases h
  · rw [e] at h; cases h; exact ⟨rfl, k⟩

/-- A party takes a new view, and may send or commit on it. -/
theorem Good.turn (g : Good U val P S) {ph : Phase} (hG : P.ground b = some G) (hj : j ∈ X.crew b \ C) (r : Reach P b u) (t : Turns P j b u)
    (len : u.said.length ≤ Sight.rounds Y b) (hk : P'.known = P.known) (ho : P'.offers = P.offers) (hr : P'.runs = (P.put j b u ph).runs)
    (hc : P'.ch = P.ch) (hp : P'.passes = P.passes) (hm : S'.masks = S.masks)
    (talk : ph = .talking → u.said.length < Sight.rounds Y b ∧ Fair u b ∧ S'.wl.sent u.label j ≠ none)
    (done : ph = .committed → u.said.length = Sight.rounds Y b ∧ Fair u b ∧ P'.cs.seat u.last j ≠ none)
    (seat : ∀ κ l, P.cs.seat κ l ≠ none → P'.cs.seat κ l ≠ none) (kept : ∀ k l, S.wl.sent k l ≠ none → S'.wl.sent k l ≠ none)
    (sent : ∀ k l y, S'.wl.sent k l = some y → S.wl.sent k l = some y ∨
      (k = u.label ∧ l = j ∧ ph = .talking ∧ y.1 = u.frame b ∧ y.2.1 = (u.sending C U.1 (S.fill val b G) b j).t))
    (made : ∀ κ l y, S'.tl.made κ l = some y → S.tl.made κ l = some y ∨
      (κ = u.last ∧ l = j ∧ ph = .committed ∧ y.1 = tallyFrame C b u ∧ y.2.1 = u.entering C (S.fill val b G) b j U))
    (seats : ∀ κ l, (P'.cs.seat κ l).map (fun x => (x.frame, x.m)) = (S'.tl.made κ l).map fun y => (y.1, y.2.2))
    (shut : (∀ g, S'.tl.shown g = none) ∧ ∀ g, ¬ P'.cs.freed g)
    (tight : ∀ κ, P'.cs.tight κ → P.cs.tight κ ∨ (κ = u.last ∧ wires u (val G.under) (S.masks b) b = 0)) (fair : ¬ S'.Foul) :
    Good U val P' S' := by
  have gr := ground_congr hk ho
  have re : ∀ {b u}, Reach P' b u ↔ Reach P b u := by intro b u; unfold Reach; rw [hc]
  have fl : ∀ b G, S'.fill val b G = S.fill val b G := fun b G => fill_congr (by rw [hm])
  have here : P'.runs j b = some (u, ph) := by rw [hr, put_runs, if_pos ⟨rfl, rfl⟩]
  have stay : ∀ {l b' u' ph'}, P.runs l b' = some (u', ph') → ph' ≠ .talking → P'.runs l b' = some (u', ph') := fun {l b' u' ph'} h n => by
    rw [hr, put_runs, if_neg, h]
    rintro ⟨rfl, rfl⟩
    exact n (t.talking h).1
  refine ⟨fun b x => by rw [hc, ho]; exact g.names b x, fun b => by rw [hk, ho]; exact g.offers b, fun l b' u' ph' h => ?_, fun k l y h => ?_,
    fun l b' u' ph' u₀ h r₀ h₁ h₂ => ?_, fun κ l y h => ?_, seats, shut, fun κ h => ?_, fun b' u' h => ?_, fair⟩
  · rw [hr, put_runs] at h
    split_ifs at h with e
    · obtain ⟨rfl, rfl⟩ := e
      cases h
      exact ⟨hj, ho ▸ ground_offers hG, re.2 r, len, fun e => ⟨(talk e).1, (talk e).2.1⟩, done⟩
    · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := g.runs _ _ _ _ h
      exact ⟨h₁, ho ▸ h₂, re.2 h₃, h₄, h₅, fun e => ⟨(h₆ e).1, (h₆ e).2.1, seat _ _ (h₆ e).2.2⟩⟩
  · rcases sent k l y h with h | ⟨rfl, rfl, e, h₁, h₂⟩
    · obtain ⟨b', u', G', h₁, h₂, h₃, h₄, h₅, h₆, h₇, u₂, ph₂, h₈, h₉⟩ := g.sent k l y h
      refine ⟨b', u', G', gr ▸ h₁, re.2 h₂, h₃, h₄, h₅, h₆, by rw [fl]; exact h₇, ?_⟩
      by_cases e : l = j ∧ b' = b
      · obtain ⟨rfl, rfl⟩ := e
        exact ⟨u, ph, here, h₉.trans (t.talking h₈).2.1⟩
      · exact ⟨u₂, ph₂, by rw [hr, put_runs, if_neg e, h₈], h₉⟩
    · exact ⟨b, u, G, gr ▸ hG, re.2 r, rfl, (talk e).1, (talk e).2.1, h₁, by rw [fl]; exact h₂, u, ph, here, .refl _⟩
  · rw [hr, put_runs] at h
    rw [re] at r₀
    split_ifs at h with e
    · obtain ⟨rfl, rfl⟩ := e
      cases h
      by_cases lt : u₀.said.length < u.said.length
      · rcases t with ⟨-, n⟩ | ⟨u₁, e, k, l₁⟩
        · simp [n] at lt
        · exact kept _ _ (g.earlier _ _ _ _ u₀ e r₀ ⟨h₁.1.trans k.1.symm, List.prefix_of_prefix_length_le h₁.2 k.2 (by omega)⟩ (.inr rfl))
      · obtain rfl := r₀.eq_of_before r h₁ (not_lt.1 lt)
        exact (talk (h₂.resolve_left lt)).2.2
    · exact kept _ _ (g.earlier _ _ _ _ u₀ h r₀ h₁ h₂)
  · rcases made κ l y h with h | ⟨rfl, rfl, e, h₁, h₂⟩
    · obtain ⟨b', u', G', ph', h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := g.made κ l y h
      exact ⟨b', u', G', ph', gr ▸ h₁, stay h₂ h₃, h₃, h₄, h₅, h₆, h₇, by rw [fl]; exact h₈⟩
    · exact ⟨b, u, G, ph, gr ▸ hG, here, by simp [e], rfl, (done e).1, (done e).2.1, h₁, by rw [fl]; exact h₂⟩
  · rcases tight κ h with h | ⟨rfl, z⟩
    · obtain ⟨b', u', G', h₁, h₂, h₃, h₄⟩ := g.tight κ h
      exact ⟨b', u', G', gr ▸ h₁, re.2 h₂, h₃, hm ▸ h₄⟩
    · exact ⟨b, u, G, gr ▸ hG, re.2 r, rfl, hm ▸ z⟩
  · obtain ⟨G', h₁, h₂, h₃, h₄, h₅⟩ := g.passes b' u' (hp ▸ h)
    exact ⟨G', gr ▸ h₁, re.2 h₂, h₃, hm ▸ h₄, fun l hl => (h₅ l hl).imp fun _ k => ⟨k.1, stay k.2 k.1⟩⟩

/-- A party stops on a new view. -/
theorem Good.stop (g : Good U val P S) (hG : P.ground b = some G) (hj : j ∈ X.crew b \ C) (r : Reach P b u) (t : Turns P j b u)
    (len : u.said.length ≤ Sight.rounds Y b) : Good U val (P.put j b u .over) S :=
  g.turn hG hj r t len rfl rfl rfl rfl rfl rfl (fun e => nomatch e) (fun e => nomatch e) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ _ h => .inl h)
    (fun _ _ _ h => .inl h) g.seats g.shut (fun _ h => .inl h) g.fair

/-- An entry under the last digest of a view was made on this view. -/
theorem Good.made_on (g : Good U val P S) (hc : P.Clean) (hG : P.ground b = some G) (r : Reach P b u) {l y} (h : S.tl.made u.last l = some y) :
    (∃ ph, ph ≠ .talking ∧ P.runs l b = some (u, ph)) ∧ l ∈ X.crew b \ C ∧ y.1 = tallyFrame C b u ∧ y.2.1 = u.entering C (S.fill val b G) b l U := by
  obtain ⟨b', u', G', ph, h₁, h₂, h₃, h₄, -, -, h₇, h₈⟩ := g.made _ l y h
  obtain ⟨rfl, rfl⟩ := (g.runs _ _ _ _ h₂).2.2.1.unique hc r h₄
  rw [hG] at h₁; cases h₁
  exact ⟨⟨ph, h₃, h₂⟩, (g.runs _ _ _ _ h₂).1, h₇, h₈⟩

/-- A party that has committed takes its list and leaves. If it passes, the honest sum was fixed and all honest preparers have a seat. -/
theorem Good.leave (g : Good U val P S) (hc : P.Clean) (hG : P.ground b = some G) (h : P.runs j b = some (u, .committed)) (pass : Prop) [Decidable pass]
    (may : pass → P.cs.tight u.last ∧ ∀ l ∈ X.crew b \ C, P.cs.seat u.last l ≠ none) :
    Good U val { P.put j b u .over with passes := if pass then insert (b, u) P.passes else P.passes } S := by
  obtain ⟨hj, ho, r, len, -, done⟩ := g.runs _ _ _ _ h
  have stay : ∀ {l b' u' ph'}, P.runs l b' = some (u', ph') → ∃ ph, (ph' ≠ .talking → ph ≠ .talking) ∧ (P.put j b u .over).runs l b' = some (u', ph) :=
    fun {l b' u' ph'} k => by
      rw [put_runs]
      split_ifs with e
      · obtain ⟨rfl, rfl⟩ := e
        rw [h] at k; cases k
        exact ⟨.over, fun _ => by simp, rfl⟩
      · exact ⟨ph', id, k⟩
  refine ⟨g.names, g.offers, fun l b' u' ph' k => ?_, fun k l y e => ?_, fun l b' u' ph' u₀ k r₀ h₁ h₂ => ?_, fun κ l y e => ?_, g.seats, g.shut, g.tight,
    fun b' u' k => ?_, g.fair⟩
  · change (P.put j b u .over).runs l b' = _ at k
    rw [put_runs] at k
    split_ifs at k with e
    · obtain ⟨rfl, rfl⟩ := e
      cases k
      exact ⟨hj, ho, r, len, (fun e => nomatch e), fun e => nomatch e⟩
    · exact g.runs _ _ _ _ k
  · obtain ⟨b', u', G', h₁, h₂, h₃, h₄, h₅, h₆, h₇, u₂, ph₂, h₈, h₉⟩ := g.sent k l y e
    obtain ⟨ph, -, k⟩ := stay h₈
    exact ⟨b', u', G', h₁, h₂, h₃, h₄, h₅, h₆, h₇, u₂, ph, k, h₉⟩
  · change (P.put j b u .over).runs l b' = _ at k
    rw [put_runs] at k
    split_ifs at k with e
    · obtain ⟨rfl, rfl⟩ := e
      cases k
      exact g.earlier _ _ _ _ u₀ h r₀ h₁ (.inl (h₂.resolve_right (by simp)))
    · exact g.earlier _ _ _ _ u₀ k r₀ h₁ h₂
  · obtain ⟨b', u', G', ph', h₁, h₂, h₃, h₄⟩ := g.made κ l y e
    obtain ⟨ph, n, k⟩ := stay h₂
    exact ⟨b', u', G', ph, h₁, k, n h₃, h₄⟩
  · have old : (b', u') ∈ P.passes ∨ (pass ∧ (b', u') = (b, u)) := by
      change (b', u') ∈ (if pass then insert (b, u) P.passes else P.passes) at k
      split_ifs at k with e
      exacts [(Set.mem_insert_iff.1 k).symm.imp_right fun k => ⟨e, k⟩, .inl k]
    rcases old with k | ⟨e, k⟩
    · obtain ⟨G', h₁, h₂, h₃, h₄, h₅⟩ := g.passes b' u' k
      refine ⟨G', h₁, h₂, h₃, h₄, fun l hl => ?_⟩
      obtain ⟨ph', n, k⟩ := h₅ l hl
      obtain ⟨ph, n', k⟩ := stay k
      exact ⟨ph, n' n, k⟩
    · cases k
      obtain ⟨b₂, u₂, G₂, h₁, h₂, h₃, h₄⟩ := g.tight _ (may e).1
      obtain ⟨rfl, rfl⟩ := h₂.unique hc r h₃
      refine ⟨G₂, h₁, h₂, (done rfl).1, h₄, fun l hl => ?_⟩
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (mt (g.seat_iff _ l).2 ((may e).2 l hl))
      obtain ⟨ph', n, k⟩ := (g.made_on hc hG r hy).1
      obtain ⟨ph, n', k⟩ := stay k
      exact ⟨ph, n' n, k⟩

end RobustTables.Run
