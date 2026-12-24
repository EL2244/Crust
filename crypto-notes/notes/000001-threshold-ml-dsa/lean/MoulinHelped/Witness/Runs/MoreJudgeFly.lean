import MoulinHelped.Witness.Runs.MoreJudgeGather
open Moulin.Engine MoulinMajority
noncomputable section
namespace MoulinHelped.Witness.More
open Classical Finset Function MoulinHelped MoulinHelped.Witness Shared.Games Moulin.Proof _root_.Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {B : Cheaters G} (t : Task G) (key : KeyInfo)

def wordOf (A : Mat) (r : Broadcast G) (dy : ℕ → Fq) : Vals :=
  ofQ fun k => nth (imageOf A (MoulinHelped.after (2816 * candidateOf t r (k / 1536)) dy)) (k % 1536)

def Field (g : Oracles) (h : RoundLog G) (v : View G) (c : Party G → ℕ) (r : Broadcast G) : ℕ → Prop
  | 0 => r = { nonces := fun j => if j ∈ t.parties \ G.corrupt then .inl (c j) else .inr 0 }
  | 2 => ∃ u : Finset (Fin 64), (#u = t.attempts ∧ ∀ c ∈ u, c.val < 2 * t.attempts) ∧
      r = { audited := u.image (·.val), rows := fun _ _ => false }
  | 3 => r = { word := wordOf t (g (Ora.a key.rho)) v.broadcast (h.roundingSum t) }
  | _ => r = {}

theorem given_mem {β : Type} {p : PMF β} {E : β → Prop} {x : β} (hx : x ∈ p.support) (hE : E x) : x ∈ (given p E).support := by
  unfold given
  rw [dif_pos ⟨x, hE, hx⟩, PMF.mem_support_filter_iff]
  exact ⟨hE, hx⟩

theorem taken_sent {w : Party G → Response G} (hw : ∀ j ∈ t.parties, ∃ b, w j = .sent b) (due : Response G → Prop)
    (hd : ∀ b, due (.sent b)) (S : Finset (Party G) := t.parties) : ¬ (sortMessages t w due S).Nonempty := by
  have hl : ∀ j ∈ t.sortedParties, ∃ b, w j = .sent b := fun j hj => hw j ((mem_sort _).1 hj)
  rintro (h | h | h | h)
  · refine h (List.filter_eq_nil_iff.2 fun j hj => ?_)
    obtain ⟨b, hb⟩ := hl j hj; simp [hb, hd]
  · refine h (List.filterMap_eq_nil_iff.2 fun j hj => ?_)
    obtain ⟨b, hb⟩ := hl j hj; simp [hb]
  · refine h (List.filter_eq_nil_iff.2 fun j hj => ?_)
    obtain ⟨b, hb⟩ := hl j hj; simp [hb]
  · simp [sortMessages] at h

theorem Goes.neg {β : Type} {c : Prop} [Decidable c] {p q : Coordinator G β} {m m' : CoordRuns G} {σ σ' : B.σ × GameState G} {a : β}
    (hc : ¬ c) (h : Goes g B q m σ a m' σ') : Goes g B (if c then p else q) m σ a m' σ' := by rwa [if_neg hc]

theorem early_fly {s : Outgoing G (PartyState G)} {k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)} {h h₁ : RoundLog G} {v : View G}
    {c : Party G → ℕ} {n : ℕ} (hn : h.rounds.length = n) {m m₁ m₂ : CoordRuns G} {σ σ₁ σ₂ : B.σ × GameState G} {a : CorruptReply G}
    {w : Party G → Response G} {at' : Party G → ℕ × ℕ} {r : Broadcast G} {y : Finding G ⊕ PrepResult G × RoundLog G × (Party G → ℕ)}
    (hg : Goes g B (gather t v (decide (n = 0)) fun j =>
      if n = 0 then move (.start j t) else move (.reply (c j) v.broadcast (v.priv j))) m σ (a, w, at') m₁ σ₁)
    (hw : ∀ j ∈ t.parties, ∃ b, w j = .sent b)
    (hh : if n = 1 then ∃ d ∈ (each G.n fun _ => each 64 fun _ => dither t.roundingRow).support,
      h₁ = { h with streams := a.streams, dither := fun i => nth (d i) } else h₁ = h)
    (c₁ : Party G → ℕ) (hc : c₁ = if n = 0 then fun j => (at' j).1 else c) (hr : Field t key g h₁ v c₁ r n)
    (b : Party G → Message G) (hb : b = fun j => (w j).body)
    (ha : n = 3 → (h₁.audit t v.broadcast b).1 = [] ∧ (h₁.audit t v.broadcast b).2) (v' : View G)
    (hv : v' = { formReply t false a b r with dither := fun i => if i ∈ G.corrupt then h₁.dither i else 0 })
    (next : Goes g B (coordBeforeCommit t key (k v'.broadcast v'.broadcast.list) { h₁ with rounds := h₁.rounds ++ [(b, v')] } v' c₁) m₁ σ₁ y m₂ σ₂)
    (hk : t.slots = 0 := by first | rfl | assumption) : Goes g B (coordBeforeCommit t key (.send s k) h v c) m σ y m₂ σ₂ := by
  rw [coordBeforeCommit]
  simp only [hn]
  refine hg.bind ?_
  dsimp only
  refine Goes.neg (taken_sent t hw _ fun _ => rfl) ?_
  simp only [hk, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
  subst hb hv hc
  have h1 : ¬ (n = 3 ∧ (h₁.audit t v.broadcast fun j => (w j).body).1 ≠ []) := fun e => e.2 (ha e.1).1
  have h2 : ¬ (n = 3 ∧ ¬ (h₁.audit t v.broadcast fun j => (w j).body).2 ∨ n = 2 ∧ ¬ h₁.SquaresOk t fun j => (w j).body) :=
    fun e => e.elim (fun e => e.2 (ha e.1).2) fun e => e.2 fun _ _ s hs => absurd hs (by rw [hk]; exact Nat.not_lt_zero s)
  rcases n with _ | _ | _ | _ | n
  · obtain rfl : h₁ = h := hh
    obtain rfl : r = _ := hr
    exact (Goes.pure _ _ _).bind ((Goes.pure _ _ _).bind (.neg h1 (.neg h2 next)))
  · obtain ⟨d, hd, rfl⟩ : ∃ d ∈ _, h₁ = _ := hh
    obtain rfl : r = _ := hr
    exact (Goes.drawn ((PMF.mem_support_map_iff _ _ _).2 ⟨d, hd, rfl⟩) _ _).bind ((Goes.pure _ _ _).bind (.neg h1 (.neg h2 next)))
  · obtain rfl : h₁ = h := hh
    obtain ⟨u, hu, rfl⟩ := hr
    refine (Goes.pure _ _ _).bind ((Goes.drawn ?_ _ _).bind (.neg h1 (.neg h2 next)))
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨u, given_mem (PMF.mem_support_uniformOfFintype _) (by rw [Task.audits_plain hk, Task.cands_plain hk]; exact hu),
      (PMF.mem_support_bind_iff _ _ _).2 ⟨fun _ _ => false, PMF.mem_support_uniformOfFintype _,
        (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩
  · obtain rfl : h₁ = h := hh
    obtain rfl : r = _ := hr
    exact (Goes.pure _ _ _).bind (((Goes.ora _ _ _).bind (Goes.pure _ _ _)).bind (.neg h1 (.neg h2 next)))
  · obtain rfl : h₁ = h := hh
    obtain rfl : r = _ := hr
    exact (Goes.pure _ _ _).bind ((Goes.pure _ _ _).bind (.neg h1 (.neg h2 next)))

theorem late_misfit {β : Type} (i : Party G) {S : Finset (Party G)} {s : Outgoing G OutputShares} {k : Broadcast G → (Party G → Vals) → PostCommit G β} {v : View G}
    {x : Party G → Coordinator G (Response G)} {new opens : Bool} {c : Party G → ℕ} {m m₁ : CoordRuns G} {σ σ₁ : B.σ × GameState G} {a : CorruptReply G}
    {w : Party G → Response G} {at' : Party G → ℕ × ℕ} (hs : s.spread = true) (hl : s.lists = true)
    (hg : Goes g B (gather t v opens x) m σ (a, w, at') m₁ σ₁) (hw : ∀ j ∈ t.parties, ∃ b, w j = .sent b)
    (hf : fit G.point t.parties t.f (fun j => (w j).body.toCoordinator) = none) :
    Goes g B (coordAfterCommit t i S (.send s k) v x new opens c none) m σ (.inl { misfit := some fun j => (w j).body.toCoordinator }) m₁ σ₁ := by
  rw [coordAfterCommit]
  refine hg.bind ?_
  dsimp only
  refine Goes.neg (taken_sent t hw _ (fun _ => rfl) S) ?_
  simp only [hs, hl, true_or, if_true, hf]
  rw [if_neg (by simp)]
  exact Goes.pure _ _ _
end MoulinHelped.Witness.More
