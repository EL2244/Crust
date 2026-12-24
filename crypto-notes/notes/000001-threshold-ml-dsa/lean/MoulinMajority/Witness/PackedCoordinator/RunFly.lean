import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Proof.PostPut
import MoulinMajority.Witness.Runs.MoreJudgeFly
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Run
open Classical Finset Function MoulinMajority MoulinMajority.Witness MoulinMajority.Witness.More Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {B : Cheaters G} (t : Task G) (key : KeyInfo)

def FieldP (g : Oracles) (h : RoundLog G) (b : Party G → Message G) (c : Party G → ℕ) (r : Broadcast G) : ℕ → Prop
  | 0 => r = { nonces := fun j => if j ∈ t.parties \ G.corrupt then .inl (c j) else .inr 0 }
  | 1 => r = {}
  | 2 => ∃ u : Finset (Fin 64), (#u = t.audits ∧ ∀ c ∈ u, c.val < t.candidates) ∧ ∃ rows : Fin 40 → Fin 90112 → Bool,
      r = { audited := u.image (·.val), rows := fun i n => rows (.ofNat 40 i) (.ofNat 90112 n) }
  | 6 => r = { word := h.word t (g (Ora.a key.rho)) }
  | n => r = { word := if n = 10 then h.clear t b else 0 }

def viewP (h : RoundLog G) (n : ℕ) (a : CorruptReply G) (b : Party G → Message G) (r : Broadcast G) : View G :=
  { { formReply t false a b r with dither := fun i => if i ∈ G.corrupt then h.dither i else 0 } with
    priv := fun j => { (formReply t false a b r).priv j with received := fun d _ => h.gives t (n + 1) b d j } }

theorem early_flyP (hkt : t.slots ≠ 0) {s : Outgoing G (PartyState G)} {k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)}
    {h h₁ : RoundLog G} {v : View G} {c : Party G → ℕ} {n : ℕ} (hn : h.rounds.length = n) {m m₁ m₂ : CoordRuns G}
    {σ σ₁ σ₂ : B.σ × GameState G} {a : CorruptReply G} {w : Party G → Response G} {at' : Party G → ℕ × ℕ} {r : Broadcast G}
    {y : Finding G ⊕ PrepResult G × RoundLog G × (Party G → ℕ)}
    (hg : More.Goes g B (gather t v (decide (n = 0)) fun j =>
      if n = 0 then move (.start j t) else move (.reply (c j) v.broadcast (v.priv j))) m σ (a, w, at') m₁ σ₁)
    (hw : ∀ j ∈ t.parties, ∃ b, w j = .sent b)
    (hh : if n = 1 then ∃ d ∈ (each G.n fun _ => each 64 fun _ => dither t.roundingRow).support,
      h₁ = { h with streams := a.streams, dither := fun i => Moulin.Engine.nth (d i) } else h₁ = h)
    (c₁ : Party G → ℕ) (hc : c₁ = if n = 0 then fun j => (at' j).1 else c)
    (b : Party G → Message G) (hb : b = fun j => (w j).body) (hr : FieldP t key g h₁ b c₁ r n)
    (ha : n = 3 → (h₁.audit t v.broadcast b).1 = [] ∧ (h₁.audit t v.broadcast b).2) (hsq : n = 2 → h₁.SquaresOk t b)
    (next : More.Goes g B (coordBeforeCommit t key (k (viewP t h₁ n a b r).broadcast (viewP t h₁ n a b r).broadcast.list)
      { h₁ with rounds := h₁.rounds ++ [(b, viewP t h₁ n a b r)] } (viewP t h₁ n a b r) c₁) m₁ σ₁ y m₂ σ₂) :
    More.Goes g B (coordBeforeCommit t key (.send s k) h v c) m σ y m₂ σ₂ := by
  rw [coordBeforeCommit]
  simp only [hn]
  refine hg.bind ?_
  dsimp only
  refine Goes.neg (taken_sent t hw _ fun _ => rfl) ?_
  subst hb hc
  have h1 : ¬ (n = 3 ∧ (h₁.audit t v.broadcast fun j => (w j).body).1 ≠ []) := fun e => e.2 (ha e.1).1
  have h2 : ¬ (n = 3 ∧ ¬ (h₁.audit t v.broadcast fun j => (w j).body).2 ∨ n = 2 ∧ ¬ h₁.SquaresOk t fun j => (w j).body) :=
    fun e => e.elim (fun e => e.2 (ha e.1).2) fun e => e.2 (hsq e.1)
  have hv : ∀ (h' : RoundLog G) (r' : Broadcast G), (if t.slots = 0 then { formReply t false a (fun j => (w j).body) r' with
      dither := fun i => if i ∈ G.corrupt then h'.dither i else 0 } else
      { { formReply t false a (fun j => (w j).body) r' with dither := fun i => if i ∈ G.corrupt then h'.dither i else 0 } with
        priv := fun j => { ({ formReply t false a (fun j => (w j).body) r' with dither := fun i => if i ∈ G.corrupt then h'.dither i else 0 } : View G).priv j with
             received := fun d _ => h'.gives t (n + 1) (fun j => (w j).body) d j } }) = viewP t h' n a (fun j => (w j).body) r' :=
    fun h' r' => by rw [if_neg hkt]; rfl
  clear hv
  rcases n with _ | _ | _ | _ | _ | _ | _ | n
  · obtain rfl : h₁ = h := hh
    obtain rfl : r = _ := hr
    rw [if_neg (show ¬ (0 = 1) by omega)]
    refine (More.Goes.pure _ _ _).bind ?_
    rw [if_neg (show ¬ (t.slots ≠ 0 ∧ 0 = 6) by omega), if_neg (show ¬ (t.slots ≠ 0 ∧ 3 ≤ 0) by omega)]
    simp only [if_neg hkt]
    exact (More.Goes.pure _ _ _).bind (.neg h1 (.neg h2 next))
  · obtain ⟨d, hd, rfl⟩ : ∃ d ∈ _, h₁ = _ := hh
    obtain rfl : r = _ := hr
    rw [if_pos rfl]
    refine (More.Goes.drawn ((PMF.mem_support_map_iff _ _ _).2 ⟨d, hd, rfl⟩) _ _).bind ?_
    rw [if_neg (show ¬ (t.slots ≠ 0 ∧ 0 + 1 = 6) by omega), if_neg (show ¬ (t.slots ≠ 0 ∧ 3 ≤ 0 + 1) by omega)]
    simp only [if_neg hkt]
    exact (More.Goes.pure _ _ _).bind (.neg h1 (.neg h2 next))
  · obtain rfl : h₁ = h := hh
    obtain ⟨u, hu, rows, rfl⟩ := hr
    rw [if_neg (show ¬ (0 + 1 + 1 = 1) by omega)]
    refine (More.Goes.pure _ _ _).bind ?_
    rw [if_neg (show ¬ (t.slots ≠ 0 ∧ 0 + 1 + 1 = 6) by omega), if_neg (show ¬ (t.slots ≠ 0 ∧ 3 ≤ 0 + 1 + 1) by omega)]
    refine (More.Goes.drawn (a := { audited := u.image (·.val), rows := fun i n => rows (.ofNat 40 i) (.ofNat 90112 n) })
      ?_ _ _).bind ?_
    swap
    · simp only [if_neg hkt] at h1 h2 ⊢
      exact .neg h1 (.neg h2 next)
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨u, given_mem (PMF.mem_support_uniformOfFintype _) hu,
      (PMF.mem_support_bind_iff _ _ _).2 ⟨rows, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩
  · obtain rfl : h₁ = h := hh
    obtain rfl : r = _ := hr
    rw [if_neg (show ¬ (0 + 1 + 1 + 1 = 1) by omega)]
    refine (More.Goes.pure _ _ _).bind ?_
    rw [if_neg (show ¬ (t.slots ≠ 0 ∧ 0 + 1 + 1 + 1 = 6) by omega), if_pos (show t.slots ≠ 0 ∧ 3 ≤ 0 + 1 + 1 + 1 from ⟨hkt, by omega⟩)]
    refine (More.Goes.pure _ _ _).bind ?_
    simp only [if_neg hkt] at h1 h2 ⊢
    exact .neg h1 (.neg h2 next)
  · obtain rfl : h₁ = h := hh
    obtain rfl : r = _ := hr
    rw [if_neg (show ¬ (0 + 1 + 1 + 1 + 1 = 1) by omega)]
    refine (More.Goes.pure _ _ _).bind ?_
    rw [if_neg (show ¬ (t.slots ≠ 0 ∧ 0 + 1 + 1 + 1 + 1 = 6) by omega), if_pos (show t.slots ≠ 0 ∧ 3 ≤ 0 + 1 + 1 + 1 + 1 from ⟨hkt, by omega⟩)]
    refine (More.Goes.pure _ _ _).bind ?_
    simp only [if_neg hkt] at h1 h2 ⊢
    exact .neg h1 (.neg h2 next)
  · obtain rfl : h₁ = h := hh
    obtain rfl : r = _ := hr
    rw [if_neg (show ¬ (0 + 1 + 1 + 1 + 1 + 1 = 1) by omega)]
    refine (More.Goes.pure _ _ _).bind ?_
    rw [if_neg (show ¬ (t.slots ≠ 0 ∧ 0 + 1 + 1 + 1 + 1 + 1 = 6) by omega), if_pos (show t.slots ≠ 0 ∧ 3 ≤ 0 + 1 + 1 + 1 + 1 + 1 from ⟨hkt, by omega⟩)]
    refine (More.Goes.pure _ _ _).bind ?_
    simp only [if_neg hkt] at h1 h2 ⊢
    exact .neg h1 (.neg h2 next)
  · obtain rfl : h₁ = h := hh
    obtain rfl : r = _ := hr
    rw [if_neg (show ¬ (0 + 1 + 1 + 1 + 1 + 1 + 1 = 1) by omega)]
    refine (More.Goes.pure _ _ _).bind ?_
    rw [if_pos (show t.slots ≠ 0 ∧ 0 + 1 + 1 + 1 + 1 + 1 + 1 = 6 from ⟨hkt, rfl⟩)]
    refine ((More.Goes.ora _ _ _).bind (More.Goes.pure _ _ _)).bind ?_
    simp only [if_neg hkt] at h1 h2 ⊢
    exact .neg h1 (.neg h2 next)
  · obtain rfl : h₁ = h := hh
    obtain rfl : r = _ := hr
    rw [if_neg (show ¬ (n + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 1) by omega)]
    refine (More.Goes.pure _ _ _).bind ?_
    rw [if_neg (show ¬ (t.slots ≠ 0 ∧ n + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 6) by omega), if_pos (show t.slots ≠ 0 ∧ 3 ≤ n + 1 + 1 + 1 + 1 + 1 + 1 + 1 from ⟨hkt, by omega⟩)]
    refine (More.Goes.pure _ _ _).bind ?_
    simp only [if_neg hkt] at h1 h2 ⊢
    exact .neg h1 (.neg h2 next)
end MoulinMajority.Packed.CoordinatorWitness.Run
