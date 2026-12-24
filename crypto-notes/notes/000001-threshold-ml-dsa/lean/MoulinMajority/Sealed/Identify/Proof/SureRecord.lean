import MoulinMajority.Sealed.Identify.Proof.SureStep
import MoulinMajority.Sealed.Identify.Proof.SureParts
/-! # The record after one more round -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt needsAt)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {e : Seat G} {dec : Reader G} {c : Party G → ℕ}
open MoulinMajority.Packed (heardOf)
variable {h' : Record G} {e' : Seat G} {j : Party G} {y y' : (Party G → Message G) × View G} {l : List ((Party G → Message G) × View G)}
theorem gots_as_heard (h : Record G) : h.log.gots = heardOf (h.log.rounds.map (·.2.broadcast)) := by simp [RoundLog.gots, heardOf]
theorem gots_take (h : Record G) (n : ℕ) : h.log.gots.take n = heardOf ((h.log.rounds.map (·.2.broadcast)).take n) := by simp [RoundLog.gots, heardOf, List.map_take, Function.comp_def]
theorem gots_drop (h : Record G) : h.log.gots.dropLast = heardOf (h.log.rounds.dropLast.map (·.2.broadcast)) := by simp [RoundLog.gots, heardOf, List.map_dropLast, Function.comp_def]
theorem length_gots (h : Record G) : h.log.gots.length = h.log.rounds.length := by simp [RoundLog.gots]
/-- The record h' has one more round than h. -/
structure Step (h h' : Record G) (e e' : Seat G) (y' : (Party G → Message G) × View G) : Prop where
  (rounds : h'.log.rounds = h.log.rounds ++ [y']) (rid : h'.rid = h.rid) (salt : h'.salt = h.salt) (nonces : h'.nonces = h.nonces) (seeds : h'.seeds = h.seeds)
  (keys : h'.keys = h.keys) (source : e'.source = e.source) (first : e'.first = e.first) (old : e'.old = h.th)
theorem Step.gots (s : Step h h' e e' y') : h'.log.gots.dropLast = h.log.gots ∧ h'.log.gots = h.log.gots ++ [(y'.2.broadcast, y'.2.broadcast.list)] := by
  simp [RoundLog.gots, s.rounds]
theorem Step.past (s : Step h h' e e' y') (ne : h.log.rounds ≠ []) : h'.past.tail = h.past := by
  simp [Record.past, s.rounds, List.tail_append_of_ne_nil ne]
theorem past_last (el : h.log.rounds = l ++ [y]) (ne : l ≠ []) : h.past = y.2.broadcast :: h.past.tail ∧ h.past.length = l.length := by
  obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil ne
  simp [Record.past, el]
theorem own_step (s : Step h h' e e' y') (el : h.log.rounds = l ++ [y]) : own w t h' e' j = ⟨streams w j h.rid, t.receives l.length (own w t h e j).received (y.2.priv j).received,
    if 2 ≤ h.log.rounds.length ∧ j ∈ t.rounders then nth fun k : Fin 64 => dithered w (seeds w j (e.source j) e.first k) h.rid h.salt j k else 0⟩ := by
  simp only [own, s.rounds, s.rid, s.salt, s.source, s.first, el, List.dropLast_concat, List.zipIdx_append, List.foldl_append, List.zipIdx_singleton, List.foldl_cons,
    List.foldl_nil, zero_add, List.length_append, List.length_singleton, show 3 ≤ l.length + 1 + 1 ↔ 2 ≤ l.length + 1 by omega]
/-- Earlier messages stay those of the steps on what the party holds. -/
theorem body_step (hG : G.Ok) (hb : t.Batch) (s : Step h h' e e' y') (el : h.log.rounds = l ++ [y]) {n u k} (n1 : 1 ≤ n) (lt : n < h.log.rounds.length)
    (go : (t.plan.party t j).after (h.log.gots.take n) = .send u k) : u.body (own w t h e j) = u.body (own w t h' e' j) := by
  have len : h.log.rounds.length = l.length + 1 := by simp [el]
  rw [gots_take] at go
  have ln : ((h.log.rounds.map (·.2.broadcast)).take n).length = n := by simp; omega
  rw [own_step s el]
  refine sight hG hb go (by omega) rfl (fun two => ⟨?_, fun hk => ?_⟩) fun hk b x lx => ?_
  · simp only [own, show 3 ≤ h.log.rounds.length by omega, show 2 ≤ h.log.rounds.length by omega]
  · dsimp only; rw [Task.hands_plain hk, if_neg (by omega)]
  · dsimp only; rw [Packed.hands_keep hk (.inl (lt_of_lt_of_le lx (Packed.place_le_of (by omega))))]
/-- The message as the coordinator reads it, with dithers for its seeds. -/
theorem read_back (hb : t.Batch) {u : Outgoing G (PartyState G)} (dry : Dry t j u.body) (three : 3 ≤ h'.log.rounds.length) {x : Inner G}
    (e₁ : x.1 = { u.body (own w t h' e' j) with seeds := fun _ => none })
    (e₂ : x.2.1 = fun k : Fin 64 => ((u.body (own w t h' e' j)).seeds k).map fun _ => seeds w j (e'.source j) e'.first k) :
    { x.1 with seeds := fun k => if v : k < 64 then (x.2.1 ⟨k, v⟩).map fun σ => dithered w σ h'.rid h'.salt j ⟨k, v⟩ else none } = u.body (own w t h' e' j) := by
  rw [e₁, e₂]
  have : (fun k => if v : k < 64 then (((u.body (own w t h' e' j)).seeds k).map fun _ => seeds w j (e'.source j) e'.first ⟨k, v⟩).map
      fun σ => dithered w σ h'.rid h'.salt j ⟨k, v⟩ else none) = (u.body (own w t h' e' j)).seeds := by
    funext k
    rcases q : (u.body (own w t h' e' j)).seeds k with _ | d
    · split_ifs <;> rfl
    obtain ⟨d1, d2, d3⟩ := dry.1 _ k d q
    have lt : k < 64 := lt_of_lt_of_le d3 (cands_le hb)
    rw [dif_pos lt, d1]
    simp [own, three, d2, nth, lt]
  dsimp only
  rw [this]
theorem formed_step {salt} (hf : ∀ n x, 1 ≤ n → h.log.rounds[n]? = some x → Formed t salt { rounds := h.log.rounds.take n } x) (s : h'.log.rounds = h.log.rounds ++ [y'])
    (f : Formed t salt h.log y') :
    ∀ n x, 1 ≤ n → h'.log.rounds[n]? = some x → Formed t salt { rounds := h'.log.rounds.take n } x := by
  intro n x n1 hx
  rw [s] at hx ⊢
  rcases lt_trichotomy n h.log.rounds.length with a | rfl | a
  · rw [List.getElem?_append_left a] at hx
    rw [List.take_append_of_le_length a.le]; exact hf n x n1 hx
  · rw [List.getElem?_concat_length] at hx
    cases hx
    rw [List.take_left']
    exacts [f, rfl]
  · rw [List.getElem?_eq_none (by simp; omega)] at hx; cases hx
end MoulinMajority.Sealed.Identify.Sure
