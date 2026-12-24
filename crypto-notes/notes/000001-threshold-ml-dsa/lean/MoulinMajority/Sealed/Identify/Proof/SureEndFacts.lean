import MoulinMajority.Sealed.Identify.Proof.SureOpen
import MoulinMajority.Proof.CallFlowBlind
import MoulinMajority.Proof.Blame.EarlyEnd
/-! # Disclosures and the replay: facts -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {e : Seat G} {dec : Reader G} {c : Party G → ℕ}
theorem along_later {O Q : Type} {R : Q → Type} {P : ℕ → Outgoing G O → Prop} {E : ℕ → β → Prop} {p : PartySteps G O Q R β} {n γ s k}
    (h : Along P E n p) (u : p.after γ = .send s k) : P (n + γ.length) s := by
  induction γ generalizing p n with
  | nil => rw [PartySteps.after_nil] at u; subst u; exact h.1
  | cons r l ih =>
    obtain ⟨s', k', rfl⟩ := PartySteps.eq_fly_of_after r u
    have := ih (h.2 r.1 r.2) u
    rwa [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm] 
theorem flat_length (l : List Dig) : (l.flatMap List.ofFn).length = 64 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_ofFn, List.length_cons]; omega
theorem piece_flat (l : List Dig) (n : ℕ) (u : n < l.length) : piece (l.flatMap List.ofFn) n = l[n] := by
  induction l generalizing n with
  | nil => cases u
  | cons a l ih =>
    funext k
    rw [piece, List.flatMap_cons]
    cases n with
    | zero => rw [List.getD_append _ _ _ _ (by rw [List.length_ofFn]; omega), Nat.mul_zero, Nat.zero_add, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact k.2), List.getElem_ofFn]; rfl
    | succ n =>
      rw [List.getD_append_right _ _ _ _ (by rw [List.length_ofFn]; omega), List.length_ofFn, show 64 * (n + 1) + k - 64 = 64 * n + k by omega]
      exact congrFun (ih n (by simpa using u)) k
theorem piece_seed {A B : Type} [DecidableEq A] {l : List A} (f : A → Dig) (k : List B) (g : B → Dig) {a} (u : a ∈ l) :
    piece (disclosure (l.map f) (k.map g)) (l.idxOf a) = f a := by
  have lt := List.idxOf_lt_length_of_mem u
  rw [disclosure, piece_flat _ _ (by simp; omega), List.getElem_append_left (by simpa using lt), List.getElem_map, List.getElem_idxOf]
theorem piece_key {A B : Type} [DecidableEq B] (l : List A) (f : A → Dig) {k : List B} (g : B → Dig) {b} (u : b ∈ k) :
    piece (disclosure (l.map f) (k.map g)) (l.length + k.idxOf b) = g b := by
  have lt := List.idxOf_lt_length_of_mem u
  rw [disclosure, piece_flat _ _ (by simp; omega), List.getElem_append_right (by simp)]
  simp only [List.length_map, Nat.add_sub_cancel_left, List.getElem_map, List.getElem_idxOf]
theorem mem_partners {i j : Party G} : j ∈ partners t i ↔ (j ≠ i ∧ j ∈ t.parties) ∧ (t.slots ≠ 0 ∨ i ∈ t.dealers ∨ j ∈ t.dealers) := by
  simp only [partners, others, List.mem_filter, mem_sort, mem_erase, decide_eq_true_eq]
theorem partners_of (hb : t.Batch) {i j : Party G} (u : j ∈ t.partners i) : j ∈ partners t i := by
  have d : ∀ k ∈ t.dealers, k ∈ t.parties := fun k u => dealers_sub (by obtain ⟨-, _, _, _, rfl⟩ := hb; rfl) (List.mem_toFinset.2 u)
  unfold Task.partners at u
  rw [mem_partners]
  split_ifs at u with c
  · rw [Task.receiverList, hb.new, sort_empty, List.append_nil, Task.partyList, (sort_nodup _ _).mem_erase_iff, mem_sort] at u
    exact ⟨u, c.elim (fun c => .inr (.inl c)) .inl⟩
  · have ne : j ≠ i := fun e => c (.inl (e ▸ List.mem_of_mem_erase u))
    exact ⟨⟨ne, d j (List.mem_of_mem_erase u)⟩, .inr (.inr (List.mem_of_mem_erase u))⟩
theorem cands_le (hb : t.Batch) : t.candidates ≤ 64 := by
  have K : t.attempts ≤ 32 := by obtain ⟨ok, S, key, K, rfl⟩ := hb; exact ok.2.2.2.2.1
  unfold Task.candidates Task.audits; split_ifs <;> omega
theorem mem_places {i : Party G} {k : Fin 64} : k ∈ places t i ↔ i ∈ t.rounders ∧ k.1 < t.candidates := by
  unfold places; split_ifs with c <;> simp [c]
/-- A message does not read the private part of a later reply. -/
theorem body_keep (hG : G.Ok) (hb : t.Batch) {i : Party G} {l : List (Broadcast G)} {s k} (u : (t.plan.party t i).after (l.map fun r => (r, r.list)) = .send s k)
    {N : ℕ} (hN : l.length ≤ N) (two : 2 ≤ N) (κ d old new) : s.body ⟨κ, t.receives N old new, d⟩ = s.body ⟨κ, old, d⟩ := by
  by_cases hk : t.slots = 0
  · rw [Task.hands_plain hk, if_neg (by omega)]
  have ok : Packed.Ok t := ⟨hG, hb.1, hk⟩
  let y : Transcript G := ⟨t, l.reverse⟩
  have g : y.gots = l.map fun r => (r, r.list) := by simp [y, Transcript.gots]
  have n : y.past.length = l.length := List.length_reverse
  obtain ⟨s1, s2, s3⟩ := Packed.stages G t ok t.plan i y rfl
  rw [n, g] at s1 s2 s3
  have go : Packed.Goes t y.reply (min l.length 17) := by
    by_contra e; cases (s3 e).symm.trans u
  have lt : l.length < 18 := by
    by_contra e
    have := (s2 (by omega) (by rwa [min_eq_right (by omega)] at go)).1.symm.trans u
    split at this <;> cases this
  rw [min_eq_left (by omega)] at go
  obtain ⟨k', h'⟩ := (s1 lt go).1
  rw [(PartySteps.send.inj (u.symm.trans h')).1]
  exact Packed.causal G t ok y.reply i _ _ _ go rfl (fun _ => rfl) fun b x hx =>
    Packed.hands_keep hk (.inl (lt_of_lt_of_le hx (Packed.place_le_of (by omega)))) _ _ _
/-- The first round in which the replay on o differs. -/
def differs (t : Task G) (h : Record G) (o : PartyState G) (i : Party G) : ℕ := (List.zipWith (fun s y => s.body o ≠ y.1 i)
  (replayed (t.plan.party t i) (h.log.rounds.map (·.2.broadcast))) h.log.rounds).tail.findIdx id
theorem differs_honest (hG : G.Ok) (hb : t.Batch) (tied : Tied w t h e c m z) (three : 3 ≤ h.log.rounds.length) {j} (hj : j ∈ t.parties \ G.corrupt) {s k}
    (hs : (t.plan.party t j).after h.log.gots.dropLast = .send s k) {κ d} (hκ : ∀ i ∈ partners t j, κ i = streams w j h.rid i)
    (hd : ∀ k ∈ places t j, d k = dithered w (seeds w j (e.source j) e.first k) h.rid h.salt j k) :
    differs t h ⟨κ, h.log.rounds.zipIdx.foldl (fun x y => t.receives y.2 x (y.1.2.priv j).received) 0, nth d⟩ j + 1 = h.log.rounds.length := by
  obtain ⟨l, y, el⟩ := (List.eq_nil_or_concat' h.log.rounds).resolve_left (by intro u; rw [u] at three; cases three)
  have len : h.log.rounds.length = l.length + 1 := by simp [el]
  have g : h.log.gots.dropLast = (l.map (·.2.broadcast)).map fun r => (r, r.list) := by simp [RoundLog.gots, el]
  have rp : replayed (t.plan.party t j) (h.log.rounds.map (·.2.broadcast)) = (t.plan.party t j).sent h.log.gots.dropLast := by
    rw [el, List.map_append, List.map_singleton, replayed_eq (g ▸ hs), ← g]
  have sl : ((t.plan.party t j).sent h.log.gots.dropLast).length = l.length + 1 := by
    rw [PartySteps.length_sent_of_fly hs, g]; simp
  have co (L : List Prop) : (L >>= fun a => pure (decide a) : List Bool) = L.map fun a => decide a := List.flatMap_pure_eq_map ..
  rw [differs, rp]
  erw [co]
  rw [List.findIdx_eq_length.2 fun x hx => ?_]
  · simp only [List.length_tail, List.length_zipWith, List.length_map, sl, len, min_self]; omega
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hp
  rw [List.getElem?_tail] at hn
  obtain ⟨s', y', h1, h2, rfl⟩ := List.getElem?_zipWith_eq_some.1 hn
  obtain ⟨le, k', hk'⟩ := PartySteps.sent_get.1 h1
  have le' : n + 1 ≤ l.length := by simpa [g] using le
  have tk : h.log.gots.dropLast.take (n + 1) = h.log.gots.take (n + 1) := by
    rw [List.dropLast_eq_take, List.take_take, min_eq_left (by simp [RoundLog.gots, len]; omega)]
  have sent := tied.sent j hj (n + 1) y' s' k' (by omega) h2 (tk ▸ hk')
  have form : h.log.gots.dropLast.take (n + 1) = ((l.map (·.2.broadcast)).take (n + 1)).map fun r => (r, r.list) := by rw [g, List.map_take]
  rw [id, sent, decide_eq_false_iff_not, not_not]
  have fold : h.log.rounds.zipIdx.foldl (fun x y => t.receives y.2 x (y.1.2.priv j).received) 0 =
      t.receives l.length (own w t h e j).received (y.2.priv j).received := by
    simp only [own, el, List.dropLast_concat, List.zipIdx_append, List.foldl_append, List.zipIdx_singleton, List.foldl_cons, List.foldl_nil, zero_add]
  rw [fold, body_keep hG hb (form ▸ hk') (by simp) (by omega)]
  refine ByteBlame.Road.blind_keys hG hb.1 hk' (fun i hi u _ => by rw [show (own w t h e j).streams = streams w j h.rid from rfl, ← hκ i (partners_of hb hi)]; exact ⟨rfl, rfl⟩) rfl
    fun x hx hr => ?_
  have lt : x < 64 := hx.trans_le (cands_le hb)
  simp only [own, if_pos (And.intro three hr), nth, dif_pos lt]
  exact hd _ (mem_places.2 ⟨hr, hx⟩)
end MoulinMajority.Sealed.Identify.Sure
