import MoulinMajority.Sealed.Identify.Proof.SureProgram
import MoulinMajority.Sealed.Identify.Proof.SureEnd
/-! # The parts of a round before the commit point -/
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
variable {key : KeyInfo}
/-- The further fields of the reply to round n + 1. -/
def further (t : Task G) (key : KeyInfo) (h : Record G) (b : Party G → Message G) (n : ℕ) (old : Broadcast G) : Coordinator D (Broadcast G) :=
  if t.slots ≠ 0 ∧ n = 6 then (fun A => { word := h.log.word t A }) <$> oracles (call (Ora.a key.rho))
  else if t.slots ≠ 0 ∧ 3 ≤ n then pure { word := if n = 10 then h.log.clear t b else 0 } else match n with
  | 1 => pure { sid := h.salt }
  | 2 => drawn do
    let u ← given (unif (Finset (Fin 64))) fun u => #u = t.audits ∧ ∀ c ∈ u, c.val < t.candidates
    let g ← unif (Fin 40 → Fin 90112 → Bool)
    pure { audited := u.image (·.val), rows := fun i n => g (.ofNat 40 i) (.ofNat 90112 n) }
  | 3 => (fun A => { word := ofQ fun k => nth (imageOf A (after (2816 * candidateOf t old (k / 1536)) (h.log.roundingSum t))) (k % 1536) }) <$>
      oracles (call (Ora.a key.rho))
  | _ => pure {}
def viewOf (t : Task G) (h : Record G) (b : Party G → Message G) (r : Broadcast G) (n : ℕ) : View G := let v := replyTo t false b r
  if t.slots = 0 then v else { v with priv := fun j => { v.priv j with received := fun d _ => h.log.gives t (n + 1) b d j } }
/-- The messages of round n + 1. -/
def opening (dec : Reader G) (t : Task G) (c : Party G → ℕ) (s : Outgoing G (PartyState G)) (h : Record G) (w : Party G → Word G) :
    Coordinator D (Finding G ⊕ Record G × (Party G → Inner G × Option Mark)) :=
  if h.log.rounds.length = 1 then (Record.dealt t h w).elim (pure ∘ .inl) fun z => (.inr ⟨·, z.2⟩) <$> salted ⟨t, c, z.1, fun j => (z.2 j).1.1⟩
  else (·.map id (h, ·)) <$> h.opened dec t (taggers t h.log.rounds.length) (fun j => j ∉ t.signers ∧ s.step matches .commit) c w
/-- The reply, the tests, and what follows. -/
def closing (dec : Reader G) (t : Task G) (key : KeyInfo) (c : Party G → ℕ) (k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) (n : ℕ) (old : Broadcast G)
    (h : Record G) (m : Party G → Inner G × Option Mark) : Coordinator D (Finding G ⊕ PrepResult G × Record G × (Party G → Input G V)) := do
  let b (j : Party G) := (m j).1.1
  let v := viewOf t h b (← further t key h b n old) n
  let names ← if n = 3 then h.unbound t old.audited m else pure []
  if names ≠ [] then return .inl { blamed := names }
  let (h', x') ← h.wrap (taggers t n) m v
  if n = 3 ∧ ¬ (h.log.audit t old b).2 ∨ n = 2 ∧ ¬ h.log.SquaresOk t b then .inl <$> h'.disclose t c else early dec t key c (k v.broadcast v.broadcast.list) h' x'
theorem early_send (s k x) : early (D := D) dec t key c (.send s k) h x = give (taggers t h.log.rounds.length) false c x >>= fun w => opening dec t c s h w >>= fun
    | .inl f => pure (.inl f)
    | .inr y => closing dec t key c k h.log.rounds.length (h.log.rounds.getLast?.elim {} (·.2.broadcast)) y.1 y.2 := by
  rw [early]
  refine congrArg _ (funext fun x => ?_)
  rw [opening, apply_ite (fun p : Coordinator D (Finding G ⊕ Record G × (Party G → Inner G × Option Mark)) => p >>= _)]
  refine if_congr Iff.rfl (congrArg _ (funext fun y => ?_)) (congrArg _ (funext fun y => ?_))
  all_goals
    rcases y with f | ⟨h₁, y⟩
    · rfl
    unfold closing further viewOf
    dsimp only
    rw [apply_ite (fun p : Coordinator D (Broadcast G) => p >>= _), apply_ite (fun p : Coordinator D (Broadcast G) => p >>= _)]
    refine if_congr Iff.rfl rfl (if_congr Iff.rfl rfl ?_)
    rcases h.log.rounds.length with _ | _ | _ | _ | n <;> rfl
/-- The reply is formed from the messages. -/
theorem further_rule (hG : G.Ok) (hb : t.Batch) {b old} {Q : Broadcast G → Held G → St D → Prop}
    (u : ∀ r, Formed t h.salt h.log (b, viewOf t h b r h.log.rounds.length) → Q r m z) : Gives w.o (further (D := D) t key h b h.log.rounds.length old) m z Q := by
  have form (r : Broadcast G) (q : r.request = ([], [])) (a : t.slots ≠ 0 → h.log.rounds.length = 10 → r.word = h.log.clear t b) (a₁ : h.log.rounds.length = 1 → r.sid = h.salt)
      (a₂ : h.log.rounds.length = 2 → #r.audited = t.audits ∧ r.audited ⊆ range t.candidates) : Q r m z := by
    refine u r ?_
    unfold Formed viewOf
    by_cases c : t.slots = 0
    · simp only [if_pos c]; exact ⟨rfl, q, fun _ => rfl, a, a₁, a₂⟩
    · simp only [if_neg c]; exact ⟨rfl, q, fun _ => trivial, a, a₁, a₂⟩
  unfold further
  generalize h.log.rounds.length = n at form ⊢
  by_cases h1 : t.slots ≠ 0 ∧ n = 6
  · rw [if_pos h1]; exact Gives.map (Gives.oracles (fun _ => trivial) (form _ rfl (by omega) (by omega) (by omega)))
  rw [if_neg h1]
  by_cases h2 : t.slots ≠ 0 ∧ 3 ≤ n
  · rw [if_pos h2]; exact form _ rfl (fun _ e => if_pos e) (by omega) (by omega)
  rw [if_neg h2]
  have no : t.slots ≠ 0 → n ≠ 10 := fun hk e => h2 ⟨hk, by omega⟩
  rcases n with _ | _ | _ | _ | n
  · exact form _ rfl nofun nofun nofun
  · exact form _ rfl nofun (fun _ => rfl) nofun
  · refine Gives.drawn fun r hr => ?_
    obtain ⟨U, hU, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨g, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    have le : t.audits ≤ 64 ∧ t.audits ≤ t.candidates := by
      obtain ⟨ok, S, key, ⟨K, k, v⟩, rfl⟩ := hb
      have := ok.2.2.2.2.1
      simp only [Task.audits, Task.candidates, Task.attempts]; split_ifs <;> omega
    have some' : ∃ x ∈ {x : Finset (Fin 64) | #x = t.audits ∧ ∀ c ∈ x, c.val < t.candidates}, x ∈ (unif (Finset (Fin 64))).support :=
      ⟨univ.map (Fin.castLEEmb le.1), ⟨by simp, fun c a => by obtain ⟨d, -, rfl⟩ := mem_map.1 a; exact d.2.trans_le le.2⟩, PMF.mem_support_uniformOfFintype _⟩
    rw [given, dif_pos some', PMF.mem_support_filter_iff] at hU
    refine form _ rfl nofun nofun fun _ => ⟨(card_image_of_injective _ Fin.val_injective).trans hU.1.1, fun c a => ?_⟩
    obtain ⟨d, a', rfl⟩ := mem_image.1 a
    exact mem_range.2 (hU.1.2 d a')
  · exact Gives.map (Gives.oracles (fun _ => trivial) (form _ rfl nofun nofun nofun))
  · exact form _ rfl (fun hk e => absurd e (no hk)) nofun nofun
/-- The test of audited seeds names no party whose seeds match their hashes. -/
theorem unbound_rule {audited : Finset ℕ} {y : Party G → Inner G × Option Mark} {σ : Party G → Fin 64 → Dig} (sub : audited ⊆ range t.candidates)
    (binds : ∀ j ∈ t.parties \ G.corrupt, h.seeds j = (places t j).map fun k => w.o (.inr (.bindSeed (σ j k) (h.nonces j) j k)))
    (shown : ∀ j ∈ t.rounders \ G.corrupt, ∀ k : Fin 64, k.1 ∈ audited → (y j).1.2.1 k = some (σ j k)) :
    ∃ names, Reading w.o (h.unbound (D := D) t audited y) names ∧ ∀ j ∈ names, j ∈ t.sortedParties ∧ j ∈ G.corrupt := by
  let ok (i : Party G) (k : Fin 64) : Bool := if i ∈ t.rounders then if k.1 ∈ audited then ((y i).1.2.1 k).elim false fun u =>
    decide ((h.seeds i)[(places t i).idxOf k]? = some (w.o (.inr (.bindSeed u (h.nonces i) i k)))) else true else true
  refine ⟨t.sortedParties.filter fun i => ∃ k, ok i k = false, (Reading.each (v := ok) fun i => ?_).bind (.pure _), fun j a => ?_⟩
  · by_cases c : i ∈ t.rounders
    · rw [if_pos c]
      refine Reading.each fun k => ?_
      simp only [ok, if_pos c]
      split_ifs
      · cases (y i).1.2.1 k
        exacts [.pure _, (Reading.point _).map _]
      · exact .pure _
    · rw [if_neg c, show ok i = fun _ => true from funext fun _ => if_neg c]; exact .pure _
  · obtain ⟨a, q⟩ := List.mem_filter.1 a
    obtain ⟨k, q⟩ := of_decide_eq_true q
    refine ⟨a, by_contra fun c => ?_⟩
    simp only [ok] at q
    split_ifs at q with c₁ c₂
    have pl : k ∈ places t j := by rw [places, if_pos c₁]; exact List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true (mem_range.1 (sub c₂))⟩
    rw [shown j (mem_sdiff.2 ⟨c₁, c⟩) k c₂, binds j (mem_sdiff.2 ⟨(mem_sort _).1 a, c⟩)] at q
    refine of_decide_eq_false q ?_
    rw [List.getElem?_map, List.getElem?_idxOf pl]; rfl
theorem wrap_reading (s : Finset (Party G)) (y : Party G → Inner G × Option Mark) (v : View G) :
    let list := only s fun j => (w.o (.inr (.hash (.part (v.priv j).received (fun i => (y i).1.2.2 j) (y j).2))) : Dig)
    Reading w.o (h.wrap (D := D) s y v) ({ h with th := w.o (.inr (.hash (.view h.th v.broadcast list))), log.rounds := h.log.rounds ++ [(fun j => (y j).1.1, v)] },
      fun j => .reply v.broadcast (v.priv j).received (fun i => (y i).1.2.2 j) (y j).2 list) := by
  intro list
  refine (Reading.each (v := list) fun j => ?_).bind ((Reading.point _).bind (.pure _))
  simp only [list, only]
  split_ifs
  exacts [.point _, .pure _]
/-- The reader reads each message from round 3 on. -/
theorem legible (hb : t.Batch) (reads : Reads D dec) {j} (hj : j ∈ t.parties) {l : List (Broadcast G)} {s k} (ne : l ≠ [])
    (e : (t.plan.party t j).after (Packed.heardOf ({} :: l)) = .send s k) (o) (σ : Fin 64 → Dig) (tags : Party G → Mac) (u : j ∉ s.echo → tags = 0) :
    let x : Inner G := ({ s.body o with seeds := fun _ => none }, fun c => ((s.body o).seeds c).map fun _ => σ c, tags)
    ∃ y ∈ dec t j l.reverse (List.ofFn (D.wire.code t j l.reverse x)), y.1 = x.1 ∧ y.2.1 = x.2.1 ∧ ∀ i ∈ t.signers.erase j, y.2.2 i = tags i := by
  obtain ⟨ok, S, key, K, rfl⟩ := hb
  have walk {E} (l : List (Broadcast G)) : ∀ {p : PreCommit G (PrepResult G)} {past}, Legible D dec (.batch S key K) j E p past →
      p.after (Packed.heardOf l) = .send s k → Legible D dec (.batch S key K) j E (.send s k) (l.reverse ++ past) := by
    induction l with
    | nil => exact fun a q => by rwa [show Packed.heardOf [] = [] from rfl, PartySteps.after_nil] at q ▸ a
    | cons r l ih =>
      intro p past a q
      obtain ⟨s', k', rfl⟩ := PartySteps.eq_fly_of_after (r, r.list) q
      simpa using ih (a.2 r r.list) q
  obtain ⟨r, l, rfl⟩ := List.exists_cons_of_ne_nil ne
  obtain ⟨s₁, k₁, e₁⟩ := PartySteps.eq_fly_of_after (({} : Broadcast G), 0) e
  rw [e₁] at e
  obtain ⟨s₂, k₂, e₂⟩ := PartySteps.eq_fly_of_after (r, r.list) (show (k₁ {} 0).after _ = _ from e)
  have e₃ : (k₂ r r.list).after (Packed.heardOf l) = .send s k := by
    have : (k₁ {} 0).after ((r, r.list) :: Packed.heardOf l) = .send s k := e
    rwa [e₂] at this
  rw [List.reverse_cons]
  exact (walk l (reads S key K j ok hj s₁ k₁ s₂ k₂ e₁ e₂ r r.list) e₃).1 o σ tags u
end MoulinMajority.Sealed.Identify.Sure
