import ExactSeeds.Shares.Witness.ControlsPlay
/-! # A run that waits for its round of approval

Three holders share a key, holder 0 is corrupt, and a round of approval comes first. A short program makes one batch and starts a run at
holder 2, with the approvers 0 and 1. No application has approved the message, and holder 1 starts nothing. This file follows the program
up to the test of MACs at holder 2, for all parties that keep the rules on items and runs. -/
noncomputable section
namespace ExactSeeds.Shares.Witness
open Classical Finset Function Common Engine
open Protocol (State Local MayJoin MayStart Started partsOf newOf)
open Choices (St put)

/-! ## The order of acts over other parties -/

section Over
variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} (W : World)
variable (G ρ) in
/-- Parties in the world `W`, on the state of the rules and values. -/
abbrev Parties := G.Side ρ (W.Q ⊕ G.Hash) (Two W.R Hash.Ans) (State Γ.N (Held ρ))
variable (G) in
/-- The hash, as the parties call it. -/
def hashIn (x : Bytes) : Prog (W.Q ⊕ G.Hash) (Two W.R Hash.Ans) Out :=
  (W.hash x).via fun y => call (R := Two W.R (Hash.Ans (G := G))) (Sum.inl y)
/-- The order of acts over the parties `side`. -/
def actsOver (pk : Online.Key) (side : Parties G ρ W) :=
  front (fun y : W.Q => call (R := Two W.R (Hash.Ans (G := G))) (Sum.inl y)) (fun z => call (R := Two W.R Hash.Ans) (Sum.inr z))
    (hashIn G W) pk side
/-- A program against them, with the last memory and the last state of the rules and values. -/
def endsOver {α : Type} (pk : Online.Key) (side : Parties G ρ W) (B : G.Caller ρ W α) : W.Prog (α × G.Mem ρ × State Γ.N (Held ρ)) :=
  aside G.uniform (B.serve (actsOver W pk side) (Mem.start G ρ, State.start (Held.empty ρ)))
/-- Over the parties of the statement this is the run of the game. -/
theorem ends_eq {α : Type} (C cap a s hid) (B : G.Caller ρ W α) :
    ends ρ W C cap a s hid B = endsOver W (a, image a.2 s) (parties ρ C cap (hashIn G W) a s hid) B := rfl
def asks (y : G.Ask ρ) : G.Caller ρ W (G.Answer ρ) := call (R := Two (Two W.R Hash.Ans) fun _ => G.Answer ρ) (Sum.inr y)
end Over

/-! ## The program -/

/-- Three holders, one of them corrupt, all online, two approvers, and a round of approval. -/
@[reducible] def voted (σ : Slots) : Profile where
  N := 3; f := 1; M := 3; T := 3; approvers := 2; σ := σ
  fixed := true; carry := false; fast := false; approval := true; late := false
  Opens O _ P := O ⊆ P
theorem voted_valid (σ : Slots) : (voted σ).Valid where
  online := by simp
  approvers := by simp
  meet := by simp
  fast := by simp
  approval := by simp
  late := by simp
  opens O _ := ⟨subset_rfl, fun _ _ _ _ h p p' => lt_of_lt_of_le (by rw [h]; simp) (card_le_card (subset_inter p p'))⟩
  small := by simp

variable {σ : Slots} {G : Engine (voted σ)} {ρ : Rule}
variable (G ρ) in
/-- What the program names: the known streams, the points of the corrupt holder on the key and on the batch, the message, and the
values, masks and blinds of its offer. -/
structure Picks where
  (known : G.Streams) (key points : G.H → G.Wires) (msg : Bytes) (z : ρ.Z) (mask : ZMod (2 ^ 16) → SeedEngine.Sets G.H 1 → G.One)
  (blind : ZMod (2 ^ 16) → SeedEngine.Sets G.H 1 → Fin 3 → G.H → G.Blinds)
/-- One attempt on new parts and one gate, for the online set of all holders. -/
def votedBatch : BatchReq 3 := ⟨univ, some univ, 1, 1, 1, [((0, 0), (0, 0))]⟩
namespace Picks
variable (x : Picks G ρ)
def offer : G.Offer ρ := ⟨0, x.z, 0, x.mask, x.blind⟩
/-- A run on the attempt and the gate, with the approvers 0 and 1. -/
def request : RunReq 3 := ⟨x.msg, univ, {0, 1}, [(0, 0)], [(0, 0)], false⟩
/-- The public memory after the start, the name, a join, the offer, its acceptance, the pass, and the start of the run. -/
def fixed : G.Mem ρ := { (Mem.start G ρ).name none x.key with known := some x.known }
def named : G.Mem ρ := { x.fixed with reqs := x.fixed.reqs ++ [votedBatch] }
def joined (m : G.Mem ρ) : G.Mem ρ := { m with offers := fun g => (m.offers g).filter (·.b ≠ 0) }
def offered (g : G.Dg) : G.Mem ρ := (joined (joined x.named)).offer g x.offer
def going (g : G.Dg) : G.Mem ρ := { x.offered g with digest := update (x.offered g).digest 0 (some g) }
def passed (g : G.Dg) : G.Mem ρ := { (x.going g).name (some 0) x.points with passed := update (x.going g).passed 0 True }
/-- The first view of the run with the name `g₀`, on the batch with the digest `g`. -/
def view (g g₀ : G.Dg) : G.Sight := (x.passed g).first x.request g₀
def waiting (g g₀ : G.Dg) : G.Mem ρ := { x.passed g with runs := update (fun _ => []) 2 [some (false, x.view g g₀)] }
/-- The program up to the test. It gives the digest of the batch, the name of the run and the answer to the start. -/
def opening (W : World) : G.Caller ρ W (G.Dg × G.Dg × G.Answer ρ) :=
  asks W (.fix x.known x.key) >>= fun _ => asks W (.plain (.name votedBatch)) >>= fun _ =>
  asks W (.plain (.join 1 0)) >>= fun _ => asks W (.plain (.join 2 0)) >>= fun _ => asks W (.offer x.offer) >>= fun o =>
  let g : G.Dg := match o with | .digest g => g | _ => Classical.arbitrary _
  asks W (.go g) >>= fun _ => asks W (.verdict 2 0 true x.points) >>= fun _ => asks W (.start 2 x.request) >>= fun o =>
  call (R := Two (Two W.R Hash.Ans) fun _ => G.Answer ρ) (.inl (.inr (.name ((x.passed g).naming x.request)))) >>= fun g₀ =>
  pure (g, g₀, o)

/-! ## The run -/

/-- The states of the rules after the name, a join, the acceptance of the offer, the pass, the start and the test. -/
def first (ρ : Rule) : St ρ := { (State.start (Held.empty ρ) : St ρ) with batches := [⟨votedBatch, false, false, false⟩] }
def join (st : St ρ) (i : Fin 3) : St ρ := put st i { st.party i with
  joined := update (st.party i).joined 0 (some true)
  hold := fun k y => if y ∈ partsOf votedBatch k ∧ y.1 ≠ 0 then .locked 0 else (st.party i).hold k y }
def go (st : St ρ) (h : Held ρ) : St ρ := { st with
  batches := [⟨votedBatch, true, false, false⟩], count := 1, values := h
  owner := fun y => if y ∈ partsOf votedBatch .kept then some (0, (partsOf votedBatch .kept).idxOf y) else st.owner y }
def ready (h : Held ρ) : St ρ :=
  let st := go (join (join (first ρ) 1) 2) h
  { put st 2 ((st.party 2).verdict 0 votedBatch true) with batches := [⟨votedBatch, true, false, true⟩] }
def started (h : Held ρ) : St ρ :=
  let st := ready h
  put st 2 { st.party 2 with
    ready := fun a => if a ∈ x.request.attempts then false else (st.party 2).ready a
    hold := fun k y => if k = .gate ∧ y ∈ x.request.gates then .locked (st.party 2).runs.length else (st.party 2).hold k y
    runs := (st.party 2).runs ++ [⟨x.request, false, [], true⟩] }
def admitted (h : Held ρ) : St ρ :=
  let st := x.started h
  put st 2 { st.party 2 with
    runs := (st.party 2).runs.set 0 ⟨x.request, true, [], true⟩, tokens := (x.msg, univ, {0, 1}) :: (st.party 2).tokens }
/-- In the last state no holder approves a message, holder 1 has started no run, no attempt has settled and no message is signed. -/
theorem admitted_unsigned (h : Held ρ) : (∀ j, ((x.admitted h).party j).approves = []) ∧ ((x.admitted h).party 1).runs = [] ∧
    (∀ y, (x.admitted h).settled y = none) ∧ (x.admitted h).signed = [] :=
  ⟨fun j => by fin_cases j <;> simp [admitted, started, ready, go, join, first, put, Local.verdict, State.start],
    by simp [admitted, started, ready, go, join, first, put, State.start], fun _ => rfl, rfl⟩

variable {W : World} {cap : ℕ} {a : Rho × Mat} {s : Pair} {side : Parties G ρ W} (pk : Online.Key)
variable (cap a s side) in
/-- The parties keep the rules on items and runs, with holder 0 corrupt, and their MACs change no state. -/
structure Orderly : Prop where
  rules : side.rules = memory (G := G) ρ {0} cap (hashIn G W) a s
  macs : ∀ m i u st, ∃ y, side.macs m i u st = pure (y, st)
variable (k : Orderly cap a s side)
include k
theorem acts_join (m : G.Mem ρ) {st : St ρ} {i : Fin 3} (n : i ≠ 0) (b : st.batches = [⟨votedBatch, false, false, false⟩])
    (h : (st.party i).joined 0 = none) : actsOver W pk side (.inr (.plain (.join i 0))) (m, st) = pure (.plain .done, joined m, join st i) := by
  simp only [actsOver, front, k.rules, memory, Protocol.host, b, List.getElem?_cons_zero]
  rw [if_pos ⟨by simpa, mem_univ _, by simp [votedBatch], h, by simp [votedBatch],
    fun k => by cases k <;> simp [partsOf, newOf, votedBatch]⟩]
  simp only [join, put, b]; rfl
theorem acts_go (cp : 1 ≤ cap) (g : G.Dg) : Leaves (fun r => ∃ h, r = (.plain .done, x.going g, go (join (join (first ρ) 1) 2) h))
    (actsOver W pk side (.inr (.go g)) (x.offered g, join (join (first ρ) 1) 2)) := by
  have o : (x.offered g).offers g = some x.offer := by simp only [offered, Mem.offer, update_self]
  have b : (join (join (first ρ) 1) 2).batches[x.offer.b]? = some ⟨votedBatch, false, false, false⟩ := rfl
  simp only [actsOver, front, k.rules, memory, Protocol.host, o, b]
  rw [if_pos ⟨trivial, by simp [votedBatch], fun j _ n => by fin_cases j <;> simp_all [join, put, offer], cp, fun _ _ => by simp [offer]⟩,
    bind_assoc]
  exact leaves_bind (leaves_all (fun _ => trivial) _) fun h _ => ⟨h, rfl⟩
theorem acts_pass (g : G.Dg) (h : Held ρ) : actsOver W pk side (.inr (.verdict 2 0 true x.points))
    (x.going g, go (join (join (first ρ) 1) 2) h) = pure (.plain .done, x.passed g, ready h) := by
  have b : (go (join (join (first ρ) 1) 2) h).batches[0]? = some ⟨votedBatch, true, false, false⟩ := rfl
  simp only [actsOver, front, k.rules, memory, Protocol.host, b]
  rw [if_pos ⟨by simp, by simp [go, join, put], by simp⟩, pure_bind]
  exact congrArg (fun m => pure (Answer.plain .done, m, ready h)) (if_pos ⟨trivial, id⟩)
theorem rules_start (h : Held ρ) : side.rules (.start 2 x.request) (ready h) = pure (.done, x.started h) := by
  simp only [k.rules, memory]
  rw [if_pos ⟨by simp, mem_univ _, by simp [request], subset_univ _, by simp [request], by simp [request], by simp [request],
    by simp [request], by simp [request], by simp [request, ready, put, Local.verdict, votedBatch],
    by simp [request, ready, put, Local.verdict, votedBatch, partsOf, newOf],
    ⟨univ, subset_rfl, by simp [request, State.From, ready, votedBatch]⟩, by simp [request], by simp [request]⟩]
  exact if_neg fun e => by simp [request] at e
theorem rules_approved (h : Held ρ) : side.rules (.approved 2 0) (x.started h) = pure (.done, x.admitted h) := by
  have r : ((x.started h).party 2).runs[0]? = some ⟨x.request, false, [], true⟩ := by
    simp [started, ready, go, join, first, put, Local.verdict, State.start]
  simp only [k.rules, memory, r]
  refine if_neg fun e => ?_
  simpa [started, ready, go, join, first, put, State.start] using e 1 (by simp [request]) (by simp)
theorem acts_start (l : 1 ≤ G.most) (g : G.Dg) (h : Held ρ) (T) :
    Leaves (fun r => ∃ g₀ y, r.2 (.name ((x.passed g).naming x.request)) = some g₀ ∧ r.1 = (.macs y, x.waiting g g₀, x.started h))
      ((actsOver W pk side (.inr (.start 2 x.request)) (x.passed g, ready h)).serve (keeps G.uniform) T) := by
  simp only [actsOver, front, x.rules_start k]
  rw [if_pos ⟨l, l, by simp [request]⟩]
  simp only [pure_bind, show x.request.again = false from rfl, Bool.not_false, and_self, if_true, serve_seq, serve_call, keeps]
  have next (v T') (e : T' (.name ((x.passed g).naming x.request)) = some v) : Leaves (fun r => ∃ g₀ y,
      r.2 (.name ((x.passed g).naming x.request)) = some g₀ ∧ r.1 = (Answer.macs y, x.waiting g g₀, x.started h))
      (((fun y => (Answer.macs (ρ := ρ) y.1, x.waiting g v, y.2)) <$> side.macs (x.waiting g v) 2 (x.view g v) (x.started h)).serve
        (keeps G.uniform) T') := by
    obtain ⟨y, e'⟩ := k.macs (x.waiting g v) 2 (x.view g v) (x.started h)
    rw [e']; exact ⟨v, y, e, rfl⟩
  split
  · rename_i v e
    exact next v T e
  · exact fun v => next v _ (update_self (Hash.name ((x.passed g).naming x.request)) (some v) T :)
/-- **The run reaches the test.** Whatever the draws and the oracle give, holder 2 waits for its sum of MACs on the first view. -/
theorem opening_waits (l : 1 ≤ G.most) (cp : 1 ≤ cap) {α : Type} {P} {f : _ → G.Caller ρ W α}
    (next : ∀ g g₀ o h T, Goes (actsOver W pk side) (keeps G.uniform) P (f (g, g₀, o)) (x.waiting g g₀, x.started h) T) (T) :
    Goes (actsOver W pk side) (keeps G.uniform) P (x.opening W >>= f) (Mem.start G ρ, State.start (Held.empty ρ)) T := by
  simp only [opening, asks, bind_assoc, pure_bind]
  refine .plain (y := .plain .done) (s' := (x.fixed, State.start (Held.empty ρ))) (by simp only [actsOver, front]; exact if_pos rfl) ?_
  refine .plain (y := .plain .done) (s' := (x.named, first ρ)) (by simp only [actsOver, front, k.rules]; rfl) ?_
  refine .plain (acts_join pk k _ (by simp) rfl rfl) (.plain (acts_join pk k _ (by simp) rfl (by simp [join, put]; rfl)) ?_)
  refine .step (leaves_served (P := fun r => ∃ g, r = (.digest g, x.offered g, join (join (first ρ) 1) 2)) ?_ _ _) ?_
  · simp only [actsOver, front]
    rw [if_neg (by simp [joined, named, fixed])]
    exact fun g => ⟨g, rfl⟩
  rintro ⟨_, T⟩ ⟨g, rfl⟩
  refine .step (leaves_served (x.acts_go pk k cp g) _ _) ?_
  rintro ⟨_, T⟩ ⟨h, rfl⟩
  refine .plain (x.acts_pass pk k g h) (.step (x.acts_start pk k l g h T) ?_)
  rintro ⟨_, T⟩ ⟨g₀, y, e, rfl⟩
  refine .step (P' := fun r => r = ((g₀, x.waiting g g₀, x.started h), T)) ?_ ?_
  · simp only [actsOver, front, serve_map, serve_call, keeps]
    rw [show T (.name ((x.passed g).naming x.request)) = some g₀ from e]; rfl
  rintro _ rfl
  exact next ..
end Picks
end ExactSeeds.Shares.Witness
