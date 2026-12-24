import ExactSeeds.SlotRuns.Witness.ControlsPlayTop
import ExactSeeds.Shares.Witness.ControlsPlay
/-! # Short programs among four holders: the batch and the start of a run

Four holders share a key, all are online, and holder 0 is corrupt. A program makes one batch with one attempt and one gate, and then starts
runs on it. This file follows the public memory and the state of the rules through these acts. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness
open Classical Finset Function Common Engine
open Protocol (State Local MayJoin MayStart Started partsOf newOf)
open Shares.Witness (leaves_bind leaves_all leaves_served Goes)

/-- Four holders, one of them corrupt, all online, two approvers and the short schedule, with or without a round of approval. -/
@[reducible] def four (σ : Slots) (approval : Bool) : Profile where
  N := 4; f := 1; M := 4; T := 4; approvers := 2; σ := σ
  fixed := true; carry := false; fast := true; approval := approval; late := false
  Opens O _ P := O ⊆ P
theorem four_valid (σ : Slots) (approval : Bool) : (four σ approval).Valid where
  online := by simp
  approvers := by simp
  meet := by simp
  fast := by simp
  approval := by simp
  late := by simp
  opens O _ := ⟨subset_rfl, fun _ _ _ _ h p p' => lt_of_lt_of_le (by rw [h]; simp) (card_le_card (subset_inter p p'))⟩
  small := by simp

/-- One call at the head of a program counts once, if it is of the counted kind. -/
theorem calls_step {Q α : Type} {R : Q → Type} {p : Q → Bool} {x : Q} {k : R x → Prog Q R α} {m : ℕ} (h : Nat.ble (p x).toNat m = true)
    (h' : ∀ r, (k r).Calls p (m - (p x).toNat)) : (call x >>= k).Calls p m := ⟨Nat.le_of_ble_eq_true h, h'⟩

section Run
variable {Γ : Profile} {G : Engine Γ} (ρ : Rule) (W : World) (C : Finset G.H) (cap : ℕ) (a : Rho × Mat) (s : Pair) (hid : G.Streams)
/-- The order of acts over the parties, with the hidden streams `hid`. -/
def acts :=
  let up (y : W.Q) := call (R := Two W.R (Hash.Ans (G := G))) (Sum.inl y)
  let hash (x : Bytes) := (W.hash x).via up
  front up (fun z => call (R := Two W.R Hash.Ans) (Sum.inr z)) hash (a, image a.2 s) (parties ρ C cap hash a s hid)
/-- A program against the parties, with the last memory and the last state of the rules and values. -/
def ends {α : Type} (B : G.Caller ρ W α) : W.Prog (α × G.Mem ρ × State Γ.N (Held ρ)) :=
  aside G.uniform (B.serve (acts ρ W C cap a s hid) (Mem.start G ρ, State.start (Held.empty ρ)))
/-- The game shows a part of this. -/
theorem onShares_eq {α : Type} (B : G.Caller ρ W α) : G.onShares ρ W C cap a s B =
    sample (unif G.Streams) >>= fun hid => (fun y => (y.1, y.2.2.signed, y.2.2.given)) <$> ends ρ W C cap a s hid B := by
  simp only [onShares, ends, aside, serve_map, Functor.map_map]; rfl
end Run

variable {σ : Slots} {ap : Bool} {G : Engine (four σ ap)} {ρ : Rule}
variable (G ρ) in
/-- What a program names: the known streams, the points of the corrupt holder on the key and on the batch, the message, the values, masks
and blinds of its offer, and the slots of its run. -/
structure Choices where
  (known : G.Streams) (key points : G.H → G.Wires) (msg : Bytes) (z : ρ.Z) (mask : ZMod (2 ^ 16) → SeedEngine.Sets G.H 1 → G.One)
  (blind : ZMod (2 ^ 16) → SeedEngine.Sets G.H 1 → Fin 3 → G.H → G.Blinds) (plan : G.Plan)
/-- One attempt on new parts, and one gate. -/
def oneBatch : BatchReq 4 := ⟨univ, some univ, 1, 1, 1, [((0, 0), (0, 0))]⟩
namespace Choices
variable (x : Choices G ρ)
def offer : G.Offer ρ := ⟨0, x.z, 0, x.mask, x.blind⟩
/-- A run on the attempt and the gate, with the approvers 0 and 1. -/
def request : RunReq 4 := ⟨x.msg, univ, {0, 1}, [(0, 0)], [(0, 0)], false⟩
/-- The public memory after the start, the name, a join, the offer, its acceptance, and the pass. -/
def fixed : G.Mem ρ := { (Mem.start G ρ).name none x.key with known := some x.known }
def named : G.Mem ρ := { x.fixed with reqs := x.fixed.reqs ++ [oneBatch] }
def joined (m : G.Mem ρ) : G.Mem ρ := { m with offers := fun g => (m.offers g).filter (·.b ≠ 0) }
def offered (g : G.Dg) : G.Mem ρ := (joined (joined (joined x.named))).offer g x.offer
def going (g : G.Dg) : G.Mem ρ := { x.offered g with digest := update (x.offered g).digest 0 (some g) }
def passed (g : G.Dg) : G.Mem ρ := { (x.going g).name (some 0) x.points with passed := update (x.going g).passed 0 True }
/-- The first view of the run, for the digest `g` of the batch and the name `g₀` of the run. -/
def view (g g₀ : G.Dg) : G.Sight := (x.passed g).first x.request x.plan g₀
/-- The points for bundles in the answers `o`, and those that the honest code gives holder 0. -/
def packets (pk : Online.Key) (g g₀ : G.Dg) (o : G.H → G.Answer ρ) (j : G.H) : G.Packet :=
  if j = 0 then (message pk.1.2 pk.2 ((x.passed g).named 0) (x.passed g).streams (x.view g g₀) 0).2.2
  else match o j with | .sent y => y.2.2 | _ => 0

variable (W : World)
def ask (y : G.Ask ρ) : G.Caller ρ W (G.Answer ρ) := call (R := Two (Two W.R Hash.Ans) fun _ => G.Answer ρ) (Sum.inr y)
/-- The call of `H'` on the name of the run. -/
def naming (g : G.Dg) : G.Caller ρ W G.Dg :=
  call (R := Two (Two W.R Hash.Ans) fun _ => G.Answer ρ) (.inl (.inr (.name ((x.passed g).naming x.request x.plan))))
/-- The known streams and the batch, and then the program `k` on the digest of the batch. -/
def prepare {α : Type} (k : G.Dg → G.Caller ρ W α) : G.Caller ρ W α :=
  ask W (.fix x.known x.key) >>= fun _ => ask W (.plain (.name oneBatch)) >>= fun _ => ask W (.plain (.join 1 0)) >>= fun _ =>
  ask W (.plain (.join 2 0)) >>= fun _ => ask W (.plain (.join 3 0)) >>= fun _ => ask W (.offer x.offer) >>= fun o =>
  let g : G.Dg := match o with | .digest g => g | _ => Classical.arbitrary _
  ask W (.go g) >>= fun _ => ask W (.verdict 1 0 true x.points) >>= fun _ => ask W (.verdict 2 0 true x.points) >>= fun _ =>
  ask W (.verdict 3 0 true x.points) >>= fun _ => k g

abbrev St (ρ : Rule) := State 4 (Held ρ)
def put (st : St ρ) (i : Fin 4) (p : Local 4) : St ρ := { st with party := update st.party i p }
/-- The states of the rules after the name, a join, the acceptance of the offer, a pass and a start. -/
def first (ρ : Rule) : St ρ := { (State.start (Held.empty ρ) : St ρ) with batches := [⟨oneBatch, false, false, false⟩] }
def join (st : St ρ) (i : Fin 4) : St ρ := put st i { st.party i with
  joined := update (st.party i).joined 0 (some true)
  hold := fun k y => if y ∈ partsOf oneBatch k ∧ y.1 ≠ 0 then .locked 0 else (st.party i).hold k y }
def go (st : St ρ) (h : Held ρ) : St ρ := { st with
  batches := [⟨oneBatch, true, false, false⟩], count := 1, values := h
  owner := fun y => if y ∈ partsOf oneBatch .kept then some (0, (partsOf oneBatch .kept).idxOf y) else st.owner y }
def pass (st : St ρ) (i : Fin 4) : St ρ :=
  { put st i ((st.party i).verdict 0 oneBatch true) with batches := [⟨oneBatch, true, false, true⟩] }
def start (st : St ρ) (i : Fin 4) : St ρ := put st i { st.party i with
  ready := fun a => if a ∈ x.request.attempts then false else (st.party i).ready a
  hold := fun k y => if k = .gate ∧ y ∈ x.request.gates then .locked (st.party i).runs.length else (st.party i).hold k y
  runs := (st.party i).runs ++ [⟨x.request, !ap, [], true⟩] }
/-- All three honest holders have passed the batch, whose values are `h`. -/
def ready (h : Held ρ) : St ρ := pass (pass (pass (go (join (join (join (first ρ) 1) 2) 3) h) 1) 2) 3
theorem ready_runs (h : Held ρ) (i : Fin 4) : ((ready h).party i).runs = [] := by
  have a (st : St ρ) (j) : ((pass st j).party i).runs = (st.party i).runs := by
    by_cases e : i = j <;> simp [pass, put, Local.verdict, e]
  have b (st : St ρ) (j) : ((join st j).party i).runs = (st.party i).runs := by by_cases e : i = j <;> simp [join, put, e]
  rw [ready, a, a, a]; exact (b ..).trans ((b ..).trans (b ..))
theorem ready_free (h : Held ρ) {i : Fin 4} (n : i ≠ 0) :
    ((ready h).party i).ready (0, 0) = true ∧ ((ready h).party i).hold .gate (0, 0) = .free := by
  fin_cases i
  · exact absurd rfl n
  all_goals simp [ready, pass, put, Local.verdict, oneBatch, partsOf, newOf]
theorem start_other (st : St ρ) {i j : Fin 4} (n : j ≠ i) : (x.start st i).party j = st.party j := update_of_ne n ..
theorem start_own (st : St ρ) (i : Fin 4) : ((x.start st i).party i).runs = (st.party i).runs ++ [⟨x.request, !ap, [], true⟩] := by
  simp [start, put]

theorem mayJoin {st : St ρ} {i : Fin 4} (h : (st.party i).joined 0 = none) : MayJoin (four σ ap) st i 0 oneBatch :=
  ⟨mem_univ _, by simp [oneBatch], h, by simp [oneBatch], fun k => by cases k <;> simp [partsOf, newOf, oneBatch]⟩
theorem mayStart {st : St ρ} {i : Fin 4} (r : (st.party i).ready (0, 0) = true) (g : (st.party i).hold .gate (0, 0) = .free)
    (b : st.batches = [⟨oneBatch, true, false, true⟩]) (m : i = 1 → x.msg ∈ (st.party i).approves) (n : i ≠ 0) :
    MayStart (four σ ap) st i x.request := by
  refine ⟨mem_univ _, by simp [request], subset_univ _, by simp [request], by simp [request], by simp [request], by simp [request],
    by simp [request], by simpa [request], by simpa [request], ⟨univ, subset_rfl, ?_⟩, fun h => m ?_, by simp [request]⟩
  · simp [request, State.From, b, oneBatch]
  · simpa [request, n] using h

variable (cap : ℕ) (a : Rho × Mat) (s : Pair) (hid : G.Streams)
/-- The acts with holder 0 corrupt. -/
abbrev host := acts ρ W ({0} : Finset G.H) cap a s hid
theorem host_fix : host W cap a s hid (.inr (.fix x.known x.key)) (Mem.start G ρ, State.start (Held.empty ρ)) =
    pure (.plain .done, x.fixed, State.start (Held.empty ρ)) := by
  simp only [host, acts, front]; exact if_pos rfl
theorem host_join (m : G.Mem ρ) {st : St ρ} {i : Fin 4} (n : i ≠ 0) (b : st.batches = [⟨oneBatch, false, false, false⟩])
    (h : (st.party i).joined 0 = none) :
    host W cap a s hid (.inr (.plain (.join i 0))) (m, st) = pure (.plain .done, joined m, join st i) := by
  simp only [host, acts, front, parties, memory, Protocol.host, b, List.getElem?_cons_zero]
  rw [if_pos ⟨by simpa, mayJoin h⟩]; simp only [join, put, b]; rfl
theorem host_pass (m : G.Mem ρ) {st : St ρ} {i : Fin 4} {p} (n : i ≠ 0) (b : st.batches = [⟨oneBatch, true, false, p⟩])
    (h : (st.party i).joined 0 = some true) :
    host W cap a s hid (.inr (.verdict i 0 true x.points)) (m, st) = pure (.plain .done,
      (if ¬ m.passed 0 then { m.name (some 0) x.points with passed := update m.passed 0 True } else m), pass st i) := by
  simp only [host, acts, front, parties, memory, Protocol.host, b, List.getElem?_cons_zero]
  rw [if_pos ⟨by simpa, h, by simp⟩]; simp [pass, put]
theorem host_go (cp : 1 ≤ cap) (g : G.Dg) : Leaves (fun r => ∃ h, r = (.plain .done, x.going g, go (join (join (join (first ρ) 1) 2) 3) h))
    (host W cap a s hid (.inr (.go g)) (x.offered g, join (join (join (first ρ) 1) 2) 3)) := by
  have o : (x.offered g).offers g = some x.offer := by simp only [offered, Mem.offer, update_self]
  have b : (join (join (join (first ρ) 1) 2) 3).batches[x.offer.b]? = some ⟨oneBatch, false, false, false⟩ := rfl
  simp only [host, acts, front, parties, memory, Protocol.host, o, b]
  rw [if_pos ⟨trivial, by simp [oneBatch], fun j _ n => by fin_cases j <;> simp_all [join, put, offer], cp, fun _ _ => by simp [offer]⟩,
    bind_assoc]
  exact leaves_bind (leaves_all (fun _ => trivial) _) fun h _ => ⟨h, rfl⟩
theorem host_offer (st : St ρ) : Leaves (fun r => ∃ g, r = (.digest g, x.offered g, st))
    (host W cap a s hid (.inr (.offer x.offer)) (joined (joined (joined x.named)), st)) := by
  simp only [host, acts, front]
  rw [if_neg (by simp [joined, named, fixed])]
  exact fun g => ⟨g, rfl⟩
/-- The batch goes on and passes, whatever is drawn. -/
theorem prepare_leaves {α : Type} {P : α × G.Mem ρ × St ρ → Prop} {k : G.Dg → G.Caller ρ W α} (cp : 1 ≤ cap)
    (h : ∀ g y T, Goes (host W cap a s hid) (keeps G.uniform) (fun r => P r.1) (k g) (x.passed g, ready y) T) :
    Leaves P (ends ρ W {0} cap a s hid (x.prepare W k)) := by
  refine leaves_bind (k := fun r => pure r.1) (?_ : Goes _ _ _ _ _ _) fun _ h => h
  refine .plain (x.host_fix ..) (.plain (s' := (x.named, first ρ)) rfl (.plain (host_join W cap a s hid _ (by simp) rfl rfl)
    (.plain (host_join W cap a s hid _ (by simp) rfl (by simp [join, put]; rfl))
    (.plain (host_join W cap a s hid _ (by simp) rfl (by simp [join, put]; rfl)) ?_))))
  refine .step (leaves_served (x.host_offer W cap a s hid _) _ _) ?_
  rintro ⟨_, T⟩ ⟨g, rfl⟩
  refine .step (leaves_served (x.host_go W cap a s hid cp g) _ _) ?_
  rintro ⟨_, T⟩ ⟨y, rfl⟩
  refine .plain (x.host_pass W cap a s hid _ (by simp) rfl (by simp [go, join, put])) ?_
  rw [if_pos (show ¬ (x.going g).passed 0 from id)]
  refine .plain (x.host_pass W cap a s hid _ (by simp) rfl (by simp [pass, go, join, put])) ?_
  rw [if_neg (not_not.2 (by simp))]
  refine .plain (x.host_pass W cap a s hid _ (by simp) rfl (by simp [pass, go, join, put])) ?_
  rw [if_neg (not_not.2 (by simp))]
  exact h g y T
/-- A call of `H'` on a name that was called before gives the same digest. -/
theorem naming_again {α : Type} {P} {k : G.Dg → G.Caller ρ W α} {g g₀ m T}
    (e : T (Hash.name ((x.passed g).naming x.request x.plan)) = some g₀) (h : Goes (host W cap a s hid) (keeps G.uniform) P (k g₀) m T) :
    Goes (host W cap a s hid) (keeps G.uniform) P (x.naming W g >>= k) m T := by
  refine .step (P' := (· = ((g₀, m), T))) ?_ fun _ e => e ▸ h
  simp only [host, acts, front, serve_map, serve_call, keeps]
  rw [e]; rfl
/-- A start that leaves the attempt unsettled. -/
theorem rules_start {st : St ρ} {i : Fin 4} (n : i ≠ 0) (may : MayStart (four σ ap) st i x.request)
    (open' : ap = false → i ≠ 1 ∧ (st.party 1).runs = []) (hash) :
    memory (G := G) (Q := W.Q ⊕ G.Hash) (R := Two W.R Hash.Ans) ρ {0} cap hash a s (.start i x.request) st = pure (.done, x.start st i) := by
  simp only [memory]
  rw [if_pos ⟨by simpa, may⟩]
  refine (if_neg fun e => ?_).trans (by simp only [start, put, request, Bool.or_false])
  cases ap
  · have := e 1 (by simp [request]) (by simp)
    simp [(open' rfl).1.symm, (open' rfl).2] at this
  · simp [request] at e
/-- The public memory after the batch, with the runs `R`. -/
def running (g : G.Dg) (R : G.H → List (Option (Bool × G.Sight))) : G.Mem ρ := { x.passed g with runs := R }
/-- The message of `j` on the first view, for the values `h` of the batch. -/
def said (g g₀ : G.Dg) (h : Held ρ) (j : G.H) : G.Sent :=
  speech a.2 (image a.2 s) ⟨Wire.value a.2 s h, (x.passed g).named⟩ (hid.mix {0} (x.passed g).streams) (x.view g g₀) j
theorem packets_eq (c : ({0} : Finset G.H) ⊆ G.plus.1) {g g₀ h o j} (e : j ≠ 0 → o j = .sent (x.said a s hid g g₀ h j)) :
    x.packets (a, image a.2 s) g g₀ o j = (x.said a s hid g g₀ h j).2.2 := by
  rw [packets]
  split_ifs with z
  · rw [z]; exact speech_known (d := ⟨Wire.value a.2 s h, (x.passed g).named⟩) c (mem_singleton_self _) hid _
  · rw [e z]
/-- The first view holds Top on the attempt. -/
theorem view_top (t₀ : Vec 6 Fq) (g g₀ : G.Dg) : (x.view g g₀).step t₀ = .top := rfl
theorem view_active (g g₀ : G.Dg) : (x.view g g₀).Active 0 := ⟨Nat.one_pos, fun _ h => by simp [view, Mem.first] at h⟩
end Choices
end ExactSeeds.SlotRuns.Witness
