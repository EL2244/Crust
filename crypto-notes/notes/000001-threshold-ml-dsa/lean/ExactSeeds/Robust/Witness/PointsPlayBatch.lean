import ExactSeeds.Robust.Witness.PointsTop
import ExactSeeds.Robust.Witness.IdealPlay
/-! # Short programs on points among four holders: the batch and the start of a run

Four holders share a key, and holder 0 is corrupt. A program makes one batch with one attempt and one gate, and starts a run on it among
the holders 0, 1 and 2. This file follows the public memory, the state of the rules and the table of the oracle through these acts. -/
noncomputable section
namespace ExactSeeds.Robust.Witness.Controls
open Classical Finset Function Common Engine Proof
open Protocol (partsOf newOf)
open Shares (Rg)
open Play (four stock Primed)

/-- One call at the head of a program counts once, if it is of the counted kind. -/
theorem calls_step {Q α : Type} {R : Q → Type} {p : Q → Bool} {x : Q} {k : R x → Prog Q R α} {m : ℕ} (h : Nat.ble (p x).toNat m = true)
    (h' : ∀ r, (k r).Calls p (m - (p x).toNat)) : (call x >>= k).Calls p m := ⟨Nat.le_of_ble_eq_true h, h'⟩

section Table
variable {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z') → PMF (V' z)}
/-- The table `T'` holds all entries of `T`. -/
def Grows (T T' : (z : Z') → Option (V' z)) : Prop := ∀ z v, T z = some v → T' z = some v
theorem Grows.trans {T T' T'' : (z : Z') → Option (V' z)} (h : Grows T T') (h' : Grows T' T'') : Grows T T'' := fun z v e => h' z v (h z v e)
/-- A call leaves its answer in the table. -/
theorem keeps_call (z : Z') (T) : Leaves (fun r => r.2 z = some r.1 ∧ Grows T r.2)
    ((call (R := Two V V') (Sum.inr z)).serve (keeps ν) T) := by
  simp only [serve_call, keeps]
  split
  · exact ⟨‹_›, fun _ _ e => e⟩
  · rename_i e
    refine fun v => ⟨(update_self z (some v) T :), fun z' w e' => ?_⟩
    exact (update_of_ne (fun k => by subst k; cases e.symm.trans e') ..).trans e'
theorem keeps_then {α : Type} {P} (z : Z') (T) {k : V' z → Prog (Z ⊕ Z') (Two V V') α}
    (h : ∀ v T', T' z = some v → Grows T T' → Leaves P ((k v).serve (keeps ν) T')) :
    Leaves P ((call (R := Two V V') (Sum.inr z) >>= k).serve (keeps ν) T) := by
  rw [serve_seq]
  exact leaves_bind (keeps_call z T) fun r e => h r.1 r.2 e.1 e.2
end Table

section Run
variable {Γ : Profile} {G : Engine Γ} (ρ : Rule) (W : World) (cap : ℕ) (a : Rho × Mat) (s : Pair) (hid : G.Streams)
/-- The order of acts over the parties, with the hidden streams `hid`. -/
def acts :=
  let up (y : W.Q) := call (R := Two W.R (Hash.Ans (G := G))) (Sum.inl y)
  let oracle (z : G.Hash) := call (R := Two W.R Hash.Ans) (Sum.inr z)
  let hash (x : Bytes) := (W.hash x).via up
  front up oracle hash (a, image a.2 s) (parties ρ cap oracle hash a s hid)
/-- A program against the parties, with the last memory, the last state of the rules and values, and the tallies. -/
def ends {α : Type} (B : G.Caller ρ W α) : W.Prog (α × G.Mem ρ × State Γ (Held ρ) × G.tallies.State) :=
  aside G.uniform (B.serve (acts ρ W cap a s hid) (Mem.start G ρ, State.start (Held.empty ρ), .start _))
/-- The game shows a part of this. -/
theorem onPoints_eq {α : Type} (B : G.Caller ρ W α) : G.onPoints ρ W cap a s B = sample (unif G.Streams) >>= fun hid =>
    (fun y => (y.1, y.2.2.1.signed, y.2.2.1.given, y.2.2.1.values)) <$> ends ρ W cap a s hid B := by
  simp only [onPoints, ends, aside, serve_map, Functor.map_map]; rfl
variable {ρ}
def ask (y : G.Ask ρ) : G.Caller ρ W (G.Answer ρ) := call (R := Two (Two W.R Hash.Ans) fun _ => G.Answer ρ) (Sum.inr y)
/-- A call of `H'` by the program. -/
def hashes (z : G.Hash) : G.Caller ρ W z.Ans := call (R := Two (Two W.R Hash.Ans) fun _ => G.Answer ρ) (.inl (.inr z))
/-- A call of `H'` on an input that was called before gives the same answer. -/
theorem hashes_again {α : Type} {P} {z : G.Hash} {k : z.Ans → G.Caller ρ W α} {v m T} (e : T z = some v)
    (h : Goes (acts ρ W cap a s hid) (keeps G.uniform) P (k v) m T) : Goes (acts ρ W cap a s hid) (keeps G.uniform) P (hashes W z >>= k) m T := by
  refine .step (P' := (· = ((v, m), T))) ?_ fun _ e => e ▸ h
  simp only [acts, front, serve_map, serve_call, keeps]
  rw [e]; rfl
end Run

variable {G : Engine four} {ρ : Rule}
variable (G ρ) in
/-- What a program names: the known streams, the points of the corrupt holder on the key and on the batch, the message, the values, masks
and blinds of its offer, and the layouts of its run. -/
structure Choices where
  (known : G.Streams) (key points : G.H → G.Wires) (msg : Bytes) (z : ρ.Z) (mask : ZMod (2 ^ 16) → SeedEngine.Sets G.H 1 → G.One)
  (blind : ZMod (2 ^ 16) × Fin 4 → (c : Rg) → Option G.Sl → SeedEngine.Sets G.H 1 → G.K c) (lays : List G.Lay)
namespace Choices
variable (x : Choices G ρ)
def offer : G.Offer ρ := ⟨0, x.z, 0, x.mask, x.blind⟩
/-- A run on the attempt and the gate among the holders 0, 1 and 2. -/
def request : Request four := Play.request {0, 1, 2} x.msg
/-- The public memory after the start, the name, a join, the offer, its acceptance, and the first verdict. -/
def fixed : G.Mem ρ := { (Mem.start G ρ).name none x.key with known := some x.known }
def named : G.Mem ρ := { x.fixed with reqs := x.fixed.reqs ++ [stock] }
def joined (m : G.Mem ρ) : G.Mem ρ := { m with offers := fun g => (m.offers g).filter (·.b ≠ 0) }
def offered (g : G.Dg) : G.Mem ρ := (joined (joined (joined x.named))).offer g x.offer
def going (g : G.Dg) : G.Mem ρ := { x.offered g with digest := update (x.offered g).digest 0 (some g) }
def passed (g : G.Dg) : G.Mem ρ := { (x.going g).name (some 0) x.points with passed := update (x.going g).passed 0 True }
/-- The name of the run, and its first view, for the digest `g` of the batch and the answer `g₀` on the name. -/
def naming (g : G.Dg) : G.Hash := .name ((x.passed g).naming x.request x.lays)
def view (g g₀ : G.Dg) : G.Sight := (x.passed g).first x.request x.lays g₀
/-- The messages in the answers `o`, and the one that the honest code gives holder 0. -/
def packets (pk : Online.Key) (g g₀ : G.Dg) (o : G.H → G.Answer ρ) (j : G.H) : G.Packet :=
  if j = 0 then (x.view g g₀).message pk.1.2 pk.2 0 ((x.passed g).store 0) else match o j with | .sent y _ => y | _ => 0

variable (W : World)
/-- The known streams, the approvals of the holders 1 and 2 for the messages `msg` and `m'`, the batch, and then the program `k` on its digest. -/
def prepare {α : Type} (m' : Bytes) (k : G.Dg → G.Caller ρ W α) : G.Caller ρ W α :=
  ask W (.fix x.known x.key) >>= fun _ => ask W (.plain (.approve 1 x.msg)) >>= fun _ => ask W (.plain (.approve 2 m')) >>= fun _ =>
  ask W (.plain (.name stock)) >>= fun _ => ask W (.plain (.join 1 0)) >>= fun _ => ask W (.plain (.join 2 0)) >>= fun _ =>
  ask W (.plain (.join 3 0)) >>= fun _ => ask W (.offer x.offer) >>= fun o =>
  let g : G.Dg := match o with | .digest g => g | _ => Classical.arbitrary _
  ask W (.go g) >>= fun _ => ask W (.verdict 1 0 true x.points) >>= fun _ => ask W (.verdict 2 0 true x.points) >>= fun _ => k g

abbrev St (ρ : Rule) := State four (Held ρ)
/-- The state of the rules after these acts. -/
structure Ready (m' : Bytes) (st : St ρ) : Prop where
  prep : st.preparers (0, 0) = some univ
  first : Primed x.msg (st.party (1 : Fin 4))
  second : Primed m' (st.party (2 : Fin 4))
  third : (st.party (3 : Fin 4)).approves = [] ∧ (st.party (3 : Fin 4)).runs = []
  settled : st.settled (0, 0) = none
  signed : st.signed = []
  given : st.given = []

variable (cap : ℕ) (a : Rho × Mat) (s : Pair) (hid : G.Streams) (hc : G.corrupt = {0}) {tl : G.tallies.State}
theorem host_fix : acts ρ W cap a s hid (.inr (.fix x.known x.key)) (Mem.start G ρ, State.start (Held.empty ρ), tl) =
    pure (.plain .done, x.fixed, State.start (Held.empty ρ), tl) := by
  simp only [acts, front]; exact if_pos rfl
theorem host_offer (st) : Leaves (fun r => ∃ g, r = (.digest g, x.offered g, st))
    (acts ρ W cap a s hid (.inr (.offer x.offer)) (joined (joined (joined x.named)), st)) := by
  simp only [acts, front]
  rw [if_neg (by simp [joined, named, fixed])]
  exact fun g => ⟨g, rfl⟩
theorem host_approve (m : G.Mem ρ) (st : St ρ) (i : Fin 4) (y) : acts ρ W cap a s hid (.inr (.plain (.approve i y))) (m, st, tl) =
    pure (.plain .done, m, put st i { st.party i with approves := y :: (st.party i).approves }, tl) := by
  simp only [acts, front, parties, memory, Robust.host]; rfl
theorem host_name (st : St ρ) : acts ρ W cap a s hid (.inr (.plain (.name stock))) (x.fixed, st, tl) =
    pure (.plain .done, x.named, { st with batches := st.batches ++ [⟨stock, false, false, false⟩] }, tl) := by
  simp only [acts, front, parties, memory, Robust.host]; rfl
include hc
theorem host_join (m : G.Mem ρ) {st : St ρ} {i : Fin 4} (n : i ≠ 0) (b : st.batches = [⟨stock, false, false, false⟩])
    (h : (st.party i).joined 0 = none) : acts ρ W cap a s hid (.inr (.plain (.join i 0))) (m, st, tl) =
      pure (.plain .done, joined m, put st i (joinAt (st.party i) 0 stock), tl) := by
  simp only [acts, front, parties, memory, Robust.host, b, List.getElem?_cons_zero]
  rw [if_pos ⟨by simpa [hc], Play.mayJoin st i h⟩]; simp only [put, b]; rfl
theorem host_pass (m : G.Mem ρ) {st : St ρ} {i : Fin 4} {p} (n : i ≠ 0) (b : st.batches = [⟨stock, true, false, p⟩])
    (h : (st.party i).joined 0 = some true) : acts ρ W cap a s hid (.inr (.verdict i 0 true x.points)) (m, st, tl) = pure (.plain .done,
      (if ¬ m.passed 0 then { m.name (some 0) x.points with passed := update m.passed 0 True } else m),
      { put st i ((st.party i).verdict 0 stock true) with batches := [⟨stock, true, false, true⟩] }, tl) := by
  simp only [acts, front, parties, memory, Robust.host, b, List.getElem?_cons_zero]
  rw [if_pos ⟨by simpa [hc], h, by simp⟩]; simp [put]
theorem host_go (cp : 1 ≤ cap) (g : G.Dg) {st : St ρ} (b : st.batches = [⟨stock, false, false, false⟩]) (c : st.count = 0)
    (all : ∀ j : Fin 4, j ≠ 0 → (st.party j).joined 0 ≠ none) : Leaves (fun r => ∃ n o h, r = (.plain .done, x.going g,
      { st with batches := [⟨stock, true, false, false⟩], count := n, owner := o, values := h }, tl))
    (acts ρ W cap a s hid (.inr (.go g)) (x.offered g, st, tl)) := by
  have o : (x.offered g).offers g = some x.offer := by simp only [offered, Mem.offer, update_self]
  have z : x.offer.b = 0 := rfl
  simp only [acts, front, parties, memory, Robust.host, o, z, b, List.getElem?_cons_zero]
  rw [if_pos ⟨trivial, by decide, fun j _ n => all j (by simpa [hc] using n), c ▸ cp, fun _ _ => by simp [offer]⟩, map_bind, bind_assoc]
  generalize (trueValues 4 ρ design a.2 s).go 0 stock x.offer.z x.offer.named st.values = p
  exact leaves_bind (leaves_all (fun _ => trivial) p) fun h _ => ⟨_, _, h, rfl⟩
/-- The batch goes on and the holders 1 and 2 become ready, whatever is drawn. -/
theorem prepare_leaves {α : Type} {P : α × G.Mem ρ × St ρ × G.tallies.State → Prop} {k : G.Dg → G.Caller ρ W α} (cp : 1 ≤ cap) (m' : Bytes)
    (h : ∀ g st T, x.Ready m' st → Goes (acts ρ W cap a s hid) (keeps G.uniform) (fun r => P r.1) (k g) (x.passed g, st, .start _) T) :
    Leaves P (ends ρ W cap a s hid (x.prepare W m' k)) := by
  refine leaves_bind (k := fun r => pure r.1) (?_ : Goes _ _ _ _ _ _) fun _ h => h
  refine .plain (x.host_fix ..) (.plain (host_approve ..) (.plain (host_approve ..) (.plain (x.host_name ..) ?_)))
  refine .plain (host_join W cap a s hid hc _ (by simp) rfl rfl) ?_
  refine .plain (host_join W cap a s hid hc _ (by simp) rfl rfl) ?_
  refine .plain (host_join W cap a s hid hc _ (by simp) rfl rfl) ?_
  refine .step (leaves_served (x.host_offer W cap a s hid _) _ _) ?_
  rintro ⟨_, T⟩ ⟨g, rfl⟩
  refine .step (leaves_served (x.host_go W cap a s hid hc cp g rfl rfl fun j n => ?_) _ _) ?_
  · rcases (by decide : ∀ j : Fin 4, j ≠ 0 → j = 1 ∨ j = 2 ∨ j = 3) j n with rfl | rfl | rfl <;> exact Option.some_ne_none true
  rintro ⟨_, T⟩ ⟨n, o, y, rfl⟩
  refine .plain (x.host_pass W cap a s hid hc _ (by simp) rfl rfl) ?_
  rw [if_pos (show ¬ (x.going g).passed 0 from id)]
  refine .plain (x.host_pass W cap a s hid hc _ (by simp) rfl rfl) ?_
  rw [if_neg (not_not.2 (by simp))]
  exact h g _ T ⟨rfl, ⟨rfl, rfl, rfl, Play.gate_free _⟩, ⟨rfl, rfl, rfl, Play.gate_free _⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
/-- The start of holder 1 leaves the attempt unsettled. -/
theorem rules_one {m'} {st : St ρ} (h : x.Ready m' st) (hash) :
    memory (G := G) (Q := W.Q ⊕ G.Hash) (R := Two W.R Hash.Ans) ρ cap hash a s (.start (1 : Fin 4) x.request) st =
      pure (.done, put st (1 : Fin 4) (startAt (st.party (1 : Fin 4)) x.request)) := by
  simp only [memory, Robust.host]
  rw [if_pos ⟨by simp [hc], Play.mayStart h.prep h.first (by decide) (by decide)⟩]
  refine if_neg fun q => absurd (q.trans (card_le_card (t := ({0, 1} : Finset (Fin 4))) fun j hj => ?_)) (by decide)
  obtain ⟨o, k⟩ := mem_filter.1 hj
  rcases (by decide : ∀ j : Fin 4, j ∈ ({0, 1, 2} : Finset (Fin 4)) → j = 2 ∨ j ∈ ({0, 1} : Finset (Fin 4))) j o with rfl | o
  · simp [hc, h.second.2.1] at k
  · exact o
/-- The state after the start of holder 2: the attempt has settled, and the message is signed. -/
def both (st : St ρ) : St ρ :=
  let st' := put st (1 : Fin 4) (startAt (st.party (1 : Fin 4)) x.request)
  { put st' (2 : Fin 4) (startAt (st.party (2 : Fin 4)) x.request) with
    settled := update st.settled (0, 0) (some x.msg), signed := x.msg :: st.signed }
theorem rules_two {st : St ρ} (h : x.Ready x.msg st) (hash) :
    memory (G := G) (Q := W.Q ⊕ G.Hash) (R := Two W.R Hash.Ans) ρ cap hash a s (.start (2 : Fin 4) x.request)
      (put st (1 : Fin 4) (startAt (st.party (1 : Fin 4)) x.request)) = pure (.done, x.both st) := by
  simp only [memory, Robust.host]
  rw [if_pos ⟨by simp [hc], Play.mayStart h.prep h.second (by decide) (by decide)⟩]
  refine (if_pos (Play.quorum_of ({0, 1, 2} : Finset (Fin 4)) (by decide) fun j hj => ⟨hj, ?_⟩)).trans ?_
  · rcases (by decide : ∀ j : Fin 4, j ∈ ({0, 1, 2} : Finset (Fin 4)) → j = 0 ∨ j = 1 ∨ j = 2) j hj with rfl | rfl | rfl
    exacts [.inl (by simp [hc]), .inr (Play.mem_startAt _ _), .inr (Play.mem_startAt _ _)]
  · simp only [settle, request, Play.request, List.foldlM_cons, List.foldlM_nil]
    rw [if_pos (show (put st _ _).settled (0, 0) = none from h.settled)]; rfl
omit hc
/-- The public memory after the batch, with the tasks `R` and the rounds `L` that were sent. -/
def running (g : G.Dg) (R : Bool → G.H → List (Option G.Sight)) (L : G.H → List G.Said) : G.Mem ρ := { x.passed g with tasks := R, trail := L }
/-- The values and points behind the run, for the values `h` of the batch. -/
def dealt (g : G.Dg) (h : Held ρ) : Dealt G := ⟨Shares.Wire.value a.2 s h, (x.passed g).named⟩
/-- The message of `j` on the first view. -/
def said (g g₀ : G.Dg) (h : Held ρ) (j : G.H) : G.Packet :=
  speech a.2 (image a.2 s) (x.dealt a s g h) (hid.mix (x.passed g).streams) (x.view g g₀) j
/-- A start that the rules take calls `H'` on the name of the run, and sends the message of the first view. -/
theorem host_start (l : 1 ≤ G.most) (g R L) {st st' : St ρ} {i : Fin 4} (T)
    (h : ∀ hash, memory (G := G) (Q := W.Q ⊕ G.Hash) (R := Two W.R Hash.Ans) ρ cap hash a s (.start i x.request) st = pure (.done, st')) :
    Leaves (fun r => ∃ g₀ R', r.2 (x.naming g) = some g₀ ∧ Grows T r.2 ∧ r.1 = (.sent (x.said a s hid g g₀ st'.values i) none,
      x.running g R' (update L i (L i ++ [⟨(R false i).length, x.view g g₀, x.said a s hid g g₀ st'.values i, none⟩])), st', tl))
    ((acts ρ W cap a s hid (.inr (.start i x.request x.lays)) (x.running g R L, st, tl)).serve (keeps G.uniform) T) := by
  simp only [acts, front, parties, h]
  rw [if_pos ⟨l, l, by simp [request, Play.request]⟩]
  refine keeps_then (x.naming g) T fun g₀ T' e grow => ?_
  simp only [speaks, pure_bind]
  rw [if_neg (by rintro ⟨_, _, _, k⟩; cases k)]
  exact ⟨g₀, _, e, grow, rfl⟩
theorem packets_eq (c : G.corrupt ⊆ G.plus.1) (hc : G.corrupt = {0}) {g g₀ h o j} (e : j ≠ 0 → o j = .sent (x.said a s hid g g₀ h j) none) :
    x.packets (a, image a.2 s) g g₀ o j = x.said a s hid g g₀ h j := by
  rw [packets]
  split_ifs with z
  · rw [z, said, speech, own_known c _ _ _ (by simp [hc])]; rfl
  · rw [e z]
/-- The first view holds Top on the attempt, among three online parties. -/
theorem view_top (t₀ : Vec 6 Fq) (g g₀ : G.Dg) : (x.view g g₀).step t₀ = .top := rfl
theorem view_active (g g₀ : G.Dg) : (x.view g g₀).Active 0 := ⟨_, _, rfl, Nat.one_pos, fun _ h => by simp [view, Mem.first] at h⟩
theorem view_card (g g₀ : G.Dg) : #(x.view g g₀).O = 3 := rfl
end Choices
end ExactSeeds.Robust.Witness.Controls
