import ExactSeeds.SlotRuns.Proof.Addresses
import ExactSeeds.SlotRuns.Witness.ControlsCarried
import ExactSeeds.SlotRuns.Witness.ControlsPlayMet
/-! # The test on addresses: a control and a witness

A request that reads a bit of `w₁` in a slot whose sharing was not given out fails the test. If parties sent Top on it all the same, from
their points of another slot, their messages would sum to a value that a named point sets. A request can pass the test while each bit
of `w₁` is shared in one slot only, and its run then goes on. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness
open Classical Finset Function Common Engine
open Protocol (State)
variable {Γ : Profile} {G : Engine Γ} {ρ : Rule}

/-! ## The control -/

/-- The memory of a party that has its point of the slot `n` at each address that it does not hold. -/
def borrowed (n : G.Sl) : G.H → G.Wires → G.Wires := fun _ w c x _ => w c x n
/-- The slot in which a request reads a bit of `w₁` of the attempt at position `a`. -/
def topSlot (l : G.Plan) (a : ℕ) (k : Fin (6 * 256)) (i : Fin 4) : G.Sl := (l.attempts.getD a (Classical.arbitrary _)).1.top k i
/-- The messages at a place of Top that is not packed sum to the points of its bit, under the weights of its home slot. -/
theorem sum_top {A : Mat} {t₀ : Vec 6 Fq} {t : G.Streams} {u : G.Sight} {a : Fin G.most} {k i} (np : ¬ G.packs .two (.top k i))
    (w : G.H → G.Wires) : ∑ j ∈ u.senders t₀ a (.plain .two (.top k i)), (message A t₀ (w j) t u j).1 a (.plain .two (.top k i)) =
      G.prE (∑ j ∈ u.senders t₀ a (.plain .two (.top k i)), (G.pts .two).weight ((G.slots .two).a ((u.seen a).lay.1.top k i))
        (u.senders t₀ a (.plain .two (.top k i))) j * w j .two (.top (u.seen a).name k i) ((u.seen a).lay.1.top k i)) := by
  rw [map_sum, ← add_zero (∑ j ∈ _, G.prE _), ← sum_padding t₀ t u a (.plain .two (.top k i)), ← sum_add_distrib]
  refine sum_congr rfl fun j hj => (if_pos ⟨hj, np⟩).trans (congrArg (· + _) (congrArg G.prE ?_))
  rw [sum_eq_single ((u.seen a).lay.1.top k i) (fun n _ ne => ?_) fun h => (h (mem_univ _)).elim]
  · simp [Seen.term, Seen.part, Seen.crossAt, Seen.cross, Seen.less, Seen.line, Seen.only, Seen.slot, Seen.home, Seen.apart, Seen.known,
      Hand.masked, hand, Spot.pts, Spot.slot]
  · simp [Seen.term, Seen.part, Seen.crossAt, Seen.less, Seen.line, Seen.only, Seen.slot, Seen.home, Seen.apart, ne.symm]

section Control
variable {Q : Type} {R : Q → Type} (C : Finset G.H) (cap : ℕ) (hash : Bytes → Prog Q R Out) (pk : Rho × Mat) (s : Pair) (hid : G.Streams)
/-- The messages of a side at a place of the view `u` sum to `v`, where corrupt senders run the same code. -/
def SumsTo (side : G.Side ρ Q R (State Γ.N (Held ρ))) (t₀ : Vec 6 Fq) (m : G.Mem ρ) (st : State Γ.N (Held ρ)) (u : G.Sight) (a : Fin G.most)
    (x : G.Spot) (v : x.V) : Prop :=
  ∃ y : G.H → G.Sent, (∀ j, side.sends m j u .done st = pure (y j, st)) ∧ ∑ j ∈ u.senders t₀ a x, (y j).1 a x = v
/-- One named point of `z`, on the bit `(k, i)` of `w₁` of the attempt `x` in the slot `n`, can be changed so that on the first view of the request
the parties that lack sharings and read the slot `n` for them give the other bit at Top. Parties with all sharings give the true bit. -/
def Flips (key : G.Sharings) (books : G.Ledger) (m : G.Mem ρ) (st : State Γ.N (Held ρ)) (r : RunReq Γ.N) (l : G.Plan) (g : G.Dg)
    (a : Fin G.most) (x : Name) (k : Fin (6 * 256)) (i : Fin 4) (n : G.Sl) (z : G.H) : Prop := ∃ p : G.E,
  let v := bitOf (tops (pk.2.app (modq (st.values.nonce x))) k) i
  let m' := { m with named := (Dealt.rename ⟨0, m.named⟩ .two (.top x k i) n z p).named }
  SumsTo (lacking ρ C cap key hash pk s hid (borrowed n) books) (image pk.2 s) m' st (m'.first r l g) a (.plain .two (.top k i)) (v + 1) ∧
    SumsTo (parties ρ C cap hash pk s hid) (image pk.2 s) m' st (m'.first r l g) a (.plain .two (.top k i)) v
/-- **Control: no test on addresses.** Let a request read a bit of `w₁` at a place that is not packed, in a slot whose sharing was not given
out. The test refuses it. If the parties send Top all the same, from their points of another slot, then for all values, streams and other
named points one named point of a member of `C⁺` turns the sum of their messages into the other bit. -/
theorem unheld_false (V : G.Valid) {key : G.Sharings} {books : G.Ledger} {m : G.Mem ρ} {r : RunReq Γ.N} {l : G.Plan} {a : Fin G.most}
    {k i} {n : G.Sl} {z : G.H} (hz : z ∈ G.plus.1) (reqs : m.reqs = books.map (·.1)) (sub : r.S ⊆ r.O) (online : #r.O = Γ.T)
    (approvers : #r.S = Γ.approvers) (la : a < r.attempts.length) (gate : r.gates ≠ []) (np : ¬ G.packs .two (.top k i))
    (other : topSlot l a k i ≠ n) (lacks : ¬ Given key books .two (.top r.attempts[a.val] k i) (topSlot l a k i)) (g st) :
    ¬ Fitting (ρ := ρ) key books r l ∧ Flips C cap hash pk s hid key books m st r l g a r.attempts[a.val] k i n z := by
  have name : ((m.first r l g).seen a).name = r.attempts[a.val] := by simp [Mem.first, la]
  have many : Γ.f < #((m.first r l g).senders (image pk.2 s) a (.plain .two (.top k i))) := by
    rw [Sight.senders, if_pos ⟨rfl, la, fun _ h => by simp [Mem.first] at h⟩, if_neg (by exact np)]
    exact (V.tops _ _ k sub online approvers).1.2
  refine ⟨fun fit => lacks (fit _ _ _ (Proof.Addr.needs_first (m := m) (by exact reqs) r l g _ _ _ _
    ⟨a, la, 0, List.length_pos_iff.2 gate, .top k i, name ▸ rfl, if_neg np⟩)), ?_⟩
  obtain ⟨p, hp⟩ := (readAt_any ⟨Wire.value pk.2 s st.values, m.named⟩ .two (.top r.attempts[a.val] k i) other hz).2
    (G.bit (bitOf (tops (pk.2.app (modq (st.values.nonce r.attempts[a.val]))) k) i + 1))
  refine ⟨p, ⟨_, fun _ => rfl, (sum_top (u := m.first r l g) np _).trans ?_⟩, _, fun _ => rfl, (sum_top (u := m.first r l g) np _).trans ?_⟩
  · simp only [name, show ((m.first r l g).seen a).lay.1.top k i = topSlot l a k i from rfl, if_neg lacks]
    exact (congrArg G.prE ((misread_sum _ _ _ _ _ many).trans hp)).trans (V.bits _)
  · rw [name]
    exact (congrArg G.prE (own_slot_sum ⟨Wire.value pk.2 s st.values, _⟩ _ _ _ many)).trans (V.bits _)
end Control

/-! ## The witness -/

variable (ρ) in
/-- The sharings that a request needs, for the batches `reqs`. -/
def needed (reqs : List (BatchReq Γ.N)) (r : RunReq Γ.N) (l : G.Plan) : G.Sharings :=
  (Mem.first { Mem.start G ρ with reqs := reqs } r l (Classical.arbitrary _)).Needs
/-- A place reads wires of the key and of the batches that gave its attempt, its parts and its gate. -/
theorem touches_batch {y : G.Seen} {b : ℕ} (n : y.name.1 = b) (k : y.kept.1 = b) (f : y.fresh.1 = b) (g : y.gate.1 = b) :
    ∀ c x w, y.Touches c x w → Wire.batch c w = none ∨ Wire.batch c w = some b := by
  have own (P) : (y.owner P).1 = b := by cases P <;> assumption
  have nonce (i) : Wire.batch .long (y.nonceWire i) = some b := by
    unfold Seen.nonceWire
    split_ifs
    exacts [congrArg some k, congrArg some f]
  have fetch (x w) (h : y.Fetches x w) : Wire.batch .short w = none ∨ Wire.batch .short w = some b := by
    rcases h with ⟨_, -, rfl⟩ | h
    · exact .inr (congrArg some (own _))
    · split_ifs at h <;> obtain ⟨_, rfl⟩ := h <;> exact .inl rfl
  intro c x w h
  cases c <;> cases x
  · cases h; exact .inr (congrArg some n)
  · rcases h with rfl | ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> exact .inr (congrArg some (own _))
  · exact fetch _ _ h
  · rcases h with rfl | ⟨_, -, rfl⟩ | h
    exacts [.inr (congrArg some (own _)), .inr (congrArg some (own _)), fetch _ _ h]
  · rcases h with h | rfl | ⟨_, -, rfl⟩
    · split_ifs at h
      · cases h; exact .inr (congrArg some n)
      · obtain ⟨_, rfl⟩ := h; exact .inr (nonce _)
    exacts [.inr (congrArg some g), .inl rfl]
  · cases h; exact .inr (congrArg some g)
  · rcases h with rfl | ⟨_, -, rfl⟩
    exacts [.inr (nonce _), .inl rfl]
section One
variable {q : BatchReq Γ.N} {r : RunReq Γ.N} (l : G.Plan) (parts : q.attempts = [((0, 0), (0, 0))]) (one : r.attempts = [(0, 0)])
include one
/-- A request on one attempt needs each bit of `w₁` in one slot. -/
theorem needed_top {k i n} (h : needed ρ [q] r l .two (.top (0, 0) k i) n) : n = topSlot l 0 k i := by
  obtain ⟨a, la, g, -, x, p, rfl⟩ := h
  obtain rfl : a = 0 := by simpa [Mem.first, one] using la
  rcases x with ⟨k', i'⟩ | x
  · injection p with _ e e'
    subst e e'
    exact ite_self _
  · rcases p with p | ⟨_, -, p⟩ | ⟨_, -, p⟩ <;> cases p
include parts
/-- It passes the test if the key and its batch give out what it needs. -/
theorem fits_needed (gate : r.gates = [(0, 0)]) : Fitting (ρ := ρ) (needed ρ [q] r l) [(q, needed ρ [q] r l)] r l := fun c w n h => by
  obtain ⟨a, la, g, lg, x, p, -⟩ := id h
  obtain rfl : a = 0 := by simpa [Mem.first, one] using la
  obtain rfl : g = 0 := by simpa [Mem.first, gate] using lg
  unfold Given
  rcases touches_batch (b := 0) (by simp [Mem.first, one]) (by simp [Mem.first, one, parts]) (by simp [Mem.first, one, parts])
    (by simp [Mem.first, gate]) c x w p with e | e <;> rw [e]
  exacts [h, ⟨_, rfl, h⟩]
/-- **The test can pass on few sharings.** Take two or more slots, one batch with one attempt on new parts, and a request on this attempt and
one gate. The key and the batch can give out sharings that pass the test and hold each bit of `w₁` in one slot only. -/
theorem fits_with_few (gate : r.gates = [(0, 0)]) (two : 1 < G.kappa) : ∃ key gives : G.Sharings, Fitting (ρ := ρ) key [(q, gives)] r l ∧
    ∀ k i, (∃ n, n ≠ topSlot l 0 k i) ∧ ∀ n ≠ topSlot l 0 k i, ¬ Given key [(q, gives)] .two (.top (0, 0) k i) n := by
  exact ⟨_, _, fits_needed l parts one gate, fun k i => ⟨Fintype.exists_ne_of_one_lt_card two _,
    fun n ne ⟨_, e, h⟩ => ne (needed_top l one (by cases e; exact h))⟩⟩
end One

/-! ## Both at the sizes of the design -/

/-- A program that lets each batch give out the sharings `gives`. -/
def addressed (W : World) (gives : G.Sharings) {α : Type} (B : G.Caller ρ W α) : G.Addresser ρ W α :=
  let go := call (R := Two (Two W.R (Hash.Ans (G := G))) fun _ : G.Addressed ρ => G.Answer ρ)
  B.via fun
    | .inl z => go (.inl z)
    | .inr (.plain (.name r)) => go (.inr (.name r gives))
    | .inr z => go (.inr (.other z))
theorem refusing_play {σ : Slots} {G : Engine (four σ true)} (x : Choices G ρ) (W : World) {key gives : G.Sharings}
    (fit : Fitting (ρ := ρ) key [(oneBatch, gives)] x.request x.plan) (a pk) :
    refusing ρ W key (addressed W gives (x.play W a pk)) = x.play W a pk := by
  simp only [refusing, addressed, Choices.play, Choices.prepare, Choices.ask, Choices.naming, via_bind, via_call, via_pure, serve_seq, serve_call,
    serve_pure, passOn, Option.elim, bind_map_left, map_bind, map_pure, List.nil_append, if_pos fit]
/-- **The game with addresses can be played on few sharings.** Among four holders on two slots, with holder 0 corrupt and a round of approval,
there is an engine at the sizes of the design that meets all premises. For any slots of the request, the key and the batch can give out
sharings that hold each bit of `w₁` in one slot only. Whatever the parties have at other addresses, the three honest holders then send Top,
and the message is marked as signed with nothing released. -/
theorem few_met : ∃ (G : Engine (four design true)) (a₀ : Fin G.most), G.Fits {0} (q ^ 11) ∧ G.Sized ∧ G.kappa = 2 ∧
    ∀ (ρ : Rule) (x : Choices G ρ), ∃ key gives : G.Sharings, Fitting (ρ := ρ) key [(oneBatch, gives)] x.request x.plan ∧
      (∀ k i, ∃ n, ¬ Given key [(oneBatch, gives)] .two (.top (0, 0) k i) n) ∧ ∀ H E junk (a : Rho × Mat) (s : Pair),
        Leaves (fun y => y.1 ≠ none ∧ y.2 = ([x.msg], []))
          (onAddresses ρ (.plain H E) {0} 1 key junk a s (addressed _ gives (x.play _ a₀ (a, image a.2 s)))) := by
  obtain ⟨G, a₀, fits, z, two, -, -, play⟩ := play_met
  refine ⟨G, a₀, fits, z, two, fun ρ x => ?_⟩
  obtain ⟨key, gives, fit, few⟩ := fits_with_few (ρ := ρ) (q := oneBatch) (r := x.request) x.plan rfl rfl rfl (two ▸ one_lt_two)
  refine ⟨key, gives, fit, fun k i => (few k i).1.imp (few k i).2, fun H E junk a s => ?_⟩
  rw [Proof.Addr.onAddresses_eq E fits, refusing_play x _ fit]
  exact (play ρ x _ a s).2.1
/-- All sharings but that of the wire `w` in the slot `n`. -/
def allBut (c : Rg) (w : Wire c) (n : G.Sl) : G.Sharings := fun c' w' n' => ¬ ((⟨c', w'⟩ : (c : Rg) × Wire c) = ⟨c, w⟩ ∧ n' = n)
/-- **The control at the sizes of the design.** Among four holders on two slots, with holder 0 corrupt and no round of approval, there is an
engine at the sizes of the design that meets all premises. Let the batch give out all sharings but the one that the request reads for one bit
of `w₁`. The test refuses the request, and without it one point of holder 0 in the other slot turns this bit. -/
theorem unheld_met : ∃ (G : Engine (four design false)) (a₀ : Fin G.most), G.Fits {0} (q ^ 11) ∧ G.Sized ∧ G.kappa = 2 ∧ a₀.val = 0 ∧
    ∀ (ρ : Rule) (x : Choices G ρ) k i, ∃ n, n ≠ topSlot x.plan 0 k i ∧
      let books : G.Ledger := [(oneBatch, allBut .two (.top (0, 0) k i) (topSlot x.plan 0 k i))]
      ¬ Fitting (ρ := ρ) (fun _ _ _ => True) books x.request x.plan ∧ ∀ H a s hid g g₀ st,
        Flips {0} 1 (LowerBounds.Exact.fixedHash H) a s hid (fun _ _ _ => True) books (x.passed g) st x.request x.plan g₀ a₀ (0, 0) k i n 0 := by
  obtain ⟨G, fits, z, two, most, -, -, packs⟩ := four_met false
  refine ⟨G, ⟨0, most⟩, fits, z, two, rfl, fun ρ x k i => ?_⟩
  obtain ⟨n, ne⟩ := Fintype.exists_ne_of_one_lt_card (two ▸ one_lt_two : 1 < G.kappa) (topSlot x.plan 0 k i)
  have all (H a s hid g g₀ st) := unheld_false {0} 1 (LowerBounds.Exact.fixedHash H) a s hid fits.engine (key := fun _ _ _ => True)
    (books := [(oneBatch, allBut .two (.top (0, 0) k i) (topSlot x.plan 0 k i))]) (m := x.passed g) (r := x.request) (l := x.plan)
    (a := ⟨0, most⟩) (k := k) (i := i) (fits.corrupt (mem_singleton_self 0)) rfl (subset_univ _) (by simp [Choices.request])
    (by simp [Choices.request]) Nat.one_pos nofun (fun p => nomatch ((packs ..).1 p).1) ne.symm
    (fun ⟨_, e, h⟩ => by cases e; exact h ⟨rfl, rfl⟩) g₀ st
  exact ⟨n, ne, (all (fun _ => Classical.arbitrary _) (Classical.arbitrary _) 0 x.known (Classical.arbitrary _) (Classical.arbitrary _)
    (State.start (Held.empty ρ))).1, fun H a s hid g g₀ st => (all H a s hid g g₀ st).2⟩
end ExactSeeds.SlotRuns.Witness
