import Block.Statement.Wire
import Common.Channels.Proof.Running
import Common.Channels.Proof.SameCalls
import Common.Tools.Calls
/-! # The instance of the channels for blocks -/
noncomputable section
namespace Block.Wire
open Classical Common Common.Threshold Common.Channels Moulin
open MoulinUnaided (Auth Octets)
open MoulinTracked.Signer (Kit Slot Loss lines18)
set_option linter.unusedSectionVars false
variable [kit : Kit]

/-! ## Views are countable -/
/-- Replies, with lists of replies written as trees. -/
inductive Flat
  | sums (D : Auth) (a : Vec 5 Fp) (db : Fin 21 → Fp)
  | seed (sd : LateSeed)
  | opened (Xi : Fin 21 → Fp) (b : F) (t : Vec 6 Fp)
  | loaded (D : Auth) (dw : Slot → Fin 768 → Fp)
  | committed
  | go
  | listed (l : Fin 128 → Fin 21 → Fq)
  | W (W' : Fin 768 → Fp)
  | v (v' : Fp)
  | sum (σ' : F)
  | last (pub : Vec 5 Fp × Vec 6 Fp) (W' : Fin 768 → Fp) (Z : Vec 5 Fp)
  | nil | cons (x y : Flat)
deriving Countable
mutual
def flat : In → Flat
  | .sums D a db => .sums D a db
  | .seed x => .seed x
  | .opened x b t => .opened x b t
  | .loaded D w => .loaded D w
  | .committed => .committed
  | .go => .go
  | .listed l => .listed l
  | .W w => .W w
  | .v x => .v x
  | .sum x => .sum x
  | .last p w z => .last p w z
  | .view L => flats L
def flats : List In → Flat
  | [] => .nil
  | x :: L => .cons (flat x) (flats L)
end
mutual
theorem flat_inj : ∀ x y : In, flat x = flat y → x = y
  | .view L, y, h => by
    cases y with
    | view L' => rw [flats_inj L L' h]
    | _ => cases L <;> cases h
  | .sums .., y, h
  | .seed .., y, h
  | .opened .., y, h
  | .loaded .., y, h
  | .committed, y, h
  | .go, y, h
  | .listed .., y, h
  | .W .., y, h
  | .v .., y, h
  | .sum .., y, h
  | .last .., y, h => by
    cases y with
    | view L' => cases L' <;> cases h
    | _ => first | cases h; rfl | cases h
theorem flats_inj : ∀ L L' : List In, flats L = flats L' → L = L'
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => nomatch h
  | x :: L, y :: L', h => by rw [flat_inj x y (Flat.cons.inj h).1, flats_inj L L' (Flat.cons.inj h).2]
end
instance : Countable In := Function.Injective.countable flat_inj
instance : Countable (Committee τ) := Function.Injective.countable (f := fun c => (c.T, c.parties, c.label)) fun _ _ e => by
  cases ‹Committee τ›; cases ‹Committee τ›; cases e; rfl
instance : Countable (Holding τ) := Function.Injective.countable (f := fun h => (h.key, h.com)) fun _ _ e => by
  cases ‹Holding τ›; cases ‹Holding τ›; cases e; rfl
deriving instance Countable for Task
omit kit in
theorem encodes : Encodes := by
  intro _
  obtain ⟨n, hn⟩ := Countable.exists_injective_nat (Name ⊕ Octets 64 × Part)
  exact ⟨fun x => List.replicate (n x) 0, fun x y e => hn (by simpa using congrArg List.length e)⟩
theorem readView_injective : Function.Injective readView := by
  rintro ⟨⟨⟨a, b, c, L⟩, S⟩, h⟩ ⟨⟨⟨a', b', c', L'⟩, S'⟩, h'⟩ e
  simp only [readView, Prod.mk.injEq] at e
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, e⟩ := e
  have l := congrArg (List.filterMap Sum.getLeft?) e
  have r := congrArg (List.filterMap Sum.getRight?) e
  simp only [List.filterMap_append, List.filterMap_map, Function.comp_def, Sum.getLeft?, Sum.getRight?, List.filterMap_none,
    List.filterMap_some, List.nil_append, List.append_nil, List.reverse_inj] at l r
  rw [l, r]

/-! ## A step makes two acts at most -/
abbrev Acts {α : Type} (p : Party α) (n : ℕ) : Prop := p.Calls Sum.isRight n
section
variable {α β : Type} {i n : ℕ} {m : Machine}
theorem Acts.act {x} {f : _ → Party β} {k : ℕ} (h : ∀ r, Acts (f r) k) : Acts (act x >>= f) (k + 1) := ⟨Nat.le_add_left 1 k, h⟩
theorem Acts.ora {x} {f : _ → Party β} {k : ℕ} (h : ∀ r, Acts (f r) k) : Acts (ora x >>= f) k := ⟨Nat.zero_le _, h⟩
theorem Acts.fetch {sid t new} {f : _ → Party β} {k : ℕ} (h : ∀ r, Acts (f r) k) : Acts (m.fetch sid t new >>= f) k :=
  ⟨Nat.zero_le _, fun _ => h _⟩
theorem Acts.enter {sid} {f : _ → Party β} {k : ℕ} (h : ∀ r, Acts (f r) k) : Acts (Machine.enter sid >>= f) k := ⟨Nat.zero_le _, h⟩
theorem acts_keying (sid t L) : Acts (m.keying i n sid t L) 2 := by
  unfold Machine.keying Machine.given
  split
  all_goals repeat' first | trivial | refine .act fun _ => ?_ | refine .ora fun _ => ?_ | refine .fetch fun _ => ?_ | dsimp only | split
theorem acts_join (sid t h b L) : Acts (m.join n sid t h b L) 2 := by
  unfold Machine.join Machine.given
  split
  all_goals repeat' first | trivial | refine .act fun _ => ?_ | refine .ora fun _ => ?_ | refine .fetch fun _ => ?_ | dsimp only | split
theorem acts_batch (sid t o h L) : Acts (m.batch i n sid t o h L) 2 := by
  unfold Machine.batch Machine.given
  split
  all_goals repeat' first | trivial | refine .act fun _ => ?_ | refine .ora fun _ => ?_ | refine .fetch fun _ => ?_ | dsimp only | split
theorem acts_hash (y : Bytes) : Acts (ora (.hash y)) 0 := ⟨le_rfl, fun _ => trivial⟩
theorem acts_pick (A mu w) : Acts (pick (ora <| .hash ·) A mu w) 0 :=
  (Prog.Calls.each fun _ => (acts_hash _).map).bind_le (fun _ => (Prog.Calls.each fun _ => (acts_hash _).map).bind_le
    (fun _ => Prog.Calls.pure _ 0) le_rfl) le_rfl
theorem acts_digest (pk msg) : Acts (digest (ora <| .hash ·) pk msg) 0 := by
  exact Prog.Calls.digest (k := 0) acts_hash pk msg
theorem acts_accepts (pk msg σ) : Acts (accepts (ora <| .hash ·) 55 pk msg σ) 0 := by
  exact Prog.Calls.accepts (k := 0) acts_hash 55 pk msg σ
theorem acts_online (sid a msg c L) : Acts (m.online i n sid a msg c L) 2 := by
  unfold Machine.online
  cases m.loaded sid with
  | none => trivial
  | some b =>
    refine .ora fun A => ?_
    dsimp only
    split
    case h_2 =>
      refine (acts_digest ..).bind_le (fun mu => Prog.Calls.bind_le ((acts_pick ..).bind_le (fun _ => Prog.Calls.pure _ 0) le_rfl)
        (b := 2) (fun r => ?_) le_rfl) le_rfl
      show Acts _ 2
      repeat' first | trivial | refine .act fun _ => ?_ | refine .ora fun _ => ?_ | refine .fetch fun _ => ?_ | dsimp only | split
    all_goals repeat' first | trivial | refine .act fun _ => ?_ | refine .ora fun _ => ?_ | refine .fetch fun _ => ?_ | dsimp only | split
theorem acts_gather (key msg pub W' Z) : Acts (m.gather n key msg pub W' Z) 2 := by
  refine .ora fun A => (acts_digest ..).bind_le (fun mu => (acts_pick ..).bind_le (b := 0) (fun p => ?_) le_rfl) (by decide)
  cases p with
  | none => trivial
  | some p => exact ((acts_accepts ..).bind_le (fun _ => Prog.Calls.pure _ 0) le_rfl).bind_le (fun _ => Prog.Calls.pure _ 0) le_rfl
theorem acts_step (x) : Acts (m.step i n x) 2 := by
  unfold Machine.step Machine.start
  repeat' first | exact acts_keying .. | exact acts_join .. | exact acts_batch .. | exact acts_online .. | exact acts_gather .. | trivial | refine .fetch fun _ => ?_ | refine .enter fun _ => ?_ | split | (unfold Option.elim; split)
end
theorem budget {f Q A} (hA : Capped f Q A) : Budget (protocol Q) (suite f) A (2 ^ 72) (2 ^ 180) 2 :=
  ⟨fun w => (hA.1 w).of_le fun x => by cases x <;> exact id,
    fun w => (hA.2 w).of_le fun x => by rcases x with _ | _ | _ | ⟨_, _ | _ | _ | _⟩ <;> exact id, fun _ _ x _ _ => acts_step x⟩
theorem small_guesses (f) : guesses (τ := τ) (suite f) (2 ^ 72) (2 ^ 180) 2 ≤ 1 / 2 ^ 149 := by
  have card (n : ℕ) : Fintype.card (Octets n) = 2 ^ (8 * n) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_mul]; rfl
  exact figure τ rounds (suite f) _ _ _ (card 32) (card 64) (card 64) le_rfl (Nat.le_of_ble_eq_true rfl) le_rfl le_rfl
omit kit in
theorem onWire_of (h : Forgeries) : OnWire := fun f Q C A hA => by
  have := ((h τ _ _ rounds (protocol Q) (suite f) (model Q) (.random IdealSigner.Oracle.law) C 4 _ _ _
    ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), []) (fun _ => .init, (.empty, 0), .init _)).1 A (budget hA)).2.1
  have r := running _ _ _ _ _ _ (.random IdealSigner.Oracle.law) f.hash readView
    (toCollision (τ := τ) (Γ := suite f) (leftOpen f Q C A) ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])) readView_injective
  unfold wireForgery forgery wireCost toHash
  unfold leftOpen at r ⊢
  unfold price at this
  refine this.trans (add_le_add (by convert le_rfl) (add_le_add (add_le_add (by convert le_rfl) (by convert r)) (small_guesses f)))
omit kit in
theorem toSigner_of (h : OnWire) (o : Online) : ToSigner := fun f Q C A hQ hA =>
  (h f Q C A hA).trans (add_le_add_left (o Q C _ hQ) _)
theorem bounded_of (h : OnWire) {f Q C A} {l : Loss} {α n M} (w : Within f Q A α n M)
    (s : Block.Within Q (simulator 2 A) α n (5 * M) → Block.Bounded Q C (simulator 2 A) l α n (5 * M)) : Bounded f Q C A l α n M := by
  obtain ⟨hQ, a1, a2, hA, hn, hM, le⟩ := w
  have calls := sameCalls τ _ _ _ rounds (protocol Q) (suite f) A 2
  have := s ⟨hQ, a1, a2, fun w => (((calls n).1 _ _ _ hn w).of_le fun x => by
    rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> exact id).law, fun w => ((calls M).2 hM w).law, by omega⟩
  have k := h f Q C A hA
  exact ⟨by linarith [this.1], by linarith [this.2]⟩
omit kit in
theorem composes_of (h : OnWire) (s : Block.Composes) : Composes := fun cap l ideal _ Q C _ α n _ hc w =>
  bounded_of h w (s cap l ideal Q C _ α n _ hc)
theorem secure_of (h : OnWire) {N : ℕ} {l : Loss} (s : Block.Secure N l) : Secure N l := fun _ Q C _ α n _ hb ha w =>
  bounded_of h w (s Q C _ α n _ hb ha)
omit kit in
theorem lines_of (h : OnWire) (s : Block.Lines) (s' : WideLines) : Lines :=
  ⟨⟨@secure_of lines18 h _ _ s.1, @secure_of lines18 h _ _ s.2⟩, @secure_of wide18 h _ _ s'.1, @secure_of wide18 h _ _ s'.2⟩
end Block.Wire
