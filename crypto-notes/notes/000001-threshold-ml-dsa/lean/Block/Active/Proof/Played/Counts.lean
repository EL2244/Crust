import Block.Active.Proof.Played.Whole
import Block.Active.Proof.Played.EngineCounts
import Block.Active.Proof.Orderly
/-! # The calls of the relay and of the forger, and the order of their moves -/
set_option maxRecDepth 8000
noncomputable section
namespace Block.Active.Played
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Suite MoulinBlock.Active
open Block.Joined (Params kit Members Job Entry rules keyingOf dealtOf pubOf Slot Lives Takes enrol handed taskOf Live layout)
open MoulinBlock.Engine (Crs Piece Kept Tossed scene)
open MoulinBlock.EngineWire (Limits)
open MoulinBlock.EngineWire.Played (nonces)
open Block.Joined.Layout (coinOf unlisted)
open IdealSigner (Oracle)
open MoulinUnaided.Played Block.Middle
open Block.Witness (mem_pure mem_unif One set_set set_runs lift_zero table sig0 accepts_table pick0)
open Block.Joined.Path (two two_zero two_one two_set shift_eq fixed_map' Tried)
open MoulinUnaided.Joined.Path (upto liftVec_neg phase_neg unpack_pack)
open MoulinTracked.Signer (row)
open MoulinBlock.EngineWire.Played (Ends Holds top trimmed)
set_option linter.unusedSectionVars false
variable [Params]
deriving instance Countable for MoulinBlock.Engine.Kind
deriving instance Countable for MoulinBlock.Engine.Task
theorem numbers (G : Moulin.Engine.Setup) (k : ℕ) : ∃ (name : ℕ → MoulinBlock.EngineWire.Name G) (num : MoulinBlock.EngineWire.Name G → ℕ → Piece → ℕ),
    ∀ s a d, name (num s a d) = s ∧ num s a d % (k + 1) = a % (k + 1) := by
  have : Nonempty (MoulinBlock.EngineWire.Name G × Piece) := ⟨(⟨.make 0⟩, fun _ => .inr 0), 0⟩
  obtain ⟨c, hc⟩ := Countable.exists_injective_nat (MoulinBlock.EngineWire.Name G × Piece)
  have q (x a) : ((k + 1) * c x + a % (k + 1)) / (k + 1) = c x := by
    rw [Nat.mul_add_div k.succ_pos, Nat.div_eq_of_lt (Nat.mod_lt _ k.succ_pos), add_zero]
  refine ⟨fun n => (invFun c (n / (k + 1))).1, fun s a d => (k + 1) * c (s, d) + a % (k + 1), fun s a d => ⟨?_, ?_⟩⟩
  · simp only [q, leftInverse_invFun hc (s, d)]
  · rw [Nat.mul_add_mod, Nat.mod_mod]
variable {T : Tools G₃} {c : Move (Real (closed caps T limits 4) T.suite) → Bool} {k s h a b : ℕ}
/-- A relay that may stop makes at most `n` marked moves. -/
def Few {α : Type} (c : Move (Real (closed caps T limits 4) T.suite) → Bool) (p : Net T α) (n : ℕ) : Prop := Prog.Calls c p.run n
theorem Few.bind {α β : Type} {p : Net T α} {f : α → Net T β} (hp : Few c p a) (hf : ∀ x, Few c (f x) b) : Few c (p >>= f) (a + b) :=
  Prog.Calls.bind hp fun | some x => hf x | none => trivial
theorem Few.need {α β : Type} {x : Option α} {f : α → Net T β} (hf : ∀ x, Few c (f x) b) : Few c (need x >>= f) b := by
  cases x; exacts [trivial, hf _]
open MoulinBlock.EngineWire.Played (Used isG calls_session crowd)
abbrev Step (T : Tools G₃) := Move (Real (closed caps T limits 4) T.suite)
/-- The input takes up no block. -/
def Still : Command τ ⊕ In × T.suite.Proof → Prop | .inl (.other (.coin ..)) => False | _ => True
/-- The weights of an oracle call, a step that takes up no block, and a call of the hash of commitments. -/
structure Weighs (c : Step T → Bool) (k s h : ℕ) : Prop where
  ora : ∀ z, (c (.oracle z)).toNat ≤ k
  step : ∀ i n x, Still x → (c (.step i n x)).toNat ≤ s
  hash : ∀ y, (c (.ideal none (.inr y))).toNat ≤ h
  crs : c (.ideal none (.inl .crs)) = false
/-- The weights of the moves of a session in the engine. -/
def Weighed (c : Step T → Bool) (a b : ℕ) (t : Job trio {2} 256) (o : ℕ) (v : Piece → ℕ × Entry) : Prop :=
  ∀ x, Used (F := face caps trio {2} 256) t o v x → (c (.ideal none (.inl (.engine (.inl x))))).toNat ≤ if isG x then b else a
theorem few_session {t o v} (ha : Weighed c a b t o v) (u n) :
    Few c (OptionT.lift ((MoulinBlock.EngineWire.Played.session T.wider t o u (rules 4) n v).via inEngine)) (7 * a + 12 * b + n * (3 * a + 16 * b)) :=
  Prog.Calls.bind (b := 0) ((Prog.Calls.via (k := 1) (o := fun y => c (.ideal none (.inl (.engine y)))) (fun y => Prog.Calls.bind (p := resource _) (b := 0)
    ⟨(one_mul _).ge, fun _ => trivial⟩ fun r => by cases r.join; exacts [.sample _ _, trivial]) (calls_session le_rfl _ _ _ _ _ _ _ ha)).mono (one_mul _).le) fun _ => trivial
section
variable (W : Weighs c k s h)
include W
theorem few_ora (z) : (oracle (T := T) z).Calls c k := ⟨W.ora z, fun _ => trivial⟩
theorem few_go {i n x e} (q : Still (T := T) (x.map id (·, e)) := by trivial) : Few c (go (T := T) i n x e) s := Prog.Calls.map ⟨W.step _ _ _ q, fun _ => trivial⟩
theorem few_round {n x e w} (q : ∀ e, Still (T := T) (x.map id (·, e)) := by exact fun _ => trivial) : Few c (round (T := T) n x e w) (s + s) :=
  (few_go W (q _)).bind fun _ => (few_go W (q _)).bind (b := 0) fun _ => .need fun _ => .need fun _ => trivial
theorem few_both {n x e} : Few c (both (T := T) n x e) (s + s) := (few_go W).bind fun _ => (few_go W).bind (b := 0) fun _ => trivial
theorem few_vow {n x p w} : Few c (vow (T := T) n x p w) (s + (s + (h + (s + s)))) := (few_go W).bind fun _ => (few_go W).bind fun _ => .need fun _ => .need fun _ =>
  Few.bind (p := .mk (resource _)) ⟨W.hash _, fun _ => trivial⟩ fun _ => (few_go W).bind fun _ => (few_go W).bind (b := 0) fun _ =>
    .need fun _ => .need fun _ => trivial
theorem few_keygen (sid me) : Few c (keygen (T := T) sid me) (2 * k + 16 * s + 2 * h) :=
  have o' (z) : Few c (OptionT.lift (oracle (T := T) z)) k := (few_ora W z).bind (b := 0) fun _ => trivial
  Prog.Calls.mono (Few.bind (few_round W) fun _ => (few_round W).bind fun _ => (few_vow W).bind fun _ => (o' _).bind fun _ => (o' _).bind fun _ =>
    (few_round W).bind fun _ => (few_vow W).bind fun _ => .need fun _ => .need fun _ => (few_both W).bind (b := 0) fun _ => trivial) (by omega)
theorem few_sign (key old y pub msg) : Few c (sign (T := T) key old y pub msg) (18 * s + h) :=
  Prog.Calls.mono (Few.bind (few_round W) fun _ => (few_vow W).bind fun _ => (few_both W).bind fun _ => (few_round W).bind fun _ => (few_round W).bind fun _ =>
    (few_round W).bind fun _ => (few_round W).bind fun _ => (few_go W).bind fun _ => (few_go W).bind (b := 0) fun _ => trivial) (by omega)
theorem few_opening {num} (ha : ∀ v : Piece → Entry, Weighed c a b made 0 fun d => (0, v d)) :
    Few c (opening T num) (2 * k + 16 * s + 2 * h + 70 * a + 348 * b) :=
  Prog.Calls.mono (Few.bind (p := .mk (resource _)) (a := 0) ⟨by rw [W.crs]; exact le_rfl, fun _ => trivial⟩ fun _ =>
    (few_session (ha _) _ 21).bind fun _ => .need fun _ => (few_keygen W ..).bind (b := 0) fun _ => trivial) (by omega)
theorem few_bet {β : Type} (f : _ → _ → β) (key : Key) (msg) : (do
    let A ← oracle (T := T) (.expandA key.1)
    let mu ← Prog.via oracle (digest (fun y => call (Oracle.hash y)) ⟨key.1, A, key.2⟩ msg)
    let y ← oracle (.hash (mu ++ w1Encode (highBits (A.app (offsetVec 0)))))
    pure (f key y)).Calls c (4 * k) :=
  (few_ora W _).bind_le (fun _ => (Prog.Calls.via (k := k) (o := fun _ => true) (fun z => (few_ora W z).mono (by simp))
    (Prog.Calls.digest (k := 1) (fun _ => Prog.Calls.call_one _) _ _)).bind fun _ => (few_ora W _).bind (b := 0) fun _ => trivial) (by omega)
/-- What follows the take-up of the block. -/
def later (key : Key) (old : ℕ) (u : Crs G₃) (msg : Bytes) : Net T Key := do
  let (passed, _, _, told) ← OptionT.lift ((MoulinBlock.EngineWire.Played.session T.wider (loaded old) 2 u (rules 4) 15
    fun _ => ((2, ⟨0, key, 0, 0⟩) : ℕ × Entry)).via inEngine)
  need passed
  let told ← need told
  sign key old (coinOf told) (pubOf (loaded old) (Joined.Layout.opened told) (0 : Fin 238)) msg
  pure key
theorem few_later {key old u msg} (ha : Weighed c a b (loaded old) 2 fun _ => (2, ⟨0, key, 0, 0⟩)) :
    Few c (later (T := T) key old u msg) (18 * s + h + 52 * a + 252 * b) :=
  Prog.Calls.mono ((few_session ha _ 15).bind fun _ => .need fun _ => .need fun _ => (few_sign W ..).bind (b := 0) fun _ => trivial) (by omega)
end
theorem few_taking {j} (hj : ∀ i n old, (c (.step i n (.inl (.other (.coin 2 old))))).toNat ≤ j) (old) : Few c (taking (T := T) old) (j + j) :=
  Few.bind (p := go ..) (Prog.Calls.map ⟨hj .., fun _ => trivial⟩) fun _ => Few.bind (p := go ..) (b := 0) (Prog.Calls.map ⟨hj .., fun _ => trivial⟩) fun _ => trivial
theorem calls_both {j} (W : Weighs c k s h) (hj : ∀ i n old, (c (.step i n (.inl (.other (.coin 2 old))))).toNat ≤ j)
    (ha : ∀ t o (v : Piece → Entry), Weighed c a b t o fun d => (o, v d)) (num msg) {m} (le : 6 * k + 34 * s + 3 * h + 122 * a + 600 * b + 2 * j ≤ m) :
    (relay T num msg).Calls c m ∧ (forger T num msg).Calls c m :=
  ⟨(Prog.Calls.map (Few.bind (few_opening W (ha _ _)) fun x => (few_taking hj _).bind fun _ => few_later W (ha _ _ fun _ => _))).mono (by omega),
    Prog.Calls.bind_le (few_opening W (ha _ _)) (fun _ => few_bet W (fun key y => (⟨⟨key, com⟩, msg, take 48 y, offsetVec 0, fun _ => false⟩ : Forgery τ)) _ msg) (by omega)⟩

/-! ## The order of moves -/
section
variable {Q α β : Type} {R : Q → Type} {κ : Q → Mark} {D : Set ℕ}
def stops (κ : Q → Mark) (c : Option ℕ) (y : Q) : Bool := match κ y with | .reply n => c = some n | .other => false | _ => true
theorem orderly_then {c} {p : Prog Q R α} {f : α → Prog Q R β} (hp : p.Calls (stops κ c) 0) (hD : ∀ n ∈ c, n ∉ D)
    (hf : ∀ a D, (∀ n ∈ c, n ∉ D) → Orderly κ (f a) D) : Orderly κ (p >>= f) D := by
  induction p generalizing D with
  | ret a => exact hf a D hD
  | draw _ k ih => exact fun b => ih b (hp b) hD
  | ask y k ih =>
    have e : stops κ c y = false := by have := hp.1; cases h : stops κ c y <;> simp_all
    refine ⟨fun q => by simp [stops, q] at e, fun n _ q => by simp [stops, q] at e, fun r => ih r (by have := hp.2 r; rwa [e] at this) ?_⟩
    rintro n hn (q | q)
    exacts [hD n hn q, by simp [stops, show κ y = _ from q, show c = _ from hn] at e]
theorem orderly_free {p : Prog Q R α} (hp : p.Calls (stops κ none) 0) : Orderly κ p D := by
  rw [← bind_pure p]; exact orderly_then hp nofun fun _ _ _ => trivial
end
variable {K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
def mark (κ : Capsule K₀) (σ : Slots) (X : Type) (y : Step T) : Mark := onWire (κ := κ) (σ := σ) (X := X) (.inl y)
theorem still_stops (c) : Weighs (stops (mark (T := T) κ σ X) c) 0 0 0 :=
  ⟨fun _ => le_rfl, fun _ _ x q => by rcases x with (_ | _ | _ | _ | _ | (_ | _ | _ | _ | _)) | _ <;> first | exact le_rfl | exact q.elim, fun _ => le_rfl, rfl⟩
theorem engine_stops {c t o} {v : Piece → Entry} (hc : ∀ n ∈ c, o + (crowd t).length ≤ n) : Weighed (stops (mark (T := T) κ σ X) c) 0 0 t o fun d => (o, v d) := fun x u => by
  rw [ite_self]
  cases x with
  | reply n =>
    exact (congrArg Bool.toNat (decide_eq_false fun e => absurd (hc n e) (not_le.2 u))).le
  | pass n w =>
    obtain ⟨rfl, d, rfl⟩ := u
    simp [stops, mark, onWire]
  | _ => exact le_rfl
theorem crowd_made : (crowd (G := G₃) made).length = 2 := by
  rw [MoulinBlock.EngineWire.Played.crowd_length, show made.old ∪ made.new = univ from (union_self _).trans on_eq, bad_eq]; (first | decide | exact of_decide_eq_true rfl)
theorem orderly_both (num msg) : Orderly (mark κ σ X) (relay T num msg) ∅ ∧ Orderly (mark κ σ X) (forger T num msg) ∅ := by
  have op (c) (hc : ∀ n ∈ c, 2 ≤ n) : Few (stops (mark (T := T) κ σ X) c) (opening T num) 0 :=
    few_opening (still_stops c) fun _ => engine_stops fun n hn => by rw [crowd_made]; exact hc n hn
  refine ⟨Orderly.map (orderly_then (c := some 2) (p := (opening T num).run) (op _ (by rintro _ ⟨⟩; rfl)) (fun _ _ => id) fun r D hD => ?_),
    orderly_free (Prog.Calls.bind (a := 0) (b := 0) (op _ nofun) fun _ =>
      few_bet (still_stops none) (fun key y => (⟨⟨key, com⟩, msg, take 48 y, offsetVec 0, fun _ => false⟩ : Forgery τ)) _ msg)⟩
  rcases r with _ | ⟨key, old, u⟩
  · trivial
  refine Orderly.bind (m := .join 2) (p := (taking old).run) (few_taking (j := 0) (fun _ _ _ => (congrArg Bool.toNat (off_same rfl)).le) old) nofun
    (fun n hn e => hD 2 rfl (by cases e; exact hn)) fun r => ?_
  cases r with
  | none => trivial
  | some _ => exact orderly_free (p := (later key old u msg).run) (few_later (still_stops none) (engine_stops (v := fun _ => _) nofun))
end Block.Active.Played
