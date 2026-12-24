import RobustTables.Proof.Batches.Over.Law.Dial

/-! # Exchanges between the draws under one name and the stream of the copy -/
noncomputable section
namespace RobustTables.Batch.Over.Guesses
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
open MoulinTables.Run.Laws
open MoulinTables.Run.Over (rootOf coinBits liftedBit wideBits narrowBits keyed)
open MoulinCores.Circuits (Bit number square bitAt number_bitAt bitAt_number number_lt turn_turn square_turn parity_turn)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f}

variable (F) in
/-- The keys, the draws and the stream under one name and one set of preparers. -/
abbrev Part := (F.Index → CoinKeys F.R × KitKeys F.R) × Raw F × (F.Sources × F.Values)
variable (C') (k : F.Streams)
/-- The stream of the copy. -/
def copyOf (w : Raw F) (h : F.Sources × F.Values) : F.Sources × F.Values :=
  dialed (C' := C') (withRounds k (roundsOf C' w)) h fun a => (kitsOf C' k w a).reply
/-- The draws with other numbers in the cells, such that the differences take the values e. -/
def redial (w : Raw F) (e : F.Index → Dial) : Raw F := ((w.1.1, fun a => ((w.1.2.1 a).1, (w.1.2.1 a).2.1, (w.1.2.1 a).2.2.1,
  (w.1.2.1 a).2.2.2 + (e a - (kitsOf C' k w a).reply)), w.1.2.2), w.2)
theorem redial_reply (w : Raw F) (e a) : (kitsOf C' k (redial C' k w e) a).reply = e a := by
  simp only [kitsOf, kitFrom, redial]; ring
/-- For a batch that is spoiled, the stream takes the difference of the kit. -/
def dial (z : Part F) : Part F :=
  (z.1, redial C' k z.2.1 fun a => shown (put' C' (withRounds k (roundsOf C' z.2.1)) z.2.2) 0 (.difference a), copyOf C' k z.2.1 z.2.2)
theorem redial_rounds (w : Raw F) (e) : roundsOf C' (redial C' k w e) = roundsOf C' w := rfl
theorem redial_back (w : Raw F) (e) : redial C' k (redial C' k w e) (fun a => (kitsOf C' k w a).reply) = w := by
  refine Prod.ext (Prod.ext rfl (Prod.ext (funext fun a => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))) rfl)) rfl
  show (w.1.2.1 a).2.2.2 + (e a - (kitsOf C' k w a).reply) + ((kitsOf C' k w a).reply - (kitsOf C' k (redial C' k w e) a).reply) = (w.1.2.1 a).2.2.2
  rw [redial_reply]; ring
theorem copy_redial (w : Raw F) (e h) : copyOf C' k (redial C' k w e) h = dialed (C' := C') (withRounds k (roundsOf C' w)) h e := by
  simp only [copyOf, redial_rounds, redial_reply]
theorem shown_copy (w : Raw F) (h a) : shown (put' C' (withRounds k (roundsOf C' w)) (copyOf C' k w h)) 0 (.difference a) = (kitsOf C' k w a).reply :=
  shown_difference ..
theorem dial_dial : Involutive (dial C' k) := by
  rintro ⟨τ, w, h⟩
  simp only [dial, redial_rounds, shown_copy, redial_back, copy_redial]
  rw [copyOf, dialed_back]

/-- The stream takes the secrets of the items. -/
def secrets (e : Toss ≃ F.R.K × F.R.K) (z : Part F) : Part F := let y := swap C' k e ((z.2.2, roundsOf C' z.2.1), z.2.1.1)
  (z.1, (y.2, z.2.1.2), y.1.1)
variable {C'} in
theorem swap_rounds (e) (w : Raw F) (h) : (swap C' k e ((h, roundsOf C' w), w.1)).1.2 = roundsOf C' w := by
  funext U a
  show (if U = C' then roundsOf C' w U a else _) = roundsOf C' w U a
  split_ifs with c
  · rfl
  · exact (if_neg c).symm
variable {C'} in
theorem spread_rounds (ok : F.Ok) (w : Raw F) (a) : spread (C' := C') (fun U => roundsOf C' w U a) = (w.1.2.1 a).1 :=
  (spread_congr (g' := gather (C' := C') (w.1.2.1 a).1) fun _ c => if_neg c).trans (spread_gather ok _)
theorem secrets_rounds (ok : F.Ok) (e) (z : Part F) : roundsOf C' (secrets C' k e z).2.1 = roundsOf C' z.2.1 := by
  funext U a
  show (if U = C' then _ else gather (C' := C') (spread (C' := C') fun U => roundsOf C' z.2.1 U a) U) = _
  rw [spread_rounds ok]; rfl
theorem secrets_secrets (ok : F.Ok) (e) : Involutive (secrets C' k e) := fun z => by
  have s := swap_swap C' k e ok ((z.2.2, roundsOf C' z.2.1), z.2.1.1)
  have t : swap C' k e (((secrets C' k e z).2.2, roundsOf C' (secrets C' k e z).2.1), (secrets C' k e z).2.1.1) =
      ((z.2.2, roundsOf C' z.2.1), z.2.1.1) := by
    rw [secrets_rounds C' k ok]
    refine Eq.trans (congrArg (swap C' k e) ?_) s
    exact Prod.ext (Prod.ext rfl (swap_rounds k e z.2.1 z.2.2).symm) rfl
  show (z.1, ((swap C' k e _).2, z.2.1.2), (swap C' k e _).1.1) = z
  rw [t]
/-- The pieces of the masks go back. -/
def masks (z : Part F) : Part F := (z.1, ((fun a => ((z.2.1.1.1 a).1, (z.2.1.1.1 a).2.1, z.2.2.1.r a, (z.2.1.1.1 a).2.2.2), z.2.1.1.2), z.2.1.2),
  { z.2.2.1 with r := fun a => (z.2.1.1.1 a).2.2.1 }, z.2.2.2)
theorem masks_masks : Involutive (masks (F := F)) := fun _ => rfl
/-- The stream takes the keys. -/
def keys (z : Part F) : Part F := let h := z.2.2.1
  let own {β : Type} [AddCommGroup β] (l : p.Party) (v : β) (g : F.Sources → β) : β := if l ∈ C'.1 then v else g h + ∑ U with U ≠ C' ∧ l ∉ U.1, g (k U).1
  let all {β : Type} [AddCommGroup β] (g : F.Sources → β) : β := g h + ∑ U with U ≠ C', g (k U).1
  (fun a => (fun l => (own l ((z.1 a).1 l).1 (·.toss a (.inr (l, 0))), all (·.toss a (.inr (l, 1))), all (·.toss a (.inr (l, 2)))),
      fun l => ((own l ((z.1 a).2 l).1.1 (·.seed a l false), own l ((z.1 a).2 l).1.2 (·.seed a l true)),
        own l ((z.1 a).2 l).2.1 (·.guard a l false), all (·.guard a l true))),
    z.2.1, keyed C' k (fun a => (z.1 a).1) (fun a => (z.1 a).2) z.2.2)
theorem keys_tables (z : Part F) : (keys C' k (keys C' k z)).1 = z.1 := by
  refine funext fun a => Prod.ext (funext fun l => ?_) (funext fun l => ?_) <;> by_cases c : l ∈ C'.1 <;> simp [keys, keyed, c]
theorem keys_seed (z : Part F) : (keys C' k (keys C' k z)).2.2.1.seed = z.2.2.1.seed := by
  funext a l b
  by_cases c : l ∈ C'.1 <;> cases b <;> simp [keys, keyed, c]
theorem keys_guard (z : Part F) : (keys C' k (keys C' k z)).2.2.1.guard = z.2.2.1.guard := by
  funext a l b
  by_cases c : l ∈ C'.1 <;> cases b <;> simp [keys, keyed, c]
theorem keys_toss (z : Part F) : (keys C' k (keys C' k z)).2.2.1.toss = z.2.2.1.toss := by
  funext a x
  match x with
  | .inl _ => rfl
  | .inr (l, 0) => by_cases c : l ∈ C'.1 <;> simp [keys, keyed, c]
  | .inr (l, 1) => exact add_sub_cancel_right ..
  | .inr (l, 2) => exact add_sub_cancel_right ..
theorem keys_keys : Involutive (keys C' k) := fun z => by
  refine Prod.ext (keys_tables C' k z) (Prod.ext rfl (Prod.ext ?_ rfl))
  show Frame.Sources.mk _ _ _ _ _ _ _ _ (keys C' k (keys C' k z)).2.2.1.seed (keys C' k (keys C' k z)).2.2.1.guard
    (keys C' k (keys C' k z)).2.2.1.toss = z.2.2.1
  rw [keys_seed, keys_guard, keys_toss]; rfl

/-- The exchange under a guess, and its inverse. -/
def forth (e : Toss ≃ F.R.K × F.R.K) (b : Bool) (z : Part F) : Part F := if b then dial C' k z else keys C' k (masks (secrets C' k e z))
def back (e : Toss ≃ F.R.K × F.R.K) (b : Bool) (z : Part F) : Part F := if b then dial C' k z else secrets C' k e (masks (keys C' k z))
theorem back_forth (ok : F.Ok) (e b) (z : Part F) : back C' k e b (forth C' k e b z) = z := by
  cases b
  · simp only [back, forth, Bool.false_eq_true, if_false]
    rw [keys_keys, masks_masks, secrets_secrets C' k ok]
  · simp only [back, forth, if_true]
    exact dial_dial C' k z
theorem masks_rounds (z : Part F) : roundsOf C' (keys C' k (masks z)).2.1 = roundsOf C' z.2.1 := rfl
theorem forth_rounds (ok : F.Ok) (e b) (z : Part F) : roundsOf C' (forth C' k e b z).2.1 = roundsOf C' z.2.1 := by
  cases b
  · simp only [forth, Bool.false_eq_true, if_false]
    rw [masks_rounds, secrets_rounds C' k ok]
  · exact redial_rounds ..
theorem masks_mask (z : Part F) (a) : ((keys C' k (masks z)).2.1.1.1 a).2.2.1 = z.2.2.1.r a := rfl
theorem forth_mask (e b) (z : Part F) (a) : ((forth C' k e b z).2.1.1.1 a).2.2.1 = (z.2.1.1.1 a).2.2.1 := by
  cases b
  · simp only [forth, Bool.false_eq_true, if_false]
    rw [masks_mask]; rfl
  · rfl

/-- What the exchange gives for a batch that is not spoiled. -/
theorem forth_false (ok : F.Ok) (z : Part F) : let k' := withRounds k (roundsOf C' z.2.1); let w := z.2.1
    let u := put' C' k' (forth C' k (.ofBijective _ ok.coin) false z).2.2
    (∀ y, Shows y → shown u 0 y = shown (put' C' k' (copyOf C' k w z.2.2)) 0 y) ∧ ∀ a,
      nonceX u a = (nonceFrom (F := F) 0 0 (w.1.1 a)).x ∧ ∑ U, (u U).1.μ a = (w.1.1 a).2.2.2 ∧ kitOf C' u a = kitsOf C' k w a ∧
      F.R.enc (w.1.2.2 a) = tossOf u a ∧ Run.Over.Keys C' u a (z.1 a).1 (z.1 a).2 := by
  intro k' w u
  let e : Toss ≃ F.R.K × F.R.K := .ofBijective _ ok.coin
  let y : Old F × Fresh F := ((z.2.2, roundsOf C' w), w.1)
  let km (a : F.Index) := spread (C' := C') fun U => (k U).1.mask a
  have A : Alike u (put' C' k (swap C' k e y).1.1) := alike k _ rfl rfl rfl rfl
  have B : Alike (put' C' k' z.2.2) (put' C' k y.1.1) := alike k _ rfl rfl rfl rfl
  have known (a) : ∑ i, scaled (km a i, (w.1.2.1 a).1 i) = rest C' k' fun t => scaled (t.mask a, t.round a) := by
    rw [rest, ← sum_known ok fun U => scaled ((k' U).1.mask a, (k' U).1.round a)]
    refine sum_congr rfl fun i _ => congrArg scaled (Prod.ext (spread_eq ok (fun U => (k U).1.mask a) i) ?_)
    show _ = if _ then _ else _
    rw [if_neg (order C' ok i).2, gather_eq ok _ (order C' ok i).2]; simp [w]
  have D (a) : shown u 0 (.difference a) = (kitsOf C' k w a).reply := by
    simp only [Run.Over.shown, A.root, A.coin, swap_coin]
    rw [swap_number, sum_put _ _ fun t => scaled (t.mask a, t.round a), ← known, add_comm (scaled _)]; rfl
  refine ⟨fun x hx => ?_, fun a => ⟨?_, ?_, ?_, ?_, keys_keyed k _ _ _ _ a⟩⟩
  · cases x with
    | square r => rw [copyOf, shown_square]; simp only [Run.Over.shown, A.root, B.root, swap_root, square_turn]
    | lifted l =>
      have two : ∀ x y z : Bit, y + (z + x + y) = x + z := by decide
      rw [copyOf, shown_lifted]
      simp only [Run.Over.shown, A.root, B.root, A.lifted, B.lifted, swap_parity, swap_lifted, wanted]
      exact two ..
    | difference a => rw [copyOf, shown_difference, D]
    | _ => exact hx.elim
  · simp only [nonceX, A.wide, A.narrow, swap_wide, swap_narrow]; rfl
  · rw [sum_put _ _ (·.μ a)]; exact sub_add_cancel ..
  · rw [kitOf, D, A.coin, swap_coin, spread_congr (g' := fun U => (k U).1.mask a) fun U n => by simp only [u, put', if_neg n]; rfl,
      spread_congr (g := fun U => (u U).1.round a) (g' := fun U => roundsOf C' w U a) fun U n => by simp only [u, put', if_neg n]; rfl,
      spread_rounds ok, show u C' = _ from put_self ..]
    rfl
  · rw [tossOf, sum_put _ _ (·.toss a (.inl false)), sum_put _ _ (·.toss a (.inl true))]
    exact Prod.ext (sub_add_cancel ..).symm (sub_add_cancel ..).symm

end RobustTables.Batch.Over.Guesses
