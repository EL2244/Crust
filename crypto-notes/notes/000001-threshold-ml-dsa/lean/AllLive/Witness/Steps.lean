import AllLive.Witness.Zeros
/-! # The steps of a party on oracles that give zeros -/
noncomputable section
namespace AllLive.Witness
open Classical Common Function
open Rime.Live (samp_of fine fine_ball times_eq fine_energy)
open Rime.Live.Sign (ev ev_bind ev_each ev_map ev_pure ev_call ev_sample ev_mem mem_unif)
open Finset hiding image
open Rime (Strings gaussianSample)
open Rime.Lemmas.Sampler (ladder)
attribute [local irreducible] gaussianSample pack unpack Row.Passes Rime.cells Row.choose Row.accept w1Encode Common.sampleInBall fine

/-- All answers are zero, but for the hash of FIPS 204 and the bytes of the sampler. -/
def zeros : (z : Ora row toy) → z.Ans
  | .inl _ => fine
  | .inr x => match x with
    | .nonce .. => nonce_zero.choose | .scorePad .. => pad_zero.choose
    | .deal _ u => match u with | .rho | .bytes .. | .seed .. | .key .. | .coins _ => 0
    | .expandS _ => fours
    | .expandA _ | .parcelPad _ | .parcelTag .. | .parcel _ | .group _ | .token .. | .seed _ | .commit ..
    | .commitPad .. | .session .. | .label .. | .coin .. | .mask .. => 0
theorem zeros_mem (z : Ora row toy) : zeros z ∈ z.law.support := by
  rcases z with y | x
  · exact mem_unif _
  · cases x with
    | deal _ u => cases u <;> exact mem_unif _
    | _ => exact mem_unif _
@[simp] theorem at_expandA (a) : ev (α := Mat) zeros (H (.expandA a)) = 0 := rfl
@[simp] theorem at_parcelPad (a) : ev (α := Share row) zeros (H (.parcelPad a)) = 0 := rfl
@[simp] theorem at_parcelTag (a b c d) : ev (α := Rime.Key) zeros (H (.parcelTag a b c d)) = 0 := rfl
@[simp] theorem at_parcel (a) : ev (α := Rime.Key) zeros (H (.parcel a)) = 0 := rfl
@[simp] theorem at_group (a) : ev (α := Dig) zeros (H (.group a)) = 0 := rfl
@[simp] theorem at_token (a b c d) : ev (α := Dig) zeros (H (.token a b c d)) = 0 := rfl
@[simp] theorem at_seed (a) : ev (α := Seed) zeros (H (.seed a)) = 0 := rfl
@[simp] theorem at_commit (a b c) : ev (α := Dig) zeros (H (.commit a b c)) = 0 := rfl
@[simp] theorem at_commitPad (a b c d) : ev (α := Pad row.bits) zeros (H (.commitPad a b c d)) = 0 := rfl
@[simp] theorem at_session (a b c d) : ev (α := Dig) zeros (H (.session a b c d)) = 0 := rfl
@[simp] theorem at_label (a b) : ev (α := Dig) zeros (H (.label a b)) = 0 := rfl
@[simp] theorem at_coin (a b) : ev (α := Fin row.K → Rime.B 8) zeros (H (.coin a b)) = 0 := rfl
@[simp] theorem at_mask (a b c) : ev (α := Vec 5 (Rime.B 10)) zeros (H (.mask a b c)) = 0 := rfl
@[simp] theorem at_rho (b) : ev (α := Rho) zeros (H (.deal b .rho)) = 0 := rfl
@[simp] theorem at_key (b i j) : ev (α := Rime.Key) zeros (H (.deal b (.key i j))) = 0 := rfl
@[simp] theorem at_coins (b i) : ev (α := Rime.Key) zeros (H (.deal b (.coins i))) = 0 := rfl
@[simp] theorem at_nonce (a b) : ev (α := Strings) zeros (H (.nonce a b)) = nonce_zero.choose := rfl
@[simp] theorem at_scorePad (a b c) : ev (α := Strings) zeros (H (.scorePad a b c)) = pad_zero.choose := rfl
theorem ev_fips (y : Bytes) : ev zeros (fips y : Code row toy Out) = fine := rfl
theorem ok : row.Ok := (rowsFit _ (by simp [rows])).1
theorem mix_zero (s : Share row) : s.mix 0 = s :=
  Prod.ext (funext fun _ => by simp [Share.mix, Rime.xor]) (funext fun _ => funext fun _ => by simp [Share.mix, Rime.xor])
theorem high_zero : high 0 = 0 := by funext p; simp [high_form, modpm]
theorem low_zero : low 0 = 0 := by funext p; simp [low_form, modpm]
def head₀ : Head := ⟨0, 0, 0⟩
def dealt₀ : Dealt row toy := ⟨⟨head₀, 0⟩, fun _ => ((0 : Rime.Key), (pack 0, 0), 0), 0, 0⟩
def group₀ : Group := ⟨0, ⟨0, 0, 0⟩, 0⟩
def signer₀ (i : row.Party) : Signer row := ⟨group₀, i, 0, 0⟩
theorem ev_piece (b i) : ev zeros (firstPiece (fun u => H (.deal b u)) i (List.finRange 32)) = some 0 := by
  have : ev zeros (drawPiece (κ := toy) (fun u => H (.deal b u)) i 0) = 0 := window_zero i
  rw [List.finRange_succ, firstPiece, ev_bind, this, if_pos (passes_zero ok)]; rfl
theorem ev_deal (b) {ek : row.Party → toy.EK} (fit : Injective ek) :
    ev zeros (deal (fun u => H (.deal b u)) (encapsulate (fun u => H (.deal b u)) ek) ek) = some dealt₀ := by
  unfold deal
  rw [if_pos ⟨fun _ => rfl, fit⟩]
  simp only [ev_bind, ev_each, ev_piece, Option.isSome_some, implies_true, if_true, Option.getD_some, sum_const_zero, image_zero,
    high_zero, low_zero, wrap, ev_pure, encapsulate, ev_map, mix_zero, at_rho, at_key, at_coins, at_parcelPad,
    at_parcelTag, at_parcel]
  rfl
theorem ev_group : ev zeros (groupOf dealt₀.record) = group₀ := by
  have : scaleUp 0 = 0 := by funext p; simp [scaleUp]
  simp only [groupOf, ev_bind, ev_pure, at_group, at_expandA, dealt₀, head₀, group₀, modq_zero, add_zero, this]
theorem ev_load (i dk) : ev zeros (load dealt₀.record i dk (dealt₀.parcels i)) = some (signer₀ i) := by
  have u : unpack (pack 0) = 0 := Proof.packs row 0 ok (passes_zero ok)
  unfold load
  rw [ev_bind, if_pos (by rfl), ev_bind, if_pos (by rfl), ev_bind, at_parcelPad]
  simp only [mix_zero, dealt₀, u, if_pos (passes_zero ok), ev_map]
  exact congrArg (fun g => some (⟨g, i, 0, 0⟩ : Signer row)) ev_group
theorem whole_zero {n : ℕ} : whole (fun _ : Fin n => some (0 : Pair)) = some 0 := by simp [whole]; rfl
def committed₀ : Committed row := ⟨0, 0, 0, 0⟩
theorem cell_zero : row.cell 0 = 0 := by funext p; simp [Row.cell]
theorem ev_commit (i f) : ev zeros (commit (signer₀ i) f) = some (committed₀, 0) := by
  have e : gaussianSample (32 * row.V, 1) (row.V, 1) nonce_zero.choose = some 0 := nonce_zero.choose_spec
  simp only [commit, ev_bind, ev_each, ev_map, ev_pure, at_token, at_seed, at_commit, at_nonce, at_commitPad, e, whole_zero, Option.map_some,
    Pi.zero_apply, image_zero,
    cell_zero, add_zero]
  rfl
def session₀ : Session row := ⟨take 64 fine, 0, 0, 0⟩
theorem ev_reveal (i) : ev zeros (reveal (signer₀ i) committed₀ [] [] 0 0) = some session₀ := by
  unfold reveal; rw [if_pos ⟨Nat.zero_lt_succ _, rfl⟩]; rfl
def pick₀ : Pick := ⟨take 48 fine, Common.sampleInBall fine⟩
theorem ev_steer (mu) : ev zeros (row.steer fips 0 0 mu (row.opened 0)) = some pick₀ := by
  simp only [Row.steer, ev_bind, ev_each, ev_map, ev_pure, ev_fips, choose_zero (ρ := row) (by decide) cells_zero.2 fine_filter, Option.map_some, pick₀]
def flagged₀ : Flagged row := ⟨0, 0, fun _ => some pick₀, fun _ => true⟩
theorem ev_flag_of {r : Row} {κ : Kem} (g : (z : Ora r κ) → z.Ans) (s : Signer r) (c e sds) (p : Pick) (lb : Dig)
    (h : (fun j => ev (α := Dig) g (H (.commit s.g.gid j (sds j)))) = e.cms)
    (hp : ∀ k, ev g (r.steer fips s.g.pk.A s.g.t e.mu (r.opened (e.sum k - ∑ j, ev (α := Pad r.bits) g (H (.commitPad s.g.gid j (sds j) k))))) = some p)
    (hl : ∀ x, ev (α := Dig) g (H (.label e.ssid x)) = lb)
    (hG : ∀ lb n, gaussianSample (2 ^ 31, 1) (1, 1) (ev (α := Strings) g (H (.scorePad c.tk lb n))) = some 0)
    (ha : ∀ lb k, r.accept s.x (c.y k) p.c (r.padValues 0 k) (ev (α := Fin r.K → Rime.B 8) g (H (.coin c.tk lb)) k) = true) :
    ev g (flag s c e sds) = some ⟨lb, c.y, fun _ => some p, fun _ => true⟩ := by
  unfold flag
  rw [ev_bind, if_pos (by rw [ev_each]; exact h)]
  simp only [ev_bind, ev_each, ev_map, hp, hl, hG]
  rw [ev_pure, whole_zero, Option.map_some]
  exact congrArg (fun b => some (⟨lb, c.y, fun _ => some p, b⟩ : Flagged r)) (funext fun k => (Option.any_some ..).trans (ha _ k))
theorem ev_flag (i) : ev zeros (flag (signer₀ i) committed₀ session₀ 0) = some flagged₀ :=
  ev_flag_of zeros _ _ _ _ pick₀ 0 rfl (fun k => by simp only [at_commitPad, sum_const_zero, sub_zero]; exact ev_steer _)
    (fun _ => rfl) (fun _ n => by rw [at_scorePad]; exact pad_zero.choose_spec) fun _ k => by rw [at_coin]; exact accept_zero _
theorem ev_respond (i k) : ev zeros (respond (signer₀ i) flagged₀ {k}) = some fun j => if j = k then some 0 else none := by
  have m : maskOf 0 = 0 := by funext p; simp [maskOf, Rime.le]
  have s (j) : ev zeros (masks (signer₀ i) 0 j) = 0 := by
    simp only [masks, ev_bind, ev_each, ev_pure, apply_ite (ev zeros), ev_map, at_mask, m, ite_self, neg_zero, sum_const_zero]
  have x : (signer₀ i).x = 0 := rfl
  unfold respond
  rw [if_pos ⟨singleton_nonempty _, by simp, fun _ _ => rfl⟩]
  simp only [ev_map, ev_each, flagged₀, apply_ite (ev zeros), ev_pure, s, mem_singleton, Pi.zero_apply, x, shift_zero, add_zero,
    Prod.fst_zero, modq_zero]
end AllLive.Witness
