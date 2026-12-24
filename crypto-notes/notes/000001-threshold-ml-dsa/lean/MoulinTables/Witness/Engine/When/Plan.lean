import MoulinTables.Witness.Engine.Honest.Batch
import MoulinCores.Witness.Engine.Honest.Batch

/-! # A run on the functionality signs whenever the tests pass

No party is corrupt. One batch on the engine's functionality makes one nonce, one kit and one coin, and Commit, List, Mask and Release run on messages, for
one list with one position. All oracles but `H₊`, the hidden streams and the terms from whose digits `w*` is formed are fixed, with any values.

**Limits.** The known streams are zero but for the pieces `υ_U`, and the set `C⁺` names zero points. So all values of the batch come from the one hidden
stream (one of 1,081,575 at 17 of 25), the holders in `C⁺` have the seed 0 for accept and for reject, and a run from true seeds almost never lies there. A
fault in how known pieces or points of `C⁺` enter would not show. A second position or list, Reclaim, a chance and a batch on the engine's messages are not
covered. The run never asks the reader of replies. The coordinator is written anew, and is not tied to that of `SignsOnRuns`.

The true values (`nonceOf`, `kitOf`, `tossOf`, `ownOf`) stand in `Proof/Engine/Plan`, and `prepare` and `step` in `Witness/Engine/Honest`. -/
noncomputable section
namespace MoulinTables.Run.When
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Wire.Witness Wire.Clerk Frame Over Honest
open MoulinCores.Run.Honest (host resultOf)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f}

/-- The list on the items with the name `n`. -/
def listAt (n : Name) (S : Finset p.Party) (msg : Bytes) (w : Moulin.Digits) : Listing p := ⟨S, msg, n, [⟨n, w, n⟩]⟩
/-- `w*` from the sums `s`, where `terms` holds all terms of a place but the last one. -/
def commitOf (terms : List (Vec 6 Fq)) (r : ℕ) (k : Public) (s : Sums) : Moulin.Digits := committed r k.1.2 s.1 (terms ++ [s.2 - terms.sum])
/-- Commit and `w*`, with `r` digits. -/
def starting (terms : List (Vec 6 Fq)) (n : Name) (points : Split p) (r : ℕ) (k : Public) : Adversary p (Sums × Moulin.Digits) := do
  let s := (← MoulinTables.ask (.commit n points)).getD 0
  p.preparers.toList.forM fun j => do let _ ← MoulinTables.ask (.take j n (commitOf terms r k s))
  pure (s, commitOf terms r k s)
/-- Commit and one list on messages. It gives the sums, `w*` and the result of the list. The list of `n + 1` sums, up to `2^519`, stands for a table. -/
def ending (terms : List (Vec 6 Fq)) (n : Name) (R : Rings p) (C' : Finset p.Party) (Q r : ℕ) (S : Finset p.Party) (k : Public) (msg : Bytes) :
    Wire.Player R ((Sums × Moulin.Digits) × Option Result) := do
  let (o, T) ← (starting terms n (Named.split (R := R) C' {} n) r k).serve (clerk ∅ C' Q 0) { book := filled n p k }
  (fun x => (o, x.1)) <$> (serveList ∅ k (List.replicate (n + 1) o.1) (listAt n S msg o.2) [1]).serve (clerk ∅ C' Q fun a => if a = n then o.1.1 else 0) T
/-- The coordinator: key, batch, Commit and one list. -/
def whole (terms : List (Vec 6 Fq)) (X : F.Rules ∅ C') (N r : ℕ) (S : Finset p.Party) (d : F.Dg) (msg : Bytes) :
    F.RunPlayer ∅ C' (Option (Name × (Sums × Moulin.Digits) × Option Result)) := do
  let some (k, n) ← prepare X d | pure none
  (fun o => some (n, o)) <$> (ending terms n F.R C'.1 N r S k msg).via (lateOn _ _)
variable (C') in
/-- The true values of the items at the index `a`, from the streams `u`, under the name `n`. -/
def vaultOf (u : F.Streams) (key : Key) (a : F.Index) (n : Name) (shifts : Toss × Listing p × ℕ → Option Plus) : Vault p where
  nonces := update ({} : Vault p).nonces n (nonceOf C' u key.2 a)
  kits := update ({} : Vault p).kits n (kitOf C' u a)
  coins := update 0 n (invFun F.R.enc (tossOf u a))
  shifts := shifts
/-- The tables `g`, with the true keys, seeds and blinds of these items. No party holds a value under another name. -/
def keysOf (g : (z : Wire.Table F.R) → z.Val) (u : F.Streams) (a : F.Index) (n : Name) : (z : Wire.Table F.R) → z.Val
  | .kitKeys m => if m = n then fun l => ((ownOf u l (·.seed a l false), ownOf u l (·.seed a l true)), ownOf u l (·.guard a l false),
      ∑ U, (u U).1.guard a l true) else if m = 0 then 0 else g (.kitKeys m)
  | .coinKeys m => if m = n then fun l => (ownOf u l (·.toss a (.inr (l, 0))), ∑ U, (u U).1.toss a (.inr (l, 1)), ∑ U, (u U).1.toss a (.inr (l, 2))) else 0
  | z => g z
/-- The streams of a batch. -/
def streamsOf (C' : Sets p.Party p.f) (t : F.Sources × F.Values) (υ : F.Rounds) : F.Streams :=
  Setting.pick (G := F.setting ∅ C') t (withRounds (fun _ => (default, 0)) υ)
/-- The premises on frame, signers and key. The first items lie in the first slot. -/
def Fit (X : F.Rules ∅ C') (k N : ℕ) (ε : ℝ) (S : Finset p.Party) (key : Key) (a : F.Index) : Prop := Joined X k ε ∧ a.val = 0 ∧
  (F.nonceSlot 0 = default ∧ F.kitSlot 0 = default) ∧ (S ⊆ p.preparers ∧ #S = p.T) ∧ 1 ≤ N ∧ size key.2.1 ≤ 4 ∧ KeyTest key.2
/-- An end of the run with the name `rid` of its batch, short noise and shut locks meets `E`. -/
def Ends (g : (z : Wire.Table F.R) → z.Val) (key : Key) (υ : F.Dg → F.Rounds) (t : F.Dg → F.Sources × F.Values) (a : F.Index) (S : Finset p.Party) (msg : Bytes)
    (out : Option (Name × (Sums × Moulin.Digits) × Option Result)) (s : F.Home)
    (E : Prop → Vault p → Listing p → List Sums → Option Result → Prop) : Prop :=
  ∃ rid o, out = some (F.name rid a, o) ∧ let n := F.name rid a; let u := streamsOf C' (t rid) (υ rid); let V := vaultOf C' u key a n s.shifts
    E (size (centred (o.1.1.1 + (V.nonces n).mask)) < 2 ^ 20 - 196 ∧ Wide ∅ C'.1 (keysOf g u a n) s.desk.book) V (listAt n S msg o.1.2)
      (List.replicate (n + 1) o.1.1) o.2

/-- **The run signs whenever the tests pass on the true values, and gives no result at a refusal.** This holds at each end with short noise and shut locks. -/
def SignsWhenOnRuns : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (X : F.Rules ∅ C') (k N r : ℕ) (ε : ℝ) (S : Finset p.Party) (d : F.Dg)
  (msg : Bytes) H g hash (key : Key) υ t (a : F.Index) (terms : List (Vec 6 Fq)), Fit X k N ε S key a → terms.length + 1 = p.T₂ →
  ∀ e ∈ (lawWith (step X N H g key υ hash) (whole terms X N r S d msg) ({}, start t)).support, Ends (C' := C') g key υ t a S msg e.1 e.2.1 fun ok V l sums o =>
    ok → Serves H key V l (digitError r p.T₂) sums e.2.1.desk.book o ∧
      (AllPicked H key V l → (∀ x y j, Picked H key V l 0 x y j → ¬ V.Passes key x (chalAt H key l x y j)) → o = none)
/-- **After the batch the run is that of the game on messages, on the true values,** and its sums have the distribution of the ideal Commit on the true nonce. -/
def AfterBatch : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (X : F.Rules ∅ C') (k N r : ℕ) (ε : ℝ) (S : Finset p.Party) (d : F.Dg)
  (msg : Bytes) H g hash (key : Key) υ t (a : F.Index) (terms : List (Vec 6 Fq)), Fit X k N ε S key a →
  ∀ e ∈ (lawWith (step X N H g key υ hash) (prepare X d) ({}, start t)).support, ∃ rid, let n := F.name rid a; let u := streamsOf C' (t rid) (υ rid)
    let V := vaultOf C' u key a n fun _ => none; let P := ending terms n F.R C'.1 N r S key.pub msg
    let rest := (lawWith (step X N H g key υ hash) (P.via (lateOn _ _)) e.2).map (·.1)
    e.1 = some (key.pub, n) ∧ rest = (lawWith (wire H (keysOf g u a n) key ∅ C'.1 N) P ({ book := filled n p key.pub }, V)).map (·.1) ∧
      rest.map (·.1.1) = (Vault.answer key (.commit n ∅ (Named.split (R := F.R) C'.1 {} n)) V).map (·.1)
/-- **All tests can pass together,** under each name of the batch and each hash whose challenge at `w₁ = 0` is admitted. The point has a zero nonce, zero masks
and pads, and cancelled noise. -/
def TestsMet : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (X : F.Rules ∅ C') (k N r : ℕ) (ε : ℝ) (S : Finset p.Party) (d : F.Dg)
  (msg : Bytes) (key : Key) (a : F.Index) (terms : List (Vec 6 Fq)) (rid : F.Dg) (H : Bytes → Out), Fit X k N ε S key a → terms.length + 1 = p.T₂ →
  size key.2.2 ≤ 4 → p.rank = Moulin.ranked → 11 ≤ r → p.T₂ ≤ 25 → Admitted (sampleInBall (H (MoulinCores.commitment H key.pub.pk msg 0))) → ∃ g hash υ t,
  ∃ e ∈ (lawWith (step X N H g key υ hash) (whole terms X N r S d msg) ({}, start t)).support, (∃ o, e.1 = some (F.name rid a, o)) ∧
    Ends (C' := C') g key υ t a S msg e.1 e.2.1 fun ok V l sums o => ok ∧ ∃ x ∈ o, Met H key V l (digitError r p.T₂) sums x

/-! ## The parts of the proof -/
section Points
variable {R : Rings p} (C' : Finset p.Party) (key : Key) (V : Vault p) (g : (z : Wire.Table R) → z.Val) (j : p.Party) (m : Mine R)
/-- What a position with the name `a` reads. -/
structure Kept (a : Name) : Prop where
  slot : m.kitSlot a = default
  mask : ∀ i : Fin (5 * 256), ∀ s : Fin (p.T - p.f), i.val % (p.T - p.f) = s.val → m.μ a i = R.ptsQ.fill (R.lanes.x s) C' ((V.nonces a).mask i) 0 j
  test : (m.second a = fun i => R.ptsL.fill 0 C' (R.up ((V.nonces a).second i)) 0 j) ∧ m.mask a = R.ptsL.fill 0 C' (R.up (V.kits a).mask) 0 j
  seeds : let s : KitKeys R := g (.kitKeys a); let z : Named R := {}
    (m.seed a = fun l => (R.ptsK.fill (R.slotK default) C' (z.seeds C' s l).1 0 j, R.ptsK.fill (R.slotK default) C' (z.seeds C' s l).2 0 j)) ∧
    (m.guard a = fun l => (R.ptsL.fill 0 C' (z.guardKey C' s l) 0 j, R.ptsL.fill 0 C' (s l).2.2 0 j)) ∧
    m.ownSeed a = z.seeds C' s j ∧ m.ownGuard a = z.guardKey C' s j
  bit : ∀ b l, m.bit a b * (m.seed a l).2 = R.ptsK.fill (R.slotK default) C' ((values key V : Values R).bit a b) 0 j * (m.seed a l).2
/-- What `j` holds under the name `n`, and under the name 0, which positions beyond a list read. -/
structure HoldsAt (n : Name) : Prop where
  slot : m.nonceSlot n = default
  key' : (m.s₁ = fun t l => R.ptsQ.fill (R.lanes.x t) C' (modq key.2.1 l) 0 j) ∧ m.gram = fun i => R.ptsL.fill 0 C' (R.up ((values key V : Values R).gram i)) 0 j
  nonce : (m.x₁ n = fun i => R.pts₁.fill (R.slot₁ default) C' ((V.nonces n).x.1 i) 0 j) ∧ m.x₂ n = fun i => R.pts₂.fill (R.slot₂ default) C' ((V.nonces n).x.2 i) 0 j
  mask : m.μ₀ n = fun i => R.ptsQ.fill 0 C' ((V.nonces n).mask i) 0 j
  coin : let s : CoinKeys R := g (.coinKeys n); let z : Named R := {}; let κ := R.enc (V.coins n)
    m.toss n = (R.ptsK.fill 0 C' κ.1 0 j, R.ptsK.fill 0 C' κ.2 0 j) ∧
    (m.gate n = fun l => (R.ptsK.fill 0 C' (z.gateKey C' s l) 0 j, R.ptsK.fill 0 C' (s l).2.1 0 j, R.ptsK.fill 0 C' (s l).2.2 0 j)) ∧
    m.ownGate n = z.gateKey C' s j
  (here : Kept C' key V g j m n) (zero : Kept C' key V g j m 0)
end Points

/-- After the batch the moves have the distribution of those of `Wire/Game`. -/
def SameLaw : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (N : ℕ) (ε : ℝ) H (g₀ g : (z : Wire.Table F.R) → z.Val) (Q Z β τ α : Type)
  (A : Q → Type) (B : Z → Type) (E : Ports F ∅ C' Q A Z β B) (h : (z : Q) → τ → PMF (A z × τ)) (key : Key) υ (s : F.Home) (u : τ) (V : Vault p) (n : Name)
  (P : Wire.Player F.R α), p.Ok → F.R.Ok ε → (∀ z, g₀ (.hash z) = g (.hash z)) → (∀ l, g₀ (.pads l) = g (.pads l)) →
  s.desk = { book := filled n p key.pub } → s.shifts = V.shifts → (∀ j ∈ p.preparers, HoldsAt C'.1 key V g j (s.mine j) n) → Only After P →
  lawWith (stepOn N H g₀ E h key υ) (P.via (lateOn β B)) (s, u) =
    (lawWith (wire H g key ∅ C'.1 N) P (s.desk, V)).map fun r => (r.1, { s with desk := r.2.1, shifts := r.2.2.shifts }, u)
/-- After the batch each party holds its points of the true values. -/
def Gives : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (L : F.Layout ∅ C') salt (key : Key) (h : (F.setting ∅ C').Hand) named rid d j
  (a : F.Index) g t υ sh, F.Ok → Fair key.2 h → a.val = 0 → F.nonceSlot 0 = default ∧ F.kitSlot 0 = default → h.t = streamsOf C' t υ →
  let P := (Honest.order salt).program L; let n := F.name rid a
  HoldsAt C'.1 key (vaultOf C' h.t key a n sh) (keysOf g h.t a n) j
    (learn (keyMine F C' key j) rid (resultOf P rid h (P.run h (fun _ => ()) named P.depth) d j)) n
/-- On messages the steps after the batch serve the list. -/
def Serving : Prop := ∀ (p : Profile) (R : Rings p) (C' S : Finset p.Party) (Q r : ℕ) (ε : ℝ) H g (key : Key) (msg : Bytes) (n : Name) (V : Vault p)
  (terms : List (Vec 6 Fq)), p.Ok → R.Ok ε → #C' = p.f → (∀ a, (∀ i, p.wide a i ⊆ p.preparers) ∧ ∀ i, p.narrow a i ⊆ p.preparers) →
  S ⊆ p.preparers ∧ #S = p.T → 1 ≤ Q → size key.2.1 ≤ 4 → (∀ a, a ≠ n → (V.nonces a).mask = 0) → (V.shifts = fun _ => none) → terms.length + 1 = p.T₂ →
  ∀ e ∈ (lawWith (wire H g key ∅ C' Q) (ending terms n R C' Q r S key.pub msg) ({ book := filled n p key.pub }, V)).support,
    size (centred (e.1.1.1.1 + (V.nonces n).mask)) < 2 ^ 20 - 196 → Wide ∅ C' g e.2.1.book →
    let W : Vault p := { V with shifts := e.2.2.shifts }; let l := listAt n S msg e.1.1.2
    Serves H key W l (digitError r p.T₂) (List.replicate (n + 1) e.1.1.1) e.2.1.book e.1.2 ∧
      (AllPicked H key W l → (∀ x y j, Picked H key W l 0 x y j → ¬ W.Passes key x (chalAt H key l x y j)) → e.1.2 = none)

end MoulinTables.Run.When
