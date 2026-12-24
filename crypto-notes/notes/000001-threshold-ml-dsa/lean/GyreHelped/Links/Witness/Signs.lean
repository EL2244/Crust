import GyreHelped.Links.Witness.Relay.Batch
import GyreHelped.Links.Witness.Relay.Counts
import GyreHelped.Links.Witness.Play
import GyreHelped.Engine.Witness.Relay.Signs
/-! # The game on real links played to a signature

**The program.** One adversary follows the protocol and reads only the parties' replies and the hash (`relaySigner`). It links all parties,
relays key generation and a signing batch of one group, has the group handed off, and makes one attempt on lane `l`, with no retry. It
delivers each ciphertext, dealing, list, MAC and nonce as it was sent, forms the lanes of shows from what the helpers sent, reads each coin
from the hash, and learns the public key and the group's public part from what opened.

**Premises.** The setup meets the rules on sizes, and no party is corrupt. The caps leave room for all parties (`M + N ≤ cap`), the lock field has degree `d ≤ 32`, there are `T`
signers, the helpers hold the level, and the senders meet both rules of a request (more than `D₀ + h + level - 1` of them, and more than
`(M + h)/2`). Some setups that meet the rules on sizes have no such senders (`GyreHelped.Engine.Witness.tight_void`), and there the
claims say nothing.

**Claims.** Take any table of the KEM's seeds and the oracle's answers on which the two ends of each pair hash one key, which holds when each
encapsulation decapsulates to its secret (`Choice.Opens.meets`), and on which none of the coins that the program reads falls on a node of
the folds (`Fits`). Read from it the streams, keys `Kᵢ` and blinds under the keys and names of the run (`dealt`), and let key generation give
a key and lane `l` be live on these in the clear. Then all parties link, each helper passes the batch, each holder keeps its share of that
key, and each signer records the view of the attempt in the clear (`Plays`). If the attempt passes in the clear, no nonce, hand-off, take or
round is refused, and the run ends in the attempt's signature, which the stock verifier accepts under the run's key (`signs`). If it fails,
no round 3 is answered (`refuses`). Dealt values on which batch 1 is not void and the lane is live always give a key and an attempt
(`GyreHelped.Engine.Witness.relay_signs`). Tables of both kinds exist beside any seeds whose pair keys meet (`exists_meets`) and any
MACs, digests, nonces, hand-off masks, pads, keys `Kᵢ`, blinds and covers, for every key, all masks and every dither; those shown have `y = m` (`exists_passing`) or
`ξ = 0` (`exists_failing`). The program makes at most
`320 M + 11 N + 164` moves, none a call of the keyed oracle, with at most `31 (M + 1)` coins and tosses, one batch and one key generation
(`signer_counts`).

**Limits.** The claims speak of one table at a time, and no chance of signing is claimed. A run on a table is `exec`
(`GyreHelped.Links.Proof.Follow.Defs`), which takes one chosen value at each draw of the parties, the fresh seed of a nonce; such a run
is a path of the game with a positive chance if the seeds are the KEM's (`chance_pos_of`). -/
set_option maxRecDepth 8000
noncomputable section
namespace GyreHelped.Links.Witness
open Classical Function Common Common.Channels GyreHelped.Engine
open Finset hiding image
open Gyre.Online (cOf ctOf muOf passOut_valid)
open GyreHelped.Layer (packE highOfPacked)
open GyreHelped.Engine.Witness (offNode offNode_ne zeroFix Passing clearOut clearSig relayRid ridDealing draw_short hid_range Drawn
  maskDraw)
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {S : ℕ}

/-- The inputs whose values are dealt: streams, keys `Kᵢ` and blinds. -/
def Dealt : Value p → Prop | .deal .. | .keyDeal .. | .key _ | .blind _ => True | _ => False
/-- The table that deals `ω` under every key, with the dealing `d` for every batch, gives one coin off the nodes, and else answers as `C` does. -/
def Choice.dealing (C : Choice p L κ S) (r : Run p) (ω : Table p L) (d : Dealing p) : Choice p L κ S where
  z := C.z
  own := C.own
  raw
    | .use k a b y => if Dealt y then valueAt ω r d a b y else C.raw (.use k a b y)
    | .pair f r a b s t => C.raw (.pair f r a b s t) | .link k r a b e e' c => C.raw (.link k r a b e e' c)
    | .tag k a b z => C.raw (.tag k a b z) | .nonce k a s x => C.raw (.nonce k a s x)
  plain | .coin .. => offNode | .hash x => C.plain (.hash x) | .lock d j g => C.plain (.lock d j g)

variable (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L) (cap : Cap p) (hS : 0 < cap.runs) (r : Run p) (t : TaskNo p)
  (T : Finset (Fin p.N)) (level : ℕ) (senders : Finset (Fin p.M)) (l : Fin p.κ) (msg : Bytes) (w : Engine.Witness.Own p L) (h0 : 0 < t.val)
section Claims
variable (C : Choice p L κ cap.runs)
/-- What the relay knows, and the state of the parties and links, at the hand-off on the table `C`. -/
def atHandoff : Known p × Both p L κ := exec (step C cap.n H E sl) (relay E sl r t (Seeds.keys₀ C.z)) (.empty, .start)
/-- The signer's output, and the state, at the end. -/
def atEnd : Result p × Both p L κ :=
  exec (step C cap.n H E sl) (relaySigner H E sl r t T level senders l msg (Seeds.keys₀ C.z)) (.empty, .start)
/-- The streams, keys `Kᵢ` and blinds that the run deals, under the name that it gives the batch. -/
def dealt : Table p L := C.table ⟨0, hS⟩ r (atHandoff H E sl cap r t C).1.rid
/-- The two ends of each pair hash one key, and no coin that the relay reads falls on a node. -/
def Fits : Prop := C.Meets ⟨0, hS⟩ r ∧ Never C cap.n H E sl onNode (relay E sl r t (Seeds.keys₀ C.z)) (.empty, .start)
/-- The run follows the draws `k` and `δ`. At the hand-off all parties are prepared under the key of `k`, which the relay knows. No move of the
run gets a reply that `φ` marks. At the end the run counts under that key, each sender has spent the group at its own batch process, the
message is signed, and on one label the lane is taken and each signer keeps the key and has recorded the view of the attempt in the clear. -/
def Plays (k : Gyre.Circuit.KeyDraw) (δ : Circuit.Draw) (φ : Mark p L κ) : Prop :=
  let x := atHandoff H E sl cap r t C
  let s := (atEnd H E sl cap r t T level senders l msg C).2.1
  let ω := dealt H E sl cap hS r t C
  let A := E k.2.2
  let d : Vec 6 Fq := fun c => (clearOut w ω r t h0 A).d c l
  let w1 := rounded d (scaled A δ.hid.1 (image A δ.hid.2.1) δ.hid.2.2) δ.hid.2.2
  let v := viewOf A k.key (image A δ.hid.2.1) d δ.hid.1 δ.hid.2.2 (cOf H (muOf H (.of (k.2.2, A) (image A k.key)) msg) w1)
  Prepared C ⟨0, hS⟩ r E sl x.1.kid x.1.rid k (ω.key r) x.2 ∧ x.1.pk = (k.2.2, image A k.key) ∧
    Never C cap.n H E sl φ (relaySigner H E sl r t T level senders l msg (Seeds.keys₀ C.z)) (.empty, .start) ∧
    s.born = [r] ∧ s.keyOf E r = ((k.2.2, A), image A k.key) ∧ (∀ b ∈ senders, Spent s r b) ∧ s.Signed r msg ∧
    ∃ lab, (lab, 0, l) ∈ s.lanes r ∧ ∀ j ∈ T, (∃ share, s.holderKey E sl j r = some (x.1.kid, share, k.2.2, image A k.key)) ∧
      (∃ y, s.took (j, r, lab, 0, l) = some (y, Bare.lowD d)) ∧ s.msg1 (j, r, lab, 0, l) = some msg ∧
      s.e2 (j, r, lab, 0, l) = some (packE (digits d w1)) ∧ s.v3 (j, r, lab, 0, l) = some v.2
end Claims
variable (κ)
/-- On every table that fits and on whose dealt values the attempt passes in the clear, the run follows the draws with no refusal and ends in
the attempt's signature, which is accepted. The coins `w` of corrupt parties are not read, since there is none. -/
def SignsOnLinks : Prop := ∀ C : Choice p L κ cap.runs, Fits H E sl cap hS r t C → ∀ k δ σ,
  Passing H E w (dealt H E sl cap hS r t C) r t h0 l msg k δ σ →
    Plays H E sl cap hS r t T level senders l msg w h0 C k δ refused ∧ (atEnd H E sl cap r t T level senders l msg C).1 = (r, msg, σ) ∧
    accepts (LowerBounds.Exact.fixedHash H) 55 (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) msg σ = pure True
/-- On every table that fits and on whose dealt values the attempt fails in the clear, the run follows the draws and no round 3 is answered. -/
def RefusesOnLinks : Prop := ∀ C : Choice p L κ cap.runs, Fits H E sl cap hS r t C → ∀ k δ,
  Drawn E w (dealt H E sl cap hS r t C) r t h0 l k δ → clearSig H E w (dealt H E sl cap hS r t C) r t h0 l msg k δ = none →
    Plays H E sl cap hS r t T level senders l msg w h0 C k δ answered3
/-- The signer makes at most `n` moves, none a call of the keyed oracle, and meets the counts of the claims on links with `Q` calls and nonces
of the parties' code, `Qc` coins and tosses, `QG` calls of `G` and rounds 3, one batch and one key generation. -/
def SignerCounts (n Q Qc QG : ℕ) : Prop := (∀ keys : Party p → κ.EK, Tame (relaySigner H E sl r t T level senders l msg keys) n) ∧
  Counted (κ := κ) cap H E sl (relaySigner H E sl r t T level senders l msg) Q Q Qc QG 1 1

variable {κ H E sl cap hS r t T level senders l msg w h0}
section Main
variable (hp : p.Ok) (hC : p.Ch = ∅ ∧ p.Cs = ∅) (hM : p.M + p.N ≤ cap.n) (hd : sl.d ≤ 32) (ht : t.val = 1)
  (hT : #T = p.T) (hl : level ∈ p.levels) (hs : p.D₀ + p.h + level - 1 < #senders) (hs' : p.M + p.h < 2 * #senders)
include hp hC hM hd ht hT hl hs hs'

attribute [local irreducible] Circuit.groups Circuit.size Circuit.shows batch relay in
theorem runs {C : Choice p L κ cap.runs} (hF : Fits H E sl cap hS r t C) {k δ} (hD : Drawn E w (dealt H E sl cap hS r t C) r t h0 l k δ) :
    let A := E k.2.2
    let d : Vec 6 Fq := fun c => (clearOut w (dealt H E sl cap hS r t C) r t h0 A).d c l
    let mu := muOf H (.of (k.2.2, A) (image A k.key)) msg
    let w1 := rounded d (scaled A δ.hid.1 (image A δ.hid.2.1) δ.hid.2.2) δ.hid.2.2
    let v := viewOf A k.key (image A δ.hid.2.1) d δ.hid.1 δ.hid.2.2 (cOf H mu w1)
    (∀ φ, Spares φ (Passes d (image A k.key) (cOf H mu w1) v) → Plays H E sl cap hS r t T level senders l msg w h0 C k δ φ) ∧
    (Passes d (image A k.key) (cOf H mu w1) v → (atEnd H E sl cap r t T level senders l msg C).1 =
      (r, msg, Gyre.Online.signature A (image A k.key) (ctOf H mu w1) (cOf H mu w1) v δ.hid.2.1.1)) := by
  intro A d mu w1 v
  obtain ⟨b1, b2, b3, b4, o, kept, f, ho, hk, hf, hf0, pr⟩ := relay_runs (w := w) hp hC hS hF.1 hM
    ((le_of_add_le_left hM).trans ((Nat.le_add_right ..).trans cap.room)) hd ht h0 hF.2 k hD.1
  set ω := dealt H E sl cap hS r t C
  replace pr : Primed C ⟨0, hS⟩ r E sl (atHandoff H E sl cap r t C).1.kid (atHandoff H E sl cap r t C).1.rid _ _ _ _ (ω.key r)
    (atHandoff H E sl cap r t C).2 := pr
  replace b1 : (atHandoff H E sl cap r t C).1.pk = _ := b1
  have eo : clearOut w ω r t h0 A = o.map (toLanes p.κ) := (congrFun ho.1 0).symm
  have eK : w.key ω r = ω.key r := funext fun i => by simp [Engine.Witness.Own.key, Engine.Witness.Own.tab, Role.Bad, hC.2]
  have hsum := Engine.Witness.low_weight (lt_of_le_of_lt hp.2.2.2.1 (by norm_num [q])) (S := T) hf (by have := hp.2.1; omega)
  erw [hf0, eK] at hsum
  have tot := Engine.Witness.handoff_total (O := zeroFix p L) (w := w) (lab := ⟨relayRid w r t, ⟨[0], T, fun _ => w.z, level, senders⟩, []⟩) hp
    ⟨by simp, by simp, hT, hl, hs, hs'⟩ l (ho.2 0) (key := kept) (by rw [hk.levels]; exact (Engine.Witness.formsP_for hp).keyAt)
  erw [← eo, hD.2.2, eK] at tot
  obtain ⟨a1, a2, a3, ⟨lab, a4, a4'⟩, a5, a6⟩ := coord_runs (H := H) (cap := cap.n) (k := k.key) hF.1 (le_of_add_le_right hM) pr hT hl hs hs'
    (by rw [← card_pos, hT]; exact hp.2.1) (P := (atHandoff H E sl cap r t C).1.pub) (fun _ _ => by erw [b2, eo]; rfl) (l := l) (d := d)
    (by erw [b2]; exact Prod.ext hD.2.1 rfl) (by simpa [Prod.fst_sum] using congrArg Prod.fst hsum)
    (fun i a => by simpa [Prod.snd_sum, Finset.sum_apply] using congrArg (·.2 i a) hsum) (hid_range δ).1 (Eq.trans (by
      simp only [Engine.Witness.Own.share, Engine.Witness.Own.hand, hC.1, hC.2, notMem_empty, or_self, if_false, zeroFix, Deal.handoffHeld,
        smul_zero, sum_const_zero, add_zero]
      exact sum_congr rfl fun b hb => by
        simp only [if_pos hb, List.headD_cons, Deal.handoffSent, Engine.Witness.Own.hand, hC.1, hC.2, notMem_empty, or_self, if_false, zeroFix,
          sum_const_zero, sub_zero]
        rfl) tot) msg
  have e : atEnd H E sl cap r t T level senders l msg C = (fun z => ((r, msg, z.1), z.2)) (exec (step C cap.n H E sl) (coord H E r
      (k.2.2, image A k.key) (atHandoff H E sl cap r t C).1.kid (atHandoff H E sl cap r t C).1.rid (atHandoff H E sl cap r t C).1.pub T level
      senders l msg) (atHandoff H E sl cap r t C).2) := by
    rw [← b1]; simp only [atEnd, relaySigner, exec_bind, exec_pure]; rfl
  refine ⟨fun φ hφ => ?_, fun ok => by rw [e]; exact congrArg (r, msg, ·) (a5 ok)⟩
  unfold Plays
  rw [e]
  refine ⟨⟨pr.tied, pr.rest, fun b => let ⟨x, b1, b2, b3, b4, _, o, b5, _⟩ := pr.batch b; ⟨x, b1, b2, b3, b4, o, b5⟩,
    fun b => ⟨_, pr.helper b, Prod.ext hk.rho hk.t⟩, f, hf, by erw [hf0, eK], pr.holder⟩, b1,
    (never_of_calls hφ.early ((late_tally.relay _).mono (by simp)) _).bind (Never.bind (by erw [b1]; exact a6 φ hφ) trivial),
    by erw [a1]; exact b3, by erw [a1]; exact b4, fun b hb => ?_, a2, lab, a4, fun j hj => ⟨⟨_, by erw [a1]; exact pr.holder j⟩, a4' j hj⟩⟩
  obtain ⟨x, c1, c2, c3, -⟩ := pr.batch b
  exact ⟨b, x, by erw [a1]; exact c1, c2, c3, a3 b hb⟩

/-- **The game on real links can be played to a signature**, under the premises above. -/
theorem signs : SignsOnLinks κ H E sl cap hS r t T level senders l msg w h0 := by
  intro C hF k δ σ ⟨hD, hσ⟩
  have acc := passOut_valid (a := (k.2.2, E k.2.2)) (m := msg) (draw_short k) (forward (draw_short k) (hid_range δ) (Prod.ext rfl hσ)).1
  unfold clearSig tryOut at hσ
  dsimp only at hσ
  split_ifs at hσ with ok
  obtain ⟨a, b⟩ := runs (msg := msg) hp hC hM hd ht hT hl hs hs' hF hD
  exact ⟨a _ (spares_refused ok), (b ok).trans (by rw [Option.some.inj hσ]), acc⟩
/-- **Control: the signers refuse an attempt that fails**, under the same premises. -/
theorem refuses : RefusesOnLinks κ H E sl cap hS r t T level senders l msg w h0 := by
  intro C hF k δ hD hσ
  unfold clearSig tryOut at hσ
  dsimp only at hσ
  split_ifs at hσ with ok
  exact (runs hp hC hM hd ht hT hl hs hs' hF hD).1 _ (spares_answered3 ok)
end Main

/-! ## Tables and counts -/

/-- **The premises leave the other answers free.** Beside any table whose pair keys meet, the table that deals `ω` fits, and the lanes of
batch 1 of key generation and the outputs of the signing batch in the clear are those on `ω`. -/
theorem dealing_fits {C : Choice p L κ cap.runs} (hm : C.Meets ⟨0, hS⟩ r) (ω : Table p L) :
    let C' := C.dealing r ω (ridDealing (relayRid w r t))
    Fits H E sl cap hS r t C' ∧ w.lanes (dealt H E sl cap hS r t C') 1 r (.inr ()) 1 = w.lanes ω 1 r (.inr ()) 1 ∧
      clearOut w (dealt H E sl cap hS r t C') r t h0 = clearOut w ω r t h0 := by
  intro C'
  have off {α : Type} (c : Prg p L κ α) (u) : Never C' cap.n H E sl onNode c u := by
    induction c generalizing u with
    | ret a => trivial
    | draw l k ih => exact ih ..
    | ask mv k ih =>
      refine ⟨?_, ih ..⟩
      unfold onNode
      split
      exacts [decide_eq_false (not_not.2 offNode_ne), rfl]
  have among (d) (hd : d = .inr () ∨ d = ridDealing (relayRid w r t)) (k) : w.among (dealt H E sl cap hS r t C') r d k = w.among ω r d k := by
    funext i j x
    simp only [Engine.Witness.Own.among, Engine.Witness.Own.mix]
    split
    · rfl
    · unfold Table.streams
      split
      · rcases hd with rfl | rfl <;> simp [dealt, Choice.table, Choice.value, C', Choice.dealing, Dealt, valueAt, role_party_inl]
      · rfl
  refine ⟨⟨hm, off ..⟩, by simp only [Engine.Witness.Own.lanes, Engine.Witness.Own.tape, among _ (.inl rfl)], funext fun A => ?_⟩
  simp only [clearOut, Engine.Witness.Own.lanes, Engine.Witness.Own.tape, among _ (.inr rfl)]
variable (H E sl t l msg w h0) in
/-- **Tables that pass.** Beside any table whose pair keys meet, for each key, all masks and dithers, and any given keys `Kᵢ`, blinds and
covers (those of `ω₁`), a table that deals streams, these keys and these blinds, and gives one coin, fits, and the attempt passes on it,
with `y = m`. -/
theorem exists_passing (hp : p.Ok) (ht : t.val = 1) {C : Choice p L κ cap.runs} (hm : C.Meets ⟨0, hS⟩ r) (ω₁ k m m' u) : ∃ ω d σ,
    Engine.Witness.Keeps w ω₁ ω (relayRid w r t) ∧ Fits H E sl cap hS r t (C.dealing r ω d) ∧
      Passing H E w (dealt H E sl cap hS r t (C.dealing r ω d)) r t h0 l msg k (maskDraw m m' u) σ := by
  obtain ⟨ω, a1, a2, a3⟩ := Engine.Witness.exists_table w hp ω₁ (relayRid w r t) ht E k (maskDraw m m' u)
  obtain ⟨σ, hσ⟩ := Engine.Witness.attempt_masks_accepted H (E k.2.2) (draw_short k) (hid_range (maskDraw m m' u)) u
    (fun c => (clearOut w ω r t h0 (E k.2.2)).d c l) (muOf H (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) msg)
  obtain ⟨b1, b2, b3⟩ := dealing_fits (H := H) (E := E) (sl := sl) (t := t) (w := w) (h0 := h0) hm ω
  exact ⟨ω, _, σ, a1, b1, by unfold Passing Engine.Witness.Drawn clearSig; rw [b2, b3]; exact ⟨⟨a2, a3 l⟩, hσ⟩⟩
variable (H E sl t l msg w h0) in
/-- **Tables that fail.** The same, where the attempt fails, with `ξ = 0`. -/
theorem exists_failing (hp : p.Ok) (ht : t.val = 1) {C : Choice p L κ cap.runs} (hm : C.Meets ⟨0, hS⟩ r) (ω₁ k m m' u) : ∃ ω d,
    Engine.Witness.Keeps w ω₁ ω (relayRid w r t) ∧ Fits H E sl cap hS r t (C.dealing r ω d) ∧
      Drawn E w (dealt H E sl cap hS r t (C.dealing r ω d)) r t h0 l k (0, m, m', u) ∧
      clearSig H E w (dealt H E sl cap hS r t (C.dealing r ω d)) r t h0 l msg k (0, m, m', u) = none := by
  obtain ⟨ω, a1, a2, a3⟩ := Engine.Witness.exists_table w hp ω₁ (relayRid w r t) ht E k (0, m, m', u)
  obtain ⟨b1, b2, b3⟩ := dealing_fits (H := H) (E := E) (sl := sl) (t := t) (w := w) (h0 := h0) hm ω
  exact ⟨ω, _, a1, b1, by unfold Engine.Witness.Drawn; rw [b2, b3]; exact ⟨a2, a3 l⟩, Engine.Witness.attempt_low_rejected H _ (draw_short k) _ _ _ _⟩
variable (L r) in
/-- **Pair keys meet** on every table whose seeds open, and some seeds of a KEM that does not always fail open. -/
theorem exists_meets (hp : p.Ok) (hC : p.Ch = ∅ ∧ p.Cs = ∅) (σ : Fin S) : (∀ C : Choice p L κ S, C.Opens → C.Meets σ r) ∧
    (κ.failure < 1 → ∃ z ∈ (Kem.seeds κ (net p L).host).support, ∀ C : Choice p L κ S, C.z = z → C.Opens) :=
  ⟨fun _ h => h.meets hp hC σ r, fun h => (exists_opens (net p L).host h).imp fun _ a => ⟨a.1, fun _ e => by subst e; exact a.2⟩⟩
variable (κ H E sl cap r t T level senders l msg) in
/-- **The signer's counts**: at most `n = 320 M + 11 N + 164` moves, `8 (19 (M + N) + 18) n` calls and nonces of the parties' code, `31 (M + 1)` coins
and tosses, and `2 |T|` calls of `G` and rounds 3. At 3 of 5 these are 1,819, 3,026,816, 186 and 6, and at 2 of 3 with five helpers apart
1,797, 2,443,920, 186 and 4. -/
theorem signer_counts : SignerCounts κ H E sl cap r t T level senders l msg (320 * p.M + 11 * p.N + 164)
    ((320 * p.M + 11 * p.N + 164) * (8 * (19 * (p.M + p.N) + 18))) (31 * (p.M + 1)) (2 * #T) := by
  rw [← show unitCost p = 8 * (19 * (p.M + p.N) + 18) by unfold unitCost; omega]
  exact ⟨relaySigner_tame, relaySigner_counted cap⟩

/-! ## Two setups -/
variable (κ H E msg)
/-- **The path at 3 of 5**, where the holders are their own helpers: any three holders sign and all five helpers send. -/
theorem signs_A (w) {T : Finset (Fin 5)} (hT : #T = 3) :
    SignsOnLinks κ H E Key.designSlots capA Nat.one_pos (0 : Fin 1) (1 : Fin 2) T 1 univ (0 : Fin 1) msg w Nat.one_pos :=
  signs setups_ok.1 ⟨rfl, rfl⟩ (by decide) (by decide) rfl hT (by decide) (by decide) (by decide)
/-- **The path with five helpers apart**, on either lane: any two of three holders sign at the level of two lanes. -/
theorem signs_B (w) {T : Finset (Fin 3)} (hT : #T = 2) (l : Fin 2) :
    SignsOnLinks κ H E Key.designSlots capB Nat.one_pos (0 : Fin 1) (1 : Fin 2) T 2 univ l msg w Nat.one_pos :=
  signs setups_ok.2 ⟨rfl, rfl⟩ (by decide) (by decide) rfl hT (by decide) (by decide) (by decide)
/-- **The refusal at 3 of 5.** -/
theorem refuses_A (w) {T : Finset (Fin 5)} (hT : #T = 3) :
    RefusesOnLinks κ H E Key.designSlots capA Nat.one_pos (0 : Fin 1) (1 : Fin 2) T 1 univ (0 : Fin 1) msg w Nat.one_pos :=
  refuses setups_ok.1 ⟨rfl, rfl⟩ (by decide) (by decide) rfl hT (by decide) (by decide) (by decide)
/-- **The refusal with five helpers apart.** -/
theorem refuses_B (w) {T : Finset (Fin 3)} (hT : #T = 2) (l : Fin 2) :
    RefusesOnLinks κ H E Key.designSlots capB Nat.one_pos (0 : Fin 1) (1 : Fin 2) T 2 univ l msg w Nat.one_pos :=
  refuses setups_ok.2 ⟨rfl, rfl⟩ (by decide) (by decide) rfl hT (by decide) (by decide) (by decide)
end GyreHelped.Links.Witness
