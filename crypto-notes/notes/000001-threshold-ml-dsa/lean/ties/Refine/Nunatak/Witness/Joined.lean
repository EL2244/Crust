import Refine.Nunatak.Statement.Joined
import Refine.Nunatak.Proof.Joins.Served
import Refine.Nunatak.Proof.Dealer.FormsPlan
import Refine.Nunatak.Witness.KeygenGame
/-!
# The game from key generation on has outside calls, and an honest run reaches the hand-over

The premise Reads holds together with the outside calls of both games, with no premise for a function that shows the key in
one stream, and at KMAC under the premises on its streams. An adversary that follows the protocol leaves both honest parties
with shares of one key.
-/
noncomputable section
namespace Refine.Nunatak.Joined.Witness
open Classical Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Function
open _root_.Nunatak.Engine (B32 PairKey Sid)
open _root_.Nunatak.Engine.Keygen (Str32 Str64 KRec)
open _root_.Nunatak.Engine.Labels (Label input wireDesign kmac)
open _root_.Nunatak.Whole (Raw rawOf)
open _root_.Nunatak.Whole.Bytes (joint)
open Refine.Nunatak.Keygen (kem field expandA str32)
open Refine.Nunatak.Keygen.Game (padLength Move Takes)
open Refine.Nunatak.Keygen.Witness (Correct opening carry)
open Refine.Nunatak.Engine _root_.Nunatak.Engine
open Refine.Nunatak.Engine.Exchange (padLen)

/-- **The premises hold together**, for some function in place of KMAC. -/
def Met : Prop := ∃ (B : Keygen.Hashes) (_ : Keygen.Game.Outside B) (D : Whole.Outside) (e : B32 ≃ GF) (K : _) (kg : _),
  Reads (B := B) D e e K kg ∧ Correct B
/-- **They hold at KMAC and the design's hashes**, where the streams hold enough values to keep, ML-KEM takes its own keys
whatever the coins, and no two keys give one seed's bytes at the name 0. -/
def MetAtKmac : Prop := AmpleEngine → Keygen.AmpleKeygen → (Injective fun k => (rawOf padLen kmac k 0).1) →
  ∀ (X : nunatak.Ext) pk en de, @Keygen.KemRuns X pk en de →
  (∀ seed m : Bytes, seed.length = 64 → m.length = 32 → en (pk seed) m ≠ none) →
  (∀ ek m m' : Bytes, m.length = 32 → m'.length = 32 → en ek m = none → en ek m' = none) →
  ∃ (B : Keygen.Hashes) (_ : Keygen.Game.Outside B) (D : Whole.Outside) (e : B32 ≃ GF) (kg : _),
    Keygen.IsDesign B pk en de ∧ D.sign = made X ∧ D.O = realOracles ∧ Reads (B := B) D e e kmac kg
variable {B : Keygen.Hashes}
/-- A move of key generation's game as a call on runs. Shares and records are not read. -/
def asRun : (m : Move B (Raw padLen)) → Prog (Run B) Run.Reply m.Reply
  | .start ρ => call (R := Run.Reply) (.start ρ)
  | .deliver k i bad honest => call (R := Run.Reply) (.deliver k i bad honest)
  | .oracle z => call (R := Run.Reply) (.oracle z)
  | .share .. | .batch .. => pure none
/-- **An honest run reaches the hand-over.** If ML-KEM never fails, the first stage that follows the protocol in the place of the
corrupt party leaves both honest parties with shares of one key of ML-DSA-65, on every draw. -/
def Hands : Prop := Words64 → ∀ (B : Keygen.Hashes) (C : Keygen.Game.Outside B) (T : Keygen.Game.Tables B × Whole.Tables) (F : Prf B)
  (c : Party) (ρ : Roles) (n : Str32) (cs : Party → (kem B).Coins), Keygen.Game.Points B T.1 → Takes B → Correct B →
  Leaves (fun r => r.2.broke = false ∧ ∃ u ∈ kept r.2 0 (c + 1), ∃ v ∈ kept r.2 0 (c + 2), ∃ K, OneKey c u v K)
    (((opening C T.1 c ρ n cs).via asRun).serve (runs C T c fun _ => False) ⟨[], false⟩)

/-! ## The outside calls -/

/-- The records of key generation, read from the streams. -/
def records (B : Keygen.Hashes) (k : PairKey) (s : Str64) : Nunatak.Engine.Keygen.Wire.Link padLength × KRec field :=
  ((Keygen.Witness.streams B k (.inr s)).1.2, (Keygen.Witness.streams B k (.inr s)).2)
theorem expands (K) (h : ∀ x : Bytes, x.length = 96 → (B.sha x).length = 64) :
    Keygen.Game.Expands B (joint padLen K (records B)) := ⟨fun _ _ => ⟨rfl, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩, h⟩
theorem metAtKmac : MetAtKmac := fun A A' one X pk en de h a b => by
  obtain ⟨B, d, ⟨C⟩, t, x, -⟩ := Keygen.Witness.together A' X pk en de h a b
  obtain ⟨e, i⟩ := isBits
  obtain ⟨D, s, o, f⟩ := (served A X).game e i
  exact ⟨B, C, D, e, records B, d, s, o, t, expands _ x.2, f, one⟩
/-- The key's bytes in the stream of the link's MAC key, and 255 in all others. -/
def showing (k : PairKey) (x : Bytes × ℕ) : Fin 256 := if x.1.getD 74 0 = 111 then (b32Bytes k).getD x.2 0 else 255
theorem input_mark (s : Sid) (l : Label) (n : ℕ) : (input s l n).getD 74 0 = 111 ↔ l = .onlineMac := by
  have e (y z : Bytes) (h : 10 < y.length) : (Nunatak.Engine.Labels.bytesOf (n := 64) s ++ y ++ z).getD 74 0 = y.getD 10 0 := by
    have l : (Nunatak.Engine.Labels.bytesOf (n := 64) s).length = 64 := List.length_ofFn
    simp only [List.getD_eq_getElem?_getD, List.append_assoc]
    rw [List.getElem?_append_right (by omega), l, List.getElem?_append_left (by omega)]
  have := (by decide +kernel : ∀ l : Label,
    let y := Fips204.Keccak.leftEncode (Labels.ascii l.text).length ++ Labels.ascii l.text
    10 < y.length ∧ (y.getD 10 0 = 111 ↔ l = .onlineMac)) l
  rw [input, List.append_assoc _ _ (Labels.ascii l.text), e _ _ this.1]
  exact this.2
theorem showing_eq (k : PairKey) (s : Sid) : (fun l n i => showing k (input s l n, i)) =
    fun (l : Label) (_ : ℕ) i => if l = .onlineMac then (b32Bytes k).getD i 0 else 255 := by
  funext l n i; simp only [showing, input_mark]
theorem showing_pad (k : PairKey) (s : Sid) (i : Signer) (n j : ℕ) : showing k (input s (.pad i) n, j) = 255 := by
  simp only [showing, input_mark, reduceCtorEq, if_false]
open _root_.Nunatak.Engine.Labels in
/-- The expansions that these streams give. -/
def shown (e : B32 ≃ GF) : Oracles :=
  let f : Flow := fun _ => 255
  ⟨realOracles.mac, fun _ _ _ => nonceOf f, fun _ _ _ => attemptOf f, fun _ _ _ j => ((f j).val : ZMod 16),
    fun _ _ _ => (Nunatak.Engine.Labels.elemAt e f 0, Nunatak.Engine.Labels.elemAt e f 32), fun _ _ _ => (fun r => residue f r, fun r => residue f (9 + r.val)),
    fun _ _ r => (fun j => residue f (2816 * r.val + j.val), fun j => residue f (2816 * r.val + 1280 + j.val)),
    fun _ _ k r => residue f (9 * k.val + r.val), fun k _ => fix 32 k⟩
attribute [local irreducible] showing in
theorem shown_seed (e : B32 ≃ GF) (k : PairKey) (s : Sid) : Labels.design (F := gfField) (M := etaMac) e e showing k s =
    seedOfFlows e (fun _ _ _ _ _ => 255) (shown e) (b32Bytes k) s := by
  unfold Labels.design
  rw [showing_eq]
  simp only [seedOfFlows, Labels.seedOf, Seed.mk.injEq, reduceCtorEq, if_false, if_true, true_and, and_true, shown]
  rw [ofFn_fix _ _ (b32Bytes_length k), toB32_b32Bytes]
  have key : Labels.bitsAt (fun i => (b32Bytes k).getD i 0) 0 256 = k := b32Bytes_inj ((read_bits _ 0).symm.trans
    (List.ext_getElem (List.length_ofFn.trans (b32Bytes_length k).symm) fun i a b => by
      simp only [Mldsa.read, List.getElem_ofFn, Nat.zero_add, List.getD_eq_getElem _ _ b]))
  rw [key]
  exact ⟨rfl, rfl⟩
attribute [local irreducible] showing input in
theorem shown_eq (e : B32 ≃ GF) : wireDesign (F := gfField) (M := etaMac) e e padLen showing =
    recordsFrom e (fun _ _ _ _ _ => 255) (shown e) :=
  funext fun k => funext fun s => Prod.ext (shown_seed e k s) (funext fun i => funext fun n => funext fun j => showing_pad k s i n j)
theorem showing_one : Injective fun k => (rawOf padLen showing k 0).1 := fun k k' h => by
  refine b32Bytes_inj (List.ext_getElem (by simp only [b32Bytes_length]) fun i a b => ?_)
  have l : i < 32 := b32Bytes_length k ▸ a
  have := congrFun h ⟨.onlineMac, ⟨0, by decide⟩, ⟨i, l⟩⟩
  simp only [Nunatak.Whole.rawOf, Nunatak.Whole.address, showing, input_mark, if_true] at this
  simpa [List.getD_eq_getElem?_getD, a, b] using this
theorem met : Met := by
  obtain ⟨e, h⟩ := isBits
  obtain ⟨D, -, -, f⟩ := outside_of h (table_runs someTables Whole.noPlan [] (shown e)) (table_defined someTables Whole.noPlan [] (shown e))
    (str := fun _ _ _ _ _ => 255) (fun _ _ _ _ => (WP.spec_ok _).2 ones_gives) fun _ _ _ _ => ones_pointed
  exact ⟨_, Keygen.Witness.outside _ (Keygen.Witness.runs D.sign), D, e, showing, records _,
    ⟨Keygen.Witness.takes, expands _ fun _ _ => by simp [Keygen.Witness.HH], f.trans (shown_eq e).symm, showing_one⟩, fun _ _ => rfl⟩

/-! ## The honest run -/

def reading : Move B (Raw padLen) → Bool | .share .. | .batch .. => true | _ => false
theorem as_run (C T F c shut) {α : Type} {p : Prog (Move B (Raw padLen)) Move.Reply α} (h : p.Calls reading 0) (w) :
    (p.via asRun).serve (runs C T c shut) w = p.serve (Keygen.Game.host C T.1 F c) w := by
  induction p generalizing w with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b) w)
  | ask m k ih =>
    have e : ((Prog.ask m k).via asRun).serve (runs C T c shut) w =
        (asRun m).serve (runs C T c shut) w >>= fun r => ((k r.1).via asRun).serve (runs C T c shut) r.2 := serve_seq ..
    have a : (asRun m).serve (runs C T c shut) w = Keygen.Game.host C T.1 F c m w := by
      cases m
      case share => exact absurd h.1 (Nat.not_succ_le_zero 0)
      case batch => exact absurd h.1 (Nat.not_succ_le_zero 0)
      all_goals exact serve_call ..
    rw [e, a]
    exact congrArg (_ >>= ·) (funext fun r => ih r.1 ((h.2 r.1).mono (Nat.sub_le ..)) r.2)
theorem carry_reads (H own c ρ n r st ins last) : (carry (B := B) (Yb := Raw padLen) H own c ρ n r st ins last).Calls reading 0 := by
  induction n generalizing r st ins last with
  | zero => trivial
  | succ n ih =>
    refine ⟨le_rfl, fun a => ⟨le_rfl, fun b => ?_⟩⟩
    show Prog.Calls _ (Option.elim _ _ _) _
    cases (Keygen.next H own st [] ins[c.val]!).toOption
    exacts [trivial, ih ..]
theorem centred_short {n : ℕ} {v : Vec n ℤ} (h : size v ≤ 4) : centred (modq v) = v := funext fun i => by
  have : (v i).natAbs ≤ 4 := (Finset.le_sup (f := fun i => (v i).natAbs) (Finset.mem_univ i)).trans h
  show ZMod.valMinAbs _ = _
  rw [ZMod.valMinAbs_spec]
  refine ⟨rfl, ?_⟩
  simp only [Set.mem_Ioc, q]
  omega
theorem near : ∀ p : Party, p + 1 ≠ p ∧ p + 2 ≠ p ∧ p + 2 ≠ p + 1 := by decide
theorem hands : Hands := fun W B C T F c ρ n cs P t k => by
  rw [as_run C T F c _ (p := opening C T.1 c ρ n cs) ⟨le_rfl, fun _ => carry_reads ..⟩]
  refine Keygen.Game.leaves_mono (Keygen.Witness.carried W C T.1 F c ρ n cs P t k) ?_
  rintro ⟨_, _⟩ ⟨fresh, coins, z, rfl, d⟩
  obtain ⟨c₁, c₂, -⟩ := near c
  let H := Keygen.Witness.all C T.1 c coins n cs
  let S := Keygen.Honest.sessionOf H Keygen.Witness.seeds ρ (update fresh c n)
  have sum := @Keygen.Honest.pieces_total (C.X T.1 n cs) H S
  let K : Keys := ⟨(S.rho H, expandA (S.rho H)), Keygen.Honest.keyOf ((S.R H 0).digit + (S.R H 1).digit + (S.R H 2).digit),
    S.piece H, fun p => str32 (S.key p)⟩
  have part (p) (hp : p ≠ c) : ∃ y ∈ kept ⟨[z], false⟩ 0 p, PartOf K p y := by
    obtain ⟨st, h, -, y, sh, e, m, share⟩ := d p hp
    have me : st.me = p := h.facts.1
    obtain ⟨k, -, fin⟩ := h
    obtain rfl : S.share H (ρ.symm p) = sh := Option.some.inj ((fin rfl).symm.trans m)
    have back : S.ρ (ρ.symm p) = p := ρ.apply_symm_apply p
    obtain ⟨n₁, n₂, n₃⟩ := near p
    have image : image K.a.2 K.s = (S.share H (ρ.symm p)).key.2 := by
      show _ = Nunatak.Engine.Keygen.tOf _ _ + Nunatak.Engine.Keygen.tOf _ _ + Nunatak.Engine.Keygen.tOf _ _
      rw [Keygen.Honest.tOf_sum, sum]; rfl
    refine ⟨y, by simp only [kept, List.getElem?_cons_zero, Option.bind_some, e, Option.mem_def], ?_, fun j d => ⟨?_, ?_⟩⟩
    · rw [image]; exact share.key
    · have piece : (S.share H (ρ.symm p)).pieces j = S.piece H j := by
        have : j = p + 1 ∨ j = p + 2 := (by decide : ∀ p j : Party, j ≠ p → j = p + 1 ∨ j = p + 2) p j d
        simp only [Keygen.Honest.Session.share, back]
        rcases this with rfl | rfl
        · rw [update_of_ne n₃.symm, update_self]
        · rw [update_self]
      have x := (share.pieces j (me ▸ d)).1
      rwa [piece] at x
    · rw [share.keys j, k.keys j (me ▸ d)]
  obtain ⟨u, hu, a⟩ := part _ c₁
  obtain ⟨v, hv, b⟩ := part _ c₂
  have short := Keygen.Honest.keyOf_short ((S.R H 0).digit + (S.R H 1).digit + (S.R H 2).digit)
  refine ⟨rfl, u, hu, v, hv, K, a, b, ?_, short.1, short.2⟩
  unfold Nunatak.Whole.keyOf
  rw [Fin.sum_univ_three, show K.piece 0 + K.piece 1 + K.piece 2 = _ from sum, centred_short short.1, centred_short short.2]

end Refine.Nunatak.Joined.Witness
