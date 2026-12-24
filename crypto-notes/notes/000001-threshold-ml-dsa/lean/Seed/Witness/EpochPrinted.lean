import Seed.Witness.EpochReal
import Seed.Witness.EpochLate
import Seed.Witness.Written
/-! # The epoch's premises can be met on the list of the specification

Up to 128 parties over Z_3329 with one keyed view or more and a timely plan. Step 9 opens the list of
Seed.Statement.KeyLayout: views with a key in increasing order, t in NTT form. Values and masks are extracted in the
order of step 4, the checks are Hankel products of 36 rows, digests have 48 bytes, and the root of keys is the list of
leaves, each with its key and offset as values. The KEM of the links, the signature schemes, ML-KEM's parts and the
types of seeds and keys are those of any world v. In session and phase, orders take the lowest points, and decoders
interpolate and correct no error (Seed.Witness.Written). The session's layout is not the specification's: it writes rows
and tables in bases that are picked by choice. Dealings are padded to 8,268 places a view in both sharings, and the list
to the columns of the squares. There is one attempt and no other epoch, and all malformed dealings of a party have one
name. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Printed
open Classical Finset Seed.Keys Seed.Witness.Session Seed.EpochReal Seed.EpochReal.World
open Seed.Witness.EpochReal (le_inst long_enough opening batch whole_run)
open Seed.Witness.Written
open Seed.Phase (KeyV KeyCols printed printedSquares widthOf Laid keyLin keyForms keySolve keyCoverL printed_reads)

/-- The values a of all views come first, view by view, and then the digits. -/
def number (n : ℕ) : KeyV (Fin n) ≃ Fin (n * 8268) := (Equiv.prodSumDistrib ..).trans <|
  (finProdFinEquiv.sumCongr finProdFinEquiv).trans (finSumFinEquiv.trans (finCongr (by ring)))
/-- Output i of l, where a place gives a values: all places at the power 0, then at the power 1, and so on. -/
def placeOf (n l a i : ℕ) : Fin (n * 8268 + 1) × ℕ := (.ofNat _ (i % ((l + a - 1) / a)), i / ((l + a - 1) / a))
theorem placeOf_lt {n l a i : ℕ} (ha : 0 < a) (hi : i < l) : (placeOf n l a i).2 < a := by
  have := Nat.lt_mul_div_succ (l + a - 1) ha
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_succ] at this; rw [Nat.mul_comm]; omega)
theorem placeOf_inj {n l a i j : ℕ} (hi : i < n * 8268) (hj : j < n * 8268) (e : placeOf n l a i = placeOf n l a j) :
    i = j := by
  have e1 := congrArg (·.1.val) e
  have e2 : i / _ = j / _ := congrArg (·.2) e
  simp only [placeOf, Fin.val_ofNat] at e1
  rw [Nat.mod_eq_of_lt ((Nat.mod_le _ _).trans_lt (hi.trans (Nat.lt_succ_self _))),
    Nat.mod_eq_of_lt ((Nat.mod_le _ _).trans_lt (hj.trans (Nat.lt_succ_self _)))] at e1
  rw [← Nat.div_add_mod i _, e1, e2, Nat.div_add_mod]

theorem card_all {N : ℕ} (h : N ≤ 128) : #(pts N) = N := by
  rw [pts, card_image_of_injOn, card_range]
  intro i hi j hj e
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
  simp only [coe_range, Set.mem_Iio] at hi hj
  omega
theorem zero_off {N : ℕ} (h : N ≤ 128) : (0 : Zp) ∉ pts N := fun c => by
  obtain ⟨i, hi, e⟩ := mem_image.1 c
  have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 e)
  have := mem_range.1 hi
  omega
theorem slots {f : ℕ} (h : f ≤ 128) (l l' : Fin (f + 1)) (e : (l.val : Zp) = l'.val) : l = l' := by
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
  exact Fin.ext (by omega)

local instance (priority := high) : DecidableEq Zp := fun a b => propDecidable (a = b)
variable (v : World) (N f T n c : ℕ) {U V : Type} [Fintype U] [Fintype V] (row : U → V) (key : Fin n ↪ V)
abbrev setup : Setup Zp Unit U V Zp := sized N f T row fun x => ∃ u, key u = x
variable (L : Type) {Sd Cn EK DK Ct K : Type} [Fintype L] [Fintype EK] [Fintype Ct] [Fintype K] [Nonempty Sd]
  [Nonempty Cn] [Nonempty K] (links : Kem Sd Cn EK DK Ct K)
/-- A key, a ciphertext and a shared key, for the places of the frames that the game fills with its draws. -/
def anyKey : EK := (links.keygen (choice inferInstance)).1
def anyCt : Ct × K := links.encaps (anyKey links) (choice inferInstance)
/-- The session, for joins that list signature keys in L and for the types of the KEM links. -/
def seedFrame : Seed.Session.Frame (setup N f T n row key) (pts N × Fin c) (Seed.Session.Real.kinds L Sd Cn EK Ct) K
    (Weights (setup N f T n row key) 36) (Fin (cols (setup N f T n row key))) 36 :=
  let b := (Session.frame (setup N f T n row key) (pts N × Fin c) K 36 (fun _ => ()) fun π => π.1.val).base
  { attempt := fun _ => (), point := fun π => π.1.val, seed := fun _ => choice inferInstance
    lasting := fun _ => choice inferInstance, coins := fun _ _ _ _ => choice inferInstance
    base :=
      { run := Prod.mk, part := id, id := fun r i d => (r, i, d), counted := Prod.mk, fileId := fun c h x => (c, h, x)
        echoed := Prod.mk, slice := id, root := id, longKey := fun _ => anyKey links
        kem := ⟨fun s => (anyKey links, s), fun _ _ => anyCt links, fun _ _ => (anyCt links).2⟩
        check := b.check, streamed := fun _ M i => lowest f (M.erase i), low := lowest, decCoin := fun _ => interp f
        decShown := fun _ _ => interp f, decCol := fun _ _ => interp f, flat := b.flat, unflat := b.unflat } }
abbrev Roots := Fin n → Option (Rho × Phase.KeyEntry)
def keysCore : Phase.KeyCore (Phase.Real.kinds Zp v.Bs v.EK v.Ct f) v.K (Fin (n * 8268 + 36) → Zp) (KeyCols n f)
    (Fin (n * 8268 + 1)) (Roots n) (Fin n) 36 f where
  base :=
    { committee := pts N, T := T, timely := true, name := Prod.mk, run := Prod.mk, part := id
      junk := fun r i _ => (r, i, fun _ => none, 0), junky := (· = none), blank := choice inferInstance
      id := fun r i d => (r, i, d), counted := Prod.mk, slice := id, read := Prod.mk, go := Prod.mk
      root := fun y ω o u => if Phase.Keyed (printedSquares n f) y u then
        some (rho fun l => ω (u, l), (printed n f).get y o u) else none
      kem := ⟨fun a => (anyKey v.kem, a), fun _ _ => anyCt v.kem, fun _ _ => (anyCt v.kem).2⟩
      check := fun _ _ g => hankel 36 g
      streamed := fun M d i => lowest d (M.erase i)
      place := fun M x => placeOf n (n * 8268) (#M - f) (number n x)
      mask := fun M s => if (finProdFinEquiv s).val < n * 8224 then
        placeOf n (n * 8224) (#M - f) (finProdFinEquiv s) else 0
      square := Function.extend (printedSquares n f) (fun q => some (q.1, .inl q.2)) fun _ => none
      digit := fun l => (l.1, .inr l.2), lin := fun y ω => keyLin v.keys.kem y ω (printed_reads n f)
      const := fun y ω => keyForms (printed n f) v.keys.kem y ω 0
      decDigits := interp f, decCol := fun _ => interp f }
  seed _ _ := choice inferInstance
  kemSeed n i s := (n, i, s)
  coins r i s j := (r, i, s, j)
  limit := f
  solve := keySolve (printed n f)
  cover := keyCoverL (printed n f) v.keys.kem
abbrev Posted := Zp × Phase.Ctx (Phase.Real.τ (keysCore v N f T n) Digest) ×
  Phase.Body Zp (Phase.Real.τ (keysCore v N f T n) Digest)
/-- N parties with c processes each, and n keyed views on the rows key u. H and H' give the digests of posts. -/
def world (H : Seed.Session.Real.Signable (seedFrame N f T n c row key (v.VK × v.VK) v.kem) Digest ⊕
    Unit × Zp × Roots n → v.Dp) (H' : Posted v N f T n → v.Dp) : World where
  S := Unit; U := U; V := V; P := Zp; Pr := pts N × Fin c; K := v.K; G := Weights (setup N f T n row key) 36
  Col := Fin (cols (setup N f T n row key)); Y := v.Y; R := Fin n; G' := Fin (n * 8268 + 36) → Zp
  Col' := KeyCols n f; I := Fin (n * 8268 + 1); Root := Roots n; C := v.C; Lb := v.Lb; Bs := v.Bs; Sd := v.Sd
  Cn := v.Cn; EK := v.EK; DK := v.DK; Ct := v.Ct; VK := v.VK; Ss := v.Ss; SK := v.SK; O := v.O; Rn := v.Rn
  Sg := v.Sg; Dp := v.Dp; Dg := Digest; Gs := v.Gs; Lg := v.Lg; k := 36; k' := 36; f := f
  p := setup N f T n row key
  seed := seedFrame N f T n c row key (v.VK × v.VK) v.kem
  keys := ⟨keysCore v N f T n, printedSquares n f, v.keys.kem⟩
  row := key
  kem := v.kem
  sig := v.sig
  hash := H
  core := v.core
  digest := H'
  mine _ := True
  blank := v.blank

/-- The sizes of the specification, with a keyed view and a process for each party. -/
structure Sizes : Prop where
  parties : 3 * f + 1 ≤ N ∧ N ≤ 128
  quorum : 2 * f + 1 ≤ T ∧ N + f < 2 * T
  some : 0 < n ∧ 0 < c
variable {N f T n c}
theorem laid : Laid (printed n f) v.keys.kem (keysCore v N f T n) :=
  ⟨rfl, rfl, fun _ _ => rfl, fun y ω => Phase.keyLin_add _ y ω (printed_reads n f), rfl, fun _ _ _ => rfl⟩
theorem streamed (M : Finset Zp) (d : ℕ) (i : Zp) (hi : i ∈ M) (h : d < #M) :
    (keysCore v N f T n).base.streamed M d i ⊆ M.erase i ∧ #((keysCore v N f T n).base.streamed M d i) = d := by
  have := lowest_spec (n := d) (M := M.erase i) (by rw [card_erase_of_mem hi]; omega)
  exact this

section Fits
variable (h : Sizes N f T n c)
include h
theorem seed_ok : (seedFrame N f T n c row key L links).Ok N (N.choose (f + 2)) (1 / 3329 ^ 21) (1 / 3329 ^ 36) := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := h
  have a := frame_ok (p := setup N f T n row key) (Pr := pts N × Fin c) (K := K) (k := 36)
    (attempt := fun _ => ()) (point := fun π => π.1.val) (N := N) (B := N.choose (f + 2)) (ε := 1 / 3329 ^ 21)
    ⟨by positivity, fun _ => ⟨zero_off h2, (card_all h2).le, (by omega : f < T)⟩, (text_ok row _).2.2⟩
    (fun _ => ⟨h3, by change #(pts N) + f < 2 * T; rwa [card_all h2],
      by change (#(pts N)).choose (f + 2) ≤ _; rw [card_all h2]⟩) (fun π => π.1.2) fun _ => slots (f := f) (by omega)
  rw [ZMod.card, Nat.cast_ofNat] at a
  exact ⟨a.setup, a.quorum, a.point, fun r i j => ⟨fun _ _ _ _ c hc => by
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hc; rfl, rfl⟩, a.check,
    fun _ M i hi (c : f < #M) => lowest_spec (n := f) (M := M.erase i) (by rw [card_erase_of_mem hi]; omega),
    fun _ _ => lowest_spec, fun _ _ => ⟨session_sound f, session_sound f, session_sound f⟩, a.slots,
    fun _ _ _ y _ _ => (entryVec _).symm_apply_apply y⟩
theorem restarts : Seed.Session.Real.Restarts (seedFrame N f T n c row key L links) c := ⟨h.3.2, fun s i => by
  refine (card_le_card_of_injOn (t := (univ : Finset (Fin c))) Prod.snd (fun _ _ => mem_univ _)
    fun a x b y e => ?_).trans (by simp)
  exact Prod.ext (Subtype.ext ((Uq.mem_filter'.1 x).2.2.trans (Uq.mem_filter'.1 y).2.2.symm)) e⟩
theorem game_ok (θ : KeysSim.Left (Fin n)) (lo : Phase.Low f θ.2.1) :
    (⟨keysCore v N f T n, θ.1, θ.2.1, θ.2.2⟩ : Phase.Game ..).Ok N
      (max (N.choose (f + 2)) ((N + 1).choose (2 * f + 2))) (1 / 3329 ^ 36) where
  sizes := ⟨h.1.1.trans (card_all h.1.2).ge, (card_all h.1.2).le,
    lt_of_eq_of_lt (congrArg (· + f) (card_all h.1.2)) h.2.2, zero_off h.1.2, le_rfl, le_max_left .., le_max_right ..⟩
  check := ⟨by positivity, fun M κ d y c => le_of_eq (by
    have := hankelUniversal Zp 36 (n * 8268 + 36) (n * 8268 + 1) (by omega) d y (by rintro rfl; cases κ <;> simp at c)
    rwa [ZMod.card, Nat.cast_ofNat] at this)⟩
  streamed := streamed v
  layout M c := by
    have sq : ∀ s, ((keysCore v N f T n).base.square s).isSome → (finProdFinEquiv s).val < n * 8224 := fun s hs => by
      by_cases e : ∃ q, printedSquares n f q = s
      · obtain ⟨q, rfl⟩ := e
        exact lt_of_eq_of_lt (congrArg Fin.val (Equiv.apply_symm_apply ..)) (finProdFinEquiv q).isLt
      · rw [(laid v).square, Function.extend_apply' (f := (printed n f).sq) _ _ _ e] at hs
        cases hs
    refine ⟨fun a b e => (number n).injective (Fin.ext (placeOf_inj (Fin.isLt _) (Fin.isLt _) e)),
      fun x => placeOf_lt (by omega) (Fin.isLt _), fun a ha b hb e => ?_, fun s => ?_⟩
    · have ha := sq a ha
      have hb := sq b hb
      have le : n * 8224 ≤ n * 8268 := Nat.mul_le_mul_left _ (by norm_num)
      exact finProdFinEquiv.injective (Fin.ext (placeOf_inj (ha.trans_le le) (hb.trans_le le)
        ((if_pos ha).symm.trans (e.trans (if_pos hb)))))
    · by_cases e : (finProdFinEquiv s).val < n * 8224
      · exact lt_of_eq_of_lt (congrArg Prod.snd (if_pos e)) (placeOf_lt (by omega) e)
      · exact lt_of_eq_of_lt (congrArg Prod.snd (if_neg e)) (by change 0 < _; omega)
  slots := slots (by have := h.1; omega)
  sound := ⟨interp_sound f, fun _ => interp_sound f⟩
  finds W J a b := Option.isSome_iff_exists.2 ⟨W, interp_reads f W J a b⟩
  solve := ((laid v).solves (printed_reads n f)).1
  cover := ((laid v).solves (printed_reads n f)).2
  tail := lo
theorem keys_code : Nonempty (Phase.Real.Code (keysCore v N f T n) Digest) := by
  obtain ⟨⟨h1, h2⟩, -, h3, -⟩ := h
  have : Nonempty v.Ct := ⟨(anyCt v.kem).1⟩
  exact Phase.code_exists (⟨keysCore v N f T n, ∅, 0, ∅⟩ : Phase.Game ..) (zero_off h2)
    (by rw [ZMod.card]; exact lt_of_eq_of_lt (congrArg (2 * ·) (card_all h2)) (by omega))
    (le_inst ((long_enough 36 (by norm_num)).trans (Fintype.card_le_of_injective
      (fun y => ((0 : Fin (n * 8268 + 1) → Zp), y)) fun _ _ e => congrArg Prod.snd e)))
    (le_inst (long_enough _ ((Nat.le_div_iff_mul_le f.succ_pos).2 (by omega))))
variable (H H')
/-- For any KEM with spread keys and any signature schemes, the world on the specification's list meets the premises of
the epoch's claims with the written solver and cover, the translation has its places and labels, and a place in the root
holds a leaf. -/
theorem printed_fits {γ : ℝ} (hγ : Seed.Session.Real.Spread v.kem γ) :
    (world v N f T n c row key H H').Ok N (N.choose (f + 2)) (max (N.choose (f + 2)) ((N + 1).choose (2 * f + 2))) c
      (1 / 3329 ^ 21) (1 / 3329 ^ 36) (1 / 3329 ^ 36) γ ∧
    Nonempty (Phase.Real.Code (keysCore v N f T n) Digest) ∧ Laid (printed n f) v.keys.kem (keysCore v N f T n) ∧
    Leaves (w := world v N f T n c row key H H') fun t u => (t u).map fun x => (x.1, x.2.1) := by
  have : Nonempty V := ⟨key ⟨0, h.3.1⟩⟩
  obtain ⟨-, b, d⟩ := digests_fit N f T c h.1.2 row fun x => ∃ u, key u = x
  exact ⟨⟨seed_ok row key _ v.kem h, ⟨game_ok v h, (laid v).keyish, rfl⟩, restarts row key _ v.kem h, hγ,
    ⟨by have := h.1.2; omega, le_inst b, le_inst d⟩, key.injective, fun u => (if_pos ⟨u, rfl⟩).ge⟩, keys_code v h,
    laid v, EpochLate.leaves_read (world v N f T n c row key H H') (printed n f) rfl
      ((laid v).holds (printed_reads n f)) fun _ _ _ _ => apply_ite (Option.map _) ..⟩
end Fits
/-- The process of the party at j. -/
def proc (h : 0 < N) (j : Zp) : pts N × Fin 1 := (if h' : j ∈ pts N then ⟨j, h'⟩ else ⟨_, mem_pts 0 h⟩, 0)
variable (h : Sizes N f T n 1) (hT : T ≤ N) (H H')
  (kem : ∀ a m, v.kem.decaps (v.kem.keygen a).2 (v.kem.encaps (v.kem.keygen a).1 m).1 =
    (v.kem.encaps (v.kem.keygen a).1 m).2)
  (sig : ∀ b a m c, (v.sig b).verify ((v.sig b).keygen a).1 m ((v.sig b).sign ((v.sig b).keygen a).2 m c))
  (core : ∀ a m c, v.core.verify (v.core.keygen a).1 m (v.core.sign (v.core.keygen a).2 m c))
include h hT kem
theorem moves : Phase.Moves v.kem (⟨keysCore v N f T n, ∅, 0, pts N⟩ : Phase.Game ..) := by
  have e : @SDiff.sdiff _ (@Finset.instSDiff Zp fun a b => propDecidable (a = b)) (pts N) ∅ = pts N :=
    @sdiff_empty _ (_) _
  have k := (card_all h.1.2).symm.trans (congrArg card e.symm)
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := h
  exact ⟨rfl, ⟨(by omega : 2 * f < N).trans_eq k, Nat.zero_le _, (by omega : 0 < T), hT.trans_eq k, zero_off h2⟩,
    fun M d i hi c => (streamed v M d i hi c).2, kem, interp_reads f, fun _ => interp_reads f, Phase.low_const _, e.le⟩
include sig
theorem able (hN : 0 < N) : EpochReal.Able (w := world v N f T n 1 row key H H') (proc hN) () N (N.choose (f + 2))
    (1 / 3329 ^ 21) (1 / 3329 ^ 36) := by
  have : Nonempty V := ⟨key ⟨0, h.3.1⟩⟩
  obtain ⟨a, b, d⟩ := digests_fit N f T 1 h.1.2 row fun x => ∃ u, key u = x
  have e : ∀ j ∈ pts N, (proc hN j).1.val = j := fun j hj => by rw [proc, dif_pos hj]
  exact ⟨seed_ok row key _ v.kem h, fun _ _ => ⟨session_finds f, session_finds f, session_finds f⟩,
    ⟨fun j hj => ⟨rfl, e j hj⟩, Subset.refl _, hT.trans (card_all h.1.2).ge⟩,
    fun π => Prod.ext (Subtype.ext (e _ π.1.2)) (Subsingleton.elim (α := Fin 1) _ _),
    Seed.Session.Real.exists_code (Dg := Digest) (seed_ok row key _ v.kem h) a (le_inst b) (le_inst d), kem, sig,
    ⟨rfl, rfl⟩, trivial⟩
include core
attribute [local irreducible] play in
/-- If the KEM never fails and signatures verify, an honest log runs the session and the phase on this list to a final
root of keys, and the challenge for the view u is answered exactly if its values give a key, on every draw. No clause
ties the root to the values. -/
theorem printed_run (hN : 0 < N) (seeds : Bool) (u : Fin n) (s₀ c₀ l) :
    play (w := world v N f T n 1 row key H H') seeds (opening (proc hN) () s₀ c₀ fun r =>
      .ask (.start r u) fun _ => batch 1 s₀ c₀ (pts N) l) (fun b _ σ => (∃ t, (t, true) ∈ σ.2.keys.fixed) ∧
        ∃ a, σ.2.keys.secret = some (some a) ∧ (b = true ↔ (secret (Phase.valsOf a u).1).isSome)) = 1 :=
  whole_run (able v row key h hT H H' kem sig hN) (moves v h hT kem) (show 1 ∈ pts N by simpa using mem_pts 0 hN) core l
omit h hT kem sig core
/-- The largest committee has these sizes, and a toy world of four parties with two keyed views meets the premises of
the run. -/
theorem sizes_met {C : Type} [Fintype C] (m : Timelock.Kem C) (Lb : Type) [Fintype Lb] (H H') :
    Sizes 128 42 86 16 1 ∧ Sizes 4 1 3 2 1 ∧ let v := EpochReal.small m Lb H H' True
    Seed.Session.Real.Spread v.kem (1 / Fintype.card Key) ∧
    (∀ a m, v.kem.decaps (v.kem.keygen a).2 (v.kem.encaps (v.kem.keygen a).1 m).1 =
      (v.kem.encaps (v.kem.keygen a).1 m).2) ∧
    (∀ b a m c, (v.sig b).verify ((v.sig b).keygen a).1 m ((v.sig b).sign ((v.sig b).keygen a).2 m c)) ∧
    ∀ a m c, v.core.verify (v.core.keygen a).1 m (v.core.sign (v.core.keygen a).2 m c) :=
  ⟨by constructor <;> norm_num, by constructor <;> norm_num, (plain_kem Key).1, fun _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ => rfl⟩

/-! ## A control for the premise -/
section Bare
open Seed.Phase Seed.Setup
variable {A : Kinds} {K G Col I Root R C : Type} {k f : ℕ} {L : KeyLayout R Col f} {m : Timelock.Kem C}
  (w : KeyCore A K G Col I Root R k f)
def bareLin (y : Fin (f + 1) × Col → Zp) (ω : R × Fin 44 → Zp) : KeyPoints R →ₗ[Zp] (Fin (f + 1) × Col → Zp) :=
  w.base.lin y ω ∘ₗ LinearMap.inl Zp _ _ ∘ₗ LinearMap.fst Zp _ _
/-- Step 9 with the tails left out, a solver by choice and no cover. -/
def bare : KeyCore A K G Col I Root R k f :=
  { w with
    base := { w.base with lin := bareLin w }
    solve := fun y ω o =>
      if h : ∃ t : KeyPoints R, (∀ l, t.1 (w.base.digit l) = ω l) ∧ bareLin w y ω t = o then h.choose else 0
    cover := fun _ _ => 0 }
theorem bare_solves : Solves (bare w) := by
  refine ⟨fun y t => ?_, fun y ω t => ⟨fun _ => rfl, (w.base.lin y ω).map_zero⟩⟩
  have c : ∃ t' : KeyPoints R, (∀ l, t'.1 (w.base.digit l) = t.1 (w.base.digit l)) ∧
      bareLin w y (fun l => t.1 (w.base.digit l)) t' = bareLin w y (fun l => t.1 (w.base.digit l)) t :=
    ⟨t, fun _ => rfl, rfl⟩
  have e : (bare w).solve y (fun l => t.1 (w.base.digit l)) (bareLin w y (fun l => t.1 (w.base.digit l)) t) =
      c.choose := dif_pos c
  exact ⟨fun l => (congrFun (congrArg Prod.fst e) _).trans (c.choose_spec.1 l),
    (congrArg (bareLin w y _) e).trans c.choose_spec.2⟩
variable {w} (r : L.Reads) (hl : Laid L m w)
include r hl
theorem bare_shows (y ω) (t : KeyPoints R) (u) (hk : Keyed L.sq y u) :
    (L.get y ((bare w).base.lin y ω t + (bare w).base.const y ω) u).2 =
      pack (signs (fun x => y (L.sq (u, x))) (valsOf t.1 u).1 0) := by
  refine (congrArg Prod.snd (hl.holds r y ω (t.1, 0) u hk)).trans ?_
  rw [keyEntries, if_pos hk]
  exact funext fun g => sub_zero _
/-- Control: with the tails left out, the list shows pack(s). Squares and digits stay, and a solver and a cover meet the
phase's premises. The premise Keyish refuses this game. -/
theorem bare_refused (u : R) : (bare w).base.square = w.base.square ∧ (bare w).base.digit = w.base.digit ∧
    Solves (bare w) ∧ (∀ y ω t u, Keyed L.sq y u → (L.get y ((bare w).base.lin y ω t + (bare w).base.const y ω) u).2 =
      pack (signs (fun x => y (L.sq (u, x))) (valsOf t.1 u).1 0)) ∧ ¬ Keyish L.sq m (bare w) := by
  refine ⟨rfl, rfl, bare_solves w, bare_shows r hl, fun c => ?_⟩
  have k : Keyed L.sq (fun _ => 1) u := ⟨by simp [HasKey], 1, by funext x; simp⟩
  have e := linEntries_add L m (fun _ => 1) 0 (keyCover L m (fun _ => 1) 0 1, 1)
  rw [linEntries_cover, zero_add] at e
  have a := bare_shows r hl (fun _ => 1) 0 0 u k
  rw [c.only (fun _ => 1) 0 _ _ e, bare_shows r hl (fun _ => 1) 0 _ u k] at a
  have e' := congrFun (congrArg Prod.snd (congrFun e u)) 0
  simp only [keyEntries, if_pos k, forms] at e'
  rw [← a] at e'
  simp at e'
  exact one_ne_zero (sub_eq_self.1 e'.symm)
end Bare
end Seed.Witness.Printed
