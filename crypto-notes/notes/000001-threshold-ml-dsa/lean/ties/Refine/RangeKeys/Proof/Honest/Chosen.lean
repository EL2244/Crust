import Refine.RangeKeys.Proof.Honest.Noise
import Refine.RangeKeys.Proof.Honest.Blocks
import Refine.RangeKeys.Proof.Quiet
import Refine.RangeKeys.Proof.Honest.Decodes
/-! # The run of the witnesses -/
noncomputable section
namespace Refine.RangeKeys.Honest
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Bridge Code Witness Classical
open Refine.Nilas (label first used weights encodeList)
open Refine.Nilas.Witness (vecOf vecOf_bytes firstRow)
open Fips204.Keccak (cshake256)
variable (P : Published) (d : ℕ)

/-- Dealer d draws the published key in its key lots and the nonce back in its nonce lots. All other lots are 0. -/
def drawing (x : Bytes) : ℕ → Fin 256 :=
  if number (cut x 65 2) < 16 then giving (used (weights firstRow.s1)) (used (weights firstRow.s2)) (if x[64]!.val = d then P.s else 0)
  else giving (used (weights firstRow.y1)) (used (weights firstRow.y2)) (if x[64]!.val = d then back else 0)
/-- The first n bytes of x, filled with zeros. -/
def padded (n : ℕ) (x : Bytes) : Bytes := List.ofFn (fix n x)
theorem padded_length (n : ℕ) (x : Bytes) : (padded n x).length = n := List.length_ofFn
theorem padded_twice {m n : ℕ} (h : m ≤ n) (x : Bytes) : padded m (padded n x) = padded m x :=
  congrArg List.ofFn (funext fun j => by
    rw [fix, padded, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; omega), List.getElem_ofFn]; rfl)
def oracles : Oracles where
  g l x := if l = label "range-keys/rho" then ((List.ofFn P.a.1)[·]!) else if l = label "range-keys/draw" then drawing P d x
    else cshake256 l x
  gq l x := Refine.Nilas.padOfStream (cshake256 l x)
  h := Fips204.real.out
  mat _ := P.a.2
  keygen _ s := some (padded 2592 (List.ofFn s), [0])
  sign _ _ _ _ := some (zeros 4627)
  verify _ _ _ σ := decide (σ.length = 4627)
  domain := 0
  values l x head k := candidate (cshake256 l x) head (Nat.nth (candidate (cshake256 l x) head · < q) k)
  kemKey := padded 1568
  kemValid _ := true
  encaps _ r := some (padded 1568 r, padded 32 r)
  decaps _ := padded 32
theorem verify_ok {s k m σ} (h : σ.length = 4627) : (oracles P d).verify s k m σ = true := decide_eq_true h
theorem signed {s k m r} {σ : Bytes} (h : σ ∈ (oracles P d).sign s k m r) : σ.length = 4627 := Option.some.inj h ▸ zeros_len _
theorem oracles_lengths : Lengths (oracles P d) := by
  refine ⟨fun _ => by simp only [oracles, padded_length], fun _ _ y h => ?_, fun _ _ => by simp only [oracles, padded_length], fun _ _ k h => ?_, fun _ k h => ?_,
    fun _ _ _ _ σ h => (signed P d h).le, fun _ _ _ _ σ h => signed P d h, fun _ _ _ _ h => (of_decide_eq_true h).le⟩ <;>
    rw [← Option.some.inj h] <;> simp [padded_length]
def keyAt (i : Fin 4) : Bytes := .replicate 2592 (Fin.ofNat 256 (i.val + 1))
def committee : Nilas.Committee Bytes := ⟨2, 4, 2000, List.ofFn keyAt⟩
def group : Group := ⟨87, committee, dig (oracles P d) "range-keys/list" (encodeList 87 committee), firstRow, P.a⟩
def inputs : Inputs where
  S := [1, 2, 3]
  id l := ⟨.MlDsa87, vecOf (.replicate 2592 (Fin.ofNat 256 l)), vecOf []⟩
  lasting l := arr 32#usize fun _ => Fin.ofNat 256 l
  seed l k := arr 64#usize fun _ => Fin.ofNat 256 (16 * l + k)
  rnd l k := arr 32#usize fun _ => Fin.ofNat 256 (16 * l + k)
  sh := ⟨1#usize, 48#usize, 15#usize⟩
  τ := ⟨1000#u64, 2000#u64, alloc.vec.Vec.new U8⟩
  salt := arr 32#usize 0
  v := 0#usize
  ctx := Refine.Nilas.Signs.none8
  M := Refine.Nilas.Signs.none8
  later _ x := x

theorem made (h : Wide) : ∃ list grp, @shape.Group.new (calls (oracles P d)) (arr 32#usize 0) list = ok (.Ok grp) ∧
    GroupIs grp (group P d) := by
  obtain ⟨wf, lo⟩ := listOf_encode (set := 87) (.inr rfl) rfl (t := 2) (n := 4) (last := 2000) (by omega) (by norm_num)
    keyAt fun _ => List.length_replicate
  have e : bytes (vecOf (encodeList 87 committee)).deref.val = encodeList 87 ⟨2, 4, 2000, List.ofFn keyAt⟩ := by
    have w : 2 ^ 62 ≤ Usize.max := h
    have fl := flatten_length keyAt (m := 2592) fun _ => List.length_replicate
    rw [deref_val]
    refine vecOf_bytes ?_
    simp only [encodeList, committee, nilas_le, List.length_append, le_length, fl]; omega
  obtain ⟨r, hr, hs⟩ := spec_imp_exists ((groups (oracles P d)).1 (X := calls (oracles P d)) (arr 32#usize 0)
    (vecOf (encodeList 87 committee)).deref h (calls_run _ (oracles_lengths P d)))
  have nd : (List.ofFn keyAt).Nodup := List.nodup_ofFn.2 fun i j e => by
    have := congrArg Fin.val ((List.replicate_inj.1 e).2.resolve_left (by norm_num))
    have hi := i.isLt; have hj := j.isLt
    simp only [Fin.val_ofNat] at this
    exact Fin.ext (by omega)
  simp only [e, lo, wf, nd, not_true_eq_false, if_false] at hs
  obtain ⟨grp, rfl, row, -, is⟩ := (if_neg (by norm_num)).mp hs
  have ρ : fix 32 (short (oracles P d) "range-keys/rho" (bytes (arr 32#usize 0).val)) = P.a.1 := by
    simp only [short, oracles, if_true]
    rw [first_get _ List.length_ofFn, fix_ofFn]
  obtain ⟨w, e', hw⟩ := spec_imp_exists (Refine.Nilas.params_row_spec grp.list.t)
  rw [show grp.list.t.val = 2 from is.t] at hw
  have fr : grp.row = firstRow := (by simpa using row.symm.trans e' : grp.row = w).trans (Option.some.inj (hw.symm.trans first_row))
  rw [ρ, fr] at is
  exact ⟨_, grp, hr, is⟩
theorem standard : Standard (oracles P d) (group P d) :=
  ⟨fun _ _ => rfl, oracles_lengths P d, P.expands, fun _ _ => ⟨rfl, rfl⟩,
    fun _ _ _ _ _ _ h => verify_ok P d (signed P d h), fun _ _ => rfl⟩
theorem hashed : Hashed ["range-keys/rho", "range-keys/draw"] (oracles P d) := ⟨fun l h => funext fun x => by
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  simp only [oracles, if_neg h.1, if_neg h.2], fun _ _ => rfl, fun _ _ _ _ => rfl⟩
theorem honest : Honest (oracles P d) (group P d) inputs := by
  have big := usize_big
  have cap : firstRow.cap.val = 4640 := first_is.2.2.2.2.2.2.2.2.1
  have nil : Refine.Nilas.Signs.none8.val = [] := Slice.from_val ..
  refine ⟨⟨by decide, (by decide : ∀ p ∈ [1, 2, 3], 1 ≤ p ∧ p ≤ 4)⟩, (by decide : 4 - (4 - 1) / 3 ≤ [1, 2, 3].length),
    ⟨le_rfl, by show 1 ≤ firstRow.cap.val; omega, by decide, by decide⟩,
    ⟨by decide, (le_rfl : 2000 ≤ 2000), Nat.zero_le _⟩, fun l hl => ⟨rfl, ?_, fun m r σ h => ?_⟩, (by decide : 0 < min 1 ([1, 2, 3].length * ((1 * ((4 - 1) / 3 + 1) + 4 - 1) / 4) / ((4 - 1) / 3 + 1))),
    (congrArg List.length nil).trans_le (Nat.zero_le _),
    (congrArg List.length nil).trans_lt (by norm_num)⟩
  · refine (vecOf_bytes (by rw [List.length_replicate]; omega)).trans ?_
    have hl : l ∈ [1, 2, 3] := hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    exacts [(ofFn_get keyAt 0).symm, (ofFn_get keyAt 1).symm, (ofFn_get keyAt 2).symm]
  · exact ⟨signed P d h, verify_ok P d (signed P d h)⟩

/-! ## The lots -/
abbrev run : Run := runOf (oracles P d) (group P d) inputs
theorem lot_eq {i a : ℕ} (hi : i < 256) (ha : a < 65) : ((run P d).lot i a).x =
    if i = d then (if a < 16 then P.s else back) else 0 := by
  obtain ⟨-, s1, s2, y1, y2, -⟩ := first_is.2
  have fw := @Refine.Nilas.Signs.first_weight
  have zero : size (0 : Pair).1 ≤ 4 ∧ size (0 : Pair).2 ≤ 4 := ⟨size_zero.le.trans (Nat.zero_le _), size_zero.le.trans (Nat.zero_le _)⟩
  have st : ∀ σ, (oracles P d).g (label "range-keys/draw") (stem (run P d).sid i a σ) =
      if a < 16 then giving (used (weights firstRow.s1)) (used (weights firstRow.s2)) (if i = d then P.s else 0)
      else giving (used (weights firstRow.y1)) (used (weights firstRow.y2)) (if i = d then back else 0) := fun σ => by
    have l64 : (run P d).sid.length = 64 := List.length_ofFn
    have e1 : (stem (run P d).sid i a σ)[64]!.val = i := by
      rw [stem, List.append_assoc, List.append_assoc, append_get!, l64, if_neg (by omega)]
      simp [le, Nat.mod_eq_of_lt hi]
    have e2 : number (cut (stem (run P d).sid i a σ) 65 2) = a := by
      rw [stem, cut_append _ _ _ (by rw [List.length_append, l64, le_length]) (le_length ..), number_le, Nat.mod_eq_of_lt (by omega)]
    simp only [oracles, if_neg (show label "range-keys/draw" ≠ label "range-keys/rho" by decide), if_true, drawing, e1, e2]
  have kl : (run P d).sh.keyLots = 16 := rfl
  have row : (run P d).g.row = firstRow := rfl
  have O : (run P d).O = oracles P d := rfl
  rw [Run.lot, form, kl, row, O]
  split
  · next c =>
    simp only [draw, st, if_pos c]
    exact drawn_giving (fw s1) (fw s2) (by split; exacts [P.short, zero])
  · next c =>
    simp only [draw, st, if_neg c]
    exact drawn_giving (fw y1) (fw y2) (by split; exacts [back_short, zero])
theorem sum_one {L : List ℕ} (nd : L.Nodup) (h : d ∈ L) (x : Pair) : (L.map fun i => if i = d then x else 0).sum = x := by
  rw [← List.sum_toFinset _ nd, Finset.sum_ite_eq', if_pos (List.mem_toFinset.2 h)]
theorem plain (hd : d = (run P d).order[0]!) (L : (run P d).Lays) : Plain P (run P d) := by
  obtain ⟨a, b, c, o⟩ := List.length_eq_three.1 L.order.length_eq
  have nd : [a, b, c].Nodup := o ▸ L.order.nodup_iff.2 (by decide : [1, 2, 3].Nodup)
  have ab : b ≠ a := fun e => by simp [e] at nd
  obtain rfl : d = a := by rw [hd, o]; rfl
  have small : ∀ i ∈ (run P d).S, i < 256 := (by decide : ∀ i ∈ [1, 2, 3], i < 256)
  have lots : (run P d).sh.lots (run P d).g = 65 := (by decide : 1 + 15 + (1 * ((4 - 1) / 3 + 1) + 4 - 1) / 4 + 48 = 65)
  have kl : (run P d).sh.keyLots = 16 := rfl
  obtain ⟨x, y, pl⟩ : ∃ x y, (run P d).places = [(d, x), (b, y)] := by
    have f : (run P d).g.f = 1 := (by decide : (4 - 1) / 3 = 1)
    simp only [Run.places, Layout.lots, Run.layout, layout, o, f, show (run P d).v = 0 from rfl]
    exact ⟨_, _, rfl⟩
  have at' : ∀ e ∈ (run P d).places, ((run P d).lot e.1 e.2).x = if e.1 = d then back else 0 := fun e he => by
    have := L.nonce.1.2 e he
    rw [lot_eq P d (small _ this.1) (lots ▸ this.2), if_neg (not_lt.2 (kl ▸ L.nonce.2 e he))]
  have x1 := at' (d, x) (by simp [pl]); have x2 := at' (b, y) (by simp [pl])
  rw [if_pos rfl] at x1; rw [if_neg ab] at x2
  have nil : Refine.Nilas.Signs.none8.val = [] := Slice.from_val ..
  refine ⟨fun _ _ => rfl, rfl, ?_, ?_, congrArg bytes nil, congrArg bytes nil, first_is.2.2.2.2.2.2.1, first_is.2.2.2.2.2.2.2.2.2, ?_⟩
  · have mem : d ∈ (run P d).makers := List.mem_filter.2
      ⟨rising_mem (honest P d).rising (L.order.subset (o ▸ List.mem_cons_self ..)), by rw [o]; exact decide_eq_true (List.mem_cons_self ..)⟩
    rw [Run.s, Run.total, List.map_congr_left (g := fun e => if e.1 = d then P.s else 0) fun e he => by
      have := L.key.1.2 e he
      rw [lot_eq P d (small _ this.1) (lots ▸ this.2), if_pos (show e.2 < 16 from kl ▸ L.key.2 e he)]]
    have := sum_one d (rising_nodup L.makers.2.1) mem P.s
    rwa [← List.map_fst_zip (l₁ := (run P d).makers) (l₂ := (run P d).makers.map (run P d).keyLot) (by simp), List.map_map] at this
  · simp only [Run.y, Run.total, pl, List.map_cons, List.map_nil, x1, x2, List.sum_cons, List.sum_nil, add_zero]
  · simp only [Run.w, pl, List.map_cons, List.map_nil, x1, x2]

/-- One of two rows cannot be left without the key. -/
theorem either {R : Run} (h : Plain P R) (ok : R.g.Ok) (f : R.g.f = 1) (rise : R.g.Rising [1, 2]) (C : R.Combines)
    (y : Curve R.g.f 1280 (R.share R.places) ∧ R.share R.places 0 = List.ofFn (modq R.y.1))
    (r : Curve R.g.f 1280 R.response ∧ R.response 0 = List.ofFn (modq (R.y.1 + scale R.c.2 R.s.1))) : ∃ l ∈ [1, 2],
    R.key.assemble R.found (atZero (points [1, 2]) ([1, 2].map (Function.update R.response l (R.share R.places l))) (R.g.f + 1)) = none := by
  have zy := (zero_on ok rise (by rw [f]; rfl) y.1).trans y.2
  have zr := (zero_on ok rise (by rw [f]; rfl) r.1).trans r.2
  have ly := y.1.1
  have lr := r.1.1
  generalize R.share R.places = Y at *
  generalize R.response = Z at *
  have form : ∀ a b : Vals, a.length = 1280 → atZero (points [1, 2]) [a, b] (R.g.f + 1) = List.ofFn fun k : Fin (5 * 256) =>
      (lagrange (points [1, 2]) 0)[0]! * a[k.val]! + (lagrange (points [1, 2]) 0)[1]! * b[k.val]! := fun a b ha => by
    rw [f, atZero, show (points [1, 2]).take (1 + 1) = points [1, 2] from rfl, List.getElem!_cons_zero, ha]
    refine list_ext! (by rw [blend_length, List.length_ofFn]) fun k hk => ?_
    rw [blend_length] at hk
    rw [blend_get _ _ _ hk, lagrange_length, show (points [1, 2]).length = 2 from rfl, ofFn_get _ (⟨k, hk⟩ : Fin (5 * 256)),
      Finset.sum_range_succ, Finset.sum_range_one, Nat.zero_add]
    rfl
  simp only [List.map_cons, List.map_nil] at zy zr
  rw [form _ _ (ly 1)] at zy
  rw [form _ _ (lr 1)] at zr
  have := h.apart C (a := fun k => (lagrange (points [1, 2]) 0)[0]! * (Y 1)[k.val]! + (lagrange (points [1, 2]) 0)[1]! * (Z 2)[k.val]!)
    (b := fun k => (lagrange (points [1, 2]) 0)[0]! * (Z 1)[k.val]! + (lagrange (points [1, 2]) 0)[1]! * (Y 2)[k.val]!) (by
      rw [← List.ofFn_injective zy, ← List.ofFn_injective zr]
      funext k; simp only [Pi.add_apply]; ring)
  rcases this with e | e
  · refine ⟨1, by simp, ?_⟩
    simp only [List.map_cons, List.map_nil, Function.update_self, Function.update_of_ne (show 2 ≠ 1 by decide)]
    rw [form _ _ (ly 1), e]
  · refine ⟨2, by simp, ?_⟩
    simp only [List.map_cons, List.map_nil, Function.update_self, Function.update_of_ne (show 1 ≠ 2 by decide)]
    rw [form _ _ (lr 1), e]

theorem chosen (lays : ∀ R : Run, R.Fair → R.Lays) (greets : ∀ R : Run, R.Fair → R.Greets)
    (invites : ∀ R : Run, R.Joins → R.Greets → R.Invites) (combines : ∀ R : Run, R.Fair → R.Combines)
    (gathers : ∀ R : Run, R.Deals → R.Gathers) (answers : ∀ R : Run, R.Deals → R.Answers) : Chosen := fun h => by
  obtain ⟨P⟩ := published
  let d := (run P 0).order[0]!
  obtain ⟨list, grp, e, is⟩ := made P d h
  have fair : (run P d).Fair := fair_of is.ok (standard P d) (honest P d)
  have joins : (run P d).Joins := ⟨fair, fun _ _ => rfl, fun _ _ => rfl⟩
  have same : (run P 0).order = (run P d).order := by simp only [Run.order, own, vals, runOf, oracles, group, Group.n]
  have pl := plain P d (congrArg (·[0]!) same) (lays _ fair)
  have deals : (run P d).Deals := ⟨joins, fun _ _ => rfl, fun i hi l hl => by
    have k := (dealing_ok ((invites _ joins (greets _ fair)).draws i hi)).1
    unfold sealAll at k
    split at k
    swap; · cases k
    rw [Run.secret, ← Except.ok.inj k, parties_at _ (rising_mem fair.rising (Run.mem_rest.1 hl).1), sealFor, if_pos hl]
    simp only [runOf, oracles, Option.getD_some, padded_twice (show 32 ≤ 1568 by norm_num)]⟩
  have bud : firstRow.budget.val = 227400 := first_is.2.2.2.2.2.2.2.1
  have f : (run P d).g.f = 1 := (by decide : (4 - 1) / 3 = 1)
  refine ⟨_, _, _, list, grp, _, inputs, e, ⟨h, calls_run _ (oracles_lengths P d), is⟩, standard P d, hashed P d, honest P d,
    rfl, rfl, rfl, rfl, by show (0 + 1) * 2402 ≤ firstRow.budget.val; omega, ⟨deals, fun _ _ => rfl⟩, pl.quiet, pl.pk ▸ P.key,
    pl.misses (combines _ fair), ?_⟩
  have T : (run P d).S.take ((run P d).g.f + 1) = [1, 2] := by rw [f]; rfl
  simp only [T]
  exact either P pl is.ok f ⟨by decide, (by decide : ∀ p ∈ [1, 2], 1 ≤ p ∧ p ≤ 4)⟩ (combines _ fair)
    ((gathers _ deals).share _ (lays _ fair).nonce.1) (answers _ deals).response

end Refine.RangeKeys.Honest
