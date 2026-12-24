import Refine.RangeKeys.Proof.Drawn.Hashes
import Refine.RangeKeys.Proof.Honest.Plan
import Refine.RangeKeys.Proof.Quiet
import Refine.Nilas.Witness.Signs
/-! # The setting of the run on the real hashes -/
noncomputable section
namespace Refine.RangeKeys.Drawn
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Bridge Code Witness Honest Classical
open Refine.Nilas (label first encodeList)
open Refine.Nilas.Witness (vecOf vecOf_bytes firstRow)
open Fips204.Keccak (cshake256)

def filled (n : ℕ) (x : Bytes) : Bytes := List.ofFn (fix n x)
theorem filled_length (n : ℕ) (x : Bytes) : (filled n x).length = n := List.length_ofFn
theorem filled_twice {m n : ℕ} (h : m ≤ n) (x : Bytes) : filled m (filled n x) = filled m x :=
  congrArg List.ofFn (funext fun j => by
    rw [fix, filled, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; omega), List.getElem_ofFn]; rfl)
def oracles : Oracles where
  g := cshake256
  gq l x := Refine.Nilas.padOfStream (cshake256 l x)
  h := Fips204.real.out
  mat ρ := ((Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used (List.ofFn ρ)).map Fips204.toMat).getD 0
  keygen _ _ := some (zeros 2592, [0])
  sign _ _ _ _ := some (zeros 4627)
  verify _ _ _ σ := decide (σ.length = 4627)
  domain := 0
  values l x head k := candidate (cshake256 l x) head (Nat.nth (candidate (cshake256 l x) head · < q) k)
  kemKey _ := zeros 1568
  kemValid _ := true
  encaps _ r := some (filled 1568 r, filled 32 r)
  decaps _ := filled 32
theorem verify_ok {s k m σ} (h : σ.length = 4627) : oracles.verify s k m σ = true := decide_eq_true h
theorem signed {s k m r} {σ : Bytes} (h : σ ∈ oracles.sign s k m r) : σ.length = 4627 := Option.some.inj h ▸ Witness.zeros_len _
theorem oracles_lengths : Lengths oracles := by
  refine ⟨fun _ => Witness.zeros_len _, fun _ _ y h => ?_, fun _ _ => by simp only [oracles, filled_length], fun _ _ k h => ?_, fun _ k h => ?_,
    fun _ _ _ _ σ h => (signed h).le, fun _ _ _ _ σ h => signed h, fun _ _ _ _ h => (of_decide_eq_true h).le⟩ <;>
    rw [← Option.some.inj h] <;> simp [filled_length, Witness.zeros_len]
def committee : Nilas.Committee Bytes := ⟨2, 4, 2000, List.ofFn keyAt⟩
def group : Group := ⟨87, committee, listHash, firstRow, (fix 32 rho, oracles.mat (fix 32 rho))⟩
def inputs : Inputs where
  S := [1, 2, 3]
  id l := ⟨.MlDsa87, vecOf (.replicate 2592 (Fin.ofNat 256 l)), vecOf []⟩
  lasting l := arr 32#usize fun _ => Fin.ofNat 256 l
  seed l k := arr 64#usize fun _ => Fin.ofNat 256 (16 * l + k)
  rnd l k := arr 32#usize fun _ => Fin.ofNat 256 (16 * l + k)
  sh := ⟨1#usize, 0#usize, 0#usize⟩
  τ := ⟨1000#u64, 2000#u64, alloc.vec.Vec.new U8⟩
  salt := arr 32#usize 0
  v := 0#usize
  ctx := Refine.Nilas.Signs.none8
  M := Refine.Nilas.Signs.none8
  later _ x := x
theorem rho_length : rho.length = 32 := by simp [rho, Fips204.Witness.hex, Fips204.integerToBytes]
theorem list_in : encodeList 87 committee = listIn := by
  simp only [encodeList, committee, nilas_le, listIn, List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]
  rfl

theorem made (h : Wide) : ∃ list grp, @shape.Group.new (calls oracles) (arr 32#usize 0) list = ok (.Ok grp) ∧ GroupIs grp group := by
  obtain ⟨wf, lo⟩ := listOf_encode (set := 87) (.inr rfl) rfl (t := 2) (n := 4) (last := 2000) (by omega) (by norm_num)
    keyAt fun _ => List.length_replicate
  have e : bytes (vecOf (encodeList 87 committee)).deref.val = encodeList 87 ⟨2, 4, 2000, List.ofFn keyAt⟩ := by
    have w : 2 ^ 62 ≤ Usize.max := h
    have fl := flatten_length keyAt (m := 2592) fun _ => List.length_replicate
    rw [deref_val]
    refine vecOf_bytes ?_
    simp only [encodeList, committee, nilas_le, List.length_append, le_length, fl]; omega
  obtain ⟨r, hr, hs⟩ := spec_imp_exists ((groups oracles).1 (X := calls oracles) (arr 32#usize 0)
    (vecOf (encodeList 87 committee)).deref h (calls_run _ oracles_lengths))
  have nd : (List.ofFn keyAt).Nodup := List.nodup_ofFn.2 fun i j e => by
    have := congrArg Fin.val ((List.replicate_inj.1 e).2.resolve_left (by norm_num))
    have hi := i.isLt; have hj := j.isLt
    simp only [Fin.val_ofNat] at this
    exact Fin.ext (by omega)
  simp only [e, lo, wf, nd, not_true_eq_false, if_false] at hs
  obtain ⟨grp, rfl, row, -, is⟩ := (if_neg (by norm_num)).mp hs
  have ρ : short oracles "range-keys/rho" (bytes (arr 32#usize 0).val) = rho := by
    rw [show bytes (arr 32#usize 0).val = zeros 32 from (bytes_arr 32#usize _).trans (List.ofFn_const ..)]
    exact gives_spec rho_check
  have lh : dig oracles "range-keys/list" (encodeList 87 ⟨2, 4, 2000, List.ofFn keyAt⟩) = listHash :=
    (congrArg _ list_in).trans (gives_spec list_check)
  obtain ⟨w, e', hw⟩ := spec_imp_exists (Refine.Nilas.params_row_spec grp.list.t)
  rw [show grp.list.t.val = 2 from is.t] at hw
  have fr : grp.row = firstRow := (by simpa using row.symm.trans e' : grp.row = w).trans (Option.some.inj (hw.symm.trans first_row))
  rw [ρ, fr, lh] at is
  exact ⟨_, grp, hr, is⟩
theorem standard {B} (hB : B ∈ Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used rho) : Standard oracles group ∧
    group.a.2 = Fips204.toMat B := by
  have e : List.ofFn (fix 32 rho) = rho := ofFn_fix 32 _ rho_length
  have m : group.a.2 = Fips204.toMat B := by
    show ((Fips204.expandA Fips204.ml65 _ _ (List.ofFn (fix 32 rho))).map Fips204.toMat).getD 0 = _
    rw [e, show Fips204.expandA Fips204.ml65 _ _ rho = some B from hB]; rfl
  exact ⟨⟨fun _ _ => rfl, oracles_lengths, ⟨B, by show B ∈ Fips204.expandA Fips204.ml65 _ _ (List.ofFn (fix 32 rho)); rwa [e], m⟩,
    fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ _ h => verify_ok (signed h), fun _ _ => rfl⟩, m⟩
theorem hashed : Hashed [] oracles := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
theorem honest : Honest oracles group inputs := by
  have big := usize_big
  have cap : firstRow.cap.val = 4640 := first_is.2.2.2.2.2.2.2.2.1
  have nil : Refine.Nilas.Signs.none8.val = [] := Slice.from_val ..
  refine ⟨⟨by decide, (by decide : ∀ p ∈ [1, 2, 3], 1 ≤ p ∧ p ≤ 4)⟩, (by decide : 4 - (4 - 1) / 3 ≤ [1, 2, 3].length),
    ⟨le_rfl, by show 1 ≤ firstRow.cap.val; omega, by decide, by decide⟩,
    ⟨by decide, (le_rfl : 2000 ≤ 2000), Nat.zero_le _⟩, fun l hl => ⟨rfl, ?_, fun m r σ h => ?_⟩,
    (by decide : 0 < min 1 ([1, 2, 3].length * ((1 * ((4 - 1) / 3 + 1) + 4 - 1) / 4) / ((4 - 1) / 3 + 1))),
    (congrArg List.length nil).trans_le (Nat.zero_le _), (congrArg List.length nil).trans_lt (by norm_num)⟩
  · refine (vecOf_bytes (by rw [List.length_replicate]; omega)).trans ?_
    have hl : l ∈ [1, 2, 3] := hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    exacts [(ofFn_get keyAt 0).symm, (ofFn_get keyAt 1).symm, (ofFn_get keyAt 2).symm]
  · exact ⟨signed h, verify_ok (signed h)⟩

/-! ## The values of the run -/
abbrev run : Run := runOf oracles group inputs
theorem parties_eq : run.g.parties = [1, 2, 3, 4] := rfl
theorem life_eq (l : ℕ) : run.life l = life := gives_spec life_check
theorem sid_eq : run.sid = sid := by
  have ll : life.length = 64 := by simp [life, Fips204.Witness.hex, Fips204.integerToBytes]
  have lv : run.lives = life ++ life ++ life ++ zeros 64 := by
    have f : run.all run.life = [life, life, life, []] := by
      simp only [Honest.fill, parties_eq, List.map_cons, List.map_nil, life_eq]; rfl
    rw [Run.lives, f, Spec.lives, show run.g.n = 4 from rfl]
    simp [List.range_succ, ll]
  have e : run.g.mark ++ run.g.rule ++ run.sh.bytes ++ run.lives ++ run.τ.bytes = sessionIn := by
    rw [lv, show run.g.rule = ruleIn by decide +kernel, Group.mark, show List.ofFn run.g.a.1 = rho from ofFn_fix 32 _ rho_length, Nilas.Terms.bytes, nilas_le, nilas_le, nilas_le]
    rfl
  rw [Run.sid, sessionId, e]
  exact gives_spec sid_check
theorem keys_eq (l : ℕ) : run.keys l = [1, 2, 3, 4].flatMap fun i => if i = l then zeros 64 else ekHash :=
  List.flatMap_congr fun i _ => by split; exacts [rfl, gives_spec ek_check]
theorem invite_eq {i j k : ℕ} (h : run.rest i = [j, k]) : run.invite i = [1, 1, 1, 0] ++ (part j ++ part k) := by
  rw [Run.invite, h, List.flatMap_cons, List.flatMap_singleton, keys_eq, keys_eq]; rfl
theorem const_arr (n : Usize) (c : Fin 256) : bytes (arr n fun _ => c).val = .replicate n.val c := (bytes_arr n _).trans (List.ofFn_const ..)
theorem seed_eq {i j k : ℕ} (h : run.rest i = [j, k]) (c : seeds i j k = true) {a : ℕ} (ha : a < 2) :
    seedBytes (cut (run.fresh i) (17 * a) 17) = seedOf i a := by
  have x : run.seed i 3 ++ (run.joined i).rest (run.lasting i) (run.invite i) = dealerIn i j k := by
    rw [Joined.rest, invite_eq h, show (run.joined i).sid = sid from sid_eq, show run.seed i 3 = _ from const_arr 64#usize _,
      show run.lasting i = _ from const_arr 32#usize _]
    rfl
  rw [seeds, Fips204.Twin.now_eq, Bool.and_eq_true] at c
  have v := @value_eq "range-keys/dealer" (by decide) (dealerIn i j k) 2 128 34 (by norm_num) c.1
  rw [← of_decide_eq_true ((Fips204.Twin.allN_iff _).1 c.2 a ha), Run.fresh, x, show 32 * run.g.n = 128 from rfl,
    show 17 * run.sh.lots run.g + 8 = 42 from rfl]
  have : cut (vals run.O "range-keys/dealer" (dealerIn i j k) 128 42) (17 * a) 17 =
      (List.range 17).map fun b => run.O.values (label "range-keys/dealer") (dealerIn i j k) 128 (17 * a + b) :=
    list_ext! (by rw [cut_length, vals, List.length_map, List.length_map, List.length_range, List.length_range]; omega) fun b hb => by
      have hb : b < 17 := by rw [cut_length] at hb; omega
      rw [cut_get _ _ _ _ hb, vals, range_map_get _ (by omega), range_map_get _ hb]
  rw [this, seedBytes, List.flatMap_map]
  exact List.flatMap_congr fun b hb => congrArg (le 3) (v (by have := List.mem_range.1 hb; omega))
theorem order_eq : run.order = [2, 3, 1] := by
  have c := order_check
  rw [Fips204.Twin.now_eq, Bool.and_eq_true] at c
  have v := @value_eq "range-keys/coordinator" (by decide) (.replicate 64 6) 1 0 15 (by norm_num) c.1
  have s : run.seed 0 6 = .replicate 64 6 := const_arr 64#usize _
  have w : ∀ j < 3, (own run.O (run.seed 0 6) 16)[12 + j]!.val =
      cand (blocks "range-keys/coordinator" (.replicate 64 6) 1) 0 (12 + j) := fun j hj => by
    rw [s, own, vals, range_map_get _ (by omega)]; exact v (by omega)
  rw [← of_decide_eq_true c.2]
  show shuffled [1, 2, 3] (fun j => (own run.O (run.seed 0 6) 16)[12 + j]!.val) 3 = _
  simp only [shuffled, w 0 (by omega), w 1 (by omega), w 2 (by omega)]

end Refine.RangeKeys.Drawn
