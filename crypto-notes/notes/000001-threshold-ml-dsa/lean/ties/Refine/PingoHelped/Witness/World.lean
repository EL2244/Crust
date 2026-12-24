import Refine.Pingo.Witness.World
import Refine.PingoHelped.Proof.Draws
import Refine.PingoHelped.Proof.Low.Engine
import Refine.PingoHelped.Proof.Low
/-! # A key on any row, and calls outside that meet their laws -/
noncomputable section
namespace Refine.PingoHelped.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo Refine.Pingo Refine.Pingo.Witness
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)

/-- Floats that leave each value to the program, and the model's matrix. -/
@[reducible] def calls : glaze_helped.Ext := { toPingo := world }
def us (n : ℕ) : Usize := ⟨BitVec.ofNat _ n⟩
theorem us_val {n : ℕ} (h : n < 2 ^ 32) : (us n).val = n := by
  show (BitVec.ofNat _ n).toNat = n
  rw [BitVec.toNat_ofNat]
  refine Nat.mod_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by norm_num) ?_))
  rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e]
def i64 (n : ℕ) : I64 := ⟨BitVec.ofNat 64 n⟩
theorem i64_val {n : ℕ} (h : n < 2 ^ 32) : (i64 n).val = n := by
  show (BitVec.ofNat 64 n).toInt = n
  rw [BitVec.toInt_ofNat', Int.bmod_eq_of_le] <;> omega
def listed (l : List ℕ) : alloc.vec.Vec Usize := .from ((l.take (2 ^ 17)).map us) (fits _ (by simp))
theorem listed_nats {l : List ℕ} (h : l.length ≤ 2 ^ 17) (h' : ∀ x ∈ l, x < 2 ^ 32) : nats (listed l).val = l := by
  rw [listed, alloc.vec.Vec.from_val, List.take_of_length_le h, nats, List.map_map]
  exact (List.map_congr_left fun x hx => us_val (h' x hx)).trans (List.map_id _)
theorem exists_derived {r} (h : r ∈ rows) : ∃ d, OnRow d r := by
  obtain ⟨a, b, c, d, e, f, g, i, j⟩ := (by decide +kernel : ∀ r ∈ rows, r.T < 2 ^ 32 ∧ r.N < 2 ^ 32 ∧ r.f < 2 ^ 32 ∧ r.active < 2 ^ 32 ∧
    r.dev1 < 2 ^ 32 ∧ r.dev2 < 2 ^ 32 ∧ r.B4 < 2 ^ 32 ∧ r.level2 < 2 ^ 32 ∧ r.nE < 2 ^ 32) r h
  obtain ⟨x, -, -, hx⟩ := spec_imp_exists (derive_spec h (x := ⟨us r.T, us r.N, us r.f, us r.active, i64 r.dev1, i64 r.dev2, i64 r.B4, i64 r.level2,
    us r.nE⟩) ⟨us_val a, us_val b, us_val c, us_val d, i64_val e, i64_val f, i64_val g, i64_val i, us_val j⟩)
  exact ⟨x, hx⟩
/-- A family on the row r. The steps read its row and places alone. -/
@[reducible] def familyOn (r : Coin.Row) (π : Places r.T F) : Family :=
  { family with row := r, places := π, deal := family.deal.map fun d => (d.1, d.2.1, fun _ _ => d.2.2 (0 : Fin 5) ∅) }
theorem zeros_bytes (N : Usize) : bytes (zeros N).val = .replicate N.val 0 := by rw [zeros, Array.repeat_val, bytes, List.map_replicate]; rfl

variable {Γ : Family}
/-- A signer on a key that names its active set, with names, pair keys, share and kappa of zero, or with no share. -/
@[reducible] def signer (S : Place Γ ↪ Party Γ) (j : Place Γ) (σ : Sets Γ.row.T Γ.row.f → Bytes) (share : Bool) (count : ℕ) : Signer Γ where
  S := S
  j := j
  kid := .replicate 64 0
  tr := .replicate 64 0
  seed := σ
  pair _ := .replicate 32 0
  part _ := if share then some (0, 0) else none
  blocks := 0
  size := 0
  named := true
  online := true
  free := decide (Γ.row.T < Γ.row.N)
  approvers := count
  link _ := .replicate 32 0
def turn₁ : glaze_helped.key.Turn := ⟨turn₀.share, turn₀.shape⟩
theorem shape_on (r : Coin.Row) : IsShape turn₁.shape r ⟨1024, 0, 0, 0⟩ := by
  have w0 : Relation.whole (0 : Fin 128 → ℤ) = fun _ => 0 := funext fun m => by simp [Relation.whole]
  exact ⟨(shape_is r).holds, ⟨by norm_num [Scale], fun j t => by split <;> simp, by simp⟩, fun g n _ _ t => by simp [pulled, w0, Relation.spin]⟩

/-- On each row, for each order of signers and each place, some key holds such a signer, with the table, the samplers and the shape that
the claims on the code's own calls ask for. -/
theorem exists_key (hw : Words64) (hr : Γ.row ∈ rows) (hc : Counts Γ.places) (S : Place Γ ↪ Party Γ) (j : Place Γ) (share : Bool) (count : ℕ)
    (h0 : count < 2 ^ 32) (kind : glaze_helped.rows.Kind) (hk : kind ≠ .Ramp) (lists p fr) : ∃ (key : glaze_helped.key.Key) (σ : _),
    IsKey key (signer S j σ share count) ∧ Steered key.group.val key₀ ∧ Drawing key Γ.row rows₀ (fun _ => ⟨1024, 0, 0, 0⟩) ∧
    key.group.val.public = public₀ p (zeros _) ∧ key.group.val.fraction = fr ∧ key.group.val.plan.row.kind = kind ∧
    key.group.val.plan.lists = lists ∧ key.turns.val = [if share then some turn₁ else none] := by
  obtain ⟨d, hd⟩ := exists_derived hr
  have b := (bounds_of hr).T; have a := (bounds_of hr).sizes.active; have cr := (bounds_of hr).sizes.corrupt
  have lt (q : Place Γ) : (S q).val < 2 ^ 32 := by have := (S q).2; omega
  have ho : nats (listed (List.ofFn (S · |>.val))).val = List.ofFn (S · |>.val) := listed_nats (by simp; omega) fun x hx => by
    obtain ⟨q, rfl⟩ := (List.mem_ofFn' _ _).1 hx; exact lt q
  have few : (Γ.row.T - 1).choose Γ.row.f ≤ 2 ^ 17 := (by decide +kernel : ∀ r ∈ rows, (r.T - 1).choose r.f ≤ 2 ^ 17) _ hr
  obtain ⟨o, -, h1, h2⟩ := spec_imp_exists (Sd.new_spec hw hc S (alloc.vec.Vec.deref (listed (List.ofFn (S · |>.val)))) (us Γ.row.f) (us j)
    (same ((Γ.row.T - 1).choose Γ.row.f) (zeros _)) (by omega) (by rw [deref_val]; exact ho) (us_val (by omega)))
  have ej : (us j).val = j := us_val (by have := j.2; omega)
  obtain ⟨s, rfl⟩ := Option.isSome_iff_exists.1 (h1 (sizes_of_row hr) (by rw [ej]; exact j.2) (by
    show (same _ _).val.length = _
    rw [same_val _ few, List.length_replicate]))
  obtain ⟨-, hm, -, j', σ, hs⟩ := h2 s rfl
  obtain rfl : j' = j := Fin.ext (by rw [← hs.2.2.1, hm, ej])
  obtain ⟨x, hx⟩ := (nonces hw d _ hd).1
  have d2 := (by decide +kernel : ∀ r ∈ rows, 0 < r.dev2 ∧ r.dev2 ≤ 50000) _ hr
  obtain ⟨T, hT, -⟩ := spec_imp_exists (steers hw _ _ _ Γ.row.dev2 hd.1.dev2 d2.1 d2.2 (public_is p (zeros _)))
  let K := signer S j' σ share count
  let g : glaze_helped.key.Group := ⟨⟨⟨d.row, kind, false, .repeat _ 0#u64, .repeat _ ⟨0#usize, .repeat _ 0#u64, .repeat _ 0#i64⟩, 10#u32, false⟩,
    us count, false, lists, 0#usize, 0#u8⟩, d, zeros _, public₀ p (zeros _), fr, T, zeros _, zeros _, zeros _,
    { d with row := { d.row with t := d.row.active } }, x, ⟨none, .new _⟩⟩
  have et : (same 1 (if share then some turn₁ else none)).val = [if share then some turn₁ else none] := same_val _ (by norm_num)
  refine ⟨⟨⟨g⟩, listed K.signers, listed K.active, listed (List.ofFn K.party), us j', s, same Γ.row.T (zeros _), same Γ.row.N (zeros _),
    same 1 (if share then some turn₁ else none)⟩, σ, ⟨⟨⟨hd, rfl, hc⟩, ⟨by simp [g, hk], by simp [g], by simp [g], us_val h0⟩, rfl,
      zeros_bytes _, zeros_bytes _⟩, ⟨listed_nats ?_ fun y hy => ?_, listed_nats ?_ fun y hy => ?_, ho, ej⟩, hs, ⟨?_, ?_⟩, ?_, fun n hn => ?_⟩,
    ⟨public_is _ _, hT⟩, fun n t ht => ?_, rfl, rfl, rfl, rfl, et⟩
  · exact (List.length_filter_le ..).trans (by rw [List.length_range]; omega)
  · have := List.mem_range.1 (List.mem_of_mem_filter hy); omega
  · exact (List.length_take_le ..).trans (by omega)
  · obtain ⟨q, rfl⟩ := (List.mem_ofFn' _ _).1 (List.mem_of_mem_take hy); exact lt q
  · rw [same_val _ (by omega), List.map_replicate, zeros_bytes]; exact (List.ofFn_const _ _).symm
  · rw [same_val _ (by omega), List.map_replicate, zeros_bytes]; exact (List.ofFn_const _ _).symm
  · show (same _ _).val.length = _
    rw [et]; rfl
  · obtain rfl : n = 0 := Nat.lt_one_iff.1 hn
    rw [et]
    cases share
    · trivial
    have e : turn₁.share.val = .replicate 5 (.repeat _ 0#u32) := same_val _ (by norm_num)
    refine ⟨by rw [alloc.vec.Vec.length, e]; rfl, ?_, funext fun x => ?_, ?_, by simp⟩
    · refine ⟨by rw [e, List.length_replicate], fun i hi k hk => ?_⟩
      rw [e, rep_get _ hi, Array.repeat_val, rep_get (n := (256#usize).val) _ hk]; decide
    · have := x.2
      rw [flat, e, rep_get _ (by omega), Array.repeat_val, rep_get (n := (256#usize).val) (i := x.val % 256) _ (Nat.mod_lt x.val (by decide : 0 < 256))]; rfl
    · have : Relation.whole (0 : Fin 128 → ℤ) = fun _ => 0 := funext fun m => by simp [Relation.whole]
      rw [this, IntsAre, turn₁, turn₀, Array.repeat_val, ints, List.map_replicate, List.ofFn_const]; rfl
  · have := List.mem_of_getElem? ht
    rw [et, List.mem_singleton] at this
    obtain rfl : t = turn₁ := by cases share <;> simp_all
    exact ⟨⟨hx, rfl, matrix_is⟩, shape_on _⟩

/-- A key with no share meets the premises on calls outside with the code's own engine, rotation, steering and draws. -/
theorem meets_idle (hw : Words64) {key : glaze_helped.key.Key} {K : Signer Γ} (h : IsKey key K) {k} (hs : Steered key.group.val k)
    (idle : key.turns.val = [none]) : ∃ O live, @Meets calls key O live := by
  let _ := calls
  obtain ⟨start, step, verdict, live, h1, -⟩ := Eng.ownEngine hw Γ _ _ _ h.parts
  obtain ⟨twist, void, matrix, steer, toW, h2, h3, -⟩ := ownRest proposes matrices hw key Γ.row k h.group.row.1 hs
  let O : Outside := ⟨start, step, verdict, fun _ _ => none, twist, void, matrix, fun _ _ _ _ => none, fun _ _ _ _ => none, steer⟩
  have ha := h2 O live (h1 O)
  refine ⟨own O Γ.row (fun w => Scores.vectors (toW w).2) (fun _ => ⟨1024, 0, 0, 0⟩) (Fips204.toMat rows₀), live,
    ⟨⟨ha.start, ha.verdict, ha.step⟩, ha.twist, ha.steer⟩, Jn.own_fix hw,
    Jn.own_latent hw fun tr b k p w m => ⟨(h3 tr b k p w m).1, (h3 tr b k p w m).2.1⟩, fun d f i n t l g _ hn => ?_⟩
  have := List.mem_of_getElem? hn
  simp [idle] at this

/-- The second row: five holders on a pair and a triangle, with three active signers. -/
def triangle : Family := familyOn rows[1] family.places
theorem triangle_row : triangle.row ∈ rows := List.getElem_mem _
/-- The pair {0, 3} and the triangle {1, 2, 4}, under which the signers 0, 1 and 2 can be active. -/
def sides : alloc.vec.Vec U64 := .from [9#u64, 22#u64] (fits _ (by simp))

def public₁ : glaze.fips.Public := ⟨params.FORMAT, zeros _, matrix₀, .new _, .new _, .new _, zeros _⟩

/-- The premises on a key with a share hold together, and with them those on the calls outside if each queue of the rounding ends within 2^56 turns on all seeds. -/
theorem shared (hw : Words64) : ∃ (_ : glaze_helped.Ext) (Γ : Family) (key : glaze_helped.key.Key) (K : Signer Γ) (k A S : _), Proposes ∧ Matrices ∧
    IsKey key K ∧ K.named ∧ K.Active 0 K.j ∧ (K.part 0).isSome ∧ Steered key.group.val k ∧ Drawing key Γ.row A S ∧
    (Prompt → ∃ O live, Meets key O live) := by
  obtain ⟨key, σ, h, s, d, -⟩ := exists_key (Γ := triangle) hw triangle_row (fun _ => rfl) (.refl (Fin 5)) (2 : Fin 5) true 3 (by norm_num)
    .Triangle nofun sides public₁ (.new _)
  exact ⟨calls, triangle, key, _, _, _, _, proposes, matrices, h, rfl, ⟨(2 : Fin 3), rfl⟩, rfl, s, d,
    fun hq => @own_calls Eng.ownEngine calls _ proposes matrices hq hw _ key _ _ _ _ h s d⟩

end Refine.PingoHelped.Witness
