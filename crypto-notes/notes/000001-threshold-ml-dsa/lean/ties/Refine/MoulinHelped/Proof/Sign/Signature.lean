import Refine.MoulinHelped.Core.Proof.Fips.Sign
import Refine.MoulinHelped.Proof.Sign.Lists
open Common Refine.Moulin MoulinHelped
/-! # The signatures that the coordinator forms -/
noncomputable section
namespace Refine.Helped.Sign
open Rust hiding le span_loop slice_eq array_eq
open Classical Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority
open Moulin.Engine (nth)
open Shared.Gauss (Chal conj)
set_option linter.unusedSectionVars false
variable [X : moulin_majority.Ext] {G : Setup}

variable {role : Role} {keep : OutputShares} {pub : ℕ → ℕ → Fq} {img : ℕ → Vec 6 Fq} {b : sign.Batch} {H : Here G} {p : ReadyBatch} {l : List ℕ}
open Finset in
/-- The signature of one accepted attempt from the opened response z, if it verifies with at most 55 hints. -/
def sigOf (Hs : Bytes → Out) (p : ReadyBatch) (mu : Bytes) (P : Digits) (y : Pick) (z : ℕ → Fq) : Option Bytes :=
  let pk : PK := ⟨p.key.rho, p.A, high p.key.t⟩
  let s := Fips.hintedSig Hs pk y.ct (fun k => z k + Chain.shiftOf y.k k) (bucket (moved p.A P y.k))
  if #{i | s.h i} ≤ 55 ∧ Fips.Accepts Hs pk mu s then some (sigEncode s) else none
theorem signature_spec (hb : Loaded role b H keep p) (mu : Array U8 64#usize) {pk : pick.Pick} {P y} (hp : Steer.PickIs p.A P pk y)
    {τ u a} (ha : AttemptIs role keep u τ (img τ) a) {opened : Slice U32} {ov : ℕ → Fq} (ho : Tab opened.val 1280 ov) :
    sign.signature b mu pk a opened ⦃ r => r.map (bytes ·.val) = sigOf X.toExt.H p (bytes mu.val) P y fun k => ov k + u k ⦄ := by
  let sv : ℕ → Fq := fun k => ov k + u k + ((Fips.wide (Steer.shiftInt y.k) k : ℤ) : Fq)
  have hu : Tab a.public.val 1280 u := holdsQ_tab.1 ha.shared
  have hw1 := below_tab.1 hp.2.1
  unfold sign.signature sign.signature_loop0 sign.signature_loop1
  refine spec_bind (Steer.shift_spec pk y.k hp.1) fun sh hsh => ?_
  have gs := (Steer.map_ofFn _ _ _).1 hsh
  simp only [Steer.LEN_L_eq, Steer.LEN_K_eq, bind_tc_ok]
  refine spec_bind (Rust.range_loop _ 1280 (fun i (z : alloc.vec.Vec I64) => z.val.length = i ∧ ∀ k (h : k < z.val.length), z.val[k].val = (sv k).valMinAbs)
    (fun z => z.val.length = 1280 ∧ ∀ k (h : k < z.val.length), z.val[k].val = (sv k).valMinAbs) _ _ rfl (by simp) ⟨rfl, by simp⟩ ?_ ?_) fun z hz => ?_
  · rintro i it it' z hi e ⟨lz, hz⟩
    simp only [sign.signature_loop0.body, e, bind_tc_ok]
    refine spec_bind (ho.at i hi) fun f ef => spec_bind (hu.vec i hi) fun f1 e1 => spec_bind (add_q ef e1) fun f2 e2 => ?_
    have ls := gs.1
    step as ⟨d, ed⟩
    replace ed : d.val = Fips.wide (Steer.shiftInt y.k) i.val := by
      rw [Fips.wide_lt _ hi, ← gs.2 ⟨i, hi⟩, ed]; simp [*]
    refine spec_bind (fq_from_i64_spec d) fun f3 e3 => ?_
    refine spec_bind (add_q e2 (show f3.val = ((d.val : ℤ) : Fq).val by rw [← e3.2, fqOf, ZMod.val_cast_of_lt e3.1])) fun x ex => ?_
    rw [ed] at ex
    change x.val = (sv i.val).val at ex
    have lt : x.val < 8380417 := ex ▸ (sv i.val).val_lt
    have eQ : field.Q.val = 8380417 := by unfold field.Q; rfl
    have c1 : (UScalar.hcast .I64 x).val = x.val := by
      simpa only [Std.lift, spec_ok] using UScalar.hcast_inBounds_spec .I64 x (by scalar_tac)
    have c2 : (UScalar.hcast .I64 field.Q).val = 8380417 := by unfold field.Q; rfl
    simp only [field.Fq.value, Std.lift, bind_tc_ok]
    step as ⟨h2, eh⟩
    have push (j : I64) (ej : j.val = (sv i.val).valMinAbs) (z' : alloc.vec.Vec I64) (ez : z'.val = z.val ++ [j]) :
        z'.val.length = i.val + 1 ∧ ∀ k (h : k < z'.val.length), z'.val[k].val = (sv k).valMinAbs := by
      refine ⟨by simp [ez, lz], fun k hk => ?_⟩
      simp only [ez, List.getElem_append]; split
      · exact hz k _
      · obtain rfl : k = i.val := by simp [ez] at hk; omega
        simpa using ej
    have mv := ZMod.valMinAbs_def_pos (sv i.val)
    rw [← ex, show q / 2 = 4190208 from rfl, show ((q : ℕ) : ℤ) = 8380417 from rfl] at mv
    split <;> rename_i c
    · step as ⟨j, ej⟩
      step as ⟨z', ez⟩
      exact ⟨z', rfl, push j (by rw [mv, if_neg (by scalar_tac), ej, c1, c2]) z' ez⟩
    · step as ⟨j, ej⟩
      step as ⟨z', ez⟩
      exact ⟨z', rfl, push j (by rw [mv, if_pos (by scalar_tac), ej, c1]; simp) z' ez⟩
  · intro it z e hz
    simp only [sign.signature_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨z, rfl, hz⟩
  refine spec_bind (Rust.range_loop _ 1536 (fun i (w : alloc.vec.Vec I64) => w.val.length = i ∧
      ∀ k (h : k < w.val.length), w.val[k].val = ((nth (bucket (moved p.A P y.k)) k).val : ℕ))
    (fun (x : pick.Pick × alloc.vec.Vec I64) => x.1 = pk ∧ x.2.val.length = 1536 ∧ ∀ k (h : k < x.2.val.length), x.2.val[k].val = ((nth (bucket (moved p.A P y.k)) k).val : ℕ))
    _ _ rfl (by simp) ⟨rfl, by simp⟩ ?_ ?_) ?_
  · rintro i it it' w hi e ⟨lw, hw⟩
    simp only [sign.signature_loop1.body, e, bind_tc_ok]
    refine spec_bind (hw1.vec i hi) fun x ex => ?_
    have c1 : (UScalar.hcast .I64 x).val = x.val := by
      simpa only [Std.lift, spec_ok] using UScalar.hcast_inBounds_spec .I64 x (by scalar_tac)
    simp only [Std.lift, bind_tc_ok]
    step as ⟨w', ew⟩
    refine ⟨w', rfl, by simp [ew, lw], fun k hk => ?_⟩
    simp only [ew, List.getElem_append]; split
    · exact hw k _
    · obtain rfl : k = i.val := by simp [ew] at hk; omega
      simp [c1, ex]
  · intro it w e hw
    simp only [sign.signature_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, hw⟩
  rintro ⟨_, w⟩ ⟨rfl, lw, hw⟩
  dsimp only at lw hw
  let x : Vec 5 ℤ := fun k => (sv k).valMinAbs
  have hx : ∀ i, |x i| ≤ 4190208 := fun i => by
    have h := ZMod.natAbs_valMinAbs_le (sv i)
    rw [show (q : ℕ) / 2 = 4190208 from rfl] at h
    rw [Int.abs_eq_natAbs]; exact_mod_cast h
  refine spec_mono (Fips.signature_spec hb.key mu _ (x := x) (v := bucket (moved p.A P y.k))
    (by rw [Gate.deref_val]; exact Fips.ints_eq hz.1 fun i h => by rw [hz.2 i h, Fips.wide_lt _ (by omega)]) hx
    (by rw [Gate.deref_val]; exact Fips.ints_eq lw fun i h => by rw [hw i h, Fips.wide_lt _ (by omega), nth, dif_pos (by omega)])) fun r hr => ?_
  have hm : modq x = fun k : Fin (5 * 256) => ov k + u k + Chain.shiftOf y.k k := funext fun k => by
    simp only [modq, x, sv]
    rw [ZMod.coe_valMinAbs, Fips.wide_lt _ k.isLt, ← congrFun (Steer.modq_shiftInt y.k) k]
    rfl
  simp only [hp.2.2.1, hm] at hr
  refine hr.trans ?_
  unfold sigOf
  exact if_congr (and_congr (by with_reducible rfl) Iff.rfl) rfl rfl
attribute [local irreducible] sigOf
/-- The signatures of the accepted attempts l, from the opened responses. -/
theorem signatures_spec (hb : Loaded role b H keep p) {s : sign.Signing} {wt pick} (hl : LiveIs role keep pub img s.live.val l)
    (hp : PicksAre p.A wt pick s.picks.val l) (h32 : l.length ≤ 32) {opened : Slice U32} {ov : ℕ → Fq} (ho : Tab opened.val (1280 * l.length) ov) :
    sign.Signing.signatures s b opened ⦃ r => r.val.map (bytes ·.val) = l.zipIdx.filterMap fun (τ, i) =>
      (wt τ).bind fun P => (pick τ).bind fun y => sigOf X.toExt.H p (bytes s.mu.val) P y fun k => ov (1280 * i + k) + pub τ k ⦄ := by
  have lo := ho.1
  generalize hF : (fun ((τ, i) : ℕ × ℕ) => (wt τ).bind fun P => (pick τ).bind fun y =>
    sigOf X.toExt.H p (bytes s.mu.val) P y fun k => ov (1280 * i + k) + pub τ k) = F
  have at' (τ i P y) (eP : wt τ = some P) (ey : pick τ = some y) :
      F (τ, i) = sigOf X.toExt.H p (bytes s.mu.val) P y fun k => ov (1280 * i + k) + pub τ k := by
    rw [← hF]; dsimp only; rw [eP, ey, Option.bind_some, Option.bind_some]
  clear hF
  unfold sign.Signing.signatures sign.Signing.signatures_loop
  refine Rust.range_loop _ l.length (fun j (r : alloc.vec.Vec (alloc.vec.Vec U8)) => r.val.length ≤ j ∧ r.val.map (bytes ·.val) =
      (l.zipIdx.take j).filterMap F) _ _ _
    (by simpa using hl.length_eq) (by simp) ⟨by simp, by simp⟩ ?_ ?_
  · rintro i it it' r hi e ⟨lr, hr⟩
    obtain ⟨h', a, ea, ha⟩ := rel_get hl hi
    obtain ⟨h'', x, y, P, ex, eP, ey, hx, -⟩ := rel_get hp hi
    simp only [sign.Signing.signatures_loop.body, e, bind_tc_ok]
    step as ⟨o, eo⟩
    step as ⟨o', eo'⟩
    rw [show o = some a by rw [eo, ← ea], show o' = some x by rw [eo', ← ex]]
    simp only [Steer.LEN_L_eq, bind_tc_ok]
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i5, e5⟩
    step as ⟨z, ez⟩
    have hz : Tab z.val 1280 fun k => ov (1280 * i.val + k) := by
      have := ho.slice (a := i2.val) (b := i5.val) (by rw [e5, e3]; nlinarith)
      rw [show i5.val - i2.val = 1280 by omega, e2] at this
      rw [ez, e2]; exact this
    refine spec_bind (signature_spec hb s.mu hx ha hz) fun o3 h3 => ?_
    rw [List.take_succ_eq_append_getElem (by simpa using hi), List.filterMap_append, List.getElem_zipIdx, List.filterMap_cons,
      Nat.zero_add, at' _ _ _ _ eP ey, ← h3]
    clear h3
    cases o3 with
    | none => exact (spec_ok _).2 ⟨r, rfl, by omega, by simpa using hr⟩
    | some sg =>
      step as ⟨r', er⟩
      exact ⟨r', rfl, by simp [er]; omega, by rw [er, List.map_append, hr]; rfl⟩
  · rintro it r e ⟨-, hr⟩
    simp only [sign.Signing.signatures_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at hr
    exact (spec_ok _).2 ⟨r, rfl, hr⟩
end Refine.Helped.Sign
