import Refine.Freshet.Witness.Honest.Ran
import Common.Tools.RingRot
/-! # The holdings are those that the game deals -/
noncomputable section
namespace Refine.Freshet.Prepare.Honest
open Common Rust Spec Classical _root_.Freshet View
open _root_.Freshet.Witness.HonestRun (shareOf_add shareOf_scale)
variable [Lock] {O : Oracles} {g : Group} {u : Inputs} {R : Run}

namespace Model
section
variable {Y : Code.Setting}
/-- The values φ at the parties are the model's shares of z. -/
def Shared (Y : Code.Setting) (z : Vec 5 ℤ) (φ : ℕ → Code.Share Y) : Prop :=
  ∀ i : Code.Party Y, Views.shareOf (St := Y.St) (modq z) (fun c => φ (c.1.val + 1)) i = φ (i.val + 1)
theorem Shared.sum {ι : Type} (L : List ι) {z : ι → Vec 5 ℤ} {φ : ι → ℕ → Code.Share Y} (h : ∀ a ∈ L, Shared Y (z a) (φ a)) :
    Shared Y (L.map z).sum fun l => (L.map (φ · l)).sum := fun i => by
  induction L with
  | nil => funext k; simp [Views.shareOf, Views.slotVal, modq]
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Common.modq_add, shareOf_add, h a (List.mem_cons_self ..), ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
theorem Shared.rot {z : Vec 5 ℤ} {φ : ℕ → Code.Share Y} (h : Shared Y z φ) (r : ZMod 512) : Shared Y (rot r z) fun l => rot r (φ l) :=
  fun i => by beta_reduce; rw [modq_rot, ← h i]; exact shareOf_scale ..
theorem entry_bind {T : Table} {β : Type} (en : T.entries = 79 + Y.note.length + 1952 * Y.count + Y.s.t) (pos : 0 < Y.S.cap)
    (f : ℕ → Option β) {p : ℕ} (hp : p < Y.views) :
    ((Views.entAt (St := Y.St) (Y.entries T.bytes (p / Y.S.cap)) p).bind fun e => f e.1) =
      if (T.entry p).nonce = noNonce then none else f ((T.entry p).nonce % Y.S.cap) := by
  have e : p / Y.S.cap * Y.S.cap + p % Y.S.cap = p := Nat.div_add_mod' ..
  have k : entryAt T.bytes (79 + Y.note.length + 1952 * Y.count + Y.s.t) (p / Y.S.cap * Y.S.cap + p % Y.S.cap) = T.entry p := by
    rw [e, Table.entry, en]
  rw [Views.entAt, dif_pos (Nat.mod_lt _ pos), Code.Setting.entries]
  split
  · next c => exact (congrArg (fun x : Entry => f (x.nonce % Y.S.cap)) k).trans (if_neg (k ▸ c.2)).symm
  · next c => exact (if_pos (by_contra fun d => c ⟨e.trans_lt hp, k ▸ d⟩)).symm
end

variable (R) (C : Finset (Fin R.g.s.n)) (Z : ShortLived.Signer) (frame : Fin 61 → Fin 256) (K : Code.Keys)
abbrev setting : Code.Setting := ⟨R.g.s, C, Z, R.sh.note, R.sh.first, R.sh.views, frame, fun i => fix 32 (R.own (i + 1)), K⟩
def turned (v : ℕ) : Pair := ((R.nonce v).map fun y => ShortLived.rotP y.1 y.2).sum
def state : Views.State (setting R C Z frame K).St where
  keys κ := some ⟨R.key κ, 0, image R.g.a.2 (R.key κ), fun c => R.keyShare κ (c.1.val + 1)⟩
  nonces κ n := some ⟨turned R (κ * R.sh.span + n), 0, fun c => R.nonceShare (κ * R.sh.span + n) (c.1.val + 1)⟩
  tabs _ _ := none
  locks p := some fun j => Views.poly2 (St := (setting R C Z frame K).St) (R.lock (36 * p + 9 * j))
  v1 _ _ := none
  v3 _ _ := none
variable {R C Z frame K}
theorem shared_lot (h : R.Fair) (V : R.Values) (hC : C.card = R.g.s.f) (i : ℕ) {a : ℕ} (ha : a < R.sh.lots R.g) :
    Shared (setting R C Z frame K) (R.lot i a).x.1 fun l => vecAt (R.high i l) (R.g.s.width * a) R.g.s.groups := fun l => by
  choose P p1 p2 p3 using V.high i a ha
  obtain ⟨-, -, -, -, -, -, s2, -, dg, -⟩ := h.ok.sizes
  have n128 := h.ok.2
  have wide (k : Fin (R.g.s.groups * 256)) : k.val < R.g.s.width := k.isLt.trans_eq (Nat.mul_comm ..)
  have e (l : ℕ) : vecAt (R.high i l) (R.g.s.width * a) R.g.s.groups =
      fun k : Fin (R.g.s.groups * 256) => (if c : k.val < R.g.s.width then P k c else 0).eval (l : Fq) :=
    funext fun k => by rw [dif_pos (wide k), ← p2]; rfl
  simp only [e]
  refine (Sharing.shareOf_poly (St := (setting R C Z frame K).St) (show R.g.s.n + R.g.s.slots < 8380417 by omega) _
    (fun k => if c : k < R.g.s.width then P k c else 0) (fun k => ?_) (fun j k => ?_) l).symm
  · show _ < R.g.s.slots + C.card
    split
    · have := p1 k ‹_›; omega
    · rw [Polynomial.natDegree_zero]; omega
  · rw [dif_pos (wide k)]
    exact (p3 _ _ _ j.isLt).trans (Sharing.atSlot_eq (St := (setting R C Z frame K).St) _ _ rfl rfl j k)
theorem shared_key (h : R.Fair) (V : R.Values) (L : R.Lays) (hC : C.card = R.g.s.f) {κ : ℕ} (hκ : κ < R.sh.keys) :
    Shared (setting R C Z frame K) (R.key κ).1 (R.keyShare κ) := by
  rw [Run.key, fst_sum]
  exact Shared.sum R.makers fun i _ => shared_lot h V hC i ((L.keyLot i κ hκ).trans_le (by unfold Shape.lots; omega))
theorem shared_nonce (h : R.Fair) (V : R.Values) (L : R.Lays) (hC : C.card = R.g.s.f) {v : ℕ} (hv : v < R.supply) :
    Shared (setting R C Z frame K) (turned R v).1 (R.nonceShare v) := by
  rw [turned, fst_sum, Run.nonce, List.map_map]
  exact Shared.sum (List.range (R.g.s.f + 1)) fun j hj =>
    (shared_lot h V hC _ (L.spot v hv j (Nat.le_of_lt_succ (List.mem_range.1 hj))).2.2).rot (spin R.O R.planDigest v j)
omit [Lock] in
theorem setting_ok (h : R.Fair) (hC : C.card = R.g.s.f) (hZ : Z.cap = R.sh.span) :
    (setting R C Z frame K).Ok ∧ (setting R C Z frame K).count = R.sh.keys := by
  obtain ⟨⟨k, kc⟩, n1, n2, -⟩ := h.fits
  have e : (setting R C Z frame K).count = R.sh.keys := by rw [Code.Setting.count, hZ]; rfl
  refine ⟨⟨h.ok, hC, List.length_pos_iff.2 n1, n2, ?_⟩, e⟩
  rw [e, hZ]
  exact kc.trans (congrArg _ (keyCount_ok kc).2.2.2.2.1)
theorem terms_eq (h : R.Fair) (hC : C.card = R.g.s.f) (hZ : Z.cap = R.sh.span) : R.table.terms = (setting R C Z frame K).terms
    (Code.keyBytes (setting R C Z frame K) R.g.a fun κ => ((state R C Z frame K).keys κ).map (·.t)) := by
  rw [Code.keyBytes, (setting_ok h hC hZ).2, Code.Setting.terms, hZ]; rfl
theorem nonce_share (h : R.Fair) (V : R.Values) (L : R.Lays) (T : R.Tables) (hC : C.card = R.g.s.f) (hZ : Z.cap = R.sh.span)
    (i : Code.Party (setting R C Z frame K)) {p : ℕ} (hp : p < R.sh.views) :
    Code.nonceShare (state R C Z frame K) i ⟨0, 0, 0⟩ R.table.bytes p = (R.parts (i + 1)).nonce p := by
  have pos : 0 < Z.cap := by obtain ⟨k, kc⟩ := h.fits.1; rw [hZ]; exact (keyCount_ok kc).2.1
  have en := (Code.read_entries (setting_ok (frame := frame) (K := K) h hC hZ).1 T.table.1 (terms_eq h hC hZ)).2.2.2.1
  have e : p / Z.cap * Z.cap + p % Z.cap = p := Nat.div_add_mod' ..
  have r := T.reads p hp
  rw [Code.nonceShare, entry_bind en pos _ hp]
  by_cases c : p < R.supply
  · rw [if_pos c] at r
    have n : (R.table.entry p).nonce = p := r.1 ▸ r.2.1
    rw [n, if_neg r.2.2, show (R.parts (i + 1)).nonce p = R.nonceShare p (i + 1) from if_pos c]
    simp only [state, Option.map_some, Option.getD_some, ← hZ, e, rot_zero, Pi.zero_apply, add_zero]
    exact shared_nonce h V L hC c i
  · rw [if_neg c] at r
    rw [if_pos r, show (R.parts (i + 1)).nonce p = 0 from if_neg c]
    exact add_zero _
theorem holding_dealt (h : R.Fair) (V : R.Values) (L : R.Lays) (T : R.Tables) (hC : C.card = R.g.s.f) (hZ : Z.cap = R.sh.span)
    (i : Code.Party (setting R C Z frame K)) : (R.done (i + 1)).holding = Code.dealt (state R C Z frame K) i ⟨0, 0, 0⟩ R.table := by
  rw [holding_eq h L T, Parts.bytes, Parts.keys, T.table.2.2.2, Code.dealt, (setting_ok h hC hZ).2]
  refine congrArg₂ (· ++ ·) (congrArg₂ (holdingHead _ _) (ofFn_fix 32 (R.own (i + 1)) List.length_ofFn).symm
    (List.flatMap_congr fun κ hκ => congrArg List.ofFn ?_)) (List.flatMap_congr (l := List.range R.sh.views) fun p hp => ?_)
  · simp only [Code.keyShare, state, Option.map_some, Option.getD_some, rot_zero, Pi.zero_apply, add_zero]
    exact (shared_key h V L hC (List.mem_range.1 hκ) i).symm
  · have hp := List.mem_range.1 hp
    have room (k : Fin 4) : 36 * p + 9 * k + 9 ≤ 36 * R.sh.views := by have := k.isLt; omega
    have zero : Locks.evalRow (0 : Fin (R.g.s.f + 1) → F) = 0 := funext fun _ => by simp [Locks.evalRow]
    rw [Parts.record, Code.record, nonce_share h V L T hC hZ i hp]
    refine congrArg₂ (fun a b => encs a ++ encs b ++ _) (List.flatMap_congr fun k _ => ?_) (List.flatMap_congr fun k _ => ?_)
    · simp only [state, Option.getD_some, Pi.zero_apply, zero, add_zero]
      exact (rows_eq h L (room k) _).trans ((Freshet.Dealt.coeffs_row (Y := setting R C Z frame K) h.ok _).symm.trans
        (congrArg _ (Freshet.Dealt.poly2_row (St := (setting R C Z frame K).St) (R.lock (36 * p + 9 * k)) _).symm))
    · exact List.map_congr_left fun b hb => columns_eq h V L (room k) _ hb
theorem state_nonce (v : ℕ) : (state R C Z frame K).nonces (v / R.sh.span) (v % R.sh.span) =
    some ⟨turned R v, 0, fun c => R.nonceShare v (c.1.val + 1)⟩ := by simp only [state, Nat.div_add_mod']
end Model

theorem dealt_as (h : (runOf O g u).Deals) : (runOf O g u).ended.Dealt O g u := fun C Z frame K => by
  obtain ⟨-, -, V, L, -, -, -, -, T, -, -⟩ := facts h
  intro _ hC hZ
  refine ⟨_, Model.state (runOf O g u) C Z frame K, (Model.setting_ok h.toFair hC hZ).1, T.table.1,
    ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩, Model.terms_eq h.toFair hC hZ,
    fun i _ => Model.holding_dealt h.toFair V L T hC hZ i, fun κ hκ => ?_, fun v _ => ⟨⟨_, rfl⟩, fun hv => ?_⟩⟩
  · rw [show (runOf O g u).ended.key O g κ = _ from ended_key V L hκ]
    exact ⟨_, rfl⟩
  · rw [Ended.nonce, show (runOf O g u).ended.spun O g v = _ from ended_spun V L hv]
    exact ⟨_, Model.state_nonce v⟩
/-- Each view with a nonce meets the premises of HonestView, whose response is that of the run. -/
theorem meets_honestView {e : Ended} (P : e.Passed O g u) (D : e.Dealt O g u) (C : Finset (Fin g.s.n)) (Z : ShortLived.Signer) frame K
    (hC : C.card = g.s.f) (hZ : Z.cap = (shapeOf u.sh).span) {M : Bytes} {p : ℕ} (hp : e.table.placeOf M = .ok p) :
    ∃ seed, let Y : Code.Setting := ⟨g.s, C, Z, (shapeOf u.sh).note, (shapeOf u.sh).first, (shapeOf u.sh).views, frame, seed, K⟩
    ∃ (m : Views.State Y.St) (k : Views.Key Y.St) (n : Fin Y.St.L) (w : Vec 6 (ZMod 16)) (y : Views.Nonce Y.St),
      Y.Ok ∧ readTable O Y.s e.table.bytes = .ok e.table ∧
      e.table.terms = Y.terms (Code.keyBytes Y g.a fun κ => (m.keys κ).map (·.t)) ∧
      (∀ i : Code.Party Y, i.val + 1 ∈ u.S → (e.done (i + 1)).holding = Code.dealt m i ⟨0, 0, 0⟩ e.table) ∧
      (∃ ψ : Fin 4 → _, m.locks p = some fun j => Views.poly2 (St := Y.St) (ψ j)) ∧ m.keys (p / Y.S.cap) = some k ∧
      Views.entAt (St := Y.St) (Y.entries e.table.bytes (p / Y.S.cap)) p = some (n, w) ∧ m.nonces (p / Y.S.cap) n = some y ∧
      ∀ ch : Challenge, ch.place = p →
        modq (rot y.g y.y.1 + scale ch.c (rot k.r k.s.1)) + shiftOf ch.entry.shift = e.response O g ch := by
  obtain ⟨seed, m, ok, rt, -, tm, held, hk, hv⟩ := D C Z frame K hC hZ
  have tt := P.terms
  have lt : p < (shapeOf u.sh).views := by have := place_lt hp; rw [tt] at this; exact this
  have used := place_used hp
  have ent := P.entries p lt
  have pos : 0 < Z.cap := (keyCount_ok ok.2.2.2.2).2.1
  have sup : p < Ended.supply g u := by_contra fun c => used (by rwa [if_neg c] at ent)
  have np : (e.table.entry p).nonce = p := by rw [if_pos sup] at ent; rw [ent]; rfl
  have kl : p / (shapeOf u.sh).span < (shapeOf u.sh).keys := by
    rw [← hZ, Shape.keys, ← hZ, Nat.div_lt_iff_lt_mul pos]
    have := Nat.lt_div_mul_add (a := (shapeOf u.sh).views + Z.cap - 1) pos
    omega
  obtain ⟨c, hc⟩ := hk _ kl
  obtain ⟨c', hc'⟩ := (hv p lt).2 sup
  have b := Model.entry_bind (f := fun n => some n) (Code.read_entries ok rt tm).2.2.2.1 pos lt
  rw [if_neg used, np] at b
  obtain ⟨⟨n, w⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 b
  have hn : n.val = p % Z.cap := Option.some.inj h2
  refine ⟨seed, m, _, n, w, ⟨e.nonce O g p, 0, c'⟩, ok, rt, tm, held, (hv p lt).1, by rw [← hZ] at hc; exact hc, h1, ?_, fun ch h => ?_⟩
  · show m.nonces (p / Z.cap) n.val = _
    rw [hn, hZ]; exact hc'
  · have sp : e.table.terms.span = (shapeOf u.sh).span := by rw [tt]; rfl
    simp only [Ended.response, h, sp, rot_zero, hZ]

end Refine.Freshet.Prepare.Honest
