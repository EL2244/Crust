import Refine.MoulinHelped.Proof.Channel.Base
import Refine.MoulinHelped.Proof.OraclesFips
import Refine.MoulinHelped.Proof.Task.Read
import Refine.MoulinHelped.Statement.Party
open Common Refine.Moulin MoulinMajority MoulinHelped
/-! # Shares and their bytes -/
noncomputable section
namespace Refine.Helped
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} (X : Tables)
open Result Refine.Helped.Code
open Moulin.Engine (nth)
attribute [-simp] List.ofFn_succ

theorem pack_len (f : Form) (v : Vals) : (MoulinHelped.pack f v).length = f.size := Byte.pack_length f v
/-- The parts of a share, with nothing of a setup. -/
structure Holding (s : committee.Share) (view y : Bytes) (i : ℕ) (rho : Fin 32 → Fin 256) (T : Vec 6 Fq) (v : Vals) (keys : Bytes) : Prop where
  (view : bytes s.public.name.val = view) (committee : bytes s.public.committee.bytes.val = y) (index : s.index.val = i)
  (key : PublicKeyIs s.public.key rho (X.ora (.a rho)) T) (modP : HoldsP s.mod_p.val 5912 v) (modQ : HoldsQ s.mod_q.val 2608 v)
  (keys : bytes s.pair_keys.val = keys)
theorem Holding.write {s view y i rho T v keys} (h : Holding X s view y i rho T v keys) (hy : y.length < 2 ^ 20) (hk : keys.length < 2 ^ 20) :
    committee.Share.write (X := X.ext) s ⦃ r => bytes r.val = recorded X (encode [view, y, le 1 i, List.ofFn rho, MoulinHelped.pack [(true, 1536)] (ofQ (nth T)),
      MoulinHelped.pack [(false, 5912)] v, MoulinHelped.pack [(true, 2608)] v, keys]) ⦄ := by
  have := usize_big
  unfold committee.Share.write
  simp only [fips.PublicKey.impl.matrix, fips.Matrix.impl.rho, fips.PublicKey.impl.t, committee.Committee.impl.bytes, Std.lift, bind_tc_ok,
    secret_deref, secret_new]
  refine spec_bind (Bits.write_p (n := 5912) (by simpa using h.modP) (by omega)) fun p hp => ?_
  refine spec_bind (Bits.write_q (n := 2608) (by simpa using h.modQ) (by omega)) fun q hq => ?_
  refine spec_bind (Bits.write_q (n := 6 * 256) (below_holdsQ.1 (by simpa using h.key.2.1)) (by omega)) fun t ht => ?_
  have e : ∀ hl, parts (Array.make 8#usize [s.public.name.to_slice, s.public.committee.bytes.deref, (Array.make 1#usize [s.index]).to_slice,
      s.public.key.matrix.rho.to_slice, t.deref, alloc.vec.Vec.deref p, alloc.vec.Vec.deref q, alloc.vec.Vec.deref s.pair_keys] hl).to_slice.val =
      [view, y, le 1 i, List.ofFn rho, MoulinHelped.pack [(true, 1536)] (ofQ (nth T)), MoulinHelped.pack [(false, 5912)] v, MoulinHelped.pack [(true, 2608)] v, keys] := by
    intro hl
    simp [parts, h.view, h.committee, ← h.index, le_byte, hp, hq, ht, h.keys, ← h.key.1.1, ofFn_fixed]
  have hv : view.length = 64 := by rw [← h.view]; simp
  have room : roomOf [view, y, le 1 i, List.ofFn rho, MoulinHelped.pack [(true, 1536)] (ofQ (nth T)), MoulinHelped.pack [(false, 5912)] v, MoulinHelped.pack [(true, 2608)] v, keys] ≤ 2 ^ 22 := by
    simp only [roomOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pack_len]; simp [hv, le, Form.size, width]; omega
  refine spec_bind (encode_spec _ (by rw [e]; omega)) fun r hr => spec_bind (X.hash_spec label_record _) fun a ea => ?_
  rw [e] at hr
  have := encode_le_room (p := [view, y, le 1 i, List.ofFn rho, MoulinHelped.pack [(true, 1536)] (ofQ (nth T)), MoulinHelped.pack [(false, 5912)] v, MoulinHelped.pack [(true, 2608)] v, keys])
    (short_of_room (by omega))
  rw [← hr, bytes_length] at this
  refine spec_mono (secret_extend_spec _ _ (by simp; omega)) fun z ez => ?_
  rw [show z.val = _ from ez, bytes_append, hr, ea]; simp [recorded, parts, hr]
theorem recorded_inj {a b : Bytes} (h : recorded X a = recorded X b) : a = b := (List.append_inj' h (by simp)).1
/-- intact gives the length of the bytes before their hash, if the hash holds. -/
theorem intact_bind (b : Slice U8) {β : Type} {post : Option β → Prop} (k : Slice U8 → Result (Option β))
    (no : (∀ y, bytes b.val ≠ recorded X y) → post none) (yes : ∀ s : Slice U8, bytes b.val = recorded X (bytes s.val) → k s ⦃ post ⦄) :
    (do let o ← committee.Share.intact (X := X.ext) b
        let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
        match cf with
        | .Continue e => do
          let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) b { «end» := e }
          k s
        | .Break residual => core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual β residual) ⦃ post ⦄ := by
  refine spec_bind (Pₘ := fun o : Option Usize => match o with
    | none => ∀ y, bytes b.val ≠ recorded X y | some e => e.val ≤ b.val.length ∧ bytes b.val = recorded X (bytes (b.val.take e.val))) ?_ fun o ho => ?_
  · unfold committee.Share.intact
    dsimp only
    split
    · exact (spec_ok _).2 fun y e => by have := congrArg List.length e; simp [recorded] at this; scalar_tac
    step as ⟨e, he⟩
    step as ⟨s, es⟩
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (X.hash_spec label_record _) fun a ea => ?_
    step as ⟨u, eu⟩
    have cut : bytes b.val = bytes (b.val.take e.val) ++ bytes u.val := by rw [eu, ← bytes_append, List.take_append_drop]
    have es : s.val = b.val.take e.val := by rw [es]; simp [List.slice]
    refine spec_bind (same_spec _ _) fun c hc => ?_
    have hc : c = true ↔ List.ofFn (X.hashOf "record" [bytes (b.val.take e.val)]) = bytes u.val := by rw [hc, ea]; simp [parts, es]
    split
    · exact (spec_ok _).2 ⟨by scalar_tac, by rw [recorded, hc.1 ‹_›]; exact cut⟩
    · refine (spec_ok _).2 fun y v => ‹¬ _› (hc.2 ?_)
      obtain ⟨rfl, z⟩ := List.append_inj' (cut.symm.trans v) (by rw [eu]; simp; scalar_tac)
      exact z.symm
  cases o with
  | none => exact try_none rfl ((spec_ok _).2 (no ho))
  | some e =>
    refine try_some ?_
    step as ⟨s, es⟩
    exact yes s (by rw [es]; simpa [List.slice] using ho.2)
theorem Parts.recorded {y l p} (h : Parts y l p) : Parts (Helped.recorded X y) l p := List.Forall₂.imp (fun a s ⟨h1, h2, h3⟩ =>
  ⟨h1, h2.trans (by simp [Helped.recorded]), by rw [← h3, between, between, Helped.recorded, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]⟩) h
theorem keys_length {n : ℕ} {f : ℕ → Bytes} (h : ∀ p, (f p).length = 64) : ((List.range n).flatMap fun p => f (p + 1)).length = 64 * n := by
  simp [List.length_flatMap, h]; omega
theorem ShareIs.holding {s : committee.Share} {j : Party G} {key y x} (h : ShareIs X s j key y x) :
    Holding X s x.view y (G.point j) x.rho x.T x.share ((List.range #(G.members (G.committee j))).flatMap fun p => x.keys (p + 1)) :=
  ⟨h.shared.1, h.shared.2.1.1, h.index, by rw [h.key'.1, h.key'.2]; exact h.shared.2.2, h.modP, h.modQ, h.home ▸ h.keys⟩
theorem share_write (hG : Laid G) {s : committee.Share} {j : Party G} {key y x} (h : ShareIs X s j key y x) :
    committee.Share.write (X := X.ext) s ⦃ r => bytes r.val = storedBytes X y j x ⦄ := by
  have := hG.card_le key.committee; have := hG.card_le (G.committee j)
  exact (h.holding X).write X (by rw [h.shared.2.1.2.1.2.1]; omega) (by rw [keys_length h.sized]; omega)

/-- The eight parts have the forms of a share on a committee of n parties. -/
def Formed8 (n : ℕ) (y : Bytes) (p : List Bytes) : Prop := (p.getD 0 []).length = 64 ∧ p.getD 1 [] = y ∧ (p.getD 2 []).length = 1 ∧
  1 ≤ ((p.getD 2 []).getD 0 0).val ∧ ((p.getD 2 []).getD 0 0).val ≤ n ∧ (p.getD 3 []).length = 32 ∧ (∃ z, p.getD 4 [] = MoulinHelped.pack [(true, 1536)] z) ∧
  (∃ z, p.getD 5 [] = MoulinHelped.pack [(false, 5912)] z) ∧ (∃ z, p.getD 6 [] = MoulinHelped.pack [(true, 2608)] z) ∧ (p.getD 7 []).length = 64 * n
theorem fits_one {v : pack.Vector} {x : Bool × ℕ} (h : FormIs v x) (hn : x.2 ≤ 8192) (b : Slice U8) (hl) :
    pack.fits (Array.make 1#usize [v] hl).to_slice b ⦃ r => r = true ↔ ∃ z, bytes b.val = MoulinHelped.pack [x] z ⦄ := by
  have := usize_big
  refine Bits.fits_forms _ (by simpa using h) ?_ b
  have : width x.1 ≤ 44 := by cases x.1 <;> decide
  have := Nat.mul_le_mul hn this
  simp [Form.size]; omega
set_option maxHeartbeats 800000 in
theorem read_on_spec (b : Slice U8) {c : committee.Committee} {t n f y} (hc : PartiesAre c t n f y) {p : List Bytes} (hp : ShortParts p) (h8 : p.length = 8)
    (he : bytes b.val = recorded X (encode p)) : committee.Share.read_on (X := X.ext) b c ⦃ r => if Formed8 n y p then ∃ s ∈ r, s.public.committee = c ∧
      Holding X s (p.getD 0 []) y ((p.getD 2 []).getD 0 0).val (fix 32 (p.getD 3 [])) (fun i => (MoulinHelped.unpack [(true, 1536)] (p.getD 4 []) i).2)
        (fun i => ((MoulinHelped.unpack [(false, 5912)] (p.getD 5 []) i).1, (MoulinHelped.unpack [(true, 2608)] (p.getD 6 []) i).2)) (p.getD 7 [])
      else r = none ⦄ := by
  have := usize_big; have hn := hc.high
  generalize hF : Formed8 n y p = F
  unfold committee.Share.read_on committee.KEY
  refine intact_bind X b _ (fun a => absurd he (a _)) fun b' eb => spec_bind (spans_spec b' _) fun o ho => ?_
  have he := recorded_inj X (he.symm.trans eb)
  cases o with
  | none => exact absurd he (ho p hp h8)
  | some l =>
  obtain ⟨p', hl, hs', -, he'⟩ := ho
  obtain rfl : p = p' := encode_inj hp hs' (he.trans he'.symm)
  replace hl := eb ▸ hl.recorded X
  have no {r : Option committee.Share} (h : ¬ Formed8 n y p) : (ok none : Result (Option committee.Share)) ⦃ r => if F then ∃ s ∈ r, s.public.committee = c ∧
      Holding X s (p.getD 0 []) y ((p.getD 2 []).getD 0 0).val (fix 32 (p.getD 3 [])) (fun i => (MoulinHelped.unpack [(true, 1536)] (p.getD 4 []) i).2)
        (fun i => ((MoulinHelped.unpack [(false, 5912)] (p.getD 5 []) i).1, (MoulinHelped.unpack [(true, 2608)] (p.getD 6 []) i).2)) (p.getD 7 []) else r = none ⦄ := by
    rw [spec_ok, if_neg (hF ▸ h)]
  refine try_some (vec_part_bind hl _ (by simp [h8]) fun s1 e0 => spec_bind (digest_spec s1) fun o1 h1 => ?_)
  have e0 : bytes s1.val = p.getD 0 [] := e0
  cases o1 with
  | none => exact try_none rfl (no (r := none) fun a => h1 (by rw [← bytes_length, e0, a.1]))
  | some name' =>
  refine try_some ?_
  refine vec_part_bind hl _ (by simp [h8]) fun index e2 => vec_part_bind hl _ (by simp [h8]) fun rho e3 => ?_
  refine vec_part_bind hl _ (by simp [h8]) fun tt e4 => vec_part_bind hl _ (by simp [h8]) fun pp e5 => ?_
  refine vec_part_bind hl _ (by simp [h8]) fun qq e6 => vec_part_bind hl _ (by simp [h8]) fun keys e7 => ?_
  have e2 : bytes index.val = p.getD 2 [] := e2
  have e3 : bytes rho.val = p.getD 3 [] := e3
  have e4 : bytes tt.val = p.getD 4 [] := e4
  have e5 : bytes pp.val = p.getD 5 [] := e5
  have e6 : bytes qq.val = p.getD 6 [] := e6
  have e7 : bytes keys.val = p.getD 7 [] := e7
  have l2 : (p.getD 2 []).length = index.val.length := by rw [← e2, bytes_length]
  have l7 : (p.getD 7 []).length = keys.val.length := by rw [← e7, bytes_length]
  dsimp only
  split
  · exact no (r := none) fun a => by have := a.2.2.1; scalar_tac
  have li : index.val.length = 1 := by scalar_tac
  have v2 : ((p.getD 2 []).getD 0 0).val = index.val[0].val := by rw [← e2, bytes_getD]
  refine spec_bind (Slice.index_usize_spec _ _ (by scalar_tac)) fun i1 hi1 => ?_
  have hi1 : i1.val = index.val[0].val := by rw [hi1]; rfl
  split
  · exact no (r := none) fun a => by have := a.2.2.2.1; scalar_tac
  refine spec_bind (Slice.index_usize_spec _ _ (by scalar_tac)) fun i2 hi2 => ?_
  have hi2 : i2.val = index.val[0].val := by rw [hi2]; rfl
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind hc.n_spec fun i4 h4 => ?_
  have hcast : (UScalar.cast .Usize i2).val = i2.val := by scalar_tac
  split
  · exact no (r := none) fun a => by have := a.2.2.2.2.1; scalar_tac
  refine spec_bind hc.n_spec fun i6 h6 => spec_bind (Usize.mul_spec (by scalar_tac)) fun i7 h7 => ?_
  split
  · exact no (r := none) fun a => by have := a.2.2.2.2.2.2.2.2.2; scalar_tac
  obtain ⟨a0, a1, ea⟩ := List.length_eq_two.1 (show c.form.held.val.length = 2 from c.form.held.property)
  have hh := hc.form.2.2.2.2.1
  simp only [ea, nats, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hh
  refine spec_bind (Array.index_usize_spec _ _ (by simp)) fun i8 h8' => spec_bind (values_spec i8) fun v hv => ?_
  have h8' : i8.val = 5912 := by rw [h8']; simp [ea, hh.1]
  refine spec_bind (fits_one hv (by simp [h8']) _ _) fun fp hfp => ?_
  refine spec_bind (Pₘ := fun f : Bool => f = true ↔ (∃ z, p.getD 5 [] = MoulinHelped.pack [(false, 5912)] z) ∧ ∃ z, p.getD 6 [] = MoulinHelped.pack [(true, 2608)] z) ?_
    fun formed hf => ?_
  · rw [h8', e5] at hfp
    split
    · refine spec_bind (Array.index_usize_spec _ _ (by simp)) fun i9 h9 => spec_bind (values_q_spec i9) fun v1 hv1 => ?_
      have h9 : i9.val = 2608 := by rw [h9]; simp [ea, hh.2]
      exact spec_mono (fits_one hv1 (by simp [h9]) _ _) fun r hr => by rw [hr, h9, e6, ← hfp]; simp [*]
    · exact (spec_ok _).2 (by rw [← hfp]; simp [*])
  split
  swap
  · exact no (r := none) fun a => ‹¬ formed = true› (hf.2 ⟨a.2.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2.2.1⟩)
  refine vec_part_bind hl _ (by simp [h8]) fun s10 e1 => ?_
  have e1 : bytes s10.val = p.getD 1 [] := e1
  simp only [committee.Committee.impl.bytes, bind_tc_ok, slices_ne, deref_val, hc.eq, e1, Steer.LEN_K_eq, decide_eq_true_eq]
  split
  · exact no (r := none) fun a => ‹_ ≠ _› a.2.1
  refine spec_bind (values_q_spec _) fun v1 hv1 => spec_bind (fits_one hv1 (by simp) _ _) fun b2 hb2 => ?_
  rw [e4] at hb2
  split
  swap
  · exact no (r := none) fun a => ‹¬ b2 = true› (hb2.2 a.2.2.2.2.2.2.1)
  unfold core.array.TryFromArrayCopySlice.try_from
  split
  swap
  · simp only [core.result.Result.ok, bind_tc_ok]
    exact try_none rfl (no (r := none) fun a => by have := a.2.2.2.2.2.1; rw [← e3, bytes_length] at this; scalar_tac)
  rename_i hrho
  simp only [core.result.Result.ok, bind_tc_ok]
  refine try_some ?_
  obtain ⟨⟨zp, hzp⟩, zq, hzq⟩ := hf.1 ‹_›
  obtain ⟨zt, hzt⟩ := hb2.1 ‹_›
  have lt : tt.val.length = Form.size [(true, 1536)] := by rw [← bytes_length, e4, show p.getD 4 [] = _ from hzt, Byte.pack_length]; rfl
  have lp : pp.val.length = Form.size [(false, 5912)] := by rw [← bytes_length, e5, hzp, Byte.pack_length]
  have lq : qq.val.length = Form.size [(true, 2608)] := by rw [← bytes_length, e6, hzq, Byte.pack_length]
  refine spec_bind (Fips.expand_spec (X := X.core) _ (X.expands _)) fun m hm => ?_
  refine spec_bind (Bits.read_q tt lt (by rw [lt]; simp [Form.size, width]; omega)) fun tv htv => ?_
  refine spec_bind (Fips.new_spec (T := fun i => (MoulinHelped.unpack [(true, 1536)] (p.getD 4 []) i).2) hm ?_) fun k hk => ?_
  · rw [e4] at htv
    rw [below_holdsQ, HoldsQ, show nats tv.val = _ from htv]
    exact List.map_congr_left fun i hi => by simp [ofQ, nth, show i < 6 * 256 from List.mem_range.1 hi]
  simp only [secret_new, secret_deref_mut, bind_tc_ok, uncurry_apply_pair, to_vec_eq]
  refine spec_bind (Bits.into_p pp lp _ (by rw [lp]; simp [Form.size, width]; omega) (by simp; omega)) fun v4 ⟨l4, a4, h4'⟩ => ?_
  refine spec_bind (Bits.into_q qq lq _ (by rw [lq]; simp [Form.size, width]; omega) (by simp; omega)) fun v6 ⟨l6, a6, h6'⟩ => ?_
  refine spec_bind (Slice.index_usize_spec _ _ (by scalar_tac)) fun i10 hi10 => (spec_ok _).2 ?_
  have hn' : name'.val = s1.val := h1
  rw [if_pos (hF ▸ ⟨by rw [← e0, bytes_length, ← hn']; simp, not_not.1 ‹_›, by omega, by scalar_tac, by scalar_tac,
    by rw [← e3, bytes_length]; scalar_tac, ⟨zt, hzt⟩, ⟨zp, hzp⟩, ⟨zq, hzq⟩, by scalar_tac⟩ : F)]
  refine ⟨_, rfl, rfl, by rw [← e0, ← hn'], hc.eq, by rw [v2, hi10]; rfl, ?_, ?_, ?_, e7⟩
  · have e : ∀ h, Rust.fixed 32 (Array.from (n := 32#usize) rho.val h).val = fix 32 (p.getD 3 []) := fun h => by rw [Array.from_val, ← e3]; rfl
    rw [e] at hk; exact hk
  · show HoldsP v4.val _ _
    rw [a4, ← e5]; exact h4'
  · show HoldsQ v6.val _ _
    rw [a6, ← e6]; exact h6'
theorem pack_congr {h : Bool} {n : ℕ} {v w : Vals} (e : ∀ i < n, if h then (v i).2 = (w i).2 else (v i).1 = (w i).1) :
    MoulinHelped.pack [(h, n)] v = MoulinHelped.pack [(h, n)] w := by
  simp only [MoulinHelped.pack, List.append_nil]
  refine congrArg _ (sum_congr rfl fun i hi => ?_)
  have := e i (mem_range.1 hi)
  cases h <;> simp_all
theorem unpack_p {n i : ℕ} (z : Vals) (hi : i < n) : (MoulinHelped.unpack [(false, n)] (MoulinHelped.pack [(false, n)] z) i).1 = (z i).1 := by
  rw [Byte.unpack_pack]; simp [cut, Form.span, span, hi]
theorem unpack_q {n i : ℕ} (z : Vals) (hi : i < n) : (MoulinHelped.unpack [(true, n)] (MoulinHelped.pack [(true, n)] z) i).2 = (z i).2 := by
  rw [Byte.unpack_pack]; simp [cut, Form.span, span, hi]
theorem nth_q {T : Vec 6 Fq} {i : ℕ} (hi : i < 1536) : (ofQ (nth T) i).2 = T ⟨i, hi⟩ := by simp [ofQ, nth, show i < 6 * 256 from hi]
theorem one_byte {x : Bytes} (h : x.length = 1) : x = le 1 (x.getD 0 0).val := by
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h; simp [le]
theorem eight {p : List Bytes} (h : p.length = 8) :
    p = [p.getD 0 [], p.getD 1 [], p.getD 2 [], p.getD 3 [], p.getD 4 [], p.getD 5 [], p.getD 6 [], p.getD 7 []] := by
  match p, h with | [_, _, _, _, _, _, _, _], _ => rfl
theorem short8 {view y rho keys : Bytes} {t n f i : ℕ} {T v w : Vals} (hv : view.length = 64) (hn : n ≤ 128) (hy : Formed t n f y) (hr : rho.length = 32)
    (hk : keys.length = 64 * n) : ShortParts [view, y, le 1 i, rho, MoulinHelped.pack [(true, 1536)] T, MoulinHelped.pack [(false, 5912)] v, MoulinHelped.pack [(true, 2608)] w, keys] := by
  have := hy.2.1
  simp only [ShortParts, List.mem_cons, forall_eq_or_imp, pack_len]
  simp [le, Form.size, width]; omega
theorem PartiesAre.bytes {c t n f y} (h : PartiesAre c t n f y) : CommitteeBytes t n f y :=
  ⟨h.low.1, h.low.2, (le_max_left ..).trans h.mid, (le_max_right ..).trans h.mid, h.high, h.formed⟩
/-- read takes the bytes of a committee and no others. -/
theorem committee_read (s : Slice U8) : moulin_helped.committee.read s ⦃ r => let b := bytes s.val
    let t := (b.getD 0 0).val; let n := (b.getD 1 0).val; let f := (b.getD 3 0).val
    if CommitteeBytes t n f b then ∃ c ∈ r, bytes c.bytes.val = b ∧ OwnForm c.form f else r = none ⦄ := by
  unfold moulin_helped.committee.read moulin_helped.committee.PARAMETERS committee.CONTEXT
  dsimp only
  split
  · rw [spec_ok, if_neg fun a => by have := a.2.2.2.2.2.2.1; rw [bytes_length] at this; scalar_tac]
  have h4 : 4 ≤ s.val.length := by scalar_tac
  have g (i : ℕ) (hi : i < 4) : ((bytes s.val).getD i 0).val = (s.val[i]'(hi.trans_le h4)).val := bytes_getD _
  step as ⟨p, hp⟩
  split
  · rw [spec_ok, if_neg fun a => by have := (a.2.2.2.2.2.head (Fin.isLt _) (Fin.isLt _) (Fin.isLt _)).2.2.1; rw [g 2 (by omega), ← hp] at this; scalar_tac]
  step as ⟨a, ha⟩
  split
  · rw [spec_ok, if_neg fun u => by have := u.1; rw [g 3 (by omega), ← ha] at this; scalar_tac]
  step as ⟨a1, ha1⟩
  step as ⟨t, ht⟩
  split
  · rw [spec_ok, if_neg fun u => by have := u.2.1; rw [g 3 (by omega), g 0 (by omega), ← ha1, ← ht] at this; scalar_tac]
  step as ⟨a2, ha2⟩
  have held : moulin_helped.tags.HELD ⦃ r => nats r.val = [5912, 2608] ⦄ := by
    unfold moulin_helped.tags.HELD committee.SHARE suite.D suite.DQ
    simp only [Steer.LEN_L_eq, bind_tc_ok]
    step*
    simp [Array.make, nats]; omega
  have more : moulin_helped.tags.KEY_EXTRA ⦃ r => r.val.map (nats ·.val) = [[3024, 1440], [2968, 1328]] ⦄ := by
    unfold moulin_helped.tags.KEY_EXTRA committee.SHARE suite.D suite.DQ
    simp only [Steer.LEN_L_eq, bind_tc_ok]
    step*
    simp [Array.make, nats]; omega
  simp only [Std.lift, bind_tc_ok, to_vec_eq]
  refine spec_bind held fun x hx => spec_bind more fun z hz => ?_
  have ef : (UScalar.cast .Usize a2).val = ((bytes s.val).getD 3 0).val := by rw [g 3 (by omega), ← ha2]; scalar_tac
  have own : OwnForm ⟨4#usize, 96#usize, UScalar.cast .Usize a2, ⟨moulin_helped.committee.VERSION⟩, x, z⟩ ((bytes s.val).getD 3 0).val :=
    ⟨rfl, rfl, ef, show bytes moulin_helped.committee.VERSION.val = _ by unfold moulin_helped.committee.VERSION; decide, hx, hz⟩
  have lt : ((bytes s.val).getD 3 0).val < ((bytes s.val).getD 0 0).val := by rw [g 3 (by omega), g 0 (by omega), ← ha1, ← ht]; scalar_tac
  refine spec_mono (with_spec s _ own h4 rfl lt) fun r hr => ?_
  have take : (bytes s.val).take 4 = [((bytes s.val).getD 0 0).val, ((bytes s.val).getD 1 0).val, 72, ((bytes s.val).getD 3 0).val].map (.ofNat 256) := by
    rw [show 72 = ((bytes s.val).getD 2 0).val by rw [g 2 (by omega), ← hp]; scalar_tac]
    match bytes s.val, (show 4 ≤ (bytes s.val).length by simpa using h4) with
    | x :: y :: z :: w :: _, _ => simp
  dsimp only at hr
  split at hr <;> rename_i hh
  · rw [if_pos ⟨by rw [g 3 (by omega), ← ha]; scalar_tac, lt, (le_max_left ..).trans hh.1, (le_max_right ..).trans hh.1, hh.2.1, take,
      by simpa using hh.2.2.1, hh.2.2.2⟩]
    exact ⟨_, hr, rfl, own⟩
  · rw [if_neg fun a => hh ⟨max_le a.2.2.1 a.2.2.2.1, a.2.2.2.2.1, by simpa using a.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2⟩]
    exact hr
theorem share_read (hG : Laid G) (b : Slice U8) : moulin_helped.committee.read_share (X := X.ext) b ⦃ r => (r.isSome ↔ Readable X (bytes b.val)) ∧
    (∀ s ∈ r, committee.Share.write (X := X.ext) s ⦃ v => v.val = b.val ⦄) ∧ ∀ s (j : Party G) key y x, ShareIs X s j key y x →
      bytes b.val = storedBytes X y j x → ∃ s' ∈ r, ShareIs X s' j key y x ⦄ := by
  have readable {s} {j : Party G} {key y x} (h : ShareIs X s j key y x) : Readable X (storedBytes X y j x) := by
    have hc := h.shared.2.1.indexed hG
    have hj := hG.point_le (ρ := key.committee) (j := j) (by simp [Setup.members, h.home])
    exact ⟨x.view, y, _, _, _, _, _, _, _, _, by rw [← h.shared.1]; simp, hc.bytes, hj.1, hj.2, by simp,
      by rw [keys_length h.sized, h.home], rfl⟩
  have none_of (h : ¬ Readable X (bytes b.val)) : (ok none : Result (Option committee.Share)) ⦃ r => (r.isSome ↔ Readable X (bytes b.val)) ∧
      (∀ s ∈ r, committee.Share.write (X := X.ext) s ⦃ v => v.val = b.val ⦄) ∧ ∀ s (j : Party G) key y x, ShareIs X s j key y x →
      bytes b.val = storedBytes X y j x → ∃ s' ∈ r, ShareIs X s' j key y x ⦄ :=
    (spec_ok _).2 ⟨by simpa using h, by simp, fun s j key y x a e => absurd (e ▸ readable a) h⟩
  unfold moulin_helped.committee.read_share
  refine intact_bind X b _ (fun a => (spec_ok none).1 (none_of fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e⟩ => a _ e))
    fun b' eb => spec_bind (spans_spec b' _) fun o ho => ?_
  cases o with
  | none =>
    refine try_none rfl (none_of ?_)
    rintro ⟨view, y, rho, keys, t, n, f, i, T, v, h1, ⟨-, -, -, -, h4, h5⟩, -, -, h8, h9, e⟩
    exact ho _ (short8 h1 h4 h5 h8 h9) rfl (recorded_inj X (e.symm.trans eb))
  | some l =>
  obtain ⟨p, hl, hp, h8, he⟩ := ho
  have h8 : p.length = 8 := h8
  replace hl := eb ▸ hl.recorded X
  replace he : bytes b.val = recorded X (encode p) := he ▸ eb
  have formed (h : Readable X (bytes b.val)) : let y := p.getD 1 []; let n := (y.getD 1 0).val
      CommitteeBytes (y.getD 0 0).val n (y.getD 3 0).val y ∧ Formed8 n y p := by
    obtain ⟨view, y, rho, keys, t, n, f, i, T, v, h1, h2, h6, h7, hr, h9, e⟩ := h
    obtain ⟨-, b1, b2, -, h4, h5⟩ := id h2
    obtain rfl := encode_inj hp (short8 h1 h4 h5 hr h9) (recorded_inj X (he.symm.trans e))
    obtain ⟨a, c, -, d⟩ := h5.head (by omega) (by omega) (by omega)
    have hi : ((le 1 i).getD 0 0).val = i := by simp [le]; omega
    show CommitteeBytes (y.getD 0 0).val (y.getD 1 0).val (y.getD 3 0).val y ∧ Formed8 (y.getD 1 0).val y _
    rw [a, c, d]
    exact ⟨h2, h1, rfl, by simp [le], hi.symm ▸ h6, hi.symm ▸ h7, hr, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, h9⟩
  refine try_some (vec_part_bind hl _ (by simp [h8]) fun s1 e1 => spec_bind (committee_read s1) fun o1 h1 => ?_)
  have e1 : bytes s1.val = p.getD 1 [] := e1
  simp only [e1] at h1
  split at h1
  swap
  · subst h1; exact try_none rfl (none_of fun a => ‹¬ _› (formed a).1)
  rename_i hh
  obtain ⟨c, rfl, hcb, hcf⟩ := h1
  have hc : PartiesAre c _ _ _ (p.getD 1 []) := ⟨hcb, hh.2.2.2.2.2, hcf, ⟨hh.1, hh.2.1⟩, max_le hh.2.2.1 hh.2.2.2.1, hh.2.2.2.2.1⟩
  refine try_some (spec_mono (read_on_spec X b hc hp h8 he) fun r hr => ?_)
  split at hr
  swap
  · subst hr; exact (spec_ok none).1 (none_of fun a => ‹¬ _› (formed a).2)
  rename_i hf
  obtain ⟨s, rfl, hsc, hs⟩ := hr
  obtain ⟨f0, -, f2, f3, f4, f5, ⟨zt, ht⟩, ⟨zp, hzp⟩, ⟨zq, hzq⟩, f7⟩ := hf
  have et : MoulinHelped.pack [(true, 1536)] (ofQ (nth fun i : Fin (6 * 256) => (MoulinHelped.unpack [(true, 1536)] (p.getD 4 []) i).2)) = p.getD 4 [] := by
    rw [ht]; exact pack_congr fun i hi => by rw [if_pos rfl, nth_q hi]; exact unpack_q _ hi
  have ep : MoulinHelped.pack [(false, 5912)] (fun i => ((MoulinHelped.unpack [(false, 5912)] (p.getD 5 []) i).1, (MoulinHelped.unpack [(true, 2608)] (p.getD 6 []) i).2)) = p.getD 5 [] := by
    rw [hzp]; exact pack_congr fun i hi => unpack_p _ hi
  have eq : MoulinHelped.pack [(true, 2608)] (fun i => ((MoulinHelped.unpack [(false, 5912)] (p.getD 5 []) i).1, (MoulinHelped.unpack [(true, 2608)] (p.getD 6 []) i).2)) = p.getD 6 [] := by
    rw [hzq]; exact pack_congr fun i hi => unpack_q _ hi
  have hlen := hc.formed.2.1; have := hc.high
  refine ⟨iff_of_true rfl ⟨_, _, _, _, _, _, _, _, ofQ (nth fun i : Fin (6 * 256) => (MoulinHelped.unpack [(true, 1536)] (p.getD 4 []) i).2),
    fun i => ((MoulinHelped.unpack [(false, 5912)] (p.getD 5 []) i).1, (MoulinHelped.unpack [(true, 2608)] (p.getD 6 []) i).2), f0, hc.bytes, f3, f4, f5, f7,
    by rw [et, ep, eq, ← one_byte f2, ← eight h8, he]⟩, ?_, ?_⟩
  · rintro _ ⟨⟩
    refine spec_mono (hs.write X (by omega) (by omega)) fun v hv => bytes_injective ?_
    rw [hv, he, et, ep, eq, ← one_byte f2, ofFn_fix _ _ f5, ← eight h8]
  · intro s0 j key y x h e
    have hc0 := h.shared.2.1.indexed hG
    have hj := hG.point_le (ρ := key.committee) (j := j) (by simp [Setup.members, h.home])
    obtain rfl := encode_inj hp (short8 (by rw [← h.shared.1]; simp) hc0.high hc0.formed (by simp) (by rw [keys_length h.sized, h.home]))
      (recorded_inj X (he.symm.trans e))
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hs hcf
    have hk := hs.key
    rw [hc0.head.2.2.2] at hcf
    have eT : (fun i : Fin (6 * 256) => (MoulinHelped.unpack [(true, 1536)] (MoulinHelped.pack [(true, 1536)] (ofQ (nth x.T))) i).2) = x.T :=
      funext fun i => (unpack_q (n := 1536) _ i.isLt).trans (nth_q i.isLt)
    rw [eT, show fix 32 (List.ofFn x.rho) = x.rho from fix_ofFn _, h.key'.1, h.key'.2] at hk
    have hci : CommitteeIs (G := G) s.public.committee key.committee y :=
      ⟨hs.committee, h.shared.2.1.2.1, h.shared.2.1.2.2.1, by rw [hsc]; exact hcf, h.shared.2.1.2.2.2.2⟩
    have hsh : SharedIs (G := G) X s.public x.view key y := And.intro hs.view (And.intro hci hk)
    refine ⟨s, rfl, hsh, h.key', h.home, ?_, ?_, ?_,
      h.rest, by rw [← h.home]; exact hs.keys, h.sized⟩
    · rw [hs.index]; simp [le]; have := hc0.high; omega
    · exact (show nats _ = _ from hs.modP).trans (List.map_congr_left fun i hi => by rw [unpack_p _ (List.mem_range.1 hi)])
    · exact (show nats _ = _ from hs.modQ).trans (List.map_congr_left fun i hi => by rw [unpack_q _ (List.mem_range.1 hi)])
/-- Committees and shares as bytes. -/
theorem storage (hG : Laid G) : Storage X G := ⟨committee_read, fun _ _ _ _ _ h => share_write X hG h, share_read X hG⟩
end Refine.Helped
