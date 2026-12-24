import Refine.FrazilLarge.Proof.Commit.Places
import Refine.FrazilLarge.Proof.Commit.Noise
import Refine.FrazilLarge.Proof.View
import Refine.SeedEngine.Proof.Fq
/-! # The terms of a piece -/
noncomputable section
namespace Refine.FrazilLarge.Commit
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.key (Group Share)
open frazil_large.items (Order Nonces)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.SeedEngine.Proof Refine.LargeEngine.Proof
open Refine.Frazil (rounding)
open Refine.Frazil.Proof.Commit (val_of add_val q_pos Low low_of)
open Finset

theorem turns_cases {p : Profile} (h : Sizes p) : turnsOf p = 1 ∨ turnsOf p = 2 ∨ turnsOf p = 4 ∨ turnsOf p = 8 ∨ turnsOf p = 16 := by
  obtain ⟨h1, h2⟩ := h.slots
  unfold turnsOf
  generalize p.terms.slots.val = s at *
  interval_cases s <;> decide +kernel
theorem panel_mod (p : Profile) (a s : ℕ) : panel p a (s % p.terms.n.val) = panel p a s := by simp only [panel, Nat.mod_add_mod]
theorem scales_spec (a : Usize) (h : a.val < 2) : Array.index_usize profile.SCALES a ⦃ r => r.val = scaleOf a.val ⦄ := by
  obtain rfl | rfl : a = 0#usize ∨ a = 1#usize := by
    obtain e | e : a.val = 0 ∨ a.val = 1 := by omega
    exacts [.inl (by scalar_tac), .inr (by scalar_tac)]
  all_goals unfold profile.SCALES; exact (spec_ok _).2 rfl

variable [W : Fact Words64]
theorem rounded_spec (a : U32) (e : I64) (he : |e.val| < 2 ^ 45) :
    commit.rounded a e ⦃ r => r.val < q ∧ (r.val : Fq) = rounding 17 (a.val % 2 ^ 17) e.val ⦄ := by
  have lt : a.val % 2 ^ 17 < 2 ^ 17 := Nat.mod_lt _ (by norm_num)
  have he := abs_lt.1 he
  unfold commit.rounded
  simp only [lift, bind_tc_ok]
  refine spec_bind (Calls.mask_spec 17#usize (by simp) (by simp)) fun m hm => ?_
  generalize hc : UScalar.hcast IScalarTy.I64 _ = c
  have ec : c.val = 8380417 * (a.val % 2 ^ 17 : ℕ) := by
    have : (core.num.U64.wrapping_mul (UScalar.cast .U64 a &&& m) (UScalar.cast .U64 mldsa.ring.Q)).val = a.val % 2 ^ 17 * 8380417 := by
      rw [core.num.U64.wrapping_mul_val_eq, Scalar.and_low hm, U32.cast_U64_val_eq, U32.cast_U64_val_eq, Refine.Mldsa.Q_val, Refine.Mldsa.size64]
      exact Nat.mod_eq_of_lt (by show a.val % 2 ^ 17 * _ < _; omega)
    rw [← hc, UScalar.hcast_val_eq, this]
    generalize a.val % 2 ^ 17 = b at lt
    rw [Int.bmod_eq_of_le] <;> simp <;> omega
  step as ⟨h, hh⟩
  have eh : h.val = 2 ^ 16 := by rw [hh]; simp [I64.size, I64.numBits]; decide +kernel
  generalize hs : core.num.I64.wrapping_add (core.num.I64.wrapping_add c e) h = s
  have es : s.val = 8380417 * (a.val % 2 ^ 17 : ℕ) + e.val + 2 ^ 16 := by
    have one : (core.num.I64.wrapping_add c e).val = c.val + e.val := by
      rw [core.num.I64.wrapping_add_val_eq, Int.bmod_eq_of_le] <;> simp [IScalar.size, IScalarTy.numBits] <;> omega
    rw [← hs, core.num.I64.wrapping_add_val_eq, one, Int.bmod_eq_of_le, ec, eh] <;> simp [IScalar.size, IScalarTy.numBits] <;> omega
  step as ⟨z, hz⟩
  have ez : z.val = rounding 17 (a.val % 2 ^ 17) e.val := by
    rw [hz, Scalar.shr_eq, es, rounding]; rfl
  have zb : z.val.natAbs < 2 ^ 50 := by
    rw [hz, Scalar.shr_eq]
    refine (Int.natAbs_ediv_le_natAbs ..).trans_lt ?_
    omega
  refine spec_mono (Refine.Mldsa.reduce_signed_spec z zb) fun r hr => ⟨?_, ?_⟩
  · have : z.val % (8380417 : ℕ) < 8380417 := Int.emod_lt_of_pos _ (by norm_num)
    have hr : (r.val : ℤ) = z.val % (8380417 : ℕ) := hr
    show _ < 8380417
    omega
  · rw [← ez, ← Int.cast_natCast, hr]; exact ZMod.intCast_mod ..

theorem read_spec (x : large_engine.base.Planes large_engine.base.Small U32) (g : Grid) (i : Usize) (r : Array U32 8#usize) (hx : Holds .Small x g)
    (hg : g.planes = 8) (hi : i.val < g.count) :
    commit.read x i r ⦃ a => a.val % 2 ^ 17 = low .Small 17 (∑ d ∈ range 8, ((nats r.val).getD d 0 : ℤ) * g.val d i.val) ⦄ := by
  let F (n : ℕ) : ℤ := ∑ d ∈ range n, ((nats r.val).getD d 0 : ℤ) * g.val d i.val
  unfold commit.read commit.read_loop
  refine spec_mono (index_loop _ (fun n (a : U32) => (a.val : ZMod (size .Small)) = F n) (fun a : U32 => (a.val : ZMod (size .Small)) = F 8)
    _ _ _ (by simp) (by simp [F]) ?_ ?_) fun a ha => ?_
  · intro d it it' a hd nx ha
    simp only [commit.read_loop.body, nx, bind_tc_ok, lift, uncurry_apply_pair]
    refine spec_bind (Calls.Planes.plane_spec _ x g hx d (hg ▸ hd)) fun s hs => ?_
    have ls : i.val < s.val.length := by rw [hs.length, wordsFor_of_ne (ρ := .Small) nofun]; exact hi
    step as ⟨u, hu⟩
    have eu : (u.val : ZMod (size .Small)) = g.val d.val i.val := by rw [← hs.inside _ hi, see, lane_of_ne (ρ := .Small) nofun, nats_getD_of_lt ls, hu]
    rw [Gr.aget _ d hd, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    have two (n : ℕ) : ((n % 4294967296 : ℕ) : ZMod (size .Small)) = n := ZMod.natCast_mod n (2 ^ 32)
    rw [core.num.U32.wrapping_add_val_eq, core.num.U32.wrapping_mul_val_eq, Refine.Mldsa.size32, two, Nat.cast_add, two, Nat.cast_mul, ha, eu]
    simp only [F, sum_range_succ, nats_getD!]
    push_cast; ring
  · intro it it' a nx ha
    simp only [commit.read_loop.body, nx, bind_tc_ok, spec_ok]
    exact ⟨a, rfl, ha⟩
  · rw [← low_congr (x := a.val) (by exact_mod_cast ha), low, Int.emod_eq_of_lt (by omega) (by exact_mod_cast a.hBounds), Int.toNat_natCast]

omit W in
/-- The residues that the term in μ reads: the bundles, or minus and plus each polynomial of the image. -/
def IsWire (g : Group) (p : Profile) (x : Nonces) (attempt a : ℕ) (l : List U32) : Prop := Low l ∧
  if a = 0 then l.length = bundles p ∧ ∀ b < bundles p, ((l[b]!).val : Fq) = bundle p x attempt b
  else l.length = 3072 ∧ ∀ r < 6, ∀ c < 256, ((l[512 * r + c]!).val : Fq) = -image g p x attempt (256 * r + c) ∧
    ((l[512 * r + 256 + c]!).val : Fq) = image g p x attempt (256 * r + c)
theorem turns_spec (p : Profile) (hp : Seated p) : Profile.turns p ⦃ r => r.val = turnsOf p ⦄ := ((parts_holds W.out).2.2 p hp).2.2.2.2.1
theorem values_spec (p : Profile) (hp : Seated p) : Profile.values p ⦃ r => r.val = valuesOf p ⦄ := ((parts_holds W.out).2.2 p hp).2.2.2.1
theorem masked_spec {g j x attempt P} (p : Profile) (a i : Usize) (L : Slice Element) (l : Slice U32) (hp : Seated p) (ha : a.val < 2)
    (hL : AreElems .Q L.val ((List.range (turnsOf p)).map (weightOver .Q p.terms P j))) (hl : IsWire g p x attempt a.val l.val)
    (hi : i.val < places a.val) : commit.masked p a L l i ⦃ r => r.val < q ∧ (r.val : Fq) = maskAt g p j x attempt a.val P i.val ⦄ := by
  have big := Calls.wide
  have T := turns_cases (sizes hp)
  have lL : L.val.length = turnsOf p := by simpa using elems_length hL
  have at' (s : ℕ) (hs : s < turnsOf p) : ((L.val[s]!).val[0]!).val < q ∧
      (((L.val[s]!).val[0]!).val : Fq) = coord .Q (weightOver .Q p.terms P j s) 0 := by
    have := elem_at (elems_at hL (i := s) (by simpa using hs)) (c := 0) (by omega)
    rw [List.getD_eq_getElem _ _ (by simpa using hs), List.getElem_map, List.getElem_range] at this
    exact ⟨this.1, (Int.cast_natCast _).symm.trans this.2⟩
  obtain ⟨low, hl⟩ := hl
  unfold commit.masked maskAt
  split
  · rename_i e
    have e : a.val = 0 := by scalar_tac
    rw [e] at hi
    replace hi : i.val < 1280 := hi
    simp only [e, if_true] at hl ⊢
    obtain ⟨t, et, ht⟩ := spec_imp_exists (turns_spec p hp)
    have b : i.val / turnsOf p < bundles p := by unfold bundles; rcases T with e | e | e | e | e <;> rw [e] <;> omega
    have m : i.val % turnsOf p < turnsOf p := Nat.mod_lt _ (by omega)
    simp only [et, bind_tc_ok, lift]
    step as ⟨s, hs⟩
    step as ⟨y, hy⟩
    rw [Gr.aget _ 0#usize (by simp), bind_tc_ok]
    step as ⟨k, hk⟩
    step as ⟨u, hu⟩
    obtain rfl : y = L.val[i.val % turnsOf p]! := by rw [hy, ← ht, ← hs, getElem!_pos]
    obtain rfl : u = l.val[i.val / turnsOf p]! := by rw [hu, ← ht, ← hk, getElem!_pos]
    obtain ⟨a1, a2⟩ := at' _ m
    have c : (UScalar.cast .U32 (L.val[i.val % turnsOf p]!).val[0]!).val = ((L.val[i.val % turnsOf p]!).val[0]!).val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (a1.trans (by decide))
    refine spec_bind (Refine.Mldsa.mul_spec _ _ (c.trans_lt a1) (low _)) fun z ⟨z1, z2⟩ => ?_
    refine spec_mono (Refine.Mldsa.sub_spec 0#u32 z (by decide) z1) fun r hr => ⟨hr.1, hr.2.trans ?_⟩
    rw [← a2, ← hl.2 _ b, ← c]
    exact (zero_sub _).trans (congrArg _ z2)
  rename_i e
  have e : a.val ≠ 0 := by scalar_tac
  replace hi : i.val < 1536 := by rwa [places, if_neg e] at hi
  simp only [e, if_false] at hl ⊢
  have ll := hl.1
  have len : L.len.val = turnsOf p := lL
  replace T : 1 ≤ turnsOf p ∧ turnsOf p ≤ 16 := by omega
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  step as ⟨i8, h8⟩
  step as ⟨s, hs, ls⟩
  have room : L.len.val ≤ s.val.length := by have : s.val.length = l.val.length - i8.val := ls; omega
  step as ⟨row, hr, lr⟩
  have er (k : ℕ) (hk : k < turnsOf p) : row.val[turnsOf p - 1 - k]! = l.val[512 * (i.val / 256) + 256 + i.val % 256 - k]! := by
    rw [hr, hs]; simp_lists; congr 1; omega
  have lr : row.val.length = turnsOf p := lr.trans len
  let F (n : ℕ) : Fq := ∑ s ∈ range n, (coord .Q (weightOver .Q p.terms P j s) 0 : Fq) * turned (image g p x attempt) s i.val
  unfold commit.masked_loop
  refine spec_bind (index_loop _ (fun n (z : U64) => z.val ≤ n * 2 ^ 46 ∧ (z.val : Fq) = F n) (fun z : U64 => (z.val : Fq) = F (turnsOf p))
    _ _ _ (by simp) ⟨by simp, by simp [F]⟩ ?_ ?_) fun z hz => spec_mono (reduce_word_spec z) fun r hr => ?_
  · intro k it it' z hk nx ⟨z1, z2⟩
    rw [len] at hk
    simp only [commit.masked_loop.body, nx, bind_tc_ok, lift, uncurry_apply_pair]
    step as ⟨y, hy⟩
    rw [Gr.aget _ 0#usize (by simp), bind_tc_ok]
    step as ⟨k1, e1⟩
    step as ⟨k2, e2⟩
    step as ⟨u, hu⟩
    obtain rfl : y = L.val[k.val]! := by rw [hy, getElem!_pos]
    have eu : u = l.val[512 * (i.val / 256) + 256 + i.val % 256 - k.val]! := by
      rw [hu, ← er _ hk, ← len, ← e1, ← e2, getElem!_pos]
    obtain ⟨a1, a2⟩ := at' _ hk
    have u1 : u.val < q := eu ▸ low _
    have u2 : (u.val : Fq) = turned (image g p x attempt) k.val i.val := by
      rw [eu, turned]
      split
      · rw [show i.val - k.val = 256 * (i.val / 256) + (i.val % 256 - k.val) by omega, ← (hl.2 _ (by omega) _ (by omega)).2]
        congr 3; omega
      · rw [show i.val + 256 - k.val = 256 * (i.val / 256) + (256 + i.val % 256 - k.val) by omega, ← (hl.2 _ (by omega) _ (by omega)).1]
        congr 3; omega
    have bd : ((L.val[k.val]!).val[0]!).val * u.val ≤ 2 ^ 46 := (Nat.mul_le_mul a1.le u1.le).trans (by decide)
    have ev : (core.num.U64.wrapping_add z (core.num.U64.wrapping_mul (L.val[k.val]!).val[0]! (UScalar.cast .U64 u))).val =
        z.val + ((L.val[k.val]!).val[0]!).val * u.val := by
      rw [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U32.cast_U64_val_eq, Refine.Mldsa.size64]; omega
    refine ⟨_, rfl, ev.trans_le (by omega), ?_⟩
    refine (congrArg Nat.cast ev).trans ?_
    rw [Nat.cast_add, Nat.cast_mul, z2, a2, u2]
    exact (sum_range_succ ..).symm
  · intro it it' z nx hz
    simp only [commit.masked_loop.body, nx, bind_tc_ok, spec_ok]
    exact ⟨z, rfl, len ▸ hz.2⟩
  · exact ⟨hr ▸ Nat.mod_lt _ q_pos, by rw [hr, ZMod.natCast_mod, hz]⟩

omit W
/-- The weights of rank j in each panel of part a that holds it. -/
def HasWeights (p : Profile) (a j n : ℕ) (u v : List (alloc.vec.Vec Element)) : Prop := u.length = n ∧ v.length = n ∧ ∀ s < n, j ∈ panel p a s →
  AreElems .Small (u[s]!).val ((List.range p.terms.slots.val).map (weightOver .Small p.terms (panel p a s) j)) ∧
  AreElems .Q (v[s]!).val ((List.range (turnsOf p)).map (weightOver .Q p.terms (panel p a s) j))
/-- What the terms of part a of an attempt read. -/
structure Inputs (g : Group) (p : Profile) (j : ℕ) (x : Nonces) (attempt a : ℕ) (w : commit.Weights) (wire : List U32) : Prop where
  row : Seated p
  me : j < p.terms.n.val
  part : a < 2
  small : attempt < 144
  fold : x.fold.val = 1 ∨ x.fold.val = 2 ∨ x.fold.val = 4 ∨ x.fold.val = 8 ∨ x.fold.val = 16
  value : (attempt % valuesOf p + 1) * x.fold.val ≤ valuesOf p
  points : Holds .Small x.x (seen .Small x.x) ∧ x.x.planes.val = 8 ∧ 2816 * (attempt / valuesOf p + 1) / x.fold.val ≤ x.x.count.val
  weights : HasWeights p a j p.terms.n.val w.ring.val w.residues.val
  wire : IsWire g p x attempt a wire
/-- The words hold the noise N. -/
def Drawn (l : List I64) (N : ℕ → ℤ) : Prop := (∀ i < l.length, (l[i]!).val = N i) ∧ ∀ i, |N i| < 2 ^ 45
/-- The terms of piece k, after c terms, for the noise N. -/
def pieceTerms (g : Group) (p : Profile) (j : ℕ) (x : Nonces) (attempt a : ℕ) (N : ℕ → ℤ) (k c : ℕ) : List ℕ :=
  (placesOf p a k).mapIdx fun d i => ((rounding 17 (centreAt p j x attempt a (panel p a (attempt + k)) i) (N (c + d)) : Fq) +
    maskAt g p j x attempt a (panel p a (attempt + k)) i).val
theorem pieceTerms_length {g p j x attempt a N k c} : (pieceTerms g p j x attempt a N k c).length = (placesOf p a k).length := by simp [pieceTerms]
theorem pieceTerms_lt {g p j x attempt a N k c} : ∀ y ∈ pieceTerms g p j x attempt a N k c, y < q := fun y hy => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  simp only [pieceTerms, List.getElem_mapIdx]
  exact ZMod.val_lt _
/-- The rows under n read the values of an attempt over the panel P. -/
def Rows (p : Profile) (j : ℕ) (x : Nonces) (attempt a : ℕ) (P : List ℕ) (n : ℕ) (l : List (Array U32 8#usize)) : Prop :=
  l.length = x.fold.val ∧ ∀ v < n, ∀ f : ℕ → ℤ, low .Small 17 (∑ d ∈ range 8, ((nats (l[v]!).val).getD d 0 : ℤ) * f d) =
    centre (weightOver .Small p.terms P j ((attempt % valuesOf p * x.fold.val + v) / 4)) ((attempt % valuesOf p * x.fold.val + v) % 4) (scaleOf a)
      (elem .Small f)

variable [W : Fact Words64]
theorem rows_spec {g j wire} (p : Profile) (x : Nonces) (attempt a s : Usize) (w : commit.Weights) (l : alloc.vec.Vec (Array U32 8#usize))
    (h : Inputs g p j x attempt.val a.val w wire) (hs : s.val < p.terms.n.val) (hj : j ∈ panel p a.val s.val) (hl : l.val.length = x.fold.val) :
    commit.piece_loop0 x ⟨0#usize, x.fold⟩ p attempt a s w l ⦃ w' r => w' = w ∧ Rows p j x attempt.val a.val (panel p a.val s.val) x.fold.val r.val ⦄ := by
  have big := Calls.wide
  have sl := (sizes h.row).slots
  have val := h.value
  have lu := h.weights.1
  have hu := (h.weights.2.2 _ hs hj).1
  have lv : (w.ring.val[s.val]!).val.length = p.terms.slots.val := by simpa using elems_length hu
  unfold commit.piece_loop0
  refine index_loop _ (fun n (r : alloc.vec.Vec (Array U32 8#usize)) => Rows p j x attempt.val a.val (panel p a.val s.val) n r.val) _ _ _ _ (by simp)
    ⟨hl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · intro v it it' r hv nx ⟨lr, hr⟩
    simp only [commit.piece_loop0.body, nx, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (values_spec p h.row) fun V hV => ?_
    have : valuesOf p = 4 * p.terms.slots.val := rfl
    rw [Nat.succ_mul] at val
    step as ⟨m, hm⟩
    rw [hV] at hm
    have : m.val * x.fold.val ≤ 68 := by rw [hm]; omega
    step as ⟨m', hm'⟩
    rw [hm] at hm'
    step as ⟨z, hz⟩
    step as ⟨u, eu⟩
    obtain rfl : u = w.ring.val[s.val]! := by rw [eu, getElem!_pos]
    step as ⟨k, hk⟩
    step as ⟨y, ey⟩
    step as ⟨b, hb⟩
    refine spec_bind (scales_spec a h.part) fun c hc => ?_
    have hy := elems_at hu (i := k.val) (by simp; omega)
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range, getElem!_pos _ k.val (by omega), ← ey] at hy
    refine spec_bind (reader_spec y _ b c hy (by omega)) fun o ho => ?_
    step as ⟨_, back, _, hb'⟩
    refine ⟨_, rfl, by simp [hb', lr], fun e he f => ?_⟩
    rw [hb', alloc.vec.Vec.set_val_eq]
    by_cases c : e = v.val
    · rw [c, show (r.val.set v.val o)[v.val]! = o by simp_lists, ho, hk, hb, hc, hz, hm']
    · rw [show (r.val.set v.val o)[e]! = r.val[e]! by simp_lists]; exact hr e (by omega) f
  · intro it it' r nx hr
    simp only [commit.piece_loop0.body, nx, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, rfl, hr⟩

theorem piece_spec {g j N} (p : Profile) (x : Nonces) (attempt a k s : Usize) (w : commit.Weights) (wire : Slice U32) (drawn : Slice I64)
    (out : alloc.vec.Vec U32) (h : Inputs g p j x attempt.val a.val w wire.val) (hN : Drawn drawn.val N) (hk : k.val < p.terms.n.val)
    (hs : s.val = (attempt.val + k.val) % p.terms.n.val) (hj : j ∈ panel p a.val (attempt.val + k.val))
    (ho : out.val.length + (placesOf p a.val k.val).length ≤ drawn.val.length) : commit.piece p (x, attempt, a) (k, s) (w, wire, drawn) out ⦃ r =>
      nats r.val = nats out.val ++ pieceTerms g p j x attempt.val a.val N k.val out.val.length ⦄ := by
  have big := Calls.wide
  have sl := (sizes h.row).slots
  have ha := h.part
  have fold := h.fold
  have small := h.small
  have pos : 0 < x.fold.val := by omega
  have c := cut_succ p a.val k.val
  have t := cut_top a.val (show k.val + 1 ≤ p.terms.n.val by omega)
  have dl := drawn.property
  have lt : s.val < p.terms.n.val := hs ▸ Nat.mod_lt _ (by omega)
  have eP : panel p a.val s.val = panel p a.val (attempt.val + k.val) := by rw [hs, panel_mod]
  have both : profile.BOTH.val = 2816 := by unfold profile.BOTH; rfl
  unfold commit.piece
  refine spec_bind (piece_at p a k h.row ha hk) fun ⟨u, v⟩ ⟨hu, hv⟩ => ?_
  refine spec_bind (values_spec p h.row) fun V hV => ?_
  have : valuesOf p = 4 * p.terms.slots.val := rfl
  step as ⟨A, hA⟩
  rw [hV] at hA
  have : A.val ≤ 144 := hA.trans_le ((Nat.div_le_self ..).trans small.le)
  have : profile.BOTH.val * A.val ≤ 2816 * 144 := by rw [both]; omega
  step as ⟨i2, h2⟩
  rw [show Array.index_usize profile.PLACES 0#usize = ok 1280#usize by unfold profile.PLACES; rfl, bind_tc_ok]
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step as ⟨lane, hl⟩
  step as ⟨run, hr⟩
  have zeros : alloc.vec.from_elem (core.clone.CloneArray 8#usize core.clone.CloneU32) (Array.repeat 8#usize 0#u32) x.fold
      ⦃ v => v.val.length = x.fold.val ⦄ := by
    have : (core.clone.CloneArray 8#usize core.clone.CloneU32).clone (Array.repeat 8#usize 0#u32) = ok (Array.repeat 8#usize 0#u32) := by
      obtain ⟨r, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32 (Array.repeat 8#usize 0#u32) fun _ _ => rfl)
      exact e
    step as ⟨v, hv⟩
    simp [hv]
  refine spec_bind zeros fun l ll => ?_
  refine spec_bind (rows_spec p x attempt a s w l h lt (eP ▸ hj) ll) ?_
  rintro ⟨_, rows⟩ ⟨rfl, lr, er⟩
  rw [eP] at er
  obtain ⟨hx, px, cx⟩ := h.points
  have hw := (h.weights.2.2 _ lt (eP ▸ hj)).2
  have lw := h.weights.2.1
  rw [eP] at hw
  rw [both, hA] at h2
  have el : lane.val = (2816 * (attempt.val / valuesOf p) + 1280 * a.val) / x.fold.val := by rw [hl, h5, h2, h4, Nat.mul_comm a.val]
  rw [placesOf_length] at ho
  let F (d : ℕ) : ℕ := ((rounding 17 (centreAt p j x attempt.val a.val (panel p a.val (attempt.val + k.val)) (u.val + d)) (N (out.val.length + d)) : Fq) +
    maskAt g p j x attempt.val a.val (panel p a.val (attempt.val + k.val)) (u.val + d)).val
  show commit.piece_loop1 _ _ _ _ _ _ _ _ _ _ _ _ ⦃ _ ⦄
  unfold commit.piece_loop1
  refine spec_mono (index_loop _ (fun i (r : alloc.vec.Vec U32) => u.val ≤ i ∧ nats r.val = nats out.val ++ (List.range (i - u.val)).map F)
    (fun r : alloc.vec.Vec U32 => nats r.val = nats out.val ++ (List.range (v.val - u.val)).map F) _ _ _ (by omega) ⟨le_rfl, by simp⟩ ?_ ?_) fun r hr => ?_
  · intro i it it' r hi nx ⟨lo, er'⟩
    have lr' : r.val.length = out.val.length + (i.val - u.val) := by simpa using congrArg List.length er'
    have hi' : i.val < places a.val := by omega
    have room : lane.val + i.val / 256 * run.val + i.val % run.val < x.x.count.val ∧ i.val % 256 / run.val < x.fold.val ∧ 0 < run.val ∧
        lane.val ≤ 2 ^ 20 ∧ run.val ≤ 256 := by
      rw [← hA] at cx el
      unfold places at hi'
      rcases fold with e | e | e | e | e <;> rw [e] at cx el hr ⊢ <;> rw [show run.val = _ from hr] <;> split at hi' <;> omega
    have far : i.val / 256 * run.val ≤ 6 * 256 := Nat.mul_le_mul (by have := places_le a.val; omega) room.2.2.2.2
    have := Nat.mod_lt i.val room.2.2.1
    simp only [commit.piece_loop1.body, nx, bind_tc_ok, uncurry_apply_pair]
    step as ⟨j1, e1⟩
    rw [← e1] at far
    step as ⟨j2, e2⟩
    step as ⟨j3, e3⟩
    step as ⟨j4, e4⟩
    step as ⟨j5, e5⟩
    step as ⟨j6, e6⟩
    step as ⟨j7, e7⟩
    rw [e6] at e7
    step as ⟨row, erow⟩
    have e5 : j5.val = lane.val + i.val / 256 * run.val + i.val % run.val := by rw [e5, e3, e2, e4, e1]
    refine spec_bind (read_spec x.x _ j5 row hx px (e5 ▸ room.1)) fun y hy => ?_
    rw [erow, ← getElem!_pos, er _ (e7 ▸ room.2.1)] at hy
    step as ⟨L, hL⟩
    refine spec_bind (masked_spec (g := g) (j := j) (x := x) (attempt := attempt.val) (P := panel p a.val (attempt.val + k.val)) p a i L.deref wire h.row ha
      (by rwa [deref_val, hL, ← getElem!_pos]) h.wire hi') fun m ⟨m1, m2⟩ => ?_
    step as ⟨d, hd⟩
    have ed : d.val = N (out.val.length + (i.val - u.val)) := by rw [← lr', ← hN.1 _ (by omega), hd, getElem!_pos]; rfl
    refine spec_bind (rounded_spec y d (ed ▸ hN.2 _)) fun z ⟨z1, z2⟩ => ?_
    refine spec_bind (Refine.Mldsa.add_spec z m z1 m1) fun o ⟨o1, o2⟩ => ?_
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [hr', nats_append, er', show i.val + 1 - u.val = i.val - u.val + 1 by omega, List.range_succ, List.map_append, List.append_assoc]
    congr 2
    show [o.val] = [_]
    congr 1
    have ec : y.val % 2 ^ 17 = centreAt p j x attempt.val a.val (panel p a.val (attempt.val + k.val)) i.val := by
      simp only [hy, centreAt, Grid.point, Nat.zero_mul, Nat.zero_add, e5, e7, el, hr]
    simp only [F]
    rw [show u.val + (i.val - u.val) = i.val by omega, ← ec, ← ed, ← z2, ← m2]
    exact (ZMod.val_cast_of_lt o1).symm.trans (congrArg ZMod.val o2)
  · intro it it' r nx hr
    simp only [commit.piece_loop1.body, nx, bind_tc_ok, spec_ok]
    exact ⟨r, rfl, hr.2⟩
  · rw [hr]
    congr 1
    refine List.ext_getElem (by rw [pieceTerms_length, placesOf_length]; simp [hu, hv]) fun i _ _ => ?_
    simp [pieceTerms, placesOf, F, hu]

end Refine.FrazilLarge.Commit
