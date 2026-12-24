import Refine.RimeEarned.Proof.Pieces.Shares.All
/-! # Shares::new -/
noncomputable section
namespace Refine.RimeEarned.Pieces
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open Signed Sh
variable {i : ℕ} {sx : shares.Shares} {salt seeds : Bytes}
namespace Sh
section
omit [rime_earned.Ext]
theorem every_held {L : List Parties} {f : ℕ → Option (ℕ → ℤ)} (h : ∀ m ∈ holding L [i], (f m).isSome) :
    ∃ X, every L.length (fun m => if m ∈ holding L [i] then f m else some 0) = some X ∧ ∀ m ∈ holding L [i], f m = some (X m) := by
  refine ⟨_, if_pos fun m _ => ?_, fun m hm => ?_⟩
  · dsimp only
    split_ifs with c
    exacts [h m c, rfl]
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h m hm)
    simp only [if_pos hm, hy, Option.getD_some]
theorem every_fails {L : List Parties} {f : ℕ → Option (ℕ → ℤ)} (h : ¬ ∀ m ∈ holding L [i], (f m).isSome) :
    every L.length (fun m => if m ∈ holding L [i] then f m else some 0) = none :=
  if_neg fun c => h fun m hm => by simpa only [if_pos hm] using c m (mem_holding.1 hm).1
theorem all_drawn : (∀ a < (setsOf ρ i).length, (drawOf φ ρ i salt seeds a).isSome) ↔
    (∀ m ∈ ρ.held i, (piece φ ρ (seedAt ρ i seeds m) salt m).isSome) ∧ ∀ n ∈ ρ.own i, (noise φ ρ (seedAt ρ i seeds) salt n).isSome := by
  rw [setsOf_length]
  refine ⟨fun h => ⟨fun m hm => ?_, fun n hn => ?_⟩, fun h a ha => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hm
    have := h a (by omega)
    rwa [drawOf, if_pos ha, getElem!_pos (ρ.held i) a ha] at this
  · obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hn
    have := h ((ρ.held i).length + a) (by omega)
    rwa [drawOf, if_neg (by omega), Nat.add_sub_cancel_left, getElem!_pos (ρ.own i) a ha] at this
  · unfold drawOf
    split_ifs with c
    exacts [h.1 _ (get_mem c), h.2 _ (get_mem (by omega))]
/-- The vectors of s are the draws. -/
def Drawn (φ : Fns) (ρ : Row) (i : ℕ) (salt seeds : Bytes) (s : Shares) : Prop :=
  (∀ m ∈ ρ.held i, piece φ ρ (seedAt ρ i seeds m) salt m = some (s.piece m)) ∧
    ∀ n ∈ ρ.own i, noise φ ρ (seedAt ρ i seeds) salt n = some (s.noise n)
theorem Drawn.at {s} (h : Drawn φ ρ i salt seeds s) {a} (ha : a < (setsOf ρ i).length) :
    drawOf φ ρ i salt seeds a = some (s.vectors ρ i)[a]! := by
  rw [setsOf_length] at ha
  rw [drawOf, Shares.vectors, both_at _ _ _ _ ha]
  split_ifs with c
  exacts [h.1 _ (get_mem c), h.2 _ (get_mem (by omega))]
theorem Drawn.digests {s} (h : Drawn φ ρ i salt seeds s) : (List.range (setsOf ρ i).length).flatMap
    (fun a => digestOf φ ρ ((drawOf φ ρ i salt seeds a).getD 0)) = (s.vectors ρ i).flatMap (digestOf φ ρ) := by
  have l : (s.vectors ρ i).length = (setsOf ρ i).length := by simp [Shares.vectors, setsOf]
  have e : s.vectors ρ i = (List.range (setsOf ρ i).length).map fun a => (drawOf φ ρ i salt seeds a).getD 0 :=
    List.ext_getElem (by simp [l]) fun a h1 _ => by
      rw [List.getElem_map, List.getElem_range, h.at (l ▸ h1), Option.getD_some, getElem!_pos (s.vectors ρ i) a h1]
  rw [e, List.flatMap_map]
theorem Drawn.range {s d v} (h : Drawn φ ρ i salt seeds s) (A : AllDrawn φ ρ i salt seeds (setsOf ρ i).length d v) :
    (∀ m ∈ ρ.held i, Within (256 * (ρ.l + ρ.k)) (1024 * units ρ) (s.piece m)) ∧
      ∀ n ∈ ρ.own i, Within (256 * (ρ.l + ρ.k)) (2 ^ 19) (s.noise n) := by
  refine ⟨fun m hm => ?_, fun n hn => ?_⟩
  · obtain ⟨a, ha, e⟩ := List.getElem_of_mem hm
    have := (A.2 a (by rw [setsOf_length]; omega)).1
    rwa [boundOf, if_pos ha, drawOf, if_pos ha, getElem!_pos (ρ.held i) a ha, e, h.1 m hm] at this
  · obtain ⟨a, ha, e⟩ := List.getElem_of_mem hn
    have := (A.2 ((ρ.held i).length + a) (by rw [setsOf_length]; omega)).1
    rwa [boundOf, if_neg (by omega), drawOf, if_neg (by omega), Nat.add_sub_cancel_left, getElem!_pos (ρ.own i) a ha, e, h.2 n hn] at this
end
theorem vector_spec (C : Computes φ) (hx : IsRow x ρ) (h : Laid φ sx ρ i salt seeds) {s} (D : Drawn φ ρ i salt seeds s)
    (K : Kept φ ρ i salt seeds (setsOf ρ i).length sx.kept.val) (a : Usize) (out : Slice SignedPoly)
    (ha : a.val < (setsOf ρ i).length) (ho : out.val.length = ρ.l + ρ.k) :
    shares.Shares.vector sx x a out ⦃ b w => b = true ∧ Holds (ρ.l + ρ.k) w.val (s.vectors ρ i)[a.val]! ⦄ := by
  refine spec_mono (vector_drew C hx h K a out ha ho) fun ⟨b, w⟩ ⟨w1, X, w2, _, w4⟩ => ?_
  rw [D.at ha] at w1 w4
  exact ⟨w1.2 fun _ => rfl, w2.congr (w4 _ rfl)⟩
omit [rime_earned.Ext] in
theorem pair_length (gid : Bytes) (i l : ℕ) (x : Bytes) : (φ.H "pair" [gid, le 2 (min i l), le 2 (max i l), x] 32).length = 32 := by
  simp [Fns.H]
theorem derive_spec (C : Computes φ) (h : IsRow gx.row ρ) (salt) (i : U16) (hi : 1 ≤ i.val ∧ i.val ≤ ρ.N) (seeds : Slice U8)
    (hs : seeds.length = 32 * (ρ.held i.val).length) : shares.Shares.derive gx salt i seeds ⦃ y =>
      Laid φ y ρ i.val (bytes salt.val) (bytes seeds.val) ∧ y.i = i ∧
      bytes y.own.val = φ.H "own" [bytes gx.gid.val, le 2 i.val, bytes seeds.val] 32 ∧
      bytes y.pairs.val = (List.range' 1 ρ.N).flatMap fun l => φ.H "pair" [bytes gx.gid.val, le 2 (min i.val l), le 2 (max i.val l),
        common ρ (seedAt ρ i.val (bytes seeds.val)) [i.val, l]] 32 ⦄ := by
  have hs : seeds.val.length = 32 * (ρ.held i.val).length := hs
  have hN := h.counted.N
  have n1 := h.counted.holders.2 i.val
  have n2 := h.counted.groups.2 i.val
  obtain ⟨b1, b2⟩ := setsOf_le (i := i.val) h.1
  have eN := h.n
  have := @usize_big
  unfold shares.Shares.derive
  refine spec_bind (holders_spec h) fun H hH => spec_bind (groups_spec h) fun G hG => ?_
  refine spec_bind (one_spec i (by omega)) fun o ho => spec_bind (holding_spec _ (by simpa using hH) ho.1) fun mine hm => ?_
  refine spec_bind (one_spec i (by omega)) fun o' ho' => spec_bind (holding_spec _ (by simpa using hG) ho'.1) fun own hw => ?_
  change _ = ρ.held i.val at hm
  change _ = ρ.own i.val at hw
  have lm : mine.val.length = (ρ.held i.val).length := by rw [← hm]; simp
  have lw : own.val.length = (ρ.own i.val).length := by rw [← hw]; simp
  refine spec_bind (pick_spec _ _ (L := ρ.holders) (by simpa using hH) (by rw [deref_val, hm]; exact fun m c => (of_held c).1)) fun v hv => ?_
  refine spec_bind (pick_spec _ _ (L := ρ.groups) (by simpa using hG) (by rw [deref_val, hw]; exact fun m c => (of_own c).1)) fun v' hv' => ?_
  rw [deref_val, hm] at hv
  rw [deref_val, hw] at hv'
  have lv := hv.length_eq; have lv' := hv'.length_eq
  rw [List.length_map] at lv lv'
  refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by simp; omega)) fun sets1 e1 => ?_
  refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by simp; omega)) fun places1 e2 => ?_
  rw [deref_val] at e1 e2
  have S : AreSets sets1.val (setsOf ρ i.val) := e1 ▸ List.rel_append hv hv'
  have P : nats places1.val = ρ.held i.val ++ ρ.own i.val := by rw [e2, nats_append, hm, hw]
  have ls := S.length_eq
  have lp : places1.val.length = sets1.val.length := by rw [← nats_length, P, ls, setsOf_length, List.length_append]
  refine spec_bind (Usize.mul_spec (by simp; omega)) fun i4 _ => ?_
  simp only [wipe.Wiped.new, lift, bind_tc_ok]
  refine spec_bind (shapes_spec h) fun sh hsh => ?_
  refine spec_bind (h_spec _ "own" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by simp [l0]; omega)) fun f1 ⟨k1, l1⟩ => ?_
  have l1 : f1.input.length = 72 := by rw [l1, l0]; simp
  refine spec_bind (word_spec k1 _ (by omega)) fun f2 ⟨k2, l2⟩ => ?_
  refine spec_bind (part_spec k2 _ (by simp only [Slice.length]; omega)) fun f3 ⟨k3, _⟩ => spec_bind (secret_spec C k3 _) fun key hkey => ?_
  step as ⟨i9, h9⟩
  refine spec_bind (extend_spec _ _ (by simp)) fun v4 e4 => ?_
  rw [with_capacity_val, List.nil_append] at e4
  have eh : mine.len.val = (ρ.held i.val).length := by simp [lm]
  refine spec_bind (derive_groups_spec (i := i.val) C h _ S eh (by rw [e4, hs])) ?_
  rintro _ ⟨u, rfl, hu⟩
  dsimp only at hu
  rw [e4] at hu
  have lb : (bytes seeds.val).length = 32 * (ρ.held i.val).length := by rw [Rust.bytes_length, hs]
  refine spec_mono (derive_pairs_spec (i := i.val) C h _ gx.gid ⟨rfl, hi⟩ S eh hu lb rfl) ?_
  rintro _ ⟨w, rfl, hp⟩
  exact ⟨⟨⟨S, eh⟩, P, ⟨hu, lb⟩, rfl, hsh⟩, rfl, by dsimp only; rw [hkey, Array.val_to_slice]; rfl, hp⟩
theorem shares_spec (C : Computes φ) (h : IsRow gx.row ρ) (salt) (i : U16) (hi : 1 ≤ i.val ∧ i.val ≤ ρ.N) (seed) (seeds : Slice U8)
    (hs : seeds.length = 32 * (ρ.held i.val).length) : shares.Shares.new gx salt i seed seeds ⦃ (Gives (fun r s =>
      IsShares r.1 gx.row gx.gid ρ i.val s ∧ bytes r.2.val = s.drawn φ ρ i.val (bytes seed.val) (bytes gx.gid.val)) ·
      (shares φ ρ (bytes gx.gid.val) (bytes salt.val) i.val (bytes seeds.val))) ⦄ := by
  have hN := h.counted.N
  obtain ⟨b1, b2⟩ := setsOf_le (i := i.val) h.1
  have := @usize_big
  obtain ⟨y, ey, L, yi, hkey, hp⟩ := spec_imp_exists (derive_spec C h salt i hi seeds hs)
  have lw : y.pairs.val.length = 32 * ρ.N := by
    rw [← Rust.bytes_length, hp, flat_length fun _ => pair_length _ _ _ _, List.length_range']
  unfold shares.Shares.new
  rw [ey, bind_tc_ok]
  refine spec_bind (keep_all_spec C h L) ?_
  rintro ⟨g1, _⟩ ⟨kept, rfl, K, hg1⟩
  obtain ⟨a1, a2, a3⟩ := L.length
  have kb : kept.val.length ≤ 2 ^ 11 := by
    rw [K.1]; split_ifs with z
    · omega
    · obtain ⟨-, -, -, c1, c2, -⟩ := h.counted.small z
      have := b2 z
      rw [c1, c2]; omega
  obtain ⟨mark, em, -⟩ := spec_imp_exists (held_returns C y h.first kept.deref (a2.trans a1.symm) (by omega) (by omega) (by omega)
    (by rw [deref_val]; exact kb))
  simp only [core.hint.black_box, bind_tc_ok, ey]
  show (shares.Shares.impl.held y gx kept.deref >>= _) ⦃ _ ⦄
  obtain ⟨tiny, et⟩ := brief_returns C y h.first (by omega)
  rw [em, bind_tc_ok, et, bind_tc_ok]
  have L' : Laid φ { y with kept := kept, «seal» := mark, short := tiny } ρ i.val (bytes salt.val) (bytes seeds.val) :=
    ⟨L.sets, L.places, L.keys, L.salted, L.shapes⟩
  refine spec_bind (digests_spec C h L' K) ?_
  rintro ⟨d, g2⟩ ⟨ld, hg2, A⟩
  dsimp only at hg1 ld hg2 A
  show (if g1 = true then if g2 = true then _ else _ else _) ⦃ _ ⦄
  by_cases all : ∀ a < (setsOf ρ i.val).length, (drawOf φ ρ i.val (bytes salt.val) (bytes seeds.val) a).isSome
  swap
  · have e : shares φ ρ (bytes gx.gid.val) (bytes salt.val) i.val (bytes seeds.val) = .error .fault := by
      rw [all_drawn] at all
      unfold shares Row.held Row.own
      dsimp only
      by_cases c : ∀ m ∈ ρ.held i.val, (piece φ ρ (seedAt ρ i.val (bytes seeds.val) m) (bytes salt.val) m).isSome
      · obtain ⟨X, x1, -⟩ := every_held c
        erw [x1, every_fails fun d => all ⟨c, d⟩]
        rfl
      · erw [every_fails c]
        rfl
    rw [e]
    split_ifs with c1 c2
    · exact absurd (if z : ρ.nc = 0 then hg2.1 c2 z else hg1.1 c1 z) all
    all_goals exact (spec_ok _).2 rfl
  rw [if_pos (hg1.2 fun _ => all), if_pos (hg2.2 fun _ => all)]
  have sealed : shares.Shares.impl.held { y with kept := kept, «seal» := mark, short := tiny } gx kept.deref = ok mark := em
  rw [holds_of (sx := { y with kept := kept, «seal» := mark, short := tiny }) sealed, bind_tc_ok, if_pos rfl]
  replace A := A all
  rw [all_drawn] at all
  obtain ⟨X, x1, x2⟩ := every_held all.1
  obtain ⟨Y, y1, y2⟩ := every_held all.2
  unfold shares Row.held Row.own
  dsimp only
  erw [x1, y1]
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_spec _ "drawn" (by rw [Array.val_to_slice]; decide) (by simp)) fun f4 ⟨q0, m0⟩ => ?_
  refine spec_bind (part_spec q0 _ (by simp [m0]; omega)) fun f5 ⟨q1, m1⟩ => ?_
  have m1 : f5.input.length = 72 := by rw [m1, m0]; simp
  refine spec_bind (word_spec q1 _ (by omega)) fun f6 ⟨q2, m2⟩ => ?_
  refine spec_bind (part_spec q2 _ (by rw [m2, m1]; simp; omega)) fun f7 ⟨q3, m3⟩ => ?_
  have m3 : f7.input.length = 154 := by rw [m3, m2, m1]; simp
  refine spec_bind (part_spec q3 _ (by simp only [Slice.length, deref_val]; omega)) fun f8 ⟨q4, _⟩ => ?_
  refine spec_bind (secret_spec C q4 _) fun r hr => (spec_ok _).2 ?_
  let s : Shares := ⟨X, Y, φ.H "own" [bytes gx.gid.val, le 2 i.val, bytes seeds.val] 32, fun l => φ.H "pair"
    [bytes gx.gid.val, le 2 (min i.val l), le 2 (max i.val l), common ρ (seedAt ρ i.val (bytes seeds.val)) [i.val, l]] 32⟩
  have D : Drawn φ ρ i.val (bytes salt.val) (bytes seeds.val) s := ⟨x2, y2⟩
  show IsShares { y with kept := kept, «seal» := mark, short := tiny } gx.row gx.gid ρ i.val s ∧ bytes r.val = s.drawn ..
  refine ⟨⟨⟨congrArg _ yi, hi⟩, L.sets, ⟨hkey, hp, fun _ => pair_length _ _ _ _⟩, vector_spec C h L' D K, D.range A,
    fun _ e e' => (held_congr _ _ e e').trans sealed, fun _ e e' => (brief_congr _ e e').trans et⟩, ?_⟩
  rw [hr, deref_val, A.1, D.digests, Array.val_to_slice, Array.val_to_slice]; rfl
end Sh
end Refine.RimeEarned.Pieces
