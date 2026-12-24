import Refine.ChainBoard.Proof.FormBase
import Refine.ChainBoard.Proof.Tests

/-! # The readers of a stored post and of a party's place -/

namespace Refine.ChainBoard.Proof
open Spec Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow chain_prepared Refine.Seed Finset Rust Classical

/-- The bytes of a show, and of a set as it is stored. -/
def showBytes (o : Option (U32 × Array U8 48#usize)) : Bytes :=
  flagged (fun x => be 4 x.1 ++ Log.bytesOf x.2) (o.map fun x => (x.1.val, dig x.2))
def setBytes' (x : U128) : Bytes := (bitmap (parties x)).reverse

theorem set_length (x : U128) : (setBytes' x).length = 16 := by simp [setBytes']
theorem set_inj {x y : U128} (e : setBytes' x = setBytes' y) : x = y := bitmap_inj (List.reverse_injective e)
theorem show_le (o) : (showBytes o).length ≤ 53 := by cases o <;> simp [showBytes, flagged]

theorem place_bytes (y : board.Place) : (place y).bytes =
    postBytes y.post ++ (setBytes' y.heads ++ (setBytes' y.owed ++ (showBytes y.show ++ setBytes' y.bundles))) := by
  simp [Place.bytes, place, post, postBytes, setBytes', showBytes]

theorem place_le (y : board.Place) : (place y).bytes.length ≤ 154 := by
  have := show_le y.show
  simp only [place_bytes, List.length_append, postBytes_length, set_length]; omega

theorem place_parts {b : Slice U8} {a : ℕ} (y : board.Place) : (place y).bytes <+: rest b a ↔
    postBytes y.post <+: rest b a ∧ setBytes' y.heads <+: rest b (a + 53) ∧ setBytes' y.owed <+: rest b (a + 69) ∧
      showBytes y.show <+: rest b (a + 85) ∧ setBytes' y.bundles <+: rest b (a + 85 + (showBytes y.show).length) := by
  simp only [place_bytes, prefix_split, postBytes_length, set_length, Nat.add_assoc]
  simp only [← Nat.add_assoc]

theorem clash {l x y : Bytes} {u v : ℕ} (hx : u :: x <+: l) (hy : v :: y <+: l) : u = v := by
  obtain ⟨_, rfl⟩ := hx
  exact ((List.cons_prefix_cons.1 hy).1).symm

theorem stored_place (hw : Wide) (b : Slice U8) (a : Usize) (h : a.val ≤ b.val.length) (small : a.val ≤ 2 ^ 40) :
    form.place b a ⦃ Reads (fun y => (place y).bytes) (fun _ => True) b a.val ⦄ := by
  have k1 := consts.1
  have five : (5#usize).val = 5 := rfl
  have four : (4#usize).val = 4 := rfl
  have one : (1#usize).val = 1 := rfl
  have n16 : (16#usize).val = 16 := rfl
  have n32 : (32#usize).val = 32 := rfl
  have none' : (∀ y : board.Place, ¬ (place y).bytes <+: rest b a.val) →
      Reads (fun y => (place y).bytes) (fun _ => True) b a.val none :=
    fun k => ⟨by simp, fun y _ hy => absurd hy (k y)⟩
  unfold form.place
  refine spec_bind (uadd hw (by omega)) fun i hi => spec_bind (uadd hw (by omega)) fun i1 h1 => ?_
  refine spec_bind (uadd hw (by omega)) fun s hs => spec_bind (uadd hw (by omega)) fun i2 h2 => ?_
  refine spec_bind (uadd hw (by omega)) fun i3 h3 => spec_bind (left_spec b a i3 h) fun y hy => ?_
  have es : s.val = a.val + 85 := by omega
  split_ifs with k
  swap
  · refine ret (none' fun y hy' => k (hy.2 ?_))
    have := prefix_le ((place_parts y).1 hy').2.2.1
    rw [set_length] at this; omega
  have l := hy.1 k
  refine spec_bind (uadd hw (by omega)) fun i4 h4 => spec_bind (flag_spec b s i4 (by omega)) fun o ⟨f0, f1⟩ => ?_
  rw [es] at f0 f1
  cases o with
  | none =>
    simp only [branch_none, bind_tc_ok, from_residual_eq]
    refine ret (none' fun y hy' => ?_)
    have p := ((place_parts y).1 hy').2.2.2.1
    cases e : y.show with
    | none => rw [e] at p; cases f0.2 p
    | some z =>
      rw [e] at p
      have := prefix_le p
      simp only [showBytes, Option.map_some, flagged, List.length_cons, List.length_append, be_length,
        digest_length] at this p
      cases f1.2 ⟨(prefix_cons.1 p).1, by omega⟩
  | some f =>
    simp only [branch_some, bind_tc_ok]
    refine cut (fun x : Option (U32 × Array U8 48#usize) × Usize => showBytes x.1 <+: rest b (a.val + 85) ∧
      x.2.val = a.val + 85 + (showBytes x.1).length ∧ x.2.val ≤ b.val.length ∧
      ∀ z, showBytes z <+: rest b (a.val + 85) → z = x.1) ?_ ?_
    · cases f
      · have p := f0.1 rfl
        have := prefix_le p
        simp only [Bool.false_eq_true, if_false]
        refine spec_bind (uadd hw (by omega)) fun i5 h5 => ret ⟨p, ?_, ?_, fun z hz => ?_⟩
        · show i5.val = _ + 1; omega
        · simp at this; show i5.val ≤ _; omega
        · cases z
          · rfl
          · cases clash p hz
      · obtain ⟨p, q⟩ := f1.1 rfl
        simp only [if_true, lift, bind_tc_ok]
        refine spec_bind (uadd hw (by omega)) fun i5 h5 => spec_bind (fixed_spec 4#usize b i5 (by omega)) fun z hz => ?_
        refine spec_bind (uadd hw (by omega)) fun i6 h6 => spec_bind (digest_at_prefix b i6 (by omega)) fun d hd => ?_
        refine spec_bind (uadd hw (by omega)) fun i7 h7 => spec_bind (uadd hw (by omega)) fun i8 h8 => ?_
        rw [← from_be32, show i5.val = a.val + 85 + 1 by omega] at hz
        rw [show i6.val = a.val + 85 + 1 + 4 by omega] at hd
        refine ret ⟨?_, ?_, by dsimp only; omega, fun z' hz' => ?_⟩
        · exact prefix_cons.2 ⟨p, prefix_split.2 ⟨hz, by rwa [be_length]⟩⟩
        · simp only [showBytes, Option.map_some, flagged, List.length_cons, List.length_append, be_length, digest_length]
          omega
        · rcases z' with _ | ⟨u, v⟩
          · cases clash p hz'
          · obtain ⟨g1, g2⟩ := prefix_split.1 (prefix_cons.1 hz').2
            rw [be_length] at g2
            obtain rfl : u = _ := be32_inj (same g1 hz (by simp))
            obtain rfl : v = _ := dig_inj (bytesOf_inj (same g2 hd (by simp)))
            rfl
    rintro ⟨sh, next⟩ ⟨p, en, ln, uniq⟩
    dsimp only at p en ln uniq
    simp only [uncurry_apply_pair]
    refine spec_bind (left_spec b next _ ln) fun y1 hy1 => ?_
    split_ifs with k2
    swap
    · refine ret (none' fun y hy' => k2 (hy1.2 ?_))
      obtain ⟨-, -, -, g1, g2⟩ := (place_parts y).1 hy'
      have := prefix_le g2
      rw [set_length, uniq _ g1] at this; omega
    have l2 := hy1.1 k2
    step as ⟨i5, h5⟩
    refine spec_bind (wide_at b i5 (by omega)) fun heads hh => ?_
    step as ⟨i6, h6⟩
    refine spec_bind (wide_at b i6 (by omega)) fun owed ho => spec_bind (post_at b a (by omega)) fun po hp => ?_
    refine spec_bind (wide_at b next (by omega)) fun bs hb => spec_bind (plus b next _ l2) fun i8 h8 => ret ?_
    rw [show i5.val = a.val + 53 by omega] at hh
    rw [show i6.val = a.val + 69 by omega] at ho
    rw [en] at hb
    refine ⟨?_, fun y _ hy' => ?_⟩
    · rintro _ ⟨⟩
      refine ⟨trivial, (place_parts _).2 ⟨hp, hh, ho, p, hb⟩, ?_, by dsimp only; omega⟩
      simp only [place_bytes, List.length_append, postBytes_length, set_length]; omega
    · obtain ⟨g1, g2, g3, g4, g5⟩ := (place_parts y).1 hy'
      obtain ⟨y1, y2, y3, y4, y5⟩ := y
      dsimp only at g1 g2 g3 g4 g5
      obtain rfl := uniq _ g4
      obtain rfl := postBytes_inj (same g1 hp (by simp))
      obtain rfl := set_inj (same g2 hh (by simp [setBytes']))
      obtain rfl := set_inj (same g3 ho (by simp [setBytes']))
      obtain rfl := set_inj (same g5 hb (by simp [setBytes']))
      rfl

/-- The bytes of one party's step and post. -/
def partyBytes (x : U8 × Option board.Place) : Bytes := x.1.val :: flagged Place.bytes (x.2.map place)

theorem party_le (x) : (partyBytes x).length ≤ 156 := by
  rcases x with ⟨s, _ | y⟩
  · simp [partyBytes, flagged]
  · have := place_le y
    simp only [partyBytes, Option.map_some, flagged, List.length_cons]; omega

theorem stored_party (hw : Wide) (b : Slice U8) (a : Usize) (h : a.val ≤ b.val.length) (small : a.val ≤ 2 ^ 39) :
    form.party b a ⦃ r => Reads partyBytes (fun _ => True) b a.val (r.map fun t => ((t.1, t.2.1), t.2.2)) ⦄ := by
  have one : (1#usize).val = 1 := rfl
  have two : (2#usize).val = 2 := rfl
  have zero : (0#usize).val = 0 := rfl
  have none' : (∀ y, ¬ partyBytes y <+: rest b a.val) → Reads partyBytes (fun _ => True) b a.val none :=
    fun k => ⟨by simp, fun y _ hy => absurd hy (k y)⟩
  unfold form.party
  refine spec_bind (left_spec b a _ h) fun y hy => ?_
  split_ifs with k
  swap
  · refine ret (none' fun y hy' => k (hy.2 ?_))
    have := prefix_le hy'
    simp only [partyBytes, List.length_cons] at this; omega
  have l := hy.1 k
  have first : [b.val[a.val].val] <+: rest b a.val := one_prefix.2 ⟨by omega, rfl⟩
  have step : ∀ {s : U8} {z}, s.val :: z <+: rest b a.val → s = b.val[a.val] :=
    fun g => UScalar.eq_of_val_eq (clash g first)
  refine spec_bind (uadd hw (by omega)) fun i hi => spec_bind (flag_spec b i _ (by omega)) fun o ⟨f0, f1⟩ => ?_
  rw [show i.val = a.val + 1 by omega] at f0 f1
  rw [index_at b a (by omega)]
  rcases o with _ | _ | _
  · simp only [branch_none, bind_tc_ok, from_residual_eq]
    refine ret (none' ?_)
    rintro ⟨s, _ | y⟩ g
    · cases f0.2 (prefix_cons.1 g).2
    · have g := (prefix_cons.1 (prefix_cons.1 g).2).1
      have := prefix_le g
      cases f1.2 ⟨g, by simp at this; omega⟩
  · have p := f0.1 rfl
    have := prefix_le p
    simp only [branch_some, bind_tc_ok, Bool.false_eq_true, if_false]
    refine spec_bind (uadd hw (by omega)) fun i2 h2 => ret ⟨?_, ?_⟩
    · rintro _ ⟨⟩
      exact ⟨trivial, prefix_cons.2 ⟨first, p⟩, h2, by simp at this; dsimp only; omega⟩
    · rintro ⟨s, _ | y⟩ - g
      · obtain rfl : s = _ := step g
        rfl
      · cases clash p (prefix_cons.1 g).2
  · obtain ⟨p, q⟩ := f1.1 rfl
    simp only [branch_some, bind_tc_ok, if_true]
    refine spec_bind (uadd hw (by omega)) fun i1 h1 => ?_
    refine spec_bind (stored_place hw b i1 (by omega) (by omega)) fun o1 ⟨r1, r2⟩ => ?_
    rw [show i1.val = a.val + 1 + 1 by omega] at r1 r2
    have back : ∀ s z, partyBytes (s, z) <+: rest b a.val → ∃ y, z = some y ∧ o1.map (·.1) = some y := by
      rintro s (_ | y) g
      · cases clash p (prefix_cons.1 g).2
      · exact ⟨y, rfl, r2 y trivial (prefix_cons.1 (prefix_cons.1 g).2).2⟩
    rcases o1 with _ | ⟨y, e⟩
    · simp only [branch_none, bind_tc_ok, from_residual_eq]
      refine ret (none' fun ⟨s, z⟩ g => ?_)
      obtain ⟨_, -, c⟩ := back s z g
      cases c
    · obtain ⟨-, g1, g2, g3⟩ := r1 _ rfl
      simp only [branch_some, bind_tc_ok, uncurry_apply_pair]
      refine ret ⟨?_, ?_⟩
      · rintro _ ⟨⟩
        refine ⟨trivial, prefix_cons.2 ⟨first, prefix_cons.2 ⟨p, g1⟩⟩, ?_, g3⟩
        simp only [partyBytes, Option.map_some, flagged, List.length_cons]
        dsimp only at g2; omega
      · rintro ⟨s, z⟩ - g
        obtain ⟨_, rfl, c⟩ := back s z g
        cases c
        obtain rfl : s = _ := step g
        rfl

end Refine.ChainBoard.Proof
