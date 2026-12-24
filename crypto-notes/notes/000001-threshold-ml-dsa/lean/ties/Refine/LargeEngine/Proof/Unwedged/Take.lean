import Refine.LargeEngine.Proof.Unwedged.Mirror
import Refine.LargeEngine.Proof.Unwedged.Aim
/-! Both lists of a dealer at the coordinator. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Wedge
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open large_engine.text (Text)
open seed_engine (Abort)
open Calls Supply
open Gr (aget)
open Roots (set_same set_other sget vget vget' vmut vmut' bne_val eq_val)
variable {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) {ρ : Ring}

variable [L : Laws B ρ] (ne : ρ ≠ .Huge)
include L ne
theorem take_column_spec {tied : Slice Usize} {s words i c : Usize} (hi : i.val < s.val) (hl : s.val ≤ tied.val.length) (hs : s.val ≤ 256)
    {out : Planes Self (UScalar ty)} {g : Grid} (ho : Holds ρ out g) (hT : ∀ t < s.val, (nats tied.val).getD t 0 * coords ρ + c.val < g.planes)
    (hc : g.count = words.val) {src : Text} {l : Bits} (h : Reads src l) : wedge.take_column B (tied, s, words) (i, c) src out ⦃ r src' out' =>
      Took r src' (takeValues ρ (bitsOf ρ) (listedAt words.val s.val i.val) l) fun v => Holds ρ out' ⟨g.planes, g.count, fun r a => g.val r a +
        mirror ((nats tied.val).getD · 0) (coords ρ) s.val i.val c.val (fun a => (v.getD a 0 : ℕ)) r a⟩ ⦄ := by
  have le := listed_le (words := words.val) hi.le
  have caps := ho.caps
  unfold wedge.take_column
  simp only [L.ring, bind_tc_ok]
  step as ⟨w, hw⟩
  step as ⟨n, hn⟩
  step as ⟨b, hb⟩
  refine spec_bind (Calls.Text.take_all_spec B src l h 1#usize n b (hb ▸ width ρ) (by simp) (by omega)) fun ⟨r, src'⟩ ⟨h1, _⟩ => ?_
  rw [hb, hn, show (1#usize : Usize).val = 1 from rfl, takeGrid_one] at h1
  cases e : takeValues ρ (bitsOf ρ) (listedAt words.val s.val i.val) l <;> cases r <;> rw [e] at h1 <;> try exact h1.elim
  · cases h1
    simp [core.result.Result.Insts.CoreOpsTry.branch, Took,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨d, hd⟩
    rw [← hw] at hT ⊢
    exact spec_bind (deals_spec B ne hi hl hs hT ho rfl hc (one_plane h1.1 rfl) d hd) fun x hx => (spec_ok _).2 ⟨rfl, h1.2, hx⟩

theorem first_spec {tied : alloc.vec.Vec Usize} {s words w : Usize} (hw : w.val = coords ρ) (hl : s.val ≤ tied.val.length) (hs : s.val ≤ 256)
    (h1 : 1 ≤ s.val) {out : Planes Self (UScalar ty)} {planes : ℕ} (ho : Holds ρ out (.zero planes words.val))
    (hT : ∀ t < s.val, ((nats tied.val).getD t 0 + 1) * coords ρ ≤ planes) {src : Text} {l : Bits} (h : Reads src l) (e : Usize)
    (he : e.val = s.val * coords ρ) : wedge.take_loop0 B ⟨w, e⟩ words src s w tied out (.Ok ()) ⦃ src' out' r =>
      Took r src' (((List.range (s.val * coords ρ)).drop (coords ρ)).foldlM (init := (([] : List (List ℕ)), l)) fun x k =>
        (fun y => (x.1 ++ [y.1], y.2)) <$> takeValues ρ (bitsOf ρ) (listedAt words.val s.val (k / coords ρ)) x.2)
        fun v => Holds ρ out' (mirrored ((nats tied.val).getD · 0) planes (coords ρ) s.val words.val v) ⦄ := by
  have pos := coords_pos ρ
  unfold wedge.take_loop0
  refine index_loop _ (fun k (x : Text × Planes Self (UScalar ty) × _) => coords ρ ≤ k ∧
    Took x.2.2 x.1 (((List.range k).drop (coords ρ)).foldlM (init := (([] : List (List ℕ)), l)) fun x k =>
        (fun y => (x.1 ++ [y.1], y.2)) <$> takeValues ρ (bitsOf ρ) (listedAt words.val s.val (k / coords ρ)) x.2)
      fun v => v.length + coords ρ = k ∧ Holds ρ x.2.1 (mirrored ((nats tied.val).getD · 0) planes (coords ρ) s.val words.val v))
    _ _ _ _ (by rw [he, hw]; exact Nat.le_mul_of_pos_left _ h1) ⟨hw.ge, ?_⟩ ?_ ?_
  · rw [List.drop_of_length_le (by simp [hw])]
    exact ⟨rfl, h, by simp [hw], ho.congr_int rfl rfl fun c _ i _ => by simp [mirrored, scatter]⟩
  · rintro k it it' ⟨x, y, good⟩ hk nx ⟨p0, p⟩
    have hi : k.val / coords ρ < s.val := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
    have hc := Nat.mod_lt k.val pos
    simp only [wedge.take_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [List.range_succ, List.drop_append_of_le_length (by simpa), fold_push]
    revert p
    cases List.foldlM (m := Except Abort) _ _ _ <;> rintro p
    · cases p
      simp only [core.result.Result.is_ok, bind_tc_ok, Bool.false_eq_true, if_false]
      exact (spec_ok _).2 ⟨_, rfl, by omega, rfl⟩
    rename_i v
    obtain ⟨rfl, p1, p2, p3⟩ := p
    simp only [core.result.Result.is_ok, bind_tc_ok, if_true]
    step as ⟨i, e1⟩
    step as ⟨c, e2⟩
    rw [hw] at e1 e2
    refine spec_bind (take_column_spec B ne (tied := tied.deref) (i := i) (c := c) (by omega) (by simpa) hs p3 (fun t ht => ?_) rfl p1)
      fun ⟨r, x', y'⟩ q => (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
    · have := hT t ht
      rw [Nat.succ_mul] at this
      simp only [deref_val, mirrored, scatter]; omega
    simp only [← e1, Bind.bind, Except.bind, deref_val, uncurry'] at q ⊢
    revert q
    cases takeValues _ _ _ _ <;> rintro q
    · exact q
    · refine ⟨q.1, q.2.1, by simp; omega, q.2.2.congr_int rfl rfl fun r _ a _ => (mirrored_push _ _ _ _ _ (by omega) (by omega) ?_ r a).symm⟩
      rw [p2, e1, e2, Nat.div_add_mod']
  · rintro it it' ⟨x, y, good⟩ nx ⟨-, p⟩
    simp only [wedge.take_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [he] at p
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    revert p
    cases List.foldlM (m := Except Abort) _ _ _ <;> rintro p
    exacts [p, ⟨p.1, p.2.1, p.2.2.2⟩]
omit ne in
theorem second_spec {taken : alloc.vec.Vec Usize} {n words w bits : Usize} (hb : bits.val = bitsOf ρ) {out : Planes Self (UScalar ty)} {g : Grid}
    (ho : Holds ρ out g) (hc : g.count = words.val) {src : Text} {l : Bits} (h : Reads src l) (e : Usize) (he : n.val * w.val + e.val ≤ g.planes) :
    let rest := (List.range e.val).filter (· ∉ nats taken.val)
    wedge.take_loop1 B ⟨0#usize, e⟩ n words src w bits out (.Ok ()) taken ⦃ src' out' r => Took r src' (takeGrid ρ (bitsOf ρ) rest.length words.val l)
      fun v => Holds ρ out' (g.addScaled (scatter g.planes (rest.map (n.val * w.val + ·)) v) 1) ⦄ := by
  have caps := ho.caps
  have big := Calls.wide
  unfold wedge.take_loop1
  refine index_loop _ (fun k (x : Text × Planes Self (UScalar ty) × _) => let rest := (List.range k).filter (· ∉ nats taken.val)
    Took x.2.2 x.1 ((List.range rest.length).foldlM (init := (([] : List (List ℕ)), l)) fun x _ =>
        (fun y => (x.1 ++ [y.1], y.2)) <$> takeValues ρ (bitsOf ρ) words.val x.2) fun v => v.length = rest.length ∧
      Holds ρ x.2.1 (g.addScaled (scatter g.planes (rest.map (n.val * w.val + ·)) (.ofLists words.val v)) 1)) _ _ _ _ (by simp) ?_ ?_ ?_
  · exact ⟨rfl, h, rfl, ho.congr_int rfl rfl fun c _ i _ => by simp [scatter]⟩
  · rintro k it it' ⟨x, y, good⟩ hk nx p
    have mem : k ∈ taken.deref.val ↔ k.val ∈ nats taken.val := by simp [nats, ← eq_val]
    simp only [wedge.take_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair, contains_eq core.cmp.PartialEqUsize (fun _ _ => rfl), mem,
      decide_eq_true_eq, List.range_succ, List.filter_append]
    by_cases c : k.val ∈ nats taken.val
    · rw [List.filter_cons_of_neg (by simpa), List.filter_nil, List.append_nil]
      cases good <;> simp only [core.result.Result.is_ok, bind_tc_ok, if_pos c, if_true, Bool.false_eq_true, if_false] <;>
        exact (spec_ok _).2 ⟨_, rfl, p⟩
    rw [List.filter_cons_of_pos (by simpa), List.filter_nil, List.length_append, List.length_singleton, List.range_succ, fold_push]
    revert p
    dsimp only
    cases List.foldlM (m := Except Abort) _ _ _ <;> rintro p
    · cases p
      simp only [core.result.Result.is_ok, bind_tc_ok, Bool.false_eq_true, if_false]
      exact (spec_ok _).2 ⟨_, rfl, rfl⟩
    rename_i v
    obtain ⟨rfl, p1, p2, p3⟩ := p
    simp only [core.result.Result.is_ok, bind_tc_ok, if_true, if_neg c]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    refine spec_bind (Calls.Planes.plane_mut_spec B y _ p3 i2 (by simp; omega)) fun ⟨pl, back⟩ ⟨h1, h2⟩ => ?_
    refine spec_bind (Calls.Text.take_spec B x _ p1 pl 0#usize words bits (hb ▸ width ρ) (by omega) (by simpa [← hc] using h1.room) (by simp) h1.reduced)
      fun ⟨r, x', u⟩ ⟨_, q⟩ => (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [hb, Bind.bind, Except.bind] at q ⊢
    revert q
    cases takeValues _ _ _ _ <;> rintro q
    · exact q.1
    rename_i z
    refine ⟨q.1, q.2.1, by simp [p2], (back_add (d := fun i => (z.1.getD i 0 : ℕ)) h2 (h1.add q.2.2 (fun i hi => ?_) fun i hi _ => ?_)).congr_int rfl rfl
      fun r _ a _ => ?_⟩
    · rw [if_pos (by simpa [← hc] using hi)]; simp
    · rw [if_neg (by simpa [← hc] using hi)]
    · simp only [addScaled_val, List.map_append, List.map_singleton, scatter_push _ _ (p2.trans (List.length_map _).symm), e2, e1]; ring
  · rintro it it' ⟨x, y, good⟩ nx p
    simp only [wedge.take_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair, takeGrid]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    revert p
    dsimp only
    cases List.foldlM (m := Except Abort) _ _ _ <;> rintro p
    exacts [p, ⟨p.1, p.2.1, p.2.2.2⟩]
theorem take_spec (t : Terms) (κ : Kind) (j words : Usize) {src : Text} {l : Bits} (v : Valid t) (h : InUse t ρ κ) (hj : j.val < t.n.val)
    (hs : Serves t κ words.val) (hw : words.val < 2 ^ 40) (hl : Reads src l) : wedge.take B t (κ, j, words) src ⦃ r src' =>
      Matches (fun x y => Holds ρ x y.1 ∧ Reads src' y.2) r (takeWedge t ρ κ j.val words.val l) ⦄ := by
  have sz := sizes_facts v κ
  have le := coords_le ρ
  have big := Calls.wide
  have two := hs.2.1
  have b1 : (t.n.val + slotsOf t κ) * coords ρ ≤ 256 * 8 := Nat.mul_le_mul (by omega) le
  have b2 : perDeal t κ * coords ρ ≤ 256 * 8 := Nat.mul_le_mul (by omega) le
  have b3 := Nat.add_mul t.n.val (slotsOf t κ) (coords ρ)
  unfold wedge.take
  simp only [L.ring, bind_tc_ok]
  refine spec_bind (sizes_spec t κ v) fun ⟨d, s⟩ ⟨hd, es⟩ => ?_
  step as ⟨w, ew⟩
  step as ⟨bits, eb⟩
  step with tied_spec t κ v d j hd as ⟨tied, et⟩
  step as ⟨i, e0⟩
  step as ⟨i1, e1⟩
  refine spec_bind (Usize.mul_spec (by rw [e1, e0, ew]; omega)) fun i2 e2 => ?_
  rw [e1, e0, ew] at e2
  step with Calls.Planes.new_spec B i2 words as ⟨out, ho⟩
  refine spec_bind (Usize.mul_spec (by rw [es, ew]; omega)) fun i3 e3 => ?_
  rw [ew] at e3
  refine spec_bind (first_spec B ne ew (by rw [← nats_length, et, tied_length v κ hj, es]) (by omega) (by omega) ho (fun k hk => ?_) hl i3 e3)
    fun ⟨x, y, good⟩ p => ?_
  · rw [et, e2]
    exact Nat.mul_le_mul_right _ (by have := tied_at v κ hj (es ▸ hk); omega)
  simp only [uncurry', et, es, e2] at p
  simp only [takeWedge, Std.uncurry_apply_pair]
  revert p
  cases List.foldlM (m := Except Abort) _ _ _ <;> rintro p
  · cases p
    simp [core.result.Result.Insts.CoreOpsTry.branch, Matches, Bind.bind, Except.bind,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  obtain ⟨rfl, p1, p2⟩ := p
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  refine spec_bind (aim_spec B ne t κ j v h hj) fun ⟨m, taken⟩ ⟨_, ek⟩ => ?_
  simp only [Std.uncurry_apply_pair]
  step as ⟨i4, e4⟩
  refine spec_bind (Usize.mul_spec (by rw [e4, ew]; omega)) fun i5 e5 => ?_
  rw [e4, ew] at e5
  refine spec_bind (second_spec B eb p2 rfl p1 i5 (by rw [ew, e5, ← b3]; rfl)) fun ⟨x', y', good⟩ q => ?_
  simp only [uncurry', ek, e5, ew] at q
  simp only [Std.uncurry_apply_pair, ok_then, aimRest]
  revert q
  cases takeGrid _ _ _ _ _ <;> rintro q
  · cases q
    simp [core.result.Result.Insts.CoreOpsTry.branch, Matches, Bind.bind, Except.bind,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  obtain ⟨rfl, q1, q2⟩ := q
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok]
  exact And.intro q2 q1

end Refine.LargeEngine.Proof.Wedge
