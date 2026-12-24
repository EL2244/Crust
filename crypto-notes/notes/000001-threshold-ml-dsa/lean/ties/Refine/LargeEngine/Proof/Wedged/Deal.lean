import Refine.LargeEngine.Proof.Wedged.Drafts
import Refine.LargeEngine.Proof.Wedged.Draws
/-! The wedge at a party. -/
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
variable {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) {p : Pool} [L : Laws B p.ρ] (hp : p.Ok)

section
variable {ρ : Ring} [L' : Laws B ρ]
include L'
theorem lanes_spec {s words i e : Usize} (hi : i.val ≤ s.val) (hs : 0 < s.val) (he : e.val = upTo words.val s.val) (hw : words.val < 2 ^ 44)
    {v : alloc.vec.Vec (UScalar ty)} {f : ℕ → ℤ} (hv : Plane ρ words.val v.val f) {x : Planes Self (UScalar ty)}
    (hx : Holds ρ x (.zero 1 (listedAt words.val s.val i.val))) : wedge.deal_loop4_loop0 B ⟨0#usize, e⟩ s words i v x ⦃ r =>
      Holds ρ r ⟨1, listedAt words.val s.val i.val, fun _ l => f (l / i.val * s.val + l % i.val)⟩ ⦄ := by
  have big := Calls.wide
  have le := listed_le (words := words.val) hi
  unfold wedge.deal_loop4_loop0
  refine index_loop _ (fun d (y : Planes Self (UScalar ty)) => Holds ρ y ⟨1, listedAt words.val s.val i.val, fun _ l =>
    if l / i.val < d then f (l / i.val * s.val + l % i.val) else 0⟩) _ _ _ _ (by simp) (hx.congr_int rfl rfl (by simp)) ?_ ?_
  · rintro d it it' y hd nx p
    rw [he, upTo_lt hs] at hd
    have room := listed_room (i := i.val) hs hd
    simp only [wedge.deal_loop4_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (Usize.mul_spec (by omega)) fun i1 e1 => spec_bind (Usize.mul_spec (by omega)) fun i2 e2 => ?_
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    have e5 : i5.val = min i.val (words.val - d.val * s.val) := by rw [e5, min_val, e4, e3]
    refine spec_bind (add_lanes_plane B y.data.slice v.deref i1 i2 i5 (one_plane p rfl) (by rwa [deref_val]) (by dsimp only; omega) (by omega)
      (by dsimp only; omega) (by omega)) fun u hu => (spec_ok _).2 ⟨_, rfl, (of_one_plane p rfl (v := ⟨u⟩) hu).congr_int rfl rfl fun _ _ l hl => ?_⟩
    dsimp only at hl ⊢
    have pos : 0 < i.val := Nat.pos_of_ne_zero fun z => by simp [z, listedAt] at hl
    have el := Nat.div_add_mod' l i.val
    have ml := Nat.mod_lt l pos
    rw [e1, e2, if_congr (span_iff pos (show i5.val ≤ _ by omega)) rfl rfl]
    by_cases z : l / i.val = d.val
    · have : l % i.val < i5.val := by
        have := Nat.div_add_mod' words.val s.val
        have := Nat.mod_lt words.val hs
        rcases Nat.lt_trichotomy d.val (words.val / s.val) with c | c | c
        · have := succ_mul_le (n := s.val) c; omega
        · rw [listedAt, ← c] at hl; rw [z] at el; have := congrArg (· * s.val) c; omega
        · have := succ_mul_le (n := s.val) c; omega
      rw [if_neg (by omega), if_pos ⟨z, this⟩, if_pos (by omega), zero_add, ← z]
      congr 1; omega
    · simp only [z, false_and, if_false, add_zero, show l / i.val < d.val + 1 ↔ l / i.val < d.val by omega]
  · rintro it it' y nx p
    simp only [wedge.deal_loop4_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, p.congr_int rfl rfl fun _ _ l hl => if_pos ?_⟩
    dsimp only at hl
    by_contra c
    have := Nat.mul_le_mul_right i.val (Nat.le_of_not_lt c)
    have := Nat.div_mul_le_self l i.val
    have a := Nat.div_add_mod' words.val s.val
    have b := le_upTo_mul (a := words.val) hs
    rw [← he] at b
    rcases Nat.lt_or_ge (words.val / s.val) e.val with u | u
    · have := succ_mul_le (n := i.val) u
      unfold listedAt at hl; omega
    · have := Nat.mul_le_mul_right s.val u
      have : words.val / s.val ≤ e.val := Nat.div_le_of_le_mul (by rwa [mul_comm])
      have := Nat.mul_le_mul_right i.val this
      unfold listedAt at hl; omega
theorem first_list {s w words nodes deals e : Usize} (hw : w.val = coords ρ) (hs : 0 < s.val) (hs' : s.val ≤ 256) (he : e.val = s.val * coords ρ)
    (hd : deals.val = upTo words.val s.val) (cap : words.val < 2 ^ 40) {all met : Planes Self (UScalar ty)} {A M : Grid} (hA : Holds ρ all A)
    (hM : Holds ρ met M) (ca : A.count = words.val) (cm : M.count = words.val) {tied : alloc.vec.Vec Usize} (hl : s.val ≤ tied.val.length)
    (hT : ∀ i < s.val, nodes.val ≤ (nats tied.val).getD i 0 ∧ (nats tied.val).getD i 0 * coords ρ + coords ρ ≤ A.planes ∧
      ((nats tied.val).getD i 0 - nodes.val) * coords ρ + coords ρ ≤ M.planes) {out : Text} {l : Bits} (ho : Wrote out l)
    (hl' : l.length < 2 ^ 59 + 2 ^ 57) : wedge.deal_loop4 B ⟨w, e⟩ out s w words nodes deals all met tied ⦃ out' met' =>
      Wrote out' (l ++ ((List.range (s.val * coords ρ)).drop (coords ρ)).flatMap fun k =>
        let (i, j) := (k / coords ρ, (nats tied.val).getD (k / coords ρ) 0)
        planeText ρ (listedAt words.val s.val i) fun l => A.val (j * coords ρ + k % coords ρ) (l / i * s.val + l % i) -
          M.val ((j - nodes.val) * coords ρ + k % coords ρ) (l / i * s.val + l % i)) ∧ Holds ρ met' M ⦄ := by
  have big := Calls.wide
  have pos := coords_pos ρ
  have b1 : s.val * coords ρ ≤ 256 * 8 := Nat.mul_le_mul hs' (coords_le ρ)
  have c1 := hA.caps
  have c2 := hM.caps
  set F : ℕ → Bits := fun k => let (i, j) := (k / coords ρ, (nats tied.val).getD (k / coords ρ) 0)
    planeText ρ (listedAt words.val s.val i) fun l => A.val (j * coords ρ + k % coords ρ) (l / i * s.val + l % i) -
      M.val ((j - nodes.val) * coords ρ + k % coords ρ) (l / i * s.val + l % i) with eF
  unfold wedge.deal_loop4
  refine index_loop _ (fun k (z : Text × Planes Self (UScalar ty)) => coords ρ ≤ k ∧ Wrote z.1 (l ++ ((List.range k).drop (coords ρ)).flatMap F) ∧
    Holds ρ z.2 M) _ _ _ _ (by rw [he, hw]; exact Nat.le_mul_of_pos_left _ hs) ⟨hw.ge, by rwa [List.drop_of_length_le (by simp [hw]), List.flatMap_nil,
      List.append_nil], hM⟩ ?_ ?_
  · rintro k it it' ⟨x, y⟩ hk nx ⟨p0, p1, p2⟩
    have hi : k.val / coords ρ < s.val := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
    have hc := Nat.mod_lt k.val pos
    have h := hT _ hi
    have le := listed_le (words := words.val) hi.le
    have len := flatMap_le ((List.range k.val).drop (coords ρ)) F (n := 2 ^ 47) fun j hj => by
      have := List.mem_range.1 (List.mem_of_mem_drop hj)
      rw [eF, planeText_length]
      exact (Nat.mul_le_mul ((listed_le (Nat.div_le_of_le_mul (by rw [mul_comm]; omega))).trans cap.le) (bits_le ρ).2).trans (by norm_num)
    rw [List.length_drop, List.length_range] at len
    simp only [wedge.deal_loop4.body, nx, bind_tc_ok, Std.uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut, L'.ring]
    step as ⟨i, e0⟩
    step as ⟨i1, e1⟩
    rw [hw] at e0 e1
    simp only [vget' tied i1 (by omega), bind_tc_ok, e1]
    rw [nats_getD!] at h
    step as ⟨c, ec⟩
    rw [hw] at ec
    refine spec_bind (Usize.mul_spec (by rw [hw]; omega)) fun i2 e2 => ?_
    rw [hw] at e2
    step as ⟨i3, e3⟩
    refine spec_bind (Calls.Planes.rows_spec B all _ hA i3 1#usize (by simp; omega)) fun gap hg => spec_bind (listed_spec words s i hs (by omega)) fun n hn =>
      spec_bind (Calls.Planes.new_spec B 1#usize n (by simp) (by rw [hn, e0]; omega)) fun z hz => ?_
    step as ⟨i5, e5⟩
    refine spec_bind (Usize.mul_spec (by rw [hw, e5]; omega)) fun i6 e6 => ?_
    rw [hw, e5] at e6
    step as ⟨i7, e7⟩
    refine spec_bind (Calls.Planes.plane_mut_spec B y _ p2 i7 (by omega)) fun ⟨pl, back⟩ ⟨h1, h2⟩ => spec_bind L'.minus fun m hm =>
      spec_bind (add_scaled_plane B gap.data.slice pl (one_plane hg rfl) (by rwa [rows_count, ca, ← cm]) hm) fun u hu =>
      spec_bind (lanes_spec B (v := ⟨u⟩) (by omega) hs hd (by omega) (ca ▸ hu) (hn ▸ hz)) fun z' hz' => ?_
    step as ⟨b, hb⟩
    refine spec_bind (Calls.Text.put_all_spec B x _ p1 z' _ hz' b (by rw [List.length_append]; omega) (hb ▸ width ρ) (by simp only [e0]; omega)) fun x' hx =>
      (spec_ok _).2 ⟨_, rfl, by omega, ?_, (h2 pl _ h1).congr_int rfl rfl fun r _ _ _ => by rw [setPlane_val]; split <;> simp [*]⟩
    rw [List.range_succ, List.drop_append_of_le_length (by simpa), List.flatMap_append, List.flatMap_singleton, ← List.append_assoc]
    simpa only [eF, hb, planeText, e0, e7, e6, e3, e2, ec, nats_getD!, rows_val, add_zero, neg_one_mul, ← sub_eq_add_neg] using hx
  · rintro it it' ⟨x, y⟩ nx ⟨_, q⟩
    simp only [wedge.deal_loop4.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, he ▸ q⟩
end

include L hp
theorem own_spec {all met : Planes Self (UScalar ty)} {A M g : Grid} (hA : Holds p.ρ all A) (hM : Holds p.ρ met M) (ca : A.count = p.words)
    (cm : M.count = p.words) {me w nodes : Usize} (hw : w.val = coords p.ρ) (hme : me.val < p.t.n.val ∧ p.Deals me.val)
    (pa : me.val * coords p.ρ + coords p.ρ ≤ A.planes) (pm : (me.val - nodes.val) * coords p.ρ + coords p.ρ ≤ M.planes)
    {d : supply.Dealt Self (UScalar ty)} (hg : IsDealt d p (coords p.ρ) g) :
    wedge.deal_loop3 B ⟨0#usize, w⟩ me p.t.n p.t.f p.t.slots p.t.base p.t.numbers d w nodes all met ⦃ r => IsDealt r p (coords p.ρ) (p.add g me.val
      (if me.val < nodes.val then A.rows (me.val * coords p.ρ) (coords p.ρ) else M.rows ((me.val - nodes.val) * coords p.ρ) (coords p.ρ))) ⦄ := by
  have big := Calls.wide
  have c1 := hA.caps
  have c2 := hM.caps
  set y := if me.val < nodes.val then A.rows (me.val * coords p.ρ) (coords p.ρ) else M.rows ((me.val - nodes.val) * coords p.ρ) (coords p.ρ) with ey
  unfold wedge.deal_loop3
  refine index_loop _ (fun c z => IsDealt z p (coords p.ρ) (p.add g me.val (y.rows 0 c))) _ _ _ _ (by simp)
    (dealt_congr hg rfl rfl fun _ _ _ => add_zero_planes ..) ?_ ?_
  · rintro c it it' z hc nx q
    simp only [wedge.deal_loop3.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Pₘ := fun (x : Slice (UScalar ty)) => Plane p.ρ p.words x.val (y.val c.val)) ?_ fun x hx =>
      spec_bind (add_next B hp me c q hme.1 hme.2 (by omega) x hx) fun z' hz => (spec_ok _).2 ⟨_, rfl, hz⟩
    split <;> rename_i e
    · refine spec_bind (Usize.mul_spec (by rw [hw]; omega)) fun i4 e4 => ?_
      rw [hw] at e4
      step as ⟨i5, e5⟩
      rw [ey, if_pos (by scalar_tac), rows_val, ← e4, ← e5, ← ca]
      exact Calls.Planes.plane_spec B all _ hA i5 (by omega)
    · step as ⟨i4, e4⟩
      refine spec_bind (Usize.mul_spec (by rw [hw, e4]; omega)) fun i5 e5 => ?_
      rw [hw, e4] at e5
      step as ⟨i6, e6⟩
      rw [ey, if_neg (by scalar_tac), rows_val, ← e5, ← e6, ← cm]
      exact Calls.Planes.plane_spec B met _ hM i6 (by omega)
  · rintro it it' z nx q
    simp only [wedge.deal_loop3.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    have e : y.planes = w.val := by rw [ey, hw]; split <;> rfl
    exact (spec_ok _).2 ⟨_, rfl, by rwa [← e, add_rows] at q⟩
theorem drafts_spec (ne : p.ρ ≠ .Huge) {κ : Kind} {drafts all : Planes Self (UScalar ty)} {D g : Grid} (hD : Holds p.ρ drafts D)
    {me degree s w words nodes deals : Usize} (hme : me.val < p.t.n.val) (hw : w.val = coords p.ρ) (e1 : degree.val = degreeIn p.t κ)
    (e2 : s.val = perDeal p.t κ) (e3 : nodes.val = degreeIn p.t κ + 1) (e4 : words.val = p.words) (e5 : deals.val = upTo words.val s.val)
    (hs : 0 < s.val) {blocks : alloc.vec.Vec (Usize × Usize)} (hb : blocks.val.map pairOf = p.blocks me.val)
    (pd : D.planes = (s.val + 1) * coords p.ρ) (cd : D.count = (p.blocks me.val).length * deals.val)
    (hG : Holds p.ρ all (.zero (p.t.n.val * coords p.ρ) p.words)) {d : supply.Dealt Self (UScalar ty)} (hg : IsDealt d p (coords p.ρ) g) :
    let block (b : (ℕ × ℕ) × ℕ) : Grid := ⟨coords p.ρ, p.words, fun c i =>
      D.val (((tied p.t κ b.1.1).getD (i % s.val) 0 - nodes.val) * coords p.ρ + c) (b.2 * deals.val + i / s.val)⟩
    wedge.deal_loop2 B ⟨0#usize, blocks.len⟩ me p.t.n p.t.f p.t.slots p.t.base p.t.numbers d degree s w words nodes deals blocks drafts all ⦃ d' all' =>
      IsDealt d' p (coords p.ρ) ((p.blocks me.val).zipIdx.foldl (init := g) fun g b => if b.1.1 ≠ me.val then p.add g b.1.1 (block b) else g) ∧
      Holds p.ρ all' ((p.blocks me.val).zipIdx.foldl (init := Grid.zero (p.t.n.val * coords p.ρ) p.words) fun g b =>
        if b.1.1 = me.val then g.addRows (b.1.2 * coords p.ρ) 0 (block b) else g) ⦄ := by
  intro block
  have sz := sizes_facts hp.1 κ
  have lb : blocks.val.length = (p.blocks me.val).length := by rw [← hb, List.length_map]
  let f (g : Grid) (b : (ℕ × ℕ) × ℕ) := if b.1.1 = me.val then g.addRows (b.1.2 * coords p.ρ) 0 (block b) else g
  have shape (l) := fold_shape l f (fun g z => by unfold f; split <;> exact ⟨rfl, rfl⟩) (Grid.zero (p.t.n.val * coords p.ρ) p.words)
  unfold wedge.deal_loop2
  refine index_loop _ (fun k (z : supply.Dealt Self (UScalar ty) × Planes Self (UScalar ty)) =>
    IsDealt z.1 p (coords p.ρ) (((p.blocks me.val).zipIdx.take k).foldl (init := g) fun g b => if b.1.1 ≠ me.val then p.add g b.1.1 (block b) else g) ∧
    Holds p.ρ z.2 (((p.blocks me.val).zipIdx.take k).foldl f (.zero (p.t.n.val * coords p.ρ) p.words)) ∧ ∀ c < coords p.ρ, ∀ i,
      (((p.blocks me.val).zipIdx.take k).foldl f (.zero (p.t.n.val * coords p.ρ) p.words)).val (me.val * coords p.ρ + c) i = 0)
    _ _ _ _ (by simp) ⟨hg, hG, fun _ _ _ => rfl⟩ ?_ ?_
  · rintro k it it' ⟨x, y⟩ hk nx ⟨p1, p2, p3⟩
    have hk : k.val < blocks.val.length := by simpa using hk
    have ek : (p.blocks me.val)[k.val] = pairOf blocks.val[k.val]! := by simp [← hb, hk]
    have mem := blocks_mem (List.getElem_mem (lb ▸ hk)) hme
    simp only [wedge.deal_loop2.body, nx, bind_tc_ok, Std.uncurry_apply_pair, vget blocks k hk, Frames.unc]
    rw [List.take_succ_eq_append_getElem (by simpa [← lb]), List.foldl_concat, List.foldl_concat, List.getElem_zipIdx, Nat.zero_add]
    rw [ek] at mem ⊢
    generalize blocks.val[k.val]! = b at *
    obtain ⟨j, a⟩ := b
    simp only [pairOf] at mem ⊢
    refine spec_bind (tied_spec p.t κ hp.1 degree j e1) fun tied et => ?_
    refine spec_bind (block_spec B hp ne hD hw hs (by rw [← nats_length, et, tied_length hp.1 κ mem.1, e2]) (fun i hi => ?_) e5
      (cd ▸ succ_mul_le (lb ▸ hk)) e4 p2 (shape _).2 (by rw [(shape _).1]; exact succ_mul_le mem.2.1) ⟨mem.1, mem.2.2.1⟩
      (fun z => by rwa [show a.val = me.val by omega]) p1) fun ⟨x', y'⟩ ⟨q1, q2⟩ => (spec_ok _).2 
        ⟨_, rfl, by rw [et] at q1; exact q1, by rw [et] at q2; exact q2, fun c hc i => ?_⟩
    · have := tied_at hp.1 κ mem.1 (e2 ▸ hi)
      rw [et, pd]
      exact ⟨by omega, succ_mul_le (by omega)⟩
    · unfold f
      split
      · have z : j.val = me.val := ‹_›
        have := other_row hc (show me.val ≠ a.val by omega)
        simp only [Grid.addRows]
        rw [if_neg fun z => this ⟨z.1, z.2.1⟩, add_zero]
        exact p3 c hc i
      · exact p3 c hc i
  · rintro it it' ⟨x, y⟩ nx ⟨p1, p2, _⟩
    simp only [wedge.deal_loop2.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [List.take_of_length_le (by simp [lb])] at p1 p2
    exact (spec_ok _).2 ⟨_, rfl, p1, p2⟩
theorem deal_spec (ne : p.ρ ≠ .Huge) (κ : Kind) (me : Usize) {out : Text} {l : Bits} (hme : me.val < p.t.n.val) (ho : Wrote out l)
    (hl : l.length < 2 ^ 59 + 2 ^ 57) {st : Slice mldsa.keccak.Stream} {s : List Source} {d : supply.Dealt Self (UScalar ty)} {pile : Grid} {y}
    (hv : Serves p.t κ p.words) (hs : List.Forall₂ From st.val s) (ls : s.length = (groupsOf p.t.n.val me.val).length)
    (hd : IsDealt d p (coords p.ρ) pile) (h : p.wedge κ me.val pile s = some y) : wedge.deal B (p.t, me) st (κ, d) out ⦃ r st' d' out' =>
      IsDealt d' p (coords p.ρ) y.1 ∧ MayHold p.ρ r y.2.1 ∧ Wrote out' (l ++ y.2.2.1) ∧ List.Forall₂ From st'.val y.2.2.2 ⦄ := by
  have sz := sizes_facts hp.1 κ
  have z := (sized hp).words
  have big := Calls.wide
  have two := hv.2.1
  have le := coords_le p.ρ
  simp only [Pool.wedge, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨x, hx, rfl⟩ := h
  have px : x.1.planes = p.t.n.val * coords p.ρ ∧ x.1.count = (p.blocks me.val).length * upTo p.words (perDeal p.t κ) := by
    simp only [Pool.wedgeRows, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
    obtain ⟨_, _, rfl⟩ := hx
    exact ⟨rfl, rfl⟩
  set Y := weightTable ((pointsOf p.t p.ρ).take (degreeIn p.t κ + 1)) ((pointsOf p.t p.ρ).drop (degreeIn p.t κ + 1) ++ slotsAt p.ρ (slotsOf p.t κ))
  have l1 : ((pointsOf p.t p.ρ).take (degreeIn p.t κ + 1)).length = degreeIn p.t κ + 1 := by simp [pointsOf]; omega
  have l2 : ((pointsOf p.t p.ρ).drop (degreeIn p.t κ + 1) ++ slotsAt p.ρ (slotsOf p.t κ)).length = perDeal p.t κ + 1 + slotsOf p.t κ := by
    simp [pointsOf, slotsAt]; omega
  have lY : Y.length = (perDeal p.t κ + 1 + slotsOf p.t κ) * (degreeIn p.t κ + 1) := by rw [weightTable_length, l1, l2]
  have b1 : (perDeal p.t κ + 1) * (degreeIn p.t κ + 1) ≤ Y.length := lY ▸ Nat.mul_le_mul_right _ (by omega)
  have b2 : (perDeal p.t κ + 1) * (degreeIn p.t κ + 1) ≤ 256 * 256 := Nat.mul_le_mul (by omega) (by omega)
  have b3 : (degreeIn p.t κ + 1) * coords p.ρ + (perDeal p.t κ + 1) * coords p.ρ = p.t.n.val * coords p.ρ := by rw [← Nat.add_mul]; congr 1; omega
  have b4 : p.t.n.val * coords p.ρ ≤ 256 * 8 := Nat.mul_le_mul (by omega) le
  have b5 : (degreeIn p.t κ + 1 + 1) * coords p.ρ ≤ p.t.n.val * coords p.ρ := Nat.mul_le_mul_right _ (by omega)
  have b6 : (perDeal p.t κ + 1) * coords p.ρ = _ := Nat.succ_mul ..
  have b7 := Nat.add_mul (perDeal p.t κ + 1) (slotsOf p.t κ) (coords p.ρ)
  have b8 : slotsOf p.t κ * coords p.ρ ≤ 256 * 8 := Nat.mul_le_mul (by omega) le
  unfold wedge.deal
  simp only [L.ring, bind_tc_ok]
  refine spec_bind (sizes_spec p.t κ hp.1) fun ⟨degree, each⟩ ⟨e1, e2⟩ => ?_
  step as ⟨w, hw⟩
  refine spec_bind (Supply.words_spec B hp hd.sizes.1) fun words e4 => ?_
  step as ⟨nodes, e3⟩
  step as ⟨deals, e5⟩
  have e5 : deals.val = upTo words.val each.val := e5
  rw [e1] at e3
  step as ⟨i, e6⟩
  step as ⟨i1, e7⟩
  refine spec_bind (nodes_spec B hp.1 sz.2.2.2.2.2 nodes i1 (by omega) (e6 ▸ e7)) fun ⟨first, rest⟩ ⟨h1, h2⟩ => ?_
  rw [e3] at h1 h2
  refine spec_bind (Calls.points.lagrange_spec B ne _ _ _ _ (by rwa [deref_val]) (by rwa [deref_val]) (by omega) (by omega)) fun weights hY => ?_
  have ly := elems_length hY
  refine spec_bind (rows_spec B hp hd.sizes.2.1 hd.sizes.2.2 me deals hme (by rw [e5, e4, upTo_le (by omega)]; exact Nat.le_mul_of_pos_right _ (by omega))
    hs ls (y := x) (by rw [e5, e4, e2]; exact hx)) fun ⟨⟨x0, blocks⟩, st'⟩ ⟨h3, hb, h4⟩ => ?_
  have lb : blocks.val.length = (p.blocks me.val).length := by rw [← hb, List.length_map]
  rw [← e2, ← e4, ← e5] at px
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (spans_spec deals blocks (by rw [lb, ← px.2]; exact h3.caps.2)) fun spans h5 => ?_
  rw [hb] at h5
  step as ⟨i3, e8⟩
  refine spec_bind (Usize.mul_spec (by rw [e8, e2, e3]; omega)) fun i4 e9 => ?_
  rw [e8, e2, e3] at e9
  step as ⟨s3, s3a, _⟩
  refine spec_bind (extend_spec B ne h3 (y := Y.take ((perDeal p.t κ + 1) * (degreeIn p.t κ + 1)))
    (by rw [s3a, e9]; simpa [List.slice, AreElems] using List.forall₂_take _ hY) nodes (by omega) (by omega) (k := perDeal p.t κ + 1)
    (by rw [List.length_take, e3]; omega) (by omega) (by omega) (by rw [e3, px.1]; exact b5) ((congrArg _ (deref_val spans)).trans h5) fun u hu => ?_)
    fun ⟨met, x1⟩ ⟨h6, h7⟩ => ?_
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hu
    exact px.2 ▸ succ_mul_le (by simpa using List.snd_lt_of_mem_zipIdx hb)
  obtain ⟨s1, s2, s3', s4⟩ := extend_shape p.ρ x.1 (Y.take ((perDeal p.t κ + 1) * (degreeIn p.t κ + 1))) nodes.val
    ((p.blocks me.val).zipIdx.map fun b => (b.2 * deals.val, deals.val, b.1.1))
  rw [List.length_take, min_eq_left b1, show _ / nodes.val = perDeal p.t κ + 1 by rw [e3, Nat.mul_div_cancel _ (by omega)]] at s1
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (Usize.mul_spec (by rw [e3, hw]; omega)) fun i5 f5 => ?_
  step as ⟨i6, f6⟩
  refine spec_bind (Usize.mul_spec (by rw [f6, e2, hw]; omega)) fun i7 f7 => ?_
  rw [e3, hw] at f5
  rw [f6, e2, hw] at f7
  refine spec_bind (Calls.Planes.rows_spec B x1 _ h7 i5 i7 (by omega)) fun drafts h8 => spec_bind (Usize.mul_spec (by rw [hw]; omega)) fun i8 f8 => ?_
  rw [hw] at f8
  refine spec_bind (Calls.Planes.new_spec B i8 words (by omega) (by omega)) fun all h9 => spec_bind L.minus fun m hm =>
    spec_bind (Calls.Planes.add_scaled_spec B drafts _ h8 met _ h6 m _ hm (s2.trans s4.symm) (by rw [s1, rows_planes, f7])) fun dr g1 => ?_
  rw [f8, e4] at h9
  refine spec_bind (drafts_spec B hp ne g1 hme hw e1 e2 e3 e4 e5 (by omega) hb (by rw [e2]; exact f7) (s4.trans px.2) h9 hd)
    fun ⟨d1, all1⟩ ⟨g2, g3⟩ => ?_
  simp only [f5, f7, e5, e4, e3, e2] at g2 g3
  refine spec_bind (Supply.deals_spec B hp g2.sizes.2.1 g2.sizes.2.2 me hme) fun b hb' => ?_
  split <;> rename_i c <;> rw [hb'] at c
  case isFalse => exact (spec_ok _).2 (by rw [if_neg c]; exact ⟨g2, trivial, by rwa [List.append_nil], h4⟩)
  rw [if_pos c]
  revert g2 g3
  generalize List.foldl _ pile _ = P
  have shape := fold_shape (p.blocks me.val).zipIdx
  generalize eA : List.foldl _ (Grid.zero _ _) _ = A
  have pA : A.planes = p.t.n.val * coords p.ρ ∧ A.count = p.words := eA ▸ shape _ (fun g b => by split <;> exact ⟨rfl, rfl⟩) _
  rintro g2 g3
  simp only [lift, bind_tc_ok]
  refine spec_bind (extend_spec B ne g3 (y := Y) (by rwa [deref_val]) nodes (by omega) (by omega) (e3 ▸ lY) (by omega) (by omega)
    (by rw [e3, pA.1]; exact b5) (l := [(0, p.words, me.val)]) (by simp [Array.make, e4]) (by simp [pA.2])) fun ⟨met1, all2⟩ ⟨g4, g5⟩ => ?_
  obtain ⟨t1, t2, t3, t4⟩ := extend_shape p.ρ A Y nodes.val [(0, p.words, me.val)]
  rw [lY, ← e3, Nat.mul_div_cancel _ (by omega)] at t1
  refine spec_bind (tied_spec p.t κ hp.1 degree me e1) fun tied et => spec_bind (own_spec B hp g5 g4 (t4.trans pA.2) (t2.trans pA.2) hw ⟨hme, c⟩
    (by rw [t3, pA.1]; exact succ_mul_le hme) (by rw [t1]; exact succ_mul_le (by omega)) g2) fun d2 g6 =>
    spec_bind (Usize.mul_spec (by rw [e2, hw]; omega)) fun i11 f11 => ?_
  rw [hw] at f11
  refine spec_bind (first_list B hw (by omega) (by omega) f11 e5 (by omega) g5 g4 (by omega) (by omega)
    (by rw [← nats_length, et, tied_length hp.1 κ hme, e2]) (fun i hi => ?_) ho hl) fun ⟨out', met2⟩ ⟨g7, g8⟩ => ?_
  · have := tied_at hp.1 κ hme (e2 ▸ hi)
    rw [et, t1, t3, pA.1]
    exact ⟨by omega, succ_mul_le (by omega), succ_mul_le (by omega)⟩
  step as ⟨i12, f12⟩
  refine spec_bind (Usize.mul_spec (by rw [f12, e2, hw]; omega)) fun i13 f13 => ?_
  rw [f12, e2, hw] at f13
  step as ⟨i14, f14⟩
  refine spec_bind (Usize.mul_spec (by rw [f14, hw]; omega)) fun i15 f15 => ?_
  rw [f14, hw] at f15
  refine spec_bind (Calls.Planes.rows_spec B met2 _ g8 i13 i15 (by omega)) fun r g9 => (spec_ok _).2 ?_
  simp only [f13, f15, et, e4, e3, e2] at g6 g7 g9
  exact ⟨g6, g9, g7, h4⟩

end Refine.LargeEngine.Proof.Wedge
