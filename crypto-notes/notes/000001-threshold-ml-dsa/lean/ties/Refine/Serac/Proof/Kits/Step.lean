import Refine.Serac.Statement.Kits
import Refine.Serac.Proof.Turns
import Refine.Serac.Proof.Profile.Facts
/-! # The turns in a pool of kits -/
noncomputable section
namespace Refine.Serac.Proof.Kits
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust serac Refine.SeedEngine Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Plan Wire Public Place)
open Refine.SeedEngine.Batch (Ring node shown step lanesOf)
open Refine.NunatakCores (deg Serves)
open Turn Refine.Serac.Kits
variable {r : run.Run} {m h : ℕ} {l : kits.Slot} {z : Except Abort Unit × run.Run}

theorem add_bit_spec (hm : Degree m) (h41 : l.lifted.val.length = 41) {n y t} (i : Usize) (hi : i.val < 41) (x : Slice U64)
    (e : lifted m h n l.lifted.val[i.val] none r = some y) (hx : x.val.length = m * n) (ht : 1 ≤ h → h ≤ 64 → pointsG m h n x.val = t) :
    y.2 = r ∧ kits.add_bit r l i x ⦃ res out => out.val.length = m * n ∧ match y.1 with
      | .error err => res = .Err err
      | .ok v => res = .Ok () ∧ (1 ≤ h → h ≤ 64 → pointsG m h n out.val = plusTimes t (-2 ^ i.val) v) ⦄ := by
  obtain ⟨rho, sq, kept, e1, e2, e3, k1, -, add⟩ := lifted_add hm e
  refine ⟨e3, ?_⟩
  obtain rfl := k1 rfl
  unfold kits.add_bit
  simp only [cell_eq (List.getElem?_eq_getElem (show i.val < l.lifted.val.length by omega)), pair_eq, e1, e2, bind_tc_ok]
  step as ⟨w, hw⟩
  step as ⟨u, hu⟩
  refine add x u _ 1 t hx ht ?_
  have lt : 2 ^ i.val < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have pos : 0 < 2 ^ i.val := Nat.two_pow_pos _
  rw [Nat.shiftLeft_eq, U64.size_eq, one_mul, Nat.mod_eq_of_lt (lt.trans_le (by norm_num))] at hw
  rw [hu, hw, Nat.mod_eq_of_lt (by omega), Nat.cast_sub lt.le]
  push_cast; ring
theorem cover_spec (hm : Degree m) (h41 : l.lifted.val.length = 41) (e : cover m h l r = some z) :
    kits.cover r l ⦃ a s => a = answer z.1 ∧ s = z.2 ⦄ := by
  unfold cover at e
  obtain ⟨a, p1, e⟩ := (reads_point _).bind e
  obtain ⟨y, p2, e⟩ := (reads_ring _ _ _).bind e
  obtain ⟨v, a1, a2, -, -, rfl⟩ := ring_some p2
  rw [pointsG_length] at e
  obtain ⟨y, ey, rest⟩ : ∃ y, l.lifted.val.zipIdx.foldlM (m := Turn) (fun x y => do
      pure (plusTimes x (-2 ^ y.2) (← lifted m h a.2 y.1 none))) (pointsG m h a.2 v.val) r = some y ∧ match y.1 with
      | .error err => z = (.error err, y.2)
      | .ok x => giveRing m h l.covered.1 41#usize x y.2 = some z := by
    rcases bind_some e with ⟨_, _, f, g⟩ | ⟨_, _, f, g⟩ <;> exact ⟨_, f, g⟩
  unfold kits.cover
  simp only [pair_eq]
  rw [wide_eq p1 a1, bind_tc_ok]
  step with to_vec64 as ⟨u, hu⟩
  step as ⟨x, hx⟩
  refine spec_bind (Pₘ := fun s : zeroize.Zeroizing (alloc.vec.Vec U64) × core.result.Result Unit Abort => y.2 = r ∧ s.1.val.val.length = m * a.2 ∧
    match y.1 with
    | .error err => s.2 = .Err err
    | .ok t => s.2 = .Ok () ∧ (1 ≤ h → h ≤ 64 → pointsG m h a.2 s.1.val.val = t)) ?_ ?_
  · unfold kits.cover_loop
    refine loop_turns _ _ _ (fun _ (s : zeroize.Zeroizing (alloc.vec.Vec U64) × core.result.Result Unit Abort) t r' => r' = r ∧
      s.1.val.val.length = m * a.2 ∧ match t with
      | .error err => s.2 = .Err err
      | .ok t => s.2 = .Ok () ∧ (1 ≤ h → h ≤ 64 → pointsG m h a.2 s.1.val.val = t)) _ _ _ _ (by simp [h41]) ey
      ⟨rfl, by simp [hx, hu, a2], rfl, fun _ _ => by rw [hx, hu, deref_val]⟩ ?_ ?_ ?_
    · rintro i k it it' ⟨x, _⟩ t r j y hi hj en ⟨rfl, b1, rfl, b2⟩ f
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hj
      obtain rfl : k = i.val := by simpa using hi.symm
      have hk : i.val < 41 := by simpa [h41] using hk
      simp only [List.getElem_zipIdx, Nat.zero_add] at f
      obtain ⟨y', f', g⟩ : ∃ y', lifted m h a.2 l.lifted.val[i.val] none r = some y' ∧ y = (y'.1.map (plusTimes t (-2 ^ i.val)), y'.2) := by
        rcases bind_some f with ⟨_, _, f, g⟩ | ⟨_, _, f, g⟩
        · exact ⟨_, f, g⟩
        · exact ⟨_, f, pure_some g⟩
      obtain ⟨c, add⟩ := add_bit_spec hm h41 i hk x.val.deref f' (by simpa using b1) (by simpa using b2)
      simp only [kits.cover_loop.body, en, bind_tc_ok, core.result.Result.is_ok, if_true,
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
      rw [show x.val.slice = x.val.deref by apply Slice.ext; simp; rfl]
      refine spec_bind add ?_
      rintro ⟨res, out⟩ ⟨d1, d2⟩
      refine .ret ⟨_, rfl, by rw [g]; exact c, d1, ?_⟩
      subst g
      obtain ⟨_ | _, _⟩ := y' <;> exact d2
    · rintro i k it it' ⟨x, _⟩ err _ hi hk en ⟨rfl, b1, rfl⟩
      simp only [kits.cover_loop.body, en, bind_tc_ok, core.result.Result.is_ok, Bool.false_eq_true, if_false]
      exact .ret ⟨_, rfl, trivial, b1, rfl⟩
    · rintro it it' ⟨x, st⟩ en b
      simp only [kits.cover_loop.body, en, bind_tc_ok]
      exact .ret ⟨_, rfl, b⟩
  rintro ⟨x1, st⟩ ⟨c, d1, d2⟩
  obtain ⟨err | t, s⟩ := y <;> dsimp only at c d1 d2 rest <;> subst c
  · subst d2 rest
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, answer]
  · obtain ⟨rfl, d2⟩ := d2
    obtain ⟨-, g1, g2, g3, -⟩ := giveRing_some rest
    have et := d2 g1 (by omega)
    have lt : t.length = a.2 := by rw [← et, pointsG_length]
    simp [core.result.Result.Insts.CoreOpsTry.branch, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, core.mem.take, pair_eq,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default, give_wide_eq rest x1.val (lt ▸ d1) (lt ▸ et), g3, answer]

theorem plane_spec (v : Slice U64) (i : Usize) (hi : i.val < 64) : kits.plane v i ⦃ u => u.val.length = (v.val.length + 63) / 64 ∧
    ∀ y (h : y < v.val.length), bit u.val y = v.val[y].val.testBit i.val ⦄ := by
  unfold kits.plane
  step as ⟨n, hn⟩
  have hn : n.val = (v.val.length + 63) / 64 := hn
  step as ⟨out, ho⟩
  unfold kits.plane_loop
  refine index_loop _ (fun k (u : alloc.vec.Vec U64) => u.val.length = n.val ∧ ∀ y < 64 * n.val,
    bit u.val y = (decide (y < k) && (v.val[y]!).val.testBit i.val)) _ _ _ out (by simp) ⟨by simp [ho], fun y _ => by
      rw [ho, Batch.Proof.bit_all_zero (by simp)]; simp⟩ ?_ ?_
  · rintro k it it' u hk en ⟨h1, h2⟩
    have hk : k.val < v.val.length := by simpa using hk
    simp only [kits.plane_loop.body, en, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨e, he⟩
    step as ⟨f, hf⟩
    step as ⟨g, back, hg, hback⟩
    step as ⟨w, hw⟩
    refine ⟨_, rfl, by simp [hback, h1], fun y hy => ?_⟩
    have ec : c.val = (a.val.testBit i.val).toNat := by
      rw [hc, UScalar.val_and, hb, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]; exact Nat.and_one_is_mod _
    have old := h2 y hy
    rw [SeedEngine.Proof.bit_eq] at old ⊢
    simp only [hback, alloc.vec.Vec.set_val_eq]
    by_cases same : f.val = y / 64
    · rw [← same] at old ⊢
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self, hw, UScalar.val_or, Nat.testBit_or, hg, he, ec, hd, U64.size_eq,
        show (18446744073709551616 : ℕ) = 2 ^ 64 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
      rw [getElem!_pos _ _ (by omega)] at old
      rw [old]
      by_cases eq : y = k.val
      · subst eq
        rw [getElem!_pos v.val _ hk, ← ha]
        cases a.val.testBit i.val <;> simp [Nat.mod_lt]
      · have : (decide (y % 64 ≥ k.val % 64) && (a.val.testBit i.val).toNat.testBit (y % 64 - k.val % 64)) = false := by
          by_cases ge : y % 64 ≥ k.val % 64
          · obtain ⟨j, hj⟩ : ∃ j, y % 64 - k.val % 64 = j + 1 := ⟨y % 64 - k.val % 64 - 1, by omega⟩
            rw [hj]; cases a.val.testBit i.val <;> simp [Nat.testBit_succ]
          · simp [ge]
        rw [this, show decide (y < k.val + 1) = decide (y < k.val) from decide_eq_decide.2 (by omega)]
        simp
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne same, ← List.getElem!_eq_getElem?_getD, old,
        show decide (y < k.val + 1) = decide (y < k.val) from decide_eq_decide.2 (by omega)]
  · rintro it it' u en ⟨h1, h2⟩
    simp only [kits.plane_loop.body, en, bind_tc_ok]
    exact .ret ⟨_, rfl, h1.trans hn, fun y hy => by simpa [hy] using h2 y (by omega)⟩
theorem calm_digits : Calm (digits l) := (reads_told _).calm.then fun _ => (reads_numbers _).calm.then fun _ => Calm.forM fun _ => calm_reveal _ _
theorem reveal_fixed {u x} (e : reveal u x r = some z) : z.2.plan = r.plan ∧ z.2.done = r.done := by
  unfold reveal at e; dsimp only at e; split at e <;> cases e; exact ⟨rfl, rfl⟩
theorem show_spec (h41 : l.covered.2.2.val.length = 41) (e : digits l r = some z) : kits.show r l ⦃ s => s = z.2 ∧ s.done = r.done ⦄ := by
  obtain ⟨u, s, rfl⟩ := calm_digits _ _ e
  unfold Kits.digits at e
  obtain ⟨a, p1, e⟩ := (reads_told _).bind e
  obtain ⟨y, p2, e⟩ := (reads_numbers _).bind e
  obtain ⟨v, a1, -, -, -, rfl⟩ := numbers_some p2
  rw [forM_fold] at e
  unfold kits.show
  simp only [pair_eq]
  rw [public_wide_eq p1 a1, bind_tc_ok]
  step with to_vec64 as ⟨w, hw⟩
  rw [deref_val] at hw
  unfold kits.show_loop
  refine loop_calm _ _ _ (fun _ s _ r' => s = r' ∧ s.done = r.done) _ _ _ _ (by simp [h41]) e ⟨rfl, rfl⟩ ?_ ?_
  · rintro i k it it' s _ _ x _ r₁ hi hx en ⟨rfl, b⟩ f
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    obtain rfl : k = i.val := by simpa using hi.symm
    have hk : i.val < 41 := by simpa [h41] using hk
    simp only [List.getElem_zipIdx, Nat.zero_add] at f
    simp only [kits.show_loop.body, en, bind_tc_ok, pair_eq, cell_eq (List.getElem?_eq_getElem (show i.val < l.covered.2.2.val.length by omega))]
    step with plane_spec w.deref i (by omega) as ⟨u, u1, u2⟩
    simp only [deref_val, hw] at u1 u2
    rw [give_public_eq f u (by simpa [nats] using u1) fun j hj => by simpa [nats] using u2 j (by simpa [nats] using hj), bind_tc_ok]
    exact .ret ⟨_, rfl, rfl, (reveal_fixed f).2.trans b⟩
  · rintro it it' _ en b
    simp only [kits.show_loop.body, en, bind_tc_ok]
    exact .ret ⟨_, rfl, b⟩
theorem cover_done (e : cover m h l r = some z) : z.2.done = r.done := by
  unfold cover at e
  obtain ⟨a, -, e⟩ := (reads_point _).bind e
  obtain ⟨y, -, e⟩ := (reads_ring _ _ _).bind e
  have keeps : ∀ (l' : List ((Wire × Public) × ℕ)) t w, l'.foldlM (m := Turn) (fun x q => do
      pure (plusTimes x (-2 ^ q.2) (← lifted m h y.length q.1 none))) t r = some w → w.2 = r := by
    intro l'
    induction l' with
    | nil => intro t w f; cases pure_some f; rfl
    | cons q l' ih =>
      intro t w f
      rw [List.foldlM_cons, bind_assoc] at f
      rcases bind_some f with ⟨_, _, f, g⟩ | ⟨_, _, f, g⟩
      · rw [g]; exact lifted_fixed f
      · cases lifted_fixed f; exact ih _ _ g
  rcases bind_some e with ⟨_, _, f, g⟩ | ⟨_, _, f, g⟩
  · rw [g]; exact congrArg _ (keeps _ _ _ f)
  · cases keeps _ _ _ f; exact (giveRing_some g).2.2.2.2.2

theorem turn_spec {p sh} {b : kits.Batch} (hp : Row p) (hb : Shaped p b.layout) (e : turn p b.layout b.run = some z) :
    kits.Batch.work b sh ⦃ a b' => a = answer z.1 ∧ b' = ⟨z.2, b.layout⟩ ⦄ := by
  replace e := plan_bind (done_bind e)
  dsimp only at e
  rw [forM_fold] at e
  unfold kits.Batch.work kits.Batch.work_loop
  refine spec_bind (Pₘ := fun s : run.Run × core.result.Result Unit Abort => s = (z.2, answer z.1)) ?_ (by rintro _ rfl; exact .ret ⟨rfl, rfl⟩)
  refine loop_turns _ _ _ (fun _ s t r => s = (r, answer t) ∧ r.done = b.run.done) _ _ _ _ (by simp) e ⟨rfl, rfl⟩ ?_ ?_ ?_
  · rintro i k it it' _ t r x y hi hx en ⟨rfl, d⟩ f
    obtain rfl : k = i.val := by simpa using hi.symm
    have m1 := hb.slots.2 _ (List.mem_of_getElem? hx)
    simp only [kits.Batch.work_loop.body, en, bind_tc_ok, pair_eq, cell_eq hx]
    simp only [answer, core.result.Result.is_ok, if_true, bind_tc_ok, kits.work, run.Run.impl.done, d, bind_assoc]
    split at f <;> rename_i c1
    · rw [if_neg (by scalar_tac), bind_tc_ok, if_pos (by scalar_tac)]
      refine spec_bind (cover_spec hp.cores.degree.1 m1.1 f) ?_
      rintro ⟨_, _⟩ ⟨rfl, rfl⟩
      exact .ret ⟨_, rfl, rfl, (cover_done f).trans d⟩
    split at f <;> rename_i c2
    · rw [if_pos (by scalar_tac)]
      refine spec_bind (show_spec m1.2.1 f) ?_
      rintro _ ⟨rfl, g⟩
      obtain ⟨_, _, rfl⟩ := calm_digits _ _ f
      rw [if_neg (by scalar_tac), bind_tc_ok]
      exact .ret ⟨_, rfl, rfl, g.trans d⟩
    · rw [if_neg (by scalar_tac), bind_tc_ok, if_neg (by scalar_tac), bind_tc_ok]
      cases pure_some f
      exact .ret ⟨_, rfl, rfl, d⟩
  · rintro i k it it' _ err r hi hk en ⟨rfl, d⟩
    simp [kits.Batch.work_loop.body, en, answer, core.result.Result.is_ok, d]
  · rintro it it' _ en ⟨rfl, -⟩
    simp [kits.Batch.work_loop.body, en]
theorem step_spec [X : serac.Ext] {p sh} {b : kits.Batch} {k reply a} (hp : Row p) (hb : Shaped p b.layout)
    (e : round (turn p b.layout) b.run k reply = ok (some a)) : kits.Batch.step b sh k reply ⦃ r b' => r = a.1 ∧ b' = ⟨a.2, b.layout⟩ ⦄ := by
  unfold kits.Batch.step
  rcases round_cases e with ⟨err, s, f, rfl⟩ | ⟨u, s, z, f, g, rest⟩ <;> rw [f]
  · simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
  obtain ⟨⟨_, _⟩, w, rfl, rfl⟩ := spec_imp_exists (turn_spec (sh := sh) (b := ⟨s, b.layout⟩) hp hb g)
  obtain ⟨err | _, s'⟩ := z
  · simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, kits.Batch.checked, w, answer, core.result.Result.is_err, rest.1, rest.2]
  · obtain ⟨a1, a2⟩ := a
    simp [core.result.Result.Insts.CoreOpsTry.branch, kits.Batch.checked, w, answer, core.result.Result.is_err, show _ = ok (a1, a2) from rest]

end Refine.Serac.Proof.Kits
