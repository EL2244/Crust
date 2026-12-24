import DealtWrap.LowFirst.Witness.Rate
import DealtWrap.Witness.Cuts
import DealtWrap.Witness.Play
/-! # Points of runs, and the controls -/
noncomputable section
namespace DealtWrap.LowFirst.Witness
open Common Finset Classical Function DealtWrap.Protocol
open DealtWrap.Protocol.Witness (five members slot sum_honest test_zero zero_mem)
open Gyre.Online (Bounds bounds mem_boxInt maskSample masks)
open DealtWrap.Witness (wide)
set_option synthInstance.maxSize 4096
attribute [local irreducible] check onVec onDig Protocol.star sampleInBall lock response Passes stored

/-- Beside each `ψ` that meets (a), some text passes the test. -/
theorem test_some {A s c} (hb : Bounds c s (image A s)) (w1 : Vec 6 (ZMod 16)) {psi} (h : Inside psi) :
    ∃ v : Text 1536 19, Test A (image A s) c w1 psi v.vals := by
  have low (y : Fq) : ∃ top < 2 ^ 19, ∃ r < 16, (y + 16 * ((top : ℕ) : Fq)).val = 4190080 - r := by
    refine ⟨(4190080 - y).val / 16, lt_of_le_of_lt (Nat.div_le_div_right (ZMod.val_lt _).le) (by norm_num [q]),
      (4190080 - y).val % 16, Nat.mod_lt _ (by norm_num), ?_⟩
    have lt := Nat.mod_lt (4190080 - y).val (show 0 < 16 by norm_num)
    have e : y + 16 * (((4190080 - y).val / 16 : ℕ) : Fq) = ((4190080 - (4190080 - y).val % 16 : ℕ) : Fq) := by
      have := congrArg (Nat.cast : ℕ → Fq) (Nat.div_add_mod (4190080 - y).val 16)
      rw [ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_mul] at this
      rw [Nat.cast_sub (by omega)]
      simp only [Nat.cast_ofNat] at this ⊢
      linear_combination this
    rw [e, ZMod.val_natCast_of_lt (by unfold q; omega)]
  choose top ht r hr e using fun j => low ((raised A psi - 16 • scale c (image A s)) j)
  refine ⟨.of 19 top, ?_⟩
  rw [Text.vals_of ht]
  refine ⟨h, fun j => ?_, (card_eq_zero.2 (filter_eq_empty_iff.2 fun j _ => ?_)).trans_le (Nat.zero_le _)⟩
  all_goals
    have := ZMod.val_lt (w1 j); have := abs_le.1 (hb.low j); have := hr j
    simp only [e]
    omega
attribute [local irreducible] Test Inside wide

def tells (ct ct₀ : Text 1536 19) : Dig := if ct = ct₀ then 0 else 1
theorem tells_eq {a b c} (h : tells a b = tells c c) : a = b := by
  rw [tells, tells, if_pos rfl] at h
  by_contra n
  rw [if_neg n] at h
  exact absurd (congrFun h 0) (by decide)
attribute [local irreducible] tells
/-- A function that tells the true keys and the true text from the others. -/
def Gp (m : Vec 5 ℤ) (pt : K × K) (ct₀ : Text 1536 19) : (z : Oracle five) → z.Answer
  | .padW .. => 0 | .padV .. => 0 | .digV .. => 0 | .dig _ k _ _ => if k = 0 then 1 else 0 | .stream .. => 0 | .request _ => 0 | .tag .. => 0
  | .padL .. => 0 | .digL _ _ ct => tells ct ct₀ | .mask _ a b => if (a, b) = pt then m else if m = 0 then 1 else 0
theorem Gp_digL (m pt ct₀ a κ ct) : Gp m pt ct₀ (.digL a κ ct) = tells ct ct₀ := rfl
theorem ranged (W : World) {m pt ct} (hm : m ∈ (boxInt 5 (-288) 575).support) : World.Ranged { W with G := Gp m pt ct } := fun z => by
  cases z
  case stream => exact mem_boxInt fun i => by simp [Gp]
  case mask =>
    simp only [Gp]
    split_ifs
    exacts [hm, mem_boxInt fun i => by simp, mem_boxInt fun i => by simp]
  all_goals exact PMF.mem_support_uniformOfFintype _
def spot : Change → K × K | .locks => (1, 0) | .free => (0, 1) | _ => (1, 1)
variable (W : World) (ch : Change) (p : Plan) (m : Pair) (xi : Vec 5 (ZMod M)) (u : Vec 6 (ZMod 16))
def world : World := { W with G := Gp m.1 (spot ch) (.of 19 fun j => ((Drawn.of W.A (maskSample W.A m) xi u).V j).val / 16) }
/-- Draws with the vector 8, both keys 1, the key 1 for the texts, and the given masks, nonce and digits. -/
def plant : Full := ⟨world W ch m xi u, ch, ⟨0, 0, 0, 0, []⟩, p, fun i => if i = 2 then ((0, Pi.single 0 1, 4 - modq W.s.1, 0, 0), 0) else 0, 0,
  fun i => if i = 2 then ((1, xi), 0) else 0, fun i => if i = 2 then (0, 1) else 0, 1, m.2, u⟩
theorem plant_keys : (plant W ch p m xi u).sum.1 = (0, Pi.single 0 1, 4 - modq W.s.1, 0, 0) := by rw [Full.sum, sum_honest]; simp [plant]
theorem plant_ok : (plant W ch p m xi u).Ok := fun j => by
  rw [Full.D_eq, plant_keys, show modq (plant W ch p m xi u).W.s.1 + 4 + (4 - modq W.s.1) = 8 by change modq W.s.1 + _ + _ = _; ring]
  exact le_of_eq (by decide +kernel : 8 = (8 : Fq).val)
theorem plant_try : (plant W ch p m xi u).tsum.1 = (1, xi) := by rw [Full.tsum, sum_honest]; simp [plant]
theorem plant_free : (plant W ch p m xi u).msum.2 = 1 := by rw [Full.msum, sum_honest]; simp [plant]
theorem plant_m : (plant W ch p m xi u).m = m.1 := by
  rw [Full.m, plant_free]
  have (a b ct) (h : (a, b) = spot ch) : Gp m.1 (spot ch) ct (.mask slot a b) = m.1 := if_pos h
  cases ch <;> exact this _ _ (.of 19 fun j => ((Drawn.of W.A (maskSample W.A m) xi u).V j).val / 16) rfl
theorem plant_d : (plant W ch p m xi u).d = Drawn.of W.A (maskSample W.A m) xi u := by rw [Full.d, plant_m, plant_try]; rfl
theorem plant_digL (κ ct) : (plant W ch p m xi u).W.G (.digL slot κ ct) =
    tells ct (.of 19 fun j => ((Drawn.of W.A (maskSample W.A m) xi u).V j).val / 16) := by
  exact Gp_digL m.1 (spot ch) _ _ _ _
theorem move_free (G a b c) : Change.move .free G (.mask slot a c) = Change.move .free G (.mask slot b c) := by rw [Change.move, Change.move]
theorem move_locks (G a b c) : Change.move .locks G (.mask slot c a) = Change.move .locks G (.mask slot c b) := by
  rw [Change.move, Change.move]
theorem other_ne (m : Vec 5 ℤ) : (if m = 0 then 1 else 0 : Vec 5 ℤ) ≠ m := by
  split_ifs with c
  exacts [c ▸ fun e => absurd (congrFun e 0) (by simp), Ne.symm c]
theorem one_ne : (0 : K) ≠ 1 := fun e => absurd (congrFun e 0) (by decide +kernel)
/-- In the protocol as it stands the mask stays shut if one of the two sums is false. -/
theorem shut (h : ¬ (plant W .none p m xi u).F ∨ (plant W .none p m xi u).key ≠ 1) : (plant W .none p m xi u).mask ≠ m.1 := by
  have : ((plant W .none p m xi u).key, (plant W .none p m xi u).free) ≠ (1, 1) := fun e => h.elim (fun n => one_ne (by
    rw [← (Prod.mk.inj e).2, Full.free, Full.gives, Full.gives, if_neg n, if_neg n]; simp [Full.mine, plant])) fun n => n (Prod.mk.inj e).1
  exact (if_neg this).trans_ne (other_ne _)

/-- A true draw that meets (a) and fails the test. -/
theorem failing : ∃ (W : World) (m : Pair) (xi : _) (u : _), m.1 ∈ (boxInt 5 (-288) 575).support ∧ m.2 ∈ (boxInt 6 (-9) 17).support ∧
    ∀ ch p, p.own = none → Inside (plant W ch p m xi u).tv.2.1 ∧ ¬ Passes .L W.A W.t (plant W ch p m xi u).c (plant W ch p m xi u).tv := by
  obtain ⟨H, A, s, k, mu, m, xi, u, h1, h2, hm, ok, no⟩ := DealtWrap.Witness.wider.2.2.1
  obtain ⟨pts, hp⟩ := (sharing five s).support_nonempty
  have r := Gyre.Online.inRange_of_mem hm
  refine ⟨⟨Gp 0 0 0, fun _ => H (take 48 (H (mu ++ w1Encode (Drawn.of A (maskSample A m) xi u).w1))), (0, A), s, ⟨h1, h2⟩, pts, hp⟩, m, xi, u,
    mem_boxInt fun i => by have := r.1 i; omega, mem_boxInt fun i => by have := r.2 i; omega, fun ch p _ => ?_⟩
  rw [Full.tv, plant_d]
  refine ⟨by unfold Inside; exact ok.1, fun c => DealtWrap.Witness.noneStrays.2 ⟨H, A, s, k, mu, m, xi, u, h1, h2, hm, ?_, no⟩⟩
  refine (DealtWrap.Witness.noneStrays.1 ..).2 ?_
  cases k
  exacts [(DealtWrap.Witness.bothKinds A s _ _ xi u h1).2 c, c]

theorem inside_points : (∀ W o (x : End W .inside o {}), x.Fit → x.v.locked ∧ x.Opened) ∧
    (∀ W : World, ∃ G o, World.Ranged { W with G := G } ∧
      ∃ x : End { W with G := G } .inside o {}, x.Fit ∧ ¬ Inside x.view.2.1) ∧
    ∀ W o p (x : End W .none o p), x.v.locked → Inside x.v.psi := by
  refine ⟨fun W o x h => ?_, fun W => ⟨_, _, ranged W (m := 0) (mem_boxInt fun i => by simp),
    (plant W .inside {} 0 0 0).end' zero_mem (plant_ok _ _ _ _ _ _), (End.fit _ rfl).2 (plant_ok _ _ _ _ _ _), fun c => ?_⟩, fun W o p x l => ?_⟩
  · obtain ⟨f, rfl, hc, rfl, hp, -, ok, e1, -, -, g2⟩ := x.live (.inl h)
    rewrite [End.Opened, e1, g2]
    exact ⟨f.locked_iff.2 (.inl hc), by rw [Full.top_true (by rw [hp]) ok (.inl hc)]; exact f.vals_V⟩
  · change Inside (plant W .inside {} 0 0 0).tv.2.1 at c
    rw [Full.tv, plant_d, Full.c, cOf] at c
    generalize (plant W .inside {} 0 0 0).W.H _ = o at c
    unfold Inside at c
    exact Protocol.Witness.zero_out o W.short.1 c
  · obtain ⟨f, rfl, hc, rfl, rfl, -, -, e1, -⟩ := x.live (.inr (.inl l))
    rw [e1] at l ⊢
    exact (f.locked_iff.1 l).resolve_left (by rw [hc]; nofun)

theorem needsTest : NeedsTest := by
  obtain ⟨W, m, xi, u, m1, m2, bad⟩ := failing
  have lk (ch p) (h : p.own = none) : (plant W ch p m xi u).view.locked :=
    (Full.locked_iff _).2 (.inr (by rw [Full.psi_eq _ (plant_ok _ _ _ _ _ _)]; exact (bad ch p h).1))
  refine ⟨fun W o ch hc x l => ?_, fun ch _ => ⟨_, _, ranged W m1, (plant W ch {} m xi u).end' m2 (plant_ok _ _ _ _ _ _), lk ch {} rfl,
    (bad ch {} rfl).2⟩, _, _, ranged W m1, (plant W .none {} m xi u).end' m2 (plant_ok _ _ _ _ _ _), lk _ {} rfl, (bad _ {} rfl).2, ?_⟩
  · obtain ⟨f, rfl, rfl, rfl, hp, -, ok, e1, -, -, g2⟩ := x.live (.inr (.inl l))
    rw [e1] at l ⊢
    have L := f.locked_iff.1 l
    rw [g2]
    change f.mask = f.m
    rw [Full.mask, Full.m, Full.key_true (by rw [hp]) ok L]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with c | c
    · rw [f.free_eq ((Full.F_iff hp ok (by rw [c]; nofun)).2 ⟨L, .inl c⟩)]
    · rw [c]
      exact move_locks ..
  · refine (shut W {} m xi u (.inl fun F => (bad .none {} rfl).2 ?_)).trans_eq (plant_m W .none {} m xi u).symm
    exact ((Full.F_iff rfl (plant_ok _ _ _ _ _ _) fun e => Change.noConfusion e).1 F).2.resolve_left nofun

theorem digest_points : (∀ W o v (x : End W .digest o { fake := some v }), x.v.freed → x.v.mask = x.e.m) ∧
  (∃ W o v, World.Ranged W ∧ ∃ x : End W .digest o { fake := some v }, x.v.freed ∧ ¬ x.Passes) ∧
  ∃ W o v, World.Ranged W ∧ ∃ x : End W .none o { fake := some v }, x.v.locked ∧ x.v.mask ≠ x.e.m ∧
    Test W.a₀.2 (image W.a₀.2 W.s) x.v.c x.e.d.w1 x.v.psi v.vals := by
  obtain ⟨W, m, xi, u, m1, m2, bad⟩ := failing
  obtain ⟨v, hv⟩ := test_some (A := W.A) (c := (plant W .none {} m xi u).c) (bounds _ W.short _) (plant W .none {} m xi u).d.w1 (bad .none {} rfl).1
  have same (ch) : let f := plant W ch { fake := some v } m xi u; f.L ∧ Test W.A W.t f.c f.d.w1 f.psi v.vals ∧ f.shown = (1, v) := by
    intro f
    have L : f.L := .inr (by rw [f.psi_eq (plant_ok _ _ _ _ _ _)]; exact (bad ch _ rfl).1)
    have c : f.c = (plant W .none {} m xi u).c := by rw [Full.c, Full.c, Full.w1_eq rfl, Full.w1_eq rfl, plant_d, plant_d]; rfl
    refine ⟨L, ?_, by rw [Full.shown, Full.key_true rfl (plant_ok _ _ _ _ _ _) L]; exact Prod.ext rfl (add_zero v)⟩
    rw [f.psi_eq (plant_ok _ _ _ _ _ _), Full.tv, c, plant_d]
    rwa [Full.tv, plant_d] at hv
  refine ⟨fun W o v x l => ?_, ⟨_, _, v, ranged W m1, (plant W .digest _ m xi u).end' m2 (plant_ok _ _ _ _ _ _), (Full.freed_iff _).2
    ⟨(same _).1, .inl rfl, .inr ?_⟩, (bad _ _ rfl).2⟩, _, _, v, ranged W m1, (plant W .none _ m xi u).end' m2 (plant_ok _ _ _ _ _ _),
    (Full.locked_iff _).2 (same _).1, (shut W _ m xi u (.inl fun F => ?_)).trans_eq (plant_m W .none { fake := some v } m xi u).symm, (same _).2.1⟩
  · obtain ⟨f, rfl, hc, rfl, hp, -, ok, e1, -, -, g2⟩ := x.live (.inr (.inr l))
    rw [e1] at l ⊢
    rw [g2]
    change f.mask = f.m
    rw [Full.mask, Full.m, Full.key_true (by rw [hp]) ok (f.freed_iff.1 l).1, f.free_eq (f.freed_iff.1 l)]
  · rw [(same _).2.2, Full.w1_eq rfl]
    exact (congrArg (fun z : Text 1536 19 => Test _ _ _ _ _ z.vals) (sub_zero v)).mpr (same _).2.1
  · have d := F.2.1.resolve_left nofun
    have tv : (plant W .none { fake := some v } m xi u).ctV₀ = .of 19 fun j => ((Drawn.of W.A (maskSample W.A m) xi u).V j).val / 16 := by
      rw [Full.ctV₀, Full.textV, plant_d]; exact add_zero _
    rw [(same _).2.2, Full.dgV_eq rfl, Full.dgV₀, tv] at d
    rw [plant_digL, plant_digL] at d
    have e : v = _ := tells_eq d
    have t := (same .none).2.1
    rw [Full.psi_eq _ (plant_ok _ _ _ _ _ _), e, ← plant_d W .none { fake := some v }] at t
    exact (bad .none _ rfl).2 ((Full.passes_iff' (bad .none _ rfl).1).2 (Full.vals_V _ ▸ t))

theorem own_F (f : Full) {w v} (ho : f.p.own = some (w, v)) (t : Test f.W.A f.W.t f.c f.w1 f.psi v.vals) : f.F ∧ f.k = 0 := by
  have sh : f.shown = (0, f.ctV) := by rw [Full.shown, ho]; rfl
  have ct : f.ctV - f.W.G (.padL slot 0) = v := by rw [Full.ctV, ho]; exact add_sub_cancel_right ..
  exact ⟨⟨.inr (Full.inside_of t), .inr (by rw [sh, Full.dgV, ho]; rfl), .inr (by rw [sh, ct]; exact t)⟩, by rw [Full.k, ho]; rfl⟩
theorem plant_dig (k c d) : (plant W ch p m xi u).W.G (.dig slot k c d) = if k = 0 then 1 else 0 := rfl
theorem plant_κ : (plant W ch p m xi u).κ = 1 := rfl
theorem view_psi (A b xi u s c) : ((Drawn.of A b xi u).view .L s c).2.1 = xi + fun i => ((scale c s.1 i : ℤ) : ZMod M) := rfl
theorem own_point {v : Text 1536 19} (hv : v.vals = fun _ => 0) (w) : let f := plant W ch { own := some (w, v) } 0 (wide 0) 0
    f.F ∧ f.dg = 1 ∧ f.dg₀ = 0 := by
  intro f
  have := own_F f rfl (by
    rw [hv, f.psi_eq (plant_ok _ _ _ _ _ _), Full.tv, plant_d, view_psi]
    exact test_zero (s := W.s) (A := W.A) (c := f.c) (by rw [Full.c, cOf]; exact bounds _ W.short _) _)
  refine ⟨this.1, by rw [Full.dg, plant_dig, this.2, if_pos rfl], ?_⟩
  rw [Full.dg₀, plant_dig, plant_try, if_neg fun e => absurd (show (1 : ZMod 2) = 0 from congrFun (congrFun e 0) 0) (by decide)]
theorem needsLocks : NeedsLocks := by
  obtain ⟨v, hv⟩ : ∃ v : Text 1536 19, v.vals = fun _ => 0 := ⟨_, Text.vals_of fun _ => by norm_num⟩
  have ne (W : World) (ch) : (plant W ch { own := some (0, v) } 0 (wide 0) 0).dg ≠ (plant W ch { own := some (0, v) } 0 (wide 0) 0).dg₀ := by
    rw [(own_point W ch hv 0).2.1, (own_point W ch hv 0).2.2]; exact fun e => absurd (congrFun e 0) (by decide)
  have z : (0 : Vec 5 ℤ) ∈ (boxInt 5 (-288) 575).support := mem_boxInt fun i => by simp
  refine ⟨fun W o w x l => ?_, fun W => ⟨_, _, (0, v), ranged W z, (plant W .free { own := some (0, v) } 0 (wide 0) 0).end' zero_mem
    (plant_ok _ _ _ _ _ _), (Full.freed_iff _).2 (own_point W _ hv 0).1, ne W _⟩, fun W => ⟨_, _, (0, v), ranged W z,
    (plant W .none { own := some (0, v) } 0 (wide 0) 0).end' zero_mem (plant_ok _ _ _ _ _ _), (Full.freed_iff _).2 (own_point W _ hv 0).1,
    (Full.free_eq _ (own_point W _ hv 0).1).trans (Full.msum_eq _).symm, ne W _,
    (shut W _ 0 (wide 0) 0 (.inr fun k => ?_)).trans_eq (plant_m W .none { own := some (0, v) } 0 (wide 0) 0).symm⟩⟩
  · obtain ⟨f, rfl, hc, rfl, hp, -, ok, e1, -, -, g2⟩ := x.live (.inr (.inr l))
    rw [e1] at l ⊢
    rw [g2]
    change f.mask = f.m
    rw [Full.mask, Full.m, f.free_eq (f.freed_iff.1 l), hc]
    exact move_free ..
  · rw [Full.key_eq _ (plant_ok _ _ _ _ _ _) (own_point W _ hv 0).1.1, plant_keys, (own_point W _ hv 0).2.1, (own_point W _ hv 0).2.2,
      onDig_single, onDig_single, plant_κ] at k
    have := congrFun (add_eq_left.1 k) 0
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Pi.zero_apply] at this
    exact Protocol.Witness.Point.w01.1 this
end DealtWrap.LowFirst.Witness
