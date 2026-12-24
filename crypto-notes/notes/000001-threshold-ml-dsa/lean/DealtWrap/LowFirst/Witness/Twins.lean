import DealtWrap.LowFirst.Witness.Points
/-! # The twins of the controls on test (a) and on the digest -/
noncomputable section
namespace DealtWrap.LowFirst.Witness
open Common Finset Classical Function DealtWrap.Protocol
open DealtWrap.Protocol.Witness (five members slot sum_honest test_zero zero_mem)
open Gyre.Online (Bounds bounds mem_boxInt maskSample masks)
set_option synthInstance.maxSize 4096
theorem lock_plain (D rq dg c psi r a R) : lock (some D) rq dg c psi ((0, 0, r, 0, 0), 0) (a, R) = R := by
  simp [lock, macShare, Protocol.star, onVec, onDig]
theorem vals_inj {n b} {x y : Text n b} (h : x.vals = y.vals) : x = y := funext fun i =>
  finFunctionFinEquiv.injective (Fin.ext (congrFun h i))
attribute [local irreducible] check onVec onDig Protocol.star sampleInBall lock response Passes stored Test Inside
def G1 : (z : Oracle five) → z.Answer
  | .padW .. => 0 | .padV .. => 0 | .digV .. => 0 | .dig .. => 0 | .stream .. => 0 | .request _ => 0 | .tag .. => 0
  | .padL _ κ => if κ = 1 then 0 else 1 | .digL .. => 0 | .mask .. => 0
theorem ranged1 (W : World) : World.Ranged { W with G := G1 } := fun z => by
  cases z
  case stream => exact mem_boxInt fun i => by simp [G1]
  case mask => exact mem_boxInt fun i => by simp [G1]
  all_goals exact PMF.mem_support_uniformOfFintype _
def plant1 (W : World) (ch : Change) : Full := ⟨{ W with G := G1 }, ch, ⟨0, 0, 0, 0, []⟩, {},
  fun i => if i = 2 then ((0, 0, 4 - modq W.s.1, 0, 0), 0) else ((0, 0, 0, 0, 0), 0), 0, fun i => if i = 2 then ((0, 0), 1) else ((0, 0), 0), 0, 1, 0, 0⟩
theorem ok1 (W ch) : (plant1 W ch).Ok := fun j => by
  have k : (plant1 W ch).sum.1.2.2.1 = 4 - modq W.s.1 := by rw [Full.sum, sum_honest]; simp [plant1]
  rw [Full.D_eq, k, show modq (plant1 W ch).W.s.1 + 4 + (4 - modq W.s.1) = 8 by change modq W.s.1 + _ + _ = _; ring]
  exact le_of_eq (by decide +kernel : 8 = (8 : Fq).val)
theorem xi1 (W ch) : (plant1 W ch).tsum.1.2 = 0 := by rw [Full.tsum, sum_honest]; simp [plant1]
/-- With the rule, `V` stays shut at a point where (a) fails. -/
theorem inside_twin (W : World) : ∃ G o, World.Ranged { W with G := G } ∧
    ∃ x : End { W with G := G } .none o {}, x.Fit ∧ ¬ Inside x.view.2.1 ∧ ¬ x.Opened := by
  let f := plant1 W .none
  have out : ¬ Inside f.tv.2.1 := fun c => by
    rw [Full.tv, Full.d, xi1, view_psi, Full.c, cOf] at c
    generalize f.W.H _ = o at c
    unfold Inside at c
    exact Protocol.Witness.zero_out o W.short.1 c
  have nL : ¬ f.L := fun l => out (f.psi_eq (ok1 _ _) ▸ l.resolve_left nofun)
  have k1 : (plant1 W .inside).key = 1 := Full.key_true rfl (ok1 _ _) (.inl rfl)
  rw [Full.key, Full.sent, Full.sent, if_pos (.inl rfl), if_pos (.inl rfl), Option.getD_some, Option.getD_some] at k1
  have s2 (a b c d e) : lock (some a) b c d e ((plant1 W .inside).sh 2) ((plant1 W .inside).sh' 2) = 1 := lock_plain ..
  have s3 (a b c d e) : lock (some a) b c d e ((plant1 W .inside).sh 3) ((plant1 W .inside).sh' 3) = 0 := lock_plain ..
  rw [s2, s3, add_zero, add_eq_left] at k1
  have k0 : f.key = 0 := by
    rw [Full.key, Full.sent, Full.sent, if_neg nL, if_neg nL, Option.getD_none, zero_add, zero_add]; exact k1
  refine ⟨_, _, ranged1 W, f.end' zero_mem (ok1 _ _), (End.fit _ rfl).2 (ok1 _ _), out, fun c => ?_⟩
  change (f.ctV - f.W.G (.padL slot f.key)).vals = fun j => (f.d.V j).val / 16 at c
  rw [← f.vals_V, Full.ctV_eq rfl, Full.ctV₀, k0] at c
  have e := vals_inj c
  have p1 : f.W.G (.padL slot f.κ) = 0 := show (if (1 : K) = 1 then (0 : Text 1536 19) else 1) = 0 from if_pos rfl
  have p0 : f.W.G (.padL slot 0) = 1 := show (if (0 : K) = 1 then (0 : Text 1536 19) else 1) = 1 from if_neg one_ne
  rw [p1, p0, add_zero, sub_eq_self] at e
  exact absurd (congrFun (congrFun e 0) 0) (by decide)
/-- With the rule, both members answer only if the digest fits. -/
theorem digest_fits (W o p) (x : End W .none o p) (l : x.v.freed) : W.G (.digL slot x.v.shown.1 x.v.shown.2) = (x.σ.log.kept slot 2).1 := by
  obtain ⟨f, rfl, hc, rfl, rfl, -, -, e1, e2, -⟩ := x.live (.inr (.inr l))
  rw [e1] at l ⊢
  have F := f.freed_iff.1 l
  have kp : f.last.kept slot 2 = (f.dgV, f.w1) := by rw [Full.last, if_pos F.1]; exact (f.opened_at (.inl rfl)).2
  rw [e2]
  change _ = (f.last.kept slot 2).1
  rw [kp]
  exact F.2.1.resolve_left (by rw [hc]; nofun)
theorem needsInside : NeedsInside := ⟨inside_points.1, inside_points.2.1, inside_points.2.2, inside_twin⟩
theorem needsDigest : NeedsDigest := by
  refine ⟨fun W o v x l t => ?_, digest_points.2.1, digest_fits, digest_points.2.2⟩
  have fr : x.v.freed := by
    obtain ⟨f, rfl, hc, rfl, hp, -, ok, e1, -, -, g2⟩ := x.live (.inr (.inl l))
    rw [e1] at l t ⊢
    rw [g2] at t
    have sh : f.shown.2 - f.W.G (.padL slot f.shown.1) = v := by rw [Full.shown, hp]; exact add_sub_cancel_right ..
    exact f.freed_iff.2 ⟨f.locked_iff.1 l, .inl hc, .inr (by rw [sh, Full.w1_eq (by rw [hp])]; exact t)⟩
  exact ⟨fr, digest_points.1 W o v x fr⟩
theorem stockKeys : StockKeys := fun s hs H a₀ => by
  obtain ⟨pts, hp⟩ := (sharing five s).support_nonempty
  exact ⟨⟨⟨Protocol.Witness.G₀, H, a₀, s, Stock.key_short hs, pts, hp⟩, rfl, rfl, rfl⟩, ⟨G1, H, a₀, s, Stock.key_short hs, pts, hp⟩, rfl, rfl, rfl⟩
end DealtWrap.LowFirst.Witness
