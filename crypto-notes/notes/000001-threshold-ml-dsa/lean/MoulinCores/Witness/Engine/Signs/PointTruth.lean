import MoulinCores.Witness.Engine.Signs.Plan

/-! # The values at the message, on frames with tags or with none -/
noncomputable section
namespace MoulinCores.Run.Signs
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest Run.Honest Wired Circuits Run.Honest.Point
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {X : F.Rules ∅ C'} {c : p.Crew} {key : Key}

variable (key) in
/-- The points of `j` in the result `r` are those of the outputs of a run. -/
def Pointed (P : (F.setting ∅ C').Program) (a : F.Sources × F.Values) (e : F.Values) (z : (F.setting ∅ C').Outs) (j : p.Party) (r : (F.setting ∅ C').Result) : Prop :=
  ∀ κ o sl, (∀ v, P.out κ o = some v → v.wire.slot = sl) → ((r.held κ o).map (·.point)).getD 0 =
    (F.kind κ).pts.fill ((F.kind κ).slot sl) C'.1 (((P.out κ o).map fun v => P.wire v.wire none (handOf key a) e).getD 0) (z κ o) j

theorem truth {m a₀ out s} (J : Joined X m) (ha : a₀.val = 0) (bk : Booked c key s) (gs : Program → F.Dg) (a : Program → F.Sources × F.Values)
    (w : Program → p.Party → F.Index → Vec 6 Fq) (e : Program → F.Values) (z : Program → (F.setting ∅ C').Outs)
    (tr : ∀ k, (prog X c k (gs k)).TrueRun (handOf key (a k)) (w k) (e k)) (eo : out (.terms a₀) = e .attempts (.terms a₀))
    (tm : Termed c (order c .attempts (gs .attempts) fun _ => gs .attempts) (prog X c .attempts (gs .attempts)) (handOf key (a .attempts)) a₀ (w .attempts) (e .attempts))
    (nv : ∀ l ∈ p.signers c, e .attempts (.void a₀ l) = 0)
    (res : ∀ j ∈ p.signers c, ∀ k, ∃ r, s.results j (turnOf k) = some r ∧ (k = .attempts → r.shown (.terms a₀) = e k (.terms a₀)) ∧
      Pointed key (prog X c k (gs k)) (a k) (e k) (z k) j r) :
    ∃ (V : Vault p) (hd : F.rings.Holds), let h (k : Program) := handOf (C' := C') key (a k)
      let U (i : Place) : ℕ := ∑ l, number fun b => part (h .attempts).t (F.holder c i l) (·.1.dither a₀ l i b)
      let y := ∑ j ∈ p.signers c, s.noise (2, 0) j; let t := V.tries (2, 0); let n := V.nonces (1, 0)
      ReadyAt c key 2 none hd s V (leadOf a₀ out) ∧
      ((n.x = fun i => F.nonce.value fun v => gateBits (h .nonces).t (e .nonces) a₀ i (.inl v)) ∧ n.known = 0 ∧ n.hidden = (a .nonces).1.r a₀ ∧
        n.reply = (fun i => (cross n.x key.2.1 i : Short)) - ∑ U, n.known U - n.hidden) ∧
      V.kits (0, 0) = ⟨0, (a .kits).1.mask a₀, number (F.kit.coinBits ((a .kits).1.coin a₀))⟩ ∧ t.dither = (fun i => (U i : ZMod 16)) ∧
      t.noise = (centred y, centred (∑ j ∈ p.signers c, w .attempts j a₀ - key.1.2.app y) + fun i => ((U i / 16 : ℕ) : ℤ)) ∧ (∃ d, Rounded key d V) ∧
      ∀ (hl : p.Party → ℕ → Option (F.setting ∅ C').Result) j r₀ r₁, hl j 0 = some r₀ → hl j 1 = some r₁ →
        Pointed key (prog X c .kits (gs .kits)) (a .kits) (e .kits) (z .kits) j r₀ → Pointed key (prog X c .nonces (gs .nonces)) (a .nonces) (e .nonces) (z .nonces) j r₁ →
        let u := Frame.Home.points { s with results := hl } key j 0 (1, 0) (0, 0)
        let v := hd.zip (Wire.values key ({ lead := update 0 (2, 0) (leadOf a₀ out) } : Wire.Desk F.rings) V (2, 0) (0, 0)) (F.rings.pointOf C'.1 j)
        u.product = v.product ∧ u.mask = v.mask ∧ u.cells = v.cells := by
  obtain ⟨d, d₁, d₂, d₃⟩ := tm
  unfold prog at d₂
  have ok := J.frame
  have most : 0 < F.most := ha ▸ a₀.2
  have sz := ok.engine.1.sizes
  have has (k) : (order (F := F) c k (gs k) fun _ => gs k).Has k a₀ := ⟨rfl, ha.trans_lt Nat.one_pos⟩
  obtain ⟨n, n₀, n₁, n₂, n₃, n₄⟩ := nonce_true ok (tr .nonces) (has _)
  obtain ⟨k₁, k₂, k₃⟩ := kit_true ok (tr .kits) (has _)
  set κ : Kit := ⟨0, (a .kits).1.mask a₀, number (F.kit.coinBits ((a .kits).1.coin a₀))⟩
  obtain ⟨lt, tl⟩ := total_rule ⟨sz.2.1, sz.2.2.1⟩ d₁
  choose m m₁ m₂ m₃ m₄ using attempt_true ok (tr .attempts) J.profile (has _) (fun _ => ⟨has _, rfl⟩) lt
  set o := order (F := F) c .attempts (gs .attempts) fun _ => gs .attempts
  set h := handOf (C' := C') key (a .attempts)
  set J' := Order.sumOfCells a₀ (e .attempts) with hJ
  let U (i : Place) : ℕ := ∑ l, number fun b => part h.t (F.holder c i l) (·.1.dither a₀ l i b)
  let y := ∑ j ∈ p.signers c, s.noise (2, 0) j
  let y' := centred (∑ j ∈ p.signers c, w .attempts j a₀ - key.1.2.app y)
  let carry : Vec 6 ℤ := fun i => (U i / 16 : ℕ)
  let V : Vault p := { nonces := fun _ => n, kits := fun _ => κ, tries := fun _ => {
    plan := ⟨∅, (1, 0), ⟨0, 0⟩, 0⟩, dither := fun i => U i, noise := (centred y, y' + carry)
    point := fun i => coreValue o h.t h.car a₀ i + 16 * p.moved J' i, arc := fun i => (U i : ZMod 16) - m i } }
  let lead : High := fun i => (J' i / 2 ^ (p.r - 4) : ℕ)
  have ld : leadOf a₀ out = lead := by funext i; simp only [leadOf, lead, hJ, Order.sumOfCells, Order.reply, eo]
  let hd : F.rings.Holds := { (default : F.rings.Holds) with
    top x := (F.groupSlot 0 (F.e.seat x.1).1, fun j => F.embE (z .attempts .bit (.inr (.inl (a₀, x))) j))
    point i := ((default : F.Position), fun j => F.embQ (z .attempts .residue (true, a₀, i) j))
    product i := ((default : F.Position), fun j => F.embP (z .nonces .wide (a₀, some i) j))
    mask := ((default : F.Position), fun j => F.embP (z .kits .wide (a₀, none) j))
    cells i := (F.kitSlot 0, fun j => F.embE (z .kits .bit (.inr (.inr (a₀, i))) j)) }
  have pl : Placed hd := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl⟩
  have early (s' : F.Home ∅ C') (b : Name) (j r₀ r₁) (e₀ : s'.results j 0 = some r₀) (e₁ : s'.results j 1 = some r₁)
      (p₀ : Pointed key (prog X c .kits (gs .kits)) (a .kits) (e .kits) (z .kits) j r₀)
      (p₁ : Pointed key (prog X c .nonces (gs .nonces)) (a .nonces) (e .nonces) (z .nonces) j r₁) :
      let u := s'.points key j b (1, 0) (0, 0)
      let v := hd.zip (Wire.values key ({ lead := update 0 (2, 0) lead } : Wire.Desk F.rings) V (2, 0) (0, 0)) (F.rings.pointOf C'.1 j)
      u.product = v.product ∧ u.mask = v.mask ∧ u.cells = v.cells := by
    refine ⟨funext fun i => ?_, ?_, funext fun i => ?_⟩ <;> simp only [Home.points]
    · rw [point_at (n := 1) ha e₁, p₁ _ _ default fun u hu => by cases (if_pos (has _)).symm.trans hu; rfl, prog, show Option.getD _ _ = _ from n₄ i]
      exact map_fill' F.embP ok.points.2 (F.isSlotP _) (ok.slots.2 _) ..
    · rw [point_at (n := 0) ha e₀, p₀ _ _ default fun u hu => by cases (if_pos (has _)).symm.trans hu; rfl, prog, show Option.getD _ _ = _ from k₂]
      exact map_fill' F.embP ok.points.2 (F.isSlotP _) (ok.slots.2 _) ..
    · rw [point_at (n := 0) ha e₀, p₀ _ _ (F.kitSlot 0) fun u hu => by cases (if_pos (has _)).symm.trans hu; exact congrArg F.kitSlot ha,
        prog, show Option.getD _ _ = _ from k₃ i]
      refine (map_fill' F.embE F.pointsE.1 (F.isSlotE _) (F.pointsE.2 _) ..).trans ?_
      rw [apply_ite (upE F), apply_ite F.embE, map_one, map_one, map_zero, map_zero]; rfl
  have pts (j) (hj : j ∈ p.signers c) : s.lead j (2, 0) = lead ∧ s.points key j (2, 0) (1, 0) (0, 0) =
      hd.zip (values key { lead := update 0 (2, 0) lead } V (2, 0) (0, 0)) (F.rings.pointOf C'.1 j) := by
    obtain ⟨x₀, e₀, -, p₀⟩ := res j hj .kits
    obtain ⟨x₁, e₁, -, p₁⟩ := res j hj .nonces
    obtain ⟨x₂, e₂, sh, p₂⟩ := res j hj .attempts
    obtain ⟨u₁, u₂, u₃⟩ := early s (2, 0) j x₀ x₁ e₀ e₁ p₀ p₁
    refine ⟨funext fun i => ?_, ?_⟩
    · obtain ⟨a', h'⟩ := a₀
      obtain rfl : a' = 0 := ha
      rw [Home.lead, dif_pos h', show s.results j (2, 0).1 = _ from e₂]
      simp only [Option.elim_some, lead, hJ, Order.sumOfCells, Order.reply, sh rfl]
    rw [Home.points, Rings.Outputs.zip, bk.keyed.2, Rings.Outputs.mk.injEq]
    refine ⟨funext fun x => ?_, funext fun i => ?_, rfl, rfl, u₁, rfl, u₂, u₃⟩
    · rw [point_at (n := 2) ha e₂, p₂ _ _ (F.groupSlot 0 (F.e.seat x.1).1) fun u hu => by
        cases (if_pos (has _)).symm.trans hu; exact congrArg (F.groupSlot · _) ha]
      refine (map_fill' F.embE F.pointsE.1 (F.isSlotE _) (F.pointsE.2 _) ..).trans ?_
      rw [prog, show Option.getD _ _ = _ from m₄ x.1 x.2, emb_up]
      simp only [values, Rings.digitsOf, update_self]; rfl
    · rw [point_at (n := 2) ha e₂, p₂ _ _ default fun u hu => by cases (if_pos (has _)).symm.trans hu; exact slot_core ..]
      erw [point_value (has _)]
      exact map_fill' F.embQ ok.points.1 (F.isSlotQ _) (ok.slots.1 _) ..
  obtain ⟨_, _, rq⟩ := bk.requests
  have st := bk.still.1
  have ready : ReadyAt c key 2 none hd s V lead :=
    ⟨bk.keyed.1, ⟨bk.keyed.2, pl⟩, ⟨⟨_, by rw [rq]; rfl, rfl, if_pos most, fun _ => rfl⟩, _, by rw [rq]; rfl, rfl⟩,
      ⟨by rw [st.1], by rw [st.2.1], by rw [st.2.2.1], st.2.2.2.1, st.2.2.2.2, bk.still.2⟩, bk.held, pts, rfl, modq_centred y⟩
  refine ⟨V, hd, ld ▸ ready, ⟨n₀.1, n₀.2.1, n₀.2.2, n₂⟩, rfl, rfl, rfl, ?_, fun hl j r₀ r₁ e₀ e₁ p₀ p₁ => ld ▸ early { s with results := hl } 0 j r₀ r₁ e₀ e₁ p₀ p₁⟩
  have void (j) (hj : j ∈ p.signers c) : ¬ Order.Void (d j) := fun v =>
    absurd (((if_pos v).symm.trans (d₃ j hj).symm).trans (nv j hj)) (by decide : ¬ (1 : Bit) = 0)
  have len : ((p.signers c).toList.map d).length ≤ p.T := by simp [J.profile.sizes.2.2 c]
  have hU : ∑ j ∈ p.signers c, d j = ∑ j ∈ p.signers c, w .attempts j a₀ + fun i => ((U i : Fq) - coreValue o h.t h.car a₀ i) * 16⁻¹ := by
    rw [d₂, summed_terms _ _ (has _)]
    simp only [ownTerm_own, sum_add_distrib]
    funext i
    have : ∑ j ∈ p.signers c, ∑ l with F.holder c i l = j, number (fun b => part h.t j (·.1.dither a₀ l i b)) = U i := by
      rw [show U i = _ from (sum_fiberwise_of_maps_to (s := univ) (g := F.holder c i) (fun l _ => (ok.roles c).2.2.2 i l) _).symm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun l hl => by rw [(mem_filter.1 hl).2]
    rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Finset.sum_apply _ _ fun j i => _ * (16 : Fq)⁻¹, ← sum_mul, ← Nat.cast_sum]
    erw [this]
    ring
  refine ⟨_, len, funext fun i => ?_, fun i => ⟨m i, m₁ i, m₂ i, m₃ i, rfl⟩⟩
  have u : (U i : Fq) = 16 * (U i / 16 : ℕ) + ((U i : ZMod 16).val : Fq) := by
    rw [ZMod.val_natCast]; exact_mod_cast congrArg (Nat.cast : ℕ → Fq) (Nat.div_add_mod (U i) 16).symm
  rw [← tl void, sum_map_toList, hU]
  simp only [V, Common.image, modq_add, modq_centred, y', add_sub_cancel, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.ofNat_apply, Dither.modq]
  simp only [modq, carry, Int.cast_natCast]
  linear_combination u + ((U i : Fq) - coreValue o h.t h.car a₀ i) * sixteen_inv

end MoulinCores.Run.Signs
