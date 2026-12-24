import MoulinCores.Witness.Engine.When.Runs
import MoulinCores.Witness.Engine.Runs.CarriedSigns
import MoulinCores.Proof.Engine.OverRuns
import MoulinCores.Proof.Lift.Range

/-! # From three true runs to the signature -/
noncomputable section
namespace MoulinCores.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest Wired Circuits Point
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {X : F.Rules ∅ C'} {c : p.Crew} {key : Key}

section Keeps
variable {Q Z β σ α : Type} {A : Q → Type} {Y : Z → Type} {E : Ports F ∅ C' Q A Z β Y} {g : (z : Q) → σ → PMF (A z × σ)} {N : Counts}
  {H : Bytes → Out} {T : (z : Wire.Table F.rings) → z.Val}
/-- A move after the message changes the desk alone. -/
theorem late_desk (x s) : ∀ r ∈ (lawWith (stepOn N H T E g key) (lateOn β Y x) s).support, ∃ D, r.2.1 = { s.1 with desk := D } := by
  intro r hr
  obtain ⟨s, u⟩ := s
  have ret {γ : Type} {a : γ} {t : F.Home ∅ C'} {u v} (h : v ∈ (lawWith g (plainOn H T (pure (a, t))) u).support) : v.1.2 = t := by
    rw [mem_lawWith_pure.1 h]
  rcases x with z | z | ⟨x, _, m⟩ <;> rw [lateOn, askOn, lawWith_call] at hr <;> obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  · exact ⟨s.desk, ret (a := H z) hv⟩
  · simp only [Frame.turn] at hv
    split_ifs at hv
    exacts [⟨s.desk, ret (a := some (T (.hash z))) hv⟩, ⟨s.desk, ret hv⟩]
  · simp only [Frame.turn] at hv
    split_ifs at hv
    · rw [plainOn_bind] at hv
      obtain ⟨a, -, hv⟩ := mem_lawWith_seq.1 hv
      split at hv
      · rw [plainOn_bind] at hv
        obtain ⟨b, -, hv⟩ := mem_lawWith_seq.1 hv
        exact ⟨_, ret hv⟩
      · exact ⟨_, ret hv⟩
    · exact ⟨s.desk, ret hv⟩
theorem after_desk (P : Wire.Player F.rings α) (s) : ∀ r ∈ (lawWith (stepOn N H T E g key) (P.via (lateOn β Y)) s).support,
    ∃ D, r.2.1 = { s.1 with desk := D } := by
  induction P using Prog.induction_do generalizing s with
  | hp a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact ⟨_, rfl⟩
  | hs γ l k ih =>
    intro r hr
    simp only [via_bind, via_sample, lawWith_sample_seq, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, -, hr⟩ := hr
    exact ih b s r hr
  | hc x k ih =>
    intro r hr
    simp only [via_bind, via_call] at hr
    obtain ⟨v, hv, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨D, e⟩ := late_desk x s v hv
    obtain ⟨D', e'⟩ := ih v.1 v.2 r hr
    exact ⟨D', by rw [e', e]⟩
end Keeps

section Values
variable {o : F.Order} {L : F.Layout ∅ C'} {a : F.Sources × F.Values} {w : p.Party → F.Index → Vec 6 Fq} {e : F.Values} {a₀ : F.Index}
  (ok : F.Ok) (T : (o.program' L).TrueRun (handOf key a) w e)
/-- The value of an output. -/
abbrev valueOf (P : (F.setting ∅ C').Program) (h : (F.setting ∅ C').Hand) (e : F.Values) (κ : Sort') (n : F.Made κ) : (F.kind κ).P :=
  ((P.out κ n).map fun v => P.wire v.wire none h e).getD 0
include ok T
theorem nonce_true (hx : o.Has .nonces a₀) : ∃ n : Nonce, ((n.x = fun i => F.nonce.value fun v => gateBits (handOf (C' := C') key a).t e a₀ i (.inl v)) ∧
      n.known = 0 ∧ n.hidden = a.1.r a₀) ∧
    size n.x ≤ 28 ∧
    n.reply = (fun i => (cross n.x key.2.1 i : Short)) - ∑ U, n.known U - n.hidden ∧
    (∀ i, valueOf (o.program' L) (handOf key a) e (.short ⟨16, by omega⟩) (a₀, i) = F.short.alg (n.x i)) ∧
    ∀ i, valueOf (o.program' L) (handOf key a) e .wide (a₀, some i) = n.product i := by
  let x : Vec 5 ℤ := fun i => F.nonce.value fun v => gateBits (handOf (C' := C') key a).t e a₀ i (.inl v)
  have val : nonceValue (handOf (C' := C') key a).t e a₀ = fun i => (x i : Short) := funext (nonce_eq T ok.circuits.2.1.1 hx)
  have up0 : up 0 = 0 := by decide +kernel
  refine ⟨⟨⟨0, fun i => e (.cover a₀ i)⟩, x, a.1.r a₀⟩, ⟨rfl, rfl, rfl⟩, size_le_iff_abs.2 fun i => entry_support.1 ?_, funext fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [← ok.circuits.2.1.2]; exact (PMF.mem_support_map_iff ..).2 ⟨_, mem_unif _, rfl⟩
  · have k : keyAt (handOf (C' := C') key a) (F.nonceSlot a₀) = fun i => (key.2.1 i : Short) := funext fun i => by
      rw [keyAt, show (handOf (C' := C') key a).las (.short ⟨16, by omega⟩) (_, i) = F.short.alg (key.2.1 i) from rfl, map_intCast]
      exact rd_intCast _ _ _
    refine (cover_eq T ok.circuits.2.1.1 hx i).trans ?_
    rw [val, k, @Values.twisted_cross exactDraws, tot_hand key _ _ rfl]
    simp
  · exact (congrArg (fun t => (Option.map _ t).getD 0) (if_pos ⟨hx, rfl⟩)).trans ((wire_nonceWire _ T.1 _ a₀ i).trans (congrArg _ (congrFun val i)))
  · refine (congrArg (fun t => (Option.map _ t).getD 0) (if_pos hx)).trans ((wire_product _ _ _ a₀ i).trans ?_)
    rw [tot_hand key _ _ (congrArg Nat.cast up0)]
    simp [Nonce.product, up0]
theorem kit_true (hx : o.Has .kits a₀) : let κ : Kit := ⟨0, a.1.mask a₀, number (F.kit.coinBits (a.1.coin a₀))⟩
    κ.coin ∈ (coin p.k).support ∧ valueOf (o.program' L) (handOf key a) e .wide (a₀, none) = κ.mask ∧
    ∀ i, valueOf (o.program' L) (handOf key a) e .bit (.inr (.inr (a₀, i))) = upE F (if i.val = κ.cell then 1 else 0) := by
  have d0 : down 0 = 0 := by simp [down]
  refine ⟨?_, ?_, fun i => ?_⟩
  · rw [← ok.circuits.2.2.2.2.1]; exact (PMF.mem_support_map_iff ..).2 ⟨_, mem_unif _, rfl⟩
  · refine (congrArg (fun t => (Option.map _ t).getD 0) (if_pos hx)).trans ((wire_drawWide _ _ _ _).trans ?_)
    exact (tot_hand key _ _ rfl).trans (by simp [Kit.mask])
  · refine (congrArg (fun t => (Option.map _ t).getD 0) (if_pos hx)).trans ((wire_cell _ _ _ a₀ i).trans ?_)
    rw [add_eq T ok.circuits.2.2.1 ok.circuits.2.2.2.1 hx, ok.circuits.2.2.2.2.2, difference_eq T hx, tot_hand key _ _ (congrArg Nat.cast d0),
      show (fun b => tot (handOf (C' := C') key a).t (·.1.coin a₀ b)) = a.1.coin a₀ from funext fun _ => tot_hand key _ _ rfl]
    refine congrArg (fun z => upE F (if i.val = z / 2 ^ 35 then 1 else 0)) ((ZMod.natCast_eq_natCast_iff' _ _ _).1 ?_)
    simp only [Pi.zero_apply, d0, sum_const_zero, zero_add]
    rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_zmod_val, sub_add_cancel, Nat.cast_add]
/-- The top and the point of an attempt on new blocks, with the sum `U` of the dithers and a lift in range. -/
theorem attempt_true (pr : p.Ok) (hx : o.Has .attempts a₀) (new : ∀ b, o.New a₀ b) (lt : ∀ i, Order.reply a₀ e i < 2 ^ p.r₂) (i : Place) :
    let h := handOf (C' := C') key a; let J := Order.sumOfCells a₀ e
    let U := ∑ l, number fun b => part h.t (F.holder o.crew i l) (·.1.dither a₀ l i b)
    ∃ n : ℤ, (n : Fq) = coreValue o h.t h.car a₀ i + 16 * p.moved J i ∧ -(p.below i : ℤ) ≤ n ∧ n < Common.q + p.above i ∧
      ∀ b, valueOf (o.program' L) h e .bit (.inr (.inl (a₀, i, b))) = upE F (bitAt ((U : ZMod 16) - n - (J i / 2 ^ (p.r - 4) : ℕ)).val b) := by
  intro h J U
  let ω : F.e.Words := fun g d => larger (part h.t (o.dealer (a₀, g, d)) (·.1.xi (a₀, g, d)))
  have sz := ok.engine.1.sizes
  have grid : p.OnGrid J := fun i => ⟨by
    have := Nat.mul_lt_mul_of_pos_right (lt i) (Nat.two_pow_pos (p.r - p.r₂))
    rwa [← pow_add, Nat.add_sub_cancel' sz.2.1] at this, Dvd.intro_left _ rfl⟩
  have res : F.e.residues ω i = coreValue o h.t h.car a₀ i := by
    rw [coreValue, if_pos (new _)]
    simp only [Engine.residues, Engine.residue, Matrix.mulVec, dotProduct, ω, (encodes.1 _).1, ZMod.natCast_zmod_val]
    rfl
  have rg := pr.range default (F.named default) J (F.e.residues ω) (F.coins ω) i grid
  have am : amend default ω = ω := funext fun g => funext fun d => if_neg fun z => notMem_empty _ z.1
  simp only [ok.lift, am] at rg
  have ar := (inRange F.e p.r p.r₂ (ω (F.e.seat i).1) (F.e.seat i).2 (J i) ok.engine.1 (grid i).1 (grid i).2).2.2.2 U
  refine ⟨_, res ▸ rg.1, rg.2.1, rg.2.2, fun b => (top_value hx T.1 i b).trans (congrArg _ ?_)⟩
  have top := ok.circuits.1.top (ω (F.e.seat i).1) (F.e.seat i).2 (Order.reply a₀ e i)
    (fun l b => part h.t (F.holder o.crew i l) (·.1.dither a₀ l i b)) (lt i)
  have inputs : (fun v => carryBits o h.t e h.car a₀ i (.inl v)) = Sum.elim (F.core.keptBits (fun d => spell (ω (F.e.seat i).1 d)) (F.e.seat i).2)
      fun y => part h.t (F.holder o.crew i y.1) (·.1.dither a₀ y.1 i y.2) := funext fun
    | .inr y => rfl
    | .inl m => (if_pos (new _)).trans (congrArg ((F.core.keep _ m).value ()) (make_eq T (ok.roles _).2.2.1 rfl ok.circuits.1.layered.1 (new _)))
  rw [carry_eq T ok.circuits.1.layered.1 ok.circuits.1.layered.2 ok.engine.2.2 hx, inputs]
  rw [Nat.cast_add] at top
  erw [ar, ← top]
  erw [add_sub_cancel_right, ZMod.val_cast_of_lt (number_lt _), bitAt_number]
  rfl
end Values

/-- With no void term, the reply is that of `Profile.total`. -/
theorem total_rule (sz : p.r₂ ≤ p.r ∧ p.r ≤ 13) {a₀ : F.Index} {e : F.Values} {d : p.Party → Vec 6 Fq} {S : Finset p.Party}
    (he : e (.terms a₀) = rule F C' (.terms a₀) fun j => if j ∈ S then Order.cells (p := p) (d j) else 0) :
    (∀ i, Order.reply a₀ e i < 2 ^ p.r₂) ∧ ((∀ j ∈ S, ¬ Order.Void (d j)) → Order.sumOfCells a₀ e = p.total (S.toList.map d)) := by
  have small : 2 ^ p.r₂ ≤ Common.q := (Nat.pow_le_pow_right two_pos (show p.r₂ ≤ 13 by omega)).trans (by norm_num)
  have rep (i) : Order.reply a₀ e i = (2 * ∑ j, ((if j ∈ S then Order.cells (p := p) (d j) else 0) i).val + 2 ^ (p.r - 4) + p.T + 2 ^ (p.r - p.r₂)) /
      (2 * 2 ^ (p.r - p.r₂)) % 2 ^ p.r₂ := by
    rw [Order.reply, he]; exact ZMod.val_cast_of_lt ((Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le small)
  refine ⟨fun i => rep i ▸ Nat.mod_lt _ (Nat.two_pow_pos _), fun nv => funext fun i => ?_⟩
  have cells : ∑ j, ((if j ∈ S then Order.cells (p := p) (d j) else 0) i).val = ((S.toList.map d).map fun x => (x i).val / ((Common.q - 1) / 2 ^ p.r)).sum := by
    rw [List.map_map, sum_map_toList, ← sum_subset (subset_univ S) fun j _ hj => by simp [hj]]
    refine sum_congr rfl fun j hj => ?_
    rw [if_pos hj, Order.cells, if_neg (nv j hj)]
    exact ZMod.val_cast_of_lt ((Nat.div_le_self ..).trans_lt (ZMod.val_lt _))
  rw [Order.sumOfCells, rep, cells, Profile.total, ← Nat.mul_mod_mul_right, ← pow_add, Nat.add_sub_cancel' sz.1]

/-- The values at the message. -/
theorem truth {N : Counts} {k ε a₀ W out s R} (fit : Fit X k ε N key a₀) (cl : ClosedBy X c R key a₀ W out s) :
    ∃ (V : Vault p) (hd : F.rings.Holds) (gs : Program → F.Dg) (salt : Program → p.Party → F.Dg) (a : Program → F.Sources × F.Values) (e e₁ : F.Values),
      let o (k : Program) := order (F := F) c k (gs k) (salt k); let h (k : Program) := handOf (C' := C') key (a k)
      let U (i : Place) : ℕ := ∑ l, number fun b => part (h .attempts).t (F.holder c i l) (·.1.dither a₀ l i b)
      let y := ∑ j ∈ p.signers c, s.noise (2, 0) j; let t := V.tries (2, 0)
      R o a e ∧ ReadyAt c key 2 none hd s V (fun i => (Order.sumOfCells a₀ out i / 2 ^ (p.r - 4) : ℕ)) ∧ Shares c key s V ∧
      (((V.nonces (1, 0)).x = fun i => F.nonce.value fun v => gateBits (h .nonces).t e₁ a₀ i (.inl v)) ∧ (V.nonces (1, 0)).known = 0 ∧
        (V.nonces (1, 0)).hidden = (a .nonces).1.r a₀) ∧
      V.kits (0, 0) = ⟨0, (a .kits).1.mask a₀, number (F.kit.coinBits ((a .kits).1.coin a₀))⟩ ∧ t.dither = (fun i => (U i : ZMod 16)) ∧
      t.noise = (centred y, centred (∑ j ∈ p.signers c, W j a₀ - key.1.2.app y) + fun i => ((U i / 16 : ℕ) : ℤ)) ∧
      (t.point = fun i => coreValue (o .attempts) (h .attempts).t (h .attempts).car a₀ i + 16 * p.moved (Order.sumOfCells a₀ e) i) ∧
      (∀ j ∈ p.signers c, ∀ l ∈ p.signers c, (s.results j 2).map (·.shown (.void a₀ l)) = some (e (.void a₀ l))) ∧
      ((∀ l ∈ p.signers c, e (.void a₀ l) = 0) → ∃ d, Rounded key d V) := by
  obtain ⟨J, -, hR, ha, hN, hN', r5, s2, kt⟩ := fit
  obtain ⟨bk, gs, salt, a, w, e, z, hr, tr, eo, ⟨d, d₁, d₂, d₃⟩, res⟩ := cl
  dsimp only at hr tr d₂ res
  have ok := J.frame
  have most : 0 < F.most := ha ▸ a₀.2
  have sz := ok.engine.1.sizes
  have has (k) : (order (F := F) c k (gs k) (salt k)).Has k a₀ := ⟨rfl, ha.trans_lt Nat.one_pos⟩
  obtain ⟨n, n₀, n₁, n₂, n₃, n₄⟩ := nonce_true ok (tr .nonces) (has _)
  obtain ⟨k₁, k₂, k₃⟩ := kit_true ok (tr .kits) (has _)
  set κ : Kit := ⟨0, (a .kits).1.mask a₀, number (F.kit.coinBits ((a .kits).1.coin a₀))⟩
  obtain ⟨lt, tl⟩ := total_rule ⟨sz.2.1, sz.2.2.1⟩ d₁
  choose m m₁ m₂ m₃ m₄ using attempt_true ok (tr .attempts) J.profile (has _) (fun _ => ⟨has _, rfl⟩) lt
  set o := order (F := F) c .attempts (gs .attempts) (salt .attempts)
  set h := handOf (C' := C') key (a .attempts)
  set J' := Order.sumOfCells a₀ (e .attempts) with hJ
  let U (i : Place) : ℕ := ∑ l, number fun b => part h.t (F.holder c i l) (·.1.dither a₀ l i b)
  let y := ∑ j ∈ p.signers c, s.noise (2, 0) j
  let y' := centred (∑ j ∈ p.signers c, W j a₀ - key.1.2.app y)
  let carry : Vec 6 ℤ := fun i => (U i / 16 : ℕ)
  let V : Vault p := { nonces := fun _ => n, kits := fun _ => κ, tries := fun _ => {
    plan := ⟨∅, (1, 0), ⟨0, 0⟩, 0⟩, dither := fun i => U i, noise := (centred y, y' + carry)
    point := fun i => coreValue o h.t h.car a₀ i + 16 * p.moved J' i, arc := fun i => (U i : ZMod 16) - m i } }
  let lead : High := fun i => (J' i / 2 ^ (p.r - 4) : ℕ)
  let hd : F.rings.Holds := { (default : F.rings.Holds) with
    top x := (F.groupSlot 0 (F.e.seat x.1).1, fun j => F.embE (z .attempts .bit (.inr (.inl (a₀, x))) j))
    point i := ((default : F.Position), fun j => F.embQ (z .attempts .residue (true, a₀, i) j))
    product i := ((default : F.Position), fun j => F.embP (z .nonces .wide (a₀, some i) j))
    mask := ((default : F.Position), fun j => F.embP (z .kits .wide (a₀, none) j))
    cells i := (F.kitSlot 0, fun j => F.embE (z .kits .bit (.inr (.inr (a₀, i))) j)) }
  have pl : Placed hd := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl⟩
  have pts (j) (hj : j ∈ p.signers c) : s.lead j (2, 0) = lead ∧ s.points key j (2, 0) (1, 0) (0, 0) =
      hd.zip (values key { lead := update 0 (2, 0) lead } V (2, 0) (0, 0)) (F.rings.pointOf C'.1 j) := by
    obtain ⟨x₀, e₀, -, p₀⟩ := res j hj .kits
    obtain ⟨x₁, e₁, -, p₁⟩ := res j hj .nonces
    obtain ⟨x₂, e₂, sh, p₂⟩ := res j hj .attempts
    refine ⟨funext fun i => ?_, ?_⟩
    · obtain ⟨a', h'⟩ := a₀
      obtain rfl : a' = 0 := ha
      rw [Home.lead, dif_pos h', show s.results j (2, 0).1 = _ from e₂]
      simp only [Option.elim_some, lead, hJ, Order.sumOfCells, Order.reply, (sh rfl).1]
    rw [Home.points, Rings.Outputs.zip, bk.keyed.2, Rings.Outputs.mk.injEq]
    refine ⟨funext fun x => ?_, funext fun i => ?_, rfl, rfl, funext fun i => ?_, rfl, ?_, funext fun i => ?_⟩
    · rw [point_at (n := 2) ha e₂, p₂ _ _ (F.groupSlot 0 (F.e.seat x.1).1) fun u hu => by
        cases (if_pos (has _)).symm.trans hu; exact congrArg (F.groupSlot · _) ha]
      refine (map_fill' F.embE F.pointsE.1 (F.isSlotE _) (F.pointsE.2 _) ..).trans ?_
      rw [show Option.getD _ _ = _ from m₄ x.1 x.2, emb_up]
      simp only [values, Rings.digitsOf, update_self]; rfl
    · rw [point_at (n := 2) ha e₂, p₂ _ _ default fun u hu => by cases (if_pos (has _)).symm.trans hu; exact slot_core .., point_value (has _)]
      exact map_fill' F.embQ ok.points.1 (F.isSlotQ _) (ok.slots.1 _) ..
    · rw [point_at (n := 1) ha e₁, p₁ _ _ default fun u hu => by cases (if_pos (has _)).symm.trans hu; rfl, show Option.getD _ _ = _ from n₄ i]
      exact map_fill' F.embP ok.points.2 (F.isSlotP _) (ok.slots.2 _) ..
    · rw [point_at (n := 0) ha e₀, p₀ _ _ default fun u hu => by cases (if_pos (has _)).symm.trans hu; rfl, show Option.getD _ _ = _ from k₂]
      exact map_fill' F.embP ok.points.2 (F.isSlotP _) (ok.slots.2 _) ..
    · rw [point_at (n := 0) ha e₀, p₀ _ _ (F.kitSlot 0) fun u hu => by cases (if_pos (has _)).symm.trans hu; exact congrArg F.kitSlot ha,
        show Option.getD _ _ = _ from k₃ i]
      refine (map_fill' F.embE F.pointsE.1 (F.isSlotE _) (F.pointsE.2 _) ..).trans ?_
      rw [apply_ite (upE F), apply_ite F.embE, map_one, map_one, map_zero, map_zero]; rfl
  obtain ⟨_, _, rq⟩ := bk.requests
  have st := bk.still.1
  have ready : ReadyAt c key 2 none hd s V lead :=
    ⟨bk.keyed.1, ⟨bk.keyed.2, pl⟩, ⟨⟨_, by rw [rq]; rfl, rfl, if_pos most, fun _ => rfl⟩, _, by rw [rq]; rfl, rfl⟩,
      ⟨by rw [st.1], by rw [st.2.1], by rw [st.2.2.1], st.2.2.2.1, st.2.2.2.2, bk.still.2⟩, bk.held, pts, rfl, modq_centred y⟩
  refine ⟨V, hd, gs, salt, a, e .attempts, e .nonces, hr, ?_, ⟨⟨hd, pl, fun j hj => ?_⟩,
    ⟨rfl, n₁, n₂, fun i j => z .nonces (.short ⟨16, by omega⟩) (a₀, i) j, fun j hj i => ?_⟩, k₁⟩, n₀, rfl, rfl, rfl, rfl, fun j hj l hl => ?_, fun nv => ?_⟩
  · rwa [show (fun i => (Order.sumOfCells a₀ out i / 2 ^ (p.r - 4) : ℕ) : High) = lead by simp only [lead, hJ, Order.sumOfCells, Order.reply, eo]]
  · exact (pts j hj).2.trans (by rw [← (pts j hj).1])
  · obtain ⟨x₁, e₁, -, p₁⟩ := res j hj .nonces
    refine (point_at (s := s) (n := 1) ha e₁ (.short ⟨16, by omega⟩) (·, i)).trans ?_
    rw [p₁ _ _ (F.nonceSlot 0) fun u hu => by cases (if_pos ⟨has _, rfl⟩).symm.trans hu; exact congrArg F.nonceSlot ha,
      show Option.getD _ _ = _ from n₃ i]
  · obtain ⟨x₂, e₂, sh, -⟩ := res j hj .attempts
    rw [show s.results j 2 = _ from e₂, Option.map_some, (sh rfl).2 l hl]
  have void (j) (hj : j ∈ p.signers c) : ¬ Order.Void (d j) := fun v =>
    absurd (((if_pos v).symm.trans (d₃ j hj).symm).trans (nv j hj)) (by decide : ¬ (1 : Bit) = 0)
  have len : ((p.signers c).toList.map d).length ≤ p.T := by simp [J.profile.sizes.2.2 c]
  have hU : ∑ j ∈ p.signers c, d j = ∑ j ∈ p.signers c, W j a₀ + fun i => ((U i : Fq) - coreValue o h.t h.car a₀ i) * 16⁻¹ := by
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

/-- **From the memory at the message to the signature,** behind any ports. -/
theorem signs_true {Q Z β σ : Type} {A : Q → Type} {Y : Z → Type} {E : Ports F ∅ C' Q A Z β Y} {g : (z : Q) → σ → PMF (A z × σ)} {N : Counts}
    {H : Bytes → Out} {T : (z : Wire.Table F.rings) → z.Val} {k ε a₀ W out s} (u : σ) (msg : Bytes) (fit : Fit X k ε N key a₀)
    (cl : Closed X c key a₀ W out s) : ∀ r ∈ (lawWith (stepOn N H T E g key) ((afterAt c 2 key.pub msg fun i =>
      (Order.sumOfCells a₀ out i / 2 ^ (p.r - 4) : ℕ)).via (lateOn β Y)) (s, u)).support, SignsTrue c H key msg a₀ (W · a₀) r.1 r.2.1 := by
  obtain ⟨V, hd, gs, salt, a, e, e₁, -, ready, sh, -, -, -, ns, -, notes, rd⟩ := truth (R := fun _ _ _ => True) fit
    (let ⟨b, g, salt, a, w, e, z, x⟩ := cl; ⟨b, g, salt, a, w, e, z, trivial, x⟩)
  obtain ⟨J, -, hR, ha, hN, hN', r5, s2, kt⟩ := fit
  intro r hr
  obtain ⟨sg, -, sig⟩ := signsAt p F C' c N H T _ _ _ _ _ _ E g key msg ε 2 none hd s u V _ J.profile hR (.inl ⟨rfl, rfl, hN⟩) hN' kt ready r hr
  obtain ⟨D, hD⟩ := after_desk _ _ r hr
  rw [hD] at sg ⊢
  refine ⟨sg, V, ⟨sh.points, sh.nonce, sh.coin⟩, ?_⟩
  intro ⟨nv, hc, hw, hb, hz, he, hh⟩
  set σ' := trueSig c H key msg _ V
  set ch := sampleInBall (H σ'.ct)
  set y₂ := centred (_ - key.1.2.app _)
  obtain ⟨d, rd⟩ := rd fun l hl => Option.some.inj ((notes l hl l hl).symm.trans (nv l hl l hl))
  have so : sigOf H key msg V = σ' := by simp only [sigOf, ns, modq_add, modq_centred]; rfl
  have valid : Valid H key.pub.pk msg σ' := by
    rw [← so]
    refine completes H key msg _ _ _ _ _ (low_eq rd _) (fun i => rd.arc (fit_sampleInBall _ hc) s2 (hw i)) (by rw [← so] at hz; exact hz) ?_
      (by rw [← so] at hh; exact hh)
    have c₁ := (cells_le p _).2 r5 J.frame.engine.1.sizes.2.2.1 rd.1
    rw [ns]
    generalize hU : (fun i => ((_ / 16 : ℕ) : ℤ)) = carry
    have c₂ : size (-carry) ≤ F.core.holders := size_le_iff.2 fun i => by
      have : ∑ l, number (fun b => part (handOf (C' := C') key (a .attempts)).t (F.holder c i l) (·.1.dither a₀ l i b)) ≤
        ∑ _l : Fin F.core.holders, 16 := sum_le_sum fun l _ => (number_lt _).le
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
      simp only [← hU, Pi.neg_apply, Int.natAbs_neg, Int.natAbs_natCast]; omega
    have c₃ := size_add_le (scale ch (low key.pub.2) - y₂) (-carry)
    set e₀ := centred (d.sum - p.moved (p.total d) + 261888)
    have c₄ := size_add_le e₀ (scale ch (low key.pub.2) - y₂ + -carry)
    exact lt_of_eq_of_lt (congrArg size (show e₀ - (y₂ + carry) + scale ch (low key.pub.2) = e₀ + (scale ch (low key.pub.2) - y₂ + -carry) by
      abel)) (by omega)
  exact ⟨so ▸ sig ⟨hc, hw, hb, so ▸ valid⟩, valid⟩

end MoulinCores.Run.Honest
