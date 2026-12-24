import Refine.Glaze.Witness.Relay.Late
import Refine.Glaze.CarriedMore
import Glaze.Game.Proof.Honest.Correct
import Glaze.Game.Proof.Honest.Choices
import Fips204.Proof.Derived.Values
/-! # An honest session signs -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
namespace Relay
open Reach (row units₀)
theorem key_zero : key₀.2 = 0 := by
  funext i; simp [key₀, Common.image, Common.Mat.app, Common.modq, Common.ringMul, Deal.secret]
theorem high_flat : Common.useHint false ((8184 * ((0 : ZMod (2 ^ 10)).val : Fq) + 4092 * (8 : ℕ) : Fq) + 0) = 0 ∧ Common.useHint false (0 : Fq) = 0 := by
  decide +kernel
/-- Combine on small nonces. -/
theorem combines {o : Out} (y : Party row → List R) (h : ∀ i, Near₅ (y i)) (U) (c) : ∃ σ, Glaze.Game.combine key₀ 0
    ⟨JointTest.offsetVec U, 0, Common.take 48 o, c⟩ (∑ i, Common.modq (pairOf (y i)).1) = some σ := by
  have r (z : Common.Vec 5 Fq) : key₀.1.2.app z - Common.scale c (Common.scaleUp (Common.high key₀.2)) = 0 := by
    rw [key_zero]; funext i
    simp [key₀, Common.Mat.app, Common.scale, Common.ringMul, Common.scaleUp, Common.high_form, Common.modpm]
  unfold Glaze.Game.combine
  simp only [r]
  have hb (i) : Common.highBits 0 i = 0 := high_flat.2
  refine ⟨_, if_pos ⟨(Finset.sup_lt_iff (by norm_num)).2 fun x _ => ?_, fun i => by simp [hb, high_flat.2], by simp [hb, Common.weight]⟩⟩
  have b (i) : 8570 ≤ (pairOf (y i)).1 x ∧ (pairOf (y i)).1 x ≤ 9018 := by
    have := abs_le.1 (h i (x.val / 256) (by omega) (x.val % 256) (by omega))
    rw [level, if_pos (by omega)] at this
    simp only [pairOf]; omega
  have u : |JointTest.offsetVec U x| ≤ 1 := by unfold JointTest.offsetVec; (repeat' split) <;> norm_num
  have s1 : (8 : ℤ) * 8570 ≤ ∑ i, (pairOf (y i)).1 x := by simpa using Finset.card_nsmul_le_sum Finset.univ _ 8570 fun i _ => (b i).1
  have s2 : ∑ i, (pairOf (y i)).1 x ≤ 8 * 9018 := by simpa using Finset.sum_le_card_nsmul Finset.univ _ 9018 fun i _ => (b i).2
  have := abs_le.1 u
  have e : (Common.modq (JointTest.offsetVec U) + ∑ i, Common.modq (pairOf (y i)).1 - Common.scale c (Common.modq (0 : Pair).1)) x =
      ((JointTest.offsetVec U x + ∑ i, (pairOf (y i)).1 x : ℤ) : Fq) := by
    simp [Common.modq, Common.scale, Common.ringMul, Finset.sum_apply]
  rw [Common.centred, e, (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by show -((8380417 : ℕ) : ℤ) < _; omega, by show _ ≤ ((8380417 : ℕ) : ℤ); omega⟩]
  omega
theorem pick_flat {o : Out} (fit : JointTest.Fit (Common.sampleInBall o)) (R : Rules) (h : R.signers = 8) (mu) :
    Glaze.Game.Run.pickAt (fun _ => o) R key₀ mu 0 =
      some ⟨JointTest.offsetVec (R.offset key₀ 0), 0, Common.take 48 o, Common.sampleInBall o⟩ := by
  have := steered_of_const (fun _ : Bytes => o) (V := fun _ => Out) (hash := call) (fun _ => rfl) fit R key₀ mu (x := 0) (by simp)
  rw [(Glaze.Game.Run.reads_fixed _).steered (H := fun _ => o) (fun _ => rfl)] at this
  have e : Common.highBits (R.point key₀ 0) = 0 := funext fun i => by
    rw [Common.highBits_form, Rules.point, h, Pi.add_apply, show key₀.1.2.app (Common.modq (JointTest.offsetVec (R.offset key₀ 0))) i = 0 by
      simp [key₀, Common.Mat.app, Common.ringMul]]
    exact high_flat.1
  rw [pure_inj this, e]
theorem folds {σ : Type} {Q : Type} {A : Q → Type} {h : (x : Q) → σ → PMF (A x × σ)} {F : Heard₅ → ℕ → Prog Q A Heard₅} {c : ℕ → Heard₅ × σ}
    (l : ∀ n, c (n + 1) ∈ (lawWith h (F (c n).1 n) (c n).2).support) (a) : ∀ n, c (a + n) ∈ (lawWith h ((List.range' a n).foldlM F (c a).1) (c a).2).support
  | 0 => Common.mem_lawWith_pure.2 rfl
  | n + 1 => by
    rw [List.range'_concat, List.foldlM_append, one_mul]
    exact Common.mem_lawWith_seq.2 ⟨_, folds l a n, Common.mem_lawWith_seq.2 ⟨_, l _, Common.mem_lawWith_pure.2 rfl⟩⟩
theorem verify_law {Y : Setup} (g : Y.Tables) (pub k m σ) :
    fixed g (Y.S.verify pub k m σ) = .pure (Glaze.Game.Run.accAt (fun b => g (.inl (.inl b))) k m σ) := rfl
theorem relay_mem {Y : Setup} {K : Funs Y} {g : Y.Tables} {dealt S id M last} {x : (Public × Pair) × (Party Y.ρ → Option Y.S.State)} {a s₀ y s y' s' k p}
    (m₀ : (a, s₀) ∈ (host K g dealt (.inr (.coins none ⟨.make id S 1 last 0, rfl⟩)) {}).support)
    (one : (y, s) ∈ (lawWith (host K g dealt) ((List.range 10).foldlM (roundOf S id M 0) fun _ _ => none) s₀).support)
    (pads : ∀ a b c d e, g (.inl (.inr (.inl (.inl (.cellPad a b c d e))))) = (0 : Pad 10))
    (hk : ((List.finRange Y.ρ.K).findSome? fun k : Fin Y.ρ.K => if Y.ρ.InWindow (∑ j ∈ S, (number ((script S id M k y).sent j) : Score)) then
      (Glaze.Game.Run.pickAt (fun b => g (.inl (.inl b))) Y.rules x.1.1 (Glaze.Game.Run.muAt (fun b => g (.inl (.inl b))) x.1.1.pk ([0, 0] ++ M))
        ((anyOf (padded (G := Y.G) · = (script S id M 0 y).sums Y.sizes)).getD 0 k)).map (k, ·) else none) = some (k, p))
    (two : (y', s') ∈ (lawWith (host K g dealt) ([10, 11].foldlM (roundOf S id M k) y) s).support) (full : ∀ j ∈ S, (y' 11 j).isSome) :
    (([0, 0] ++ M, (Glaze.Game.combine x.1.1 x.1.2 p fun c => ∑ j ∈ S, ((unpack 23 1280 ((y' 11 j).getD [])).getD [])[c.val]!).elim [] Fips204.encodeSig), s') ∈
      (lawWith (host K g dealt) (relay S id M last x) {}).support := by
  have rs := Glaze.Game.Run.reads_still (host K g dealt) s
  have lk (z) : lawWith (host K g dealt) (look z) s = .pure (g z, s) := Common.lawWith_call ..
  unfold relay
  refine Common.mem_lawWith_seq.2 ⟨_, by rw [Common.lawWith_call]; exact m₀, Common.mem_lawWith_seq.2 ⟨_, one, ?_⟩⟩
  dsimp only
  have pk (k : Fin Y.ρ.K) (mu) (v : Pad 10) : lawWith (host K g dealt) (do
      let pads ← forMembers (Γ := Y.G) S 0 fun j => look (.inl (.inr (.inl (.inl (.cellPad id j 0 (cut 32 ((y 8 j).getD [])) k)))))
      steered Y.rules (fun b => look (.inl (.inl b))) x.1.1 mu (v - ∑ j ∈ S, pads j)) s =
      .pure (Glaze.Game.Run.pickAt (fun b => g (.inl (.inl b))) Y.rules x.1.1 mu v, s) := by
    refine rs.bind (a := fun _ => 0) (rs.each fun j => ?_) ?_
    · split
      exacts [by rw [lk, pads], rfl]
    · simpa only [Finset.sum_const_zero, sub_zero] using rs.steered (H := fun b => g (.inl (.inl b))) (fun _ => lk _) Y.rules x.1.1 mu v
  rw [Common.lawWith_seq, rs.digest (H := fun b => g (.inl (.inl b))) (fun _ => lk _), PMF.pure_bind, Common.lawWith_seq]
  dsimp only
  rw [rs.each fun k => pk k _ _, PMF.pure_bind]
  simp only [hk]
  exact Common.mem_lawWith_seq.2 ⟨_, two, Common.mem_lawWith_pure.2 (by rw [if_pos full])⟩
theorem sees_all : Sees fun x => ¬ (x matches .start _) := fun Y K g pub dealt s t c hg k sim i S x hx => by
  cases x <;> first
    | exact sees_pool Y K g pub dealt s t c hg k sim i S _ rfl | exact sees_block Y K g pub dealt s t c hg k sim i S _ rfl | exact (hx rfl).elim
variable {K : Calls Y₁} {g : Y₁.Tables} {o w} {X₀ : Outer} {V : Hash → Input → Bytes → Option Bool} (hX : ∀ B ≤ 1, K.X g B = guarded X₀) (hg : Y₁.Drawn g) (G : Rigged g o w)
include hX hg G
theorem run_mem (hV : Vets g (V (K.X g 0).H)) (M : Bytes) (hM : M.length < 2 ^ 32) {c₀} (h₀ : Sim g (key₀, 0) dl {} {} c₀) (st) :
    ∃ z, (z ∈ (lawWith (host (K.toFuns.recode V) g dl) (relay Finset.univ 0 M 0 ((key₀, 0), st)) {}).support ∧ z.2.broke = false) ∧ z.1.1 = [0, 0] ++ M ∧
      fixed g (Y₁.S.verify (key₀, 0) key₀.pk z.1.1 (Fips204.decodeSig z.1.2)) = .pure True := by
  have all {s y r} (f : Reach.Followed g dl (key₀, 0) s) (hr : r ∈ (host (K.toFuns.recode V) g dl y s).support) :=
    f.keeps (heeded_all Refine.Glaze.Carried.handles sees_all hg keys₁) hg hV hr
  obtain ⟨E, hE, win⟩ := Glaze.Game.exists_coin Reach.row_mem (8 * units₀) (by
    have a := Reach.units_near
    have b := Real.log_two_lt_d9
    have c := Real.log_two_gt_d9
    have e : (2.5 : ℝ) * (58488 * 7 / (9 ^ 6 * 6) * 0.693) ≤ 2.5 * row.B + row.B ^ 2 := by
      rw [Row.B, Reach.row_b, Row.scale, show row.m₀ = 7 from rfl]; push_cast
      rw [show (58488 : ℝ) / (9 ^ 6 * 6 / (7 * Real.log 2)) = 58488 * 7 / (9 ^ 6 * 6) * Real.log 2 by field_simp]
      nlinarith [sq_nonneg (58488 * 7 / (9 ^ 6 * 6) * Real.log 2 : ℝ)]
    have m : |((8 * units₀ : ℤ) : ℝ)| ≤ 8 * 2400000000 := by rw [abs_le]; constructor <;> norm_cast <;> omega
    have u : 0 ≤ Glaze.unit ∧ Glaze.unit ≤ 1 / 2 ^ 37 := by
      rw [Glaze.unit, div_le_div_iff₀ (by norm_num) (by norm_num)]; exact ⟨by positivity, by linarith⟩
    refine (mul_le_mul m u.2 u.1 (by norm_num)).trans ?_
    rw [show (row.T : ℝ) = 8 by norm_num]
    norm_num at e ⊢
    linarith)
  let p : Glaze.Game.Coins Y₁.G := { set := Finset.univ, blocks := 1, last := 0, named := 0 }
  let s₀ : Hosted Y₁ := { ideal := { coins := update (fun _ => none) 0 (some p) } }
  have m₀ : (some (), s₀) ∈ (host (K.toFuns.recode V) g dl (.inr (.coins none ⟨.make 0 Finset.univ 1 0 0, rfl⟩)) {}).support := by
    rw [host, if_pos nofun]
    refine (PMF.mem_support_map_iff _ _ _).2 ⟨_, (PMF.mem_support_pure_iff _ _).2 rfl, ?_⟩
    rw [if_pos ⟨rfl, rfl, rfl, by decide, Finset.mem_univ _, Finset.notMem_empty _⟩]
  let x : Glaze.Game.Coin := ((E.1 : Score), 0)
  have hx : x ∈ row.values.support := (PMF.mem_support_bind_iff _ _ _).2 ⟨E, hE, (PMF.mem_support_bind_iff _ _ _).2 ⟨0, Reach.mem_unif _,
    (PMF.mem_support_bind_iff _ _ _).2 ⟨0, Reach.mem_unif _, (PMF.mem_support_pure_iff _ _).2 (by simp [x]; rfl)⟩⟩⟩
  obtain ⟨c, c0, l⟩ := chain M _ all (s₀ := s₀) (p := p) ((PMF.mem_support_bind_iff _ _ _).2 ⟨fun _ => x, Reach.mem_each fun _ => hx, (PMF.mem_support_pure_iff _ _).2 rfl⟩)
    ⟨rfl, rfl, rfl, rfl⟩ ⟨all ⟨⟨_, _, h₀⟩, {}, fun _ _ _ => .none, fun _ => rfl, rfl, rfl⟩ m₀, nofun⟩ (show s₀.ideal.coins 0 = some p by simp [s₀]) rfl fun _ => rfl
  obtain ⟨T, rfl⟩ := exists_trace M _ (X := guarded (X₀.recode K.φ V)) (fun B h => congrArg (·.recode K.φ V) (hX B h)) l
  obtain ⟨⟨x₀, hx₀⟩, zero, window, y, hy⟩ := T.replies hX hg G (hX 0 (by norm_num) ▸ hV) hM (E := E.1) (fun n hn i => by
    rw [dif_pos (show n < 1 * 12 by omega)]; simp [p, x, update_apply]) win
  have sums : (script (Y := Y₁) Finset.univ 0 M 0 (T.c 10).1).sums Y₁.sizes = T.session.sums (Γ₀ (guarded (X₀.recode K.φ V))) := by
    have : (script (Y := Y₁) Finset.univ 0 M 0 (T.c 10).1).all 7 = T.session.all 7 := List.map_congr_left fun j hj => by
      obtain ⟨i, rfl⟩ := mem_set hj; exact T.heard (by norm_num) i
    rw [Session.sums, this]; simp only [Session.sums, sumCells]; rfl
  generalize hs : (anyOf (padded (G := Y₁.G) · = (script (Y := Y₁) Finset.univ 0 M 0 (T.c 10).1).sums Y₁.sizes)).getD 0 = sm
  have s0 : sm 0 = 0 := by
    rw [sums] at hs
    rcases e : anyOf _ with _ | v <;> rw [e] at hs
    · exact (anyOf_none e x₀ hx₀).elim
    · exact hs ▸ zero v (anyOf_some (P := fun x => padded (G := Y₁.G) x = _) e)
  let H (b : Bytes) : Out := g (.inl (.inl b))
  let mu := Glaze.Game.Run.muAt H key₀.pk ([0, 0] ++ M)
  have p0 := (show H = fun _ => o from funext G.hash) ▸ pick_flat G.fit Y₁.rules rfl mu
  obtain ⟨σ, hσ⟩ := combines (o := o) y (fun i => (hy i).1) (Y₁.rules.offset key₀ 0) (Common.sampleInBall o)
  obtain ⟨e1, e2, -, e4⟩ := Glaze.Game.Run.combine_spec hσ
  refine ⟨(([0, 0] ++ M, Fips204.encodeSig σ), (T.c 12).2), ⟨?_, let ⟨_, _, a⟩ := (T.link 11).2.1.1.1; a.sound⟩, rfl, ?_⟩
  swap
  · rw [Fips204.Derived.decode_encode ⟨by rw [e1, Common.take, List.length_take, List.length_ofFn]; rfl, e2, e4⟩]
    exact (verify_law (Y := Y₁) g ..).trans (congrArg PMF.pure (eq_true (Glaze.Game.Run.combine_accepts p0 hσ)))
  have one := folds (fun n => (T.link n).1) 0 10
  have two := folds (fun n => (T.link n).1) 10 2
  rw [c0] at one
  have := relay_mem (x := ((key₀, 0), st)) (k := (0 : Fin 12)) (p := ⟨JointTest.offsetVec (Y₁.rules.offset key₀ 0), 0, Common.take 48 o, Common.sampleInBall o⟩) (y := (T.c 10).1) (s := (T.c 10).2) (y' := (T.c 12).1) (s' := (T.c 12).2) m₀
    (List.range_eq_range' ▸ one) G.cells (by
      rw [show List.finRange Y₁.ρ.K = 0 :: (List.finRange 11).map Fin.succ from List.finRange_succ, List.findSome?_cons, if_pos, hs, s0]
      · erw [p0]; rfl
      refine (congrArg _ (Finset.sum_congr rfl fun i _ => ?_)).mpr window
      exact congrArg (fun v : Bytes => ((number ((v.drop 0).take 6) : ℕ) : Score)) (T.heard (by norm_num) i)) two
    fun i _ => by rw [T.out, (hy i).2]; rfl
  rwa [show (fun c : Fin (5 * 256) => ∑ j : Party row, ((((unpack 23 1280 (((T.c 12).1 11 j).getD [])).getD [])[c.val]! : ℕ) : Fq)) =
    ∑ i, Common.modq (pairOf (y i)).1 from funext fun t => ?_, hσ] at this
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [T.out, (hy i).2, Except.toOption, Option.getD_some, show 1280 = (List.ofFn fun x => (Common.modq (pairOf (y i)).1 x).val).length from
    List.length_ofFn.symm, unpack_pack _ _ fun v hv => ?_, Option.getD_some, Late.ofFn_at, ZMod.natCast_zmod_val]
  obtain ⟨_, rfl⟩ := List.mem_ofFn.1 hv
  exact (ZMod.val_lt _).trans (by norm_num)
omit hX hg G
/-- The game behind the front, and the test of the output. -/
def judged {Y : Setup} (φ : Form) (M : Bytes) (A : Player Y) : Prog Y.Point (Streams.Hashes₅ Y.N) Prop := do
  let z ← Y.model.play Y.C fun x => Prod.fst <$> ((·, x.1) <$> A x).serve (front φ x.1.1) {}
  (fun ok => z.1.1.1 = [0, 0] ++ M ∧ ok) <$> Y.S.verify z.1.2 z.1.2.1.pk z.1.1.1 (Fips204.decodeSig z.1.1.2)
theorem signs_eq {Y : Setup} (K : Calls Y) {R} (row : Y.ρ ∈ rows) (hs : Y.Δ.Sound R) {g} (hg : Y.Drawn g) (M) (A : Player Y) :
    signs M K g A = fixed g (judged K.φ M A) True := by
  have := congrArg (PMF.map fun z : ((Bytes × Bytes) × Public × Pair) × Bool × List (Bytes × ℕ) => z.2.1 = false ∧ z.1.1.1 = [0, 0] ++ M ∧
    fixed g (Y.S.verify z.1.2 z.1.2.1.pk z.1.1.1 (Fips204.decodeSig z.1.1.2)) = .pure True)
    (Refine.Glaze.Carried.repliesInForm Y K R row hs g hg _ fun x => (·, x.1) <$> A x)
  simp only [PMF.map_bind, PMF.map_comp, Common.lawWith_map] at this
  rw [signs, judged, fix_bind]
  refine congrFun (congrArg _ (this.trans ?_)) True
  refine congrArg (PMF.bind _) (funext fun z => ?_)
  obtain ⟨P, e⟩ : ∃ P, fixed g (Y.S.verify z.1.2 z.1.2.1.pk z.1.1.1 (Fips204.decodeSig z.1.1.2)) = .pure P := ⟨_, rfl⟩
  rw [fix_map, e, PMF.pure_map]
  simp only [comp, e, Answer.pure_true, true_and]
/-- A player that drops the reasons. -/
def toldOf {Y : Setup} (A : Player Y) : Listener Y := fun x => (A x).via fun y => Reach.untold y <$> call (R := Tells Y) y
theorem law_told {Y : Setup} {α : Type} (F : Funs Y) (g dealt) (p : Prog (Y.Point ⊕ Move Y) (Replies Y) α) : ∀ s,
    lawWith (host F g dealt) p s = lawWith (hostTold F g dealt) (p.via fun y => Reach.untold y <$> call (R := Tells Y) y) s := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw l k ih => exact fun s => congrArg l.bind (funext fun b => ih b s)
  | ask y k ih =>
    intro s
    rw [lawWith, Reach.host_untold, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun r => ih _ _)
theorem signs_recode {Y : Setup} (K : Calls Y) {R} (row : Y.ρ ∈ rows) (hs : Y.Δ.Sound R) {g} (hg : Y.Drawn g) {V} (hV : Vets g (V (K.X g 0).H)) (M) (A : Player Y) :
    signs M (K.toFuns.recode V) g A = fixed g (judged K.φ M (recoded K.φ (toldOf A))) True := by
  rw [← signs_eq K row hs hg, signs, signs]
  refine congrFun (congrArg _ (bind_same fun x hx => congrArg _ ?_)) _
  obtain ⟨keys, sim⟩ := dealt_start row hs hx
  exact (law_told ..).trans (recoded_run (pub := x.1) (heeded_all Refine.Glaze.Carried.handles sees_all hg keys) hg hV _ _ _ ⟨_, _, sim⟩
    ⟨fun _ _ _ => .none, fun _ => rfl, rfl, rfl⟩)
theorem mean_pos {Y : Setup} (p : Prog Y.Point (Streams.Hashes₅ Y.N) Prop) {g : Y.Tables} (hg : Y.Drawn g) (h : fixed g p True ≠ 0) :
    Measurable (fun g : Y.Tables => fixed g p True) ∧ 0 < ∫⁻ g, fixed g p True ∂Measure.infinitePi fun z => (Streams.oracles Y.N z).toMeasure := by
  have pos := pos_of_fixed (ν := Streams.oracles Y.N) hg p True h
  rw [PMF.mem_support_iff, Common.Threshold.Witness.lazy_eq_lintegral] at pos
  exact ⟨Common.Threshold.Witness.measurable_fixed _ _, pos_iff_ne_zero.2 pos⟩
/-- Each signer of the run below passes the test of pair keys that the code runs. -/
theorem dl_apart (X : Outer) (i : Party row) : let κ := keyFor (Y := Y₁) X (dl i) i Finset.univ
    let x := others κ.pairs κ.set κ.id; .replicate 32 0 ∉ x ∧ x.Nodup := by
  have hs : (keyFor (Y := Y₁) X (dl i) i Finset.univ).set = List.range 8 := by
    simp only [keyFor]
    decide
  have all : ∀ i : Fin 8, let x := others (List.ofFn fun l : Fin 8 => str (pairs₈ (min i l) (max i l))) (List.range 8) i.val
      List.replicate 32 (0 : Fin 256) ∉ x ∧ x.Nodup := by decide +kernel
  intro κ
  show let x := others (List.ofFn fun l : Fin 8 => str (pairs₈ (min i l) (max i l))) κ.set i.val; _
  rw [show κ.set = List.range 8 from hs]
  exact all i
theorem relayed : Relayed := by
  obtain ⟨o, fit⟩ := exists_fit_out
  obtain ⟨w, hw, sh⟩ := Reach.exists_twist
  obtain ⟨z, hz⟩ := (sealing 0).support_nonempty
  obtain ⟨r, hs⟩ := Glaze.Game.Witness.dealer_sound Reach.row_mem fun _ => True
  have hg := drawn₁ o w z hw hz
  refine ⟨Y₁, r, Finset.univ, 0, Reach.row_mem, hs, rfl, rfl, fun C V φ st hV M hM => ?_⟩
  obtain ⟨φ₀, own⟩ := own_form
  obtain ⟨K, -, -, eK⟩ := bridge own C Reach.row_mem
  let g := repool (K.X (table₁ o w z) 1) (table₁ o w z)
  have hg' : Y₁.Drawn g := repool_drawn _ hg
  obtain ⟨W, hW⟩ := ex_vets (Y := Y₁) Reach.row_mem g
  have pos := mean_pos (judged K.φ M (recoded K.φ (toldOf (relay Finset.univ 0 M 0)))) hg' (by
    refine (signs_recode (oneFamily K _ hg) Reach.row_mem hs hg' (V := fun _ => W) hW M (relay Finset.univ 0 M 0)).symm.trans_ne ?_
    obtain ⟨x, hx, a, b⟩ := run_mem (K := oneFamily K _ hg) (V := fun _ => W) (fun B h => oneFamily_X K _ hg h) hg' (o := o) (w := w)
      ⟨fun _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
        fun _ _ => rfl, fun _ _ => rfl, sh, fit⟩ hW M hM (c₀ := ⟨⟨(key₀, 0), []⟩, fun i => (((dl i, fun _ => none), 0, fun _ => none), {}), {}⟩) (by
      refine ⟨rfl, rfl, fun i => by simp [Log.Corrupt], rfl, rfl, rfl, ?_, fun _ => ⟨rfl, rfl, rfl, rfl⟩, nofun, ?_, nofun, fun _ _ _ => ⟨rfl, rfl⟩⟩
      · rintro i run x ⟨o, n, m⟩; cases m
      · rintro i - id (n | n | ⟨_, n⟩ | ⟨_, n⟩)
        exacts [(n rfl).elim, n.elim, n.elim, nomatch n]) fun _ => none
    refine (PMF.mem_support_bind_iff _ _ _).2 ⟨((key₀, 0), fun i => (((dl i, fun _ => none), 0, fun _ => none), {}), {}), ?_,
      (PMF.mem_support_map_iff _ _ _).2 ⟨x, hx.1, eq_true ⟨hx.2, a, b⟩⟩⟩
    rw [setup_law]
    refine (PMF.mem_support_bind_iff _ _ _).2 ⟨0, Reach.mem_unif _, (PMF.mem_support_bind_iff _ _ _).2 ⟨⟨0, 0⟩, Reach.mem_given ?_ fun S _ _ i _ => ?_,
      (PMF.mem_support_bind_iff _ _ _).2 ⟨pairs₈, Reach.mem_unif _, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩⟩
    · obtain ⟨e, he⟩ := Glaze.Game.Witness.zero_dealt row
      obtain ⟨s, hs, he⟩ := (PMF.mem_support_bind_iff _ _ _).1 he
      obtain ⟨_, -, he⟩ := (PMF.mem_support_bind_iff _ _ _).1 he
      cases (PMF.mem_support_pure_iff _ _).1 he
      refine (PMF.mem_support_bind_iff _ _ _).2 ⟨_, hs, (PMF.mem_support_bind_iff _ _ _).2 ⟨0, ?_, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩
      rw [PMF.mem_support_iff, Common.indep_apply]
      refine Finset.prod_ne_zero_iff.2 fun G _ => ?_
      rw [show row.noise G = none by unfold Row.noise; split <;> rfl]
      exact (PMF.mem_support_pure_iff _ _).2 rfl
    · rw [show ((⟨0, 0⟩ : Deal row).heldBy i).share S i - 0 = 0 by simp [Deal.share, Deal.heldBy]]
      exact Glaze.Game.Witness.zero_passes Reach.row_mem)
  refine ⟨_, pos.1, fun g h => ?_, pos.2⟩
  have H : (K.X g 0).H = (C.X g 0).H := congrArg (fun u => (u g 0).H) (eK st (V g))
  rw [← signs_recode K Reach.row_mem hs h (H ▸ hV g h), signs, signs,
    Reach.host_same (F := ⟨φ, C.under V⟩) (F' := K.toFuns.recode (V g)) (congrFun (eK st _) _).symm]
end Relay

end Refine.Glaze.Play
