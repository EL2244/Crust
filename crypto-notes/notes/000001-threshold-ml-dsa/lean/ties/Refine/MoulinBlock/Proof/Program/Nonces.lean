import Refine.MoulinUnaided.Proof.Program.Outside
import Refine.MoulinLines.Proof.Layout
import Refine.MoulinBlock.Proof.Maps
import Refine.MoulinBlock.Proof.Program.Acting
import Refine.MoulinBlock.Proof.Program.NoiseStart
import Refine.MoulinBlock.Proof.Program.Access
/-! # src/program.rs: the nonces of a block, and the start of each attempt's noise -/
noncomputable section
namespace Refine.MoulinBlock.Prog
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc moulin_block Finset
open Classical _root_.Block.Joined.Layout
open _root_.Block.Joined (Tn Coord)
open Refine.MoulinUnaided.Wire (calls coinOf)

/-- The pointer holds the model's mixer. -/
def MixerIs (m : alloc.sync.Arc maps.Mixer) : Prop := IsMixer m.val
variable (V : View) (R : Run) (p : program.Program)
/-- The opened squares of the signs of the nonces are squares. -/
def LineSq : Prop := (∀ x, Sq (V.sq (.pt x))) ∧ (∀ e l, Sq (V.sq (.own e l))) ∧ ∀ v, Sq (V.sq (.sg v))
/-- The nonces after this many of their two rounds. If rdy, their products do not wait. -/
structure NoncesIs (N : program.Nonces) (stage : ℕ) (rdy : Prop) : Prop where
  sums : Rdys p N.sums ∧ Means V R p N.sums (670400 + 670400) fun i => if i < 670400 then V.short (.ofNat _ i) else V.long (.ofNat _ i)
  left : Names V p N.entry_masks.val[0]! 670400 fun l => .mask (.left (.line (.ofNat _ l)))
  right : Names V p N.entry_masks.val[1]! 670400 fun l => .mask (.right (.line (.ofNat _ l)))
  last : SignsAre V p N.last 670208 fun v => .sg (.ofNat _ v)
  last_masks : Names V p N.last_masks 670208 fun v => .mask (.sg (.ofNat _ v))
  mixer : MixerIs N.mixer
  entries : 1 ≤ stage → Means V R p N.entries 670400 (fun l => V.entry (.ofNat _ l)) ∧ (rdy → Rdys p N.entries)
  values : 2 ≤ stage → Means V R p N.values 670208 (fun v => V.nx (.ofNat _ v)) ∧ (rdy → Rdys p N.values)

variable {V R p} {p' : program.Program} {ls : List Lab} {h c n stage : ℕ} {rdy : Prop} {N : program.Nonces} {σ : ℕ → Sign}
theorem NoncesIs.mono (x : NoncesIs V R p N stage rdy) (l : Later R p p') : NoncesIs V R p' N stage rdy where
  sums := ⟨x.sums.1.mono x.sums.2.valid l, x.sums.2.mono l⟩
  left := x.left.mono l
  right := x.right.mono l
  last := x.last.mono l
  last_masks := x.last_masks.mono l
  mixer := x.mixer
  entries hs := let y := x.entries hs; ⟨y.1.mono l, fun w => (y.2 w).mono y.1.valid l⟩
  values hs := let y := x.values hs; ⟨y.1.mono l, fun w => (y.2 w).mono y.1.valid l⟩
theorem NoncesIs.ready (x : NoncesIs V R p N stage rdy) (w : p.waiting.val = []) : NoncesIs V R p N stage True :=
  { x with
    entries := fun hs => ⟨(x.entries hs).1, fun _ _ _ => rdy_of_none w _⟩
    values := fun hs => ⟨(x.values hs).1, fun _ _ _ => rdy_of_none w _⟩ }
theorem NoncesIs.relax (x : NoncesIs V R p N stage rdy) : NoncesIs V R p N stage False :=
  { x with entries := fun hs => ⟨(x.entries hs).1, False.elim⟩, values := fun hs => ⟨(x.values hs).1, False.elim⟩ }

theorem invRoot_sq (sq : V.Squares) {s : Sign} (hs : s.Uses V.k) : invRoot (V.sq s) = (MoulinUnaided.Box.root (V.sq s))⁻¹ :=
  if_pos (sq s hs)
theorem ev_sign (sq : V.Squares) {s : Sign} (hs : s.Uses V.k) :
    ev V.k (V.sign s) = invRoot (V.sq s) • ev V.k (atom (.cell (.sign s))) := by
  rw [View.sign, map_smul, invRoot_sq sq hs]
/-- The sign at place t of the list of signs on points and lines. -/
def lineSign (t : ℕ) : Sign := if t < 3613153 then .pt (.ofNat 97 (t / 37249), .ofNat 193 (t / 193), .ofNat 193 t)
  else .own (.ofNat 2 ((t - 3613153) / 670400)) (.ofNat 670400 (t - 3613153))
theorem lineSign_no {t : ℕ} (ht : t < 4953953) (hk : V.k = .block) :
    (lineSign t).Uses V.k ∧ V.k.fixed (.sign (lineSign t)) = none ∧ signNo (lineSign t) = 0 + t := by
  unfold lineSign
  split_ifs with e
  · exact ⟨hk, rfl, by simp only [signNo, Fin.val_ofNat]; omega⟩
  · exact ⟨hk, rfl, by simp only [signNo, Fin.val_ofNat]; omega⟩
theorem lineSign_pt (x : MoulinTracked.Lines.p18.Point) : lineSign (193 ^ 2 * x.1 + 193 * x.2.1 + x.2.2) = .pt x := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := x
  replace ha : a < 97 := ha
  replace hb : b < 193 := hb
  replace hc : c < 193 := hc
  rw [lineSign, if_pos (by simp only; omega)]
  refine congrArg Sign.pt (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))) <;> simp only [Fin.val_ofNat] <;> omega
theorem lineSign_own (e : Fin 2) (l : MoulinTracked.Lines.p18.Line) : lineSign (3613153 + 670400 * e + l) = .own e l := by
  obtain ⟨e, he⟩ := e
  obtain ⟨l, hl⟩ := l
  replace hl : l < 670400 := hl
  rw [lineSign, if_neg (by simp only; omega)]
  refine congrArg₂ Sign.own (Fin.ext ?_) (Fin.ext ?_) <;> simp only [Fin.val_ofNat] <;> omega
theorem all_lines (Q : Sign → Prop) : (∀ t < 4953953, Q (lineSign t)) ↔ (∀ x, Q (.pt x)) ∧ ∀ e l, Q (.own e l) := by
  refine ⟨fun a => ⟨fun x => lineSign_pt x ▸ a _ ?_, fun e l => lineSign_own e l ▸ a _ ?_⟩, fun a t _ => ?_⟩
  · have : x.1.val < 97 := x.1.2
    have : x.2.1.val < 193 := x.2.1.2
    have : x.2.2.val < 193 := x.2.2.2
    omega
  · have : l.val < 670400 := l.2
    omega
  · unfold lineSign
    split_ifs
    exacts [a.1 _, a.2 _ _]
/-- The sums of the model's signs, in the order of the code. -/
theorem sums_signs {i : ℕ} (hi : i < 670400 + 670400) : sums V.pub (fun t : Fin 4953953 => V.sign (lineSign t)) ⟨i, hi⟩ =
    if i < 670400 then V.short (.ofNat _ i) else V.long (.ofNat _ i) := by
  have e1 : onPoint (fun t : Fin 4953953 => V.sign (lineSign t)) = fun x => V.sign (.pt x) := funext fun x => by
    have : x.1.val < 97 := x.1.2
    have : x.2.1.val < 193 := x.2.1.2
    have : x.2.2.val < 193 := x.2.2.2
    rw [onPoint, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), lineSign_pt]
  have e2 : onOwn (fun t : Fin 4953953 => V.sign (lineSign t)) = fun x => V.sign (.own x.1 x.2) := funext fun x => by
    have : x.2.val < 670400 := x.2.2
    rw [onOwn, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), lineSign_own]
  rw [sums, e1, e2]
  split_ifs with e
  · rw [show (⟨i, hi⟩ : Fin (670400 + 670400)) = .castAdd _ (.ofNat 670400 i) from Fin.ext (Nat.mod_eq_of_lt e).symm, Fin.append_left]
    rfl
  · rw [show (⟨i, hi⟩ : Fin (670400 + 670400)) = .natAdd _ (.ofNat 670400 i) from
      Fin.ext (by simp only [Fin.val_natAdd, Fin.val_ofNat]; omega), Fin.append_right]
    rfl

theorem lines_val : moulin_lines.layout.Profile.lines moulin_lines.profile.D18 ⦃ r => r.val = 670400 ⦄ :=
  Refine.MoulinLines.fits18.lines_spec Refine.MoulinLines.good18

variable [moulin_unaided.Ext] (T : Told V R) (s : St V R p ls h c)
include T s
theorem signs_values {g : gadgets.Signs} (a : SignsAre V p g n σ) (hc : c + (n + 2) < 2 ^ 31) :
    gadgets.long.Signs.values g p ⦃ y => Go V R p y.2 ls [] h c (n + 2) ∧ Rdys y.2 y.1 ∧
      Has R y.2 y.1 n fun i => invRoot (V.sq (σ i)) • ev V.k (atom (.cell (.sign (σ i)))) ⦄ := by
  obtain ⟨m, rdy⟩ := a.a.means T s
  unfold gadgets.long.Signs.values
  refine spec_bind (signs_times (R := R) a fp_one 0) fun z ⟨e, hz⟩ => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (lanes_spec s.good (m := 1) (n := n) (top := 0) rfl one_pos (F := fun _ i => 1 * invRoot (V.sq (σ i)))
    (Y := fun _ i => ev V.k (atom (.cell (.sign (σ i))))) (Nat.zero_le _) (fun j hj => ?_) (s.room (by omega)))
    fun w ⟨q, b, _, _, r⟩ => ⟨(s.quiet q).weaken (by omega), r (Nat.zero_le _) fun j hj => ?_, b.congr fun i _ => by simp⟩
  · obtain rfl : j = 0 := by omega
    exact ⟨e ▸ m, hz⟩
  · obtain rfl : j = 0 := by omega
    exact e ▸ rdy
theorem nonces_multiply (x : NoncesIs V R p N 0 rdy) (hp : ls ++ twinTies 670400 (fun l => .line (.ofNat _ l)) <+: plan V)
    (hc : c + 2 ^ 24 < 2 ^ 31) : N.multiply p ⦃ y =>
      Go V R p y.2 ls (twinTies 670400 fun l => .line (.ofNat _ l)) h c (2 ^ 24) ∧ NoncesIs V R y.2 y.1 1 False ⦄ := by
  have g := s.good.toFormed
  unfold program.Nonces.multiply
  refine spec_bind (len_spec _) fun i hi => ?_
  rw [x.sums.2.len] at hi
  step as ⟨lines, hl⟩
  have hl : lines.val = 670400 := by omega
  refine spec_bind (m_slice g x.sums.2 (s := 0#usize) (e := lines) (by simp) (by omega)) fun u ⟨mu, ru⟩ => ?_
  step as ⟨e, he⟩
  refine spec_bind (m_slice g x.sums.2 (s := lines) (e := e) (by omega) (by omega)) fun v ⟨mv, rv⟩ => ?_
  refine spec_bind (array_gives _ (by decide)) ?_; rintro _ rfl
  refine spec_bind (array_gives _ (by decide)) ?_; rintro _ rfl
  rw [show lines.val - (0#usize).val = 670400 by simpa using hl] at mu
  rw [show e.val - lines.val = 670400 by omega] at mv
  refine spec_bind (twin_ties T s mu mv (ru x.sums.1) (rv x.sums.1) x.left x.right hp (fun l hl' => ⟨?_, ?_⟩) (by omega)) ?_
  · simp only [UScalar.ofNatCore_val_eq, Nat.zero_add, if_pos hl']; rfl
  · rw [if_neg (by omega), show Fin.ofNat 670400 (lines.val + l) = .ofNat 670400 l from Fin.ext (by simp only [Fin.val_ofNat]; omega)]
    rfl
  rintro ⟨w, q⟩ ⟨go, m⟩
  have x' := x.mono go.later
  exact spec.ret ⟨go.weaken (by norm_num), x'.sums, x'.left, x'.right, x'.last, x'.last_masks, x'.mixer,
    fun _ => ⟨m, False.elim⟩, fun h => absurd h (by decide)⟩
theorem nonces_mix (sq : V.Squares) (x : NoncesIs V R p N 1 True) (hp : ls ++ ties 670208 (fun v => .sg (.ofNat _ v)) <+: plan V)
    (hc : c + 2 ^ 24 < 2 ^ 31) : N.mix p ⦃ y =>
      Go V R p y.2 ls (ties 670208 fun v => .sg (.ofNat _ v)) h c (2 ^ 24) ∧ NoncesIs V R y.2 y.1 2 False ⦄ := by
  have en := x.entries le_rfl
  unfold program.Nonces.mix
  refine spec_bind (len_spec _) fun i hi => ?_
  rw [x.last_masks.wires.len] at hi
  simp only [alloc.sync.Arc.Insts.CoreCloneClone.clone, bind_tc_ok]
  refine spec_bind (outside_spec _ _ s.good en.1 (en.2 trivial) hi (mixer_acts x.mixer) (s.room (by omega))) ?_
  rintro ⟨m, p3⟩ ⟨q3, hm, rm, -⟩
  have g3 := s.quiet q3
  have n3 := x.mono g3.later
  have s3 := g3.stays
  have use (i) (hi : i < 670208) : (Pr.sg (.ofNat _ i)).Uses V.k := ⟨x.last.a.uses i hi, x.last_masks.uses i hi⟩
  have j := joined T (x := fun i => .sg (.ofNat _ i)) (a := fun i => .sign (.sg (.ofNat _ i)))
    (b := fun i => .mask (.sg (.ofNat _ i))) use fun i _ => .inl rfl
  unfold gadgets.long.Signs.by
  refine spec_bind (times_sign_call s3.good s3.layout n3.last.a.wires n3.last.inverses hm rm
    (unused_ties T s3 n3.last_masks hp) j (s3.room (by omega))) ?_
  rintro ⟨w, p4⟩ ⟨t, hw⟩
  have g4 := step_ties s3 n3.last_masks.uses (fun i hi => ?_) t
  · have n4 := n3.mono g4.later
    refine spec.ret ⟨(g3.then0 g4).weaken (by norm_num), n4.sums, n4.left, n4.right, n4.last, n4.last_masks, n4.mixer,
      fun _ => ⟨(n4.entries le_rfl).1, False.elim⟩, fun _ => ⟨hw.congr fun i hi => ?_, False.elim⟩⟩
    have u : (Sign.sg (.ofNat 670208 i)).Uses V.k := x.last.a.uses i hi
    simp only [s3.count, T.value hp (ties_at hi), View.nx, map_smul, map_add, invRoot_sq sq u, ev_name (x.last.a.uses i hi),
      ev_prod (use i hi)]
  · rw [View.tiedTo, mixed_map, show Fin.ofNat 670208 i = ⟨i, hi⟩ from Fin.ext (Nat.mod_eq_of_lt hi)]
    refine (mixing.sum _ ⟨i, hi⟩).trans ?_
    rw [mixing_on]
    refine congrArg (Block.Joined.Box.mixed · _) (funext fun l => ?_)
    exact congrArg (fun x => ev V.k (V.entry x)) (ofNat_fin l)
theorem nonces_new {pl : placement.Placement} (hl : PlacementIs V.k pl) {mixer : alloc.sync.Arc maps.Mixer} (hm : MixerIs mixer)
    {toss} (ht : V.pub = signsOf (signsIn calls (coinOf toss))) (sound : Bool) (hc : c + 2 ^ 26 < 2 ^ 31) :
    program.Nonces.new p pl mixer toss sound ⦃ y => Go V R p y.2.1 ls [] h c (2 ^ 26) ∧
      (y.2.2 = true ↔ sound = true ∧ LineSq V) ∧ (V.Squares → NoncesIs V R y.2.1 y.1 0 True) ⦄ := by
  unfold program.Nonces.new
  simp only [placement.Placement.impl.profile, alloc.sync.Arc.Insts.CoreCloneClone.clone, alloc.sync.Arc.new, bind_tc_ok, hl.profile]
  refine spec_bind (line_sources_spec T.valid hl s.good s.oneAt (s.room (by omega))) ?_
  rintro ⟨src, p2⟩ ⟨l2, f2⟩
  have g2 := s.listed l2
  have names : Names V p2 src 4953953 fun t => .sign (lineSign t) := FreeAt.signs f2 fun t ht => lineSign_no ht T.valid
  refine spec_bind (signs_new T g2.stays names sound (by omega)) ?_
  rintro ⟨sg, p3, so1⟩ ⟨g3', h3, hs1⟩
  have g3 := g2.then0 g3'
  refine spec_bind (signs_values T g3.stays h3 (by omega)) ?_
  rintro ⟨vals, p4⟩ ⟨g4', r4, h4⟩
  have g4 := g3.then0 g4'
  refine spec_bind lines_val fun i hi => ?_
  step as ⟨i1, h1⟩
  refine spec_bind (sums_hold toss) fun m cm => ?_
  rw [← ht] at cm
  refine spec_bind (outside_spec _ ⟨m⟩ g4.stays.good h4 r4 (show i1.val = 670400 + 670400 by omega) (acts_of (lineSums V.pub) cm)
    (g4.stays.room (by omega))) ?_
  rintro ⟨sm, p5⟩ ⟨q5, h5, r5, -⟩
  have g5 := g4.then0 (g4.stays.quiet q5)
  refine spec_bind (entry_masks_spec T.valid hl g5.stays.good g5.stays.oneAt (g5.stays.room (by omega))) ?_
  rintro ⟨em, p6⟩ ⟨l6, b0, b1⟩
  have g6 := g5.then0 (g5.stays.listed l6)
  refine spec_bind (last_signs_spec T.valid hl g6.stays.good g6.stays.oneAt (g6.stays.room (by omega))) ?_
  rintro ⟨last, p7⟩ ⟨l7, a0, a1⟩
  have g7 := g6.then0 (g6.stays.listed l7)
  refine spec_bind (array_gives _ (by decide)) ?_; rintro _ rfl
  refine spec_bind (signs_new T g7.stays a0 so1 (by omega)) ?_
  rintro ⟨sg', p8, so2⟩ ⟨g8', h8, hs2⟩
  refine spec_bind (array_gives _ (by decide)) ?_; rintro _ rfl
  have l78 := g8'.later
  have l68 := l7.quiet.toLater.trans l78
  have l58 := l6.quiet.toLater.trans l68
  refine spec.ret ⟨(g7.then0 g8').weaken (by norm_num), ?_, fun sq => ⟨⟨r5.mono h5.valid l58, (h5.mono l58).congr fun i hi => ?_⟩,
    b0.mono l68, b1.mono l68, h8, a1.mono l78, hm, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩⟩
  · rw [hs2, hs1, all_lines fun x => Sq (V.sq x), LineSq, and_assoc, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ⟨fun a v => ?_, fun a v _ => a _⟩
    simpa only [ofNat_fin] using a v v.isLt
  · refine ((lineSums V.pub).sum _ ⟨i, hi⟩).trans ?_
    beta_reduce
    rw [← sums_signs hi, show (fun j : Fin 4953953 => invRoot (V.sq (lineSign j)) • ev V.k (atom (.cell (.sign (lineSign j))))) =
      ev V.k ∘ fun j : Fin 4953953 => V.sign (lineSign j) from funext fun j => (ev_sign sq (names.uses j j.2)).symm]
    exact ((lineSums V.pub).comm (ev V.k) _ _).symm
theorem noise_new {pl : placement.Placement} (hl : PlacementIs V.k pl) {i : Usize} (hi : i.val < 238) (sound : Bool)
    (hc : c + 2 ^ 13 < 2 ^ 31) :
    program.noise p pl i sound ⦃ y => Go V R p y.2.1 ls [] h c (2 ^ 13) ∧
      (y.2.2 = true ↔ sound = true ∧ (∀ u < 14, ∀ e j, Sq (V.sq (.bit (numOf i u) e j))) ∧ ∀ j, Sq (V.sq (.nb (tn i) j))) ∧
      (V.Squares → NoiseIs V R y.2.1 y.1 i false [] 0 0 True True []) ⦄ := by
  have := numbers_val; have := candidates_val; have := number_bits_val; have := noise_bits_val; have := candidate_bits_val
  have block := T.valid
  have names {q w u} (hu : u < 14) (f : FreeAt V q w (2 * gOf u) (tryAt (tn i) + if u < 12 then 46 * u else 676 + 44 * (u - 12))) :
      Names V q w (2 * (numOf i u).g) fun t => .sign (bitSign (numOf i u) t) := by
    rw [numOf_g]
    exact f.signs fun t ht => ⟨numOf_uses block u, bitSign_no hu ht⟩
  unfold program.noise
  refine spec_bind (Pₘ := fun y => Go V R p y.1 ls [] h c (12 * 47) ∧ Fill (fun j w => Names V y.1 w (2 * (numOf i (0 + j)).g)
    fun t => .sign (bitSign (numOf i (0 + j)) t)) 12 y.2.val) ?_ ?_
  · unfold program.noise_loop0
    refine index_loop _ (fun k (y : program.Program × alloc.vec.Vec program.Wires) => Go V R p y.1 ls [] h c (k * 47) ∧
      Fill (fun j w => Names V y.1 w (2 * (numOf i (0 + j)).g) fun t => .sign (bitSign (numOf i (0 + j)) t)) k y.2.val)
      _ _ _ _ (by simp) ⟨by simpa using Go.refl s, Fill.nil⟩ ?_ ?_
    · rintro u it it' ⟨q, w⟩ hu e ⟨g, f⟩
      simp only [program.noise_loop0.body, e, bind_tc_ok]
      step as ⟨first, hf⟩
      rw [number_bits_val] at hf
      refine spec_bind (attempt_bits_spec T.valid hl g.stays.good g.stays.oneAt hi (by omega) (g.stays.room (by omega))) ?_
      rintro ⟨x, q'⟩ ⟨l, hx⟩
      rw [number_bits_val] at l hx
      refine spec_bind (vec_push w x (by rw [f.1]; omega)) fun w' hw => spec.ret ⟨_, rfl, ?_, ?_⟩
      · exact (g.then0 (g.stays.listed l)).weaken (by omega)
      · rw [hw]
        refine (f.imp fun _ _ _ a => a.mono l.quiet.toLater).push (names (by omega) ?_)
        rw [Nat.zero_add, gOf, if_pos (by omega), if_pos (by omega), ← hf]
        exact hx
    · rintro it it' ⟨q, w⟩ e hI
      simp only [program.noise_loop0.body, e, bind_tc_ok]
      exact spec.ret ⟨_, rfl, numbers_val ▸ hI⟩
  rintro ⟨p2, numbers⟩ ⟨g2, f2⟩
  step as ⟨first, hf⟩
  rw [numbers_val, number_bits_val] at hf
  refine spec_bind (attempt_bits_spec T.valid hl g2.stays.good g2.stays.oneAt hi (by omega) (g2.stays.room (by omega))) ?_
  rintro ⟨low, p3⟩ ⟨l3, hlow⟩
  rw [noise_bits_val] at l3 hlow
  have g3 := g2.then0 (g2.stays.listed l3)
  have s3 := g3.stays
  refine spec_bind (Pₘ := fun y => Go V R p3 y.1 ls [] h (c + (12 * 47 + (124 + 1))) (2 * 45) ∧
    Fill (fun j w => Names V y.1 w (2 * (numOf i (12 + j)).g) fun t => .sign (bitSign (numOf i (12 + j)) t)) 2 y.2.val) ?_ ?_
  · unfold program.noise_loop1
    refine index_loop _ (fun k (y : program.Program × alloc.vec.Vec program.Wires) =>
      Go V R p3 y.1 ls [] h (c + (12 * 47 + (124 + 1))) (k * 45) ∧
      Fill (fun j w => Names V y.1 w (2 * (numOf i (12 + j)).g) fun t => .sign (bitSign (numOf i (12 + j)) t)) k y.2.val)
      _ _ _ _ (by simp) ⟨by simpa using Go.refl s3, Fill.nil⟩ ?_ ?_
    · rintro u it it' ⟨q, w⟩ hu e ⟨g, f⟩
      simp only [program.noise_loop1.body, e, bind_tc_ok]
      step as ⟨i0, h0⟩
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      step as ⟨first, hf⟩
      rw [numbers_val, number_bits_val] at h0; rw [candidate_bits_val] at h2
      refine spec_bind (attempt_bits_spec T.valid hl g.stays.good g.stays.oneAt hi (by omega) (g.stays.room (by omega))) ?_
      rintro ⟨x, q'⟩ ⟨l, hx⟩
      rw [candidate_bits_val] at l hx
      refine spec_bind (vec_push w x (by rw [f.1]; omega)) fun w' hw => spec.ret ⟨_, rfl, ?_, ?_⟩
      · exact (g.then0 (g.stays.listed l)).weaken (by omega)
      · rw [hw]
        refine (f.imp fun _ _ _ a => a.mono l.quiet.toLater).push (names (by omega) ?_)
        rw [gOf, if_neg (by omega), if_neg (by omega), show 676 + 44 * (12 + u.val - 12) = first.val by omega]
        exact hx
    · rintro it it' ⟨q, w⟩ e hI
      simp only [program.noise_loop1.body, e, bind_tc_ok]
      exact spec.ret ⟨_, rfl, candidates_val ▸ hI⟩
  rintro ⟨p4, candidates⟩ ⟨g4', f4⟩
  have g4 := g3.then0 g4'
  refine spec_bind (noise_masks_spec T.valid hl g4.stays.good g4.stays.oneAt hi (g4.stays.room (by omega))) ?_
  rintro ⟨masks, p5⟩ ⟨l5, hm⟩
  have g5 := g4.then0 (g4.stays.listed l5)
  have l45 := l5.quiet.toLater
  have l35 := g4'.later.trans l45
  refine spec_mono (noise_form T g5.stays (numbers := numbers.deref) (candidates := candidates.deref)
    (by simpa only [Rust.deref_val] using f2.imp fun _ _ _ x => (x.mono l3.quiet.toLater).mono l35)
    ((FreeAt.signs (σ := fun j => .nb (tn i) (.ofNat _ j)) hlow fun t ht => ⟨block, rfl, ?_⟩).mono l35)
    (by simpa only [Rust.deref_val] using f4.imp fun _ _ _ x => x.mono l45) hm sound (by omega))
    fun y ⟨g6, hy⟩ => ⟨(g5.then0 g6).weaken (by norm_num), hy⟩
  simp only [signNo, Fin.val_ofNat, hf]; omega
end Refine.MoulinBlock.Prog
