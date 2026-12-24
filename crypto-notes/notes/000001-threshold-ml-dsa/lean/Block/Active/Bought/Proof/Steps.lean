import Block.Active.Bought.Proof.Lone
/-! # The steps of the honest signer -/
set_option maxRecDepth 8000
noncomputable section
namespace Block.Active.Bought
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Suite MoulinBlock.Active
open Block.Joined (Params kit Members Job Entry rules keyingOf batchOf dealtOf pubOf trim Slot Lives Takes enrol handed taskOf Live layout)
open MoulinBlock.Engine (Crs Piece Kept Tossed scene)
open MoulinBlock.EngineWire (Limits)
open MoulinBlock.EngineWire.Played (nonces)
open Block.Joined.Layout (coinOf unlisted)
open IdealSigner (Oracle)
open MoulinUnaided.Played Block.Middle
open Block.Witness (mem_pure mem_unif One set_set set_runs lift_zero table sig0 accepts_table pick0)
open Block.Joined.Path (two two_zero two_one two_set shift_eq fixed_map')
open MoulinUnaided.Joined.Path (upto liftVec_neg phase_neg unpack_pack)
open MoulinTracked.Signer (row)
open MoulinBlock.EngineWire.Played (Ends Holds top trimmed)
open Block.Active.Played hiding loaded request keygen sign opening signing relay signed Plays Passes Meets taking
set_option linter.unusedSectionVars false
variable [Params]
variable {T : Tools G₃} {σ : Streams T} {s g : ℕ → Fetched} {me : Fetched} {x : Draw} {ω : Table} {X : Batch} {i old : ℕ} {ok : Prop} {e : T.suite.Proof} {b : Prep}

abbrev bat (x : Draw) (old : ℕ) : Task := .batch old ⟨keyOn x, com⟩ {0, 2} Witness.level
def cmd (x : Draw) (old : ℕ) (msg : Bytes) : ℕ → Command τ
  | 0 => .keygen com (.keygen old) | 1 => .other (.coin 2 old) | 2 => .other (.batch 2 old {0, 2} Witness.level)
  | 3 => .sign (request (keyOn x) msg)
  | _ => .coordinate (request (keyOn x) msg)
variable (old s g x i) in
def m1 : Machine := fetched (held old s x i) 2 false (g i)
variable (old s g x i) in
def bm (L : List In) : Machine := (m1 s g x i old).set 2 (Run.batch 2 (bat x old) old (hold x) L)
variable (D : Auth) (dw : MoulinTracked.Signer.Slot → Fin 768 → Fp) (msg : Bytes)
variable (old s g x i) in
def lm : Machine := { (m1 s g x i old).set 2 none with loaded := update (m1 s g x i old).loaded 2 (some ⟨bat x old, 2, old, hold x, D, dw⟩) }
variable (old s g x i) in
def sm : Machine := { lm s g x i old D dw with spent := insert (2, a₀) (m1 s g x i old).spent }
variable (old s g x i) in
def om (c : Option Pick) (L : List In) : Machine := (sm s g x i old D dw).set 3 (Run.online 2 a₀ msg c L)
theorem got_1 : (m1 s g x i old).got 2 false = g i := by simp [m1, fetched_got]
theorem got_0 (h : 2 ≠ old) : (m1 s g x i old).got old false = s i := by simp [m1, fetched_got, held, Machine.store, Machine.set, h.symm]
theorem stored_0 : (held old s x i).stored old = some ⟨hold x, false, 0, x.s.1⟩ := by simp [held, Machine.store]
theorem stored_1 : (m1 s g x i old).stored old = some ⟨hold x, false, 0, x.s.1⟩ := stored_0 (s := s) (i := i)
theorem bm_step (L y) : (bm s g x i old L).step i 2 (.inr y) = (bm s g x i old L).batch i 2 2 (bat x old) old (hold x) (y :: L) := by
  simp only [Machine.step, bm, set_runs]
theorem om_step (c L y) : (om s g x i old D dw msg c L).step i 3 (.inr y) = (om s g x i old D dw msg c L).online i 3 2 a₀ msg c (y :: L) := by
  simp only [Machine.step, om, set_runs]
theorem loaded_1 : (sm s g x i old D dw).loaded 2 = some ⟨bat x old, 2, old, hold x, D, dw⟩ := by simp [sm, lm]
theorem om_loaded (c L) : (om s g x i old D dw msg c L).loaded 2 = some ⟨bat x old, 2, old, hold x, D, dw⟩ := loaded_1 (s := s) (g := g) (i := i) D dw
theorem om_got (c L) : (om s g x i old D dw msg c L).got = (m1 s g x i old).got := rfl
abbrev tr (g : ℕ → Fetched) (x : Draw) (old i : ℕ) : Attempt := (g i).attempt ((bat x old).first i) x.A a₀
abbrev spot (x : Draw) (old : ℕ) (L : List In) : Place := ⟨2, bat x old, some (a₀, msg), L ++ [.loaded D dw]⟩
variable {p : Pick} (F : Fine ω x.A x.s msg p)
include F in
theorem b₀ {N} (ne : 2 ≠ old) (may : b.may bad i 2 (bat x old) false = some N) (was : b.drawn 2 = some g) :
    Runs ω i ok e ((held old s x i).step i 2 (.inl (.other (.batch 2 old {0, 2} Witness.level)))) b [] (((none, []), bm s g x i old []), b.give i 2 false g,
      [.send (Place.at ⟨2, bat x old, none, []⟩) ((g i).batch.first ((bat x old).weight Fp i • (s i).dealt.1)
        fun a => packed x.A ((g i).lifted ((bat x old).first i) a))]) := by
  simp only [Machine.step, Machine.start, stored_0, Option.elim]
  refine On.bind (a := (some (g i), b.give i 2 false g, [])) (On.map (a := (some (g i), b.give i 2 false g, 0)) ?_ _) ?_
  · simp only [Prep.answer, may, was, Option.elim]; exact .pure _
  · refine Runs.of_eq (p := (m1 s g x i old).batch i 2 2 (bat x old) old (hold x) []) rfl ?_
    rw [F.mat, got_1, show (m1 s g x i old).sh old = (s i).dealt.1 by simp [Machine.sh, stored_1, got_0 ne]]; rfl
theorem b₁ : Runs ω i ok e ((bm s g x i old []).step i 2 (.inr (.loaded D dw))) b []
    (((none, []), bm s g x i old [.loaded D dw]), b, [.commit (Place.at ⟨2, bat x old, none, [.loaded D dw]⟩) ((g i).batch.check D)]) := by
  rw [bm_step]; refine .of_eq rfl ?_
  rw [show (bm s g x i old []).got = (m1 s g x i old).got from rfl, got_1, bm, set_set]; rfl
theorem b₂ (y) : (bm s g x i old [y]).step i 2 (.inr .committed) =
    (bm s g x i old [y]).given (act (.release (Place.at ⟨2, bat x old, none, [y]⟩))) (bm s g x i old [.committed, y]).quiet := by
  rw [bm_step, bm, bm, ← set_set (m1 s g x i old) 2 (Run.batch 2 (bat x old) old (hold x) [y])
    (Run.batch 2 (bat x old) old (hold x) [.committed, y])]; rfl
theorem b₃ (y : ok) (he : e.passes = some (Place.at ⟨2, bat x old, none, [.loaded D dw]⟩)) :
    Runs ω i ok e ((bm s g x i old [.committed, .loaded D dw]).step i 2 (.inr .go)) b []
      (((none, []), lm s g x i old D dw), b, [.passes (Place.at ⟨2, bat x old, none, [.loaded D dw]⟩)]) := by
  rw [bm_step]; refine run_passes y he (.of_eq rfl ?_)
  rw [bm, set_set]; rfl
include F in
theorem o₀ : Runs ω i ok e ((lm s g x i old D dw).step i 3 (.inl (.sign (request (keyOn x) msg)))) b []
    (((none, [.release []]), om s g x i old D dw msg none []), b,
    [.follow 2, .send (spot D dw msg x old []).at (Field.W.of ((tr g x old i).openW ((bat x old).first i) (dw a₀)))]) := by
  have : (lm s g x i old D dw).step i 3 (.inl (.sign (request (keyOn x) msg))) = (sm s g x i old D dw).online i 3 2 a₀ msg none [] :=
    if_pos ⟨⟨_, loaded_1 (s := s) (g := g) (x := x) (i := i) D dw, rfl, rfl⟩, id⟩
  rw [this, Machine.online, loaded_1]
  refine .of_eq rfl ?_
  rw [F.mat, show (sm s g x i old D dw).got = (m1 s g x i old).got from rfl, got_1]; rfl
include F in
theorem o₁ (W) (hW : unpack W + (tr g x old i).pub = 0) : Runs ω i ok e ((om s g x i old D dw msg none []).step i 3 (.inr (.W W))) b []
    (((none, []), om s g x i old D dw msg p [.W W]), b, [.send (spot D dw msg x old [.W W]).at (Field.v.of
      (∑ k, vCoef row p.c D.1 k * (tr g x old i).test k +
        if (bat x old).first i then vConst row p.c D.1 else 0))]) := by
  refine runs_law.2 (Witness.mem_of_eq ?_)
  rw [om_step, Machine.online, om_loaded]
  refine (law_then (law_ora (g := ω) (fun _ _ => rfl) ..) _).trans ((law_then (law_digest (g := ω) (fun _ _ => rfl) ..) _).trans ?_)
  simp only [Attempt.openV, LawfulMonad.bind_assoc, pure_bind]
  refine (law_then (law_pick (g := ω) (fun _ _ => rfl) ..) _).trans ?_
  rw [om_got, got_1, F.mat, hW, picked F, ← Middle.fixed_serve]
  simp only [Option.map, om, set_set]
  rfl
include F in
theorem o₂ (W v) : Runs ω i ok e ((om s g x i old D dw msg (some p) [.W W]).step i 3 (.inr (.v v))) b []
    (((none, []), om s g x i old D dw msg (some p) [.v v, .W W]), b, [.send (spot D dw msg x old [.v v, .W W]).at
      (Field.masked.of ((tr g x old i).openCheck row D.1 p.c (dw a₀) W v))]) := by
  rw [om_step, Machine.online, om_loaded]
  refine .of_eq rfl ?_
  rw [F.mat, om_got, got_1, om, set_set]; rfl
include F in
theorem o₃ (ne : 2 ≠ old) (W v y) (h : (s i).dealt.2 = 0) (h' : (g i).pads.2 = 0) :
    Runs ω i ok e ((om s g x i old D dw msg (some p) [.v v, .W W]).step i 3 (.inr (.sum y))) b [] (((none, []), (sm s g x i old D dw).set 3 none), b,
      [.send (spot D dw msg x old [.sum y, .v v, .W W]).at (Field.z.of ((tr g x old i).respond p.c ((bat x old).weight Fq i • modq x.s.1) y))]) := by
  have sq : (om s g x i old D dw msg (some p) [.v v, .W W]).sq old = modq x.s.1 := by
    rw [Machine.sq, show (om s g x i old D dw msg (some p) [.v v, .W W]).stored old = some ⟨hold x, false, 0, x.s.1⟩ from
      stored_0 (s := s) (i := i)]
    simp [om_got, got_0 ne, h]
  rw [om_step, Machine.online, om_loaded]
  refine .of_eq rfl (congrArg₂ Prod.mk (congrArg (Prod.mk _) (set_set ..)) (congrArg (fun v => (b, [Act.send _ (Field.z.of v)])) ?_))
  rw [F.mat, sq, om_got, got_1, h', add_zero]
theorem one : One (cmd x old msg) := Set.subsingleton_of_forall_eq (2, a₀) fun ⟨_, _⟩ ⟨n, _, _, _, e⟩ => by
  rcases n with _ | _ | _ | _ | n <;> cases e; rfl
theorem first_0 : (bat x old).first 0 = true := decide_eq_true fun _ _ => Nat.zero_le _
theorem weights (K : Type) [_root_.Field K] (h2 : (2 : K) ≠ 0) : (bat x old).weight K 0 + (bat x old).weight K 2 = 1 := by
  have r₀ : rank {0, 1, 2} 0 = 1 := by decide
  have r₂ : rank {0, 1, 2} 2 = 3 := by decide
  simp only [Task.weight, lagrange, com, show ({0, 2} : Finset ℕ).erase 0 = {2} by decide, show ({0, 2} : Finset ℕ).erase 2 = {0} by decide,
    prod_singleton, r₀, r₂]
  push_cast
  rw [show (3 - 1 : K) = 2 by norm_num, show (1 - 3 : K) = -2 by norm_num]
  field_simp
  norm_num
omit D dw in
theorem can_take {u : Rest T} {c : Cfg T} {l notes} (A : Lone (cmd x old msg) u c 1 notes (held old s x 0) l b) :
    Gets σ (go 0 1 (.inl (.other (.coin 2 old))) .none) c fun _ c' => Lone (cmd x old msg) u c' 2 ((0, 1, .token ()) :: notes) (held old s x 0) l (b.join 2) := by
  have run : Runs σ.tab 0 False (.none : T.suite.Proof) ((held old s x 0).step 0 1 (.inl (.other (.coin 2 old)))) b []
      (((none, [.token ()]), held old s x 0), b.join 2, []) := by
    simp only [Machine.step, Machine.start, if_pos (show ((held old s x 0).stored old).isSome by rw [stored_0]; rfl)]
    exact .of_eq rfl (by rw [show joins bad (some 0) b 2 = _ from if_pos ⟨0, rfl, by decide⟩])
  exact (lone_go A (one msg) (.inl ⟨rfl, rfl, rfl⟩) trivial (.ret _ _) run (.ret _ _)).mono fun _ _ q => q.2
end Block.Active.Bought
