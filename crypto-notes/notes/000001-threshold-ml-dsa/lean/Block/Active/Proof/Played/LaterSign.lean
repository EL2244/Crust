import Block.Active.Proof.Played.LaterKeygen
import Moulin.Correct.Main
/-! # The take-up and the load of a block, an attempt and the last step of the coordinator -/
set_option maxRecDepth 8000
noncomputable section
namespace Block.Active.Played
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Suite MoulinBlock.Active
open Block.Joined (Params kit Members Job Entry rules keyingOf dealtOf pubOf Slot Lives Takes enrol handed taskOf Live layout)
open MoulinBlock.Engine (Crs Piece Kept Tossed scene)
open MoulinBlock.EngineWire (Limits)
open MoulinBlock.EngineWire.Played (nonces)
open Block.Joined.Layout (coinOf unlisted)
open IdealSigner (Oracle)
open MoulinUnaided.Played Block.Middle
open Block.Witness (mem_pure mem_unif One set_set set_runs lift_zero table sig0 accepts_table pick0)
open Block.Joined.Path (two two_zero two_one two_set shift_eq fixed_map' Tried)
open MoulinUnaided.Joined.Path (upto liftVec_neg phase_neg unpack_pack)
open MoulinTracked.Signer (row)
open MoulinBlock.EngineWire.Played (Ends Holds top trimmed)
set_option linter.unusedSectionVars false
variable [Params]
variable {T : Tools G₃} {σ : Streams T} {s g : ℕ → Fetched} {me : Fetched} {x : Draw} {ω : Table} {X : Batch} {i old : ℕ} {ok : Prop} {e : T.suite.Proof} {b : Prep}

abbrev a₀ : MoulinTracked.Signer.Slot := (0 : Fin 238)
theorem scales : row.g₂ = 4 * row.g₁ := Size.scales _
abbrev hold (x : Draw) : Holding τ := ⟨keyOn x, com⟩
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
theorem key_snd {msg p} (F : Fine ω x.A x.s msg p) : keyOn x = (x.sd.rho, high (image x.A x.s)) := congrArg (_, high ·) (F.kept _).2
include F in
theorem b₀ {N} (ne : 2 ≠ old) (may : b.may bad i 2 (bat x old) false = some N) (was : b.drawn 2 = some g) :
    Runs ω i ok e ((held old s x i).step i 2 (.inl (.other (.batch 2 old {0, 1} Witness.level)))) b [] (((none, []), bm s g x i old []), b.give i 2 false g,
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
theorem picked {msg p} (F : Fine ω x.A x.s msg p) : Hop.eval ω (Moulin.pick (call <| Oracle.hash ·) x.A
    (Hop.eval ω (digest (call <| Oracle.hash ·) ⟨(keyOn x).1, x.A, (keyOn x).2⟩ msg)) 0) = some p := by
  rw [← F.pick x.sd.rho, ← key_snd F]; simp only [pickAt, Core.pickOn, Hop.eval_bind, Hop.eval_call, F.mat]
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
  refine .of_eq rfl (congrArg₂ Prod.mk (congrArg (Prod.mk _) (set_set ..))
    (congrArg (Prod.mk _) (congrArg (fun v => [Act.send _ (Field.z.of v)]) ?_)))
  rw [F.mat, sq, om_got, got_1, h', add_zero]
theorem hints_rho (r A t c z w) : hintsFor ⟨r, A, t⟩ c z w = hintsFor ⟨0, A, t⟩ c z w := rfl
theorem eval_assemble {pk m p W pub y Z s} (e : s = ⟨p.ct, Moulin.reduce Z + y + offsetVec p.offset, hintsFor pk p.c
    (Moulin.reduce Z + y + offsetVec p.offset) (bucket (offsetBy pk.A (unpack W + pub) p.offset))⟩)
    (h : Hop.eval ω (accepts (call <| Oracle.hash ·) 55 pk m s)) : Hop.eval (blank ω) (assemble (ora <| .hash ·) pk m p W pub y Z) = some s := by
  subst e; simp only [assemble, Hop.eval_bind, Hop.eval_pure]; exact if_pos h
include F in
theorem g₁ (m : Machine) (pub W Z) (hW : unpack W + pubDigits x.A pub = 0)
    (hZ : Moulin.reduce Z + liftVec kit.size.lift₁ pub.1 0 = scale p.c (modq x.s.1)) :
    Runs ω 0 ok e (m.gather 4 (keyOn x) msg pub W Z) b [] (((none, [.signature (sig x.A x.s p)]), m.set 4 none), b, []) := by
  refine runs_law.2 (Witness.mem_of_eq ?_)
  refine (law_then (law_ora (g := ω) (fun _ _ => rfl) ..) _).trans ((law_then (law_digest (g := ω) (fun _ _ => rfl) ..) _).trans
    ((law_then (law_pick (g := ω) (fun _ _ => rfl) ..) _).trans ?_))
  rw [F.mat, hW, picked F]
  refine (law_then (law_plain (g := ω) (fun _ _ => rfl) (noDraw_assemble _ _ _ _ _ _ _) (plain_assemble _ _ _ _ _ _ _) _) _).trans ?_
  rw [key_snd F, eval_assemble (s := sig x.A x.s p) (by rw [hW, hZ, add_comm (scale p.c _), hints_rho, sig]) (F.valid x.sd.rho)]
  rfl
theorem one : One (cmd x old msg) := Set.subsingleton_of_forall_eq (2, a₀) fun ⟨_, _⟩ ⟨n, _, _, _, e⟩ => by
  rcases n with _ | _ | _ | _ | n <;> cases e; rfl
theorem first_0 : (bat x old).first 0 = true := decide_eq_true fun _ _ => Nat.zero_le _
theorem first_1 : (bat x old).first 1 = false := decide_eq_false fun h => absurd (h 0 (mem_insert_self ..)) (by omega)
theorem weights (K : Type) [_root_.Field K] : (bat x old).weight K 0 + (bat x old).weight K 1 = 1 := by
  have r₀ : rank {0, 1, 2} 0 = 1 := by decide
  have r₁ : rank {0, 1, 2} 1 = 2 := by decide
  simp only [Task.weight, lagrange, com, show ({0, 1} : Finset ℕ).erase 0 = {1} by decide, show ({0, 1} : Finset ℕ).erase 1 = {0} by decide,
    prod_singleton, r₀, r₁]
  norm_num
omit D dw in
theorem can_take (hs : ∀ i, ((held old s x i).stored old).isSome := fun _ => by rw [stored_0]; rfl) {u : Rest T} {c : Cfg T} {l H notes} (B : Both old l H 16)
    (A : At (cmd x old msg) u c (upto 1) notes (two (held old s x 0) (held old s x 1)) l b) : Gets σ (taking old) c fun _ c' => ∃ l', Both old l' H 16 ∧
      At (cmd x old msg) u c' (upto 2) ((1, 1, .token ()) :: (0, 1, .token ()) :: notes) (two (held old s x 0) (held old s x 1)) l' ((b.join 2).join 2) := by
  have run (i) (hi : i ≠ 2) (b : Prep) : Runs σ.tab i False (.none : T.suite.Proof) ((held old s x i).step i 1 (.inl (.other (.coin 2 old)))) b []
      (((none, [.token ()]), held old s x i), b.join 2, []) := by
    simp only [Machine.step, Machine.start, if_pos (hs i)]
    exact .of_eq rfl (by rw [show joins bad (some i) b 2 = _ from if_pos ⟨i, rfl, hi⟩])
  refine pair_go A (one msg) (.inl ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) trivial (.ret _ _) (run 0 (by decide) _) (.ret _ _) (.ret _ _) (run 1 (by decide) _) (.ret _ _)
    fun c' l' e₀ e₁ A => .pure ⟨l', fun i hi => ?_, A⟩
  rcases hi with rfl | rfl
  exacts [e₀ ▸ B 0 (.inl rfl), e₁ ▸ B 1 (.inr rfl)]
theorem can_sign (F : Fine σ.tab x.A x.s msg p) (ne : 2 ≠ old) (K : Keyed s me x) (Y : Tried a₀ g X) (hE : (X.tries a₀).E = 2 ^ 41) {u : Rest T} (hl : u.2.1 2 a₀) {c : Cfg T} {N l H notes}
    (hn : b.named 2 = some (bat x old, N)) (hd : b.drawn 2 = some g) (hf : ∀ i, (i, 2, false) ∉ b.fetched) (ok : σ.ok' ((2, bat x old), 0, 1))
    (B : Both old l H 16) (h1 : H 2 = []) (A : At (cmd x old msg) u c (upto 2) notes (two (held old s x 0) (held old s x 1)) l b) :
    Gets σ (sign (keyOn x) old Witness.level ((g 0).pub a₀) msg) c fun _ c' => Told (cmd x old msg) c'.log
      (update (upto 4) 0 5) ((0, 4, .signature (sig x.A x.s p)) :: (1, 3, .release []) :: (0, 3, .release []) :: notes) := by
  have one := one (x := x) (old := old) msg
  have fits (a L) : Fits σ ⟨2, bat x old, a, L⟩ := ⟨.inl rfl, .inl rfl, ok⟩
  have out2 {M : Type} [AddCommGroup M] (a L) (y : M) : part2 (Place.at ⟨2, bat x old, a, L⟩).2 y = 0 :=
    congrArg List.sum (if_neg (show 2 ∉ ({0, 1} : Finset ℕ) by decide))
  let y := X.tries a₀; let ρ := row; let pub := (g 0).pub a₀
  have l₀ : (g 0).lifted true a₀ = (-liftVec kit.size.lift₁ pub.1 0, -liftVec kit.size.lift₂ pub.2 0) := by
    rw [Fetched.lifted, Y.nonce.1, (Y.rest 0 (by omega)).1]; exact Prod.ext (liftVec_neg ..) (liftVec_neg ..)
  have l₁ : (g 1).lifted false a₀ = 0 := by
    rw [Fetched.lifted, Y.nonce.2, (Y.rest 1 le_rfl).1]; exact Prod.ext (funext fun _ => lift_zero _) (funext fun _ => lift_zero _)
  let W : Fin 768 → Fp := packed x.A ((g 0).lifted true a₀)
  have hW : unpack W + pubDigits x.A pub = 0 := by
    simp only [W, packed, l₀, unpack_pack, pubDigits]
    rw [← zero_sub (liftVec _ pub.1 0), app_sub, app_zero, zero_sub, ← neg_add]; exact phase_neg _
  have mw : ((g 0).batch.2.2 a₀).2.2 + ((g 1).batch.2.2 a₀).2.2 = y.mw := congrArg (·.2.2) Y.first
  have ts : ((g 0).batch.2.2 a₀).2.1 + ((g 1).batch.2.2 a₀).2.1 = y.test ρ X.M.1 := congrArg (·.2.1) Y.first
  have rs : ((g 0).batch.2.2 a₀).1 + ((g 1).batch.2.2 a₀).1 = ((X.total ρ).2.2 a₀).1 := congrArg (·.1) Y.first
  refine (can_round (v₂ := 0) A one (.inl ⟨rfl, rfl⟩) (by exact trivial) (fits _ _) (by simp [level, ne]) B (out2 _ _ _).symm
    (b₀ msg F (N := N) ne (by simp [Prep.may, hn, hf, Task.S]) hd)
    (b₀ msg F (N := N) (g := g) ne (by simp [Prep.may, Prep.give, hn, hf, Task.S]) (by simp [Prep.give]))).then ?_
  rintro _ c ⟨rfl, l, B, A⟩
  rw [out2, add_zero, first_0, first_1, (K.wide 0 (by omega)).2, (K.wide 1 le_rfl).2]
  generalize e : (g 0).batch.first _ _ + (g 1).batch.first _ _ = d
  have hD : d .load = x.M - X.M := by
    simp only [← e, BatchShare.first, Pi.add_apply, Field.of_self, Field.of_ne (show Field.load ≠ .dw by decide), add_zero]
    rw [← add_sub_add_comm, ← add_smul, weights Fp, one_smul, Y.load]
  have hw : d .dw a₀ = W - y.mw := by
    simp only [← e, BatchShare.first, Pi.add_apply, Field.of_self, Field.of_ne (show Field.dw ≠ .load by decide), zero_add, l₁,
      Witness.packed_zero]
    rw [← mw]; abel
  dsimp only
  generalize d .load = D at hD
  generalize d .dw = dw at hw
  have hD₁ : X.M.1 + D.1 = keyVec x.s := by rw [hD, Prod.fst_sub, K.key, add_sub_cancel]; rfl
  refine (can_vow A one rfl (fits _ _) (by simp [level, ne]) rfl B h1 (by
    rw [out2, add_zero, ← BatchShare.check_add, BatchShare.check, Prod.snd_add, Prod.fst_add, Y.rows]
    refine (Batch.check_total X ρ D).trans (sum_eq_zero fun j _ => ?_)
    have := keyError_true x.s x.M.2.1 D j
    rw [← K.key, hD, sub_sub_cancel] at this
    rw [hD, this, mul_zero]) (b₁ D dw) (b₁ D dw) (b₂ _) (b₂ _)).then ?_
  rintro ⟨e, _⟩ c ⟨l, H, R, -, -, A⟩
  refine (can_end A one rfl R (fun _ => b₃ D dw) fun _ => b₃ D dw).then ?_
  rintro _ c ⟨l, B, A⟩
  refine (can_follow (j := 25) A one (.inl ⟨rfl, rfl⟩) (by exact hl) (fits _ _) rfl (by simp [level, ne]) (B.mono (show 16 + 1 + 1 ≤ 25 by decide))
    (o₀ D dw msg F) (o₀ D dw msg F)).then ?_
  rintro _ c₁ ⟨rfl, l, H, B, A⟩
  have eW : (tr g x old 0).openW ((bat x old).first 0) (dw a₀) + (tr g x old 1).openW ((bat x old).first 1) (dw a₀) = W := by
    simp only [Attempt.openW, Fetched.attempt, first_0, first_1, hw, if_true, Bool.false_eq_true, if_false, ← mw]; abel
  simp only [← Field.of_add, Field.of_self, eW]
  refine (can_round (v₂ := 0) A one (.inr ⟨rfl, rfl⟩) (by exact trivial) (fits _ _) (by simp [level, ne]) B (out2 _ _ _).symm (o₁ D dw msg F W hW)
    (o₁ D dw msg F W (by rw [← hW]; exact congrArg (unpack W + pubDigits _ ·) Y.pub))).then ?_
  rintro _ c₂ ⟨rfl, l, B, A⟩
  have eV : (∑ k, vCoef ρ p.c D.1 k * (tr g x old 0).test k + if (bat x old).first 0 then vConst ρ p.c D.1 else 0) +
      (∑ k, vCoef ρ p.c D.1 k * (tr g x old 1).test k + if (bat x old).first 1 then vConst ρ p.c D.1 else 0) =
      vConst ρ p.c D.1 + ∑ k, vCoef ρ p.c D.1 k * y.test ρ X.M.1 k := by
    simp only [first_0, first_1, if_true, Bool.false_eq_true, if_false, add_zero, ← ts, Fetched.attempt, Pi.add_apply, mul_add, sum_add_distrib]
    ring
  have v41 : vConst ρ p.c D.1 + ∑ k, vCoef ρ p.c D.1 k * y.test ρ X.M.1 k =
      (linearForm p.c (cross row 0 x.s) (gram row x.s) : ℤ) + 2 ^ 41 := by
    rw [Try.sum_test y scales p.c hD₁, Y.vals.1, hE, Y.vals.2.1, add_zero]; norm_num
  simp only [out2, add_zero, ← Field.of_add, Field.of_self, ρ, eV]
  refine (can_round (v₂ := 0) A one (.inr ⟨rfl, rfl⟩) (by exact trivial) (fits _ _) (by simp [level, ne]) B (out2 _ _ _).symm
    (o₂ D dw msg F _ _) (o₂ D dw msg F _ _)).then ?_
  rintro _ c₃ ⟨rfl, l, B, A⟩
  have eM (v) (hv : v = vConst ρ p.c D.1 + ∑ k, vCoef ρ p.c D.1 k * y.test ρ X.M.1 k) :
      (tr g x old 0).openCheck ρ D.1 p.c (dw a₀) W v + (tr g x old 1).openCheck ρ D.1 p.c (dw a₀) W v = -y.Δ.2.1 := by
    have z : y.errors ρ X.M.1 D.1 p.c (W - dw a₀) v = 0 := (Try.errors_eq_zero ..).2
      ⟨by rw [hw, sub_sub_cancel], hv, by rw [hv, v41, Y.vals.2.1]; exact F.gate⟩
    simp only [Attempt.openCheck, Fetched.attempt]
    rw [← Cover.masked_add, rs, Batch.masked_total, z]; simp [y]
  simp only [out2, add_zero, ← Field.of_add, Field.of_self, ρ, eM _ rfl]
  refine (can_round (v₂ := 0) A one (.inr ⟨rfl, rfl⟩) (by exact trivial) (fits _ _) (by simp [level, ne]) B (out2 _ _ _).symm
    (o₃ D dw msg F ne _ _ _ (congrArg Prod.snd (K.wide 0 (by omega)).2) (Y.rest 0 (by omega)).2)
    (o₃ D dw msg F ne _ _ _ (congrArg Prod.snd (K.wide 1 le_rfl).2) (Y.rest 1 le_rfl).2)).then ?_
  rintro _ c₄ ⟨rfl, l, B, A⟩
  let Z (i : ℕ) := (tr g x old i).respond p.c ((bat x old).weight Fq i • modq x.s.1) (-y.Δ.2.1)
  have eZ : Moulin.reduce (Z 0 + Z 1) + liftVec kit.size.lift₁ pub.1 0 = scale p.c (modq x.s.1) := by
    have two (a b : Vec 5 Fq) : Moulin.reduce (embed a + embed b) = a + b := by
      simpa [add_comm] using response_adds Bool (fun x => if x then b else a) (by simp)
    simp only [Z, Attempt.respond, Fetched.attempt, first_0, first_1, l₀, l₁, Prod.fst_zero, zero_add]
    rw [add_add_add_comm, ← Cover.shares_cover_add, rs, Batch.cover_total, add_neg_cancel, Cover.cover_zero, add_zero, two, add_assoc (-_),
      ← scale_add, ← add_smul, weights Fq, one_smul, neg_add_cancel_comm]
  simp only [out2, add_zero, ← Field.of_add, Field.of_self]
  refine (can_go (x := .inl (.coordinate (request (keyOn x) msg))) (i := 0) (n := 4) (o := none) (nt := []) (acts := []) (by decide) A one
    (.inl ⟨rfl, rfl, rfl⟩) trivial (.ret _ _) (.pure _) (.ret _ _)).then fun _ c₅ ⟨_, w₅, A⟩ => ?_
  refine (can_go (o := none) (nt := [.signature (sig x.A x.s p)]) (acts := []) (by decide)
    (m' := (((sm s g x 0 old D dw).set 3 none).set 4 (Run.gathering (keyOn x) msg)).set 4 none) A one (.inr ⟨rfl, show 4 < 5 by decide⟩)
    (by exact trivial) (.ret _ _) (by simp only [update_self, two_zero, Machine.step, set_runs]; exact g₁ msg F _ _ _ _ hW eZ) (.ret _ _)).then ?_
  rintro _ c₆ ⟨-, -, A'⟩
  exact .pure A'.told
end Block.Active.Played
