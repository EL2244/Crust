import Block.Controls.Proof.Keygen
import Moulin.Correct.Main
/-! # The relay's batch and attempt, for all draws -/
noncomputable section
namespace Block.Controls
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Middle
open MoulinTracked.Signer (Kit Slot row noise lines18)
set_option linter.unusedSectionVars false
variable [kit : Kit] [NeZero kit.m]
open IdealSigner (Oracle)
open Witness (pub_zero)

/-- The coin of the block. -/
class Drew where (κ : kit.Pub)
variable [Drew] (cov chk : Bool) (g : Table) (i old : ℕ) (k : Key) (K : Auth) (γ : Fp) (β : Batch) (msg : Bytes) (m : Machine)
abbrev bat : Task := .batch old ⟨k, com i⟩ {i, i + 1} Drew.κ
/-- What party `i` gets from the resource. -/
def raw : Fetched := ⟨0, β.total row, 0, 0, fun a => (β.tries a).e, 0, 0⟩
def wOf (a : Slot) : Fin 768 → Fp := packed (g (.expandA k.1)) (nonce (β.tries a))
def dwOf (a : Slot) : Fin 768 → Fp := wOf g k β a - (β.tries a).mw
def loadOf : Auth := K - β.M + lie γ
abbrev yL : In := .loaded (loadOf K γ β) (dwOf g k β)
/-- The check value at loading. -/
def loadCheck : F := if chk then ∑ j, β.Δ j * keyError β.M (loadOf K γ β) j else 0
def pickOf : Option Pick := pickAt g k msg (phase ((g (.expandA k.1)).app (nonce (β.tries 0)).1 + (nonce (β.tries 0)).2))
def vOf (c : Poly) : Fp := vConst row c (loadOf K γ β).1 + ∑ j, vCoef row c (loadOf K γ β).1 j * (β.tries 0).test row β.M.1 j
/-- The check value of the attempt. -/
def tryCheck (c : Poly) : F :=
  ∑ r, (β.tries 0).Δ.1 r * (β.tries 0).errors row β.M.1 (loadOf K γ β).1 c (β.tries 0).mw (vOf K γ β c) r
def coverOf (c : Poly) : Vec 5 Fp := if cov then cover (tryCheck K γ β c) (β.tries 0).Δ.2.2 else 0
def m1 : Machine := fetched m 2 false (edit cov chk (raw β))
def bm (L : List In) : Machine := (m1 cov chk β m).set 2 (Run.batch 2 (bat i old k) old ⟨k, com i⟩ L)
def lm : Machine := { (m1 cov chk β m).set 2 none with
  loaded := update m.loaded 2 (some ⟨bat i old k, 2, old, ⟨k, com i⟩, loadOf K γ β, dwOf g k β⟩), spent := insert (2, 0) m.spent }
def om (c : Option Pick) (L : List In) : Machine := (lm cov chk g i old k K γ β m).set 3 (Run.online 2 0 msg c L)
abbrev spot (L : List In) : Place := ⟨2, bat i old k, some (0, msg), L⟩
variable {cov chk g i old k K γ β msg m}
omit [Drew] in
theorem got_2 : (m1 cov chk β m).got 2 false = edit cov chk (raw β) := by simp [m1, fetched_got]
theorem first_i : (bat i old k).first i = true := decide_eq_true fun j hj => by simp [Task.S] at hj; omega
omit [Drew] in
theorem lifted_eq (a) : (edit cov chk (raw β)).lifted true a = nonce (β.tries a) := by
  have : (edit cov chk (raw β)).nonce true a = modP (β.tries a).x - 0 := by
    simp only [Fetched.nonce, edit, raw, Pi.zero_apply, ite_self, Prod.fst_zero, add_zero]; rfl
  rw [Fetched.lifted, this]; rfl
omit [Drew] in
theorem unpack_w : unpack (wOf g k β 0) = phase ((g (.expandA k.1)).app (nonce (β.tries 0)).1 + (nonce (β.tries 0)).2) := by
  simpa [wOf, packed] using packing_adds Unit (fun _ => phase ((g (.expandA k.1)).app (nonce (β.tries 0)).1 + (nonce (β.tries 0)).2)) (by simp)
theorem bm_step (L y) : (bm cov chk i old k β m L).step i 2 (.inr y) =
    (bm cov chk i old k β m L).batch i 2 2 (bat i old k) old ⟨k, com i⟩ (y :: L) := by simp only [Machine.step, bm, set_runs]
theorem om_step (c L y) : (om cov chk g i old k K γ β msg m c L).step i 3 (.inr y) =
    (om cov chk g i old k K γ β msg m c L).online i 3 2 0 msg c (y :: L) := by simp only [Machine.step, om, set_runs]
theorem loaded_2 : (lm cov chk g i old k K γ β m).loaded 2 = some ⟨bat i old k, 2, old, ⟨k, com i⟩, loadOf K γ β, dwOf g k β⟩ := by simp [lm]
omit [Drew] in
theorem Holder.m1 {x D} (H : Holder m i old k x D) (h : old < 2) : Holder (m1 cov chk β m) i old k x D :=
  let ⟨n, e, e'⟩ := H.stored; ⟨n, e, by simpa [Controls.m1, fetched_got, h.ne] using e'⟩
section
variable (z : Prep × Pair) {σ : Type} {A : Acts σ} (B : σ) {x : Keying} {D : Auth}
theorem b₀ (H : Holder m i old k x D) (h : old < 2) : RunOn (edit cov chk) g i A ((m1 cov chk β m).batch i 2 2 (bat i old k) old ⟨k, com i⟩ []) z B =
    .pure (((none, []), bm cov chk i old k β m []), z, (A (.send (Place.at ⟨2, bat i old k, none, []⟩)
      (Field.load.of (x.M + D + D - β.M) + Field.dw.of (dwOf g k β))) B).2) := by
  refine (run_ora ..).trans (run_send _ ?_ _)
  simp only [got_2, first_i, lifted_eq]
  rw [show (bat i old k).weight Fp i = 2 from lagrange_two Fp, (H.m1 h).sh]; rfl
theorem b₁ : RunOn (edit cov chk) g i A ((bm cov chk i old k β m []).step i 2 (.inr (yL g k K γ β))) z B =
    RunOn (edit cov chk) g i A (bm cov chk i old k β m [yL g k K γ β]).quiet z
      (A (.commit (Place.at ⟨2, bat i old k, none, [yL g k K γ β]⟩) (loadCheck chk K γ β)) B).2 := by
  rw [bm_step, bm, bm, ← set_set _ 2 (Run.batch 2 (bat i old k) old ⟨k, com i⟩ []) (Run.batch 2 (bat i old k) old ⟨k, com i⟩ [yL g k K γ β])]
  refine run_commit _ ?_ _
  rw [show ((m1 cov chk β m).set 2 _).got = (m1 cov chk β m).got from rfl, got_2, loadCheck]
  cases chk
  · simp [edit, BatchShare.check, checks, Held.check, Claim.check]
  · exact Batch.check_total β row _
theorem b₂ (y) : (bm cov chk i old k β m [y]).step i 2 (.inr .committed) = (bm cov chk i old k β m [y]).given
    (act (.release (Place.at ⟨2, bat i old k, none, [y]⟩))) (bm cov chk i old k β m [.committed, y]).quiet := by
  rw [bm_step, bm, bm, ← set_set _ 2 (Run.batch 2 (bat i old k) old ⟨k, com i⟩ [y]) (Run.batch 2 (bat i old k) old ⟨k, com i⟩ [.committed, y])]; rfl
theorem b₃ {y} (p : (A (.passes (Place.at ⟨2, bat i old k, none, [yL g k K γ β]⟩)) B).1) :
    RunOn (edit cov chk) g i A ((bm cov chk i old k β m [y, yL g k K γ β]).step i 2 (.inr .go)) z B =
    .pure (((none, []), { lm cov chk g i old k K γ β m with spent := m.spent }), z, (A (.passes (Place.at ⟨2, bat i old k, none, [yL g k K γ β]⟩)) B).2) := by
  rw [bm_step]; exact (run_passes p).trans (by rw [bm, set_set]; rfl)
theorem o₀ (I : Idle m old) : RunOn (edit cov chk) g i A (({ lm cov chk g i old k K γ β m with spent := m.spent } : Machine).step i 3
      (.inl (.sign (request i k msg)))) z B = .pure (((none, [.release []]), om cov chk g i old k K γ β msg m none []), z,
      (A (.send (spot i old k msg [yL g k K γ β]).at (Field.W.of (wOf g k β 0))) (A (.follow 2) B).2).2) := by
  have : ({ lm cov chk g i old k K γ β m with spent := m.spent } : Machine).step i 3 (.inl (.sign (request i k msg))) =
      (lm cov chk g i old k K γ β m).online i 3 2 0 msg none [] := if_pos ⟨⟨_, loaded_2 (cov := cov) (chk := chk) (m := m), rfl, rfl⟩, by simp [I.spent]⟩
  rw [this, Machine.online, loaded_2]
  refine (run_ora ..).trans ((run_act ..).trans (run_send _ ?_ _))
  rw [show (lm cov chk g i old k K γ β m).got = (m1 cov chk β m).got from rfl, got_2, first_i]
  exact congrArg _ (add_sub_cancel ..)
theorem o₁ : RunOn (edit cov chk) g i A ((om cov chk g i old k K γ β msg m none []).step i 3 (.inr (.W (wOf g k β 0)))) z B =
    (pickOf g k β msg).elim (.pure (((none, []), (lm cov chk g i old k K γ β m).set 3 none), z, B)) fun p =>
      .pure (((none, []), om cov chk g i old k K γ β msg m p [.W (wOf g k β 0)]), z,
        (A (.send (spot i old k msg [.W (wOf g k β 0), yL g k K γ β]).at (Field.v.of (vOf K γ β p.c))) B).2) := by
  rw [om_step, Machine.online, show (om cov chk g i old k K γ β msg m none []).loaded 2 = _ from loaded_2 (cov := cov) (chk := chk) (m := m)]
  refine (run_ora ..).trans ((law_then (law_digest (fun _ _ => rfl) ..) _).trans ?_)
  simp only [Attempt.openV, LawfulMonad.bind_assoc, pure_bind]
  refine (law_then (law_pick (fun _ _ => rfl) ..) _).trans ?_
  rw [show ∀ (f : Fetched) a c d, (f.attempt a c d).pub = pubDigits c (f.pub d) from fun _ _ _ _ => rfl,
    show (om cov chk g i old k K γ β msg m none []).got = (m1 cov chk β m).got from rfl, got_2,
    show (edit cov chk (raw β)).pub 0 = 0 from rfl, pub_zero, add_zero, unpack_w,
    show Hop.eval g (pick _ _ _ _) = pickOf g k β msg by simp only [pickOf, pickAt, Core.pickOn, Hop.eval_bind, Hop.eval_call]]
  cases pickOf g k β msg
  · rw [om]; exact congrArg (fun m => PMF.pure (((none, []), m), z, B)) (set_set ..)
  · refine (run_send _ ?_ _).trans (by rw [om, set_set]; rfl)
    rw [first_i]; exact congrArg _ (add_comm ..)
theorem o₂ (p) : RunOn (edit cov chk) g i A ((om cov chk g i old k K γ β msg m (some p) [.W (wOf g k β 0)]).step i 3 (.inr (.v (vOf K γ β p.c)))) z B =
    .pure (((none, []), om cov chk g i old k K γ β msg m p [.v (vOf K γ β p.c), .W (wOf g k β 0)]), z,
      (A (.send (spot i old k msg [.v (vOf K γ β p.c), .W (wOf g k β 0), yL g k K γ β]).at
        (Field.masked.of (tryCheck K γ β p.c - (β.tries 0).Δ.2.1))) B).2) := by
  rw [om_step, Machine.online, show (om cov chk g i old k K γ β msg m _ _).loaded 2 = _ from loaded_2 (cov := cov) (chk := chk) (m := m)]
  refine (run_ora ..).trans ((run_send _ ?_ _).trans (by beta_reduce; rw [om, set_set]; rfl))
  rw [show (om cov chk g i old k K γ β msg m _ _).got = (m1 cov chk β m).got from rfl, got_2]
  refine congrArg _ ((Batch.masked_total β row 0 _ _ (wOf g k β 0 - dwOf g k β 0) _).trans ?_)
  rw [dwOf, sub_sub_cancel]; rfl
theorem o₃ (H : Holder m i old k x D) (h : old < 2) (p v) : let σ' := tryCheck K γ β p.c - (β.tries 0).Δ.2.1
    RunOn (edit cov chk) g i A ((om cov chk g i old k K γ β msg m (some p) [.v v, .W (wOf g k β 0)]).step i 3 (.inr (.sum σ'))) z B =
    .pure (((none, []), (lm cov chk g i old k K γ β m).set 3 none), z,
      (A (.send (spot i old k msg [.sum σ', .v v, .W (wOf g k β 0), yL g k K γ β]).at (Field.z.of (embed ((nonce (β.tries 0)).1 +
        scale p.c (modq x.wide.1 + modq (dqOf D (conv x).1) + modq (dqOf D (conv x).1))) + coverOf cov K γ β p.c))) B).2) := by
  intro σ'
  rw [om_step, Machine.online, show (om cov chk g i old k K γ β msg m _ _).loaded 2 = _ from loaded_2 (cov := cov) (chk := chk) (m := m)]
  refine (run_ora ..).trans ((run_send _ ?_ _).trans (by rw [om, set_set]; rfl))
  have cv : (((edit cov chk (raw β)).batch.2.2 0).1).cover σ' = coverOf cov K γ β p.c := by
    unfold coverOf; cases cov
    · funext n; simp [edit, Shares.cover, spread]
    · exact (Batch.cover_total β row 0 σ').trans (by rw [add_sub_cancel]; rfl)
  rw [show (om cov chk g i old k K γ β msg m _ _).got = (m1 cov chk β m).got from rfl,
    show (om cov chk g i old k K γ β msg m _ _).sq = (m1 cov chk β m).sq from rfl, got_2]
  simp only [Attempt.respond, Fetched.attempt, first_i, lifted_eq, cv]
  rw [show (bat i old k).weight Fq i = 2 from lagrange_two Fq, (H.m1 h).sq, show (edit cov chk (raw β)).pads.2 = 0 from rfl, add_zero]
end
variable {c : Cfg (edit cov chk)} {cmds : List (ℕ × ℕ × Command τ)} {notes : List (ℕ × ℕ × Note τ)} {w : Machine} {z : Prep × Pair}
  {B : Board rounds} {s : Pair} {x : Keying} {D : Auth}
/-- The resource after the coin, before the block. -/
structure Ready (s : Pair) (r : ℕ) (z : Prep × Pair) : Prop where
  (key : z.2 = s) (count : z.1.count = (1, r, 0)) (named : z.1.named 2 = none) (drawn : z.1.drawn 2 = none)
  (fetched : ∀ i n, (i, 2, n) ∉ z.1.fetched) (coin : z.1.coins.lookup 2 = some Drew.κ)
theorem Ready.name (G : Good i) (h : old < 2) (R : Ready s old z) : z.1.name caps bad 2 (bat i old k) named0 =
    { z.1 with named := update z.1.named 2 (bat i old k, named0), count := (1, old, 1) } := by
  rw [Prep.name]; simp only [R.count]
  exact if_pos ⟨R.named, ⟨G.fit, Subset.rfl, G.fit.2.1⟩, ⟨le_rfl, Nat.le_of_lt_succ h, le_rfl⟩, R.coin⟩
theorem owns₂ (G : Good i) (a L) : Owns i ⟨2, bat i old k, a, L⟩ := ⟨G, rfl, empty_subset _⟩
abbrev cmd₂ (i old : ℕ) : Command τ := .other (.batch 2 old {i, i + 1} Drew.κ)
omit [Drew] in
attribute [local irreducible] pick in
theorem yields_pick : Yields g (OptionT.mk ((Core.pickOn call k msg (unpack (wOf g k β 0))).via fun z =>
    call (Move.oracle (S := upon caps (edited caps (edit cov chk))) z)) : Relay _ _) c (pickOf g k β msg) (· = c) := by
  rw [unpack_w]
  exact yields_plain fun _ _ _ => noDraw_pickOf (V := Oracle.Answer) (hash := (call <| Oracle.hash ·)) (fun _ _ => trivial) _ _ _
variable (cov g i k K γ β x D) in
/-- The sum of the responses. -/
def sumOf (c : Poly) : Vec 5 Fp := embed ((nonce (β.tries 0)).1 + scale c (modq x.wide.1 + modq (dqOf D (conv x).1) + modq (dqOf D (conv x).1))) +
  coverOf cov K γ β c + embed (scale c (-modq (dqOf D (conv x).1)))
variable (i old k β s) in
/-- The resource after the batch. -/
def After (z : Prep × Pair) : Prop := z.2 = s ∧ z.1.named 2 = some (bat i old k, named0) ∧ ∃ f, z.1.drawn 2 = some f ∧ f i = raw β
theorem start₂ {σ : Type} {A : Acts σ} (B : σ) {b} (G : Good i) (h : old < 2) (R : Ready s old (b, s)) (H : Holder m i old k x D) :
    Mixes (RunOn (edit cov chk) g i A (m.step i 2 (.inl (cmd₂ i old))) (b.name caps bad 2 (bat i old k) named0, s) B) (Batch.law Drew.κ)
      fun β r => ∃ z', After i old k β s z' ∧ r = (((none, []), bm cov chk i old k β m []), z', (A (.send (Place.at ⟨2, bat i old k, none, []⟩)
        (Field.load.of (x.M + D + D - β.M) + Field.dw.of (dwOf g k β))) B).2) := by
  have nm : b.name caps bad 2 (bat i old k) named0 = _ := R.name G h
  obtain ⟨n, e, -⟩ := H.stored
  have d (β : Batch) (u) : deliver bad (bat i old k) named0 ⟨0, β.total row, 0, fun a => (β.tries a).e⟩ u i = raw β := by
    rw [deliver_lead G rfl]; simp only [deliver, Task.receivers, Option.elim]; split_ifs <;> rfl
  simp only [Machine.step, Machine.start, e, Option.elim]
  refine mixes_fetch ?_ (nm ▸ R.drawn) rfl (fun β _ u => ⟨rfl, ?_, _, give_drawn .., d β u⟩) fun β _ u z => ?_
  · rw [nm]; simpa [Prep.may, Task.S, G.hon] using R.fetched i false
  · rw [nm]; simp [Prep.give]
  · rw [d]; exact b₀ _ _ H h
theorem mix_signOn (A : At c cmds notes i m w (z, B)) (F : Fresh B 32) (h : old < 2) (R : Ready s old z) (I : Idle m old)
    (H : Holder m i old k x D) (hK : x.M + D = K) (new : ∀ n t, old < n → n < 5 → (i, n, t) ∉ cmds) :
    Mix g (Batch.law Drew.κ) (signOn Drew.κ i old k D (dqOf D (conv x).1) msg γ) c fun β o c' =>
      (∀ p, loadCheck chk K γ β = 0 → pickOf g k β msg = some p → o = some (wOf g k β 0, p.c, sumOf cov K γ β x D p.c) ∧
        ∃ m' z B, After i old k β s z ∧ m'.loaded 2 = some ⟨bat i old k, 2, old, ⟨k, com i⟩, loadOf K γ β, dwOf g k β⟩ ∧ At c' ((i, 3, .sign (request i k msg)) :: (i, 2, cmd₂ i old) :: cmds) ((i, 3, .release []) :: notes) i m' w (z, B)) ∧
      (loadCheck chk K γ β ≠ 0 ∨ pickOf g k β msg = none → o = none ∧ ∃ cmds notes m z, At c' cmds notes i m w z) := by
  have G := A.good
  obtain ⟨b, s'⟩ := z
  obtain rfl : s' = s := R.key
  refine (yields_name A 2 _).mix fun _ A => Mix.must ((mix_round (n := 2) (x := .inl (cmd₂ i old))
    (p := ⟨2, bat i old k, none, []⟩) A (.inl (fun t => new 2 t h (by decide)) nofun) (owns₂ G _ _) F rfl (start₂ _ G h R H)).mono ?_)
  rintro β - _ _ ⟨rfl, B, z, F, R, A⟩
  have e₁ : (Field.load.of (x.M + D + D - β.M) + Field.dw.of (dwOf g k β)) .load - D + lie γ = loadOf K γ β := by
    rw [Pi.add_apply, Field.of_self, show Field.dw.of (dwOf g k β) .load = 0 from Pi.single_eq_of_ne (by decide) _, loadOf, ← hK]; abel
  have e₂ : (Field.load.of (x.M + D + D - β.M) + Field.dw.of (dwOf g k β)) .dw = dwOf g k β := by
    rw [Pi.add_apply, Field.of_self, show Field.load.of _ .dw = 0 from Pi.single_eq_of_ne (by decide) _, zero_add]
  simp only [Option.elim_some, e₁, e₂]
  refine (yields_vow A (owns₂ G _ _) F rfl rfl (b₁ ..) (b₂ _)).bind ?_
  rintro _ ⟨B, l, p, F, A⟩
  have may : May ((i, 2, cmd₂ i old) :: cmds) i 3 (.inl (.sign (request i k msg))) :=
    .inl (fun t => by simpa using new 3 t (by omega) (by decide)) fun _ _ _ _ _ e => by cases e; rfl
  by_cases ok : loadCheck chk K γ β = 0
  swap
  · refine (yields_go (o := none) (l := []) A .inr ((congrArg (Run0 _ g i · z B) (bm_step ..)).trans (run_unseen (mt p.1 ok)))).bind fun _ A => ?_
    refine (yields_silent (p := spot i old k msg [yL g k K γ β]) (m' := bm cov chk i old k β m [.committed, yL g k K γ β]) A may (owns₂ G _ _) F (show 34 ≤ 41 by decide) ?_).stop
      fun _ A => ⟨fun _ e => absurd e ok, fun _ => ⟨rfl, _, _, _, _, A⟩⟩
    exact congrArg (Run0 _ g i · z B) (if_neg fun e => by simp [bm, m1, Machine.set, fetched, I.loaded] at e)
  refine (yields_go (o := none) (l := []) (m' := { lm cov chk g i old k K γ β m with spent := m.spent }) (z' := z) (B' := seen B _) A .inr
    ((seen_of ⟨l, p.2 ok⟩).2 ▸ b₃ z B (seen_of ⟨l, p.2 ok⟩).1)).bind fun _ A => ?_
  refine (yields_round A may (owns₂ G _ _) (j := 41) (B₀ := (Board.act bad i (.follow 2) (seen B (Place.at ⟨2, bat i old k, none, [yL g k K γ β]⟩))).2)
    (F.mono (show 34 ≤ 41 by decide)) rfl (o₀ _ _ I)).bind ?_
  rintro _ ⟨B, F, A⟩
  simp only [Field.of_self]
  have o₁ := o₁ (cov := cov) (chk := chk) (g := g) (i := i) (old := old) (k := k) (K := K) (γ := γ) (β := β) (msg := msg) (m := m) (A := onBoard i) z B
  cases hp : pickOf g k β msg with
  | none =>
    rw [hp] at o₁
    exact (yields_silent (p := spot i old k msg [.W (wOf g k β 0), yL g k K γ β]) A .inr (owns₂ G _ _) F le_rfl o₁).stop
      fun _ A => ⟨nofun, fun _ => ⟨rfl, _, _, _, _, A⟩⟩
  | some p =>
    rw [hp] at o₁
    refine (yields_round A .inr (owns₂ G _ _) F rfl o₁).bind ?_
    rintro _ ⟨B, F, A⟩
    simp only [Field.of_self]
    refine (yields_round A .inr (owns₂ G _ _) F rfl (o₂ ..)).bind ?_
    rintro _ ⟨B, F, A⟩
    simp only [Field.of_self]
    refine (yields_round A .inr (owns₂ G _ _) F rfl (o₃ _ _ H h ..)).bind ?_
    rintro _ ⟨B, F, A⟩
    simp only [Field.of_self]
    refine Yields.bind (a := p) (hp ▸ yields_pick) ?_
    rintro _ rfl
    exact Must.pure ⟨fun p' _ e => by cases e; exact ⟨rfl, (lm cov chk g i old k K γ β m).set 3 none, _, _, R, loaded_2 (cov := cov) (chk := chk) (m := m), A⟩, fun e => e.elim (absurd ok) nofun⟩
omit [Drew]
abbrev cmd₅ (old : ℕ) : Command τ := .other (.coin 2 old)
theorem law_coin {b} (A : At c cmds notes i m w ((b, s), B)) : law g (move (.ideal none (.inl (.coin 2)))) c =
    if b.Tosses caps 2 then (unif kit.Pub).map fun κ => (some (some (some κ)), { c with shared := ((b.toss 2 κ, s), B) })
    else .pure (some (some (b.coins.lookup 2)), { c with shared := ((b, s), B) }) := by
  rw [law_ideal, A.shared]
  split_ifs with h
  · have : fixed g ((upon caps (edited caps (edit cov chk))).ideal c.log.Corrupt none (.inl (.coin 2)) ((b, s), B)) =
        (unif kit.Pub).map fun κ => (some κ, (b.toss 2 κ, s), B) := by
      refine (fixed_map ..).trans ?_
      simp only [edited, Prep.answer, if_pos h, fixed_map, PMF.map_comp]; exact congrArg (PMF.map _) (PMF.bind_pure _)
    rw [this, PMF.map_comp]; rfl
  · have : fixed g ((upon caps (edited caps (edit cov chk))).ideal c.log.Corrupt none (.inl (.coin 2)) ((b, s), B)) =
        .pure (b.coins.lookup 2, (b, s), B) := by
      refine (fixed_map ..).trans ?_
      simp only [edited, Prep.answer, if_neg h]; exact PMF.pure_map ..
    rw [this, PMF.pure_map]
/-- A party with no share does not join, and no coin is drawn. -/
theorem must_unheld {D dq} (A : At c cmds notes i m w (z, B)) (R : Before s old z) (no : m.stored old = none) (new : ∀ t, (i, 5, t) ∉ cmds) :
    Yields g (sign i old k D dq msg γ) c none fun c' => ∃ cmds z, At c' cmds notes i m w z := by
  obtain ⟨b, s'⟩ := z
  refine Yields.stop (Q := fun c' => ∃ cmds z, At c' cmds notes i m w z) ?_ fun _ A => ⟨rfl, A⟩
  refine (yields_go (m' := m) (o := none) (l := []) (x := .inl (cmd₅ old)) A (.inl new nofun)
    (by simp only [Machine.step, Machine.start, no, Option.isSome_none, Bool.false_eq_true, if_false]; rfl)).bind fun _ A => ?_
  refine Yields.bind (a := some none) (Q := fun c' => ∃ cmds z, At c' cmds notes i m w z) (fun _ j => ?_) fun _ A =>
    (yields_mk _).mono fun _ e => e ▸ A
  have nt : ¬ b.Tosses caps 2 := fun t => by have := t.1; rw [show b.joined = ∅ from R.joined] at this; exact this
  rw [law_coin A, if_neg nt, show b.coins = [] from R.coins] at j
  obtain rfl := (PMF.mem_support_pure_iff ..).1 j
  exact ⟨rfl, _, _, A.shared' _⟩
theorem mix_toss (A : At c cmds notes i m w (z, B)) (h : old < 2) (R : Before s old z) (H : Holder m i old k x D) (new : ∀ t, (i, 5, t) ∉ cmds) :
    Mix g (unif kit.Pub) (toss i old) c fun κ o c' => o = some κ ∧
      ∃ z', @Ready _ ⟨κ⟩ s old z' ∧ At c' ((i, 5, cmd₅ old) :: cmds) ((i, 5, .token ()) :: notes) i m w (z', B) := by
  obtain ⟨b, s'⟩ := z
  obtain rfl : s' = s := R.key
  obtain ⟨n, e, -⟩ := H.stored
  refine (yields_go (m' := m) (o := none) (l := [.token ()]) (z' := (b.join 2, s')) (B' := B) (x := .inl (cmd₅ old)) A (.inl new nofun)
    (by simp only [Machine.step, Machine.start, e, Option.isSome_some, if_true]; exact run_enter A.good.hon _)).mix fun c A => ?_
  have t : (b.join 2).Tosses caps 2 := ⟨Set.mem_insert .., by rw [show (b.join 2).coins = [] from R.coins]; rfl,
    by rw [show (b.join 2).coins = [] from R.coins]; exact one_pos⟩
  refine Mix.must ?_
  rw [Mix, law_coin A, if_pos t]
  refine (Mixes.map _).mono ?_
  rintro κ - _ rfl
  refine (yields_mk _).mono ?_
  rintro _ rfl
  exact ⟨((b.join 2).toss 2 κ, s'), @Ready.mk _ ⟨κ⟩ _ _ _ rfl R.count (R.named 2 h) (R.drawn 2 h) (fun i n => R.fetched i 2 n h)
    (by simp only [Prep.toss, show (b.join 2).coins = [] from R.coins]; rfl), A.shared' _⟩
/-- The coin and the block on it. -/
def blocks : PMF (kit.Pub × Batch) := (unif kit.Pub).bind fun κ => (Batch.law κ).map (κ, ·)
theorem mix_sign (A : At c cmds notes i m w (z, B)) (F : Fresh B 32) (h : old < 2) (R : Before s old z) (I : Idle m old)
    (H : Holder m i old k x D) (hK : x.M + D = K) (new : ∀ n t, old < n → (i, n, t) ∉ cmds) :
    Mix g blocks (sign i old k D (dqOf D (conv x).1) msg γ) c fun ω o c' => let β := ω.2; letI : Drew := ⟨ω.1⟩
      (∀ p, loadCheck chk K γ β = 0 → pickOf g k β msg = some p → o = some (wOf g k β 0, p.c, sumOf cov K γ β x D p.c) ∧
        ∃ m' z B, After i old k β s z ∧ m'.loaded 2 = some ⟨bat i old k, 2, old, ⟨k, com i⟩, loadOf K γ β, dwOf g k β⟩ ∧
          At c' ((i, 3, .sign (request i k msg)) :: (i, 2, cmd₂ i old) :: (i, 5, cmd₅ old) :: cmds)
            ((i, 3, .release []) :: (i, 5, .token ()) :: notes) i m' w (z, B)) ∧
      (loadCheck chk K γ β ≠ 0 ∨ pickOf g k β msg = none → o = none ∧ ∃ cmds notes m z, At c' cmds notes i m w z) :=
  Mix.bind ((mix_toss A h R H fun t => new 5 t (by omega)).mono fun κ _ _ _ ⟨e, _, R, A⟩ => ⟨κ, e,
    @mix_signOn _ _ ⟨κ⟩ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A F h R I H hK fun n t a b => by
      simpa [b.ne] using new n t a⟩)
end Block.Controls
