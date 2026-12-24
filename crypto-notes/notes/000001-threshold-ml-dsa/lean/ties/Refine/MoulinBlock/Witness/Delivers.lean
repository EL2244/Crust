import Refine.MoulinBlock.Witness.Moves
/-! # The game on the code reaches a signature -/
noncomputable section
namespace Refine.MoulinBlock.Forced
open Common Common.Threshold Common.Channels _root_.Moulin Finset Classical Function Refine.Feed
open Aeneas.Std (Usize)
open Refine.MoulinUnaided (Setup KeyingFits Sized wideValues)
open _root_.Block _root_.Block.Middle
open _root_.Block.Witness hiding Can Can.bind Can.pure Can.mono Can.map can_reply can_go can_look can_name can_oracle can_round can_vow can_plain can_keygen delivers Delivers
open MoulinTracked.Signer (Slot row)
open IdealSigner (Oracle)
variable [g : Grade]
variable {σ : Setup} {cmd : ℕ → Command τ} {c : Config (Game σ)} {κ : ℕ → Option Kept} {E : List (Event (Game σ))}

variable (σ) in
/-- An adversary of the model's game, played against the code. -/
def net {α : Type} (A : Adversary (scheme caps) α) : Adversary (Game σ) α := fun v => (A (v.1, fun i => (v.2 i).map Prod.fst)).via (undo σ)
theorem relay_net {α : Type} (A : Adversary (scheme caps) α) : (onCode σ caps).relay (net σ A) = A := funext fun v => by
  have both (i) (s : Option Machine) : (s.map ((onCode σ caps).first i)).map Prod.fst = s := by cases s <;> rfl
  show Prog.via _ (Prog.via _ (A (v.1, fun i => ((v.2 i).map ((onCode σ caps).first i)).map Prod.fst))) = _
  simp only [both]
  induction A v with
  | ret => rfl
  | draw d k ih => exact congrArg _ (funext ih)
  | ask x k ih =>
    cases x with
    | corrupt i => exact congrArg (Prog.ask _) (funext fun r => (ih _).trans (congrArg k (both i r)))
    | _ => exact congrArg (Prog.ask _) (funext ih)

/-! ## Key generation -/
theorem fits_gen : KeyingFits (keyed got0) := by
  refine ⟨size_le_iff_abs.2 fun i => ?_, fun r k => ?_, fun r k => ⟨_, rfl⟩, fun k => ?_, fun r k => ⟨_, rfl⟩⟩
  · refine Fin.addCases (m := 5 * 256) (n := 21) (fun j => ?_) (fun j => ?_) i
    · rw [wideValues, Fin.append_left]; exact (abs_zero (α := ℤ)).le.trans (by norm_num)
    · rw [wideValues, Fin.append_right]; exact (abs_zero (α := ℤ)).le.trans (by norm_num)
  · cases k <;> exact ⟨_, rfl⟩
  · fin_cases k <;> exact ⟨_, rfl⟩
theorem sized (c) (e : gen = .keygen c) : Sized (committee c) := by
  cases e; exact ⟨show 2 ≤ #({0, 1} : Finset ℕ) by decide, show #({0, 1} : Finset ℕ) ≤ 128 by decide⟩
theorem keying_step (L y) : Played.step σ 0 0 (km L) κ (.inr y) = Played.keeping κ ((km L).step 0 0 (.inr y)) := by
  rw [km_step, ← Played.keying_eq σ 0 0 (km L) 0 gen _ (.inr ⟨km_got L ▸ fits_gen, sized⟩)]
  simp only [Played.step, km, set_runs]
theorem can_keygen (one : One cmd) (h₀ : cmd 0 = .keygen com (.keygen 0)) (A : On cmd c 0 [] .init .empty (.init _) κ E) :
    Can keygen c fun r c' => r = (key0, 0) ∧ ∃ B, Fresh B 16 ∧ On cmd c' 1 [(0, .key key0)] held prep0 B κ E := by
  have z : (0 : Val) .load = 0 ∧ (0 : Val) .conv = 0 ∧ (0 : Val) .seed = 0 := ⟨rfl, rfl, rfl⟩
  refine .bind ((can_name A 0 gen).mono fun _ _ A => .bind ((can_round (B₀ := .init _) (v := 0) (pair0 _)
    (fun _ _ => ⟨rfl, rfl, rfl, fun _ => id⟩) rfl (can_keep (o := none) (l := []) (m' := km []) (b' := prep0) one A
      (.inr ⟨h₀ ▸ rfl, rfl, rfl⟩) rfl ?_)).mono ?_))
  · refine mem_fetch ?_ (name0 ▸ rfl) (mem_map keying0 zero_keying rfl) ?_
    · rw [name0]; simp [Prep.may, Prep.empty, bad, Task.S, com]
    · rw [deliver0]
      have e := Played.keying_eq σ 0 0 (fetched .init 0 false got0) 0 gen [] (.inr ⟨by simpa [fetched_got] using fits_gen, sized⟩)
      exact mem_of_eq ((congrArg (Run0 table · _ _) e).trans (k₀ ..))
  rintro _ _ ⟨rfl, B, -, F, A⟩
  simp only [z, Prod.fst_zero, Prod.snd_zero]
  refine .bind ((can_round (pair0 _) F rfl (can_keep one A (.inl ⟨rfl, rfl⟩) (keying_step ..) (mem_of_eq (k₁ ..)))).mono ?_)
  rintro _ _ ⟨rfl, B, -, F, A⟩
  simp only [z, ungroup_zero]
  refine .bind ((can_vow one A (pair0 _) F rfl rfl (keying_step ..) (keying_step ..) (k₂ ..) (k₃ _)).mono ?_)
  rintro _ _ ⟨B, p, F, A⟩
  refine .bind ((can_round (pair0 _) (F.mono (j' := 4) (Nat.le_of_ble_eq_true rfl)) rfl
    (can_keep one A (.inl ⟨rfl, rfl⟩) (keying_step ..) (mem_of_eq (k₄ _ _ p)))).mono ?_)
  rintro _ _ ⟨rfl, B, -, F, A⟩
  simp only [Field.of_self, ungroup_zero, leftInverse_invFun slotsAt_injective 0]
  refine .bind ((can_vow one A (pair0 _) F rfl rfl (keying_step ..) (keying_step ..) (k₅ ..) (k₃ _)).mono ?_)
  rintro _ _ ⟨B, p, F, A⟩
  exact .bind ((can_keep one A (.inl ⟨rfl, rfl⟩) (keying_step ..) (mem_of_eq (k₆ _ _ p))).mono fun _ _ ⟨_, A⟩ =>
    .pure ⟨by rw [dq_zero]; rfl, _, F.mono (Nat.le_of_ble_eq_true rfl), A⟩)

/-! ## A block and an attempt -/
theorem fits_block : Fits got1 := fun _ => ⟨Finset.sup_le fun _ _ => Nat.zero_le _, Finset.sup_le fun _ _ => Nat.zero_le _⟩
theorem feeds : Played.Feeds (.fixed table) := fun h => near_fed_fixed table _ h
variable [Path] {msg : Bytes} (short : msg.length ≤ Usize.max)
theorem batch_step (L y) : Played.step σ 0 2 (bm L) κ (.inr y) = Played.keeping κ ((bm L).step 0 2 (.inr y)) := by
  rw [bm_step, ← Played.batch_eq σ 0 2 (bm L) 1 _ 0 _ _ (.inr (show Fits (m1.got 1 false) from got_1 ▸ fits_block))]
  simp only [Played.step, bm, set_runs]
/-- The code holds the state of round 2. -/
def Held (κ : ℕ → Option Kept) : Prop := ∃ y ∈ κ 3, lm.got 1 false = y.1 ∧ lm.loaded 1 = some y.2.1
theorem later_eq {p L} (y) : Played.step σ 0 3 (om msg p L) κ (.inr y) = Played.later σ 0 3 (om msg p L) κ 1 a₀ msg p (y :: L) := by
  simp only [Played.step, om, set_runs]
theorem online_eq {p L} (kept : p.isSome → Held κ) (y) :
    Played.step σ 0 3 (om msg p L) κ (.inr y) = Played.online σ 0 3 (om msg p L) κ 1 a₀ msg p (y :: L) :=
  (later_eq y).trans (if_neg fun h => h.2 (kept h.1))
include short
theorem fitting (p L) : Fits ((om msg p L).got 1 false) ∧ msg.length ≤ Usize.max :=
  ⟨show Fits (m1.got 1 false) from got_1 ▸ fits_block, short⟩
theorem online_mem {p L y t m' z B v'} (link : ∀ n, Played.Holds 0 ((om msg p L).runs n) (κ n)) (kept : p.isSome → Held κ)
    (h : Run0 table ((om msg p L).step 0 3 (.inr y)) z B = .pure ((t, m'), v')) :
    ∃ κ', ((t, m', κ'), v') ∈ (Run0 table (Played.step σ 0 3 (om msg p L) κ (.inr y)) z B).support ∧
      ∀ n, Played.Holds 0 (m'.runs n) (κ' n) := by
  rw [om_step] at h
  rw [later_eq]
  exact near_mem (Played.near_later σ feeds link y (set_runs ..) (.inr ⟨fitting short p L, kept⟩)) (mem_of_eq h)
/-- Round 2 keeps its state or ends the run. -/
theorem keeps_second (W) : Played.Always (fun y => Held y.2.2 ∨ y.2.1.runs 3 = none)
    (Played.step σ 0 3 (om msg none []) κ (.inr (.W W))) := by
  rw [online_eq (by simp), Played.online, show (om msg none []).loaded 1 = _ from loaded_1]
  dsimp only [Option.elim]
  rw [if_neg (not_or.2 ⟨not_not.2 (fitting short _ _).1, not_lt.2 short⟩)]
  intro A
  refine Played.Always.any (fun r => ?_) (Prog.via _ _)
  rcases r with _ | ⟨s, v⟩
  · exact .inr (set_runs ..)
  · exact fun _ => .inl ⟨(_, _, s), update_self 3 _ κ, rfl, loaded_1⟩
theorem keeps_later (p y L) (two : (∃ v W, y = .v v ∧ L = [.W W]) ∨ ∃ s v W, y = .sum s ∧ L = [.v v, .W W]) (kept : Held κ) :
    Played.Always (fun r => r.2.2 = κ) (Played.step σ 0 3 (om msg (some p) L) κ (.inr y)) := by
  rw [online_eq fun _ => kept, Played.online, show (om msg _ _).loaded 1 = _ from loaded_1]
  dsimp only [Option.elim]
  rw [if_neg (not_or.2 ⟨not_not.2 (fitting short _ _).1, not_lt.2 short⟩)]
  obtain ⟨u, hu, -⟩ := kept
  intro A
  dsimp only [Prog.bind]
  rw [show κ 3 = some u from hu]
  rcases two with ⟨_, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ <;> exact fun _ => rfl
omit [Path] in
theorem keeps_last (m' : Machine) (k W Z) : Played.Always (fun y => y.2.2 = κ) (Played.gather σ 4 m' κ k msg 0 W Z) := by
  rw [Played.gather, if_neg (not_lt.2 short)]
  exact fun _ => Played.Always.any (fun r => by cases r <;> rfl) (Prog.via _ _)
attribute [local irreducible] pick in
theorem can_sign (zero : Vanishes Path.k) {B : Board rounds} (F : Fresh B 16)
    (A : On (Block.Witness.cmd msg) c 1 [(0, .key key0)] held prep0 B (fun _ => none) E) :
    Can (sign a₀ key0 0 msg) c fun _ c' =>
      (∃ k, Told (Block.Witness.cmd msg) (back c').log 5 [(4, .signature (sig0 k)), (3, .release []), (1, .token ()), (0, .key key0)]) ∧
      Ran c' ∧ Built c'.log id (fun i => (c'.state i).1) (shown c'.shared.2 c'.log.Corrupt msg) 0 ⟨hold0, 0, 4⟩ (req msg) := by
  have z : (0 : Val) .load = 0 ∧ (0 : Val) .dw = 0 ∧ (0 : Val) .W = 0 ∧ (0 : Val) .masked = 0 ∧ (0 : Val) .z = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine .bind ((can_keep (r := held.step 0 1 (.inl (.other (.coin 1 0)))) (one msg) A (.inr ⟨rfl, rfl, rfl⟩) rfl (mem_join (by rw [stored_0]; rfl))).mono fun _ _ ⟨_, A⟩ => ?_)
  refine .bind ((can_coin A tosses Path.k).mono ?_)
  rintro _ _ ⟨rfl, A⟩
  refine .bind ((can_name A 1 bat).mono fun _ _ A => .bind ((can_round (v := 0) (pair1 _ _) F rfl
    (can_keep (o := none) (l := []) (m' := bm []) (b' := prep1) (one msg) A (.inr ⟨rfl, rfl, rfl⟩) rfl ?_)).mono ?_))
  · simp only [stored_0, Option.elim]
    refine mem_fetch ?_ ?_ (mem_map batch0 (zero_batch zero) rfl) ?_
    · erw [name1]; rw [prepT, prep0, name0]; simp [Prep.may, Prep.toss, Prep.join, Prep.give, Prep.empty, bad, Task.S]
    · erw [name1]; rw [prepT, prep0, name0]; simp [Prep.toss, Prep.join, Prep.give, Prep.empty]
    · rw [deliver1]
      have e := Played.batch_eq σ 0 2 m1 1 bat 0 hold0 [] (.inr (got_1 ▸ fits_block))
      exact mem_of_eq ((congrArg (Run0 table · _ _) e).trans (b₀ ..))
  rintro _ _ ⟨rfl, B, -, F, A⟩
  simp only [z]
  refine .bind ((can_vow (one msg) A (pair1 _ _) F rfl rfl (batch_step ..) (batch_step ..) (b₁ ..) b₂).mono ?_)
  rintro _ _ ⟨B, p, F, A⟩
  refine .bind ((can_keep (one msg) A (.inl ⟨rfl, rfl⟩) (batch_step ..) (mem_of_eq (b₃ _ _ p))).mono fun _ _ ⟨_, A⟩ => ?_)
  have cond : (∃ b ∈ lm.loaded 1, b.hold = hold0 ∧ b.task.S = {0, 1}) ∧ (1, a₀) ∉ m1.spent := ⟨⟨_, loaded_1, rfl, rfl⟩, id⟩
  have start : Played.step σ 0 3 { lm with spent := m1.spent } (fun _ => none) (.inl (.sign (req msg))) =
      Played.online σ 0 3 lm (fun _ => none) 1 a₀ msg none [] := if_pos cond
  have start' : ({ lm with spent := m1.spent } : Machine).step 0 3 (.inl (.sign (req msg))) = lm.online 0 3 1 a₀ msg none [] := if_pos cond
  have h₀ := o₀ (prep1, 0) (B.act bad 0 (.passes (Place.at ⟨1, bat, none, [load0]⟩))).2 msg
  rw [start'] at h₀
  obtain ⟨κ, h, link⟩ := near_mem (Played.near_online σ feeds (m := lm) (n := 3) (κ := fun _ => none) (fun _ _ _ _ _ _ _ _ h => nomatch h)
    1 a₀ msg none [] (.inr (fitting short none [])) nofun) (mem_of_eq h₀)
  refine .bind ((can_round (pair1 _ _) (j := 25) (B₀ := (Board.act bad 0 (.follow 2) _).2) (F.mono (Nat.le_of_ble_eq_true rfl)) rfl
    ((can_go (one msg) A (.inr ⟨rfl, rfl, rfl⟩) (start ▸ h)).mono fun _ _ h => ⟨h.1.1, h.2⟩)).mono ?_)
  rintro _ _ ⟨rfl, B, ⟨s₁, -⟩, F, A⟩
  simp only [z]
  obtain ⟨v, h₁⟩ := o₁ (prep1, 0) B msg
  obtain ⟨κ₂, h, link⟩ := online_mem (σ := σ) short link (by simp) h₁
  have kept : Held κ₂ := (always_mem (keeps_second short _) h).resolve_right (by simp [om, set_runs])
  refine .bind ((can_round (pair1 _ _) F rfl ((can_go (one msg) A (.inl ⟨rfl, rfl⟩) h).mono fun _ _ h => ⟨h.1.1, h.2⟩)).mono ?_)
  rintro _ _ ⟨rfl, B, ⟨s₂, k₂⟩, F, A⟩
  simp only [Field.of_self]
  obtain ⟨κ₃, h, link⟩ := online_mem (σ := σ) short link (fun _ => kept) (o₂ (prep1, 0) B msg v _)
  replace kept : Held κ₃ := (show κ₃ = _ from always_mem (keeps_later short _ _ _ (.inl ⟨_, _, rfl, rfl⟩) kept) h).symm ▸ kept
  refine .bind ((can_round (pair1 _ _) F rfl ((can_go (one msg) A (.inl ⟨rfl, rfl⟩) h).mono fun _ _ h => ⟨h.1.1, h.2⟩)).mono ?_)
  rintro _ _ ⟨rfl, B, ⟨s₃, k₃⟩, F, A⟩
  simp only [z]
  obtain ⟨κ₄, h, link⟩ := online_mem (σ := σ) short link (fun _ => kept) (o₃ (prep1, 0) B msg v _)
  replace kept : Held κ₄ := (show κ₄ = _ from always_mem (keeps_later short _ _ _ (.inr ⟨_, _, _, rfl, rfl⟩) kept) h).symm ▸ kept
  refine .bind ((can_round (pair1 _ _) F rfl ((can_go (one msg) A (.inl ⟨rfl, rfl⟩) h).mono fun _ _ h => ⟨h.1.1, h.2⟩)).mono ?_)
  rintro _ _ ⟨rfl, B, ⟨s₄, k₄⟩, F, A⟩
  refine .bind ((can_plain (noDraw_pickOn _ _ _) _).mono ?_)
  rintro p _ rfl
  simp only [z, modq_zero, smul_zero, scale_zero, show embed 0 = 0 from funext fun _ => by simp [embed], add_zero]
  refine .bind ((can_keep (m' := (lm.set 3 none).set 4 (Run.gathering key0 msg)) (one msg) A (.inr ⟨rfl, rfl, rfl⟩) rfl (mem_pure _)).mono
    fun _ _ ⟨_, A₀⟩ => ?_)
  have link' (n) : Played.Holds 0 (((lm.set 3 none).set 4 (Run.gathering key0 msg)).runs n) (κ₄ n) :=
    (Played.Mild.set (m' := (lm.set 3 none).set 4 (Run.gathering key0 msg)) rfl (by simp)).holds link n
  obtain ⟨κ', h, -⟩ := near_mem (Played.near_gather σ feeds link' key0 msg 0 0 0 (n := 4) (.inr short)) (mem_of_eq (g₁ (prep1, 0) B msg _))
  obtain rfl : _ = κ' := (always_mem (keeps_last short _ _ _ _) h).symm
  have last : Played.step σ 0 4 ((lm.set 3 none).set 4 (Run.gathering key0 msg)) κ₄ (.inr (.last 0 0 0)) =
      Played.gather σ 4 ((lm.set 3 none).set 4 (Run.gathering key0 msg)) κ₄ key0 msg 0 0 0 := by simp only [Played.step, set_runs]
  rw [← last] at h
  refine .bind ((can_go (n := 4) (one msg) A₀ (.inl ⟨rfl, rfl⟩) h).mono fun _ c ⟨⟨_, w⟩, A⟩ =>
    .pure ⟨⟨(pick0 0).offset, A.model.told⟩, ⟨3, ?_, ?_, ?_, _, _, _, A.past _ (.tail _ (.head _))⟩, 1, a₀, 0, 0, 0, rfl,
      fun y o l s e hs => ?_, fun i hi hon => ?_⟩)
  · rw [← noted_back]; exact (A.model.told.noted ..).2 (by simp)
  · obtain ⟨y, hy, -⟩ := kept; rw [A.kept]; exact Option.isSome_iff_exists.2 ⟨y, hy⟩
  · rw [show (c.state 0).1 = _ from A.model.state]; simp [Machine.set]
  · rcases List.mem_cons.1 (w ▸ e :) with e | e
    · exact (Event.step.inj e).2.2.1.trans (by rw [add_zero]; rfl)
    · simpa using ((A₀.model.told.noted 0 4 (.signature s)).1 ((congrFun₃ (noted_back _) ..).mpr ⟨y, o, l, e, hs⟩)).2
  · have bad' : c.log.Corrupt = bad := (corrupt_back _).symm.trans A.model.told.corrupt
    obtain rfl : i = 0 := (mem_insert.1 hi).resolve_right fun e => hon (bad' ▸ mem_singleton.1 e)
    beta_reduce
    rw [show (c.state 0).1 = _ from A.model.state, bad', show c.shared.2 = B from congrArg Prod.snd A.model.shared]
    exact ⟨_, loaded_1, rfl, rfl, congrArg (·.pub a₀) got_1, 0, Field.v.of v, 0, 0, Stops.shows (pair1 _ _) (k₄ _ _ (k₃ _ _ (k₂ _ _ s₁))), rfl,
      Stops.shows (pair1 _ _) (k₄ _ _ (k₃ _ _ s₂)), by rw [Field.of_self]; exact Stops.shows (pair1 _ _) (k₄ _ _ s₃),
      by rw [Field.of_self]; exact Stops.shows (pair1 _ _) s₄, rfl⟩
omit short in
/-- The end of the model's proof: a log that tells of these runs and notes meets the goal of delivery. -/
theorem won {c : Config (scheme caps)} {k}
    (T : Told (Block.Witness.cmd msg) c.log 5 [(4, .signature (sig0 k)), (3, .release []), (1, .token ()), (0, .key key0)]) :
    True ∈ (fixed table ((model caps).delivered (⟨hold0, 0, 4⟩, req msg) c)).support := by
  have notes (y) : y ∈ c.log.notes 0 4 ↔ y = .signature (sig0 k) := by
    have := T.noted 0 4 y
    simp only [List.mem_cons, Prod.mk.injEq, true_and, List.not_mem_nil, or_false, show (4 = 3) = False from by decide,
      show (4 = 1) = False from by decide, show (4 = 0) = False from by decide, false_and] at this
    rw [← this, Log.notes, List.mem_flatMap]
    constructor
    · rintro ⟨_ | _, h, m⟩
      · dsimp only at m; split_ifs at m with e
        · obtain ⟨rfl, rfl⟩ := e; exact ⟨_, _, _, h, m⟩
        · cases m
      · cases m
    · rintro ⟨x, o, n, h, m⟩; exact ⟨_, h, by simpa using m⟩
  have clean {x : ℕ} (h : ¬ bad x) : c.log.Clean x := ⟨party.2 trivial, fun q => h (T.corrupt ▸ party.1 q)⟩
  have live : (model caps).Live c.log true ⟨hold0, 0, 4⟩ (req msg) := by
    refine ⟨T.corrupt ▸ by simp [bad], (T.started ..).2 ⟨rfl, Nat.lt_succ_self 4, rfl⟩, ⟨Subset.rfl, le_rfl, fun x hx cl => ?_, .inl rfl⟩,
      bears fun x p => by_contra fun b => p (clean b), protects (still msg) T (by decide) (by simp) _, .first⟩
    obtain rfl : x = 0 := (mem_insert.1 hx).resolve_right fun e => cl.2 (party.2 (T.corrupt ▸ mem_singleton.1 e))
    refine ⟨.inr (party.2 ⟨0, _, .inl ((T.started ..).2 ⟨rfl, by decide, rfl⟩), (T.noted ..).2 ⟨rfl, by simp [request]⟩⟩), fun p => ?_,
      party.2 ⟨3, (T.started ..).2 ⟨rfl, by decide, rfl⟩⟩, nofun⟩
    obtain ⟨n, p⟩ := party.1 p; simpa using ((T.noted ..).1 p).2
  exact mem_then True (mem_then _ (mem_mapM _ fun y m => by
    obtain rfl := (notes y).1 m; exact mem_of_eq (fixed_verify k)) (mem_true ⟨True, List.mem_map.2 ⟨_, (notes _).2 rfl, rfl⟩, trivial⟩))
    (mem_true ⟨live, trivial⟩)
variable (σ msg) in
def win : Goal (Game σ) (Session τ × Request τ) := fun x c => do
  pure ((← (rules σ).delivered x c) ∧ Ran c ∧ Built c.log id (fun i => (c.state i).1) (shown c.shared.2 c.log.Corrupt msg) 0 x.1 x.2)
theorem forced (zero : Vanishes Path.k) : True ∈ (fixed table ((rules σ).game {1} (win σ msg) (net σ (relay a₀ msg)))).support := by
  let c₀ : Config (Game σ) := ⟨⟨(), ({1} : Finset ℕ).toList.map .corrupt⟩, fun _ => (.init, fun _ => none), (.empty, 0), .init _⟩
  have A : On (Block.Witness.cmd msg) c₀ 0 [] .init .empty (.init _) (fun _ => none) [] :=
    ⟨⟨⟨funext fun i => by simp [back, backLog, backEvent, c₀, Log.Corrupt, bad], fun _ _ _ => by simp [back, backLog, backEvent, c₀, Log.Started],
      fun _ _ _ => by simp [back, backLog, backEvent, c₀, Log.Noted]⟩, rfl, rfl⟩, rfl, nofun⟩
  obtain ⟨r, hr, w⟩ : Can (relay a₀ msg ((), fun i => ((if i ∈ ({1} : Finset ℕ) then some (c₀.state i) else none).map Prod.fst))) c₀
      fun a c => True ∈ (fixed table (win σ msg a c)).support := by
    refine .bind ((can_keygen (one msg) rfl A).mono ?_)
    rintro _ c ⟨rfl, B, F, A⟩
    refine .bind ((can_sign short zero F A).mono fun _ c ⟨⟨k, T⟩, ran, built⟩ => .pure ?_)
    exact mem_then True ((MoulinUnaided.Witness.delivered_back _ (back c) c rfl) ▸ won T) (mem_true ⟨trivial, ran, built⟩)
  exact mem_bind 0 zero_key ((fixed_bind' table _ _).symm ▸ (PMF.mem_support_bind_iff ..).2 ⟨r, hr, w⟩)
end Refine.MoulinBlock.Forced
namespace Refine.MoulinBlock
open Common Common.Threshold _root_.Block _root_.Block.Witness Refine.Feed Forced
theorem delivers : Delivers := fun {g} σ a msg short => by
  let _ : Path := ⟨a, level⟩
  have h := forced (σ := σ) short ⟨equal, nonce_zero⟩
  have e : rules σ = capped _ caps := by simp only [rules, modelWith, model, capped, started_back]; rfl
  unfold win at h
  rw [e] at h
  refine ⟨net σ (relay a msg), relay_net _, ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)⟩
  rw [Env.law_random]
  exact mem_lazy (g := table) (fun z => by cases z <;> exact mem_unif _) h _ nofun
theorem forges : Forges := fun σ msg ok => ⟨net σ (forger msg), relay_net _, by
  rw [(sameGame σ caps {1} _ ok (.inl rfl)).1, relay_net]; exact Block.Witness.forges msg⟩
end Refine.MoulinBlock
