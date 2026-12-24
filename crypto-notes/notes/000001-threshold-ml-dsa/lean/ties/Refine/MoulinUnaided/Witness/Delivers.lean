import Refine.MoulinUnaided.Witness.Moved
/-! # The game on the code reaches a signature under a key other than 0 -/
noncomputable section
namespace Refine.MoulinUnaided.Forced
open Aeneas.Std (Usize)
open Common Common.Threshold Common.Channels _root_.Moulin _root_.MoulinUnaided Finset Classical Function Middle Refine.Feed Keyed
open _root_.MoulinUnaided.Controls hiding delivers Delivers
open _root_.MoulinUnaided.Witness (mem_pure mem_bind mem_map mem_unif mem_lazy keying0)
open IdealSigner (Oracle)
variable {σ : Setup} {g : Table} {c : Config (Game σ)} {cmds : List (ℕ × ℕ × Command τ)} {notes : List (ℕ × ℕ × Note τ)}
  {m w : _root_.MoulinUnaided.Machine} {κ : ℕ → Option Kept} {E : List (Event (Game σ))} {z : Prep × Pair} {B : Board rounds}
  {k : Key} {K D : Auth} {β : Batch} {s : Pair} {x : _root_.MoulinUnaided.Keying}

section
variable (fit : Fits (edit true true (raw β)))
include fit
theorem batch_step (L y) (κ) : Played.step σ 2 2 (bm true true 2 1 k β m L) κ (.inr y) =
    Played.keeping κ ((bm true true 2 1 k β m L).step 2 2 (.inr y)) := by
  rw [bm_step, ← Played.batch_eq σ 2 2 (bm true true 2 1 k β m L) 2 _ 1 _ _ (.inr (got_2 (m := m) ▸ fit))]
  simp only [Played.step, bm, set_runs]
theorem fitting (p L) : Fits ((om true true g 2 1 k K 0 β [] m p L).got 2 false) ∧ ([] : Bytes).length ≤ Usize.max :=
  ⟨got_2 (m := m) ▸ fit, Nat.zero_le _⟩
end
variable (g k K β m) in
/-- The code holds the state of round 2. -/
def Keeps (κ : ℕ → Option Kept) : Prop := ∃ y ∈ κ 3, (lm true true g 2 1 k K 0 β m).got 2 false = y.1 ∧
  (lm true true g 2 1 k K 0 β m).loaded 2 = some y.2.1
theorem feeds : Played.Feeds (.fixed g) := fun h => near_fed_fixed g _ h
theorem later_eq {p L} (y) : Played.step σ 2 3 (om true true g 2 1 k K 0 β [] m p L) κ (.inr y) =
    Played.later σ 2 3 (om true true g 2 1 k K 0 β [] m p L) κ 2 0 [] p (y :: L) := by simp only [Played.step, om, set_runs]
section
variable (fit : Fits (edit true true (raw β)))
include fit
theorem online_mem {p L y t m' v v'} (link : ∀ n, Played.Holds 2 ((om true true g 2 1 k K 0 β [] m p L).runs n) (κ n))
    (kept : p.isSome → Keeps g m k K β κ)
    (h : lawWith (host e₀ g 2) ((om true true g 2 1 k K 0 β [] m p L).step 2 3 (.inr y)) v = .pure ((t, m'), v')) :
    ∃ κ', ((t, m', κ'), v') ∈ (lawWith (host e₀ g 2) (Played.step σ 2 3 (om true true g 2 1 k K 0 β [] m p L) κ (.inr y)) v).support ∧
      ∀ n, Played.Holds 2 (m'.runs n) (κ' n) := by
  rw [om_step] at h
  rw [later_eq]
  exact near_mem (Played.near_later σ feeds link y (set_runs ..) (.inr ⟨fitting fit p L, kept⟩)) (mem_eq h)
theorem online_eq {p L} (kept : p.isSome → Keeps g m k K β κ) (y) : Played.step σ 2 3 (om true true g 2 1 k K 0 β [] m p L) κ (.inr y) =
    Played.online σ 2 3 (om true true g 2 1 k K 0 β [] m p L) κ 2 0 [] p (y :: L) :=
  (later_eq y).trans (if_neg fun h => h.2 (kept h.1))
/-- Round 2 keeps its state or ends the run. -/
theorem keeps_second (W) : Played.Always (fun y => Keeps g m k K β y.2.2 ∨ y.2.1.runs 3 = none)
    (Played.step σ 2 3 (om true true g 2 1 k K 0 β [] m none []) κ (.inr (.W W))) := by
  rw [online_eq fit (by simp), Played.online, show (om true true g 2 1 k K 0 β [] m none []).loaded 2 = _ from loaded_2 (cov := true) (chk := true) (m := m)]
  dsimp only [Option.elim]
  rw [if_neg (not_or.2 ⟨not_not.2 (fitting fit _ _).1, not_lt.2 (fitting (g := g) (k := k) (K := K) (m := m) fit none []).2⟩)]
  intro A
  refine Played.Always.any (fun r => ?_) (Prog.via _ _)
  rcases r with _ | ⟨s, v⟩
  · exact .inr (set_runs ..)
  · exact fun _ => .inl ⟨(_, _, s), update_self 3 _ κ, rfl, loaded_2 (cov := true) (chk := true) (m := m)⟩
theorem keeps_later (p y L) (two : (∃ v W, y = .v v ∧ L = [.W W]) ∨ ∃ s v W, y = .sum s ∧ L = [.v v, .W W]) (kept : Keeps g m k K β κ) :
    Played.Always (fun r => r.2.2 = κ) (Played.step σ 2 3 (om true true g 2 1 k K 0 β [] m (some p) L) κ (.inr y)) := by
  rw [online_eq fit fun _ => kept, Played.online, show (om true true g 2 1 k K 0 β [] m _ _).loaded 2 = _ from loaded_2 (cov := true) (chk := true) (m := m)]
  dsimp only [Option.elim]
  rw [if_neg (not_or.2 ⟨not_not.2 (fitting fit _ _).1, not_lt.2 (fitting (g := g) (k := k) (K := K) (m := m) fit none []).2⟩)]
  obtain ⟨u, hu, -⟩ := kept
  intro A
  show Played.Always _ (match y :: L, some p, κ 3 with | [], _, _ => _ | [.W W'], _, _ => _ | [.v v', .W _], some _, some (_, _, s) => _ | [.sum σ', .v v', .W _], some _, some (_, _, s) => _ | _, _, _ => _)
  rw [show κ 3 = some u from hu]
  rcases two with ⟨_, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ <;> exact fun _ => rfl
attribute [local irreducible] pick in
theorem can_sign {p} (A : On c cmds notes 2 m w (fun _ => none) E (z, B)) (F : Fresh B 32) (R : Before s 1 z) (I : Idle m 1)
    (H : Holder m 2 1 k x D) (hK : x.M + D = K) (new : ∀ n t, 1 < n → (2, n, t) ∉ cmds) (hβ : β ∈ (Batch.law .small).support)
    (ok : loadCheck true K 0 β = 0) (hp : pickOf g k β [] = some p) :
    Can g (sign 2 1 k D (dqOf D (conv x).1) [] 0) c fun o c' => o = (wOf g k β 0, p.c, sumOf true K 0 β x D p.c) ∧
      ∃ z B κ E o l, After 2 1 k β s z ∧ Keeps g m k K β κ ∧ (∀ n, Played.Holds 2 (((lm true true g 2 1 k K 0 β m).set 3 none).runs n) (κ n)) ∧
        On c' ((2, 3, .sign (request 2 k [])) :: (2, 2, cmd₂ 2 1) :: cmds) ((2, 3, .release []) :: notes) 2
          ((lm true true g 2 1 k K 0 β m).set 3 none) w κ
          (.step 2 3 (.inr (.sum (tryCheck K 0 β p.c - (β.tries 0).Δ.2.1))) o l :: E) (z, B) := by
  obtain ⟨b, s'⟩ := z
  obtain rfl : s' = s := R.key
  refine .bind ((can_name A 2 _).mono fun _ _ A => ?_)
  obtain ⟨_, hr, z, R, rfl⟩ := drawn (start₂ (cov := true) (chk := true) (g := g) (A := onBoard 2) B good2 one_lt_two R H) hβ
  obtain ⟨n₀, st, -⟩ := H.stored
  simp only [_root_.MoulinUnaided.Machine.step, _root_.MoulinUnaided.Machine.start, st, Option.elim] at hr
  refine .bind ((can_round (n := 2) (x := .inl (cmd₂ 2 1)) (p := ⟨2, bat 2 1 k, none, []⟩) (owns₂ good2 _ _) F rfl
    (can_keep A (.inl (fun t => new 2 t one_lt_two) nofun) (fun κ => by simp only [Played.step, Played.start, st, Option.elim]; rfl)
      (mem_swap hr fun a y' h => ?_))).mono ?_)
  · rcases a with _ | a
    · rfl
    have : (bm true true 2 1 k β m []).got = a.got :=
      always_mem (p := a.batch 2 2 2 (bat 2 1 k) 1 ⟨k, com 2⟩ []) (q := fun y : _ × _root_.MoulinUnaided.Machine => y.2.got = a.got) (fun _ _ => rfl) h
    exact Played.batch_eq σ 2 2 a 2 _ 1 _ [] (.inr (this ▸ got_2 (m := m) ▸ fit))
  rintro _ _ ⟨rfl, B, F, A⟩
  have e₁ : (Field.load.of (x.M + D + D - β.M) + Field.dw.of (dwOf g k β)) .load - D + lie 0 = loadOf K 0 β := by
    rw [Pi.add_apply, Field.of_self, show Field.dw.of (dwOf g k β) .load = 0 from Pi.single_eq_of_ne (by decide) _, loadOf, ← hK]; abel
  have e₂ : (Field.load.of (x.M + D + D - β.M) + Field.dw.of (dwOf g k β)) .dw = dwOf g k β := by
    rw [Pi.add_apply, Field.of_self, show Field.load.of _ .dw = 0 from Pi.single_eq_of_ne (by decide) _, zero_add]
  simp only [e₁, e₂]
  refine .bind ((can_vow A (owns₂ good2 _ _) F rfl rfl (batch_step fit _ _) (batch_step fit _ _) (ok ▸ b₁ ..) (b₂ _)).mono ?_)
  rintro _ _ ⟨B, l, ps, F, A⟩
  have may : May ((2, 2, cmd₂ 2 1) :: cmds) 2 3 (.inl (.sign (request 2 k []))) :=
    .inl (fun t => by simpa using new 3 t (by omega)) fun _ _ _ _ _ e => by cases e; rfl
  refine .bind ((can_pure (o := none) (l := []) (m' := { lm true true g 2 1 k K 0 β m with spent := m.spent }) (y' := (z, seen B _)) A .inr
    (batch_step fit _ _) ((seen_of ⟨l, ps⟩).2 ▸ b₃ z B (seen_of ⟨l, ps⟩).1)).mono fun _ _ ⟨_, A⟩ => ?_)
  have cond : (∃ b ∈ (lm true true g 2 1 k K 0 β m).loaded 2, b.hold = ⟨k, com 2⟩ ∧ b.task.S = {2, 2 + 1}) ∧ (2, (0 : Slot)) ∉ m.spent :=
    ⟨⟨_, loaded_2 (cov := true) (chk := true) (m := m), rfl, rfl⟩, by simp [I.spent]⟩
  have start : Played.step σ 2 3 { lm true true g 2 1 k K 0 β m with spent := m.spent } (fun _ => none) (.inl (.sign (request 2 k []))) =
      Played.online σ 2 3 (lm true true g 2 1 k K 0 β m) (fun _ => none) 2 0 [] none [] := if_pos cond
  have start' : ({ lm true true g 2 1 k K 0 β m with spent := m.spent } : _root_.MoulinUnaided.Machine).step 2 3 (.inl (.sign (request 2 k []))) =
      (lm true true g 2 1 k K 0 β m).online 2 3 2 0 [] none [] := if_pos cond
  have h₀ := o₀ (cov := true) (chk := true) (g := g) (i := 2) (k := k) (K := K) (γ := 0) (β := β) (msg := []) (A := onBoard 2) z
    (seen B (Place.at ⟨2, bat 2 1 k, none, [yL g k K 0 β]⟩)) I
  rw [start'] at h₀
  obtain ⟨κ, h, link⟩ := near_mem (Played.near_online σ feeds (m := lm true true g 2 1 k K 0 β m) (n := 3) (κ := fun _ => none) (fun _ _ _ _ _ _ _ _ h => nomatch h) 2 0 [] none []
    (.inr (fitting (g := g) (k := k) (K := K) (m := m) fit none [])) nofun) (mem_eq h₀)
  refine .bind ((can_round (owns₂ good2 _ _) (j := 41) (B₀ := (Board.act bad 2 (.follow 2) (seen B (Place.at ⟨2, bat 2 1 k, none, [yL g k K 0 β]⟩))).2)
    (F.mono (show 34 ≤ 41 by decide)) rfl (can_two A may (by rw [start]; exact h))).mono ?_)
  rintro _ _ ⟨rfl, B, F, A⟩
  simp only [Field.of_self]
  have h₁ := o₁ (cov := true) (chk := true) (g := g) (i := 2) (old := 1) (k := k) (K := K) (γ := 0) (β := β) (msg := []) (m := m) (A := onBoard 2) z B
  rw [hp] at h₁
  obtain ⟨κ₂, h, link⟩ := online_mem (σ := σ) fit link (by simp) h₁
  have kept : Keeps g m k K β κ₂ := (always_mem (keeps_second fit _) h).resolve_right (by simp [om, set_runs])
  refine .bind ((can_round (owns₂ good2 _ _) F rfl (can_two A .inr h)).mono ?_)
  rintro _ _ ⟨rfl, B, F, A⟩
  simp only [Field.of_self]
  obtain ⟨κ₃, h, link⟩ := online_mem (σ := σ) fit link (fun _ => kept) (o₂ (A := onBoard 2) z B p)
  replace kept : Keeps g m k K β κ₃ := (show κ₃ = _ from always_mem (keeps_later fit _ _ _ (.inl ⟨_, _, rfl, rfl⟩) kept) h).symm ▸ kept
  refine .bind ((can_round (owns₂ good2 _ _) F rfl (can_two A .inr h)).mono ?_)
  rintro _ _ ⟨rfl, B, F, A⟩
  simp only [Field.of_self]
  obtain ⟨κ₄, h, link⟩ := online_mem (σ := σ) fit link (fun _ => kept) (o₃ (A := onBoard 2) z B H one_lt_two p _)
  replace kept : Keeps g m k K β κ₄ := (show κ₄ = _ from always_mem (keeps_later fit _ _ _ (.inr ⟨_, _, _, rfl, rfl⟩) kept) h).symm ▸ kept
  refine .bind ((can_round (owns₂ good2 _ _) F rfl (can_two A .inr h)).mono ?_)
  rintro _ _ ⟨rfl, B, F, A⟩
  simp only [Field.of_self]
  refine .bind (can_plain (a := p) ?_ ?_ (.pure ⟨rfl, _, _, _, _, _, _, R, kept, link, A⟩))
  · exact fun _ _ _ => noDraw_pickOf (V := Oracle.Answer) (hash := (call <| Oracle.hash ·)) (fun _ _ => trivial) _ _ _
  · rw [unpack_w]; exact hp
end
theorem keeps_last (m' : _root_.MoulinUnaided.Machine) (W Z) : Played.Always (fun y => y.2.2 = κ) (Played.gather σ 4 m' κ k [] .small 0 W Z) := by
  rw [Played.gather, if_neg (not_lt.2 (show ([] : Bytes).length ≤ Usize.max from Nat.zero_le _))]
  exact fun _ => Played.Always.any (fun r => by cases r <;> rfl) (Prog.via _ _)
/-- The end of the model's proof: a log that tells of these runs and notes meets the goal of delivery. -/
theorem won {c : Cfg e₀} {sig y} (A : At c ([(2, 4, .coordinate (request 2 k [])), (2, 3, .sign (request 2 k [])), (2, 2, cmd₂ 2 1)] ++ moves k)
    [(2, 4, .signature sig), (2, 3, .release []), (2, 1, .key k), (0, 0, .key k)] 2 m w y)
    (ok : Hop.eval g ((upon caps (edited caps e₀)).verify () k [] sig)) :
    fixed g ((capped _ caps).delivered (⟨⟨k, com 0⟩, 2, 4⟩, request 2 k []) c) = .pure True := by
  have notes (y) : y ∈ c.log.notes 2 4 ↔ y = .signature sig := by rw [mem_notes, A.noted]; simp
  have clean {x : ℕ} (h : ¬ bad x) : c.log.Clean x := ⟨party.2 trivial, fun q => h (A.corrupt ▸ party.1 q)⟩
  have st : c.log.Started 2 1 (cmd₁ k true) := (A.started ..).2 (by simp)
  have live : (capped _ caps).Live c.log true ⟨⟨k, com 0⟩, 2, 4⟩ (request 2 k []) := by
    refine ⟨A.corrupt ▸ good2.hon, (A.started ..).2 (by simp), ⟨Subset.rfl, le_rfl, fun j hj cl => ?_, .inl rfl⟩,
      bears good2 fun x p => by_contra fun b => p (clean b), At.protects_moved A (by simp) (by simp),
      .next (c' := (2 : ℕ)) (new := com 2) .first ⟨.reshare 1 0 {0, 1} false, le_trans (show 2 ≤ _ by decide) (card_le_card (s := {0, 1}) fun j hj => mem_filter.2 ⟨hj, ?_⟩)⟩
        (by simp [com]) (party.2 ⟨1, _, st, (A.noted ..).2 (by simp)⟩)⟩
    · obtain rfl : j = 2 := (mem_insert.1 hj).resolve_right fun e => cl.2 (party.2 (A.corrupt ▸ .inr (mem_singleton.1 e)))
      refine ⟨.inr (party.2 ⟨1, _, .inr ⟨_, st⟩, (A.noted ..).2 (by simp [request])⟩), fun p => ?_,
        party.2 ⟨3, (A.started ..).2 (by simp)⟩, nofun⟩
      obtain ⟨n, p⟩ := party.1 p; simpa using (A.noted ..).1 p
    · rcases mem_insert.1 hj with rfl | hj
      · exact .inl (party.2 ⟨1, (A.started ..).2 (by simp)⟩)
      · exact .inr fun h => h.2 (party.2 ⟨A.corrupt ▸ .inl (mem_singleton.1 hj), fun x => x.1⟩)
  obtain ⟨nd, ev⟩ := signed_of (g := g) (p := ⟨⟨k, com 0⟩, 2, 4⟩) (r := request 2 k []) notes ok
  rw [Model.delivered, Hop.fixed_eval g (Hop.noDraw_bind nd fun _ => Hop.noDraw_pure _), Hop.eval_bind, Hop.eval_pure]
  exact congrArg _ (eq_true ⟨live, ev⟩)
theorem both' {p : Prog Oracle Oracle.Answer Prop} {X : Prop} (d : fixed g p = .pure True) (h : X) :
    fixed g (p >>= fun a => pure (a ∧ X)) True = 1 := by
  refine (congrFun (congrArg _ (fixed_bind' g p _)) True).trans ?_
  rw [d, PMF.pure_bind, eq_true (And.intro trivial h)]
  exact PMF.pure_apply_self _
variable (σ) in
def RanOn (R : Resource) (c : Config (codeOn σ R).scheme) : Prop := ∃ n, c.log.Noted 2 n (.release []) ∧ ((c.state 2).2 n).isSome ∧
  (c.state 2).1.runs n = none ∧ ∃ s o l, .step 2 n (.inr (.sum s)) o l ∈ c.log.events ∧
    s + (((c.state 2).1.got 2 false).batch.2.2 0).1.2.1 = 0
variable (σ g) in
def win (R : Resource) : Goal (codeOn σ R).scheme (Session τ × Request τ) := fun x c => do
  pure ((← (modelWith (codeOn σ R) (capped _ caps)).delivered x c) ∧ Checked g (c.log.Noted x.1.i x.1.run) x.2 c.shared.1 ∧ RanOn σ R c)
variable (σ) in
def net (R : Resource) : Adversary (codeOn σ R).scheme (Session τ × Request τ) := fun v =>
  (relay [] (v.1, fun i => (v.2 i).map Prod.fst)).via (undo σ R)
attribute [local irreducible] pickOf pick in
/-- Each draw on which the attempt passes, with dithers that fit, gives a path to the goal. -/
theorem on_path {x' : _root_.MoulinUnaided.Keying} (hs : s ∈ Stock.key.support) (hx : x ∈ (law₀ s).support) (hx' : x' ∈ law₁.support)
    (hβ : β ∈ (Batch.law .small).support) (fit : Fits (edit true true (raw β))) (P : (tr g [] s x x' β).Passes)
    (fin : ∀ noted z, Ended g [] s x β noted z → Checked g noted (request 2 (key g s x) []) z) :
    True ∈ (fixed g ((rules σ).game {1, 3} (win σ g _) (net σ _))).support := by
  obtain ⟨⟨Kp, sh⟩, p, hp, acc, bd⟩ := P
  obtain ⟨χ, hM⟩ := mem_law₀ hx
  have zero : tryCheck (authOf s χ) 0 β p.c = 0 := by
    have : (β.tries 0).errors ρ₀ β.M.1 (loadOf (authOf s χ) 0 β).1 p.c (β.tries 0).mw (vOf (authOf s χ) 0 β p.c) = 0 :=
      (Try.errors_eq_zero ..).2 ⟨rfl, rfl, by rw [vOf_true]; exact acc⟩
    simp only [tryCheck, this, Pi.zero_apply, mul_zero, sum_const_zero]
  have cv : coverOf true (authOf s χ) 0 β p.c = 0 := by simp only [coverOf, zero, if_true, cover_hides.1]
  have ok := @accepted g [] s x x' β p hs Kp hp bd
  have sum := reduce_sum (x := x') (D := authOf s χ - x'.M) cv (Stock.key_short hs).1 (add_sub_cancel ..) sh
  rw [← sum] at ok
  let c₀ : Config (Game σ) := ⟨⟨(), ({1, 3} : Finset ℕ).toList.map .corrupt⟩, fun _ => (.init, fun _ => none), (.empty, s), .init _⟩
  have A : On c₀ [] [] 0 .init .init (fun _ => none) [] ((.empty, s), .init _) :=
    ⟨(show back c₀ = Controls.start s by simp [back, c₀, Controls.start, backLog, backEvent, Function.comp_def]) ▸ at_start s, rfl, nofun⟩
  obtain ⟨⟨_, c⟩, hr, _, rfl, rfl, w⟩ : Can g (do
      let (key, _) ← keygen; let (D, dq) ← reshare key; let (W, _, Z) ← sign 2 1 key D dq [] 0
      let _ ← go 2 4 (.inl (.coordinate (request 2 key []))); let _ ← go 2 4 (.inr (.last .small 0 W Z)); pure key) c₀
      fun a c => a = key g s x ∧ fixed g (win σ g _ (⟨⟨key g s x, com 0⟩, 2, 4⟩, request 2 (key g s x) []) c) True = 1 := by
    refine .bind ((can_keygen A hx Kp.2 (stores hs hx Kp)).mono ?_)
    rintro _ _ ⟨rfl, m, B, z, F, R, H, A⟩
    refine .bind ((can_reshare A F R H hM (Stock.key_short hs).1 hx' sh).mono ?_)
    rintro _ _ ⟨rfl, m, m', B, z, F, R, I, H, A⟩
    refine .bind ((can_sign fit A F R I H (add_sub_cancel ..) (fun n t h => by simp; omega) hβ (loadCheck_true β) hp).mono ?_)
    rintro _ _ ⟨rfl, z, B, κ, E, o, l, aft, kept, link, A⟩
    dsimp only
    generalize hm : (lm true true g 2 1 (key g s x) (authOf s χ) 0 β m).set 3 none = m₃ at A link
    refine .bind ((can_pure (m' := m₃.set 4 (Run.gathering (key g s x) [])) (o := none) (l := []) (x := .inl (.coordinate (request 2 (key g s x) [])))
      A (.inl (by simp) nofun) (fun _ => rfl) rfl).mono fun _ _ ⟨_, A⟩ => ?_)
    have link' (n) : Played.Holds 2 ((m₃.set 4 (Run.gathering (key g s x) [])).runs n) (κ n) :=
      (Played.Mild.set (m' := m₃.set 4 (Run.gathering (key g s x) [])) rfl (by simp)).holds link n
    obtain ⟨κ', h, -⟩ := near_mem (Played.near_gather σ feeds link' (key g s x) [] .small 0 _ _ (n := 4) (.inr (Nat.zero_le _)))
      (mem_eq (run_gather (A := onBoard 2) _ _ z B hp (ok (blank g) _ fun _ => rfl)))
    generalize hσ : Sig.mk _ _ _ = sig at h
    obtain rfl : _ = κ' := (always_mem (keeps_last _ _ _) h).symm
    have last (W Z) : Played.step σ 2 4 (m₃.set 4 (Run.gathering (key g s x) [])) κ (.inr (.last .small 0 W Z)) =
        Played.gather σ 4 (m₃.set 4 (Run.gathering (key g s x) [])) κ (key g s x) [] .small 0 W Z := by simp only [Played.step, set_runs]
    rw [← last] at h
    refine .bind ((can_two (n := 4) A .inr h).mono fun _ c ⟨_, A⟩ => .pure ⟨rfl, ?_⟩)
    refine both' ((congrArg (fixed g) (Witness.delivered_back _ (back c) c rfl)).symm.trans (won A.model (by
      subst hσ; exact (Hop.eval_bind g (call (Oracle.expandA _)) _).mpr (ok g (call <| Oracle.hash ·) fun _ => rfl)))) ⟨fin _ _ ⟨(show c.shared = _ from A.model.shared) ▸ aft, p, sig.h, hp, ?_⟩, 3, ?_, ?_, ?_, _, o, l,
        A.past _ (.tail _ (.head _)), ?_⟩
    · have : c.log.Noted 2 4 (.signature sig) := noted_back c.log ▸ (A.model.noted ..).2 (.head _)
      have e : sig = ⟨p.ct, (nonce (β.tries 0)).1 + scale p.c (modq s.1) + offsetVec p.offset, sig.h⟩ := by
        rw [← sum]; subst hσ; dsimp only
      exact e ▸ this
    · rw [← noted_back]; exact (A.model.noted ..).2 (by simp)
    · obtain ⟨y, hy, -⟩ := kept; rw [A.kept]; exact Option.isSome_iff_exists.2 ⟨y, hy⟩
    · rw [show (c.state 2).1 = _ from A.model.state, ← hm]; simp [_root_.MoulinUnaided.Machine.set]
    · rw [show (c.state 2).1 = _ from A.model.state, ← hm, show ∀ n r n' r', (((lm true true g 2 1 (key g s x) (authOf s χ) 0 β m).set 3 none).set n r |>.set n' r').got =
        (m1 true true β m).got from fun _ _ _ _ => rfl, got_2, zero, zero_sub]
      exact neg_add_cancel _
  refine mem_bind s hs ((fixed_bind' g _ _).symm ▸ (PMF.mem_support_bind_iff ..).2 ⟨(_, c), ?_, (PMF.mem_support_iff ..).2 (w ▸ one_ne_zero)⟩)
  show _ ∈ (fixed g ((Prog.via (undo σ _) (_ <$> _)).serve _ c₀)).support
  rw [map_eq_pure_bind, via_bind, serve_seq]
  exact fixed_bind' g _ _ ▸ (PMF.mem_support_bind_iff ..).2 ⟨_, hr, mem_pure _⟩
attribute [local irreducible] ranked sampleInBall pickOf Trial.Accepts Trial.Bounds nonce in
theorem forced (σ : Setup) : True ∈ (fixed g2 ((rules σ).game {1, 3} (win σ g2 _) (net σ _))).support := by
  let x : _root_.MoulinUnaided.Keying := { keying0 with M := authOf s1 0 }
  have sh (M) : Short { keying0 with M := M } := ⟨fun _ => by simp [keying0], fun _ => by simp [keying0]⟩
  have ok : Hit (tr g2 [] s1 x keying0 batch1) :=
    ⟨⟨⟨⟨⟨bits_key, kept_key _⟩, sh _⟩, sh 0⟩, pickFor (commitOf y1), pick_eq nonce1, accepts1 _ _, bounds1 _ _⟩, rfl, nonce1⟩
  exact on_path s1_mem (keying_mem (mem_map 0 (mem_unif _) rfl)) (keying_mem (M := 0) (mem_unif _)) batch1_mem
    (fun _ => ⟨Finset.sup_le fun _ _ => Nat.zero_le _, Finset.sup_le fun _ _ => Nat.zero_le _⟩) ok.1 fun _ _ => checked ok
theorem relay_net (σ : Setup) (R) : (codeOn σ R).relay (net σ R) = relay [] := funext fun v => by
  have both (i) (s : Option _root_.MoulinUnaided.Machine) : (s.map ((codeOn σ R).first i)).map Prod.fst = s := by cases s <;> rfl
  show Prog.via _ (Prog.via _ (relay [] (v.1, fun i => ((v.2 i).map ((codeOn σ R).first i)).map Prod.fst))) = _
  simp only [both]
  induction relay (R := R) [] v with
  | ret => rfl
  | draw d k ih => exact congrArg _ (funext ih)
  | ask x k ih =>
    cases x with
    | corrupt i => exact congrArg (Prog.ask _) (funext fun r => (ih _).trans (congrArg k (both i r)))
    | _ => exact congrArg (Prog.ask _) (funext ih)
theorem delivers : Delivers := ⟨g2, fun σ => by
  have all : ∀ R, R = edited caps e₀ → True ∈ (fixed g2 ((modelWith (codeOn σ R) (capped _ caps)).game {1, 3} (win σ g2 R) (net σ R))).support := by
    rintro _ rfl; exact forced σ
  have h := all _ ideal_eq
  have e : modelWith (codeOn σ (protocol caps).ideal) (capped _ caps) = capped _ caps := by simp only [modelWith, capped, started_back]; rfl
  unfold win at h
  rw [e] at h
  refine ⟨net σ _, relay_net σ _, (PMF.apply_pos_iff ..).2 h, ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)⟩
  rw [Env.law_random]
  exact mem_lazy (g := g2) (fun z => by cases z <;> exact mem_unif _) h _ nofun⟩
end Refine.MoulinUnaided.Forced
