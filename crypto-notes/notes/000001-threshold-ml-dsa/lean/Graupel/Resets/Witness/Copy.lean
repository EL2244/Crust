import Graupel.Resets.Witness.CopyTwin
/-! # Graupel under copies: the control without the budget, proved -/
noncomputable section
namespace Graupel.Resets.Copy
open Classical Finset Function Common Graupel.Control Graupel.Resets.Counts
open Graupel.Reuse hiding serve_asks Forges Reached Refused Short Claims forges reached refused short claims
open Graupel.Luck.Quiet (Only only_call)
open Graupel.Proof.Text (map_then then_map)
variable {E : Evaluator} {F : Primitives E} {T N ρ n : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans}
  {t : Task} {D : Dealt} {j : Party} {rid : Digest} {I : Finset Attempt} {msg : Bytes} {b : Party → Process E}
  {w : ConfOf F T N stepCut} {v : World E} {pre : List (Process E)}

/-! ## The batch -/
theorem step_begin {s : State E} (run : s.run 0 = .idle)
    (ok : s.secrets.id ∈ t.signers ∧ s.secrets.T ≤ #t.signers ∧ ∀ j ∈ t.signers, j.val < s.secrets.N) :
    step s 0 (.start t) = sample (unif Seed) >>= fun u => begin s ⟨j, u, t⟩ := by
  unfold step begin; simp only [run, if_pos ok]
variable (T N t D) in
/-- The first process has the state of the variant's party. -/
def Level (j : Party) (s : State E) (q : Process E) : Prop := q.state = s ∧ Root T N t D j q
theorem mirrors_prepare (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) :
    Mirrors C g t (prepareOf F T N stepCut t) (startOf F stepCut C D) (first E T N D)
      (Linked 640 C t D.table (fun _ r _ => r < 1) (Level T N t D) []) := by
  have bad j m := (good j m).2
  have one {y} j s q (h : Level T N t D j s q) : q.state.secrets = s.secrets ∧ Along F g s.secrets.keys (step s 0 y) (step q.state 0 y)
      fun z z' => z'.1 = z.1 ∧ Level T N t D j z.2 (q.after 0 y z') := by
    obtain ⟨rfl, root⟩ := h
    refine ⟨rfl, ((twin_self _).sure (sure_code (step_frame ..)) (sure_code (step_frame ..))).mono ?_⟩
    rintro z _ ⟨rfl, f, -⟩
    exact ⟨rfl, after_state f.refused, root.after f⟩
  unfold prepareOf
  refine (mirrors_grow (cmd' := fun _ r _ => r < 1) (R := Level T N t D) (Pre := fun j s => s = D.state E T N j) (base := [])
    (shape_startOf D) (by omega) bad (fun _ _ => id) nofun (fun _ _ => one_pos) ?_ (fun _ _ => rfl) rfl List.nil_prefix
    (by simp [first])).bind fun _ _ _ h =>
    (mirrors_message (fun _ => by rfl) (by nofun) (fun _ => by exact trivial) bad (by omega) (by simp [first]) one h).bind fun _ _ _ h =>
    (mirrors_message (fun _ => by rfl) (by nofun) (fun _ => by exact trivial) bad (by omega) (by simp [first]) one h).bind fun _ _ _ h =>
    (mirrors_message (fun _ => by rfl) (by nofun) (fun _ => by exact trivial) bad (by omega) (by simp [first]) one h).bind
    fun _ _ _ h => mirrors_pure h
  rintro j m _ ⟨_, _, _⟩ rfl rfl - -
  have ok : (D.state E T N j).secrets.id ∈ t.signers ∧ (D.state E T N j).secrets.T ≤ #t.signers ∧
    ∀ i ∈ t.signers, i.val < (D.state E T N j).secrets.N := ⟨m, many, fun j m => (good j m).1⟩
  simp only [acts, input, Option.elim, hand, Common.serve_seq, Common.serve_sample, Common.serve_call, map_then]
  rw [stepCut_other (y := .start t) nofun, step_begin (j := j) rfl ok, Common.via_bind, Common.via_sample, then_map]
  refine (twin_self _).bind ?_
  rintro u _ rfl
  simp only [answer, if_neg (bad j m)]
  refine twin_map (((twin_self _).sure (P := fun y => ∃ c o, y = (.coinCommitment c, (begun F T N g D t j (u, o)).state))
    (sure_code ?_) (sure_all (P := fun _ => True) _ fun _ => trivial)).mono ?_)
  · simp only [begin, if_pos ok]
    exact ⟨_, _, rfl⟩
  rintro _ _ ⟨rfl, ⟨c, o, rfl⟩, -⟩
  exact ⟨rfl, begun F T N g D t j (u, o), if_neg nofun, rfl, root_begun _⟩

/-! ## A signing run -/
variable (b ρ) in
/-- The copy looks like the variant's party to run ρ, and that party stays behind the first process. -/
def Beside (j : Party) (s : State E) (q : Process E) : Prop := Sees ρ s q.state ∧ Behind (ρ + 1) s (b j).state
theorem beside_step {y} (both : ∀ s s' keys, Sees ρ s s' → Along F g keys (step s ρ y) (step s' ρ y) fun z z' =>
      z'.1 = z.1 ∧ Sees ρ z.2 z'.2) (keeps : ∀ s keys, Sure (answers F g keys) (step s ρ y) fun z => Keeps s z.2)
    (j s q) (h : Beside ρ b j s q) : q.state.secrets = s.secrets ∧ Along F g s.secrets.keys (step s ρ y) (step q.state ρ y)
      fun z z' => z'.1 = z.1 ∧ Beside ρ b j z.2 (q.after ρ y z') :=
  ⟨h.1.secrets, ((both _ _ _ h.1).sure (sure_code ((step_frame ..).and (keeps ..))) (sure_code (step_frame ..))).mono
    fun _ _ u => ⟨u.1.1, after_state u.2.2.refused ▸ u.1.2, .step (.inr h.2) u.2.1.1.secrets u.2.1.1.runs u.2.1.2⟩⟩
theorem mirrors_open {x} (hρ : ρ ≠ 0) (sh : ShapeOf D.table C n (fun _ r _ => r < ρ) w.log) (small : n ≤ 2 ^ 20)
    (good : ∀ j ∈ t.signers, j ∉ C) (root : ∀ j ∈ t.signers, Root T N t D j (b j)) (base : t.signers.toList.map b <+: v.procs)
    (len : v.procs.length = ρ * #t.signers)
    (before : ∀ j ∈ t.signers, Behind ρ (w.state j) (b j).state ∧ (b j).state.batch rid = State.batch (w.state j) rid) :
    Mirrors C g t (openRun F T N stepCut ρ D.table.pk t t.signers rid x I msg) w v
      (Linked (n + 256) C t D.table (fun _ r _ => r < ρ + 1) (Beside ρ b) v.procs) := by
  unfold openRun
  refine (mirrors_grow (cmd' := fun _ r _ => r < ρ + 1) (R := Beside ρ b)
    (Pre := fun j s => Behind ρ s (b j).state ∧ (b j).state.batch rid = s.batch rid) sh (by omega) good (fun _ _ => lt_irrefl _)
    (fun _ _ _ => Nat.lt_succ_of_lt) (fun _ _ => Nat.lt_succ_self _) ?_ before rfl base len).bind fun _ _ _ h =>
    (mirrors_asks _ h).bind fun _ _ _ h => (mirrors_asks _ h).bind fun _ _ _ h => (mirrors_asks _ h).bind fun _ _ _ h =>
    (mirrors_message (fun _ => by rfl) (by nofun) (fun _ => by exact trivial) good (by omega) len
      (beside_step (fun _ _ _ u => along_openers u _) fun _ _ => step_openers_keeps _) h).bind fun _ _ _ h => mirrors_pure h
  rintro j m s v ⟨behind, batch⟩ - base len
  have r := root j m
  have idle := behind.idle ρ le_rfl
  have e : input s.secrets (.inl (.sign ⟨⟨D.table.pk, committee T N⟩, t.signers, msg, .inr (rid, I)⟩)) =
      some (.sign t.signers rid I msg) := by
    rw [behind.secrets, r.secrets]; exact if_pos rfl
  rw [serve_sign m r hρ base len, acts, e, ← behind.secrets]
  refine twin_map (((along_sign behind.secrets.symm idle (r.idle ρ hρ) batch).sure (P := fun y => Behind (ρ + 1) y.2 (b j).state)
    (sure_code ?_) (sure_code (step_frame ..))).mono fun _ _ u => ⟨u.1.1, _, rfl, after_state u.2.2.refused ▸ u.1.2, u.2.1⟩)
  rw [stepCut_sign idle]
  exact sure_map.2 ((step_frame ..).mono fun _ f => .step (.inl behind) f.secrets f.runs fun _ => .inl rfl)
theorem mirrors_close {pk r cmd} (good : ∀ j ∈ t.signers, j ∉ C) (small : n ≤ 2 ^ 20) (len : pre.length = ρ * #t.signers)
    (h : Linked n C t D.table cmd (Beside ρ b) pre w v) :
    Mirrors C g t (closeRun F T N stepCut ρ pk t r) w v (Linked (n + 128) C t D.table cmd (Beside ρ b) pre) :=
  (mirrors_message (fun _ => by rfl) (by nofun) (fun _ => by exact trivial) good (by omega) len
    (beside_step (fun _ _ _ u => along_values u _) fun _ _ => step_values_keeps _) h).bind fun _ _ _ h => mirrors_asks _ h
/-- In the variant, a signer that has dropped the batch does not answer a request. -/
theorem dropped_silent {pk x a} (h : State.batch (w.state j) rid = some .dropped) (m : j ∈ t.signers) :
    PlaysOf g (openRun F T N stepCut ρ pk t t.signers rid x {a} msg) w fun r => True ∧ ¬ Answered t.signers r.1.1 := by
  refine plays_open (Inv := fun _ => True) (P := fun y => ¬ Answered t.signers y) (Sure.mono (round_keepsOf
    (Inv := fun i s => i = j → s.batch rid = some .dropped) (Out := fun i o => i = j → o = none ∨ o = some .refused) _ w
    (fun i s y c e => ?_) (fun _ _ => .inl rfl) fun _ _ => .inr rfl) fun _ k => ⟨trivial, fun all => ?_⟩)
    fun _ _ _ => sure_all _ fun _ => trivial
  · by_cases same : i = j
    swap; · exact sure_all _ fun _ => ⟨fun u => (same u).elim, fun u => (same u).elim⟩
    simp only [input] at e
    split_ifs at e
    cases e
    have no := (step_sign_closed (F := F) (g := g) (keys := s.secrets.keys) (r := ρ) (a := a) (sg := t.signers) (m := msg)
      (.inr (.inl (c same)))).mono fun _ u => u.2 rfl (mem_singleton_self a)
    unfold stepCut
    split
    · exact sure_map.2 (no.mono fun _ u => u ▸ ⟨c, fun _ => .inr rfl⟩)
    · exact no.mono fun _ u => u ▸ ⟨c, fun _ => .inr rfl⟩
  · obtain ⟨_, _, _, e⟩ := all j m
    rcases k.2 j (mem_toList.2 m) (fun _ => h) rfl with n | n <;> cases n.symm.trans e

/-! ## The whole run -/
theorem twin_steal {a m1 m2} (h : Signers T N C t a) :
    Twin g ((steal F T N stepCut D.table.pk t a m1 m2).serve (modelOf F T N stepCut).answer (startOf F stepCut C D))
      (((steal F T N stepCut D.table.pk t a m1 m2).via (relay F T N t)).serve (answer F C) (first E T N D))
      fun r r' => r.1 = none ∨ r'.1 = r.1 := by
  obtain ⟨-, many, good, -⟩ := h
  have bad j m := (good j m).2
  unfold steal
  refine (mirrors_prepare many good).next ?_
  rintro ⟨rid, x⟩ w v ⟨sh, b, e, h⟩
  have root j m := (h j m).2
  have len : v.procs.length = 1 * #t.signers := by simp [e]
  refine (mirrors_open one_ne_zero sh (by omega) bad root (e ▸ List.prefix_rfl) len fun j m =>
    (h j m).1 ▸ ⟨⟨rfl, keeps_self, fun r l => (root j m).idle r (by omega)⟩, rfl⟩).next fun r1 _ _ u =>
    (mirrors_close bad (by omega) len u).next ?_
  rintro σ1 w v' ⟨sh, q, e', h'⟩
  by_cases same : ∀ j ∈ t.signers, (b j).state.batch rid = State.batch (w.state j) rid
  · have len' : v'.procs.length = 2 * #t.signers := by simp [e', len, two_mul]
    exact (mirrors_open two_ne_zero sh (by omega) bad root (e' ▸ e ▸ List.prefix_append ..) len' fun j m =>
      ⟨(h' j m).2, same j m⟩).next fun _ _ _ u => (mirrors_close bad (by omega) len' u).next fun _ _ _ _ => twin_pure (.inr rfl)
  · obtain ⟨j, m, ne⟩ := not_forall₂.1 same |>.imp fun _ => id
    refine twin_lost ((dropped_silent (((h' j m).2.keeps rid).resolve_left (Ne.symm ne)) m).bind fun r u => PlaysOf.bind
      (P := fun _ => True) (sure_all _ fun _ => trivial) fun _ _ _ => .inl (if_neg u.2))
/-- No move hands a request for the message to a process. -/
def Spares (msg : Bytes) (x : Move) : Prop := ∀ p r S rid I, x ≠ .feed p r (.sign S rid I msg)
theorem via_steal {pk a m1 m2 m3} (n1 : m3 ≠ m1) (n2 : m3 ≠ m2) : Via t (Spares m3) (steal F T N stepCut pk t a m1 m2) := by
  have ask z : Spares m3 (.oracle z) := nofun
  have opened {ρ rid x m} (ne : m3 ≠ m) : Via t (Spares m3) (openRun F T N stepCut ρ pk t t.signers rid x {a} m) := by
    unfold openRun
    refine (via_round fun j _ => Only.bind (only_call nofun) fun _ => only_call fun _ _ _ _ _ e => ne (by cases e; rfl)).bind
      fun _ => (via_asks ask _).bind fun _ => (via_asks ask _).bind fun _ => (via_asks ask _).bind fun _ =>
      (via_round (x := .inr (.openers _)) fun _ _ => only_call nofun).bind fun _ => trivial
  unfold steal prepareOf
  exact ((via_round (x := .inl (.other (.inl t))) fun _ _ _ => only_call nofun).bind fun _ =>
    (via_round (x := .inr (.coinCommitments _)) fun _ _ => only_call nofun).bind fun _ =>
    (via_round (x := .inr (.coinOpeners _)) fun _ _ => only_call nofun).bind fun _ =>
    (via_round (x := .inr (.bodies _)) fun _ _ => only_call nofun).bind fun _ => by exact trivial).bind fun _ =>
    (opened n1).bind fun _ => (via_close ask (fun _ _ => nofun) _).bind fun _ =>
    (opened n2).bind fun _ => (via_close ask (fun _ _ => nofun) _).bind fun _ => trivial
theorem Next.table {w w' : World E} {x} (n : Next w x w') : w'.table = w.table := by cases n <;> rfl
theorem deal_eq (f : Table × (Party → State E) → Prog Oracle Oracle.Ans Prop) :
    deal F T N >>= f = dealer F T N stepCut C >>= fun d => f (d.1.table, d.2.state) := by
  simp only [deal, dealer, LawfulMonad.bind_assoc]; rfl
theorem forges : Forges := fun E F T N C t a m1 m2 m3 P k h n1 n2 => by
  rw [recovers, forgeFree, chance_eq, deal_eq (C := C)]
  refine random_mono fun g => fixed_mono (sure_dealer.mono ?_)
  rintro ⟨κ, _⟩ ⟨opens, a₀, K, e⟩
  dsimp only at opens e ⊢
  subst e
  have few : Few (steal F T N stepCut κ.table.pk t a m1 m2) (2 ^ 16) := (few_prepare.bind fun _ => few_open.bind fun _ =>
    few_close.bind fun _ => few_open.bind fun _ => few_close.bind (m := 0) fun _ => few_pure _).mono (by decide)
  simp only [copier, reuse, Common.via_bind, Common.serve_map, Common.serve_seq, map_then, LawfulMonad.bind_assoc]
  refine ((twin_steal (D := Live.dealtBy F T N κ a₀ K) h).sure (sure_all (P := fun _ => True) _ fun _ => trivial)
    (Sure.and (acts_capped (few_twice few_relay few) _) (acts_only (Inv := fun w => Unasked m3 w ∧ w.table = κ.table)
      (fun _ _ _ k i n => ⟨i.1.next n k, n.table.trans i.2⟩) (via_steal n1 n2) ⟨nofun, rfl⟩))) _ _ ?_
  rintro ⟨s, w⟩ ⟨s', v⟩ ⟨same, -, capped, unasked, table⟩
  by_cases got : s = some (modq κ.s.1)
  swap
  · exact (Live.fixed_zero (p := pure _) fun u => got u.1).trans_le zero_le
  subst got
  obtain rfl : s' = some (modq κ.s.1) := same.resolve_left nofun
  refine (PMF.coe_le_one ..).trans_eq (Live.fixed_one ?_).symm
  rw [Common.via_map, asks_via, Common.serve_map, serve_asks, map_then, map_then]
  refine (sure_signZero _).next (sure_map.2 ?_)
  dsimp only at table ⊢
  rw [table]
  exact (signedZero_accepted opens).mono fun _ ok => ⟨ok, unasked.unsigned, capped⟩
theorem claims : Claims := ⟨same, forges,
  fun E F T N C t a m1 m2 m3 ε k h n1 n2 most pos right alike =>
    (Reuse.claims.1 E F T N C t a m1 m2 ε h most pos right alike).trans (forges E F T N C t a m1 m2 m3 _ k h n1 n2),
  Reuse.claims.2.2.1.imp fun E => Exists.imp fun F u => ⟨u.1, u.2.1, fun T N C t a m1 m2 m3 k h most ne n1 n2 =>
    ⟨(u.2.2 T N C t a m1 m2 h most ne).2, forges E F T N C t a m1 m2 m3 _ k h n1 n2⟩⟩, refused, short⟩
end Graupel.Resets.Copy
