import Ml87.Glaze.Groups.Proof.Draws.Factor
-- A copy of `Ml87.Glaze.Joined.Proof.Draws.Budget` for keys on small groups.
/-! # The draws of the trials cost a factor for each test -/
noncomputable section
namespace Glaze.Game.Joined.Redraw
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Argument.Host (Tied Only Wp)
open Glaze.Game.Fixed.Factor (drawing Sim wp_only wp_call wp_map wp_via)
open Trials (spent cost cost₂ Pending asking posting calls_then calls_members)
open scoped ENNReal
variable {Γ : Setting} {S : Session Γ} {T : Tester} {a : ℝ} {w₁ w₂ B : ℝ≥0∞} {bad : Party Γ.ρ → Prop} {i : Party Γ.ρ} {os : Party Γ.ρ → Option Evidence}
  {Q α σ : Type} {R : Q → Type}

theorem law_hosts (ha : 1 < a) {W : ℝ≥0∞} (W1 : 1 ≤ W) {o : Q → Bool} {h h' : (x : Q) → σ → PMF (R x × σ)} (near : ∀ x s, renyi a (h x s) (h' x s) ≤ W ^ (o x).toNat)
    {p : Prog Q R α} {c : ℕ} (calls : p.Calls o c) (s : σ) : renyi a (lawWith h p s) (lawWith h' p s) ≤ W ^ c := by
  induction p generalizing c s with
  | ret x => exact (renyi_self ha _).trans_le (one_le_pow₀ W1)
  | draw l k ih => exact renyi_bind_right ha _ fun b _ => ih b (calls b) s
  | ask x k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le calls.1
    rw [pow_add]
    exact (renyi_bind_le_mul ha _ _ fun r _ => ih r.1 (by simpa using calls.2 r.1) r.2).trans (mul_le_mul_left (near x s) _)
theorem twin_elim {β : Type} {P : α → ℝ≥0∞ → Prop} {o : Option β} {n : Prog Q R α} {f f' : β → Prog Q R α} (hn : Twin a P n n B) (hs : ∀ x, Twin a P (f x) (f' x) B) :
    Twin a P (o.elim n f) (o.elim n f') B := by cases o; exacts [hn, hs _]
theorem twin_drawing (ha : 1 < a) {W : ℝ≥0∞} {o : Q → Bool} {h h' : (x : Q) → σ → PMF (R x × σ)} (near : ∀ x s, renyi a (h x s) (h' x s) ≤ W ^ (o x).toNat) {U : Type} {V : U → Type} (y : Q ⊕ U) (s B) :
    Twin a (fun _ B' => B ≤ B') (drawing (R' := V) h y s) (drawing h' y s) (W ^ (y.elim o fun _ => false).toNat * B) := by
  rcases y with y | y
  · exact .sample (near ..) fun _ => le_rfl
  · exact .same ha _ fun _ => by rw [Sum.elim_inr, Bool.toNat_false, pow_zero, one_mul]
theorem twin_moves (ha : 1 < a) {Q' : Type} {R' : Q' → Type} {H H' : (x : Q) → σ → Prog Q' R' (R x × σ)} {F : σ → Prop} {Φ : σ → ℝ≥0∞}
    (step : ∀ x w, F w → Twin a (fun r B => F r.2 ∧ Φ r.2 ≤ B) (H x w) (H' x w) (Φ w)) (p : Prog Q R α) {w} (fine : F w) :
    Twin a (fun r B => Φ r.2 ≤ B) (p.serve H w) (p.serve H' w) (Φ w) := by
  induction p generalizing w with
  | ret x => exact .ret le_rfl le_rfl
  | draw l k ih => exact .draw (renyi_self ha l).le (one_mul _).le fun b _ => ih b fine
  | ask x k ih => exact (step x w fine).bind fun r B m => (ih r.1 m.1).up m.2
theorem twin_trials (ha : 1 < a) {β : Type} {one one' : Prog Q R (Option β)} {w : ℝ≥0∞} (w1 : 1 ≤ w) (h : ∀ B, Twin a (fun _ B' => B ≤ B') one one' (w * B)) (left count : ℕ) :
    Twin a (fun _ B' => B ≤ B') (trials one left count) (trials one' left count) (w ^ left * B) := by
  induction left generalizing count with
  | zero => exact .ret le_rfl (by simp)
  | succ left ih =>
    rw [pow_succ', mul_assoc]
    refine (h _).bind fun y B' e => ?_
    cases y with
    | none => exact (ih _).up e
    | some y => exact .ret ((le_mul_of_one_le_left' (one_le_pow₀ w1)).trans e) le_rfl

theorem twin_trial (ha : 1 < a) (mask : renyi a T.mask testMask ≤ w₁) (coin : ∀ y z, renyi a (T.keeps y z) (keeps y z) ≤ w₂) (g b s o x) :
    Twin a (fun _ B' => B ≤ B') (T.trial (Γ := Γ) g b s o x) (Tester.exact.trial g b s o x) (w₁ * w₂ * B) := by
  rw [mul_assoc]
  exact (Twin.sample (P := fun _ B' => B' = w₂ * B) mask fun _ => rfl).bind fun y _ e => e ▸
    (Twin.same (P := fun _ B' => B' = w₂ * B) ha _ fun _ => rfl).bind fun G _ e => e ▸
      (Twin.sample (P := fun _ B' => B' = B) (coin ..) fun _ => rfl).bind fun _ _ e => .ret e.ge le_rfl
theorem twin_prove (ha : 1 < a) (mask : renyi a T.mask testMask ≤ w₁) (coin : ∀ y z, renyi a (T.keeps y z) (keeps y z) ≤ w₂) (m : Made) (id : Sid) (s : FullClaim Γ) (r : ℤ) :
    Twin a (fun _ B' => B ≤ B') (T.prove m id i s r) (Tester.exact.prove m id i s r) ((w₁ * w₂) ^ 4096 * B) := by
  have one : 1 ≤ w₁ * w₂ := one_le_mul ((one_le_renyi ha ..).trans mask) ((one_le_renyi ha ..).trans (coin 0 0))
  simp only [Tester.prove]
  generalize (4096 : ℕ) = n
  have no {β : Type} {x : β} : Twin a (fun _ B' => B ≤ B') (pure x : Code₃ Γ β) (pure x) ((w₁ * w₂) ^ n * B) := .ret le_rfl (le_mul_of_one_le_left' (one_le_pow₀ one))
  exact twin_elim no fun g => twin_elim no fun y => (twin_trials ha one (fun B => twin_trial ha mask coin ..) ..).bind fun y B' e => .same ha _ fun _ => e
/-- What the proof reads of the draws of a test. -/
structure Close (Γ : Setting) (T : Tester) (a : ℝ) (W : ℝ≥0∞) : Prop where
  (order : 1 < a) (all : 1 ≤ W)
  prove : ∀ (i : Party Γ.ρ) m id s r, Twin a (fun _ B => 1 ≤ B) (T.prove m id i s r) (Tester.exact.prove m id i s r) W
namespace Close
variable {W : ℝ≥0∞} (h : Close Γ T a W)
include h
theorem low (y) (s : Low S) : renyi a (low T bad i os y s) (low .exact bad i os y s) ≤ W ^ (posting y).toNat := by
  have same (e : T.argue i os y s.1 = Tester.exact.argue i os y s.1) : renyi a (Redraw.low T bad i os y s) (Redraw.low .exact bad i os y s) ≤ W ^ (posting y).toNat := by
    rw [Redraw.low, Redraw.low, under, under, e]; exact (renyi_self h.order _).trans_le (one_le_pow₀ h.all)
  rcases y with (y | y) | y | y <;> try exact same rfl
  cases y <;> try exact same rfl
  rename_i r c radius mine
  refine (renyi_map h.order ..).trans (Twin.law h.order (.map ?_) ..)
  simp only [posting, Bool.toNat_true, pow_one]
  cases s.1.1.2 r.1 with
  | none => exact .ret h.all le_rfl
  | some m => exact (h.prove ..).via h.order _
theorem mid (pair marked x) (s : Mid S) : renyi a (mid T bad i os pair marked x s) (mid .exact bad i os pair marked x s) ≤ W ^ (asking x).toNat :=
  (renyi_map h.order ..).trans (law_hosts h.order h.all h.low (by simpa only [one_mul] using Trials.adapt_calls x s.1) _)
end Close

/-! ## Steps -/
def askingLeft (y : ((Bytes ⊕ Ora Γ) ⊕ Ask Γ) ⊕ (Σ _ : Slot Γ, Use Γ.R)) : Bool := y.elim asking fun _ => false
theorem operating_calls {k : Public} (x : Op Γ) (s : Vault Γ × Seen) : (operating i k x s).Calls askingLeft (1 * (Trials.proving x).toNat) := by
  obtain ⟨s, t⟩ := s
  have l {β : Type} {p : Calls Γ β} {c} (h : p.Calls asking c) : (onOracles p : Both Γ β).Calls askingLeft c :=
    (Prog.Calls.via (k := 1) (fun y => by rw [one_mul]; exact Prog.Calls.call _) h).mono (one_mul _).le
  have a {y : Ask Γ} (h : asking (.inr y) = false) : (ask y).Calls asking 0 := Prog.Calls.call_zero (R := Two (Hashes Γ) Ask.Ans) h 0
  have o (z : Ora Γ) : (ora z).Calls asking 0 := Prog.Calls.call_zero (R := Two (Hashes Γ) Ask.Ans) rfl 0
  have u (id n y) : (use i id n y).Calls askingLeft 0 := Prog.Calls.call_zero (R := Two (Two (Hashes Γ) Ask.Ans) fun y : Σ _ : Slot Γ, Use Γ.R => y.2.Ans) rfl 0
  cases x with
  | join id S B =>
    refine calls_then (l (a rfl)) fun _ => ?_
    split
    exacts [calls_then (Prog.Calls.each (a := 0) fun _ => u ..) fun _ => calls_then (l (a rfl)) fun _ => trivial, trivial]
  | commit id S B b =>
    refine .sample_bind fun _ => calls_then (l (o _)) fun _ => calls_then (l (a rfl)) fun _ => calls_then (Prog.Calls.each (a := 0) fun _ => ?_) fun _ => trivial
    split
    exacts [calls_then (u ..) fun _ => calls_then (l (o _)) fun _ => trivial, trivial]
  | score id S B n c => exact calls_then (l (a rfl)) fun _ => by split; exacts [(u ..).map, trivial]
  | prove id n ct x o' => exact l (calls_then (a rfl) fun _ => (Prog.Calls.call_one (R := Two (Hashes Γ) Ask.Ans) _).map)
  | respond id S n ct label => exact calls_then (l (Prog.Calls.map (calls_members fun l => o (.mask (s.pair l) label)))) fun _ => trivial
  | _ => exact (l (Trials.operate_calls ..)).map
variable {U : Finset Sid} {J : Finset (Sid × Order Γ)} {run : ℕ} {W : ℝ≥0∞}
theorem twin_inside (h : Close Γ T a W) (hU : ∀ id, id ∈ U) {marked x} {s : State₂ Γ} (kept : Trials.Kept J s.1.2.1) (room : ∀ id S B, x = .inr (.join id S B) → (id, B) ∈ J) (t : Seen × Low S) :
    Twin a (fun r B' => (Trials.Kept J r.1.2.1.2.1 ∧ spent U s.1.2.1 + cost s.1.2.1 x ≤ spent U r.1.2.1.2.1) ∧ B ≤ B') (inside T bad i os run (marked, x, s) t)
      (inside .exact bad i os run (marked, x, s) t) (W ^ cost s.1.2.1 x * B) := by
  simp only [inside]
  exact .map (Twin.hosts (o := askingLeft) h.order h.all (twin_drawing h.order (h.mid _ _)) (by simpa only [one_mul] using Prog.Calls.serve operating_calls (Trials.control_calls x) _)
    (Trials.leaves_serve_fst (Trials.control_leaves hU kept room) _ _) _)
theorem twin_outer (h : Close Γ T a W) (hU : ∀ id, id ∈ U) {x} {s : State₂ Γ} (kept : Trials.Kept J s.1.2.1) (room : ∀ id S B, x = .inr (.list id S B) → (id, B) ∈ J) (t : Seen × Low S) :
    Twin a (fun r B' => (Trials.Kept J r.1.2.1.2.1 ∧ spent U s.1.2.1 + cost₂ s.1.2.1 x ≤ spent U r.1.2.1.2.1) ∧ B ≤ B') ((outer i x s).serve (outside T bad i os run) t)
      ((outer i x s).serve (outside .exact bad i os run) t) (W ^ cost₂ s.1.2.1 x * B) := by
  have pool (id y B) : Twin a (fun r B' => r.1.2.1 = s.1 ∧ B ≤ B') ((Trials.poolStep i s id y).serve (fun y => outside T bad i os run (.inl y)) t)
      ((Trials.poolStep i s id y).serve (fun y => outside .exact bad i os run (.inl y)) t) (W ^ 0 * B) :=
    Twin.hosts (o := posting) h.order h.all (fun y m B => .map (.sample (h.low ..) fun _ => le_rfl)) (Trials.pool_calls ..) (Trials.pool_leaves ..) t
  have pool' (id y) := (pool id y B).imp (P' := fun r B' => (Trials.Kept J r.1.2.1.2.1 ∧ spent U s.1.2.1 + 0 ≤ spent U r.1.2.1.2.1) ∧ B ≤ B') fun r _ e => ⟨by rw [e.1]; exact ⟨kept, le_rfl⟩, e.2⟩
  simp only [Trials.poolStep] at pool pool'
  rcases x with x | x
  · simp only [outer, serve_map, serve_call]
    exact .map (twin_inside (x := .inl x) h hU kept nofun t)
  cases x
  case list id S B' =>
    simp only [outer]
    split
    · exact .ret ⟨⟨kept, le_rfl⟩, le_rfl⟩ (le_mul_of_one_le_left' (one_le_pow₀ h.all))
    · simp only [serve_map, serve_call]
      exact .map (twin_inside (x := .inr (.join id S B')) h hU kept (fun _ _ _ e => by cases e; exact room _ _ _ rfl) t)
  case ready id =>
    simp only [outer, serve_seq, serve_map, serve_call, serve_via]
    refine (pool id _ _).bind fun r B' e => (Twin.map ((twin_inside (B := B) (U := U) (J := J) h hU (x := .inr (.ready id)) (s := r.1.2) (e.1 ▸ kept) nofun _).imp fun y _ m => ?_)).up ?_
    · rw [e.1] at m; exact m
    · simpa [cost] using e.2
  all_goals simp only [outer, serve_map, serve_call, serve_via]
  case toss | link | check => exact pool' ..
  case commit id b => exact .map (twin_inside (x := .inr (.commit id b)) h hU kept nofun t)
  case reveal id b e => exact .map (twin_inside (x := .inr (.reveal id b e)) h hU kept nofun t)
  case score id b e => exact .map (twin_inside (x := .inr (.score id b e)) h hU kept nofun t)
  case prove id b k sum path seeds os => exact .map (twin_inside (x := .inr (.prove id b k sum path seeds os)) h hU kept nofun t)
  case answer id b ls marked => exact .map (twin_inside (x := .inr (.answer id b ls)) h hU kept nofun t)

/-! ## Moves -/
variable {C : Finset (Party Γ.ρ)} {Qa Qs Qt : ℕ}
def Fine (C : Finset (Party Γ.ρ)) (Qa : ℕ) (w : Scene S) : Prop :=
  (∀ i ∈ C, w.log.Corrupt i) ∧ ∑ p ∈ asked w.log, p.2.size ≤ Qa ∧ ∀ i ∉ C, Trials.Kept (asked w.log) (w.state i).1.1.1.2.1
def tests (C : Finset (Party Γ.ρ)) (U : Finset Sid) (L : Party Γ.ρ → Ledger Γ) : ℕ := ∑ i ∈ univ \ C, spent U (L i)
theorem tests_le (h : Γ.Tests C Qa Qt) (pos : 0 < Qa) (cap : ∑ p ∈ J, p.2.size ≤ Qa) {L : Party Γ.ρ → Ledger Γ} (kept : ∀ i ∉ C, Trials.Kept J (L i)) : tests C U L ≤ Qt := by
  have card : #(univ \ C) = Γ.ρ.N - #C := by rw [card_univ_diff, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos (Γ.ρ.N - #C) with z | p
  · rw [tests, card_eq_zero.1 (card.trans z), sum_empty]; exact Nat.zero_le _
  refine Nat.le_of_mul_le_mul_left (c := (Γ.ρ.N - #C) * Qa) ?_ (Nat.mul_pos p pos)
  rw [tests, mul_sum]
  refine (sum_le_card_nsmul _ _ (Qt * Qa) fun i hi => Trials.spent_le (kept i (mem_sdiff.1 hi).2) h cap).trans_eq ?_
  rw [card, smul_eq_mul]; ring
theorem tests_update (hi : i ∉ C) (L : Party Γ.ρ → Ledger Γ) {l c} (e : spent U (L i) + c ≤ spent U l) : tests C U L + c ≤ tests C U (update L i l) := by
  have mem : i ∈ univ \ C := mem_sdiff.2 ⟨mem_univ _, hi⟩
  simp only [tests]
  rw [← add_sum_erase _ _ mem, ← add_sum_erase _ _ mem, add_right_comm, update_self]
  exact add_le_add e (sum_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]).le
theorem twin_move (h : Close Γ T a W) (hU : ∀ id, id ∈ U) (few : Γ.Tests C Qa Qt) (x) (w : Scene S) (fine : Fine C Qa w) :
    Twin a (fun r B => Fine C Qa r.2 ∧ W ^ (Qt - tests C U fun i => (r.2.state i).1.1.1.2.1) ≤ B) (hosting T Qa Qs x w) (hosting .exact Qa Qs x w) (W ^ (Qt - tests C U fun i => (w.state i).1.1.1.2.1)) := by
  cases x with
  | oracle x => exact .map (.same h.order _ fun _ => ⟨fine, le_rfl⟩)
  | corrupt => exact .ret ⟨fine, le_rfl⟩ le_rfl
  | ideal c x =>
    simp only [hosting]; split
    exacts [.map (.same h.order _ fun _ => ⟨fine, le_rfl⟩), .ret ⟨fine, le_rfl⟩ le_rfl]
  | step i run x =>
    simp only [hosting]; split
    swap; · exact .ret ⟨fine, le_rfl⟩ le_rfl
    rename_i may
    have hi : i ∉ C := fun m => may.1 (fine.1 i m)
    obtain ⟨J, sub, new, cap, ins⟩ := asked_add w.log i run x fine.2.1 may.2.1
    set L := fun i => (w.state i).1.1.1.2.1
    set c := cost₂ (L i) (x.map _root_.id (·.1))
    have room : c = 0 ∨ tests C U L + c ≤ Qt := (Trials.pending_pos (x := x.map _root_.id (·.1)) (fine.2.2 i hi) fine.2.1).imp _root_.id fun ⟨one, pos⟩ => by
      obtain ⟨l, kept, more⟩ : ∃ l, Trials.Kept (asked w.log) l ∧ spent U (L i) + 1 ≤ spent U l := by
        unfold cost₂ at one
        split at one
        · obtain ⟨p, e, ⟨_, _, _, m⟩, -⟩ := of_not_not fun n => by rw [if_neg n] at one; cases one
          exact ⟨_, Trials.staged (s := .used) hU (fine.2.2 i hi) e ((fine.2.2 i hi _ p e).2.2 _ (by rw [m]; nofun)) (.inr ⟨rfl, by rw [m]; exact not_false, trivial⟩)⟩
        · cases one
      rw [show c = 1 from one]
      exact (tests_update hi L more).trans (tests_le few pos fine.2.1 fun j hj => by
        by_cases q : j = i
        · subst q; rwa [update_self]
        · rw [update_of_ne q]; exact fine.2.2 j hj)
    refine (Twin.map ((twin_outer (B := W ^ (Qt - tests C U L - c)) h hU (kept_mono (fine.2.2 i hi) sub) ins _).imp fun r B m =>
      ⟨⟨fun j hj => List.mem_cons_of_mem _ (fine.1 j hj), (new ..).symm ▸ cap, fun j hj => ?_⟩, ?_⟩)).up (by rw [← pow_add]; exact pow_le_pow_right₀ h.all (show c + _ ≤ _ by omega))
    · dsimp only
      rw [new]
      by_cases q : j = i
      · subst q; simpa only [update_self] using m.1.1
      · rw [update_of_ne q]; exact kept_mono (fine.2.2 j hj) sub
    · refine le_trans (pow_le_pow_right₀ h.all ?_) m.2
      have : tests C U L + c ≤ _ := tests_update hi L m.1.2
      rw [show (fun j => (update w.state i ((r.1.2, r.2.2.1.1), r.2.1) j).1.1.1.2.1) = update L i r.1.2.1.2.1 from funext fun j => by
        by_cases q : j = i
        · subst q; simp only [update_self]
        · simp only [update_of_ne q, L]]
      omega
theorem twin_play (h : Close Γ T a W) (few : Γ.Tests C Qa Qt) (p) {w : Scene S} (fine : Fine C Qa w) : Twin a (fun _ B => 1 ≤ B) (play T Qa Qs p w) (play .exact Qa Qs p w) (W ^ Qt) := by
  obtain ⟨U, hU⟩ : ∃ U : Finset Sid, ∀ id, id ∈ U := ⟨univ, mem_univ⟩
  have run := twin_moves (H := hosting T Qa Qs) (H' := hosting .exact Qa Qs) (F := Fine C Qa) (Φ := fun w => W ^ (Qt - tests C U fun i => (w.state i).1.1.1.2.1)) h.order
    (twin_move h hU few) p fine
  refine Twin.bind (run.up (pow_le_pow_right₀ h.all (Nat.sub_le Qt _))) fun r B e => ?_
  exact .same h.order (sample (verdict Qa Qs r.1 r.2)) fun _ => (one_le_pow₀ h.all).trans e
theorem twin_first (ha : 1 < a) {β : Type} (l : PMF β) {f f' : β → Prog Q R α} {P} (e : ∀ b, Twin a P (f b) (f' b) B) : Twin a P (sample l >>= f) (sample l >>= f') B :=
  .draw (renyi_self ha l).le (one_mul _).le fun b _ => e b
theorem twin_env (h : Close Γ T a W) (few : Γ.Tests C Qa Qt) (A : Adversary (argued Γ S).scheme (Forgery (types Γ))) (x : Rho × Mat) :
    Twin a (fun _ B => 1 ≤ B) (env T C Qa Qs A x) (env .exact C Qa Qs A x) (W ^ Qt) := by
  simp only [env, whole]
  refine .map (Twin.serve (P := fun _ B => 1 ≤ B) h.order (twin_first h.order _ fun _ => twin_first h.order _ fun _ => twin_first h.order _ fun _ => twin_first h.order _ fun _ => ?_) cap _)
  exact twin_play h few _ ⟨fun l hl => List.mem_map_of_mem (mem_toList.2 hl), by simp [asked, Below.joins], fun _ _ _ _ e => by cases e⟩

end Glaze.Game.Joined.Redraw
