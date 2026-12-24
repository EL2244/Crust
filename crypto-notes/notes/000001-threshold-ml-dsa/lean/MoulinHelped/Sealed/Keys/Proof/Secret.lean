import MoulinHelped.Sealed.Keys.Secret
import MoulinHelped.Sealed.Keys.Main
import MoulinHelped.LateNames.Light.Proof
import MoulinHelped.Sealed.Proof.Secret
/-! # Keys and shares: the five steps that read the output, and the claims -/
noncomputable section
namespace MoulinHelped.Sealed.Keys
open MoulinMajority
open Classical Function Common Common.Threshold Common.Hop Shared.Games Moulin Moulin.Proof
open MoulinHelped.Approvals (pubs)
open Moulin.Proof.Box (Ora X Finds)
variable {G : Setup} {W : Wire G}

def Seats.Keeps (s : Seats W) (i : Party G) (k : KeyInfo) (P : Vals → Prop) : Prop := ¬ s.log.Corrupt i ∧ ∃ y ∈ (s.desk i).records, y.1 = k ∧ P y.2.1
def sighted : Guess G → Seats W → X Bool
  | .key k x, s => .ask (Ora.a k.rho) fun A => .ret (decide ((Stored s.log k ∧ Finds A k.t x) ∧ Budget s.log ∧ Capped s.log))
  | .modP i k x, s => pure (decide (s.Keeps i k (fun v => x = both fun c => (v c).1) ∧ Budget s.log ∧ Capped s.log))
  | .modQ i k x, s => pure (decide (s.Keeps i k (fun v => ∀ c, x c = (v c).2) ∧ Budget s.log ∧ Capped s.log))
def naming (G : Setup) : Pick G (Guess G) := fun same a d l => a.win (d.place same l)
theorem sighted_opens (A) : exposure W A ≤ (keyed G).chance ((worldBy W sighted).run A) := by
  refine opens_by _ (fun g a c s e st => ?_) A
  have k {i k P} (h : Keeps c i k P) : s.Keeps i k P := ⟨e ▸ h.1, st i ▸ h.2⟩
  cases a with
  | key k x => exact pure_le fun u => e ▸ u
  | modP i _ x => exact pure_le fun u => ⟨k u.1, e ▸ u.2⟩
  | modQ i _ x => exact pure_le fun u => ⟨k u.1, e ▸ u.2⟩
theorem sighted_lost (o : (z : Ora) → z.Ans) (a : Guess G) (s : Seats W) (b : ¬ (Budget s.log ∧ Capped s.log)) : fixed o (sighted a s) true = 0 := by
  cases a <;> exact PMF.pure_apply_of_ne _ _ fun u => b (of_decide_eq_true u.symm).2
/-- A share with the public part k stands at its place. -/
theorem at_place {d : Dict G} {z : GameState G} (t : d.stored = z.2.stored.map (·.2.1)) {i k j} (m : (j, k) ∈ pubs z) (hj : ∀ j' ∈ i, j = j') :
    ∃ y ∈ z.2.stored[d.place true (pubs z) i k]?, y.2.1 = k ∧ ∀ j' ∈ i, y.1 = j' := by
  have st : k ∈ d.stored := by rw [t]; obtain ⟨y, my, e⟩ := List.mem_map.1 m; exact List.mem_map.2 ⟨y, my, congrArg Prod.snd e⟩
  have lt := List.findIdx_lt_length_of_exists (p := fun x => decide (x.2 = d.key true k ∧ ∀ j ∈ i, x.1 = j)) ⟨_, m, decide_eq_true ⟨rfl, hj⟩⟩
  have ox := of_decide_eq_true (List.findIdx_getElem (w := lt))
  rw [Dict.place, if_pos st]
  generalize (pubs z).findIdx _ = no at lt ox ⊢
  have lt' : no < z.2.stored.length := lt.trans_eq (List.length_map _)
  rw [show (pubs z)[no] = (z.2.stored[no].1, z.2.stored[no].2.1) from List.getElem_map _] at ox
  exact ⟨_, List.getElem?_eq_getElem lt', ox⟩
theorem kept_at {w : Core.Both W} {m} (J : w.Inv m) {i k P} (h : w.S.Keeps i k P) : ∃ y ∈ w.z.2.stored[w.d.place true (pubs w.z) (some i) k]?, P y.2.2 := by
  obtain ⟨c, y, my, rfl, p⟩ := h
  have hi : i ∉ G.corrupt := fun u => c (J.static.log ▸ (J.static.bad i).2 u)
  obtain ⟨x, mx⟩ := Core.record_low J hi my
  obtain ⟨z, e, e₁, e₂⟩ := at_place (i := some i) J.static.tidy.stored (List.mem_map.2 ⟨_, mx, rfl⟩) (fun _ u => Option.some.inj u)
  obtain ⟨j, k, v⟩ := z
  cases e₁; cases e₂ i rfl
  exact ⟨_, e, (J.stores.game _ hi y my).2 v (List.mem_of_getElem? e) ▸ p⟩
theorem sighted_ends (o : (z : Ora) → z.Ans) (a : Guess G) (w : Core.Both W) (m) (J : w.Inv m) :
    fixed o (sighted a w.S) true ≤ fixed o (KeyOnly.stock true true (naming G true a w.d (pubs w.z)) w.z.2) true := by
  cases a with
  | key k x =>
    by_cases s : Stored w.S.log k
    swap; · exact (PMF.pure_apply_of_ne _ _ fun u => s (of_decide_eq_true u.symm).1.1).trans_le zero_le
    obtain ⟨j, mj⟩ := Core.stored_low J s
    obtain ⟨⟨_, _, _⟩, e, rfl, -⟩ := at_place (i := none) J.static.tidy.stored mj nofun
    simp only [naming, Guess.win, KeyOnly.stock, adversaryWins, Option.mem_def.1 e, Option.elim, KeyOnly.Counts, decide_true, Bool.and_true]
    exact pure_le (·.1.2)
  | modP i k x =>
    simp only [naming, Guess.win, KeyOnly.stock, adversaryWins, KeyOnly.Counts, decide_true, Bool.and_true]
    exact pure_le fun u => kept_at J u.1
  | modQ i k x =>
    simp only [naming, Guess.win, KeyOnly.stock, adversaryWins, KeyOnly.Counts, decide_true, Bool.and_true]
    exact pure_le fun u => kept_at J u.1
open Core.Numbers in
theorem sighted_same (d σ d' σ') (h : Core.Numbers.Paired (G := G) d σ d' σ') (a : Guess G) :
    KeyOnly.stock true true (naming G true a d (σ.1.2.stored.map fun y => (y.1, y.2.1))) σ.1.2 =
      KeyOnly.stock true true (naming G false a d' (σ'.1.2.stored.map fun y => (y.1, y.2.1))) σ'.1.2 := by
  have F := h.ds.fair
  have e : d.place true (σ.1.2.stored.map fun y => (y.1, y.2.1)) = d'.place false (σ'.1.2.stored.map fun y => (y.1, y.2.1)) := by
    funext i k
    rw [Dict.place, Dict.place, h.stored']; split_ifs with m
    · rw [List.findIdx_map, List.findIdx_map]
      exact rel_findIdx h.sr.stored fun a b v => decide_eq_decide.2 (and_congr (F.iff _ _ _ _ v.2.1 (h.key m)).1 (by rw [show a.1 = b.1 from v.1]))
    · rw [List.length_map, List.length_map, h.sr.stored.length_eq]
  rw [naming, naming, e]
  generalize d'.place false _ = pl
  have two (n : ℕ) := rel_get h.sr.stored n
  cases a with
  | key k x =>
    simp only [Guess.win, KeyOnly.stock, adversaryWins]; congr 1
    have := two (pl none k); revert this
    rcases σ.1.2.stored[pl none k]? with _ | ⟨j, l, x⟩ <;> rcases σ'.1.2.stored[pl none k]? with _ | ⟨j', l', x'⟩ <;> rintro ⟨⟩
    · rfl
    rename_i v; obtain ⟨-, e₁, e₂⟩ := F.same _ _ v.2.1
    simp only [Option.elim] at e₁ e₂ ⊢; rw [e₁, e₂]
  | modP i k x =>
    simp only [Guess.win, KeyOnly.stock, adversaryWins]; congr 1
    have := two (pl (some i) k); revert this
    rcases σ.1.2.stored[pl (some i) k]? with _ | y <;> rcases σ'.1.2.stored[pl (some i) k]? with _ | y' <;> rintro ⟨⟩
    · rfl
    rename_i v; simp only [Option.mem_def, Option.some.injEq, exists_eq_left', show y.2.2 = y'.2.2 from v.2.2]
  | modQ i k x =>
    simp only [Guess.win, KeyOnly.stock, adversaryWins]; congr 1
    have := two (pl (some i) k); revert this
    rcases σ.1.2.stored[pl (some i) k]? with _ | y <;> rcases σ'.1.2.stored[pl (some i) k]? with _ | y' <;> rintro ⟨⟩
    · rfl
    rename_i v; simp only [Option.mem_def, Option.some.injEq, exists_eq_left', show y.2.2 = y'.2.2 from v.2.2]
theorem secret_ends {M A} (room : Room G M) (hM : Common.Sends Threshold.Move.isOracle A M) :
    Outcome (W := W) (exposure W A) sighted (naming G) (KeyOnly.stock true true) A :=
  ⟨sighted_opens A, guarded_by A, Core.books_by sighted_lost sighted_ends sighted_same room hM, Naming.names_by G _, game_by _ _ A⟩

/-! ## A guess gives no forgery to pass on -/
open Silent in
theorem first_term_zero (κ : ℕ) (A : Threshold.Adversary (layered W) (Guess G)) :
    World.rom.nma65 true (KeyOnly.forger G.caps (KeyOnly.innerLate G true κ ((exposing W).run A))) = 0 := by
  have silent (i) : Leaves NF ((exposing W).run A i) := by
    refine lrun _ A (P := fun _ => True) (fun i => lall _) (fun a s _ => ?_) i
    refine lmapfst _ (lserve (P := NF) _ _ _ (lany _ fun y => ?_))
    show NF (a.win _)
    cases a <;> intro a b c h <;> cases h
  generalize (exposing W).run A = B at silent
  have h (i) : Leaves (fun r : Box.Output => r.forgery = none) (KeyOnly.innerLate G true κ B i) := by
    unfold KeyOnly.innerLate
    refine lrun _ _ (P := fun r : Box.Output => r.forgery = none) (fun i => ?_) (fun o s h => ?_) i
    · refine lrun (simulatorLate G) _ (P := NF) (fun i => ?_) (fun o (s : GameState G) h => lvia _ _ (simLast o s.2 h)) i
      refine lb (silent i) fun o h => ?_
      show NF (KeyOnly.trim true o)
      unfold KeyOnly.trim; split_ifs
      · exact h
      · intro a b c h; cases h
    · show Option.bind o.forgery _ = none
      rw [h]; rfl
  generalize KeyOnly.innerLate G true κ B = C at h ⊢
  have h' := forger_default G.caps C h
  generalize KeyOnly.forger G.caps C = F at h' ⊢
  exact nma_zero F h'
theorem bound_finder (A : Threshold.Adversary (layered W) (Guess G)) {P : ℕ} {e : ℝ} (e0 : 0 ≤ e) {r : ℕ → ℝ}
    (h : ∀ κ, KeyOnly.recover (KeyOnly.finder G.caps (KeyOnly.innerLate G true κ ((exposing W).run A))) ≤ r κ) :
    KeyOnly.boundLate G true ((exposing W).run A) P e ≤ P / 2 ^ 183 + loss G fun κ => r κ + e := by
  unfold KeyOnly.boundLate loss
  refine add_le_add le_rfl <| add_le_add le_rfl (Finset.sum_le_sum fun κ _ => add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ?_ ?_ (by norm_num)) (by norm_num)) le_rfl)
  · exact add_nonneg (add_nonneg (KeyOnly.nma_nonneg _) (KeyOnly.recover_nonneg _)) e0
  · exact add_le_add ((add_le_add ((Forms.nma_eq _).trans (first_term_zero κ A)).le (h κ)).trans_eq (zero_add _)) le_rfl

/-! ## The claims -/
theorem secretCounted : SecretCounted := fun G _ _ _ _ hG hA hM =>
  ⟨(counted_by (pick := naming G) hG hA hM).1, (counted_by (pick := naming G) hG hA hM).2, tests_by (pick := naming G) hG hM⟩
theorem secret_holds : Secret := fun G W n M pre A ⟨room, s, c⟩ a m => by
  intro _
  have k := secretCounted G W n M A room.1 a m
  have u := near_by (ten Core.toBooks) room (steps_le room s) (mono_counted n) (collide_counted _ _ (by positivity)) ((tools.meets _ _ _ _ _).1 A n a) m (secret_ends room m)
  rw [show rootTerm (.counted n) G (own G M) M = 0 by simp only [rootTerm, Gains.counted, mul_zero, add_zero], Near, add_zero] at u
  refine ((Real.sqrt_le_sqrt_iff (add_nonneg (chance_nonneg ..) (added_nonneg ..))).1 u).trans (add_le_add ?_ le_rfl)
  have e0 (a b : ℕ) : (0 : ℝ) ≤ fixedPoint a b := by unfold fixedPoint; positivity
  exact (LateNames.secret.1 G _ _ _ _ ⟨room.1, s, c, k.1, k.2.1⟩ k.2.2 true).1.trans (bound_finder (e := fixedPoint (n + own G M) (moves M)) _ (e0 _ _) fun _ => Forms.recover_le _ pre)
theorem near_bound {n d k M} {A : Quantum.Attacker _ (Threshold.Move (layered W)) Threshold.Move.Reply (Guess G)} (f : Fits G (n + d + k) M)
    (caps : A.Caps Threshold.Move.isOracle 1 n d k) (m : Common.Sends Threshold.Move.isOracle A.shadow M) :
    let N := moves M + 2; let v := Gains.quantum n d k; let c := own G M
    Near (exposure W A.shadow) (KeyOnly.boundLate G true ((exposing W).run A.shadow) M (v.search 1 (c + 4096 * N) (1 / 2 ^ 512))) (rootTerm v G c M) (addedTerm v G c M) := by
  obtain ⟨room, hs, hn⟩ := f
  intro N v c
  have hv := (tools.meets _ _ _ _ Threshold.Move.isOracle).2 A n d k caps
  refine near_up (near_by (ten Core.toBooks) room (steps_le room hs) (mono_quantum n d k) (collide_quantum _ _ _ _ (by positivity)) hv m (secret_ends room m)) le_rfl
    (add_le_add ?_ le_rfl)
  obtain ⟨hv', hS⟩ := unlayer_passes (W := W) (pick := naming G) room.1 m
  replace hv' : (v.under (max · 1) c).Bounds Move.isOra _ := hv' _ hv
  replace hn : n + d + k + c ≤ 2 ^ 258 := hn
  clear_value c
  refine (KeyOnly.wins_ofLate room.1 hs.1 hs.2.1 hs.2.2.1 (hs.2.2.2.trans (by norm_num)) _ _ hv' hS (tests_by room.1 m)
    (e := v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) (fun j hj => ?_) (fun j hj => ⟨?_, ?_, ?_⟩) true).1
  · simp only [Gains.under, max_self, one_mul]
    exact search_le n d k (by positivity) (by omega)
  · simp only [Gains.under, max_self, v]; simp only [Gains.quantum]; unfold Moulin.Proof.Chain.eCell; positivity
  · have := KeyOnly.fresh_small (n := 1 * n + (j + c + 1 * k)) (by omega) hs.2.2.1
    simp only [Gains.under, max_self, one_mul c, v]; simp only [Gains.quantum]; exact_mod_cast this
  · simp only [Gains.under, max_self]; exact le_rfl
theorem secretQuantum : SecretQuantum := fun _ _ _ _ _ _ pre _ f caps m =>
  near_up (near_bound f caps m) le_rfl (add_le_add (bound_finder _ (sq_nonneg _) fun _ => Forms.recover_le _ pre) le_rfl)
theorem byFinder : SecretQuantumByFinder := fun _ _ _ _ _ _ _ f caps m =>
  near_up (near_bound f caps m) le_rfl (add_le_add (bound_finder _ (sq_nonneg _) fun _ => le_rfl) le_rfl)
theorem secretPointwise : SecretPointwise := fun G W => ⟨(pointwise G W).1, unlayer_profile (pick := naming G), fun M A hG hM =>
  unlayer_own (pick := naming G) (o := 1) (m := 0) hG _ (fun _ => le_rfl) (fun x w => by simpa using w) hM (by
    have := fee_le G M; have : fee G 1 (3 * 0) 0 0 * M ≤ fee G 1 0 1 0 * M := Nat.mul_le_mul_right _ (by unfold fee; omega); omega)⟩
def guessed (W : Wire G) : Goal (layered W) (Guess G) := fun a g => do pure ((← found a g) ∧ Budget g.log ∧ Capped g.log)
theorem secretBorne : SecretBorne := fun G W e e' A hG few => by
  have := countable_oracle (G := G)
  rw [adv_eq', show exposure W A = _ from adv_eq' (guessed W) A]
  refine on_le _ (fun _ c c' => c = c' ∧ Steady c) (fun g F F' h => avg_le_avg fun y m => h _ _ _ ⟨rfl, steady_start.support g y m⟩)
    (fun g x c c' F F' ⟨u, s⟩ h => u ▸ avg_le_avg fun y m => h _ _ _ ⟨rfl, (steady_step hG x s).support g y m⟩) (fun g f c c' ⟨u, s⟩ => ?_) A
  subst u
  simp only [guessed, _root_.map_bind, map_pure, fixed_bind, fixed_pure, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun b => mul_le_mul' le_rfl ?_
  by_cases v : b ∧ Forked c.log e e' ∧ Capped c.log
  · simp [v.1, v.2.1, v.2.2, budget_of hG few s v.2.1]
  · simp [v]
theorem secretLight : SecretLight := fun G κ B _ ok => ⟨(Forms.nma_same _ _ fun _ =>
  (((LightSimulator.servesLate G ok).2 κ true).2.1 B _).bind fun _ => .refl _).symm,
  (recover_tables fun k σ h s _ => ((LightSimulator.servesLate G ok).2 κ true).2.1 B k σ h s).symm⟩

/-! ## A stored sharing is kept -/
theorem desk_stores (i) (q : Desk G) (x) : Pay (fun _ => 0) (q.step i W x) 0 fun y =>
    q.records ⊆ y.2.records ∧ ∀ k ∈ y.1.stored, ∃ r ∈ y.2.records, r.1 = k := by
  have still {y : Said G} {d : Desk G} (a : y.stored = none) (b : d.records = q.records) :
    q.records ⊆ (y, d).2.records ∧ ∀ k ∈ (y, d).1.stored, ∃ r ∈ (y, d).2.records, r.1 = k := ⟨b ▸ List.Subset.refl _, by rw [a]; nofun⟩
  rcases x with x | ⟨p, t, z⟩ | ⟨p, p'⟩ | ⟨p, z⟩
  · cases x <;> exact .ret (still rfl rfl)
  · rw [Desk.step]; split
    swap; · exact .ret (still rfl rfl)
    exact pay_ite (fun _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => .ret (still rfl rfl))
      fun _ => .ret (still rfl rfl)
  · exact .ret (still rfl (by split_ifs <;> rfl))
  · rw [Desk.step]; split
    swap; · exact .ret (still rfl rfl)
    refine Pay.bind (n := 0) (m := 0) (Pay.free _) fun y _ => ?_
    rcases y with _ | ⟨y, b', r⟩
    · exact .ret (still rfl rfl)
    refine .ret ⟨List.subset_append_left .., fun k m => ?_⟩
    obtain ⟨r, rfl, rfl⟩ := Option.map_eq_some_iff.1 m
    exact ⟨r, List.mem_append_right _ (.head _), rfl⟩
def Held (c : Config (layered W)) : Prop := ∀ i run x y l, .step i run x y l ∈ c.log.events → ∀ k ∈ y.stored, Keeps c i k fun _ => True
theorem held_step (x) {c : Config (layered W)} (h : Held c) : Pay (fun _ => 0) ((model W).answer x c) 0 fun y => Held y.2 := by
  cases x with
  | oracle z => exact .map _ ((Pay.free _).mono le_rfl fun _ _ => h)
  | corrupt i => rw [Model.answer, if_neg fun u => u.1]; exact .ret h
  | ideal _ x => rw [Model.answer]; split_ifs; exacts [.map _ ((Pay.free _).mono le_rfl fun _ _ => h), .ret h]
  | step i run x =>
    refine pay_ite (fun u₀ => ?_) fun _ => .ret h
    have k (v) : Pay (fun _ => 0) ((layered W).step i run x v (c.state i)) 0 fun y =>
        (c.state i).2.records ⊆ y.2.2.records ∧ ∀ k ∈ y.1.1.stored, ∃ r ∈ y.2.2.records, r.1 = k :=
      Pay.map _ ((desk_stores (W := W) i (c.state i).2 x).via fun _ => Pay.free _)
    refine Pay.bind (n := 0) (m := 0) (Pay.free _) fun v _ => Pay.bind (n := 0) (m := 0) ((k v).serve (fun _ _ => Pay.free _) _) fun ⟨⟨y, s⟩, _⟩ u => .ret
      fun j r z w l m key e => ?_
    have clean {j} (n : ¬ c.log.Corrupt j) : ¬ (c.log.add (.step i run x y.1 y.2)).Corrupt j := fun m => (List.mem_cons.1 m).elim nofun n
    rcases List.mem_cons.1 m with e' | m
    · obtain ⟨y, l'⟩ := y; cases e'
      obtain ⟨q, a, b⟩ := u.2 key e
      exact ⟨clean u₀.1, q, by simpa only [update_self] using a, b, trivial⟩
    obtain ⟨n, q, a, b⟩ := h j r z w l m key e
    refine ⟨clean n, q, ?_, b⟩
    by_cases e : j = i
    · subst e; simpa only [update_self] using u.1 a
    · rw [← @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e s c.state] at a
      exact a
theorem storedIsKept : StoredIsKept := fun G W α o A y m k ⟨i, run, x, w, l, e, s⟩ => by
  have all (p : Prog (Threshold.Move (layered W)) Threshold.Move.Reply α) (c) (h : Held c) : Pay (fun _ => 0) (p.serve (model W).answer c) 0 fun y => Held y.2 := by
    induction p generalizing c with
    | ret a => exact h
    | draw q k ih => exact fun b _ => ih b c h
    | ask x k ih => exact Pay.bind (n := 0) (m := 0) (held_step x h) fun r u => ih r.1 r.2 u
  have : Pay (fun _ => 0) ((model W).play G.corrupt A) 0 fun y => Held y.2 :=
    Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => all _ _ fun _ _ _ _ _ v => by simp at v
  exact ⟨i, this.support o y m i run x w l e k s⟩

/-! ## The floors of the terms -/
set_option exponentiation.threshold 600
set_option maxRecDepth 8000
theorem added_ge (G : Setup) (n M : ℕ) (hn : 1 ≤ n) : (n : ℝ) / 2 ^ 256 + 2 ^ 17 * M ^ 2 / 2 ^ 256 ≤ addedTerm (.counted n) G (own G M) M := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have c0 : (0 : ℝ) ≤ own G M := Nat.cast_nonneg _
  simp only [addedTerm, Gains.counted, Nat.cast_one, one_mul]
  have xc' : (0 : ℝ) ≤ n + own G M - 1 := by linarith
  have t2 : (n : ℝ) / 2 ^ 256 ≤ (n + own G M) * (1 / 2 ^ 256) := by rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have t1 : (0 : ℝ) ≤ 8 * ((n + own G M) * (secrets G M / 2 ^ 512)) := by positivity
  have t3 : (0 : ℝ) ≤ (n + own G M) * M * (1 / 2 ^ 384) := by positivity
  have t4 : (0 : ℝ) ≤ (n + own G M) * (1 / 2 ^ 384) := by positivity
  have t5 : (0 : ℝ) ≤ 8 * secrets G M ^ 2 / 2 ^ 513 := by positivity
  have t6 : (0 : ℝ) ≤ (n + own G M) * (n + own G M - 1) / 2 * (1 / 2 ^ 512) := by positivity
  have t8 : (0 : ℝ) ≤ M * G.n / 2 ^ 256 := by positivity
  have t9 : (0 : ℝ) ≤ 2 ^ 8 * M ^ 2 * G.n / 2 ^ 512 := by positivity
  have t10 : (0 : ℝ) ≤ M / 2 ^ 183 := by positivity
  generalize (M : ℝ) / 2 ^ 183 = a10 at *
  generalize 8 * (((n : ℝ) + own G M) * (secrets G M / 2 ^ 512)) = a1 at *
  generalize ((n : ℝ) + own G M) * (1 / 2 ^ 256) = a2 at *
  generalize ((n : ℝ) + own G M) * M * (1 / 2 ^ 384) = a3 at *
  generalize ((n : ℝ) + own G M) * (1 / 2 ^ 384) = a4 at *
  generalize 8 * (secrets G M : ℝ) ^ 2 / 2 ^ 513 = a5 at *
  generalize ((n : ℝ) + own G M) * (n + own G M - 1) / 2 * (1 / 2 ^ 512) = a6 at *
  generalize (M : ℝ) * G.n / 2 ^ 256 = a8 at *
  generalize 2 ^ 8 * (M : ℝ) ^ 2 * G.n / 2 ^ 512 = a9 at *
  generalize 2 ^ 17 * (M : ℝ) ^ 2 / 2 ^ 256 = a7 at *
  generalize (n : ℝ) / 2 ^ 256 = a0 at *
  linarith
theorem runs_floor {G : Setup} {M : ℕ} {x : ℕ → ℝ} (room : Room G M) (hn : 256 ≤ G.n) (hx : ∀ κ, 0 ≤ x κ) : (M : ℝ) / 2 ^ 161 ≤ loss G x := by
  have h0 := room.2.1
  rw [min_eq_right hn] at h0
  have h1 : (256 * M : ℝ) ≤ G.maxRuns := by exact_mod_cast h0
  have h2 : (0 : ℝ) ≤ ∑ κ ∈ Finset.range G.maxKeys, (1.07 * x κ ^ (511 / 512 : ℝ) + 1 / 2 ^ 133) :=
    Finset.sum_nonneg fun κ _ => by have := Real.rpow_nonneg (hx κ) (511 / 512 : ℝ); positivity
  have h3 : (0 : ℝ) ≤ G.maxRuns / 2 ^ 329 := by positivity
  have h4 : (M / 2 ^ 161 : ℝ) ≤ G.maxRuns / 2 ^ 169 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  unfold loss; linarith
theorem floors_hold : Floors := by
  refine ⟨fun G M => le_trans ?_ (added_ge G (2 ^ 128) M (by norm_num)), fun G n hn => le_trans ?_ (added_ge G n (2 ^ 59) hn), fun G h c M => ?_,
    fun G M x room hn hx => runs_floor room hn hx⟩
  · exact (show (1 / 2 ^ 128 : ℝ) = ((2 ^ 128 : ℕ) : ℝ) / 2 ^ 256 by push_cast; norm_num).trans_le (le_add_of_nonneg_right (by positivity))
  · exact (show (1 / 2 ^ 121 : ℝ) = 2 ^ 17 * ((2 ^ 59 : ℕ) : ℝ) ^ 2 / 2 ^ 256 by push_cast; norm_num).trans_le (le_add_of_nonneg_left (by positivity))
  unfold rootTerm; dsimp only [Gains.quantum]
  have e : √(((1 : ℕ) : ℝ) * ((2 ^ 32 : ℕ) : ℝ) * ((2 ^ 128 : ℕ) : ℝ) * (1 / 2 ^ 256)) = 1 / 2 ^ 48 := by
    rw [show ((1 : ℕ) : ℝ) * ((2 ^ 32 : ℕ) : ℝ) * ((2 ^ 128 : ℕ) : ℝ) * (1 / 2 ^ 256) = (1 / 2 ^ 48) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [e]
  have : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → (1 / 2 ^ 47 : ℝ) ≤ 8 * (2 * x) + 2 * (1 / 2 ^ 48) + y + 2 * z := fun x y z a b c => by norm_num; linarith
  exact this _ _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
end MoulinHelped.Sealed.Keys
