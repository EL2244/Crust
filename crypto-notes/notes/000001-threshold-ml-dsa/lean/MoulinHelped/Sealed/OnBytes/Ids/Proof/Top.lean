import MoulinHelped.Sealed.OnBytes.Ids.Proof.Books
import MoulinHelped.Sealed.OnBytes.Main
/-! # The claims, from the step to the books -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Ids
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions (types)
open Moulin.Proof Shared.Games
open Moulin.Proof.Box (X)
set_option exponentiation.threshold 6000
variable {G : Setup} {V α β : Type} {D : Form G V}

theorem unlayer_passes {pick : Pick D α β} (hG : G.Ok) {n₀ M₀ S₀ S M A} (room : Room D.driver n₀ M₀ S₀ S) (hM : Common.Sends Threshold.Move.isOracle A M) :
    (∀ v : Gains, v.Bounds Threshold.Move.isOracle A → (v.under (max · 1) (n₀ + own G M)).Bounds Move.isOra ((unlayerBy D pick).run A)) ∧
      Common.Sends Move.isOra ((unlayerBy D pick).run A) (moves M₀ M) := by
  have p := tools.passes _ _ _ _ _ _ _ _ (unlayerBy D pick) _ _ _ unlayer_profile
  refine ⟨fun v => p.1 ⟨⟨{ log := ⟨([], (some_value D).some), []⟩, kept := [], shown := [] }, {}⟩⟩ A v _
    (unlayer_own (o := 1) (m := 0) hG _ (fun _ => le_rfl) (fun x w => by simpa using w) room.2.1 hM ?_),
    p.2.1 A _ (unlayer_own (o := 0) (m := 1) hG _ (fun _ => le_rfl) (fun _ _ => Bool.toNat_le _) room.2.2.1 hM ?_)⟩
  · have := fee_le G M; have : fee G 1 0 0 * M ≤ fee G 1 0 1 * M := Nat.mul_le_mul_right _ (by unfold fee; omega); omega
  · simp only [fee, moves]; omega
/-- The step to strings, for each number of steps. -/
theorem veiled_le (G : Setup) (B : Caller (Svc.Ans (G := G))) (M) (t : Tame B M) : (shut G).chance B ≤ (veiled G).chance B + M / 2 ^ 183 := by
  have nb : Law.Calls Veil.bad (B ()) 0 := Veil.calls_neither (fun x u v => by
    rcases x with _ | _ | _ | _ | _ | ⟨i, x⟩
    iterate 5 rfl
    cases x <;> first | rfl | (simp only [Veil.bad, decide_eq_false_iff_not, not_or] at u v ⊢; tauto)) _ t.sized t.narrow
  exact (Veil.stepA G B nb).trans (Veil.stepB G B M nb t.verdicts)
theorem near_ids (h : Nine) (hG : G.Ok) {α β p fin ver n₀ M₀ S₀ S M A} {pick : Pick D α β} {v : Gains} (room : Room D.driver n₀ M₀ S₀ S) (mono : Mono v)
    (c0 : 0 ≤ v.collide 1 (own G M) (1 / 2 ^ 512)) (hv : v.Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M)
    (k : Ends p fin pick ver A) :
    Near p ((gameProbed ver).chance ((unlayerBy D pick).run A)) (rootTerm v G (n₀ + own G M) M) (beforeTests v G (n₀ + own G M) M₀ M) := by
  have g := world_gains' (fin := fin) hG hv hM; have t := world_tame (fin := fin) hG hM
  have μ0 : (0 : ℝ) ≤ secrets G M / 2 ^ 512 := by positivity
  have ν0 : (0 : ℝ) ≤ 1 / 2 ^ 384 := by positivity
  have l : own G M ≤ n₀ + own G M := Nat.le_add_left ..
  obtain ⟨a₁, a₂, a₃, a₄⟩ := mono.hide _ _ _ _ l μ0 le_rfl
  obtain ⟨b₁, b₂, b₃, b₄⟩ := mono.hide _ _ _ _ l ν0 le_rfl
  obtain ⟨c₁, c₂, c₃, c₄⟩ := mono.fresh _ _ M _ l ν0
  have d₁ := mono.collide _ _ (1 / 2 ^ 512) l (by positivity)
  have s₆ := k.names _ _ M (mono.under _) (books_gains (pick := pick) hG room.2.1 hv hM) (books_blind hG hM)
  simp only [Gains.under, id, one_mul, zero_add] at s₆
  have p₁ : (0 : ℝ) ≤ secrets G M ^ 2 / 2 ^ 513 := by positivity
  have p₂ : (0 : ℝ) ≤ M * G.n / 2 ^ 256 := by positivity
  have e₃ : (3 : ℝ) * secrets G M ^ 2 / 2 ^ 513 = 3 * (secrets G M ^ 2 / 2 ^ 513) := mul_div_assoc ..
  have e₂ : (2 : ℝ) * secrets G M ^ 2 / 2 ^ 513 = 2 * (secrets G M ^ 2 / 2 ^ 513) := mul_div_assoc ..
  have e₆ : (6 : ℝ) * secrets G M ^ 2 / 2 ^ 513 = 6 * (secrets G M ^ 2 / 2 ^ 513) := mul_div_assoc ..
  have z {I Q α : Type} {R : Q → Type} (Γ : Game I R α) (B) : 0 ≤ Γ.chance B := chance_nonneg ..
  have u₁ := near_next (h.toTables G _ v M mono g t) (near_le ((h.toLogged G _ v M mono g t).trans (add_le_add k.guard le_rfl)))
    (by linarith) le_rfl (add_nonneg (z ..) c0)
  have u₂ := near_next u₁ (h.toShut G _ v M mono g t) (by linarith) (by linarith) (add_nonneg (z ..) (by linarith))
  have p₃ : (0 : ℝ) ≤ M / 2 ^ 183 := by positivity
  have u₂' := near_next u₂ (near_le ((veiled_le G _ M t).trans (add_le_add k.books le_rfl))) (by linarith) le_rfl
    (add_nonneg (z ..) p₃)
  have u₃ := near_next u₂' s₆ (by linarith) (by linarith)
    (add_nonneg (z ..) (by linarith))
  refine (Real.sqrt_le_sqrt k.opens).trans (near_up u₃ ?_ (add_le_add k.game ?_))
  · unfold rootTerm; linarith
  · unfold beforeTests addedTerm; linarith
theorem tests_by {α β n₀ M₀ S₀ S M A} (pick : Pick D α β) (hG : G.Ok) (room : Room D.driver n₀ M₀ S₀ S) (hM : Common.Sends Threshold.Move.isOracle A M) (i) :
    Law.Calls Move.isPeek ((unlayerBy D pick).run A i) (M₀ + M) :=
  unlayer_calls pick _ (books_tests hG (Pay.calls (P := fun _ => True) ((Pay.ofCalls (k := 1) room.2.2.1 fun x => by
    rcases x with _ | _ | _ | _ | x <;> first | exact Nat.zero_le _ | cases x <;> first | exact Nat.zero_le _ | exact le_rfl).up (Nat.mul_one _).le)) hM)
theorem counted_by {α β n₀ M₀ S₀ S n M A} (pick : Pick D α β) (hG : G.Ok) (room : Room D.driver n₀ M₀ S₀ S) (hA : ∀ i, Law.Calls Threshold.Move.isOracle (A i) n)
    (hM : Common.Sends Threshold.Move.isOracle A M) : (∀ i, Law.Calls Move.isOra ((unlayerBy D pick).run A i) (n + n₀ + own G M)) ∧
      Common.Sends Move.isOra ((unlayerBy D pick).run A) (moves M₀ M) := by
  refine ⟨fun _ => ?_, (unlayer_passes hG room hM).2⟩
  have c := books_calls (pick := pick) (o := 1) (m := 0) (e := 0) (j := 1) (q := n) hG (Sum.elim (fun y => y.1.isOra) fun _ => false)
    (fees_of _ (fun _ => le_rfl) (fun x _ w => by simpa using w) (fun _ => le_rfl) fun _ _ => rfl) room.2.1 (fun _ => le_rfl) (fun _ => Nat.zero_le _)
    (fun _ _ => Nat.zero_le _) hM (.inr hA)
  have := fee_le G M; have : fee G 1 0 0 * M ≤ fee G 1 0 1 * M := Nat.mul_le_mul_right _ (by unfold fee; omega)
  exact Law.calls_mono (unlayer_calls pick _ c) (by omega)
theorem wins_relayed {α n₀ M₀ S₀ S n d k m M} {A : Threshold.Adversary (layered D) α} (pick : Pick D α Win) (f : Fits D n₀ M₀ S₀ S (2 * (n + d + k) + m) M)
    (hv : (relayed n d k m).Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M) (all : Bool) :
    let N := moves M₀ M + 2; let v := relayed n d k m; let c := n₀ + own G M
    let y := KeyOnly.boundTested G all ((unlayerBy D pick).run A) (M₀ + M) (v.search 1 (c + 4096 * N) (1 / 2 ^ 512))
    (gameProbed (KeyOnly.stock all true)).chance ((unlayerBy D pick).run A) ≤ y ∧
      (gameProbed (KeyOnly.stock all false)).chance ((unlayerBy D pick).run A) ≤ y + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512) := by
  intro N v c y
  obtain ⟨ok, room, hs, hn⟩ := f
  obtain ⟨hv', hS⟩ := unlayer_passes (pick := pick) ok room hM
  replace hv' : (v.under (max · 1) c).Bounds Move.isOra _ := hv' _ hv
  replace hn : 2 * (n + d + k) + m + c ≤ 2 ^ 258 := by omega
  unfold y; clear y; clear_value c
  have := KeyOnly.wins_ofTested ok hs.1 hs.2.1 hs.2.2.1 (hs.2.2.2.trans (by norm_num)) _ _ hv' hS (tests_by pick ok room hM)
    (e := v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) (fun j hj => ?_) (fun j hj => ⟨?_, ?_, ?_⟩) all
  · refine ⟨this.1, this.2.trans (le_of_eq ?_)⟩
    simp only [Gains.under, max_self, one_mul, N, Nat.add_comm c]
  · show max 0 (v.search (max 1 1) (j + 1 * c) _) ≤ _
    rw [max_self 1]
    exact search_relayed n d k m (by positivity) (by omega)
  · simp only [Gains.under, max_self, v]; simp only [Gains.quantum]; unfold Moulin.Proof.Chain.eCell; positivity
  · have := KeyOnly.fresh_small (n := (1 + 1) * n + (j + 1 * c + 1 * m + (1 + 1) * k)) (by omega) hs.2.2.1
    simp only [Gains.under, max_self, v]; simp only [Gains.quantum]; exact_mod_cast this
  · simp only [Gains.under, max_self, v]; exact le_rfl

/-- The verdict fin, while at most S identifiers stand. -/
def only (S : ℕ) (fin : α → Seats D → X Bool) : α → Seats D → X Bool := fun f s => (· && decide (#(ids s.log) ≤ S)) <$> fin f s
/-- The chance of a goal of the process with at most S identifiers, within the budget. -/
def reached (S : ℕ) (win : Goal (layered D) α) (A : Threshold.Adversary (layered D) α) : ℝ :=
  (model D).adv (.random (Oracle.law G)) G.corrupt (fun a g => do pure ((← fewIds S win a g) ∧ Budget g.log ∧ Fed g.log)) A
theorem ends_only {S win fin pick ver} (hG : G.Ok) {n₀ M₀ S₀ M} {A : Threshold.Adversary (layered D) α} (room : Room D.driver n₀ M₀ S₀ S)
    (hM : Common.Sends Threshold.Move.isOracle A M)
    (same : ∀ (g : (z : Oracle G) → Oracle.Ans G z) f (c : Config (layered D)) (s : Seats D), c.log = s.log →
      (∀ i, (c.state i).1.1 = Sessions.mine s.recs i ∧ (c.state i).2 = s.desk i) →
      fixed g ((fun b => decide b) <$> (do pure ((← win f c) ∧ Budget c.log ∧ Fed c.log))) true ≤ fixed g (lifted (fin f s)) true)
    (lost : ∀ o f s, ¬ (Budget s.log ∧ Fed s.log) → fixed o (fin f s) true = 0)
    (ends : ∀ o f (w : Core.Both D) m, w.Static m → fixed o (fin f w.S) true ≤
      fixed o (ver (pick f (w.z.2.tags, w.z.2.runs.map (·.log.head?.elim .other (·.1.step)), Approvals.pubs w.z) w.B) w.z.2) true) :
    Ends (β := β) (reached S win A) (only S fin) pick ver A := by
  have yes {f s} (h : #(ids s.log) ≤ S) : only S fin f s = fin f s := by simp [only, h]
  have no {f s} (h : ¬ #(ids s.log) ≤ S) : only S fin f s = (fun _ => false) <$> fin f s := by simp [only, h]
  have zero {Z : Type} {W : Z → Type} {γ : Type} (g) (p : Prog Z W γ) : fixed g ((fun _ => false) <$> p) true = 0 := by
    rw [fixed_map, show (fun _ : γ => false) = Function.const γ false from rfl, PMF.map_const]; simp
  refine ⟨opens_by _ (fun g f c s e st => ?_) A, guarded_by _ A,
    Core.books_ids (ver := fun o z => ver o z.2) (fun o f s b => ?_) (fun o f w m J _ _ => ?_) hG room hM, Naming.names_by G _, game_by _ _ A⟩
  · by_cases h : #(ids s.log) ≤ S
    · rw [yes h]
      refine le_of_eq_of_le (congrArg (fun p => fixed g p true) ?_) (same g f c s e st)
      simp [fewIds, e, h]
    · refine le_of_eq_of_le (Eq.trans (congrArg (fun p => fixed g p true) ?_) (zero g (win f c))) zero_le
      simp [fewIds, e, h]
  · by_cases h : #(ids s.log) ≤ S
    · rw [yes h]; exact lost o f s fun u => b ⟨u.1, u.2, h⟩
    · rw [no h, zero]
  · by_cases h : #(ids w.S.log) ≤ S
    · rw [yes h]; exact ends o f w m J.static
    · rw [no h, zero]; exact zero_le
theorem forged_ends (hG : G.Ok) {n₀ M₀ S₀ S M A} (room : Room D.driver n₀ M₀ S₀ S) (hM : Common.Sends Threshold.Move.isOracle A M) :
    Ends (reached S ((model D).unapproved 4) A) (only S fun f s => judged' s.log f) (forged D) (KeyOnly.stock false false) A :=
  ends_only hG room hM (fun _ f c _ e _ => by rw [← e, ← judged_eq']; rfl)
    (fun o f s b => by obtain ⟨v, -, e⟩ := Core.judged_at o s.log f; rw [e]; exact PMF.pure_apply_of_ne _ _ (by simp only [ne_eq, true_eq_decide_iff]; exact fun u => b u.2))
    fun o f _ _ J => J.log ▸ Core.last_step' hG o f J
theorem secret_ends (hG : G.Ok) {n₀ M₀ S₀ S M A} (room : Room D.driver n₀ M₀ S₀ S) (hM : Common.Sends Threshold.Move.isOracle A M) :
    Ends (reached S found A) (only S sighted) (naming D) (KeyOnly.stock true true) A := by
  refine ends_only hG room hM (fun g a c s e st => ?_) sighted_lost fun o a w m J => sighted_ends o a w m J _ _
  cases a with
  | key no x =>
    simp only [found, sighted, ← e]
    cases c.log.pub.1[no]? with
    | none => exact (PMF.pure_apply_of_ne _ _ (by simp)).trans_le zero_le
    | some key => exact pure_le id
  | modP no x => exact pure_le fun u => ⟨u.1.kept fun i => (st i).1, e ▸ u.2⟩
  | modQ no x => exact pure_le fun u => ⟨u.1.kept fun i => (st i).1, e ▸ u.2⟩
theorem level_up (S) (level : Fin 5) (A) : reached S ((model D).unapproved level) A ≤ reached S ((model D).unapproved 4) A := by
  refine Prog.Le.pr _ ((model D).game_le (fun f g => ?_) A)
  have hT : ∀ c B, (model D).tolerates c B → Finset.card B < c.T := fun _ _ h => h.1
  simp only [fewIds, Model.unapproved, Model.forged, Model.valid, Prog.bind_eq, Prog.pure_eq, Prog.bind_assoc, Prog.bind_ret_left]
  exact Prog.Le.bind fun v => Prog.Le.ret fun ⟨⟨⟨⟨hv, hp⟩, h⟩, n⟩, b⟩ => ⟨⟨⟨⟨hv, Model.Protects.up _ _ hT (Fin.le_last level) hp⟩,
    Model.New.up _ _ hT (Fin.le_last level) (fun _ _ => .inl rfl) hp h⟩, n⟩, b⟩
theorem blank_ids (c : Config (layered D)) : ids (blank c).log = ids c.log := by
  simp only [ids, blank, List.filterMap_map]
  refine congrArg List.toFinset (List.filterMap_congr fun e _ => ?_)
  rcases e with ⟨_, _, _, ⟨_, _ | _⟩, _⟩ | _ <;> rfl
theorem to_process {N : Setting G V} (hG : G.Ok) (hN : N.Apart) (S) {win : Goal (layered N.form) α} (same : ∀ a c, win a (blank c) = win a c) (A) :
    reach N (fewIds S win) A ≤ reached S win ((relay N α).run A) + 1 / 2 ^ 2000 :=
  reach_le swaps hG hN _ (fun a c => by simp only [fewIds, same, blank_ids]) A
theorem to_forged {N : Setting G V} (hG : G.Ok) (hN : N.Apart) (S level A) :
    reach N (fewIds S ((model N.form).unapproved level)) A ≤ reached S ((model N.form).unapproved 4) ((relay N _).run A) + 1 / 2 ^ 2000 :=
  (to_process hG hN S (fun f c => unapproved_eq (blank_equal c) level f) A).trans (add_le_add (level_up ..) le_rfl)

theorem counted_holds : Counted := fun _ _ D _ _ _ _ _ _ hG room =>
  ⟨fun _ hA hM => counted_by (forged D) hG room hA hM, fun _ hA hM => counted_by (naming D) hG room hA hM⟩
theorem unforgeable_holds : Unforgeable := fun G V N n₀ M₀ S₀ S n M level A ⟨ok, room, s, c⟩ a hn hM => by
  intro _
  obtain ⟨-, m, calls⟩ := (relays G V N _).2.2 n M A hM
  have k := counted_by (forged N.form) ok room (calls hn) m
  refine (to_forged ok a S level A).trans (add_le_add ?_ le_rfl)
  refine (add_of_near (near_ids (nine Core.toBooks) ok room (mono_counted _) (collide_counted _ _ (by positivity)) ((tools.meets _ _ _ _ _).1 _ _ (calls hn)) m
    (forged_ends ok room m)) (chance_nonneg ..)).trans ?_
  have w := Probed.unforgeable G _ _ _ _ ⟨ok, s, c, k.1, k.2⟩ (tests_by (forged N.form) ok room m)
  have e (a b c d : ℝ) : a + b + c + (d - a) = b + c + d := by ring
  exact (add_le_add w le_rfl).trans_eq (e ..)
theorem secret_holds : Secret := fun G V N n₀ M₀ S₀ S n M pre A ⟨ok, room, s, c⟩ a hn hM => by
  intro _
  obtain ⟨-, m, calls⟩ := (relays G V N _).2.2 n M A hM
  have k := counted_by (naming N.form) ok room (calls hn) m
  refine (to_process ok a S blank_found A).trans (add_le_add ?_ le_rfl)
  refine (add_of_near (near_ids (nine Core.toBooks) ok room (mono_counted _) (collide_counted _ _ (by positivity)) ((tools.meets _ _ _ _ _).1 _ _ (calls hn)) m
    (secret_ends ok room m)) (chance_nonneg ..)).trans ?_
  have e0 (a b : ℕ) : (0 : ℝ) ≤ fixedPoint a b := by unfold fixedPoint; positivity
  have w := (Probed.against_classical G _ _ _ _ ⟨ok, s, c, k.1, k.2⟩ (tests_by (naming N.form) ok room m) true).1.trans
    (bound_once (e := fixedPoint (n + 4 * M + n₀ + own G M) (moves M₀ M)) _ pre _ (e0 _ _))
  have e (a b d : ℝ) : a + b + (d - a) = b + d := by ring
  exact (add_le_add w le_rfl).trans_eq (e ..)
theorem unforgeableBy_holds : UnforgeableBy := fun G V N n₀ M₀ S₀ S n d h M level B f a hv hM => by
  intro K v c
  have m := ((relays G V N _).2.2 0 M B hM).2.1
  have hv' := relay_gains relays hv hM
  refine near_add (to_forged f.1 a S level B) (near_up (near_ids (nine Core.toBooks) f.1 f.2.1 (mono_relayed n d h _) (collide_relayed _ _ _ _ _ (by positivity)) hv' m
    (forged_ends f.1 f.2.1 m)) le_rfl ?_) ?_ (root_nonneg ..) (by positivity)
  · have w := (wins_relayed (forged N.form) f hv' m false).2
    simp only [bound_eq] at w
    have e (a b c d : ℝ) : a + b + c + (d - a) = b + c + d := by ring
    exact (add_le_add w le_rfl).trans_eq (e ..)
  · exact add_nonneg (add_nonneg (loss_nonneg fun _ => add_nonneg (nma_nonneg _) (search_nonneg ..)) (collide_nonneg ..)) (added_nonneg' ..)
theorem secretBy_holds : SecretBy := fun G V N n₀ M₀ S₀ S n d h M pre B f a hv hM => by
  intro K v c
  have m := ((relays G V N _).2.2 0 M B hM).2.1
  have hv' := relay_gains relays hv hM
  have e (a b d : ℝ) : a + b + (d - a) = b + d := by ring
  refine near_add (to_process f.1 a S blank_found B) (near_up (near_ids (nine Core.toBooks) f.1 f.2.1 (mono_relayed n d h _) (collide_relayed _ _ _ _ _ (by positivity)) hv' m
    (secret_ends f.1 f.2.1 m)) le_rfl ((add_le_add ((wins_relayed (naming N.form) f hv' m true).1.trans (bound_once _ pre _ (sq_nonneg _))) le_rfl).trans_eq (e ..))) ?_
    (root_nonneg ..) (by positivity)
  exact add_nonneg (loss_nonneg fun _ => add_nonneg (add_nonneg (nma_nonneg _) (by positivity)) (search_nonneg ..)) (added_nonneg' ..)
end MoulinHelped.Sealed.OnBytes.Ids
