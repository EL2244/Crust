import MoulinMajority.Sealed.OnBytes.Ids.Proof.Books
import MoulinMajority.Sealed.OnBytes.Main
/-! # The claims, from the step to the books -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Ids
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions (types)
open Moulin.Proof Shared.Games
open Moulin.Proof.Box (X)
set_option exponentiation.threshold 6000
variable {G : Setup} {V α β : Type} {D : Form G V}

theorem unlayer_passes {pick : Pick D α β} (hG : G.Ok) {n₀ M₀ S₀ S T M A} (room : Space D.driver n₀ M₀ S₀ S T) (hM : Common.Sends Threshold.Move.isOracle A M) :
    (∀ v : Gains, v.Bounds Threshold.Move.isOracle A → (v.under (max · 1) (n₀ + own G M)).Bounds Move.isOra ((unlayerBy D pick).run A)) ∧
      Common.Sends Move.isOra ((unlayerBy D pick).run A) (moves M₀ M) := by
  have p := tools.passes _ _ _ _ _ _ _ _ (unlayerBy D pick) _ _ _ unlayer_profile
  refine ⟨fun v => p.1 ⟨⟨{ log := ⟨([], (some_value D).some), []⟩, kept := [], shown := [] }, {}⟩⟩ A v _
    (unlayer_own (o := 1) (m := 0) hG _ (fun _ => le_rfl) (fun x w => by simpa using w) room.2.1 hM ?_),
    p.2.1 A _ (unlayer_own (o := 0) (m := 1) hG _ (fun _ => le_rfl) (fun _ _ => Bool.toNat_le _) room.2.2.1 hM ?_)⟩
  · have := fee_le G M; have : fee G 1 0 0 * M ≤ fee G 1 0 1 * M := Nat.mul_le_mul_right _ (by unfold fee; omega); omega
  · simp only [fee, moves]; omega
theorem near_ids (h : AllSteps) (hG : G.Ok) {α β p fin ver n₀ M₀ S₀ S T M A} {pick : Pick D α β} {v : Gains} (room : Space D.driver n₀ M₀ S₀ S T) (mono : Mono v)
    (c0 : 0 ≤ v.collide 1 (own G M) (1 / 2 ^ 512)) (hv : v.Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M)
    (k : Ends p fin pick ver A) :
    Near p ((game ver).chance ((unlayerBy D pick).run A)) (rootTerm v G (n₀ + own G M) M) (addedTerm v G (n₀ + own G M) M) := by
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
  have u₃ := near_next (near_up u₂ le_rfl (add_le_add k.books le_rfl)) s₆ (by linarith) (by linarith)
    (add_nonneg (z ..) (by linarith))
  refine (Real.sqrt_le_sqrt k.opens).trans (near_up u₃ ?_ (add_le_add k.game ?_))
  · unfold rootTerm; linarith
  · unfold addedTerm; linarith
theorem counted_by {α β n₀ M₀ S₀ S T n M A} (pick : Pick D α β) (hG : G.Ok) (room : Space D.driver n₀ M₀ S₀ S T) (hA : ∀ i, Law.Calls Threshold.Move.isOracle (A i) n)
    (hM : Common.Sends Threshold.Move.isOracle A M) : (∀ i, Law.Calls Move.isOra ((unlayerBy D pick).run A i) (n + n₀ + own G M)) ∧
      Common.Sends Move.isOra ((unlayerBy D pick).run A) (moves M₀ M) := by
  refine ⟨fun _ => ?_, (unlayer_passes hG room hM).2⟩
  have run : (unlayerBy D pick).run A () = aside Cell.law (Prod.fst <$> ((booksBy D pick).run A ()).serve route {}) := by
    have e : Hop.play ((fun r => (r.1.1, r.1.2, r.2)) <$> (first D).serve route {}) (Law.nest front route) (fun f s => Prod.fst <$> (lastBy pick f s.1).serve route s.2) A =
        Prod.fst <$> (Hop.play (first D) front (lastBy pick) A).serve route {} := by
      rw [Hop.play, Hop.play, Sessions.serve_bind', _root_.map_bind, bind_map_left]
      refine congrArg _ (funext fun y => ?_)
      rw [Sessions.serve_bind', _root_.map_bind, Sessions.serve_nest, bind_map_left]
    rw [books_play, ← e]; rfl
  have c := books_calls (pick := pick) (o := 1) (m := 0) (e := 0) (j := 1) (q := n) hG (Sum.elim (fun y => y.1.isOra) fun _ => false)
    (fees_of _ (fun _ => le_rfl) (fun x _ w => by simpa using w) (fun _ => le_rfl) fun _ _ => rfl) room.2.1 (fun _ => le_rfl) (fun _ => Nat.zero_le _)
    (fun _ _ => Nat.zero_le _) hM (.inr hA)
  have := fee_le G M; have : fee G 1 0 0 * M ≤ fee G 1 0 1 * M := Nat.mul_le_mul_right _ (by unfold fee; omega)
  rw [run]
  refine Law.calls_mono (n := n₀ + 0 + (fee G 1 0 0 * M + 1 * n + 0)) ?_ (by omega)
  refine Pay.calls (P := fun _ => True) (Pay.map _ (Pay.serve (P := fun _ => True) (Pay.map _ (pay_route (P := fun _ => True) Move.isOra
    ((Pay.ofCalls (k := 1) c fun _ => (Nat.mul_one _).ge).up (Nat.mul_one _).le) _)) (fun x s => ?_) _))
  rcases x with x | x
  · exact .ask x _ le_rfl fun _ => trivial
  · simp only [Common.keeps]; cases s x; exacts [fun _ _ => trivial, trivial]
theorem wins_relayed {α n₀ M₀ S₀ S T n d k m M} {A : Threshold.Adversary (layered D) α} (pick : Pick D α Win) (f : Suffices D n₀ M₀ S₀ S T (2 * (n + d + k) + m) M)
    (hv : (relayed n d k m).Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M) :
    let N := moves M₀ M + 2; let v := relayed n d k m; let c := n₀ + own G M
    KeyOnly.Wins G ((unlayerBy D pick).run A) (v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) (v.collide 1 (c + 1024 * N) (1 / 2 ^ 512)) := by
  intro N v c
  obtain ⟨ok, room, hs, hn⟩ := f
  obtain ⟨hv', hS⟩ := unlayer_passes (pick := pick) ok room hM
  replace hv' : (v.under (max · 1) c).Bounds Move.isOra _ := hv' _ hv
  replace hn : 2 * (n + d + k) + m + c ≤ 2 ^ 258 := by omega
  clear_value c
  have := KeyOnly.wins_of ok hs.1 hs.2.1 hs.2.2.1 (hs.2.2.2.trans (by norm_num)) _ _ hv' hS
    (e := v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) (fun j hj => ?_) (fun j hj => ⟨?_, ?_, ?_⟩)
  · simpa only [Gains.under, max_self, one_mul, N, Nat.add_comm c] using this
  · show max 0 (v.search (max 1 1) (j + 1 * c) _) ≤ _
    rw [max_self 1]
    exact search_relayed n d k m (by positivity) (by omega)
  · simp only [Gains.under, max_self, v]; simp only [Gains.quantum]; unfold Moulin.Proof.Chain.eCell; positivity
  · have := KeyOnly.fresh_small (n := (1 + 1) * n + (j + 1 * c + 1 * m + (1 + 1) * k)) (by omega) hs.2.2.1
    simp only [Gains.under, max_self, v]; simp only [Gains.quantum]; exact_mod_cast this
  · simp only [Gains.under, max_self, v]; exact le_rfl

/-- The verdict fin, while few identifiers stand. -/
def only (S T : ℕ) (fin : α → Seats D → X Bool) : α → Seats D → X Bool := fun f s => (· && decide (#(ids s.log) ≤ S ∧ #(led s.log) ≤ T)) <$> fin f s
/-- The chance of a goal of the process with few identifiers, within the budget. -/
def reached (S T : ℕ) (win : Goal (layered D) α) (A : Threshold.Adversary (layered D) α) : ℝ :=
  (model D).adv (.random (Oracle.law G)) G.corrupt (fun a g => do pure ((← few S T win a g) ∧ Budget g.log ∧ Fed g.log)) A
theorem ends_only {S T win fin pick ver} (hG : G.Ok) {n₀ M₀ S₀ M} {A : Threshold.Adversary (layered D) α} (room : Space D.driver n₀ M₀ S₀ S T)
    (hM : Common.Sends Threshold.Move.isOracle A M)
    (same : ∀ (g : (z : Oracle G) → Oracle.Ans G z) f (c : Config (layered D)) (s : Seats D), c.log = s.log →
      (∀ i, (c.state i).1.1 = Sessions.mine s.recs i ∧ (c.state i).2 = s.desk i) →
      fixed g ((fun b => decide b) <$> (do pure ((← win f c) ∧ Budget c.log ∧ Fed c.log))) true ≤ fixed g (lifted (fin f s)) true)
    (lost : ∀ o f s, ¬ (Budget s.log ∧ Fed s.log) → fixed o (fin f s) true = 0)
    (ends : ∀ o f (w : Core.Both D) m, w.Static m → fixed o (fin f w.S) true ≤
      fixed o (ver (pick f (w.z.2.tags, w.z.2.runs.map (·.log.head?.elim .other (·.1.step)), Approvals.pubs w.z) w.B) w.z.2) true) :
    Ends (β := β) (reached S T win A) (only S T fin) pick ver A := by
  have yes {f s} (h : #(ids s.log) ≤ S ∧ #(led s.log) ≤ T) : only S T fin f s = fin f s := by simp [only, h]
  have no {f s} (h : ¬ (#(ids s.log) ≤ S ∧ #(led s.log) ≤ T)) : only S T fin f s = (fun _ => false) <$> fin f s := by simp [only, h]
  have zero {Z : Type} {W : Z → Type} {γ : Type} (g) (p : Prog Z W γ) : fixed g ((fun _ => false) <$> p) true = 0 := by
    rw [fixed_map, show (fun _ : γ => false) = Function.const γ false from rfl, PMF.map_const]; simp
  refine ⟨opens_by _ (fun g f c s e st => ?_) A, guarded_by _ A,
    Core.books_ids (ver := fun o z => ver o z.2) (fun o f s b => ?_) (fun o f w m J _ _ => ?_) hG room hM, Naming.names_by G _, game_by _ _ A⟩
  · by_cases h : #(ids s.log) ≤ S ∧ #(led s.log) ≤ T
    · rw [yes h]
      refine le_of_eq_of_le (congrArg (fun p => fixed g p true) ?_) (same g f c s e st)
      simp [few, e, h]
    · refine le_of_eq_of_le (Eq.trans (congrArg (fun p => fixed g p true) ?_) (zero g (win f c))) zero_le
      simp [few, e, h]
  · by_cases h : #(ids s.log) ≤ S ∧ #(led s.log) ≤ T
    · rw [yes h]; exact lost o f s fun u => b ⟨u.1, u.2, h⟩
    · rw [no h, zero]
  · by_cases h : #(ids w.S.log) ≤ S ∧ #(led w.S.log) ≤ T
    · rw [yes h]; exact ends o f w m J.static
    · rw [no h, zero]; exact zero_le
theorem forged_ends (hG : G.Ok) {n₀ M₀ S₀ S T M A} (room : Space D.driver n₀ M₀ S₀ S T) (hM : Common.Sends Threshold.Move.isOracle A M) :
    Ends (reached S T ((model D).unapproved 4) A) (only S T fun f s => judged' s.log f) (forged D) (KeyOnly.stock false false) A :=
  ends_only hG room hM (fun _ f c _ e _ => by rw [← e, ← judged_eq']; rfl)
    (fun o f s b => by obtain ⟨v, -, e⟩ := Core.judged_at o s.log f; rw [e]; exact PMF.pure_apply_of_ne _ _ (by simp only [ne_eq, true_eq_decide_iff]; exact fun u => b u.2))
    fun o f _ _ J => J.log ▸ Core.last_step' hG o f J
theorem secret_ends (hG : G.Ok) {n₀ M₀ S₀ S T M A} (room : Space D.driver n₀ M₀ S₀ S T) (hM : Common.Sends Threshold.Move.isOracle A M) :
    Ends (reached S T found A) (only S T sighted) (naming D) (KeyOnly.stock true true) A := by
  refine ends_only hG room hM (fun g a c s e st => ?_) sighted_lost fun o a w m J => sighted_ends o a w m J _ _
  cases a with
  | key no x =>
    simp only [found, sighted, ← e]
    cases c.log.pub.1[no]? with
    | none => exact (PMF.pure_apply_of_ne _ _ (by simp)).trans_le zero_le
    | some key => exact pure_le id
  | modP no x => exact pure_le fun u => ⟨u.1.kept fun i => (st i).1, e ▸ u.2⟩
  | modQ no x => exact pure_le fun u => ⟨u.1.kept fun i => (st i).1, e ▸ u.2⟩
theorem level_up (S T) (level : Fin 5) (A) : reached S T ((model D).unapproved level) A ≤ reached S T ((model D).unapproved 4) A := by
  refine Prog.Le.pr _ ((model D).game_le (fun f g => ?_) A)
  have hT : ∀ c B, (model D).tolerates c B → Finset.card B < c.T := fun _ _ h => h.1
  simp only [few, Model.unapproved, Model.forged, Model.valid, Prog.bind_eq, Prog.pure_eq, Prog.bind_assoc, Prog.bind_ret_left]
  exact Prog.Le.bind fun v => Prog.Le.ret fun ⟨⟨⟨⟨hv, hp⟩, h⟩, n⟩, b⟩ => ⟨⟨⟨⟨hv, Model.Protects.up _ _ hT (Fin.le_last level) hp⟩,
    Model.New.up _ _ hT (Fin.le_last level) (fun _ _ => .inl rfl) hp h⟩, n⟩, b⟩
theorem blank_ids (c : Config (layered D)) : ids (blank c).log = ids c.log := by
  simp only [ids, blank, List.filterMap_map]
  refine congrArg List.toFinset (List.filterMap_congr fun e _ => ?_)
  rcases e with ⟨_, _, _, ⟨_, _ | _⟩, _⟩ | _ <;> rfl
theorem blank_led (c : Config (layered D)) : led (blank c).log = led c.log := by
  simp only [led, blank, List.filterMap_map]
  refine congrArg List.toFinset (List.filterMap_congr fun e _ => ?_)
  rcases e with ⟨_, _, _, ⟨_, _ | _⟩, _⟩ | _ <;> rfl
theorem to_process {N : Setting G V} (hG : G.Ok) (hN : N.Apart) (S T) {win : Goal (layered N.form) α} (same : ∀ a c, win a (blank c) = win a c) (A) :
    reach N (few S T win) A ≤ reached S T win ((relay N α).run A) + 1 / 2 ^ 2000 :=
  reach_le swaps hG hN _ (fun a c => by simp only [few, same, blank_ids, blank_led]) A
theorem to_forged {N : Setting G V} (hG : G.Ok) (hN : N.Apart) (S T level A) :
    reach N (few S T ((model N.form).unapproved level)) A ≤ reached S T ((model N.form).unapproved 4) ((relay N _).run A) + 1 / 2 ^ 2000 :=
  (to_process hG hN S T (fun f c => unapproved_eq (blank_equal c) level f) A).trans (add_le_add (level_up ..) le_rfl)

theorem forgery_few {N : Setting G V} {n₀ M₀ S₀ S T n M} (level : Fin 5) {A} (f : Suffices N.form n₀ M₀ S₀ S T (n + 4 * M) M) (a : N.Apart)
    (hn : ∀ i, Law.Calls Threshold.Move.isOracle (A i) n) (hM : Common.Sends Threshold.Move.isOracle A M) : let c := n + 4 * M + n₀ + own G M
    reach N (few S T ((model N.form).unapproved level)) A ≤
      loss G (fun κ => World.rom.nma65 true (forger G κ ((unlayer N.form).run ((relay N _).run A))) + fixedPoint c (moves M₀ M)) +
      collision c (moves M₀ M) + addedTerm (.counted (n + 4 * M)) G (n₀ + own G M) M + 1 / 2 ^ 2000 := by
  intro _
  obtain ⟨ok, room, s, c⟩ := f
  obtain ⟨-, m, calls⟩ := (relays G V N _).2.2 n M A hM
  have k := counted_by (forged N.form) ok room (calls hn) m
  refine (to_forged ok a S T level A).trans (add_le_add ?_ le_rfl)
  exact (add_of_near (near_ids (eight Core.toBooks) ok room (mono_counted _) (collide_counted _ _ (by positivity)) ((tools.meets _ _ _ _ _).1 _ _ (calls hn)) m
    (forged_ends ok room m)) (chance_nonneg ..)).trans (add_le_add (Forms.unforgeable G _ _ _ ⟨ok, s, c, k.1, k.2⟩) le_rfl)
theorem secret_few {N : Setting G V} {n₀ M₀ S₀ S T n M} (pre) {A} (f : Suffices N.form n₀ M₀ S₀ S T (n + 4 * M) M) (a : N.Apart)
    (hn : ∀ i, Law.Calls Threshold.Move.isOracle (A i) n) (hM : Common.Sends Threshold.Move.isOracle A M) : let c := n + 4 * M + n₀ + own G M
    reach N (few S T found) A ≤ loss G (fun κ => resigned G ((exposing N.form).run ((relay N _).run A)) pre κ + fixedPoint c (moves M₀ M)) +
      addedTerm (.counted (n + 4 * M)) G (n₀ + own G M) M + 1 / 2 ^ 2000 := by
  intro _
  obtain ⟨ok, room, s, c⟩ := f
  obtain ⟨-, m, calls⟩ := (relays G V N _).2.2 n M A hM
  have k := counted_by (naming N.form) ok room (calls hn) m
  refine (to_process ok a S T blank_found A).trans (add_le_add ?_ le_rfl)
  refine (add_of_near (near_ids (eight Core.toBooks) ok room (mono_counted _) (collide_counted _ _ (by positivity)) ((tools.meets _ _ _ _ _).1 _ _ (calls hn)) m
    (secret_ends ok room m)) (chance_nonneg ..)).trans (add_le_add ?_ le_rfl)
  have e0 (a b : ℕ) : (0 : ℝ) ≤ fixedPoint a b := by unfold fixedPoint; positivity
  exact (KeyOnly.againstClassical G _ _ _ ok s c k.1 k.2 true).1.trans (bound_once (e := fixedPoint (n + 4 * M + n₀ + own G M) (moves M₀ M)) _ pre (e0 _ _))
theorem forgery_few_by {N : Setting G V} {n₀ M₀ S₀ S T n d h M} (level : Fin 5) {B : Threshold.Adversary (onBytes N) (Forgery (types G V))}
    (f : Suffices N.form n₀ M₀ S₀ S T (2 * (n + d + h) + 4 * M) M) (a : N.Apart) (hv : (Gains.quantum n d h).Bounds Threshold.Move.isOracle B)
    (hM : Common.Sends Threshold.Move.isOracle B M) : let K := moves M₀ M + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := n₀ + own G M
    Near (reach N (few S T ((model N.form).unapproved level)) B) (loss G (fun κ => World.rom.nma65 true (forger G κ ((unlayer N.form).run ((relay N _).run B))) +
      v.search 1 (c + 4096 * K) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * K) (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M + 1 / 2 ^ 2000) := by
  intro K v c
  have m := ((relays G V N _).2.2 0 M B hM).2.1
  have hv' := relay_gains relays hv hM
  refine near_add (to_forged f.1 a S T level B) (near_up (near_ids (eight Core.toBooks) f.1 f.2.1 (mono_relayed n d h _) (collide_relayed _ _ _ _ _ (by positivity)) hv' m
    (forged_ends f.1 f.2.1 m)) le_rfl (add_le_add ?_ le_rfl)) ?_ (root_nonneg ..) (by positivity)
  · rw [← Forms.bound_eq]
    exact (wins_relayed (forged N.form) f hv' m false).2
  · exact add_nonneg (add_nonneg (loss_nonneg fun _ => add_nonneg (nma_nonneg _) (search_nonneg ..)) (collide_nonneg ..)) (added_nonneg' ..)
theorem secret_few_by {N : Setting G V} {n₀ M₀ S₀ S T n d h M} (pre) {B : Threshold.Adversary (onBytes N) Guess}
    (f : Suffices N.form n₀ M₀ S₀ S T (2 * (n + d + h) + 4 * M) M) (a : N.Apart) (hv : (Gains.quantum n d h).Bounds Threshold.Move.isOracle B)
    (hM : Common.Sends Threshold.Move.isOracle B M) : let K := moves M₀ M + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := n₀ + own G M
    Near (reach N (few S T found) B) (loss G fun κ => resigned G ((exposing N.form).run ((relay N _).run B)) pre κ +
      v.search 1 (c + 4096 * K) (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M + 1 / 2 ^ 2000) := by
  intro K v c
  have m := ((relays G V N _).2.2 0 M B hM).2.1
  have hv' := relay_gains relays hv hM
  refine near_add (to_process f.1 a S T blank_found B) (near_up (near_ids (eight Core.toBooks) f.1 f.2.1 (mono_relayed n d h _) (collide_relayed _ _ _ _ _ (by positivity)) hv' m
    (secret_ends f.1 f.2.1 m)) le_rfl (add_le_add ((wins_relayed (naming N.form) f hv' m true).1.trans (bound_once _ pre (sq_nonneg _))) le_rfl)) ?_
    (root_nonneg ..) (by positivity)
  exact add_nonneg (loss_nonneg fun _ => add_nonneg (add_nonneg (nma_nonneg _) (by positivity)) (search_nonneg ..)) (added_nonneg' ..)
theorem led_le (w : Log (layered D)) : #(led w) ≤ #(ids w) := card_le_card fun rid m => by
  obtain ⟨e, m, u⟩ := List.mem_filterMap.1 (List.mem_toFinset.1 m)
  refine List.mem_toFinset.2 (List.mem_filterMap.2 ⟨e, m, ?_⟩)
  rcases e with ⟨_, _, _, ⟨_, _ | _⟩, _⟩ | _ <;> simp_all
theorem few_self (S) (win : Goal (layered D) α) : fewIds S win = few S S win := by
  funext a g
  simp only [fewIds, few, and_iff_left_of_imp fun h : #(ids g.log) ≤ S => (led_le g.log).trans h]
theorem counted_holds : Counted := fun _ _ D _ _ _ S _ _ hG room =>
  ⟨fun _ hA hM => counted_by (T := S) (forged D) hG room hA hM, fun _ hA hM => counted_by (T := S) (naming D) hG room hA hM⟩
theorem unforgeable_holds : Unforgeable := fun _ _ _ _ _ _ S _ _ level _ f a hn hM => few_self S _ ▸ forgery_few (T := S) level f a hn hM
theorem secret_holds : Secret := fun _ _ _ _ _ _ S _ _ pre _ f a hn hM => few_self S _ ▸ secret_few (T := S) pre f a hn hM
theorem unforgeableBy_holds : UnforgeableBy := fun _ _ _ _ _ _ S _ _ _ _ level _ f a hv hM => few_self S _ ▸ forgery_few_by (T := S) level f a hv hM
theorem secretBy_holds : SecretBy := fun _ _ _ _ _ _ S _ _ _ _ pre _ f a hv hM => few_self S _ ▸ secret_few_by (T := S) pre f a hv hM
end MoulinMajority.Sealed.OnBytes.Ids
