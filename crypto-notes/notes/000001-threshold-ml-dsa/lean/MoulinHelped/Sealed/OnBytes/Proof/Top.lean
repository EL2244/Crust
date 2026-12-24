import MoulinHelped.Sealed.OnBytes.Proof.CountsGains
import MoulinHelped.Sealed.Proof.Inner.World
import MoulinHelped.Proof.Forms
import MoulinHelped.Probed.Main
/-! # From the steps of the proof to the claims -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinHelped.Sessions (types Room)
open Moulin.Proof
set_option exponentiation.threshold 6000
variable {G : Setup} {V : Type} {D : Form G V}

theorem near_next {a b c x x' e e' : ℝ} (h : Near a b x e) (h' : Near b c x' e') (e0 : 0 ≤ e) (x0 : 0 ≤ x') (c0 : 0 ≤ c + e') :
    Near a c (x + x') (e + e') := by
  have s := Real.sqrt_nonneg (c + e'); have s' : √(c + e') ≤ √(c + (e + e')) := Real.sqrt_le_sqrt (by linarith)
  have q := Real.sq_sqrt c0; have q' := Real.sq_sqrt (show 0 ≤ c + (e + e') by linarith)
  have hb : b ≤ (√(c + e') + x') ^ 2 := (Real.sqrt_le_iff.1 h').2
  have : √(b + e) ≤ √(c + (e + e')) + x' := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  unfold Near at *; linarith
theorem near_up {a b b' x x' e e' : ℝ} (h : Near a b x e) (hx : x ≤ x') (he : b + e ≤ b' + e') : Near a b' x' e' :=
  h.trans (add_le_add (Real.sqrt_le_sqrt he) hx)
theorem near_le {a b e : ℝ} (h : a ≤ b + e) : Near a b 0 e := (Real.sqrt_le_sqrt h).trans (le_add_of_nonneg_right le_rfl)
/-- The nine steps. -/
structure Nine : Prop where
  (opens : Opens) (toTables : ToTables) (toLogged : ToLogged) (toGuarded : ToGuarded) (toShut : ToShut) (toVeiled : ToVeiled) (toBooks : ToBooks) (toNames : ToNames) (toGame : ToGame)
/-- The added term before the game charges tests of verdicts. -/
def beforeTests (v : Gains) (G : Setup) (c M₀ M : ℕ) : ℝ := addedTerm v G c M₀ M - (M₀ + M : ℕ) / 2 ^ 183
/-- The five steps that read the output and the verdict. -/
structure Ends {α β : Type} (p : ℝ) (fin : α → Seats D → Box.X Bool) (pick : Pick D α β) (ver : β → State G → Box.X Bool)
    (A : Threshold.Adversary (layered D) α) : Prop where
  opens : p ≤ (keyed G).chance ((worldBy D fin).run A)
  guard : (logged G).chance ((worldBy D fin).run A) ≤ (guarded G).chance ((worldBy D fin).run A)
  books : (veiled G).chance ((worldBy D fin).run A) ≤ (lazilyBy G ver false).chance ((booksBy D pick).run A)
  names : ∀ (B : Unit → Calls G β) (v : Gains) M, Mono v → v.Bounds Call.marked B → Blind B M →
    Near ((lazilyBy G ver false).chance B) ((lazilyBy G ver true).chance B) (2 * v.hideX 1 0 (secrets G M / 2 ^ 512))
      (2 * v.hideE 1 0 (secrets G M / 2 ^ 512) + 2 * secrets G M ^ 2 / 2 ^ 513)
  game : (lazilyBy G ver true).chance ((booksBy D pick).run A) ≤ (gameProbed ver).chance ((unlayerBy D pick).run A)
/-- The same for a verdict on both states of the game. -/
structure EndsOn {α β : Type} (p : ℝ) (fin : α → Seats D → Box.X Bool) (pick : Pick D α β) (ver : β → GameState G → Box.X Bool)
    (A : Threshold.Adversary (layered D) α) : Prop where
  opens : p ≤ (keyed G).chance ((worldBy D fin).run A)
  guard : (logged G).chance ((worldBy D fin).run A) ≤ (guarded G).chance ((worldBy D fin).run A)
  books : (veiled G).chance ((worldBy D fin).run A) ≤ (lazilyOn G ver false).chance ((booksBy D pick).run A)
  names : ∀ (B : Unit → Calls G β) (v : Gains) M, Mono v → v.Bounds Call.marked B → Blind B M →
    Near ((lazilyOn G ver false).chance B) ((lazilyOn G ver true).chance B) (2 * v.hideX 1 0 (secrets G M / 2 ^ 512))
      (2 * v.hideE 1 0 (secrets G M / 2 ^ 512) + 2 * secrets G M ^ 2 / 2 ^ 513)
  game : (lazilyOn G ver true).chance ((booksBy D pick).run A) ≤ (gameOn ver).chance ((unlayerBy D pick).run A)
theorem near_on (h : Nine) (hG : G.Ok) {α β p fin ver n₀ M₀ S₀ M A} {pick : Pick D α β} {v : Gains} (few : M ≤ 2 ^ 64) (room : Room D.driver n₀ M₀ S₀ M) (mono : Mono v)
    (c0 : 0 ≤ v.collide 1 (own G M) (1 / 2 ^ 512)) (hv : v.Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M)
    (k : EndsOn p fin pick ver A) :
    Near p ((gameOn ver).chance ((unlayerBy D pick).run A)) (rootTerm v G (n₀ + own G M) M) (beforeTests v G (n₀ + own G M) M₀ M) := by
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
  have u₂' := near_next u₂ (near_le ((h.toVeiled G _ M few t).trans (add_le_add k.books le_rfl))) (by linarith) le_rfl
    (add_nonneg (z ..) p₃)
  have u₃ := near_next u₂' s₆ (by linarith) (by linarith)
    (add_nonneg (z ..) (by linarith))
  refine (Real.sqrt_le_sqrt k.opens).trans (near_up u₃ ?_ (add_le_add k.game ?_))
  · unfold rootTerm; linarith
  · unfold beforeTests addedTerm; linarith
theorem near_by (h : Nine) (hG : G.Ok) {α β p fin ver n₀ M₀ S₀ M A} {pick : Pick D α β} {v : Gains} (few : M ≤ 2 ^ 64) (room : Room D.driver n₀ M₀ S₀ M) (mono : Mono v)
    (c0 : 0 ≤ v.collide 1 (own G M) (1 / 2 ^ 512)) (hv : v.Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M)
    (k : Ends p fin pick ver A) :
    Near p ((gameProbed ver).chance ((unlayerBy D pick).run A)) (rootTerm v G (n₀ + own G M) M) (beforeTests v G (n₀ + own G M) M₀ M) :=
  near_on (ver := fun o z => ver o z.2) h hG few room mono c0 hv hM ⟨k.1, k.2, k.3, k.4, k.5⟩
theorem near_game (h : Nine) (hG : G.Ok) {n₀ M₀ S₀ M level A} {v : Gains} (few : M ≤ 2 ^ 64) (room : Room D.driver n₀ M₀ S₀ M) (mono : Mono v) (c0 : 0 ≤ v.collide 1 (own G M) (1 / 2 ^ 512))
    (hv : v.Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M) :
    Near (forgery D level A) ((gameProbed (KeyOnly.stock false false)).chance ((unlayer D).run A)) (rootTerm v G (n₀ + own G M) M) (beforeTests v G (n₀ + own G M) M₀ M) :=
  near_by (pick := forged D) h hG few room mono c0 hv hM
    ⟨h.opens G V D level A, h.toGuarded G V D A, h.toBooks G V D A n₀ M₀ S₀ M hG room hM, h.toNames G, h.toGame G V D A hG⟩
theorem unlayer_run {α β} (pick : Pick D α β) (A) : (unlayerBy D pick).run A () = aside Cell.law (Prod.fst <$> ((booksBy D pick).run A ()).serve route {}) := by
  have e : Hop.play ((fun r => (r.1.1, r.1.2, r.2)) <$> (first D).serve route {}) (Law.nest front route) (fun f s => Prod.fst <$> (lastBy pick f s.1).serve route s.2) A =
      Prod.fst <$> (Hop.play (first D) front (lastBy pick) A).serve route {} := by
    rw [Hop.play, Hop.play, Sessions.serve_bind', _root_.map_bind, bind_map_left]
    refine congrArg _ (funext fun y => ?_)
    rw [Sessions.serve_bind', _root_.map_bind, Sessions.serve_nest, bind_map_left]
  rw [books_play, ← e]; rfl
theorem unlayer_calls {α β A n} (pick : Pick D α β) (c : Move G → Bool) (h : Law.Calls (Sum.elim (fun y => c y.1) fun _ => false) ((booksBy D pick).run A ()) n) :
    Law.Calls c ((unlayerBy D pick).run A ()) n := by
  rw [unlayer_run]
  refine Pay.calls (P := fun _ => True) (Pay.map _ (Pay.serve (P := fun _ => True) (Pay.map _ (pay_route (P := fun _ => True) c
    ((Pay.ofCalls (k := 1) h fun _ => (Nat.mul_one _).ge).up (Nat.mul_one _).le) _)) (fun x s => ?_) _))
  rcases x with x | x
  · exact .ask x _ le_rfl fun _ => trivial
  · simp only [Common.keeps]; cases s x; exacts [fun _ _ => trivial, trivial]
theorem tests_by {α β n₀ M₀ S₀ M A} (pick : Pick D α β) (hG : G.Ok) (room : Room D.driver n₀ M₀ S₀ M) (hM : Common.Sends Threshold.Move.isOracle A M) (i) :
    Law.Calls Move.isPeek ((unlayerBy D pick).run A i) (M₀ + M) :=
  unlayer_calls pick _ (books_tests hG (Pay.calls (P := fun _ => True) ((Pay.ofCalls (k := 1) room.2.2.1 fun x => by
    rcases x with _ | _ | _ | _ | x <;> first | exact Nat.zero_le _ | cases x <;> first | exact Nat.zero_le _ | exact le_rfl).up (Nat.mul_one _).le)) hM)
theorem counted_by {α β n₀ M₀ S₀ n M A} (pick : Pick D α β) (hG : G.Ok) (room : Room D.driver n₀ M₀ S₀ M) (hA : ∀ i, Law.Calls Threshold.Move.isOracle (A i) n)
    (hM : Common.Sends Threshold.Move.isOracle A M) : (∀ i, Law.Calls Move.isOra ((unlayerBy D pick).run A i) (n + n₀ + own G M)) ∧
      Common.Sends Move.isOra ((unlayerBy D pick).run A) (moves M₀ M) := by
  refine ⟨fun _ => ?_, (unlayer_passes hG room hM).2⟩
  have c := books_calls (pick := pick) (o := 1) (m := 0) (e := 0) (j := 1) (q := n) hG (Sum.elim (fun y => y.1.isOra) fun _ => false)
    (fees_of _ (fun _ => le_rfl) (fun x _ w => by simpa using w) (fun _ => le_rfl) fun _ _ => rfl) room.2.1 (fun _ => le_rfl) (fun _ => Nat.zero_le _)
    (fun _ _ => Nat.zero_le _) hM (.inr hA)
  have := fee_le G M; have : fee G 1 0 0 * M ≤ fee G 1 0 1 * M := Nat.mul_le_mul_right _ (by unfold fee; omega)
  exact Law.calls_mono (unlayer_calls pick _ c) (by omega)
theorem counted_holds : Counted := fun _ _ D _ _ _ _ _ _ hG room hA hM => counted_by (forged D) hG room hA hM
theorem collide_counted (n c : ℕ) {μ : ℝ} (h : 0 ≤ μ) : 0 ≤ (Gains.counted n).collide 1 c μ := by
  have : (0 : ℝ) ≤ ((n + c : ℕ) : ℝ) * ((n + c : ℕ) - 1) := by
    rcases Nat.eq_zero_or_pos (n + c) with e | e
    · simp [e]
    · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (Nat.one_le_cast.2 e))
  simp only [Gains.counted]; push_cast at this ⊢; rw [one_mul]; positivity
theorem collide_quantum (n d k c : ℕ) {μ : ℝ} (h : 0 ≤ μ) : 0 ≤ (Gains.quantum n d k).collide 1 c μ := by simp only [Gains.quantum]; positivity
theorem search_le (n d k : ℕ) {c c' : ℕ} {μ : ℝ} (h : 0 ≤ μ) (l : c ≤ c') : max 0 ((Gains.quantum n d k).search 1 c μ) ≤ (Gains.quantum n d k).search 1 c' μ := by
  have : (c : ℝ) ≤ c' := Nat.cast_le.2 l
  simp only [Gains.quantum]
  refine max_le (sq_nonneg _) ?_
  gcongr
theorem bound_eq (G A P e) : KeyOnly.boundTested G false A P e = P / 2 ^ 183 + loss G fun κ => World.rom.nma65 true (forgerProbed G κ A) + e := by
  unfold KeyOnly.boundTested loss
  refine congrArg _ (congrArg _ (sum_congr rfl fun κ _ => ?_))
  rw [KeyOnly.advantageProbed, if_neg Bool.false_ne_true, add_zero]
  exact congrArg (fun x : ℝ => 1.07 * (x + e) ^ (511 / 512 : ℝ) + 1 / 2 ^ 133) (Forms.nma_eq _)
theorem steps_le {M₀ M} (s : Clean.Sizes G (moves M₀ M)) {n₀ S₀} (room : Room D.driver n₀ M₀ S₀ M) : M ≤ 2 ^ 64 := room.2.2.2.2.2.1.trans s.2.1
theorem added_nonneg (G : Setup) (n c M₀ M : ℕ) : 0 ≤ beforeTests (.counted n) G c M₀ M := by
  have a₁ := ((mono_counted n).hide _ _ _ _ (le_refl c) (show (0 : ℝ) ≤ secrets G M / 2 ^ 512 by positivity) le_rfl).2.2.2
  have a₂ := ((mono_counted n).hide _ _ _ _ (le_refl c) (show (0 : ℝ) ≤ 1 / 2 ^ 384 by positivity) le_rfl).2.2.2
  have a₃ := ((mono_counted n).fresh _ _ M _ (le_refl c) (show (0 : ℝ) ≤ 1 / 2 ^ 384 by positivity)).2.2.2
  have a₄ := collide_counted n c (show (0 : ℝ) ≤ 1 / 2 ^ 512 by positivity)
  have a₅ : (0 : ℝ) ≤ 6 * secrets G M ^ 2 / 2 ^ 513 := by positivity
  have a₆ : (0 : ℝ) ≤ M * G.n / 2 ^ 256 := by positivity
  have a₇ : (0 : ℝ) ≤ M / 2 ^ 183 := by positivity
  unfold beforeTests addedTerm; linarith
theorem add_of_near {p x : ℝ} {n c M₀ M : ℕ} (u : Near p x (rootTerm (.counted n) G c M) (beforeTests (.counted n) G c M₀ M)) (x0 : 0 ≤ x) :
    p ≤ x + beforeTests (.counted n) G c M₀ M := by
  rw [show rootTerm (.counted n) G c M = 0 by simp only [rootTerm, Gains.counted, mul_zero, add_zero], Near, add_zero] at u
  exact (Real.sqrt_le_sqrt_iff (add_nonneg x0 (added_nonneg ..))).1 u
theorem wins_by {α n₀ M₀ S₀ n d k M} {A : Threshold.Adversary (layered D) α} (pick : Pick D α Win) (all : Bool) (f : Fits D n₀ M₀ S₀ (n + d + k) M)
    (hv : (Gains.quantum n d k).Bounds Threshold.Move.isOracle A) (m : Common.Sends Threshold.Move.isOracle A M) :
    let N := moves M₀ M + 2; let v := Gains.quantum n d k; let c := n₀ + own G M
    (gameProbed (KeyOnly.stock all false)).chance ((unlayerBy D pick).run A) ≤ KeyOnly.boundTested G all ((unlayerBy D pick).run A) (M₀ + M) (v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) +
      v.collide 1 (c + 1024 * N) (1 / 2 ^ 512) := by
  intro N v c
  obtain ⟨ok, room, hs, hn⟩ := f
  obtain ⟨hv', hS⟩ := unlayer_passes (pick := pick) ok room m
  replace hv' : (v.under (max · 1) c).Bounds Move.isOra _ := hv' _ hv
  replace hn : n + d + k + c ≤ 2 ^ 258 := by omega
  clear_value c
  refine (KeyOnly.wins_ofTested ok hs.1 hs.2.1 hs.2.2.1 (hs.2.2.2.trans (by norm_num)) _ _ hv' hS (tests_by pick ok room m)
    (e := v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) (fun j hj => ?_) (fun j hj => ⟨?_, ?_, ?_⟩) all).2.trans (le_of_eq ?_)
  · simp only [Gains.under, max_self, one_mul]
    exact search_le n d k (by positivity) (by omega)
  · simp only [Gains.under, max_self, v]; simp only [Gains.quantum]; unfold Moulin.Proof.Chain.eCell; positivity
  · have := KeyOnly.fresh_small (n := 1 * n + (j + c + 1 * k)) (by omega) hs.2.2.1
    simp only [Gains.under, max_self, one_mul c, v]; simp only [Gains.quantum]; exact_mod_cast this
  · simp only [Gains.under, max_self]; exact le_rfl
  · simp only [Gains.under, max_self, one_mul, N, Nat.add_comm c]
/-! ## The gains of a quantum adversary behind a relay that adds one private call to each call and makes m calls of its own -/
abbrev relayed (n d k m : ℕ) : Gains := (Gains.quantum n d k).under (· + 1) m
theorem mono_relayed (n d k m : ℕ) : Mono (relayed n d k m) := by
  refine ⟨fun c c' μ μ' l a b => ?_, fun c c' j μ l a => ?_, fun c c' μ l a => ?_⟩ <;> simp only [relayed, Gains.under, Gains.quantum] <;>
    have l' : (c : ℝ) ≤ c' := Nat.cast_le.2 l
  · exact ⟨by gcongr, by push_cast; gcongr, by positivity, by positivity⟩
  · exact ⟨by push_cast; gcongr, by push_cast; gcongr, by positivity, by positivity⟩
  · push_cast; gcongr
theorem collide_relayed (n d k m c : ℕ) {μ : ℝ} (h : 0 ≤ μ) : 0 ≤ (relayed n d k m).collide 1 c μ := by
  simp only [relayed, Gains.under, Gains.quantum]; positivity
theorem search_relayed (n d k m : ℕ) {c c' : ℕ} {μ : ℝ} (h : 0 ≤ μ) (l : c ≤ c') :
    max 0 ((relayed n d k m).search 1 c μ) ≤ (relayed n d k m).search 1 c' μ := by
  have : (c : ℝ) ≤ c' := Nat.cast_le.2 l
  simp only [relayed, Gains.under, Gains.quantum]
  refine max_le (sq_nonneg _) ?_
  push_cast; gcongr
/-- Both bounds of the game with tests for the reduction around an adversary with these gains. -/
theorem wins_relayed {α n₀ M₀ S₀ n d k m M} {A : Threshold.Adversary (layered D) α} (pick : Pick D α Win) (f : Fits D n₀ M₀ S₀ (2 * (n + d + k) + m) M)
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
theorem under_of (h : Nine) : UnforgeableUnder := fun G V D n₀ M₀ S₀ n d k m M level A f hv hM => by
  intro N v c
  refine near_up (near_game h f.1 (level := level) (steps_le f.2.2.1 f.2.1) f.2.1 (mono_relayed n d k m) (collide_relayed _ _ _ _ _ (by positivity)) hv hM) le_rfl ?_
  have w := (wins_relayed (forged D) f hv hM false).2
  simp only [bound_eq] at w
  have e (a b c d : ℝ) : a + b + c + (d - a) = b + c + d := by ring
  exact (add_le_add w le_rfl).trans_eq (e ..)
theorem classical_of (h : Nine) : Unforgeable := fun G V D n₀ M₀ S₀ n M level A ⟨ok, room, s, c⟩ a m => by
  intro _
  have k := counted_holds G V D n₀ M₀ S₀ n M A ok room a m
  exact (add_of_near (near_game h ok (level := level) (steps_le s room) room (mono_counted n) (collide_counted _ _ (by positivity)) ((tools.meets _ _ _ _ _).1 A n a) m)
    (chance_nonneg ..)).trans (by
      have w := Probed.unforgeable G _ _ _ _ ⟨ok, s, c, k.1, k.2⟩ (tests_by (forged D) ok room m)
      unfold Probed.forgery at w; unfold beforeTests; exact (add_le_add w le_rfl).trans_eq (by ring))
theorem quantum_from (h : Nine) : UnforgeableQuantum := fun G V D n₀ M₀ S₀ n d k M level A f caps m => by
  intro N v c
  have hv := (tools.meets _ _ _ _ Threshold.Move.isOracle).2 A n d k caps
  refine near_up (near_game h f.1 (level := level) (steps_le f.2.2.1 f.2.1) f.2.1 (mono_quantum n d k) (collide_quantum _ _ _ _ (by positivity)) hv m) le_rfl ?_
  have w := wins_by (forged D) false f hv m
  simp only [bound_eq] at w
  have e (a b c d : ℝ) : a + b + c + (d - a) = b + c + d := by ring
  exact (add_le_add w le_rfl).trans_eq (e ..)
end MoulinHelped.Sealed.OnBytes
