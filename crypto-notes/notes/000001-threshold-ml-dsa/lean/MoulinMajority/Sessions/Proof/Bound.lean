import MoulinMajority.Sessions.Proof.Ideal
import MoulinMajority.Sessions.Proof.Top
open Common Common.Hop Common.Threshold MoulinMajority.Clean
noncomputable section
namespace MoulinMajority.Sessions
open Classical Finset Function Moulin.Proof
open Common (Layer Game Gains Nothing onBelow)
open Common.Hop (tools)
open Shared.Games
open Common hiding put put_self put_ne
open Moulin.Proof.Box (Ora X)
set_option exponentiation.threshold 6000
variable {G : Setup} {V α β O Q Q' Z : Type} {R : Q → Type} {R' : Q' → Type} {Y : Type} {D : Form G V Y}

structure Upto (c : Q → Bool) (p : Prog Q R α) (n : ℕ) : Prop where out : Law.Calls c p n
variable {c : Q → Bool} {c' : Q' → Bool} {n m : ℕ}
theorem Upto.ret (a : α) : Upto c (pure a : Prog Q R α) n := ⟨trivial⟩
theorem Upto.mono {p : Prog Q R α} (h : Upto c p n) (l : n ≤ m) : Upto c p m := ⟨Law.calls_mono h.1 l⟩
theorem Upto.bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Upto c p n) (h' : ∀ a, Upto c (f a) m) : Upto c (p >>= f) (n + m) :=
  ⟨calls_le h.1 (fun a => (h' a).1) le_rfl⟩
theorem Upto.then {p : Prog Q R α} {f : α → Prog Q R β} (h : Upto c p 0) (h' : ∀ a, Upto c (f a) m) : Upto c (p >>= f) m :=
  (h.bind h').mono (Nat.zero_add m).le
theorem Upto.map {p : Prog Q R α} (f : α → β) (h : Upto c p n) : Upto c (f <$> p) n := ⟨Law.calls_map.2 h.1⟩
theorem Upto.each {k : ℕ} {f : Fin k → Prog Q R α} (h : ∀ j, Upto c (f j) n) : Upto c (Common.each k f) (k * n) := ⟨calls_each fun j => (h j).1⟩
theorem Upto.each₀ {k : ℕ} {f : Fin k → Prog Q R α} (h : ∀ j, Upto c (f j) 0) : Upto c (Common.each k f) 0 := Upto.each h
theorem Upto.mapM {A : Type} {f : A → Prog Q R α} (h : ∀ j, Upto c (f j) n) (l : List A) : Upto c (l.mapM f) (l.length * n) := by
  induction l with
  | nil => exact .ret _
  | cons a l ih => rw [List.mapM_cons]; exact ((h a).bind fun _ => ih.bind (m := 0) fun _ => .ret _).mono (by simp [Nat.add_mul, Nat.add_comm])
theorem Upto.ask (x : Q) (f : R x → α) (h : (c x).toNat ≤ n) : Upto c (.ask x fun y => .ret (f y)) n := ⟨h, fun _ => trivial⟩
theorem Upto.via {p : Prog Q R α} {r : (x : Q) → Prog Q' R' (R x)} (h : Upto c p n) (u : ∀ x, Upto c' (r x) (c x).toNat) : Upto c' (p.via r) n := by
  induction p generalizing n with
  | ret a => exact .ret _
  | draw q k ih => exact ⟨fun b m => (ih b ⟨h.1 b m⟩).1⟩
  | ask x k ih => exact (Upto.bind (p := r x) (u x) fun y => ih y ⟨h.1.2 y⟩).mono (Nat.add_sub_of_le h.1.1).le
theorem Upto.any (p : Prog Q R α) : Upto (fun _ => false) p 0 := ⟨calls_none p⟩
theorem Upto.spends {p : Prog Q R α} (h : Upto c p n) {P : α → ℕ → Prop} (l : n ≤ m) (u : ∀ a k, m - n ≤ k → P a k) : Law.Spends c p m P :=
  Law.spends_of_calls h.1 l u

def Need.tests : Need G → Bool | .check .. => true | _ => false
theorem tests_send (t late) (a : Run G O O Q R β) (p) : Upto Need.tests (send t late a p) 0 := by
  cases p with
  | send s k =>
    unfold send; dsimp only; split_ifs
    exacts [Upto.then (.each₀ fun _ => ⟨le_rfl, fun _ => trivial⟩) fun _ => .ret _, .ret _]
  | _ => exact .ret _
theorem tests_goOn (t : Task G) (a p) : Upto Need.tests (proceed t a p) 0 :=
  Upto.then ((Upto.any _).via fun z => .ask (Need.ora z) id le_rfl) fun _ => tests_send ..
theorem tests_hear (t late) (a : Run G O O Q R β) (r handed tags) : Upto Need.tests (hear t late a r handed tags) G.n := by
  unfold hear; split
  exacts [(Upto.bind (m := 0) (.each (n := 1) fun _ => ⟨by exact ⟨le_rfl, fun _ => trivial⟩⟩) fun _ => .ret _).mono (by omega), .ret _]
theorem tests_step (level) (i : MoulinMajority.Party G) (l v m k) (x : Command (types G V) ⊕ In G) : Upto Need.tests (step level i l v m k x) G.n := by
  unfold step; split
  · unfold begin; split_ifs
    exacts [(Upto.then (.each₀ fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) fun _ =>
      Upto.then (tests_send ..) fun _ => .ret _), .ret _]
  · cases m.phases 0
    · exact .ret _
    show Upto _ (sign ..) _; unfold sign; split
    · split_ifs
      exacts [Upto.then (tests_goOn ..) fun _ => .ret _, .ret _]
    · exact .ret _
  · split
    · exact .ret _
    split
    · refine (tests_hear ..).bind (m := 0) fun y => ?_
      rcases y with _ | y | y
      exacts [.ret _, .ret _, Upto.then (tests_goOn ..) fun _ => .ret _]
    split
    swap; · exact .ret _
    refine (tests_hear ..).bind (m := 0) fun y => ?_
    rcases y with _ | y | p
    · exact .ret _
    · exact .ret _
    cases p with
    | done κ =>
      show Upto _ (commit ..) _; unfold commit; dsimp only; split
      exacts [Upto.then (tests_goOn ..) fun _ => .ret _, .ret _]
    | _ => exact (tests_send ..).map _
  · exact .ret _
  · exact .ret _
theorem world_steps (c : Sys G → Bool) (k : Need G → Bool) (w : ℕ) (h : ∀ i n x, Upto c (Need.sys i n x) (k x).toNat) (h' : ∀ p, c (.key p) = false)
    (h₀ : ∀ z, c (.ora z) = false) (st : ∀ i l v m r (x : Command (types G V) ⊕ In G), Upto k (step D.level i l v m r x) w) :
    Upto c (opening D) 0 ∧ (∀ x s, ¬ x.isOracle → Upto c (moving (D := D) x s) w) ∧ ∀ {α} fin (f : α) s, Upto c (closing (D := D) fin f s) 0 := by
  have ora {α} (p : X α) : Upto c (p.via fun z => (.ask (.ora z) .ret : Caller' G _)) 0 := (Upto.any p).via fun z => .ask _ id (by simp [h₀])
  refine ⟨(ora _).then fun _ => Upto.then (Upto.mapM (n := 0) (fun p => .ask _ _ (by simp [h'])) _) fun _ => .ret _, fun x s u => ?_, fun _ _ _ => ora _⟩
  cases x with
  | oracle => exact (u rfl).elim
  | corrupt => exact .ret _
  | ideal _ x => exact x.elim
  | step i run x =>
    rw [moving]; split_ifs
    exacts [⟨fun v _ => (((st ..).via (h i _)).map _).1⟩, .ret _]
theorem upto_left {c : Sys G → Bool} {p : Caller' G α} (h : Upto c p n) : Upto (onBelow c) (left p) n := h.via fun x => .ask (Sum.inl x) id le_rfl
variable {fin : Log (plain D) → α → X Bool}
theorem world_profile (o : Sys G → Bool) (h : ∀ z, o (.ora z) = true) (h' : ∀ k x, o (.ask k x) = true) :
    (world D fin).Profile Threshold.Move.isOracle o id := fun x s u => by
  cases x with
  | oracle z =>
    rcases z with z | z
    exacts [⟨.ask (.inl (.ora z)) .ret, rfl, fun k => And.intro (h z) ⟨le_rfl, fun _ => trivial⟩⟩,
      ⟨.ask (.inl (.ask z.1 z.2)) .ret, rfl, fun k => And.intro (h' ..) ⟨le_rfl, fun _ => trivial⟩⟩]
  | _ => cases u
theorem world_checks {A M} (hM : Common.Sends Threshold.Move.isOracle A M) : Law.Calls checks ((world D fin).run A ()) (M * G.n) := by
  obtain ⟨a, b, c⟩ := world_steps (D := D) checks Need.tests G.n (fun i n x => by cases x <;> exact ⟨le_rfl, fun _ => trivial⟩) (fun _ => rfl) (fun _ => rfl) (tests_step _)
  have e : (fun x : Sys G => !!checks x) = checks := funext fun _ => Bool.not_not _
  have := (tools.passes _ _ _ _ _ _ _ _ (world D fin) _ (!checks ·) id (world_profile _ (fun _ => rfl) fun _ _ => rfl)).2.1 A (M * G.n)
    ((tools.owns _ _ _ _ _ _ _ _ (world D fin) _ _ A M hM).2.1 (fun _ m => m * G.n) _ ⟨fun _ => by
      rw [e]; exact (upto_left a).spends (Nat.zero_le _) fun _ _ => id, fun x s m u => by
      rw [e]; exact (upto_left (b x s u)).spends (by nlinarith) fun _ _ v => by rwa [Nat.succ_mul, Nat.add_sub_cancel] at v,
      fun f s m => by rw [e]; exact ((upto_left (c _ f s)).mono (Nat.zero_le _)).1⟩) ()
  rwa [e] at this
def Sys.named : Sys G → Bool | .ask .. => true | _ => false
theorem box_quiet {p : Prog (Sys G ⊕ Empty) (Two Sys.Ans Nothing) α} (h : Upto (onBelow Sys.named) p 0) (s) :
    Upto (onBelow isAsk) (p.serve ((toBox G).inner Nothing) s) 0 := by
  induction p generalizing s with
  | ret a => exact .ret _
  | draw q k ih => exact ⟨fun b m => (ih b ⟨h.1 b m⟩ s).1⟩
  | ask x k ih =>
    rcases x with x | x
    swap; · exact x.elim
    refine Upto.then (p := (toBox G).inner Nothing (.inl x) s) ?_ fun y => ih y.1 ⟨Law.calls_mono (h.1.2 y.1) (Nat.sub_le ..)⟩ y.2
    cases x with
    | ask => exact absurd h.1.1 (Nat.not_succ_le_zero 0)
    | key p => simp only [Layer.inner, toBox]; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, .ret _]
    | _ => exact ⟨le_rfl, fun _ => trivial⟩
theorem world_gains {A M} {v : Gains} (hv : v.Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M) :
    (v.under (max · 1) 0).Bounds isAsk ((toBox G).run ((world D fin).run A)) := by
  obtain ⟨a, b, c⟩ := world_steps (D := D) Sys.named (fun _ => false) 0 (fun i n x => by cases x <;> exact ⟨le_rfl, fun _ => trivial⟩) (fun _ => rfl)
    (fun _ => rfl) fun _ _ _ _ _ _ => .any _
  have p := (tools.passes _ _ _ _ _ _ _ _ (world D fin) _ asks id (world_profile _ (fun _ => rfl) fun _ _ => rfl)).2.2 _ _ _ _ (toBox G) isAsk (max · 1)
    fun x s u => by
      cases x with
      | ora z => exact ⟨.ask (.inr z) .ret, rfl, fun k => And.intro (le_max_right ..) fun _ => trivial⟩
      | ask k x => exact ⟨.ask (.inl (.ask k x)) .ret, rfl, fun k => And.intro rfl ⟨le_max_left .., fun _ => trivial⟩⟩
      | _ => cases u
  rw [← tools.composes]
  simpa using (tools.passes _ _ _ _ _ _ _ _ ((world D fin).comp (toBox G)) _ isAsk _ p).1 ⟨⟨⟨⟨([], Classical.choice (by
      obtain ⟨y, -⟩ := (fixed (fun z => (Ora.law z).support_nonempty.some) (D.driver.serve core .init)).support_nonempty
      exact ⟨y.1.1⟩)), []⟩, [], fun _ _ => {}, fun _ _ => none⟩, ()⟩⟩ A v _
    ((tools.owns _ _ _ _ _ _ _ _ _ _ _ A M hM).1 (fun _ => True) 0 ⟨fun _ => ((box_quiet (upto_left a) ()).map _).spends le_rfl fun _ _ _ => trivial,
      fun x s u _ => ((box_quiet (upto_left (b x s.1 u)) s.2).map _).spends le_rfl fun _ _ _ => trivial,
      fun f s _ => ((box_quiet (upto_left (c _ f s.1)) s.2).then fun _ => .ret _).1⟩) hv
theorem near (hG : G.Ok) {n₀ M₀ S₀ M A x} {v : Gains} {win : Goal (plain D) α} (same : ∀ f c, (fun b => decide b) <$> win f c = lift (fin c.log f))
    (hv : v.Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M) (_ : Room D.driver n₀ M₀ S₀ M)
    (h : (ideal' G).chance ((world D fin).run A) ≤ x) : Near ((model D).adv (.random (Oracle.law G)) G.corrupt win A) x (v.hideX 1 0 (1 / 2 ^ 512))
      (v.hideE 1 0 (1 / 2 ^ 512) + slack G M) := by
  have := hops _ _ _ (world_gains (fin := fin) hv hM) (world_checks hM)
  simp only [Gains.under, max_self, mul_zero, add_zero, Nat.cast_mul] at this
  exact (Real.sqrt_le_sqrt (plain_le win same A)).trans (this.trans (add_le_add (Real.sqrt_le_sqrt (add_le_add h le_rfl)) le_rfl))
theorem toGame_holds : ToGame := fun G V Y D A v n₀ M₀ S₀ M hG room hv hM => near hG judged_eq hv hM room (ideal_le hG room
  (fun g _ f _ _ _ J => (last_step hG (ora g) f J).trans_eq (congrArg (· true) (OneKey.fixed_second' ..).symm)) A hM)
theorem sameReplies : SameReplies := fun G V Y D A v n₀ M₀ S₀ M hG room hv hM => near (fin := fun _ b => pure b) hG
  (fun b _ => congrArg Prog.ret (by cases b <;> simp)) hv hM room (ideal_le hG room (fun _ _ _ _ _ _ _ => le_rfl) A hM)

variable {o : Move G ⊕ Cell G → Bool} {k e : ℕ}
def Costs (o : Move G ⊕ Cell G → Bool) (k e : ℕ) : Prop :=
  (∀ x, ¬ Move.isOra x → (o (.inl x)).toNat ≤ k) ∧ ∀ z, (o (.inr z)).toNat ≤ e
theorem few_move (h : Costs o k e) (x) (u : ¬ Move.isOra x) : Upto o (move x) k := ⟨h.1 x u, fun _ => trivial⟩
theorem few_counts (h : Costs o k e) : Upto o (counts (G := G)) (2 * k) :=
  (Upto.bind (few_move h .look nofun) fun _ => Upto.bind (m := 0) (few_move h (.online .look) nofun) fun _ => .ret _).mono (by omega)
theorem few_cell (h : Costs o k e) (x : Use G) : Upto o (cell x) e := .ask (Sum.inr _) id (h.2 _)
theorem few_play (h : Costs o k e) (i n t) {x} (u : ¬ Move.isOra x) (said at') : Upto o (play i n t x said at') (5 * k + G.n * e) := by
  refine ((few_counts h).bind fun _ => Upto.bind (.map _ (few_move h x u)) fun y => (few_counts h).bind (m := G.n * e) fun _ => ?_).mono (by omega)
  cases y <;> dsimp only
  case sent => split_ifs; exacts [.ret _, .map _ (.each fun _ => few_cell h _)]
  all_goals exact .ret _
theorem few_answer (hG : G.Ok) (h : Costs o k e) (b : Books D) (i n r x) : Upto o (answer b i n r x) (645 * k + 3 * (G.n * e)) := by
  have one {n t x said at' β} {f : _ → Both G β} (u : ¬ Move.isOra x) (w : ∀ y, Upto o (f y) 0) :
      Upto o (play i n t x said at' >>= f) (5 * k + G.n * e) := (few_play h i n t u said at').bind w
  have two {n t l past ls tags β} {f : _ → Both G β} (w : ∀ y, Upto o (f y) (5 * k + G.n * e)) :
      Upto o (failing b i n t l past ls tags >>= f) (645 * k + 3 * (G.n * e)) :=
    (Upto.bind (.map _ (.each fun _ => .map _ (few_cell h _))) w).mono (by omega)
  unfold answer; dsimp only; split
  · split_ifs with u
    swap; · exact .ret _
    refine (Upto.bind (n := 640 * k) ?_ fun _ => Upto.bind (.each (n := 2 * e) fun j => ?_) fun _ => one (by nofun) fun _ => .ret _).mono
      (by rw [Nat.mul_left_comm]; omega)
    · unfold startRuns; cases b.nonces.lookup _
      swap; · exact .ret _
      refine (Upto.bind (m := 0) (.mapM (n := 5 * k) (fun j => ((few_counts h).bind fun _ => Upto.bind (few_move h (.start j _) nofun) fun _ =>
        (few_counts h).bind (m := 0) fun _ => .ret _).mono (by omega)) _) fun _ => .ret _).mono ?_
      have := (card_le_card u.1.1).trans (Packed.card_on_le hG _)
      rw [length_sort]; nlinarith
    · split_ifs
      exacts [((few_cell h _).bind fun _ => (few_cell h _).bind (m := 0) fun _ => .ret _).mono (by omega), .ret _]
  · split
    · split_ifs
      exacts [(one (by nofun) fun _ => .ret _).mono (by omega), .ret _]
    · exact .ret _
  · split
    · exact .ret _
    split <;> split
    exacts [two fun _ => one (by nofun) fun _ => .ret _, .ret _, two fun _ => one (by nofun) fun _ => .ret _, .ret _]
  · exact .map _ ((few_move h (.abort _) nofun).mono (by omega))
  · exact .ret _
theorem few_steps (hG : G.Ok) (h : Costs o k e) {n₀} (hD : Law.Calls (fun x => o (.inl x)) D.driver n₀) : Upto o ((toGame D).first ()) (n₀ + k) ∧
    (∀ x s, ¬ x.isOracle → Upto o ((toGame D).host x s) (645 * k + 3 * (G.n * e))) ∧ ∀ f s, Upto o ((toGame D).last f s) k := by
  refine ⟨Upto.bind ((Upto.mk hD).via fun x => .ask (Sum.inl x) id le_rfl) fun _ => Upto.bind (m := 0) (few_move h (.online .look) nofun) fun _ =>
      Upto.then (Upto.mapM (n := 0) (fun _ => ⟨by exact fun _ _ => trivial⟩) _) fun _ => .ret _, fun x s u => ?_,
    fun f s => Upto.bind (m := 0) (few_move h (.online .look) nofun) fun _ => .ret _⟩
  cases x with
  | oracle => exact (u rfl).elim
  | corrupt => exact .ret _
  | ideal _ x => exact x.elim
  | step i run x =>
    simp only [toGame, relay, front]; split_ifs
    exacts [(few_answer hG h ..).map _, .ret _]
theorem own_moves {o : Move G → Bool} (hG : G.Ok) (h : ∀ x, ¬ Move.isOra x → (o x).toNat ≤ k) {n₀ A M} (hD : Law.Calls o D.driver n₀)
    (hM : Common.Sends Threshold.Move.isOracle A M) : (toGame D).Own Threshold.Move.isOracle (onBelow o) A (n₀ + 645 * k * M + 2 * k) := by
  obtain ⟨a, b, c⟩ := few_steps (D := D) (o := onBelow o) (e := 0) hG ⟨h, fun _ => le_rfl⟩ hD
  exact (tools.owns _ _ _ _ _ _ _ _ (toGame D) _ _ A M hM).2.1 (fun _ m => 645 * k * m + k) _ ⟨fun _ => a.spends (by omega) fun _ _ u => by omega,
    fun x s m u => (b x s u).spends (by nlinarith) fun _ _ u => by rw [Nat.mul_succ] at u; omega, fun f s m => ((c f s).mono (by omega)).1⟩
theorem passes' (hG : G.Ok) {n₀ M₀ S₀ M A} {v : Gains} (room : Room D.driver n₀ M₀ S₀ M) (hv : v.Bounds Threshold.Move.isOracle A)
    (hM : Common.Sends Threshold.Move.isOracle A M) : (v.under (max · 1) n₀).Bounds Move.isOra ((toGame D).run A) ∧
      Common.Sends Move.isOra ((toGame D).run A) (moves M₀ M) := by
  have p := tools.passes _ _ _ _ _ _ _ _ (toGame D) Threshold.Move.isOracle Move.isOra (max · 1) fun x s u => by
    cases x with
    | oracle z =>
      rcases z with z | ⟨k, x⟩
      · exact ⟨.ask (.inl (.online (.ora z))) .ret, rfl, fun k => And.intro rfl ⟨le_max_left .., fun _ => trivial⟩⟩
      simp only [toGame, relay, front]
      cases s.shown.find? fun p => decide (p.2 = k ∧ p.1 = x.pair)
      exacts [⟨.ask (.inr (.base k x)) .ret, rfl, fun k => And.intro (le_max_right ..) fun _ => trivial⟩,
        ⟨.ask (.inr (.own _ x)) .ret, rfl, fun k => And.intro (le_max_right ..) fun _ => trivial⟩]
    | _ => cases u
  refine ⟨p.1 ⟨⟨⟨([], Classical.choice (by
      obtain ⟨y, -⟩ := (fixed (fun z => (Ora.law z).support_nonempty.some) (D.driver.serve core .init)).support_nonempty
      exact ⟨y.1.1⟩)), []⟩, [], [], [], [], fun _ _ => none, fun _ _ => none⟩⟩ A v _
    (by simpa using own_moves (k := 0) hG (fun x u => by simpa using u) room.2.1 hM) hv, p.2.1 A _ ?_⟩
  simpa [moves] using own_moves (k := 1) hG (fun x _ => Bool.toNat_le _) room.2.2.1 hM

theorem quantum_of (ok : G.Ok) {n₀ M₀ S₀ M n d h A} {v : Gains} (room : Room D.driver n₀ M₀ S₀ M) (hs : Sizes G (moves M₀ M))
    (hn : n + d + h + n₀ ≤ 2 ^ 258) (hv : v.Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M)
    (e : let q := Gains.quantum n d h; v.hideX 1 = q.hideX 1 ∧ v.hideE 1 = q.hideE 1 ∧ v.search 1 = q.search 1 ∧ v.collide 1 = q.collide 1 ∧
      v.freshX 1 = q.freshX 1 ∧ v.freshE 1 = q.freshE 1) : let N := moves M₀ M + 2; let q := Gains.quantum n d h
    Near (forgery D A) (KeyOnly.bound G false ((toGame D).run A) (q.search 1 (n₀ + 4096 * N) (1 / 2 ^ 512)) +
      q.collide 1 (n₀ + 1024 * N) (1 / 2 ^ 512)) (q.hideX 1 0 (1 / 2 ^ 512)) (q.hideE 1 0 (1 / 2 ^ 512) + slack G M) := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := e
  obtain ⟨hv', hS⟩ := passes' ok room hv hM
  have near := toGame_holds G V Y D _ _ n₀ M₀ S₀ M ok room hv hM
  rw [e₁, e₂] at near
  refine near.trans (add_le_add (Real.sqrt_le_sqrt (add_le_add ?_ le_rfl)) le_rfl)
  refine (KeyOnly.wins_of ok hs.1 hs.2.1 hs.2.2.1 (hs.2.2.2.trans (by norm_num)) _ _ hv' hS
    (e := (Gains.quantum n d h).search 1 (n₀ + 4096 * (moves M₀ M + 2)) (1 / 2 ^ 512)) (fun j hj => ?_) (fun j hj => ⟨?_, ?_, ?_⟩) false).2.trans (le_of_eq ?_)
  · simp only [Gains.under, max_self, one_mul, e₃]; simp only [Gains.quantum]
    have : ((j + n₀ : ℕ) : ℝ) ≤ (n₀ + 4096 * (moves M₀ M + 2) : ℕ) := by exact_mod_cast (by omega)
    refine max_le (sq_nonneg _) ?_
    gcongr
  · simp only [Gains.under, max_self, e₆]; simp only [Gains.quantum]; unfold Chain.eCell; positivity
  · have := KeyOnly.fresh_small (n := 1 * n + (j + n₀ + 1 * h)) (by omega) hs.2.2.1
    simp only [Gains.under, max_self, one_mul n₀, e₆]; simp only [Gains.quantum]; exact_mod_cast this
  · simp only [Gains.under, max_self, e₅, e₆]; exact le_rfl
  · simp only [Gains.under, max_self, one_mul, Nat.add_comm n₀, e₄]
theorem againstQuantum : AgainstQuantum := fun _ _ _ _ _ _ _ _ n d h A ok room hs hn hA hM =>
  quantum_of ok room hs hn ((tools.meets _ _ _ _ Threshold.Move.isOracle).2 A n d h hA) hM ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem quantum_below (ok : G.Ok) {I : Type} {n₀ M₀ S₀ M M' n d h} {o : Q → Bool} (A : Quantum.Attacker I Q R (Forgery (types G V)))
    (L : Layer I R (Forgery (types G V)) (Input D) (Threshold.Move.Reply (S := plain D)) (Forgery (types G V))) (ne : Nonempty L.σ)
    (p : L.Profile o Threshold.Move.isOracle (max · 1)) (st : L.Steps o (onBelow Threshold.Move.isOracle) (fun _ => True) 0)
    (room : Room D.driver n₀ M₀ S₀ M) (hs : Sizes G (moves M₀ M)) (hn : n + d + h + n₀ ≤ 2 ^ 258) (hA : A.Caps o 1 n d h)
    (hM' : Common.Sends o A.shadow M') (hM : Common.Sends Threshold.Move.isOracle (L.run A.shadow) M) :
    let N := moves M₀ M + 2; let q := Gains.quantum n d h
    Near (forgery D (L.run A.shadow)) (KeyOnly.bound G false ((toGame D).run (L.run A.shadow)) (q.search 1 (n₀ + 4096 * N) (1 / 2 ^ 512)) +
      q.collide 1 (n₀ + 1024 * N) (1 / 2 ^ 512)) (q.hideX 1 0 (1 / 2 ^ 512)) (q.hideE 1 0 (1 / 2 ^ 512) + slack G M) :=
  quantum_of ok room hs hn ((tools.passes _ _ _ _ _ _ _ _ L o _ _ p).1 ne _ _ _ ((tools.owns _ _ _ _ _ _ _ _ L o _ _ M' hM').1 _ 0 st)
    ((tools.meets _ _ _ _ o).2 A n d h hA)) hM (by simp [Gains.under])
theorem againstClassical : AgainstClassical := fun G V Y D A n₀ M₀ S₀ M n ok room hs hn hA hM => by
  intro N
  have hv := (tools.meets _ _ _ _ Threshold.Move.isOracle).1 A n hA
  obtain ⟨hv', hS⟩ := passes' ok room hv hM
  have N0 : 0 ≤ N := by positivity
  have near := toGame_holds G V Y D _ _ n₀ M₀ S₀ M ok room hv hM
  simp only [Near, Gains.counted, add_zero, Nat.cast_one, one_mul, Nat.cast_zero, mul_one_div] at near
  have s0 : 0 ≤ slack G M := by unfold slack; positivity
  refine ((Real.sqrt_le_sqrt_iff (add_nonneg (chance_nonneg ..) (by positivity))).1 near).trans ?_
  rw [add_assoc]
  refine add_le_add ((KeyOnly.wins_of ok hs.1 hs.2.1 hs.2.2.1 (hs.2.2.2.trans (by norm_num)) _ _ hv' hS
    (e := (n + n₀ + 4096 * N) / 2 ^ 512) (fun j hj => ?_) (fun j hj => ⟨?_, ?_, Real.sqrt_nonneg _⟩) false).2.trans (add_le_add le_rfl ?_)) le_rfl
  · simp only [Gains.counted, Gains.under, max_self, one_mul]
    have : (j : ℝ) ≤ 4096 * N := by simp only [N]; exact_mod_cast hj
    refine max_le (div_nonneg (by positivity) (pow_nonneg zero_le_two _)) ?_
    rw [Nat.cast_one, one_mul, mul_one_div, Nat.cast_add]
    gcongr ?_ / _; linarith
  · simp only [Gains.counted, Gains.under]; unfold Chain.eCell; positivity
  · have := KeyOnly.fresh_small (n := 1 * n + (j + n₀)) (by omega) hs.2.2.1
    simp only [Gains.counted, Gains.under, max_self, one_mul n₀]; exact_mod_cast this
  · simp only [Gains.counted, Gains.under, max_self, one_mul]
    rw [show ((1024 * (moves M₀ M + 2) + n₀ : ℕ) : ℝ) = n₀ + 1024 * N by simp only [N]; push_cast; ring, Nat.cast_one, one_mul, ← add_assoc,
      show (2 : ℝ) ^ 513 = 2 * 2 ^ 512 by norm_num]
    have : (0 : ℝ) ≤ n + n₀ + 1024 * N := by positivity
    generalize (n + n₀ + 1024 * N : ℝ) = y at *
    rw [le_div_iff₀ (by positivity)]
    have p : (0 : ℝ) < 2 ^ 512 := by positivity
    generalize (2 : ℝ) ^ 512 = P at *
    field_simp
    nlinarith
end MoulinMajority.Sessions
