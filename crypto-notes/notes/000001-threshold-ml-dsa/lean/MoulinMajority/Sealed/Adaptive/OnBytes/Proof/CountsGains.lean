import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CountsFront
/-! # Gains through the books and the reduction, and the counts of the reduction -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β : Type} {D : Form G V}

theorem fees_of (c : Call G → Bool) {o m e : ℕ} (h₁ : ∀ z, (c (.inl (.move (.online (.ora z)), none))).toNat ≤ o) (h₂ : ∀ x y, ¬ Act.isOra x → (c (.inl (x, y))).toNat ≤ m)
    (h₃ : ∀ y, (c (.inr y)).toNat ≤ e) (h₄ : ∀ x, ¬ (x matches .cell _ | .ask _ | .runKey .. | .seedsOf ..) → c (.inr x) = false) :
    Fees (fun x => (c x).toNat) (fun _ => True) o m e := by
  constructor <;> intros <;> first | exact h₁ _ | exact h₂ _ _ ‹_› | exact h₃ _ | simp [h₄]
theorem pay_driver {c : Act G → Bool} {n} (h : Law.Calls c D.driver n) : Pay (fun x => (c x).toNat) D.driver n fun _ => True := by
  simpa using Pay.ofCalls (k := 1) h fun _ => by simp
theorem fee_le (G : Setup) (M : ℕ) : fee G 1 0 1 * M ≤ inside G M := by
  unfold fee inside; exact Nat.mul_le_mul (by omega) (by omega)
theorem own_halves (G : Setup) (M : ℕ) : own G M = inside G M + inside G M := by unfold own inside; ring
theorem some_books (D : Form G V) : Nonempty (Books D) := ⟨{ log := ⟨([], (some_value D).some), []⟩, kept := [], vault := { keys := 0 } }⟩
variable {pick : Pick D α β}
theorem books_gains (hG : G.Fit) {n₀ A M} {v : Gains} (hD : Law.Calls Act.isOra D.driver n₀) (hv : v.Bounds Threshold.Move.isOracle A)
    (hM : Common.Sends Threshold.Move.isOracle A M) : (v.under id (n₀ + inside G M)).Bounds Call.marked ((booksBy D pick).run A) := by
  have h := fees_of (G := G) Call.marked (o := 1) (m := 0) (e := 1) (fun _ => le_rfl) (fun x _ w => by simpa [Call.marked] using w) (fun _ => Bool.toNat_le _)
    fun x w => by cases x <;> first | rfl | exact (w rfl).elim
  refine (tools.passes _ _ _ _ _ _ _ _ (booksBy D pick) _ Call.marked id fun x b w => ?_).1 (some_books D) A v _
    ((books_saves h hG (pay_driver hD) fun _ => le_rfl).own hM (by have := fee_le G M; omega)) hv
  rcases x with (z | x) | _ | _ | _ <;> try cases w
  · exact ⟨.ask (.inl (.inl (.move (.online (.ora z)), none))) .ret, rfl, fun _ => And.intro rfl ⟨le_rfl, fun _ => trivial⟩⟩
  simp only [booksBy, front]
  obtain ⟨_, e⟩ | ⟨y, e', a, e⟩ := ask_single b x <;> rw [e]
  exacts [⟨.ret _, rfl, fun _ => trivial⟩, ⟨.ask (.inl (.inr y)) fun r => .ret (cast e' r), rfl,
    fun _ => And.intro (by cases y <;> first | rfl | exact a.elim) ⟨le_rfl, fun _ => trivial⟩⟩]

/-! ## The inner layer of the reduction -/
/-- A value, or the answer of one cell. -/
def OneCell (p : Cells G α) : Prop := (∃ r, p = .ret r) ∨ ∃ (c : Cell G) (e : c.Ans = α), p = .ask c fun r => .ret (cast e r)
theorem single_read (c : Cell G) : OneCell (read c) := .inr ⟨c, rfl, rfl⟩
theorem single_ask (t : Shelf G) (x : Point G) : OneCell (t.ask x) := by
  cases x with
  | streams rk a b =>
    rw [Shelf.ask]; cases List.find? _ t.keys with
    | none => exact single_read _
    | some z => dsimp only [Option.elim]; cases t.streams.lookup (z.1, a, b); exacts [single_read _, .inl ⟨_, rfl⟩]
  | bindKey => rw [Shelf.ask]; cases List.find? _ t.keys <;> exact single_read _
  | bindSeed y n i c => rw [Shelf.ask]; cases t.seed y i c <;> exact single_read _
  | dither y rid salt i c =>
    rw [Shelf.ask]; cases t.seed y i c with
    | none => exact single_read _
    | some z =>
      dsimp only [Option.elim]; split_ifs
      · rw [Shelf.dither]; cases t.dithers.lookup (z, salt, c); exacts [single_read _, .inl ⟨_, rfl⟩]
      · exact single_read _
  | _ => exact single_read _
/-- The shelf answers such a call by a value or by one cell, and stays as it is. -/
theorem serve_single (y : Aid G) (a : y.Answers) (t : Shelf G) : ∃ p, OneCell p ∧ y.serve t = (·, t) <$> p := by
  cases y with
  | cell c => exact ⟨_, single_read c, rfl⟩
  | ask x => exact ⟨_, single_ask t x, rfl⟩
  | runKey rid p =>
    rw [Aid.serve]; split_ifs
    exacts [⟨.ret _, .inl ⟨_, rfl⟩, rfl⟩, ⟨_, single_read (.key rid p), rfl⟩, ⟨.ret _, .inl ⟨_, rfl⟩, rfl⟩]
  | seedsOf i s th =>
    rw [Aid.serve]; split_ifs
    exacts [⟨_, single_read (.seeds i s th), rfl⟩, ⟨.ret _, .inl ⟨_, rfl⟩, rfl⟩]
  | _ => exact a.elim
theorem bare_forwards (x s) (w : Threshold.Move.isOracle x) : (∃ r, (bareBy D pick).host x s = .ret (r, s)) ∨ ∃ (y : Act G ⊕ Cell G) (e : Two Act.Reply Cell.Ans y = x.Reply),
    Sum.elim Act.isOra (fun _ => true) y = true ∧ (bareBy D pick).host x s = .ask y fun r => .ret (cast e r, s) := by
  rcases x with (z | x) | _ | _ | _ <;> try cases w
  · exact .inr ⟨.inl (.move (.online (.ora z))), rfl, rfl, rfl⟩
  simp only [bareBy, bare, front]
  obtain ⟨_, e⟩ | ⟨y, e', a, e⟩ := ask_single s.1 x <;> rw [e]
  · exact .inl ⟨_, rfl⟩
  obtain ⟨p, u, v⟩ := serve_single y a s.2
  have r : route (.inr y) s.2 = ((·, s.2) <$> p).via fun c => .ask (.inr c) .ret := v ▸ rfl
  obtain ⟨_, rfl⟩ | ⟨c, e'', rfl⟩ := u
  · exact .inl ⟨_, congrArg (fun q => _ <$> Prog.bind q _) r⟩
  · exact .inr ⟨.inr c, e''.trans e', rfl, (congrArg (fun q => _ <$> Prog.bind q _) r).trans (congrArg (Prog.ask _) (funext fun _ => by rw [← cast_cast]; rfl))⟩
theorem bare_profile : (bareBy D pick).Profile Threshold.Move.isOracle Act.isOra (max · 1) := fun x s w => by
  obtain ⟨r, e⟩ | ⟨y | y, e', u, e⟩ := bare_forwards (pick := pick) x s w
  exacts [⟨.ret r, e, fun _ => trivial⟩, ⟨.ask (.inl y) fun r => .ret (cast e' r), e, fun _ => And.intro u ⟨le_max_left .., fun _ => trivial⟩⟩,
    ⟨.ask (.inr y) fun r => .ret (cast e' r), e, fun _ => And.intro (le_max_right ..) fun _ => trivial⟩]
theorem bare_oracle {w : Act G ⊕ Cell G → ℕ} {j} (h : ∀ y, Sum.elim Act.isOra (fun _ => true) y = true → w y ≤ j) (x s) (u : Threshold.Move.isOracle x) :
    Pay w ((bareBy D pick).host x s) j fun y => y.2 = s := by
  obtain ⟨r, e⟩ | ⟨y, e', u, e⟩ := bare_forwards (pick := pick) x s u <;> rw [e]
  exacts [.ret rfl, .ask y _ (h y u) fun _ => rfl]
theorem bare_saves {u : Call G → ℕ} {o m e n} (h : Fees u (fun _ => True) o m e) (hG : G.Fit) (hD : Pay (fun x => u (.inl (x, none))) D.driver n fun _ => True)
    {w : Act G ⊕ Cell G → ℕ} (l : ∀ x s, Pay w (route x s) (u x) fun _ => True) :
    Saves (bareBy D pick) Threshold.Move.isOracle w (fun s => Rich (fun _ => True) o m e s.1) (n + m) (fee G o m e) m :=
  ⟨fun _ => .map _ (((pay_first h hD).owe le_rfl fun _ _ v _ => v.up (Nat.zero_le _)).passOn l (fun _ _ _ => Rich.up) _),
    fun x _ _ nx hb => .map _ ((owe_front h hG x nx hb).passOn l (fun _ _ _ => Rich.up) _),
    fun f b _ _ => Pay.up (.map _ ((pay_last h f b.1).serve l _)) (Nat.le_add_left ..), fun _ _ _ => Rich.up⟩
theorem pay_route (c : Act G → Bool) (x s) : Pay (fun x => (onBelow (Z := Cell G) c x).toNat) (route x s)
    (Sum.elim (fun y => c y.1) (fun _ => false) x).toNat fun _ => True := by
  rcases x with x | x
  exacts [.ask (Sum.inl x.1) _ le_rfl fun _ => trivial, (Pay.free _).via fun y => .ask (Sum.inr y) id le_rfl fun _ => trivial]

/-! ## Both layers -/
abbrev bothBy (D : Form G V) (pick : Pick D α β) := (replayer D α).comp (bareBy D pick)
/-- What both layers have saved. -/
def Funded (j o m e : ℕ) (s : (bothBy D pick).σ) (c : ℕ) : Prop := ∃ a b, s.1.length * again G j ≤ a ∧ Rich (fun _ => True) o m e s.2.1 b ∧ b + a ≤ c
theorem both_saves {u : Call G → ℕ} {o m e n j} (h : Fees u (fun _ => True) o m e) (hG : G.Fit) (hD : Pay (fun x => u (.inl (x, none))) D.driver n fun _ => True)
    {w : Act G ⊕ Empty ⊕ Cell G → ℕ} (l : ∀ x s, Pay (Sum.elim (fun x => w (.inl x)) fun z => w (.inr (.inr z))) (route x s) (u x) fun _ => True)
    (l' : ∀ y : Act G ⊕ Cell G, Sum.elim Act.isOra (fun _ => true) y = true → Sum.elim (fun x => w (.inl x)) (fun z => w (.inr (.inr z))) y ≤ j) :
    Saves (bothBy D pick) Threshold.Move.isOracle w (Funded j o m e) (n + m) (fee G o m e + again G j) m := by
  have := Saves.comp (w := w) (replayer_saves (α := α) (j := j) (k := fee G o m e) hG (fun _ => le_rfl) fun x v => (if_neg v).le)
    (bare_saves (pick := pick) h hG hD l) (bare_oracle l')
  rwa [Nat.add_zero, Nat.zero_add] at this
theorem both_profile : (bothBy D pick).Profile Threshold.Move.isOracle Act.isOra (max · 1) :=
  (tools.passes _ _ _ _ _ _ _ _ (replayer D α) _ _ _ replayer_profile).2.2 _ _ _ _ _ _ _ bare_profile
theorem both_counts (hG : G.Fit) (c : Act G → Bool) {o m n₀} (h₁ : ∀ x, x.isOra → (c x).toNat ≤ o) (h₂ : ∀ x, ¬ x.isOra → (c x).toNat ≤ m)
    (hD : Law.Calls c D.driver n₀) : Saves (bothBy D pick) Threshold.Move.isOracle (fun x => (onBelow c x).toNat) (Funded o o m 0) (n₀ + m) (fee G o m 0 + again G o) m := by
  refine both_saves (fees_of (Sum.elim (fun y => c y.1) fun _ => false) (e := 0) (fun _ => h₁ _ rfl) (fun x _ => h₂ x) (fun _ => le_rfl) fun _ _ => rfl) hG (pay_driver hD)
    (fun x s => ?_) fun | .inl x, v => h₁ x v | .inr _, _ => Nat.zero_le _
  convert pay_route c x s using 1
  funext y; cases y <;> rfl
theorem counts_by (pick : Pick D α Win) : Counts (bothBy D pick) := by
  refine ⟨fun x s u => let ⟨f, e, w⟩ := both_profile (pick := pick) x s u; ⟨f, Made.weigh_plain (w 1), e⟩, both_profile, fun n₀ M₀ S₀ M A hG room hM => ?_⟩
  have h := both_counts (pick := pick) (o := 1) (m := 0) hG _ (fun _ _ => Bool.toNat_le _) (fun x w => by simpa using w) room.2.1
  have l : (fee G 1 0 0 + again G 1) * M ≤ own G M := by
    have := fee_le G M; have := again_le G M; have : fee G 1 0 0 * M ≤ fee G 1 0 1 * M := Nat.mul_le_mul_right _ (by unfold fee; omega)
    rw [own_halves, Nat.add_mul]; omega
  refine ⟨h.own hM (by omega), (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ both_profile).2.1 A _ ((both_counts (o := 0) (m := 1) hG _ (fun x w => by simp [w])
    (fun _ _ => Bool.toNat_le _) room.2.2.1).own hM (by simp only [fee, again, moves]; omega)), fun n hA i => ((h.run (j := 1) (fun x s u => ?_) hM (.inr hA) i).up (by omega)).calls⟩
  obtain ⟨f, e, w⟩ := both_profile (pick := pick) x s u
  rw [e]
  exact .map _ ((Pay.ofCalls (k := 1) (Made.weigh_plain (w 1)).calls fun y => by rcases y with y | y <;> simp).mono le_rfl fun _ _ => rfl)
theorem both_gains (pick : Pick D α Win) (hG : G.Fit) {n₀ M₀ S₀ M A} (room : Room D.driver n₀ M₀ S₀ M) (hM : Common.Sends Threshold.Move.isOracle A M) {v : Gains}
    (hv : v.Bounds Threshold.Move.isOracle A) : (v.under (max · 1) (n₀ + own G M)).Bounds Act.isOra ((bothBy D pick).run A) :=
  (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ both_profile).1 ⟨([], (some_books D).some, {})⟩ A v _ ((counts_by pick).2.2 _ _ _ _ A hG room hM).1 hv

/-! ## Gains that grow -/
theorem mono_counted (q : ℕ) : Mono (.counted q) := by
  refine ⟨fun n n' μ μ' l a b => ?_, fun n n' m μ l a => ?_, fun n n' μ l a => ?_⟩ <;> simp only [Gains.counted] <;>
    have l' : (n : ℝ) ≤ n' := Nat.cast_le.2 l
  · exact ⟨le_rfl, by gcongr, le_rfl, by positivity⟩
  · exact ⟨le_rfl, by gcongr, le_rfl, by positivity⟩
  · refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ zero_le_two) a
    have (k : ℕ) : (k : ℝ) * (k - 1) ≤ ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) - 1) := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have := monotone_nat_of_le_succ (f := fun k : ℕ => (k : ℝ) * (k - 1)) this (Nat.add_le_add_left l q)
    simpa using this
theorem mono_quantum (q d h : ℕ) : Mono (.quantum q d h) := by
  refine ⟨fun n n' μ μ' l a b => ?_, fun n n' m μ l a => ?_, fun n n' μ l a => ?_⟩ <;> simp only [Gains.quantum] <;>
    have l' : (n : ℝ) ≤ n' := Nat.cast_le.2 l
  · exact ⟨by gcongr, by gcongr, by positivity, by positivity⟩
  · exact ⟨by gcongr, by gcongr, by positivity, by positivity⟩
  · gcongr
theorem Mono.under {v : Gains} (h : Mono v) (c : ℕ) : Mono (v.under id c) :=
  ⟨fun _ _ _ _ l => h.hide _ _ _ _ (Nat.add_le_add_right l _), fun _ _ _ _ l => h.fresh _ _ _ _ (Nat.add_le_add_right l _),
    fun _ _ _ l => h.collide _ _ _ (Nat.add_le_add_right l _)⟩
end MoulinMajority.Adaptive.Sealed.OnBytes
