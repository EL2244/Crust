import MoulinMajority.Sealed.Adaptive.Moves.Proof.CountsFront
/-! # Gains through the books and the reduction, and the counts of the reduction -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {α β : Type} {W : Gear G} {pick : Pick G α}

theorem dues_of (c : Call G → Bool) {o m e : ℕ} (h₁ : ∀ z, (c (.inl (.move (.online (.ora z)), none))).toNat ≤ o) (h₂ : ∀ x y, ¬ Act.isOra x → (c (.inl (x, y))).toNat ≤ m)
    (h₃ : ∀ y, (c (.inr y)).toNat ≤ e) (h₄ : ∀ x, ¬ (x matches .cell _ | .ask _ | .runKey .. | .seedsOf ..) → c (.inr (.inl x)) = false) :
    Dues (fun x => (c x).toNat) (fun _ => True) o m e :=
  ⟨h₂, by constructor <;> intros <;> first | exact h₁ _ | exact step_fee _ ‹_› | exact h₃ _ | simp [deedFee, h₄]⟩
theorem fee_le (G : Setup) (M : ℕ) : fee G 1 0 1 * M ≤ inside G M := by
  unfold fee inside; exact Nat.mul_le_mul (by omega) (by omega)
theorem own_halves (G : Setup) (M : ℕ) : own G M = inside G M + inside G M := by unfold own inside; ring
theorem books_gains (hG : G.Fit) {A M} {v : Gains} (hv : v.Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M) :
    (v.under id (inside G M)).Bounds Call.marked ((booksBy W pick).run A) := by
  have h := dues_of (G := G) Call.marked (o := 1) (m := 0) (e := 1) (fun _ => le_rfl) (fun x _ w => by simpa [Call.marked] using w) (fun _ => Bool.toNat_le _)
    fun x w => by cases x <;> first | rfl | exact (w rfl).elim
  refine (tools.passes _ _ _ _ _ _ _ _ (booksBy W pick) _ Call.marked id fun x b w => ?_).1 ⟨(blank W, {})⟩ A v _
    ((books_saves h hG fun _ => le_rfl).own hM (by simpa using fee_le G M)) hv
  simp only [booksBy]
  obtain ⟨_, e⟩ | ⟨y, e', a, e⟩ := front_forwards x b w <;> rw [e]
  refine ⟨.ret _, rfl, fun _ => trivial⟩
  refine ⟨.ask (.inl y) fun r => .ret (cast e' r), rfl, fun _ => And.intro ?_ ⟨le_rfl, fun _ => trivial⟩⟩
  rcases y with _ | y | _
  exacts [by obtain ⟨_, rfl⟩ := a; rfl, by cases y <;> first | rfl | exact a.elim, rfl]

/-! ## The inner layer of the reduction -/
theorem bare_even (x s) (w : Threshold.Move.isOracle x) : (∃ r, (direct W pick).host x s = .ret (r, s)) ∨
    ∃ (y : Act G ⊕ Cell G ⊕ Extra G) (e : Two Act.Reply (Two Cell.Ans Extra.Ans) y = x.Reply),
      (Sum.elim Act.isOra (fun _ => true) y = true ∧ ∀ c, y = .inr (.inr c) → Even c) ∧ (direct W pick).host x s = .ask y fun r => .ret (cast e r, s) := by
  simp only [direct]
  obtain ⟨_, e⟩ | ⟨_ | y | y, e', a, e⟩ := front_forwards x s.1 w <;> rw [e]
  · exact .inl ⟨_, rfl⟩
  · obtain ⟨z, rfl⟩ := a; exact .inr ⟨.inl (.move (.online (.ora z))), e', ⟨rfl, nofun⟩, rfl⟩
  swap; · exact .inr ⟨.inr (.inr y), e', ⟨rfl, fun _ v => by cases v; exact a⟩, rfl⟩
  obtain ⟨p, u, v⟩ := serve_single y a s.2
  have r : route (.inr (.inl y)) s.2 = ((·, s.2) <$> p).via fun c => .ask (.inr (.inl c)) .ret := v ▸ rfl
  obtain ⟨_, rfl⟩ | ⟨c, e'', rfl⟩ := u
  · exact .inl ⟨_, congrArg (fun q => _ <$> Prog.bind q _) r⟩
  · exact .inr ⟨.inr (.inl c), e''.trans e', ⟨rfl, nofun⟩, (congrArg (fun q => _ <$> Prog.bind q _) r).trans (congrArg (Prog.ask _) (funext fun _ => by rw [← cast_cast]; rfl))⟩
theorem bare_forwards : Forwards (direct W pick) Threshold.Move.isOracle Act.isOra := fun x s w => (bare_even x s w).imp_right fun ⟨y, e, u, v⟩ => ⟨y, e, u.1, v⟩
theorem bare_profile : (direct W pick).Profile Threshold.Move.isOracle Act.isOra (max · 1) := fun x s w => by
  obtain ⟨r, e⟩ | ⟨y | y, e', u, e⟩ := bare_forwards (W := W) (pick := pick) x s w
  exacts [⟨.ret r, e, fun _ => trivial⟩, ⟨.ask (.inl y) fun r => .ret (cast e' r), e, fun _ => And.intro u ⟨le_max_left .., fun _ => trivial⟩⟩,
    ⟨.ask (.inr y) fun r => .ret (cast e' r), e, fun _ => And.intro (le_max_right ..) fun _ => trivial⟩]
theorem bare_oracle {w : Act G ⊕ Cell G ⊕ Extra G → ℕ} {j} (h : ∀ y, Sum.elim Act.isOra (fun _ => true) y = true → w y ≤ j) (x s) (u : Threshold.Move.isOracle x) :
    Pay w ((direct W pick).host x s) j fun y => y.2 = s := by
  obtain ⟨r, e⟩ | ⟨y, e', u, e⟩ := bare_forwards (W := W) (pick := pick) x s u <;> rw [e]
  exacts [.ret rfl, .ask y _ (h y u) fun _ => rfl]
theorem bare_saves {u : Call G → ℕ} {o m e} (h : Dues u (fun _ => True) o m e) (hG : G.Fit) {w : Act G ⊕ Cell G ⊕ Extra G → ℕ} (l : ∀ x s, Pay w (route x s) (u x) fun _ => True) :
    Saves (direct W pick) Threshold.Move.isOracle w (fun s => Rich (fun _ => True) o (3 * m) e s.1.1) 0 (fee G o (3 * m) e) m :=
  ⟨fun _ => .map _ (((pay_first h).owe le_rfl fun _ _ v _ => v.up (Nat.zero_le _)).passOn l (fun _ _ _ => Rich.up) _),
    fun x _ _ nx hb => .map _ ((owe_front h hG x nx hb).passOn l (fun _ _ _ => Rich.up) _),
    fun f b _ _ => Pay.up (.map _ ((pay_last h f b.1).serve l _)) (Nat.le_add_left ..), fun _ _ _ => Rich.up⟩
theorem pay_route (c : Act G → Bool) (x s) : Pay (fun x => (onBelow (Z := Cell G ⊕ Extra G) c x).toNat) (route x s)
    (Sum.elim (fun y => c y.1) (fun _ => false) x).toNat fun _ => True := by
  rcases x with x | x | x
  exacts [.ask (Sum.inl x.1) _ le_rfl fun _ => trivial, (Pay.free _).via fun y => .ask (Sum.inr (Sum.inl y)) id le_rfl fun _ => trivial, .ask (Sum.inr (Sum.inr x)) _ le_rfl fun _ => trivial]

/-! ## Both layers -/
/-- What both layers have saved. -/
def Funded (j o m e : ℕ) (s : (unlayer W pick).σ) (c : ℕ) : Prop := ∃ a b, s.1.length * again G j ≤ a ∧ Rich (fun _ => True) o m e s.2.1.1 b ∧ b + a ≤ c
theorem both_saves {u : Call G → ℕ} {o m e j} (h : Dues u (fun _ => True) o m e) (hG : G.Fit) {w : Act G ⊕ Empty ⊕ Cell G ⊕ Extra G → ℕ}
    (l : ∀ x s, Pay (Sum.elim (fun x => w (.inl x)) fun z => w (.inr (.inr z))) (route x s) (u x) fun _ => True)
    (l' : ∀ y : Act G ⊕ Cell G ⊕ Extra G, Sum.elim Act.isOra (fun _ => true) y = true → Sum.elim (fun x => w (.inl x)) (fun z => w (.inr (.inr z))) y ≤ j) :
    Saves (unlayer W pick) Threshold.Move.isOracle w (Funded j o (3 * m) e) 0 (fee G o (3 * m) e + again G j) m := by
  have := Saves.comp (w := w) (replayer_saves (W := W) (α := α) (j := j) (k := fee G o (3 * m) e) hG (fun _ => le_rfl) fun x v => (if_neg v).le)
    (bare_saves (pick := pick) h hG l) (bare_oracle l')
  rwa [Nat.add_zero, Nat.zero_add] at this
theorem both_profile : (unlayer W pick).Profile Threshold.Move.isOracle Act.isOra (max · 1) :=
  (tools.passes _ _ _ _ _ _ _ _ (replayer W α) _ _ _ replayer_profile).2.2 _ _ _ _ _ _ _ bare_profile
theorem both_counts (hG : G.Fit) (c : Act G → Bool) {o m} (h₁ : ∀ x, x.isOra → (c x).toNat ≤ o) (h₂ : ∀ x, ¬ x.isOra → (c x).toNat ≤ m) :
    Saves (unlayer W pick) Threshold.Move.isOracle (fun x => (onBelow c x).toNat) (Funded o o (3 * m) 0) 0 (fee G o (3 * m) 0 + again G o) m := by
  refine both_saves (dues_of (Sum.elim (fun y => c y.1) fun _ => false) (e := 0) (fun _ => h₁ _ rfl) (fun x _ => h₂ x) (fun _ => le_rfl) fun _ _ => rfl) hG
    (fun x s => ?_) fun | .inl x, v => h₁ x v | .inr _, _ => Nat.zero_le _
  convert pay_route c x s using 1
  funext y; cases y <;> rfl
theorem counted_holds : Counted := fun G α W pick => by
  refine ⟨fun x s u => let ⟨f, e, w⟩ := both_profile (pick := pick) x s u; ⟨f, Made.weigh_plain (w 1), e⟩, both_profile, fun M A hG hM => ?_⟩
  have h := both_counts (W := W) (pick := pick) (o := 1) (m := 0) hG _ (fun _ _ => Bool.toNat_le _) fun x w => by simpa using w
  have l : (fee G 1 (3 * 0) 0 + again G 1) * M ≤ own G M := by
    have := fee_le G M; have := again_le G M; have : fee G 1 (3 * 0) 0 * M ≤ fee G 1 0 1 * M := Nat.mul_le_mul_right _ (by unfold fee; omega)
    rw [own_halves, Nat.add_mul]; omega
  refine ⟨h.own hM (by omega), (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ both_profile).2.1 A _ ((both_counts (o := 0) (m := 1) hG _ (fun x w => by simp [w])
    fun _ _ => Bool.toNat_le _).own hM (by simp only [fee, again, moves]; omega)), fun n hA i => ((h.run (j := 1) (fun x s u => ?_) hM (.inr hA) i).up (by omega)).calls⟩
  obtain ⟨f, e, w⟩ := both_profile (pick := pick) x s u
  rw [e]
  exact .map _ ((Pay.ofCalls (k := 1) (Made.weigh_plain (w 1)).calls fun y => by rcases y with y | y <;> simp).mono le_rfl fun _ _ => rfl)
theorem both_gains (pick : Pick G α) (hG : G.Fit) {M A} (hM : Common.Sends Threshold.Move.isOracle A M) {v : Gains} (hv : v.Bounds Threshold.Move.isOracle A) :
    (v.under (max · 1) (own G M)).Bounds Act.isOra ((unlayer W pick).run A) :=
  (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ both_profile).1 ⟨([], (blank W, {}), {})⟩ A v _ ((counted_holds G α W pick).2.2 M A hG hM).1 hv
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves
