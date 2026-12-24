import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.CountsFront
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.Routine
/-! # The counts of the reduction and of the solvers -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open MoulinHelped.Sealed.OnBytes.ChosenMoves.Routine (source Single single_source)
variable {G : Setup} {α β : Type} {K : MoulinHelped.Kem} {W : Wire G} {pick : Pick G α}

/-! ## The reduction -/
abbrev Kept (G : Setup) := (Party G → Dig) × Routine.Kept G
/-- The private point that a call at a further point meets. -/
def met (K : MoulinHelped.Kem) (x : Party G → Dig) : (z : More G) → {c : Extra G // c.Ans = z.Ans}
  | .half k i j h => if j ∉ G.corrupt ∧ k = decaps K (x j) (h.from i j) then ⟨.half i j h, rfl⟩ else ⟨.base (.half k i j h), rfl⟩
  | z => ⟨.base z, rfl⟩
def routine (t : Kept G) : (x : Threshold.Move (real K W)) → Under G x.Reply
  | .oracle (.inl (.inl z)) => .ask (Sum.inl (Move.online (.ora z))) .ret
  | .oracle (.inl (.inr x)) => Shape.lifted (source t.2 x)
  | .oracle (.inr x) => Shape.asked (met K t.1 x)
  | .step .. | .corrupt _ | .ideal .. => .ret none
theorem host_eq (fin : α → Dict G → Calls G Win) (s : (Party G → Dig) × (Books W × Dict G) × Shelf G) (x) (u : Threshold.Move.isOracle x) :
    (reduction K W fin).host x s = (·, s) <$> routine (s.1, s.2.1.1.who, s.2.1.1.pads, s.2.1.1.left, s.2.2) x := by
  have aided (x : Spot G) : (fun r : (_ × Books W × Dict G) × Shelf G => (r.1.1, s.1, r.1.2, r.2)) <$> (((fun r : (_ × Books W) × Dict G => (r.1.1, r.1.2, r.2)) <$>
      ((·, s.2.1.1) <$> aid (.ask x)).serve (translate false) s.2.1.2).serve (route' K s.1) s.2.2) = (·, s) <$> Shape.lifted (s.2.2.ask x) := by
    show _ <$> ((((·, s.2.2) <$> s.2.2.ask x).via _) >>= _) = _
    unfold Shape.lifted
    generalize s.2.2.ask x = p
    induction p with
    | ret => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask y k ih => exact congrArg (Prog.ask _) (funext ih)
  rcases x with ((z | x) | x) | _ | _ | _ <;> try cases u
  · rfl
  · cases x with
    | cover l y v i => simp only [reduction, front', front, inFront, Books.ask, routine, source]; cases (s.2.1.1.who v i).bind fun i => s.2.1.1.pads.lookup (l, y, v, i) <;> rfl
    | markHash v j i y => simp only [reduction, front', front, inFront, Books.ask, routine, source]; cases s.2.1.1.who v j <;> cases s.2.1.1.who v i <;> dsimp only <;> (try split_ifs) <;> rfl
    | _ => exact aided _
  · cases x with
    | half k i j h => simp only [reduction, front', routine, met]; split_ifs <;> rfl
    | _ => rfl
theorem reads (fin : α → Dict G → Calls G Win) : (reduction K W fin).Reads Threshold.Move.isOracle Move.isOra
    (fun s => (s.1, s.2.1.1.who, s.2.1.1.pads, s.2.1.1.left, s.2.2)) routine (max · 1) := by
  refine ⟨host_eq fin, fun t x k u => ?_⟩
  rcases x with ((z | x) | x) | _ | _ | _ <;> try cases u
  · exact And.intro rfl ⟨le_max_left .., fun _ => trivial⟩
  · rw [routine]
    obtain ⟨_, e⟩ | ⟨c, _, e⟩ := single_source t.2 x <;> rw [e]
    exacts [trivial, And.intro (le_max_right ..) fun _ => trivial]
  · exact And.intro (le_max_right ..) fun _ => trivial
theorem reduction_profile (fin : α → Dict G → Calls G Win) : (reduction K W fin).Profile Threshold.Move.isOracle Move.isOra (max · 1) :=
  fun x s u => ⟨_, (reads fin).host s x u, fun k => (reads fin).weigh _ x k u⟩
theorem pay_route' {w : Call G → ℕ} {w' : Move G ⊕ Cell G ⊕ Extra G → ℕ} (h : ∀ x s, Pay w' (route x s) (w x) fun _ => True)
    (x : Party G → Dig) {p : Calls G β} {n P} (u : Pay w p n P) (s) : Pay w' (p.serve (route' K x) s) n fun y => P y.1 := u.serve (fun z s => by
  rcases z with z | z | z
  · exact h (.inl z) s
  · exact h (.inr (.inl z)) s
  · cases z with
    | sent i a t j => exact ⟨(h (.inr (.inr (.sent i a t j))) s).1, fun _ => trivial⟩
    | _ => exact h (.inr (.inr _)) s) s
theorem route_pays (c : Move G → Bool) (x : Call G) (s) : Pay (fun x => (onBelow (Z := Cell G ⊕ Extra G) c x).toNat) (route x s)
    (Sum.elim (fun y : Move G × _ => c y.1) (fun _ => false) x).toNat fun _ => True := by
  rcases x with x | x | x
  exacts [.ask (Sum.inl x.1) _ le_rfl fun _ => trivial, (Pay.free _).via fun y => .ask (Sum.inr (Sum.inl y)) id le_rfl fun _ => trivial,
    .ask (Sum.inr (Sum.inr x)) _ le_rfl fun _ => trivial]
section
variable {w : Call G → ℕ} {w' : Move G ⊕ Cell G ⊕ Extra G → ℕ} {o m e tk : ℕ} (h : Dues w (fun _ => True) o m e tk) (r : ∀ x s, Pay w' (route x s) (w x) fun _ => True)
include h r
theorem pays_first (fin : α → Dict G → Calls G Win) (i) : Pay w' ((reduction K W fin).first i) 0 fun y => y.2.2.1.1.Fit fun _ => True :=
  fun x _ => Pay.map _ (pay_route' r x (ChosenMoves.pay_first h) _)
theorem pays_host (hG : G.Ok) (fin : α → Dict G → Calls G Win) (x s) (u : ¬ Threshold.Move.isOracle x) (f : s.2.1.1.Fit fun _ => True) :
    Pay w' ((reduction K W fin).host x s) (fee G o (3 * m) e tk) fun y => y.2.2.1.1.Fit fun _ => True := by
  cases x with
  | oracle => exact (u rfl).elim
  | step i run z => exact Pay.map _ (pay_route' r _ (pay_front h hG (.step i run z) nofun f) _)
  | _ => exact .ret f
theorem pays_last (a s) : Pay w' ((reduction K W fun a d => lastBy pick a d).last a s) m fun _ => True :=
  Pay.map _ (pay_route' r _ (pay_last h a _) _)
end
theorem reductionPasses : ReductionPasses := fun G K W α pick A M hG hM => by
  intro B
  have d (c : Move G → Bool) {o m} (h₁ : ∀ z, (c (.online (.ora z))).toNat ≤ o) (h₂ : ∀ x, ¬ Move.isOra x → (c x).toNat ≤ m) :=
    dues_of (G := G) (Sum.elim (fun y => c y.1) fun _ => false) (e := 0) h₁ (fun x _ => h₂ x) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => rfl) fun _ => le_rfl
  have own (c : Move G → Bool) {o m n} (h₁ : ∀ z, (c (.online (.ora z))).toNat ≤ o) (h₂ : ∀ x, ¬ Move.isOra x → (c x).toNat ≤ m)
      (l : 0 + (fee G o (3 * m) 0 m * M + m) ≤ n) : (reduction K W fun a d => lastBy pick a d).Own Threshold.Move.isOracle (onBelow c) A n :=
    own_of (pays_first (d c h₁ h₂) (route_pays c) _) (pays_host (d c h₁ h₂) (route_pays c) hG _) (pays_last (d c h₁ h₂) (route_pays c)) hM l
  have p := tools.passes _ _ _ _ _ _ _ _ (reduction K W fun a d => lastBy pick a d) _ _ _ (reduction_profile _)
  have f₁ := fee_le G M; have f₂ : fee G 1 (3 * 0) 0 0 * M ≤ fee G 1 0 1 0 * M := Nat.mul_le_mul_right _ (by unfold fee; omega)
  refine ⟨fun v => p.1 ⟨(0, blank W, {})⟩ A v _ (own (o := 1) (m := 0) _ (fun _ => le_rfl) (fun x w => by simpa using w) (by omega)),
    p.2.1 A _ (own (o := 0) (m := 1) _ (fun _ => le_rfl) (fun _ _ => Bool.toNat_le _) (by simp only [fee, moves]; omega)), fun i => ?_, fun n hA i => ?_⟩
  · have no (x : Move G) (v : ¬ apart x) : x.isPeek = false := Bool.eq_false_iff.2 fun w => v (by simp [apart, w])
    have h := dues_at (G := G) (Sum.elim (fun y => y.1.isPeek) fun _ => false) (o := 0) (m := 0) (e := 0) (t := 1) (fun _ => le_rfl) (fun x _ w => by simp [no x w])
      (fun _ _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => rfl) fun _ => le_rfl
    refine Law.calls_mono (pay_aside _ (Pay.play (o := Threshold.Move.isOracle) (j := 0) (q := 0) (k := fee G 0 (3 * 0) 0 1) (a := 0)
      (Inv := fun s : (Party G → Dig) × (Books W × Dict G) × Shelf G => s.2.1.1.Fit fun _ => True) (pays_first h (route_pays Move.isPeek) _ i) (fun x s f => ?_)
      (fun a s _ => pays_last h (route_pays Move.isPeek) a s) hM (.inl rfl))) (by simp [fee])
    by_cases u : Threshold.Move.isOracle x
    · rw [if_pos u, (reads _).host s x u]
      refine .map _ (Pay.mono (P := fun _ => True) ?_ le_rfl fun _ _ => f)
      rcases x with ((z | x) | x) | _ | _ | _ <;> try cases u
      · exact .ask (Sum.inl (Move.online (.ora z))) id le_rfl fun _ => trivial
      · rw [routine]
        obtain ⟨_, e⟩ | ⟨c, _, e⟩ := single_source (s.2.1.1.who, s.2.1.1.pads, s.2.1.1.left, s.2.2) x <;> rw [e]
        exacts [.ret trivial, ⟨le_rfl, fun _ => trivial⟩]
      · exact ⟨le_rfl, fun _ => trivial⟩
    · rw [if_neg u]; exact pays_host h (route_pays Move.isPeek) hG _ x s u f
  have h := d Move.isOra (o := 1) (m := 0) (fun _ => le_rfl) fun x w => by simpa using w
  refine Law.calls_mono (pay_aside _ (Pay.play (o := Threshold.Move.isOracle) (j := 1) (k := fee G 1 (3 * 0) 0 0) (a := 0)
    (Inv := fun s : (Party G → Dig) × (Books W × Dict G) × Shelf G => s.2.1.1.Fit fun _ => True) (pays_first h (route_pays _) _ i) (fun x s f => ?_)
    (fun a s _ => pays_last h (route_pays _) a s) hM (.inr hA))) ?_
  swap; · omega
  by_cases u : Threshold.Move.isOracle x
  · rw [if_pos u, (reads _).host s x u]
    exact .map _ ((weigh_pay ((reads (K := K) (W := W) fun a d => lastBy pick a d).weigh _ x 1 u)).mono le_rfl fun _ _ => f)
  · rw [if_neg u]; exact pays_host h (route_pays _) hG _ x s u f
theorem counted : Counted := fun G K W n M hG =>
  ⟨fun A a m => let h := reductionPasses G K W _ (passedOn G) A M hG m; ⟨h.2.2.2 n a, h.2.1, h.2.2.1⟩,
    fun A a m => let h := reductionPasses G K W _ (fun same (a : Guess G) d l => a.win (d.place same l)) A M hG m; ⟨h.2.2.2 n a, h.2.1, h.2.2.1⟩⟩

/-! ## The solvers -/
section
variable {named : Bool} {w : KemCall G ⊕ Oracle G ⊕ Own G → ℕ} {a d : ℕ} (h₁ : ∀ j c, w (.inl (.dec j c)) ≤ d) (h₂ : ∀ z, w (.inr z) ≤ a)
include h₁ h₂
theorem pay_key (s : Held G) (i j h) : Pay w (s.key named i j h) (2 * d + 2 * a) fun _ => True := by
  have sec (j c) : Pay w (secretBy j c) d fun _ => True := .ask _ _ (h₁ ..) fun _ => trivial
  have one (z) : Pay w (oracle z) a fun _ => True := .ask (Sum.inr (Sum.inl z)) id (h₂ _) fun _ => trivial
  cases h with
  | none => exact pay_ite (fun _ => .ret trivial) fun _ => .ask (Sum.inr (Sum.inr _)) id ((h₂ _).trans (by omega)) fun _ => trivial
  | some h =>
    exact pay_ite (fun _ => Pay.up (n := a + (d + (a + 0))) ((one _).bind fun _ _ => (sec ..).bind fun _ _ => (one _).bind fun _ _ => .ret trivial) (by omega)) fun _ =>
      pay_ite (fun _ => .ask (Sum.inr (Sum.inr _)) id ((h₂ _).trans (by omega)) fun _ => trivial) fun _ =>
      Pay.up (n := d + (a + (d + (a + 0)))) ((sec ..).bind fun _ _ => (one _).bind fun _ _ => (sec ..).bind fun _ _ => (one _).bind fun _ _ => .ret trivial) (by omega)
/-- The weight of an answer: k for each key, a for each call of an oracle, and e for a challenge. -/
def toll (k a e : ℕ) : Wish G → ℕ
  | .old _ (.close _ _ S ..) => #S * (k + 3 * a) + a | .old _ (.due _ S _) | .old _ (.deposit _ _ S) | .old _ (.padded _ S ..) | .old _ (.verdict _ S ..) => #S * (k + a)
  | .old _ (.runKey ..) | .old _ (.tag ..) | .old _ (.check ..) | .old _ (.expects ..) => k + a
  | .send .. => e | .flow .. => k + 3 * a | .wide .. => 3 * a | _ => a
theorem pay_served {e} (h₃ : ∀ j, w (.inl (.enc j)) ≤ e) (i x) (s : Held G) : Pay w (Held.serve named i x s) (toll (2 * d + 2 * a) a e x) fun _ => True := by
  have one (z) : Pay w (oracle z) a fun _ => True := .ask (Sum.inr (Sum.inl z)) id (h₂ _) fun _ => trivial
  have own (z) : Pay w (mine z) a fun _ => True := .ask (Sum.inr (Sum.inr z)) id (h₂ _) fun _ => trivial
  have at₁ (z : Point G) : Pay (fun _ => a) (at' z) a fun _ => True := .ask (Sum.inr z) id le_rfl fun _ => trivial
  have old (κ : Ring G) (x : Want G) {n m} (l : (peers i x).length ≤ n) (u : ∀ keys, Pay (fun _ => a) (x.real i keys 0) m fun _ => True) :
      Pay w (do let l ← (peers i x).mapM fun j => (j, ·) <$> s.key named i j (κ j)
                (·, s) <$> (x.real i (fun j => (l.lookup j).getD 0) 0).via fun
                  | .inl z => oracle (.inl (.inl z)) | .inr y => unspot i κ y <$> oracle (.inl (.inr (spot i κ y)))) (n * (2 * d + 2 * a) + m) fun _ => True :=
    Pay.bind (.mapM' _ l fun _ _ => .map _ (pay_key h₁ h₂ ..)) fun _ _ => .map _ ((u _).via fun z => by cases z; exacts [one _, .map _ (one _)])
  have few (S : Finset (Party G)) : (others S i).length ≤ #S := by rw [others, length_sort]; exact card_erase_le
  rcases x with ⟨κ, x⟩ | _ | ⟨u, t, j⟩ | _ | _ | _ | _
  rotate_right; · exact .map _ (one _)
  · cases x with
    | nonce | seeds => exact .map _ (own _)
    | ora z => exact (old κ (.ora z) (n := 0) (m := a) le_rfl fun _ => .ask (Sum.inl z) id le_rfl fun _ => trivial).up (by simp [toll])
    | hash x => exact (old κ (.hash x) (n := 0) (m := a) le_rfl fun _ => at₁ _).up (by simp [toll])
    | pub x => exact (old κ (.pub x) (n := 0) (m := a) le_rfl fun _ => at₁ _).up (by simp [toll])
    | runKey j r => exact (old κ (.runKey j r) (n := 1) (m := a) le_rfl fun _ => at₁ _).up (by simp [toll])
    | tag j v x => exact (old κ (.tag j v x) (n := 1) (m := a) le_rfl fun _ => at₁ _).up (by simp [toll])
    | check j v x y => exact (old κ (.check j v x y) (n := 1) (m := a) le_rfl fun _ => .map _ (at₁ _)).up (by simp [toll])
    | expects v j y => exact (old κ (.expects v j y) (n := 1) (m := a) le_rfl fun _ => .map _ (at₁ _)).up (by simp [toll])
    | due v S y =>
      exact (old κ (.due v S y) (m := #S * a) (few S) fun keys => .map _ ((Pay.mapM' _ (few S) fun j _ => at₁ (.keyed (keys j) (.mark .view j i v))).mono le_rfl
        fun _ _ => trivial)).up (by simp only [toll]; nlinarith)
    | deposit r v S =>
      exact (old κ (.deposit r v S) (m := #S * a) (few S) fun keys => .map _ ((Pay.mapM' _ (few S) fun j _ => .map _ (at₁ (.keyed (keys j) (.pad v (pairOf i j))))).mono le_rfl
        fun _ _ => trivial)).up (by simp only [toll]; nlinarith)
    | padded v S n b y =>
      exact (old κ (.padded v S n b y) (m := #S * a) (few S) fun keys => .map _ (.map _ ((Pay.mapM' _ (few S) fun j _ => .map _ (at₁ (.keyed (keys j) (.pad v (pairOf i j))))).mono le_rfl
        fun _ _ => trivial))).up (by simp only [toll]; nlinarith)
    | verdict v S n b y =>
      exact (old κ (.verdict v S n b y) (m := #S * a) (few S) fun keys => .map _ (.map _ ((Pay.mapM' _ (few S) fun j _ => .map _ (at₁ (.keyed (keys j) (.pad v (pairOf i j))))).mono le_rfl
        fun _ _ => trivial))).up (by simp only [toll]; nlinarith)
    | close l v S last y =>
      refine (old κ (.close l v S last y) (few S) (m := #S * a + (#S * a + (#S * a + (a + 0)))) fun keys =>
        Pay.bind (Pay.mapM' _ (few S) fun j _ => at₁ (.keyed (keys j) (.mark l i j v))) fun _ _ =>
        Pay.bind (Pay.mapM' _ (few S) fun j _ => at₁ (.keyed (keys j) (.mark l j i v))) fun due _ => ?_).up (by simp only [toll]; nlinarith)
      cases last
      · exact Pay.bind (P := fun _ => True) (.ret trivial) fun _ _ => (at₁ _).bind fun _ _ => .ret trivial
      · exact Pay.bind (Pay.mapM' _ ((List.length_zip ▸ min_le_left ..).trans (few S)) fun x _ => at₁ (.markHash v x.1 i x.2)) fun _ _ => (at₁ _).bind fun _ _ => .ret trivial
  · exact .map _ (one _)
  · rw [Held.serve]; split
    · exact .ret trivial
    · exact .map _ (pay_ite (fun _ => .map _ fun _ _ => trivial) fun _ => .ask _ _ (h₃ j) fun _ => trivial)
  · exact Pay.up (n := 2 * d + 2 * a + (a + (a + (a + 0)))) ((pay_key h₁ h₂ ..).bind fun _ _ => (one _).bind fun _ _ => (one _).bind fun _ _ => (one _).bind fun _ _ => .ret trivial)
      (by simp only [toll]; omega)
  · exact Pay.up (n := a + (a + a)) ((own _).bind fun _ _ => (one _).bind fun _ _ => .map _ (one _)) (by simp only [toll]; omega)
  · exact .map _ (one _)
end
theorem toll_prices (i : Party G) (k a e : ℕ) : Prices i (toll k a e) (fun _ _ => True) a a a (3 * a) (k + a) (k + a) (k + a) (256 * (k + 3 * a) + a) (256 * (k + a)) (k + a)
    a e (k + 3 * a) (128 * (k + a)) (128 * (k + a)) := by
  refine ⟨fun _ => trivial, fun _ _ => ?_, fun _ _ _ _ _ _ _ v _ => Nat.add_le_add_right (Nat.mul_le_mul_right _ v) _, fun _ _ _ _ _ v => Nat.mul_le_mul_right _ v,
    fun _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ _ _ _ _ => le_rfl, fun _ _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ => le_rfl⟩
  constructor <;> intros <;> simp only [toll] <;> first | exact le_rfl | omega | exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _ |
    exact Nat.mul_le_mul_right _ (by omega)
variable {named : Bool} {win : Goal (layered W) α}
/-- Each desk of the solver is fit. -/
def Fit (s : (solver K named W win).σ) : Prop := ∀ i, (s.2.2.1 i).Fit (fun _ _ => True) i
theorem pay_solver (hG : G.Ok) {w : KemCall G ⊕ Oracle G ⊕ Own G → ℕ} {a d e n : ℕ} (h₁ : ∀ j c, w (.inl (.dec j c)) ≤ d) (h₂ : ∀ z, w (.inr z) ≤ a)
    (h₃ : ∀ j, w (.inl (.enc j)) ≤ e) (l : let k := 2 * d + 2 * a
      price G a a a (3 * a) (k + a) (k + a) (k + a) (256 * (k + 3 * a) + a) (256 * (k + a)) (k + a) a e (k + 3 * a) (128 * (k + a)) (128 * (k + a)) + a ≤ n)
    (x s) (u : ¬ Threshold.Move.isOracle x) (f : Fit s) : Pay w ((solver K named W win).host x s) n fun y => Fit y.2 := by
  cases x with
  | oracle => exact (u rfl).elim
  | step i run x =>
    refine pay_ite (fun _ => Pay.map _ ((((pay_desk_fit (toll_prices i _ a e) hG (f i) x).serve (pay_served h₁ h₂ h₃ i) _).mono l fun y hy j => ?_))) fun _ => .ret f
    by_cases v : j = i
    exacts [by subst v; simpa only [update_self] using hy (.inr fun _ _ => trivial), by simpa only [update_of_ne v] using f j]
  | _ => exact .ret f
theorem solver_first {w : KemCall G ⊕ Oracle G ⊕ Own G → ℕ} (pk) : Pay w ((solver K named W win).first pk) 0 fun y => Fit y.2 :=
  fun _ _ _ _ _ _ _ => ⟨fun _ _ m => (by cases m), fun _ m => by cases m⟩
theorem solver_last (c : KemCall G → Bool) (a s) : Pay (fun x => (onBelow c x).toNat) ((solver K named W win).last a s) 0 fun _ => True :=
  .map _ ((Pay.free _).via fun z => .ask (Sum.inr (Sum.inl z)) id le_rfl fun _ => trivial)
theorem solverCounted : SolverCounted := fun G K W α named win M S A hG ⟨hM, hS⟩ pk => by
  refine ⟨run_calls (solver K named W win) (fun _ => (solver_first _).mono le_rfl fun _ _ => trivial) (fun x s => ?_) (solver_last _) hS pk, ?_⟩
  · cases x with
    | oracle z => exact .map _ (.ask (Sum.inr (Sum.inl z)) id (Nat.zero_le _) fun _ => trivial)
    | step i run x =>
      refine pay_ite (fun _ => Pay.map _ ?_) fun _ => .ret trivial
      rw [keyStart_step]
      exact (pay_sends (w := toll (2 * 0 + 2 * 0) 0 1) (fun x u => by
        rcases x with ⟨_, x⟩ | _ | _ | _ | _ | _ | _
        exacts [by cases x <;> simp [toll], rfl, (nomatch u), rfl, rfl, rfl, rfl]) hG (fun x => by
        rcases x with ⟨_, x⟩ | _ | _ | _ | _ | _ | _ <;> first | exact le_rfl | exact Nat.zero_le _ | (cases x <;> simp [toll])) _ x).serve
        (pay_served (fun _ _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) i) _
    | _ => exact .ret trivial
  · refine Law.calls_mono (pay_aside _ (Pay.play (o := Threshold.Move.isOracle) (j := 0) (q := 0) (k := 2 ^ 3 * (G.n + 2 ^ 8)) (solver_first pk) (fun x s f => ?_)
      (fun a s _ => solver_last _ a s) hM (.inl rfl))) (by nlinarith)
    by_cases u : Threshold.Move.isOracle x
    · rw [if_pos u]
      cases x with
      | oracle z => exact .map _ (.ask (Sum.inr (Sum.inl z)) id le_rfl fun _ => f)
      | _ => cases u
    · rw [if_neg u]
      exact pay_solver hG (a := 0) (d := 1) (e := 0) (fun _ _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (by unfold price rate; omega) x s u f
theorem pointwise : Pointwise := fun G K W α => ⟨fun fin x s u => let ⟨f, e, w⟩ := reduction_profile fin x s u; ⟨f, Made.weigh_plain (w 1), e⟩,
  fun named win x s u => by
    cases x with
    | oracle z => exact ⟨oracle z, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
    | _ => cases u⟩
end MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem
