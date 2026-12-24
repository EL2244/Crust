import Block.Statement.Tossed
import Common.Tools.Calls
/-! # Counts of calls in the game with tossed coins and in its reduction -/
noncomputable section
namespace Block.Tossed
open Common Common.Threshold Moulin Classical MoulinUnaided.EngineWire
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit)
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
variable [kit : Kit] {Q : Caps} {C : Finset ℕ} {α : Type}

theorem calls_ask {Z : Type} {V : Z → Type} {o : Z → Bool} {x : Z} {k : V x → Prog Z V α} {m : ℕ} (h : (o x).toNat ≤ m)
    (hk : ∀ r, (k r).Calls o (m - (o x).toNat)) : (Prog.ask x k).Calls o m := ⟨h, hk⟩
/-- A program whose calls all go to unmarked calls makes no marked call. -/
theorem calls_via_none {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {o : Z' → Bool} {g : (x : Z) → Prog Z' V' (V x)}
    (hg : ∀ x, (g x).Calls o 0) (p : Prog Z V α) (m : ℕ) : (p.via g).Calls o m :=
  (Prog.Calls.via (o := fun _ => false) (k := 0) (fun x => (hg x).mono (Nat.zero_le _)) (Prog.Calls.none p 0)).mono (Nat.zero_le _)
/-- A step of a toss makes one call of the toss at most, and it is no call of `G`. -/
theorem calls_toss {c : Tosses.Call (plan C) ⊕ Keep → Bool} {b : ℕ} (hk : ∀ y, c (.inr y) = false)
    (hc : ∀ y, (∀ x, y ≠ .G x) → (c (.inl y)).toNat ≤ b) (i t st) : (toss C i t st).Calls c b := by
  have k (y) (m : ℕ) : (c (.inr y)).toNat ≤ m := by rw [hk]; exact Nat.zero_le _
  have e (y) (m : ℕ) : m - (c (.inr y)).toNat = m := by rw [hk]; rfl
  cases t with
  | commit sid S =>
    unfold toss; dsimp only; generalize st sid = x
    cases x with
    | joined =>
      refine Prog.Calls.ite (calls_ask (k _ _) fun _ => ?_) trivial
      rw [e]; exact .ite (calls_ask (hc _ nofun) fun _ => trivial) trivial
    | _ => exact True.intro
  | reveal sid v =>
    unfold toss; dsimp only; generalize st sid = x
    cases x with
    | vowed =>
      refine Prog.Calls.ite (calls_ask (k _ _) fun _ => ?_) trivial
      rw [e]; exact .ite (calls_ask (hc _ nofun) fun _ => trivial) trivial
    | _ => exact True.intro
  | read sid r =>
    unfold toss; dsimp only; generalize st sid = x
    cases x with
    | opened =>
      refine calls_ask (hc _ nofun) fun v => ?_
      cases v with
      | none => exact True.intro
      | some v => exact calls_ask (k _ _) fun _ => trivial
    | _ => exact True.intro

/-! ## The game -/
/-- A mark on the calls of the toss, read on all oracles. -/
def marks (o : Tosses.Call (plan C) → Bool) : Hashes C → Bool := Sum.elim o fun _ => false
variable {o : Tosses.Call (plan C) → Bool}
theorem calls_lift (p : Prog Oracle Oracle.Answer α) (m : ℕ) : (lift C p).Calls (marks o) m :=
  calls_via_none (V := Oracle.Answer) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) p m
theorem calls_aside {p : Prog (Hashes C) (Hashes.Ans C) α} {m : ℕ} (h : p.Calls (marks o) m) : (aside Oracle.law p).Calls o m := by
  refine Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun x T => ?_) h _).mono (one_mul _).le)
  rcases x with z | z
  · exact ((Prog.Calls.call z).mono (one_mul _).ge).map
  · simp only [keeps]
    split
    · trivial
    · exact (Prog.Calls.sample _ _).map
theorem calls_ideal (bad c y z) : ((tossed Q C).ideal bad c y z).Calls (marks o) 0 := by
  obtain ⟨⟨⟨b, s⟩, B⟩, L⟩ := z
  rcases y with (y | y) | y
  · cases y <;> first | exact (calls_lift _ 0).map | trivial
  · exact (calls_lift _ 0).map
  · trivial
theorem calls_step {b : ℕ} (hb : ∀ y, (∀ x, y ≠ .G x) → (o y).toNat ≤ b) (i n x s) :
    ((tossed Q C).step i n x () s).Calls (Sum.elim (marks o) fun _ => false) b := by
  rcases x with c | y | t
  · exact Prog.Calls.map (calls_via_none (fun y => by cases y <;> exact ⟨le_rfl, fun _ => trivial⟩) _ _)
  · exact Prog.Calls.map (calls_via_none (fun y => by cases y <;> exact ⟨le_rfl, fun _ => trivial⟩) _ _)
  · exact Prog.Calls.map ((Prog.Calls.via (o := Sum.elim o fun _ => false) (k := 1)
      (fun y => by cases y <;> exact ⟨(one_mul _).ge, fun _ => trivial⟩) (calls_toss (fun _ => rfl) hb i t s.2)).mono (one_mul _).le)
theorem calls_answer {b : ℕ} (hb : ∀ y, (∀ x, y ≠ .G x) → (o y).toNat ≤ b) (M : Model (tossed Q C)) (x g) {m : ℕ}
    (ho : ∀ z, x = .oracle z → (marks o z).toNat ≤ m) (hm : x.isOracle = false → b ≤ m) : (M.answer x g).Calls (marks o) m := by
  cases x <;> simp only [Model.answer]
  · exact ((Prog.Calls.call _).mono (ho _ rfl)).map
  · refine .ite (Prog.Calls.sample_bind fun _ => Prog.Calls.bind_le (Prog.Calls.serve (k := 1) (fun y s => ?_) (calls_step hb _ _ _ _) _)
      (fun _ => Prog.Calls.pure _ 0) (by have := hm rfl; omega)) trivial
    rcases y with y | y
    · exact ((Prog.Calls.call y).mono (one_mul _).ge).map
    · exact calls_ideal ..
  · trivial
  · exact .ite ((calls_ideal ..).map.mono (Nat.zero_le _)) trivial
theorem calls_game {b : ℕ} (hb : ∀ y, (∀ x, y ≠ .G x) → (o y).toNat ≤ b) (M : Model (tossed Q C)) {c : Move (tossed Q C) → Bool}
    (ho : ∀ z, (marks o z).toNat ≤ (c (.oracle z)).toNat) (hm : ∀ x, x.isOracle = false → b ≤ (c x).toNat)
    {A : Adversary (tossed Q C) (Forgery τ)} {m : ℕ} (hA : ∀ w, (A w).Calls c m) :
    (aside Oracle.law (M.game C (M.unanswered 4) A)).Calls o m := by
  refine calls_aside (Prog.Calls.bind_le (a := 0 + 1 * m) (b := 0) (Prog.Calls.bind (calls_lift _ 0).map fun _ =>
    Prog.Calls.serve (fun x g => calls_answer hb M x g (fun z e => ?_) fun e => ?_) (hA _) _) (fun _ => ?_) (by omega))
  · rw [e, one_mul]; exact ho z
  · rw [one_mul]; exact hm x e
  · exact Prog.Calls.bind (b := 0) (Prog.Calls.bind (b := 0) (calls_lift _ 0) fun _ => trivial) fun _ => trivial
variable {A : Adversary (tossed Q C) (Forgery τ)} {q n M : ℕ}
/-- The game calls `G` as often as the adversary does. -/
theorem Plays.hashes (h : Plays Q C A q n M) (m : Model (tossed Q C)) :
    (aside Oracle.law (m.game C (m.unanswered 4) A)).Calls (· matches .G _) q :=
  calls_game (b := 0) (fun y hy => by cases y <;> first | exact absurd rfl (hy _) | exact le_rfl) m
    (fun z => by rcases z with z | z; exacts [by cases z <;> exact le_rfl, Nat.zero_le _]) (fun _ _ => Nat.zero_le _) fun w => (h w).1
/-- It runs one step of an honest party's toss for a move at most. -/
theorem Plays.steps (h : Plays Q C A q n M) (m : Model (tossed Q C)) :
    (aside Oracle.law (m.game C (m.unanswered 4) A)).Calls (fun x => !(x matches .G _)) M :=
  calls_game (b := 1) (fun _ _ => Bool.toNat_le _) m
    (fun z => by rcases z with z | z; exacts [by cases z <;> exact le_rfl, Nat.zero_le _]) (fun x e => by simp only [e]; exact le_rfl)
    fun w => (h w).2.2.1.or (h w).2.2.2

/-! ## The reduction -/
variable {c : Move (scheme Q) → Bool}
theorem calls_tossing {b : ℕ} (hb : ∀ y, y.isOracle = false → (c y).toNat ≤ b) (i x s) :
    (tossing Q C i x s).Calls c (b * (x.isLeft).toNat) := by
  obtain ⟨L, z⟩ := s
  rcases x with x | x
  · cases x <;> simp only [tossing]
    case reveal =>
      split
      · exact Prog.Calls.bind_le ((Prog.Calls.call _).mono (hb _ rfl)) (fun _ => (Prog.Calls.sample _ 0).map) (by simp)
      · exact (Prog.Calls.sample _ _).map
    all_goals exact (Prog.Calls.sample _ _).map
  · trivial
theorem calls_simulate {b : ℕ} (hb : ∀ y, y.isOracle = false → (c y).toNat ≤ b) (x σ) {m : ℕ}
    (ho : ∀ z, x = .oracle (.inr z) → (c (.oracle z)).toNat ≤ m) (hm : x.isOracle = false → b ≤ m) : (simulate Q C x σ).Calls c m := by
  have pass (y : Move (scheme Q)) (e : y.isOracle = false) (l : b ≤ m) : (call y : Trusted Q _).Calls c m :=
    (Prog.Calls.call y).mono ((hb y e).trans l)
  cases x with
  | oracle z =>
    rcases z with z | z
    · exact (Prog.Calls.sample _ _).map
    · exact ((Prog.Calls.call _).mono (ho z rfl)).map
  | corrupt => trivial
  | step i n x =>
    rcases x with x | y | t
    · exact (pass _ rfl (hm rfl)).map
    · exact (pass _ rfl (hm rfl)).map
    · refine Prog.Calls.ite trivial (Prog.Calls.map ((Prog.Calls.serve (o := Sum.isLeft) (k := b) (calls_tossing hb i)
        (calls_toss (b := 1) (fun _ => rfl) (fun _ _ => le_rfl) i t _) _).mono ?_))
      rw [mul_one]; exact hm rfl
  | ideal k y =>
    rcases y with (y | y) | y
    · cases y with
      | name => exact Prog.Calls.ite (pass _ rfl (hm rfl)).map trivial
      | coin => trivial
      | _ => exact (pass _ rfl (hm rfl)).map
    · exact (pass _ rfl (hm rfl)).map
    · trivial
/-- The reduction calls the oracles as often as the adversary does, and makes one move for a move at most. -/
theorem Plays.reduction (h : Plays Q C A q n M) :
    (∀ w, Law.Calls Move.isOracle (toTrusted Q C A w) n) ∧ Sends Move.isOracle (toTrusted Q C A) M :=
  ⟨fun _ => (Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun x σ => calls_simulate (b := 0) (fun y e => by simp [e]) x σ
      (fun z e => by subst e; exact le_rfl) fun _ => Nat.zero_le _) (h _).2.1 _).mono (one_mul _).le)).law,
    fun _ => (Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun x σ => calls_simulate (b := 1) (fun _ _ => Bool.toNat_le _) x σ
      (fun z _ => Nat.zero_le _) fun e => by simp only [e]; exact le_rfl) (h _).2.2.1 _).mono (one_mul _).le)).law⟩
end Block.Tossed
