import MoulinMajority.Counted.Proof.Coordinator.Rep
import MoulinMajority.Counted.Proof.Programs.ByteStub
import MoulinMajority.Counted.Proof.Programs.SeatCode
import MoulinMajority.Counted.Proof.Programs.WirePay
open Cost MoulinMajority.Approvals MoulinMajority.Counted.Programs
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Cheaters.Gate
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open MoulinMajority.Approvals (D pass ora hashed)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {E : Library} {δ : ENNReal} {φ : Fees} {X Y : Type} {v : Val} {c c' c'' : Code} {a b k m m' n n' n'' s β π : ℕ}
  {S S₁ S' : Cost.Rep (Approvals.Hosts G)} {r : Cost.Rep X} {r' : Cost.Rep Y}

def low (β : ℕ) (φ : Fees) : Port (ByteMove G) ByteMove.Reply := { wiredPort β φ with fee := fun x => realFee φ x + 64 + 6 }
abbrev Dt (E : Library) (δ : ENNReal) (β : ℕ) (φ : Fees) (v : Val) (S : Cost.Rep (Approvals.Hosts G)) (p : D G X) (r : Cost.Rep X) (S' : Cost.Rep (Approvals.Hosts G))
    (c : Code) (n : ℕ) : Prop := St E δ (low β φ) (fun _ => 0) any v S (steps p) r S' c n
theorem dMono {p : D G X} {r₁ : Cost.Rep X} (h : Dt E δ β φ v S p r S₁ c n) (hr : ∀ a w, r a w → r₁ a w) (hS : ∀ s t, S₁ s t → S' s t) :
    Dt E δ β φ v S p r₁ S' c n := h.mono (fun _ _ => id) hr hS le_rfl
theorem dTo {p : D G X} (h : Dt E δ β φ v S p r S₁ c n) [e : Cost.Sub S₁ S'] : Dt E δ β φ v S p r S' c n := dMono h (fun _ _ => id) e.out
theorem dLe {p : D G X} (h : Dt E δ β φ v S p r S' c n) (e : n ≤ n') : Dt E δ β φ v S p r S' c n' :=
  h.mono (fun _ _ => id) (fun _ _ => id) (fun _ _ => id) e
theorem dAs (p' : D G X) {p : D G X} (e : p = p') (h : Dt E δ β φ v S p' r S' c n) : Dt E δ β φ v S p r S' c n := e ▸ h
theorem dPure {x : X} [e : Cost.Sub S S'] (h : Ev E v x r c n) :
    Dt E δ β φ v S (pure x) r S' (tagged 1 c) (n + 7) := dMono (St.pure (h := h)) (fun _ _ => id) e.out
theorem dFail [e : Cost.Sub S S'] : Dt E δ β φ v S (failure : D G X) r S' (tagged 0 (.num 0)) 8 :=
  (St.throw (r₀ := sized 1) (e := ())).mono (fun _ _ => id) (fun _ _ h => h.elim) e.out le_rfl
theorem dBind (S₁ : Cost.Rep (Approvals.Hosts G)) [e : Cost.Sub S₁ S'] {p : D G X} {q : X → D G Y} (h : Dt E δ β φ v S p r S₁ c n)
    (h' : ∀ z : Cost.Held r, Dt E δ β φ (pair v z.w) S₁ (q z.a) r' S' c' n') :
    Dt E δ β φ v S (p >>= q) r' S' (andThen c c') (n + n' + 23) := by
  unfold Dt; rw [steps_bind]; exact St.bind' h h' e.out
theorem dNext [e : Cost.Sub S S'] {p : D G X} {q : X → D G Y} (h : Dt E δ β φ v S p r S c n)
    (h' : ∀ z : Cost.Held r, Dt E δ β φ (pair v z.w) S (q z.a) r' S' c' n') :
    Dt E δ β φ v S (p >>= q) r' S' (andThen c c') (n + n' + 23) := dBind S h h'
theorem dMap {p : D G X} {g : X → Y} (h : Dt E δ β φ v S p r S' c n) (h' : ∀ z : Cost.Held r, Ev E (pair v z.w) (g z.a) r' c' n') :
    Dt E δ β φ v S (g <$> p) r' S' (andThen c (tagged 1 c')) (n + (n' + 7) + 23) := by
  unfold Dt; rw [steps_map]; exact St.map (g := fun _ => r') (h := h) (h' := h')
def pin (S : Cost.Rep (Approvals.Hosts G)) (x : Approvals.Hosts G) : Cost.Rep (Approvals.Hosts G) := fun s t => S s t ∧ s.grants = x.grants ∧ s.traces = x.traces
instance {x : Approvals.Hosts G} [h : Cost.Sub S S'] : Cost.Sub (pin S x) S' := ⟨fun _ _ u => h.out _ _ u.1⟩
theorem dGet {q : Approvals.Hosts G → D G Y} (h : ∀ z : Cost.Held S, Dt E δ β φ (pair v z.w) (pin S z.a) (q z.a) r' S' c n) :
    Dt E δ β φ v S (MonadState.get >>= q) r' S' (.comp c (.pair .id .snd)) (n + 4) := ⟨fun s t hS =>
  ((h ⟨s, t, hS⟩).out s t ⟨hS, rfl, rfl⟩).right _ fun a y g ⟨h1, h2, h3⟩ => ⟨h1, h2, by simp only at *; omega⟩⟩
theorem dModify {f : Approvals.Hosts G → Approvals.Hosts G} (h : ∀ z : Cost.Held S, Ev E (pair v z.w) (f z.a) S' c n) :
    Dt E δ β φ v S (modify f) any S' (.pair (.pair (.num 1) .id) c) (n + 5) := St.paid (d := 0) h (fun _ _ _ => le_rfl) le_rfl
theorem dSet {x : Approvals.Hosts G} (h : Ev E v x S' c n) :
    Dt E δ β φ v S (set x) any S' (.pair (.pair (.num 1) .id) (.comp c .fst)) (n + 7) :=
  dMono (St.set (h := h)) (fun _ _ => id) fun _ _ u => u.1
theorem dIte {P : Prop} {i : Decidable P} {p p' : D G X} (h : Ev E v P (sized b) c n) (h' : P → Dt E δ β φ v S p r S' c' n')
    (h'' : ¬ P → Dt E δ β φ v S p' r S' c'' n'') :
    Dt E δ β φ v S (@ite _ P i p p') r S' (.ite (.comp c .fst) c' c'') (n + 2 + max n' n'' + 1) := by
  unfold Dt; rw [steps_ite]
  exact St.dite (m := fun _ => steps p) (m' := fun _ => steps p') (f := fun _ => r) (f' := fun _ => r) (g := fun _ => S') (g' := fun _ => S')
    (h := h) (h' := fun e => h' e.down) (h'' := fun e => h'' e.down)
theorem dNeed [e : Cost.Sub S S'] {P : Prop} {q : Unit → D G X} (h : Ev E v P (sized b) c n) (h' : P → Dt E δ β φ v S (q ()) r S' c' n') :
    Dt E δ β φ v S (Approvals.need P >>= q) r S' (.ite (.comp c .fst) c' (tagged 0 (.num 0))) (n + 2 + max n' 8 + 1) := by
  have : (Approvals.need P >>= q) = if P then q () else failure := by unfold Approvals.need; split_ifs <;> rfl
  rw [this]; exact dIte h h' fun _ => dFail
theorem dOption {o : Option Y} (f : Option Y → D G X) (h : Ev E v o (maybe r') c n) (h' : o = none → Dt E δ β φ v S (f none) r S' c' n')
    (h'' : ∀ z : Cost.Held r', o = some z.a → Dt E δ β φ (pair v z.w) S (f (some z.a)) r S' c'' n'') :
    Dt E δ β φ v S (f o) r S' (orElse' c c'' c') (n + max n' n'' + 19) := by
  refine ⟨fun s t hS => ?_⟩
  obtain ⟨w, i, h1, hr, hn⟩ := h.out
  rw [run, run]
  change Sim _ _ _ _ (Prog.bind (Prog.bind (Prog.bind (run E c v) _) _) _)
  rw [h1]
  change Sim _ _ _ _ (Prog.bind (Prog.bind (if w = num 0 then _ else _) _) _)
  cases o with
  | none =>
    rw [if_pos (show w = num 0 from hr)]
    refine ((((h' rfl).out s t hS).right' _).right' _).right _ ?_
    rintro b _ g' ⟨_, ⟨y, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩
    exact ⟨h1, h2, by simp only at *; omega⟩
  | some a =>
    rw [if_neg (by rintro rfl; exact absurd hr.1 (by simp [Val.fst]))]
    refine ((((h'' ⟨a, w.snd, hr.2⟩ rfl).out s t hS).right' _).right' _).right _ ?_
    rintro b _ g' ⟨_, ⟨y, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩
    exact ⟨h1, h2, by simp only at *; omega⟩
theorem dOnce {x : Y} (q : Y → D G X) (h : Ev E v x r' c n)
    (h' : ∀ z : Cost.Held r', z.a = x → Dt E δ β φ (pair v z.w) S (q z.a) r S' c' n') :
    Dt E δ β φ v S (q x) r S' (.comp c' (gain c)) (n + n' + 7) :=
  St.once (r := fun y w => r' y w ∧ y = x) (fun y => steps (q y)) (h.as fun _ u => ⟨u, rfl⟩) fun z => h' ⟨z.a, z.w, z.ok.1⟩ z.ok.2

class Blind (S : Cost.Rep (Approvals.Hosts G)) : Prop where out : ∀ s l t, S s t → S { s with seen := l } t
instance {x : Approvals.Hosts G} [h : Blind S] : Blind (pin S x) := ⟨fun s l t u => ⟨h.out s l t u.1, u.2⟩⟩
theorem dAsk {x : ByteMove G} {y : Y} {f : x.Reply → Option X} {u : Approvals.Hosts G → Approvals.Hosts G} {post : Code} (h : Ev E v y r' c n)
    (H : ∀ w, r' y w → realCall β x w ∧ w.size ≤ s) (hu : ∀ a t, S a t → S (u a) t)
    (hf : ∀ z w, realReply x z w → ∃ o j, run E post w = pure (o, j) ∧ j ≤ 4 ∧ outcome any r ((f z).elim (.error ()) .ok) o) :
    Dt E δ β φ v S (fun a => .ask x fun z => .ret (f z, u a)) r S (.pair (.comp post (.comp .ask (.comp c .fst))) .snd)
      (n + s + realFee φ x + 90) := ⟨fun a t hS => by
  obtain ⟨w, m, h1, h2, h3⟩ := h.out
  simp only [run]
  change Sim _ _ _ _ (Prog.bind (Prog.bind (Prog.bind (Prog.bind (run E c v) _) _) _) _)
  rw [h1]
  have e : w.fst = num 0 ↔ x.isOra := by rw [(H w h2).1.1]; cases x.isOra <;> simp [Val.fst]
  refine .ask ⟨w, rfl, (H w h2).1, e⟩ fun z u hz => ?_
  obtain ⟨o, j, g1, g2, g3⟩ := hf z u hz
  change Sim _ _ _ _ (Prog.bind (Prog.bind (run E post u) _) _)
  rw [g1]
  exact .ret ⟨g3, hu a t hS, by have := (H w h2).2; simp only [low]; omega⟩⟩
abbrev askCode (post c : Code) : Code := .pair (.comp post (.comp .ask (.comp c .fst))) .snd
abbrev back : Cost.Rep Bytes := sized (2 ^ 38 - 3)
theorem back_of {z : Option Bytes} {w : Val} (h : sized (2 ^ 38) z w) : outcome any back (z.elim (.error ()) .ok) w := by
  obtain ⟨rfl, h⟩ := h
  cases z
  exacts [⟨rfl, trivial⟩, ⟨rfl, rfl, by simp only [code, Option.elim, Val.size, Val.snd, Nat.size_one] at *; omega⟩]
theorem dHashed [B : Blind S] {w : String} {l : List Bytes} (h : Ev E v (encode (label w :: l)) (sized a) c n) (e : a + 8 ≤ big β) :
    Dt E δ β φ v S (hashed w l) (sized 520) S (askCode (.pair (.num 1) .id) (.pair (.num 0) (.pair (.num 1) (.pair (.num 0) c))))
      (n + a + φ.ora + 120) := by
  refine dLe (dAsk (x := .fn (.hash _)) (s := a + 10) (f := fun y => some (List.ofFn y)) ((evTag 0).two ((evTag 1).two ((evTag 0).two h))) ?_
    (fun a t => B.out a _ t) fun z w p => ⟨_, _, rfl, by decide, rfl, p⟩) (by simp only [Nat.size_one, Nat.size_zero, realFee]; omega)
  rintro _ ⟨_, _, rfl, rfl, _, _, rfl, rfl, _, _, rfl, rfl, rfl, u⟩
  refine ⟨⟨rfl, ?_⟩, ?_⟩ <;> simp only [code, Val.size, Nat.size_one, Nat.size_zero] at * <;> omega
theorem dMatrix {rho : Shared.Gauss.Key} (h : Ev E v rho (sized a) c n) :
    Dt E δ β φ v S (ora (.a rho)) (sized (α := Mat) (2 ^ 18)) S
      (askCode (.pair (.num 1) .id) (.pair (.num 0) (.pair (.num 0) (.pair (.num 1) c)))) (n + φ.ora + 400) := by
  refine dLe (dAsk (x := .ora (.a rho)) (s := 270) (u := id) (f := some) ((evTag 0).two ((evTag 0).two ((evTag 1).two h))) ?_
    (fun a t => id) fun z w p => ⟨_, _, rfl, by decide, rfl, p⟩) (by simp only [Nat.size_one, Nat.size_zero, realFee]; omega)
  rintro _ ⟨_, _, rfl, rfl, _, _, rfl, rfl, _, _, rfl, rfl, rfl, u⟩
  have := Small.out (α := Fin 32 → Fin 256) rho
  refine ⟨⟨rfl, ?_⟩, ?_⟩ <;> simp only [code, Val.size, Nat.size_one, Nat.size_zero, big] at * <;> omega
theorem dMove {x : ByteMove G} {f : x.Reply → Option Bytes} (h : Ev E v x (sized β) c n) (o : x.isOra = false)
    (hf : ∀ z w, realReply x z w → outcome any back ((f z).elim (.error ()) .ok) w) :
    Dt E δ β φ v S (Approvals.pass x f) back S (askCode .id (.pair (.num 2) c)) (n + β + φ.move + 120) := by
  refine dLe (dAsk (s := β + 4) (u := id) ((evTag 2).two h) ?_ (fun a t => id) fun z w p => ⟨_, _, rfl, by decide, hf z w p⟩) ?_
  · rintro _ ⟨_, _, rfl, rfl, rfl, u⟩
    dsimp only at u ⊢
    refine ⟨⟨by rw [o]; rfl, ?_⟩, by simp only [Val.size, show Nat.size 2 = 2 by decide]; omega⟩
    cases x <;> first | exact u | cases o
  · have : realFee φ x = φ.move := by cases x <;> first | rfl | cases o
    simp only [this, show Nat.size 2 = 2 by decide]; omega
def lifted (p : Prog (ByteMove G) ByteMove.Reply X) : D G X := fun s => p.bind fun y => .ret (some y, s)
theorem dLifted {p : Prog (ByteMove G) ByteMove.Reply X} (h : Cost.Ex E δ (low β φ) v p r c n) :
    Dt E δ β φ v S (lifted p) r S (tagged 1 c) (n + 7) := by
  have e : steps (lifted p) = liftM p := by
    funext s; change (p.bind _).bind _ = (p.bind _).bind _; rw [bind_bind, bind_bind]; rfl
  unfold Dt; rw [e]; exact St.lift
theorem lifted_bind (p : Prog (ByteMove G) ByteMove.Reply X) (q : X → Prog (ByteMove G) ByteMove.Reply Y) :
    lifted (p >>= q) = lifted p >>= fun x => lifted (q x) := by
  funext s; change (p.bind _).bind _ = (p.bind _).bind _; rw [bind_bind, bind_bind]; rfl
theorem lifted_pure (x : X) : lifted (pure x) = (pure x : D G X) := rfl
theorem verify_lifted (pk y σ) : verify (fun y => (ora (.h y) : D G Out)) pk y σ =
    lifted (verify (fun y => call (ByteMove.ora (.h y))) pk y σ) := by
  simp only [verify, recompute, digest, lifted_bind, lifted_pure]; rfl

variable (κ : Kit G)
def Does (s : ℕ) (r : ℕ → Cost.Rep X) (f : X → D G Y) (r' : ℕ → X → Cost.Rep Y) (P : Programs.Poly) : Prop := Made s fun c =>
  ∀ (E : Library) (β π : ℕ) [Lends E G κ β π] δ φ (S : Cost.Rep (Approvals.Hosts G)) [Blind S] x w, r β x w →
    Dt E δ β φ w S (f x) (r' β x) S c (P.at β π φ)
theorem Does.call {κ : Kit G} {r : ℕ → Cost.Rep X} {r' : ℕ → X → Cost.Rep Y} {x : X} {P : Programs.Poly} [Lends E G κ β π] [Blind S] {f : X → D G Y}
    (H : Does κ s r f r' P) (h : Ev E v x (r β) c m) :
    Dt E δ β φ v S (f x) (r' β x) S (.comp (Made.code H) (.pair (.comp c .fst) .snd)) (m + P.at β π φ + 5) :=
  St.call h fun w e => Made.spec H E β π δ φ S x w e
end MoulinMajority.Counted.Cheaters.Gate
