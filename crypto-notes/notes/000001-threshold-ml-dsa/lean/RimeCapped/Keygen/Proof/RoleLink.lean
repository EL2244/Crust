import RimeCapped.Keygen.Proof.DrawLow
import RimeCapped.Keygen.Proof.RoleBase
noncomputable section
namespace RimeCapped.Keygen.Hops.Couple.Two
open Classical Function Shared.Games Common
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G) (c : Core G)
def Plain : Addr T → Prop
  | .inr (.draw _ _ .role) | .inr (.draw _ _ .kem) | .inr (.sigma _) | .inr .coin | .inr (.root _) | .inr .si | .inr (.kem _)
  | .inr (.enc ..) | .inr .hidden => False
  | .inr (.deal m .coin) => c.mine ≠ some m
  | .inr (.deal m .root) => ∀ ms a, c.star = some ms → Honest a → ms a ≠ m
  | .inr (.deal m (.seed C)) => ∀ ms, c.star = some ms → Honest ld → C = C' → ms ld ≠ m
  | .inr (.deal m (.opening _)) => ∀ ms, c.star = some ms → Honest ld → ms ld ≠ m
  | .inr (.draw m _ (.m j _)) => ∀ ms (a b : Party G), c.star = some ms → Honest a → Honest b → ms a = m → number b ≠ j
  | _ => True
inductive Link : Addr T → Addr T → Prop
  | plain (z) : Plain C' ld c z → Link z z
  | coin (m) : c.mine = some m → Link (.inr (.deal m .coin)) (.inr .coin)
  | root (ms a) : c.star = some ms → Honest a → Link (.inr (.deal (ms a) .root)) (.inr (.root a))
  | seed (ms) : c.star = some ms → Honest ld → Link (.inr (.deal (ms ld) (.seed C'))) (.inr .hidden)
  | si (ms V) : c.star = some ms → Honest ld → c.image = some V → Link (.inr (.deal (ms ld) (.opening V))) (.inr .si)
  | kem (m V) : c.kem m = some V → Link (.inr (.draw m V .kem)) (.inr (.kem m))
def Left : Addr T → Prop
  | .inr (.deal m .coin) => c.made m = none
  | .inr (.deal m .root) => c.star = none ∧ m ∉ c.past
  | .inr (.deal m (.seed C)) => C = C' ∧ c.star = none ∧ m ∉ c.past
  | .inr (.deal m (.opening _)) => c.star = none ∧ m ∉ c.past ∨ c.image = none ∧ ∃ ms, c.star = some ms ∧ Honest ld ∧ ms ld = m
  | .inr (.draw m _ .kem) => c.kem m = none
  | .inr (.draw m _ (.m j _)) => c.star = none ∧ m ∉ c.past ∨
      ∃ (ms : Party G → ℕ) (a b : Party G), c.star = some ms ∧ Honest a ∧ Honest b ∧ ms a = m ∧ number b = j ∧ ¬ c.sent a b
  | _ => False
def Right : Addr T → Prop
  | .inr .coin => c.mine = none | .inr (.root _) | .inr .hidden => c.star = none | .inr .si => c.image = none | .inr (.kem m) => c.kem m = none
  | .inr (.enc a j) => ¬ c.sent a j | _ => False
structure Sane : Prop where
  made : ∀ m, (c.made m).isSome → m < G.W.qRun ∧ c.pid.isSome
  seat : ∀ ms a, c.star = some ms → Honest a → (c.made (ms a)).map (·.1) = some a
  image : c.star = none → c.image = none
  mine : ∀ m, c.mine = some m → (c.made m).isSome
  kem : ∀ m V, c.kem m = some V → (c.made m).isSome
structure Tied (W W' : Tab (Below T)) : Prop where
  sane : Sane c
  link : ∀ z z', Link C' ld c z z' → HEq (W z) (W' z')
  left : ∀ z, Left C' ld c z → W z = none
  right : ∀ z, Right c z → W' z = none
variable {C' ld c}
theorem Link.type {z z' : Addr T} (l : Link C' ld c z z') : Below T z = Below T z' := by cases l <;> rfl
theorem Sane.inj (s : Sane c) {ms a b} (i : c.star = some ms) (ha : Honest a) (hb : Honest b) (e : ms a = ms b) : a = b :=
  Option.some.inj ((s.seat ms a i ha).symm.trans (e ▸ s.seat ms b i hb))
theorem Link.uniq (s : Sane c) {y y' z z' : Addr T} (l : Link C' ld c y y') (l' : Link C' ld c z z') : y = z ↔ y' = z' := by
  cases l with
  | plain _ p =>
    cases l' with
    | plain => rfl
    | coin m i => exact ⟨fun e => by subst e; exact (p i).elim, fun e => by subst e; exact p.elim⟩
    | root ms a i j => exact ⟨fun e => by subst e; exact (p ms a i j rfl).elim, fun e => by subst e; exact p.elim⟩
    | seed ms i j => exact ⟨fun e => by subst e; exact (p ms i j rfl rfl).elim, fun e => by subst e; exact p.elim⟩
    | si ms V i j => exact ⟨fun e => by subst e; exact (p ms i j rfl).elim, fun e => by subst e; exact p.elim⟩
    | kem => exact ⟨fun e => by subst e; exact p.elim, fun e => by subst e; exact p.elim⟩
  | coin m i =>
    cases l' with
    | plain _ p => exact ⟨fun e => by subst e; exact (p i).elim, fun e => by subst e; exact p.elim⟩
    | coin m' i' => simpa [i] using i'
    | _ => simp
  | root ms a i j =>
    cases l' with
    | plain _ p => exact ⟨fun e => by subst e; exact (p ms a i j rfl).elim, fun e => by subst e; exact p.elim⟩
    | root ms' a' i' j' =>
      obtain rfl : ms = ms' := by simpa [i] using i'
      simpa using ⟨s.inj i j j', congrArg ms⟩
    | _ => simp
  | seed ms i j =>
    cases l' with
    | plain _ p => exact ⟨fun e => by subst e; exact (p ms i j rfl rfl).elim, fun e => by subst e; exact p.elim⟩
    | seed ms' i' _ =>
      obtain rfl : ms = ms' := by simpa [i] using i'
      simp
    | _ => simp
  | si ms V i j k =>
    cases l' with
    | plain _ p => exact ⟨fun e => by subst e; exact (p ms i j rfl).elim, fun e => by subst e; exact p.elim⟩
    | si ms' V' i' _ k' =>
      obtain rfl : ms = ms' := by simpa [i] using i'
      simpa [k] using k'
    | _ => simp
  | kem m V i =>
    cases l' with
    | plain _ p => exact ⟨fun e => by subst e; exact p.elim, fun e => by subst e; exact p.elim⟩
    | kem m' V' i' =>
      refine ⟨fun e => by simp at e; simp [e.1], fun e => ?_⟩
      obtain rfl : m = m' := by simpa using e
      simpa [i] using i'
    | _ => simp
theorem ties {z z' : Addr T} {f : Below T z → Below T z'} (l : Link C' ld c z z') (hf : ∀ v, HEq v (f v)) (a : ¬ Left C' ld c z) (b : ¬ Right c z') :
    Ties (Tied C' ld c) (Tied C' ld c) z z' f := fun W W' r => by
  have o (v : Option (Below T z)) : HEq v (v.map f) := by
    cases v with
    | none => rw [Option.map_none, ← l.type]
    | some v => exact (show ∀ (A B : Type) (v : A) (w : B), A = B → HEq v w → HEq (some v) (some w) by
        rintro _ _ _ _ rfl h; rw [eq_of_heq h]) _ _ _ _ l.type (hf v)
  refine ⟨eq_of_heq ((o _).symm.trans (r.link _ _ l)), fun _ => r, fun _ v => ⟨r.sane, fun y y' k => ?_, fun y k => ?_, fun y k => ?_⟩⟩
  · by_cases e : y = z
    · obtain rfl := (k.uniq r.sane l).1 e
      subst e; rw [put_self, put_self]; exact o (some v)
    · rw [put_ne e, put_ne (mt (k.uniq r.sane l).2 e)]; exact r.link _ _ k
  · rw [put_ne fun e : y = z => a (e ▸ k)]; exact r.left y k
  · rw [put_ne fun e : y = z' => b (e ▸ k)]; exact r.right y k
theorem Tied.step {c' : Core G} {W W' : Tab (Below T)} (r : Tied C' ld c W W') (s : Sane c')
    (l : ∀ z z' : Addr T, Link C' ld c' z z' → Link C' ld c z z' ∨ Left C' ld c z ∧ Right c z') (a : ∀ z : Addr T, Left C' ld c' z → Left C' ld c z)
    (b : ∀ z : Addr T, Right c' z → Right c z) : Tied C' ld c' W W' :=
  ⟨s, fun z z' k => (l z z' k).elim (r.link z z') fun h => by rw [r.left z h.1, r.right z' h.2, ← k.type],
    fun z k => r.left z (a z k), fun z k => r.right z (b z k)⟩
theorem burns {c' : Core G} {z z' : Addr T} {f : Below T z → Below T z'} (a : Left C' ld c z) (b : Right c z')
    (s : ∀ W W' : Tab (Below T), Tied C' ld c W W' → Tied C' ld c' W W') (l : ∀ y y', Link C' ld c' y y' → y ≠ z ∧ y' ≠ z')
    (a' : Sane c' → ¬ Left C' ld c' z) (b' : ¬ Right c' z') : Ties (Tied C' ld c) (Tied C' ld c') z z' f := fun W W' r => by
  have r' := s W W' r
  refine ⟨by rw [r.left z a, r.right z' b]; rfl, fun _ => r', fun _ v => ⟨r'.sane, fun y y' k => ?_, fun y k => ?_, fun y k => ?_⟩⟩
  · rw [put_ne (l y y' k).1, put_ne (l y y' k).2]; exact r'.link _ _ k
  · rw [put_ne fun e : y = z => a' r'.sane (e ▸ k)]; exact r'.left y k
  · rw [put_ne fun e : y = z' => b' (e ▸ k)]; exact r'.right y k
theorem addr_cases {P : Addr T → Prop} (base : ∀ z, P (.inl z)) (deal : ∀ m x, P (.inr (.deal m x))) (draw : ∀ m V x, P (.inr (.draw m V x)))
    (rest : ∀ x, (∀ m y, x ≠ .deal m y) → (∀ m V y, x ≠ .draw m V y) → P (.inr x)) (z) : P z := by
  rcases z with z | x
  · exact base z
  · cases x <;> first | exact deal .. | exact draw .. | exact rest _ (by simp) (by simp)
structure Grows (c c' : Core G) : Prop where
  mine : ∀ m, c.mine = some m → c'.mine = some m
  star : ∀ ms, c.star = some ms → c'.star = some ms
theorem Grows.plain {c' : Core G} (g : Grows c c') (z : Addr T) : Plain C' ld c' z → Plain C' ld c z := by
  refine addr_cases (P := fun z => Plain C' ld c' z → Plain C' ld c z) (fun _ p => p) (fun m x p => ?_) (fun m V x p => ?_) (fun x a b p => ?_) z
  · cases x
    exacts [fun i => p (g.mine m i), fun ms a i => p ms a (g.star ms i), fun ms i => p ms (g.star ms i), fun ms i => p ms (g.star ms i)]
  · cases x
    case m => exact fun ms a b i => p ms a b (g.star ms i)
    all_goals exact p
  · cases x <;> first | exact p | exact (a _ _ rfl).elim | exact (b _ _ _ rfl).elim
end RimeCapped.Keygen.Hops.Couple.Two
