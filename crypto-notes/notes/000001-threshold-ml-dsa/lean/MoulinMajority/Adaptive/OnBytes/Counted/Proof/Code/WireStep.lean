-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.WireStep`.
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.ByteRep
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.WireCredit
import MoulinMajority.Counted.Proof.Programs.WireStep
namespace MoulinMajority.Adaptive.OnBytes.Code
export MoulinMajority.Counted.Programs (evTag mapCode steps steps_bind steps_ite steps_map steps_mapM)
namespace St
export MoulinMajority.Counted.Programs.St (mapPaid)
end St
namespace Wire
export MoulinMajority.Counted.Programs.Wire (many_mem)
end Wire
end MoulinMajority.Adaptive.OnBytes.Code
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.OnBytes.Code.Wire
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
variable {G : Setup} {E : Library} {δ : ENNReal} {φ : Dues G} {X Y Z : Type} {v : Val} {c c' c'' d : Code} {a b k m m' m'' n n' n'' s β π : ℕ}
  {S S₁ S' : Cost.Rep (Wires G)} {r : Cost.Rep X} {r' : Cost.Rep Y}

abbrev Wt (E : Library) (δ : ENNReal) (β : ℕ) (φ : Dues G) (v : Val) (S : Cost.Rep (Wires G)) (p : W G X) (r : Cost.Rep X) (S' : Cost.Rep (Wires G))
    (c : Code) (n : ℕ) : Prop := St E δ (vaultPort β φ φ.b) φ.pot any v S (steps p) r S' c n
theorem wMono {p : W G X} {r₁ : Cost.Rep X} (h : Wt E δ β φ v S p r S₁ c n) (hr : ∀ a w, r a w → r₁ a w) (hS : ∀ s t, S₁ s t → S' s t) :
    Wt E δ β φ v S p r₁ S' c n := h.mono (fun _ _ => id) hr hS le_rfl
theorem wLe {p : W G X} (h : Wt E δ β φ v S p r S' c n) (e : n ≤ n') : Wt E δ β φ v S p r S' c n' :=
  h.mono (fun _ _ => id) (fun _ _ => id) (fun _ _ => id) e
theorem wPure {x : X} [e : Cost.Sub S S'] (h : Ev E v x r c n) :
    Wt E δ β φ v S (pure x) r S' (tagged 1 c) (n + 7) := wMono (St.pure (h := h)) (fun _ _ => id) e.out
theorem wFail [e : Cost.Sub S S'] : Wt E δ β φ v S (failure : W G X) r S' (tagged 0 (.num 0)) 8 :=
  (St.throw (r₀ := sized 1) (e := ())).mono (fun _ _ => id) (fun _ _ h => h.elim) e.out le_rfl
theorem wBind (S₁ : Cost.Rep (Wires G)) [e : Cost.Sub S₁ S'] {p : W G X} {q : X → W G Y} (h : Wt E δ β φ v S p r S₁ c n) (h' : ∀ z : Held r, Wt E δ β φ (pair v z.w) S₁ (q z.a) r' S' c' n') :
    Wt E δ β φ v S (p >>= q) r' S' (andThen c c') (n + n' + 23) := by
  unfold Wt; rw [steps_bind]; exact St.bind' h h' e.out
theorem wNext [e : Cost.Sub S S'] {p : W G X} {q : X → W G Y} (h : Wt E δ β φ v S p r S c n)
    (h' : ∀ z : Held r, Wt E δ β φ (pair v z.w) S (q z.a) r' S' c' n') : Wt E δ β φ v S (p >>= q) r' S' (andThen c c') (n + n' + 23) :=
  wBind S h h'
theorem wMap {p : W G X} {g : X → Y} (h : Wt E δ β φ v S p r S' c n) (h' : ∀ z : Held r, Ev E (pair v z.w) (g z.a) r' c' n') :
    Wt E δ β φ v S (g <$> p) r' S' (andThen c (tagged 1 c')) (n + (n' + 7) + 23) := by
  unfold Wt; rw [steps_map]; exact St.map (g := fun _ => r') (h := h) (h' := h')
def pin (S : Cost.Rep (Wires G)) (s : Wires G) : Cost.Rep (Wires G) := fun x t => S x t ∧ x = s
instance {x : Wires G} [h : Cost.Sub S S'] : Cost.Sub (pin S x) S' := ⟨fun _ _ u => h.out _ _ u.1⟩
theorem wGet {q : Wires G → W G Y} (h : ∀ z : Held S, Wt E δ β φ (pair v z.w) (pin S z.a) (q z.a) r' S' c n) :
    Wt E δ β φ v S (MonadState.get >>= q) r' S' (.comp c (.pair .id .snd)) (n + 4) := ⟨fun s t hS =>
  ((h ⟨s, t, hS⟩).out s t ⟨hS, rfl⟩).right _ fun a y g ⟨h1, h2, h3⟩ => ⟨h1, h2, by simp only at *; omega⟩⟩
/-- A change of the state pays k steps for the rise of the credit. -/
theorem wModify {f : Wires G → Wires G} (k : ℕ) (u : ∀ s t, S s t → φ.pot (f s) ≤ φ.pot s + k) (h : ∀ z : Held S, Ev E (pair v z.w) (f z.a) S' c n) :
    Wt E δ β φ v S (modify f) any S' (.pair (.pair (.num 1) .id) c) (n + 5 + k) := ⟨fun s t hS => by
  obtain ⟨w, m, h1, h2, h3⟩ := (h ⟨s, t, hS⟩).out
  simp only [run]
  change Sim _ _ _ _ (Prog.bind (run E c (pair v t)) _)
  rw [h1]
  exact .ret ⟨⟨rfl, trivial⟩, h2, by have := u s t hS; simp only [Nat.size_one]; omega⟩⟩
theorem wSet {x : Wires G} (k : ℕ) (u : ∀ s t, S s t → φ.pot x ≤ φ.pot s + k) (h : Ev E v x S' c n) :
    Wt E δ β φ v S (set x) any S' (.pair (.pair (.num 1) .id) (.comp c .fst)) (n + 2 + 5 + k) :=
  wModify (f := fun _ => x) k u fun _ => h.inRound.le (by omega)
theorem wIte {P : Prop} {i : Decidable P} {p p' : W G X} (h : Ev E v P (sized b) c n) (h' : P → Wt E δ β φ v S p r S' c' n')
    (h'' : ¬ P → Wt E δ β φ v S p' r S' c'' n'') : Wt E δ β φ v S (@ite _ P i p p') r S' (.ite (.comp c .fst) c' c'') (n + 2 + max n' n'' + 1) := by
  unfold Wt; rw [steps_ite]
  exact St.dite (m := fun _ => steps p) (m' := fun _ => steps p') (f := fun _ => r) (f' := fun _ => r) (g := fun _ => S') (g' := fun _ => S')
    (h := h) (h' := fun e => h' e.down) (h'' := fun e => h'' e.down)
theorem wNeed [e : Cost.Sub S S'] {P : Prop} {q : Unit → W G X} (h : Ev E v P (sized b) c n) (h' : P → Wt E δ β φ v S (q ()) r S' c' n') :
    Wt E δ β φ v S (need' P >>= q) r S' (.ite (.comp c .fst) c' (tagged 0 (.num 0))) (n + 2 + max n' 8 + 1) := by
  have : (need' P >>= q) = if P then q () else failure := by unfold need'; split_ifs <;> rfl
  rw [this]; exact wIte h h' fun _ => wFail
theorem wOption {o : Option Y} (f : Option Y → W G X) (h : Ev E v o (maybe r') c n) (h' : o = none → Wt E δ β φ v S (f none) r S' c' n')
    (h'' : ∀ z : Held r', o = some z.a → Wt E δ β φ (pair v z.w) S (f (some z.a)) r S' c'' n'') :
    Wt E δ β φ v S (f o) r S' (orElse' c c'' c') (n + max n' n'' + 19) := by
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
theorem wOnce {x : Y} (q : Y → W G X) (h : Ev E v x r' c n) (h' : ∀ z : Held r', z.a = x → Wt E δ β φ (pair v z.w) S (q z.a) r S' c' n') :
    Wt E δ β φ v S (q x) r S' (.comp c' (gain c)) (n + n' + 7) :=
  St.once (r := fun y w => r' y w ∧ y = x) (fun y => steps (q y)) (h.as fun _ u => ⟨u, rfl⟩) fun z => h' ⟨z.a, z.w, z.ok.1⟩ z.ok.2
theorem wPaid {f : X → W G Y} {l : List X} (u : X → ℕ) (h : Ev E v l (many r k) c n)
    (h' : ∀ z : Held r, z.a ∈ l → Wt E δ β φ (pair v z.w) S (f z.a) r' S c' (n' + u z.a)) :
    Wt E δ β φ v S (l.mapM f) (many r' k) S (mapCode c c') (n + k * (n' + 2 * k.size + 133) + 86 + (l.map u).sum) := by
  unfold Wt; rw [steps_mapM]
  exact St.mapPaid (r := fun x w => r x w ∧ x ∈ l) u (h.as fun _ => many_mem) fun z => h' ⟨z.a, z.w, z.ok.1⟩ z.ok.2
theorem wAll {f : X → W G Y} {l : List X} (h : Ev E v l (many r k) c n)
    (h' : ∀ z : Held r, z.a ∈ l → Wt E δ β φ (pair v z.w) S (f z.a) r' S c' n') :
    Wt E δ β φ v S (l.mapM f) (many r' k) S (mapCode c c') (n + k * (n' + 2 * k.size + 133) + 86) := by
  simpa using wPaid (fun _ => 0) h h'
theorem wPick {p : W G X} {tag : Code} {cs : List Code} (h : run E tag v = pure (num k, m)) (hc : cs[k]? = some c)
    (H : Wt E δ β φ v S p r S' c n) : Wt E δ β φ v S p r S' (Cost.pick (.comp tag .fst) cs 0) (n + (k + 1) * (m + 3 * k.size + 8)) :=
  St.pick h hc H
theorem wFrom {p : W G X} {y : Y} (h : Ev E v y r' c n) (h' : ∀ w, r' y w → Wt E δ β φ w S p r S' c' n') :
    Wt E δ β φ v S p r S' (.comp c' (.pair (.comp c .fst) .snd)) (n + n' + 5) := St.call h h'

theorem wDown {x : Vault G} {y : Y} (h : Ev E v y r' c n)
    (H : ∀ w, r' y w → vaultCall β x w ∧ (w.fst = num 0 ↔ Linking.Vault.isOra x) ∧ w.size ≤ s) :
    Wt E δ β φ v S (down x) (vaultReply φ.b x) S (tagged 1 (.comp .ask c)) (n + s + (vaultPort β φ φ.b).fee x + 1 + 7) :=
  St.lift (p := call x) (h := Ex.call (r := fun _ => r' y) (h := h.as fun _ => id)
    (a := ⟨fun w u => ⟨⟨w, rfl, (H w u).1, (H w u).2.1⟩, (H w u).2.2, le_rfl⟩⟩))
theorem wSec {x : SecretCall G} {e : x.kept = false} {y : Y} (t f : ℕ) (ht : t = if Linking.Sec.isOra x then 0 else 8) (hf : secFee φ x = f) (h : Ev E v y r' c n)
    (H : ∀ w, r' y w → secCall β x w ∧ w.size ≤ s) :
    Wt E δ β φ v S (down (.sec x e)) (secReply φ.b x) S (tagged 1 (.comp .ask (.pair (.num t) (.pair (.num 1) c)))) (n + s + f + 32) := by
  have ht' : t.size ≤ 4 := by rw [ht]; split_ifs <;> decide
  refine wLe (wDown (s := s + 10) ((evTag t).two ((evTag 1).two h)) ?_) (by simp only [Nat.size_one, vaultPort, port, hf]; omega)
  rintro _ ⟨_, _, rfl, rfl, _, w, rfl, rfl, u⟩
  refine ⟨⟨congrArg num ht, rfl, (H w u).1⟩, ?_, by have := (H w u).2; simp only [Val.size, Nat.size_one]; omega⟩
  subst ht; cases x <;> simp [Val.fst, Linking.Sec.isOra, Linking.Vault.isOra]
end MoulinMajority.Adaptive.OnBytes.Code.Wire
