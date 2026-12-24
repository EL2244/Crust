import Cost.Statement.Charges
import Cost.Proof.Budgets
import Cost.Proof.Control.Size
/-! # The prices, read back from the run clauses -/
noncomputable section
namespace Cost.Budgets
open Classical Common Val Circuit Shape Cost.Ladder
open Data (code)

section
variable {I Q α β I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} [Data Q'] [∀ x, Data (R' x)] {E : Library} {ρ : ℕ}
theorem ends_then {P : β → ℕ → Prop} {q : α → Run β} : ∀ {p : Run α} {m},
    Ends R' E ρ P (p.bind q) m ↔ Ends R' E ρ (fun r k => Ends R' E ρ P (q r) k) p m
  | .ret _, _ => Iff.rfl
  | .draw _ _, _ => forall₂_congr fun _ _ => ends_then
  | .ask (.inl _) _, _ => and_congr_right fun _ => forall₄_congr fun _ _ _ _ => ends_then
  | .ask (.inr _) _, _ => forall₂_congr fun _ _ => ends_then
theorem wait_pays (short : ∀ x, ∃ r : R' x, (code r).size ≤ ρ) {f k v u n P} (h : Pays R' E ρ (.comp f (wait k)) v u n P) : 2 * k < n := by
  rw [Pays, run_after] at h
  obtain ⟨r, j, -, h, -⟩ := Ends.some E short _ (ends_then.1 h)
  have : 2 * k + 1 + r.2 + 1 + j ≤ n := h
  omega
theorem constant_pays (short : ∀ x, ∃ r : R' x, (code r).size ≤ ρ) {f f' m v u n P} (h : Pays R' E ρ (.ite (.num m) f f') v u n P) :
    m.size < n := by
  obtain ⟨r, j, -, h, -⟩ := Ends.some E short _ ((ends_then (p := if num m = num 0 then run E f' v else run E f v)).1 h)
  have : m.size + 1 + r.2 + 1 + j ≤ n := h
  omega
theorem run_zero {c t e v j} (z : run E c v = pure (num 0, j)) : run E (.ite c t e) v = (run E e v).bind fun r => .ret (r.1, j + r.2 + 1) := by
  rw [run, z]; exact congrArg (Prog.bind · _) (if_pos rfl)
theorem run_one {c t e v j m} (z : run E c v = pure (num (m + 1), j)) : run E (.ite c t e) v = (run E t v).bind fun r => .ret (r.1, j + r.2 + 1) := by
  rw [run, z]; exact congrArg (Prog.bind · _) (if_neg nofun)
theorem branch_pays (short : ∀ x, ∃ r : R' x, (code r).size ≤ ρ) {kind f f' f'' m v u n P j} (z : run E kind v = pure (num 0, j))
    (h : Pays R' E ρ (.ite kind f' (.ite (.num m) f f'')) v u n P) : m.size < n := by
  rw [Pays, run_zero z] at h
  obtain ⟨r, i, -, h, -⟩ := Ends.some E short _ ((ends_then (p := if num m = num 0 then run E f'' v else run E f v)).1 (ends_then.1 h))
  have : j + (m.size + 1 + r.2 + 1) + 1 + i ≤ n := h
  omega
theorem call_pays (short : ∀ x, ∃ r : R' x, (code r).size ≤ ρ) {t} (toll : ∀ v, t ≤ E.toll (.inl v)) {x v m} {P : Val × ℕ → ℕ → Prop}
    (h : Ends R' E ρ P (run E (.comp .ask x) v) m) : ∃ r k, m + t ≤ k ∧ P r k := by
  obtain ⟨a, j, le, ⟨y, e⟩, h⟩ := Ends.some E short _ ((ends_then (p := run E x v)).1 h)
  obtain ⟨r, hr⟩ := short y
  exact ⟨_, _, Nat.add_le_add le (toll a.1), h y e r hr⟩
theorem calling_pays (short : ∀ x, ∃ r : R' x, (code r).size ≤ ρ) {t} (toll : ∀ v, t ≤ E.toll (.inl v)) {kind x f' f'' m v u n P j}
    (z : run E kind v = pure (num 0, j)) (h : Pays R' E ρ (.ite kind f' (.ite (.num (m + 1)) (.comp .ask x) f'')) v u n P) : (m + 1).size + t < n := by
  rw [Pays, run_zero z, run_one (m := m) rfl] at h
  obtain ⟨r, i, le, h, -⟩ := call_pays short toll (ends_then.1 (ends_then.1 h))
  have : j + ((m + 1).size + 1 + r.2 + 1) + 1 + i ≤ n := h
  omega
theorem leaves_then {P : α → Prop} {P' : β → Prop} {q : α → Prog Q R β} (h : ∀ a, P a → Leaves P' (q a)) : ∀ {p : Prog Q R α}, Leaves P p → Leaves P' (p.bind q)
  | .ret a, u => h a u | .draw .., u => fun b => leaves_then h (u b) | .ask .., u => fun r => leaves_then h (u r)
theorem leaves_all : ∀ p : Prog Q R α, Leaves (fun _ => True) p
  | .ret _ => trivial | .draw _ k => fun b => leaves_all (k b) | .ask _ k => fun r => leaves_all (k r)
theorem branch_passes {kind f f' f'' m v w k j} (z : run E kind v = pure (num 0, j))
    (h : run E (.ite kind f' (.ite (.num m) f f'')) v = .ask (.inl w) fun r => .ret (r, k)) : m.size < k := by
  have a : Leaves (fun r => m.size < r.2) (run E (.ite (.num m) f f'') v) :=
    leaves_then (q := fun r : Val × ℕ => .ret (r.1, m.size + 1 + r.2 + 1)) (fun r _ => by show m.size < m.size + 1 + r.2 + 1; omega) (leaves_all (if num m = num 0 then run E f'' v else run E f v))
  have b : Leaves (fun r => m.size < r.2) (run E (.ite kind f' (.ite (.num m) f f'')) v) :=
    run_zero z ▸ leaves_then (fun r h => show m.size < j + r.2 + 1 by omega) a
  rw [h] at b
  exact b (num 0)
theorem lay_slow {L a g f k t x} (hx : x ∈ lay L a g (.comp f (wait k)) t) : 2 * k + 1 < x.pre := by
  obtain ⟨b, e, -⟩ := lay_wait L a g t k
  simp only [lay, e, Option.bind_eq_bind, Option.bind_some, Option.mem_def] at hx
  obtain ⟨y, -, hy⟩ := Option.bind_eq_some_iff.1 hx
  cases hy; show _ < 2 * k + 1 + y.pre + 1; omega
theorem wired_wait {L a g M φ t n s f k} (h : Wired L a g M φ t n s) (e : M.ans = .comp f (wait k)) : 2 * k < n .none := by
  obtain ⟨-, x, hx, le⟩ := h
  have := lay_slow (e ▸ hx); have := le .none; omega
theorem wired_branch {L a g M φ t n s kind f f' k p b} (h : Wired L a g M φ t n s) (e : M.ans = .ite kind f' (.comp f (wait k)))
    (zero : lay L a g kind (node t (φ.fill s)) = some ⟨known (num 0), p, b⟩) : 2 * k < n .none := by
  obtain ⟨-, x, hx, le⟩ := h
  simp only [e, lay.eq_7, zero, Option.bind_eq_bind, Option.bind_some, Option.mem_def] at hx
  obtain ⟨y, hy, hx⟩ := Option.bind_eq_some_iff.1 hx
  cases hx
  have := lay_slow hy; have : p + y.pre + 1 + _ ≤ _ := le .none; omega
/-- A need that reads no wire and still asks for the call. -/
abbrev touch : Need := .part 0 .none .none
theorem wired_calling {a g M φ t n s kind x f' k p b} (h : Wired hashLent a g M φ t n s) (e : M.ans = .ite kind f' (.comp (.comp .ask x) (wait k)))
    (zero : lay hashLent a g kind (node t (φ.fill s)) = some ⟨known (num 0), p, b⟩) : 2 * k + g < n touch := by
  obtain ⟨-, y, hy, le⟩ := h
  obtain ⟨w, ew, -⟩ := lay_wait hashLent a g (node t (φ.fill s)) k
  simp only [e, lay, zero, ew, called, Option.bind_eq_bind, Option.bind_some, Option.mem_def, Option.bind_eq_some_iff, laid, Option.some.injEq] at hy
  obtain ⟨_, ⟨_, ⟨z, -, _, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hy
  obtain rfl : u = bits 2049 := by
    simp only [hashLent] at hu
    split at hu
    exacts [(Option.some.inj hu).symm, nomatch hu]
  have := le touch
  have v : (bits 2049).value = none := rfl
  simp only [v] at this
  have key (r s s' i j : ℕ) (h : p + (2 * k + 1 + (z.pre + (0 + 1) + 1) + 1) + 1 + (r + g * (i + max 1 j) + s + s') ≤ n touch) : 2 * k + g < n touch := by
    have := Nat.le_mul_of_pos_right g (show 0 < i + max 1 j by omega)
    omega
  exact key _ _ _ _ _ this
variable [Data I] [Nonempty I] [Data Q] [∀ x, Nonempty (R x)] [∀ x, Data (R x)] [Data α] [Data I'] [Data α'] {M : Reduction} {o : Q → Bool}
theorem own_ok {b ok} : ∀ {p : Prog Q R α} {s n}, M.Own α' R' E o ρ b ok p s n → ok s
  | .ret _, _, _, h | .draw .., _, _, h | .ask .., _, _, h => h.1
theorem some_state (short : ∀ x, ∃ r : R' x, (code r).size ≤ ρ) {b A ι T ok} (h : M.Costs I' α' R' E o ρ b (I := I) (R := R) (α := α) A ι T ok) {i : I'}
    (hi : (code i).size ≤ ι) : ∃ s, ok s :=
  let ⟨_, _, _, _, _, h⟩ := Ends.some E short _ (h i hi); ⟨_, own_ok h⟩
/-- The three bounds from a cost whose states have a price for the query y and units for queries of H. -/
theorem tight_of (short : ∀ x, ∃ r : R' x, (code r).size ≤ ρ) {b b' A ι T ok} (h : M.Costs I' α' R' E o ρ b (I := I) (R := R) (α := α) A ι T ok) {i : I'}
    (hi : (code i).size ≤ ι) (y : Q) (hy : o y) {kind c u T'} (hT : T ≤ T')
    (H : ∀ s, ok s → (∃ τ, M.Quick R R' E o ρ b' τ s ∧ τ y ≤ c ∧ ∃ j, run E kind (pair (code y) s) = pure (num 0, j)) ∧ ∃ L a g φ t n, Wired L a g M φ t n s ∧ n .none ≤ u ∧
      ∃ p b, lay L a g kind (node t (φ.fill s)) = some ⟨known (num 0), p, b⟩) : Tight M kind T' c u := by
  obtain ⟨s, hs⟩ := some_state short h hi
  obtain ⟨⟨τ, q, le, j, z'⟩, L, a, g, φ, t, n, w, le', p, b, z⟩ := H s hs
  exact ⟨fun f k e => (wait_pays short (e ▸ h i hi)).trans_le hT, fun f f' f'' m e => (branch_pays short z' (e ▸ q y hy)).trans_le le,
    fun f f' k e => (wired_branch w e z).trans_le le'⟩
/-- With the price of a call beside them, for programs that read the table of H. -/
theorem calling_of (short : ∀ x, ∃ r : R' x, (code r).size ≤ ρ) {b b' A ι T ok} (h : M.Costs I' α' R' E o ρ b (I := I) (R := R) (α := α) A ι T ok) {i : I'}
    (hi : (code i).size ≤ ι) (y : Q) (hy : o y) {kind c c' u t g} (toll : ∀ v, t ≤ E.toll (.inl v)) (hc : c ≤ c' + t)
    (H : ∀ s, ok s → (∃ τ, M.Quick R R' E o ρ b' τ s ∧ τ y ≤ c ∧ ∃ j, run E kind (pair (code y) s) = pure (num 0, j)) ∧ ∃ φ t, ∃ e : ℕ,
      Wired hashLent 0 g M φ t (fun d => lookUnits 0 g 0 (d.cut 2050) + e) s ∧ 256 + e ≤ u ∧
      ∃ p b, lay hashLent 0 g kind (node t (φ.fill s)) = some ⟨known (num 0), p, b⟩) : Tight M kind T c (g + u) ∧ Calling M kind c' u := by
  have look : lookUnits 0 g 0 0 = g + 256 := by simp [lookUnits, perms]
  refine ⟨tight_of (b' := b') short h hi y hy le_rfl fun s hs => ?_, ?_⟩
  · obtain ⟨q, φ, t, e, w, le, z⟩ := H s hs
    exact ⟨q, _, _, _, _, _, _, w, by show lookUnits 0 g 0 0 + e ≤ _; omega, z⟩
  · obtain ⟨s, hs⟩ := some_state short h hi
    obtain ⟨⟨τ, q, le, j, z'⟩, φ, t, e, w, le', p, b, z⟩ := H s hs
    refine ⟨fun x f' f'' m e => ?_, fun x f' k e' => ?_⟩
    · have := calling_pays short toll z' (e ▸ q y hy); omega
    · have : 2 * k + g < lookUnits 0 g 0 0 + e := wired_calling w e' z
      omega
/-- The same from a cost whose states pass a query of H on in at most c steps. -/
theorem tight_of_passed (short : ∀ x, ∃ r : R' x, (code r).size ≤ ρ) {b A ι T ok} (h : M.Costs I' α' R' E o ρ b (I := I) (R := R) (α := α) A ι T ok) {i : I'}
    (hi : (code i).size ≤ ι) {kind c u T'} (hT : T ≤ T')
    (H : ∀ s, ok s → (∃ v w k, k ≤ c ∧ (run E M.ans v = .ask (.inl w) fun r => .ret (r, k)) ∧ ∃ j, run E kind v = pure (num 0, j)) ∧
      ∃ L a g φ t n, Wired L a g M φ t n s ∧ n .none ≤ u ∧ ∃ p b, lay L a g kind (node t (φ.fill s)) = some ⟨known (num 0), p, b⟩) : Tight M kind T' c u := by
  obtain ⟨s, hs⟩ := some_state short h hi
  obtain ⟨⟨v, w', k, le, q, j, z'⟩, L, a, g, φ, t, n, w, le', p, b, z⟩ := H s hs
  exact ⟨fun f k e => (wait_pays short (e ▸ h i hi)).trans_le hT, fun f f' f'' m e => (branch_passes z' (e ▸ q)).trans_le le,
    fun f f' k e => (wired_branch w e z).trans_le le'⟩
theorem wired_still {L a g M φ t n s f k} (h : Wired L a g M φ t n s) (e : M.ans = .comp f (wait k)) (le : n .none ≤ 3) : k = 0 := by
  obtain ⟨-, x, hx, le'⟩ := h
  have := lay_slow (e ▸ hx); have := le' .none; omega
/-- The bounds from a cost whose states give three units to a query. -/
theorem bare_of (short : ∀ x, ∃ r : R' x, (code r).size ≤ ρ) {b b' A ι T ok} (h : M.Costs I' α' R' E o ρ b (I := I) (R := R) (α := α) A ι T ok) {i : I'}
    (hi : (code i).size ≤ ι) (y : Q) (hy : o y) {c}
    (H : ∀ s, ok s → (∃ τ, M.Quick R R' E o ρ b' τ s ∧ τ y ≤ c) ∧ ∃ L a g φ t n, Wired L a g M φ t n s ∧ n .none ≤ 3) : Bare M T c := by
  obtain ⟨s, hs⟩ := some_state short h hi
  obtain ⟨⟨τ, q, le⟩, L, a, g, φ, t, n, w, le'⟩ := H s hs
  exact ⟨fun f k e => wait_pays short (e ▸ h i hi), fun f f' m e => (constant_pays short (e ▸ q y hy)).trans_le le, fun f k e => wired_still w e le'⟩
end
/-- Shapes for every call, at no fee. -/
def free : Lent := ⟨fun _ _ => some (bits 1), fun _ _ _ _ => 0, fun _ _ _ _ => 0⟩
theorem fits (O : Oracles) : ∀ x, ∃ r : O.R x, (code r).size ≤ O.ρ
  | .inl _ => ⟨(0 : Out), (out_size 0).le.trans O.hash_fits⟩ | .inr z => ⟨(O.some z).some, O.fits z _⟩
theorem toll_short (O : Oracles) {n : ℕ} (h : n < 1088) : O.toll n = O.toll 0 := by simp [Oracles.toll, Nat.div_eq_of_lt h]
theorem nil_size : (code ([] : Bytes)).size = 2 := bytes_size []
theorem tolls : Tolls := fun _ _ _ => ⟨rfl, rfl, fun _ _ _ => rfl⟩
theorem zero_code : code (0 : Out) = num (256 ^ 256) := congrArg num (by decide +kernel)
theorem zero_size : (256 ^ 256 : ℕ).size = 2049 := by decide +kernel
/-- The classical price of a routine that gives the answer 0 in n steps. -/
theorem quick_zero (O : Oracles) {Q : Type} {R : Q → Type} [Data Q] [∀ x, Data (R x)] {o : Q → Bool} (y₀ : Q) (h₀ : o y₀) (s₀ : (code y₀).size = 4)
    (all : ∀ y, o y → 4 ≤ (code y).size ∧ Codes (R y) (num (256 ^ 256))) {c n} (e : ∀ v, run O.library c v = .ret (num (256 ^ 256), n)) (s : Val) :
    (answering c).Quick R O.R O.library o O.ρ O.ρ (fun y => O.toll (code y).size + 2 * (code y).size + 2) s ↔ n ≤ O.toll 0 + 6 := by
  refine ⟨fun h => ?_, fun h y hy => ?_⟩
  · have a := h y₀ h₀
    rw [Pays, answering, e] at a
    have a : n + (code y₀).size ≤ O.toll (code y₀).size + 2 * (code y₀).size + 2 := a.1
    rw [s₀, toll_short _ (by decide)] at a
    omega
  · rw [Pays, answering, e]
    have : O.toll 0 ≤ O.toll (code y).size := Nat.mul_le_mul_left _ (by omega)
    have := (all y hy).1; have := O.hash_fits; have := zero_size
    exact ⟨show n + (code y).size ≤ O.toll (code y).size + 2 * (code y).size + 2 by omega, (all y hy).2, show (256 ^ 256 : ℕ).size + 1 ≤ O.ρ by omega⟩
theorem three_waits (g k : ℕ) (s : Val) : (∀ (L : Lent) a t, ∀ x ∈ called L g none t,
    Wired L a g (answering (.comp (.num (256 ^ 256)) (wait k))) (known (num 0)) t (fun d => (x.back d).1 + 3) s) ↔ k = 0 :=
  ⟨fun h => wired_still (h free 0 (known (num 0)) _ rfl) rfl le_rfl, by
    rintro rfl L a t x _; exact ⟨rfl, _, rfl, fun d => show 3 + 0 ≤ (x.back d).1 + 3 by omega⟩⟩
theorem three_tests (g m : ℕ) (s : Val) (L : Lent) (a : ℕ) (t : Shape) (x : Laid) (_ : x ∈ called L g none t) :
    Wired L a g (answering (.ite (.num (m + 1)) (.num (256 ^ 256)) .id)) (known (num 0)) t (fun d => (x.back d).1 + 3) s :=
  ⟨rfl, _, rfl, fun d => show 3 + 0 ≤ (x.back d).1 + 3 by omega⟩
theorem run_tests (E : Library) (m a : ℕ) (v : Val) : run E (.ite (.num (m + 1)) (.num a) .id) v = .ret (num a, (m + 1).size + 1 + (a.size + 1) + 1) := run_one rfl
theorem forwarding : Forwarding := fun k m s => by
  have z := zero_size
  have long (y : Bytes) : 4 ≤ 1 + (code y).size + 1 := by rw [bytes_size]; omega
  have four : 1 + (code ([] : Bytes)).size + 1 = 4 := by rw [nil_size]
  refine ⟨fun g => ?_, fun O => ?_⟩
  · have q {c n} := quick_zero (only g) (R := (only g).R) (o := fun _ => true) (.inl []) rfl four
      (fun | .inl y, _ => ⟨long y, (0 : Out), zero_code⟩ | .inr y, _ => y.elim) (c := c) (n := n)
    have t : (only g).toll 0 = g * 2 := by simp [Oracles.toll, only]
    exact ⟨(and_congr (q (run_last _ _ _) s) (three_waits g k s)).trans (by omega),
      (and_iff_left (three_tests g m s)).trans ((q (run_tests _ _ _) s).trans (by omega))⟩
  · have q {c n} := quick_zero O (R := Leak.Reply) (o := Sum.isLeft) (.inl []) rfl four
      (fun | .inl y, _ => ⟨long y, (0 : Out), zero_code⟩ | .inr _, h => nomatch h) (c := c) (n := n)
    exact ⟨(and_congr (q (run_last _ _ _) s) (three_waits O.g k s)).trans (by omega),
      (and_iff_left (three_tests O.g m s)).trans ((q (run_tests _ _ _) s).trans (by omega))⟩
theorem clauses : Clauses := fun O α' _ _ M T i hi => by
  have toll (v) : O.toll 0 ≤ O.library.toll (.inl v) := Nat.mul_le_mul_left _ (by omega)
  have c : O.toll 0 + 2 ^ 15 + 30 ≤ 2 ^ 15 + 30 + O.toll 0 := by omega
  have programmed (B : Instance → Prog O.Call O.Reply (Bytes × Sig)) (n) (h : O.RunsProgrammed Instance α' M B n T) :
      Tight M inner T (O.toll 0 + 2 ^ 15 + 30) (O.g + 256) ∧ Calling M inner (2 ^ 15 + 30) 256 :=
    calling_of (fits O) h.1 hi (.inl (.inl [])) rfl toll c fun s h =>
      ⟨⟨_, h.1, by show O.toll 6 + 5 * 6 + 2 ^ 15 ≤ _; rw [toll_short O (by decide)]; omega, _, rfl⟩, _, _, 0, h.2.1 0 0, le_rfl, _, _, rfl⟩
  refine ⟨fun B h => ?_, programmed, fun A n q d h H => programmed _ n H.1, fun F _ A B q h => ?_, fun S _ A h => ?_, fun D h => ?_,
    fun H g ζ B f k h e => wait_pays (R' := Gyre.Nothing) nofun (e ▸ h i hi)⟩
  · exact bare_of (fits O) h.1 hi (.inl []) rfl fun s h => ⟨⟨_, h.1, by show O.toll 4 + 2 * 4 + 2 ≤ _; rw [toll_short O (by decide)]⟩,
      free, 0, _, _, bits 1, _, h.2 free 0 _ _ rfl, le_rfl⟩
  · exact calling_of (fits O) h.1 hi (.inl []) rfl toll c fun s h =>
      ⟨⟨_, h.1, by show O.toll 4 + 5 * 4 + 2 ^ 15 ≤ _; rw [toll_short O (by decide)]; omega, _, rfl⟩, _, _, 0, h.2.1 0 0, le_rfl, _, _, rfl⟩
  · exact calling_of (fits O) h.1 hi (.hash []) rfl toll c fun s h =>
      ⟨⟨_, h.1, by show O.toll 4 + 5 * 4 + 2 ^ 15 ≤ _; rw [toll_short O (by decide)]; omega, _, rfl⟩, _, _, 0, h.2.1 0 0, le_rfl, _, _, rfl⟩
  · exact bare_of (fits O) h.1 hi (.inl []) rfl fun s h => ⟨⟨_, h.1, by show O.toll 4 + 2 * 4 + 2 ≤ _; rw [toll_short O (by decide)]⟩,
      free, 0, _, _, bits 1, _, h.2 free 0 _ _ rfl, le_rfl⟩
theorem form_pays {s s' n} {C : Finset Val} (h : form.Writes keyBits s s' (n * cellBits)) (d : Differ C s.fst s'.fst) : C.card < 16 * n := by
  obtain ⟨m, lt, p, -⟩ := h
  have w : slot.whole = 2059 := by decide
  have := table_pays p d
  have c : cellBits = 32768 := rfl
  rw [w] at this; rw [c] at lt; omega
theorem stays_form {Q : Type} [Data Q] {O : Oracles} {M s n n' X} {C : Finset Val} (h : Stays O.R O.library O.ρ (n * cellBits) (fun _ : Q => n' * cellBits) M form X s) :
    (Differ C (num 0) s.fst → C.card < 16 * n) ∧ ∀ x ∈ X, ∀ r m, run O.library M.host (pair (code x) s) = pure (r, m) →
      Differ C s.fst r.snd.fst → C.card < 16 * n' :=
  ⟨form_pays h.1, fun x hx r m e => by have := h.2 x hx; rw [e] at this; exact form_pays this⟩
theorem tables : Tables := fun O M s C => by
  refine ⟨fun n h => ⟨fun f k e => wired_wait (h.2.2.1 free 0 (bits 1) _ rfl) e, fun w x hx => ?_, ?_⟩, fun F _ n m h => ?_, fun S _ h => ?_⟩
  · obtain ⟨-, c, -, H⟩ := h.2.2.2.1 0
    have sz : (code x).nat.size = 8 * x.length + 1 := Nat.succ.inj (bytes_size x)
    obtain ⟨u, hu, r, e, e'⟩ := ((H 0).2 1081 (by simp)).2 w x (by omega) (by omega)
    cases hu
    obtain ⟨z, hz⟩ : ∃ z, (code x).nat = z + 1 := Nat.exists_eq_succ_of_ne_zero fun e => by rw [e] at sz; simp at sz
    have cx : code (.inl x : O.Q) = pair (num 0) (num (z + 1)) := congrArg (fun n => pair (num 0) (num n)) hz
    rw [hz, Nat.mul_zero, pow_zero, Nat.div_one] at e'
    have v : value O.library (resume 0 (z + 1) (w ·)) (tableChain .fst).fin (pair (pair (num 0) (num (z + 1))) (pair (num 0) s)) =
        some (w (pair (num 0) (num ((z + 1) % 2 ^ (1088 * 0) + 2 ^ (1088 * 0) * (z + 1))))) := by
      simp [Ladder.value, tableChain, run, Op.run, answered, resume, Val.fst, Val.snd, pure, bind, Prog.bind, call, Functor.map]
    rw [Option.mem_def, v] at e'
    rw [cx, e, ← e']; simp [Nat.mod_one]
  · have := stays_form (C := C) (n' := 1) (by simpa only [one_mul] using h.2.2.2.2)
    exact ⟨this.1, fun y => this.2 (.inr y) rfl⟩
  · have := stays_form (C := C) h.2.2.2
    exact ⟨this.1, fun y => this.2 (.inr y) rfl⟩
  · have := stays_form (C := C) (n' := 1) (by simpa only [one_mul] using h.2.2.2)
    exact ⟨this.1, fun k => this.2 (.answer k) Bool.false_ne_true⟩
theorem endPaid : EndPaid := fun L a g E M φ step q n n' s => by
  refine ⟨fun f j ⟨_, c, _, H⟩ m => ?_, fun e ⟨_, c, _, H⟩ m => ?_⟩
  · obtain ⟨z, hz, le⟩ := ((H m).2 1 (by simp)).1
    have := lay_slow hz; have := le .none; omega
  · obtain ⟨z, hz, le⟩ := ((H m).2 1 (by simp)).1
    simp only [lay, called, Lent.resumed, e, laid, Option.bind_eq_bind, Option.bind_some, Option.mem_def, Option.some.injEq] at hz
    subst hz
    have := le .all
    have v : (bits 2049).value = none := rfl
    simp only [v] at this
    have key (p w f x y r N : ℕ) (h : p + 1 + (w + (f + 1600) + g * (x + max 1 y) + r) ≤ N) : g + 1600 < N := by
      have := Nat.le_mul_of_pos_right g (show 0 < x + max 1 y by omega)
      omega
    exact key _ _ _ _ _ _ _ this
theorem capping : Capping := fun z y q w => by
  refine ⟨fun O m => ⟨?_, ?_⟩, fun F _ x => ?_, fun x => ?_⟩
  · have : (code (.inr m : O.Call)).size = 8 * m.length + 5 := by show 2 + (code m).size + 1 = _; rw [bytes_size]; omega
    simp [Oracles.Short, Law.Calls, Law.Spends, this]
  · simp [Oracles.Brief, Law.Spends]
  · have : (code (.inr x : Bytes ⊕ F.Call)).size = (code x).size + 3 := by show 2 + (code x).size + 1 = _; omega
    simp [Capped, Law.Calls, Law.Spends, this]
  · simp [Gyre.Short, Law.Calls, Law.Spends, bytes_size]
end Cost.Budgets
