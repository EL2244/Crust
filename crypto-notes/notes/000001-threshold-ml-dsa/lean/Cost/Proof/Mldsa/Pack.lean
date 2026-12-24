import Cost.Proof.BytesFn
import Cost.Proof.ShapeFold
import Cost.Proof.ShapeVec
import Cost.Proof.ShapeDep
import Cost.Proof.IntRing
/-! # Packed fields, and the two encodings that reach the hash -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 36000
namespace Cost.Mldsa
open Classical Common Val Finset Function
open Data (code)
variable {α β σ τ : Type} {E : Library} {v w : Val} {c c' : Code} {a b k m m' n N : ℕ} {y : Bytes}

/-! ## Structures, held as the tuples of their fields -/
def via (e : σ → τ) (ρ : Rep τ) : Rep σ := fun s => ρ (e s)
instance {e : σ → τ} {ρ : Rep τ} : InParts (via e ρ) := ⟨⟩
instance {e : σ → τ} {ρ ρ' : Rep τ} [h : Sub ρ ρ'] : Sub (via e ρ) (via e ρ') := ⟨fun _ _ => h.out _ _⟩
instance {e : σ → τ} {ρ ρ' ρ'' : Rep τ} [h : Join ρ ρ' ρ''] : Join (via e ρ) (via e ρ') (via e ρ'') :=
  ⟨fun _ _ => h.left _ _, fun _ _ => h.right _ _⟩

def pkParts (x : PK) := (x.rho, x.A, x.t1)
section
variable {x : PK}
instance {ρ} [h : Ev E v x (via pkParts ρ) c m] : Ev E v (pkParts x) ρ c m := h.as fun _ => id
instance {ρ x₁ x₂ x₃} [h : Ev E v (x₁, x₂, x₃) ρ c m] : Ev E v (⟨x₁, x₂, x₃⟩ : PK) (via pkParts ρ) c m := h.as fun _ => id
instance {r} [h : Ev E v (pkParts x).1 r c m] : Ev E v x.rho r c m := h
instance {r} [h : Ev E v (pkParts x).2.1 r c m] : Ev E v x.A r c m := h
instance {r} [h : Ev E v (pkParts x).2.2 r c m] : Ev E v x.t1 r c m := h
end
def sigParts (s : Sig) := (s.ct, s.z, s.h)
section
variable {s : Sig}
instance {ρ} [h : Ev E v s (via sigParts ρ) c m] : Ev E v (sigParts s) ρ c m := h.as fun _ => id
instance {ρ x₁ x₂ x₃} [h : Ev E v (x₁, x₂, x₃) ρ c m] : Ev E v (⟨x₁, x₂, x₃⟩ : Sig) (via sigParts ρ) c m := h.as fun _ => id
instance {r} [h : Ev E v (sigParts s).1 r c m] : Ev E v s.ct r c m := h
instance {r} [h : Ev E v (sigParts s).2.1 r c m] : Ev E v s.z r c m := h
instance {r} [h : Ev E v (sigParts s).2.2 r c m] : Ev E v s.h r c m := h
end
abbrev bytes32 : Rep (Fin 32 → Fin 256) := sized 258
abbrev out256 : Rep Out := sized 2050
abbrev w1vec : Rep (Vec 6 (ZMod 16)) := table (sized (wd 16))
abbrev t1vec : Rep (Vec 6 (Fin 1024)) := table (sized (wd 1024))
abbrev ball : Rep (Fin 256 → ℤ) := table (sized 5)
abbrev pkey : Rep PK := via pkParts (both bytes32 (both mat t1vec))
/-- A signature whose first part has at most b bits. -/
abbrev sigOf (b : ℕ) : Rep Sig := via sigParts (both (sized b) (both (vec 5) (table (sized 2))))
/-- The use of a definition that was certified apart, on the value that c gives. -/
theorem _root_.Cost.Ev.use {x : α} {e : β} {r r₀ : Rep α} {r' : Rep β} (h : Ev E v x r c m) (s : Sub r r₀)
    (g : ∀ w, r₀ x w → Ev E w e r' c' n) : Ev E v e r' (.comp c' c) (m + n + 1) := h.comp fun w p => g w (s.out _ _ p)

/-! ## Numbers as bytes -/
/-- The n low bytes of k. -/
def le (n k : ℕ) : Bytes := List.ofFn fun i : Fin n => Fin.ofNat 256 (k / 256 ^ i.val)
theorem body_le : ∀ n k : ℕ, body (le n k) = k % 2 ^ (8 * n)
  | 0, k => by simp [le, body, Nat.mod_one]
  | n + 1, k => by
    have : le (n + 1) k = Fin.ofNat 256 k :: le n (k / 256) := by
      simp [le, List.ofFn_succ, pow_succ', Nat.div_div_eq_div_mul]
    rw [this, body_cons, body_le n, show 8 * (n + 1) = 8 + 8 * n by ring, pow_add, Nat.mod_mul]; rfl
theorem length_le (n k : ℕ) : (le n k).length = n := by simp [le]
/-! ## Division and remainder by a power of two are shifts -/
instance (priority := 1100) {x : ℕ} [h : Ev E v x (sized a) c m] [h' : Ev E v k (sized b) c' m'] :
    Ev E v (x / 2 ^ k) (sized a) (ap .shr c c') (m + m' + 1 + (a + b) + 1) := h.shr h'
instance (priority := 1100) {x : ℕ} [h : Ev E v x (sized a) c m] [h' : Ev E v k (sized b) c' m'] :
    Ev E v (x % 2 ^ k) (sized a) (ap .low c c') (m + m' + 1 + (a + b) + 1) := h.low h'
instance (priority := 1200) {x : ℕ} [Fixed k] [h : Ev E v x (sized a) c m] :
    Ev E v (x % 2 ^ k) (sized (k + 1)) (ap .low c (.num k)) (m + wd k + 1 + (a + wd k) + 1) :=
  (h.low (inferInstance : Ev E v (lit k) _ _ _)).as fun _ t => sized_num.2 ⟨t.1, size_lt.2 (Nat.mod_lt _ (by positivity))⟩
instance (priority := 1100) {x : ℕ} [h : Ev E v (x / 2 ^ (8 * k)) (sized a) c m] : Ev E v (x / 256 ^ k) (sized a) c m := pow8 k ▸ h

/-! ## Fields of b bits -/
instance [h : Ev E v y (sized a) c m] : Ev E v (Nat.ofDigits 256 (y.map Fin.val)) (sized a)
    (.comp (ap .low .id (span .id)) c) (m + (2 * a + 2 * wd a + 13) + 1) := h.body
instance {o : Out} [h : Ev E v ((List.ofFn o).take k) (sized a) c m] : Ev E v (Common.take k o) (sized a) c m := h
theorem bitPack_le (b : ℕ) (f : Fin n → ℕ) : bitPack b f = le (n * b / 8) (∑ i, f i * 2 ^ (b * i.val)) := rfl
/-- The values f i, each moved up by b i bits, in one number. -/
def stack (b : ℕ) (f : Fin n → ℕ) : ℕ := ∑ i, f i * 2 ^ (b * i.val)
instance evStack {f : Fin n → ℕ} [Fixed n] [Fixed b]
    [h : ∀ i : Held (sized (wd n) : Rep (Fin n)), Ev E (pair v i.w) (f i.a) (sized a) c m] :
    Ev E v (stack b f) (sized (a + b * n + n + 1)) (upTo n (.num 0)
      (ap .add .snd (ap .shl (.comp c .fst) (ap .mul (.num b) (.comp .snd .fst)))))
      (n * (m + 2 * wd b + wd b * wd n + wd n + 3 * a + 3 * (b * n) + n + 14 + 2 * n.size + 17) + 1 + n.size + 10) :=
  let g (j : ℕ) : ℕ := if e : j < n then f ⟨j, e⟩ * 2 ^ (b * j) else 0
  Ev.upTo (x := 0) (fun i s => s = num (∑ j ∈ range i, g j) ∧ ∑ j ∈ range i, g j < 2 ^ (a + b * n + i)) (ev_num 0 1)
    (fun _ u => ⟨u.1, by simp⟩) (fun i e s u => by
      have F : Ev E (pair (pair v (num i)) s) (f ⟨i, e⟩) (sized a) (.comp c .fst) (1 + m + 1) :=
        Ev.comp (e := ()) (r := fun _ t => t = pair v (num i)) ⟨_, 1, rfl, rfl, le_rfl⟩ fun _ t => t ▸ h (index ⟨i, e⟩ le_rfl)
      have I : Ev E (pair (pair v (num i)) s) i (sized (wd n)) (.comp .snd .fst) 3 := ⟨_, _, rfl, (index ⟨i, e⟩ le_rfl).ok, le_rfl⟩
      have J := (inferInstance : Ev E (pair (pair v (num i)) s) (lit b * i) _ _ _)
      have l : b * i ≤ b * n := Nat.mul_le_mul_left b e.le
      have T := F.shl J l
      have p := Nat.pow_le_pow_right two_pos (show a + b * n + i ≤ a + b * n + n by omega)
      have S : Ev E (pair (pair v (num i)) s) (∑ j ∈ range i, g j) (sized (a + b * n + n + 1)) .snd 1 :=
        ⟨_, _, rfl, sized_num.2 ⟨u.1, size_lt.2 (u.2.trans_le p)⟩, le_rfl⟩
      obtain ⟨_, _, -, q, -⟩ := T.out
      have q := (lt_pow (sized_num.1 q).2).trans_le (Nat.pow_le_pow_right two_pos (show a + b * n - 1 ≤ a + b * n + i by omega))
      have G := (inferInstance : Ev E (pair (pair v (num i)) s) (∑ j ∈ range i, g j + f ⟨i, e⟩ * 2 ^ (lit b * i)) _ _ _)
      have s1 : ∑ j ∈ range (i + 1), g j = ∑ j ∈ range i, g j + f ⟨i, e⟩ * 2 ^ (lit b * i) := by simp [sum_range_succ, g, e, lit]
      exact (G.as fun _ t => ⟨s1 ▸ t.1, by have := u.2; rw [s1, ← add_assoc, pow_succ]; omega⟩).le (by omega))
    fun s u => sized_num.2 ⟨by rw [u.1, sum_range]; simp [g, stack], size_lt.2 (by
      have := u.2; rw [sum_range] at this; simpa [g, stack] using this)⟩
theorem short (h : Ev E v y (sized a) c m) (e : 8 * y.length + 2 ≤ n) : Ev E v y (sized n) c m :=
  h.as fun _ t => sized_pack.2 ⟨t.1, e⟩
/-- le, with the top byte made by a shift, so that the text stays short. -/
theorem wide (n : ℕ) (h : Ev E v k (sized a) c m) : Ev E v (le n k) (sized (8 * n + 2))
    (ap .add (ap .low c (.num (8 * n))) (ap .shl (.num 1) (.num (8 * n)))) (m + 2 * a + 4 * wd (8 * n) + 16 * n + 20) := by
  have h0 := (inferInstance : Ev E v (lit (8 * n)) _ _ _)
  have h1 := h.low h0; have h2 := (ev_num 1 2).shl (d := 8 * n) h0 le_rfl
  have h3 := (inferInstance : Ev E v (k % 2 ^ lit (8 * n) + 1 * 2 ^ lit (8 * n)) _ _ _)
  refine (h3.as fun _ t => sized_pack.2 ⟨?_, (congrArg (8 * · + 2) (length_le n k)).le⟩).le (by omega)
  rw [t.1]; exact congrArg num (by rw [pack_eq, body_le, length_le, one_mul]; rfl)
instance {f : Fin n → ℕ} [h : Ev E v (stack b f) (sized a) c m] : Ev E v (bitPack b f) (sized (8 * (n * b / 8) + 2))
    (ap .add (ap .low c (.num (8 * (n * b / 8)))) (ap .shl (.num 1) (.num (8 * (n * b / 8)))))
    (m + 2 * a + 4 * wd (8 * (n * b / 8)) + 16 * (n * b / 8) + 20) := wide _ h
theorem length_pack (b : ℕ) (f : Fin n → ℕ) : (bitPack b f).length = n * b / 8 := by simp [bitPack]
/-! ## 1,536 fields as 48 groups of 32 -/
def place (j : Fin 48) (l : Fin 32) : Fin (6 * 256) := ⟨32 * j.val + l.val, by omega⟩
instance {j l} [h : Ev E v (32 * j.val + l.val) (sized a) c m] : Ev E v (place j l) (sized a) c m := h.fin rfl
def group (i : Fin (6 * 256)) : Fin 48 := ⟨i.val / 2 ^ 5, by omega⟩
instance {i} [h : Ev E v (i.val / 2 ^ 5) (sized a) c m] : Ev E v (group i) (sized a) c m := h.fin rfl
theorem stack_cast {n n' : ℕ} (h : n = n') (f : Fin n' → ℕ) : stack b (fun i : Fin n => f (Fin.cast h i)) = stack b f := by
  subst h; rfl
theorem stack_prod (b n k : ℕ) (f : Fin (n * k) → ℕ) :
    stack (k * b) (fun j : Fin n => stack b fun l : Fin k => f (finProdFinEquiv (j, l))) = stack b f := by
  simp only [stack]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => (sum_mul ..).trans (sum_congr rfl fun l _ => ?_)
  rw [mul_assoc, ← pow_add, finProdFinEquiv_apply_val]
  congr 2; ring
theorem stack_two (b : ℕ) (f : Fin (6 * 256) → ℕ) :
    stack (32 * b) (fun j : Fin 48 => stack b fun l : Fin 32 => f (place j l)) = stack b f := by
  rw [← stack_cast (show 48 * 32 = 6 * 256 by norm_num) f, ← stack_prod]
  exact congrArg _ (funext fun j => congrArg _ (funext fun l => congrArg f (Fin.ext (Nat.add_comm _ _))))
instance (priority := 1100) {f : Fin (6 * 256) → ℕ}
    [h : Ev E v (stack (32 * b) fun j : Fin 48 => stack b fun l : Fin 32 => f (place j l)) (sized a) c m] :
    Ev E v (stack b f) (sized a) c m := stack_two b f ▸ h
theorem w1Encode_made : Made (2 ^ 12) fun c => ∀ E (x : Vec 6 (ZMod 16)) w, w1vec x w → Ev E w (w1Encode x) (sized 6146) c 3000000 :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩; have : Fixed (32 * 4) := ⟨⟩
    exact (short (by (rewrite [w1Encode_fun]; beta_reduce); infer_instance) (by rw [w1Encode_form, length_pack])).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance (priority := 1100) {x : Vec 6 (ZMod 16)} {r} [h : Ev E v x r c m] [s : Sub r w1vec] :
    Ev E v (w1Encode x) (sized 6146) (.comp w1Encode_made.code c) (m + 3000000 + 1) := h.use s (w1Encode_made.spec E x)
theorem pkEncode_made : Made (2 ^ 12) fun c => ∀ E (x : PK) w, pkey x w → Ev E w x.encode (sized 15618) c 5000000 :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩; have : Fixed (32 * 10) := ⟨⟩
    exact (short (by (rewrite [PK.encode_fun]; beta_reduce); infer_instance) (by simp [PK.encode_form, length_pack])).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance (priority := 1100) {x : PK} {r} [h : Ev E v x r c m] [s : Sub r pkey] :
    Ev E v x.encode (sized 15618) (.comp pkEncode_made.code c) (m + 5000000 + 1) := h.use s (pkEncode_made.spec E x)
end Cost.Mldsa
