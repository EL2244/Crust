import MoulinMajority.Proof.KemSeedLayer
noncomputable section
namespace MoulinMajority.KemSeed
open Classical Function Shared.Games Common
open Common (Layer Game Nothing onBelow)
variable {G : Setup} (k : Kit G) (b : ℕ) {β : Type}

def isFR : (KemCall G ⊕ Fun) ⊕ Rest → Bool | .inl (.inl _) => false | _ => true

theorem calls_funCall (f : Fun) {n : ℕ} (hn : 1 ≤ n) {γ : Type} {g : f.Ans → Below b γ}
    (hg : ∀ r, Law.Calls (onBelow isAsk) (g r) (n - 1)) : Law.Calls (onBelow isAsk) ((funCall b f).bind g) n := by
  cases f with
  | g l y =>
    by_cases h : Named y
    · rw [funCall, dif_pos h]; exact ⟨hn, fun r => hg r⟩
    · rw [funCall, dif_neg h]; exact ⟨Nat.zero_le _, fun r => Law.calls_mono (hg r) (Nat.sub_le _ _)⟩
  | hash y => exact ⟨Nat.zero_le _, fun r => Law.calls_mono (hg r) (Nat.sub_le _ _)⟩
  | prf key l y => exact ⟨Nat.zero_le _, fun r => Law.calls_mono (hg r) (Nat.sub_le _ _)⟩

theorem calls_bind_plain {Q : Type} {R : Q → Type} {o : Q → Bool} {γ δ : Type} {p : Prog Q R γ} {c : γ → Prog Q R δ} {n : ℕ}
    (hp : Law.Calls (fun _ => true) p 0) (hc : ∀ a, Law.Calls o (c a) n) : Law.Calls o (p.bind c) n := by
  induction p with
  | ret a => exact hc a
  | draw r f ih => exact fun x hx => ih x (hp x hx)
  | ask x f ih => exact absurd hp.1 (by simp)

theorem answer_plain {Q : Type} {R : Q → Type} (table : Bool) (own : ℕ → Bool) (y : KemCall G) (r : KemState G) :
    Law.Calls (fun _ => true) (KemCall.answer (Q := Q) (R := R) k table own y r) 0 := by
  rcases y with i | ⟨i, ct⟩
  · simp only [KemCall.answer]
    split_ifs
    all_goals first
      | exact fun _ _ => trivial
      | exact True.intro
  · exact True.intro
theorem fresh_plain {Q : Type} {R : Q → Type} (m : ℕ) : Law.Calls (fun _ => true) (fresh m : Prog Q R Bytes) 0 :=
  fun _ _ => trivial

theorem calls_bind_le {Q : Type} {R : Q → Type} {o : Q → Bool} {γ δ : Type} {p : Prog Q R γ} {c : γ → Prog Q R δ} {m n : ℕ}
    (hp : Law.Calls o p m) (hc : ∀ a, Law.Calls o (c a) (n - m)) (hm : m ≤ n) : Law.Calls o (p.bind c) n := by
  induction p generalizing m n with
  | ret a => exact Law.calls_mono (hc a) (Nat.sub_le _ _)
  | draw r f ih => exact fun x hx => ih x (hp x hx) hc hm
  | ask x f ih =>
    have h1 := hp.1
    exact ⟨h1.trans hm, fun r => ih r (hp.2 r) (fun a => Law.calls_mono (hc a) (by omega)) (by omega)⟩

theorem inner_calls (z : (KemCall G ⊕ Fun) ⊕ Rest) (q : KemState G × ℕ) :
    Law.Calls (onBelow isAsk) (inner k b z q) (isFR z).toNat := by
  rcases z with (y | f) | e
  · exact calls_bind_plain (answer_plain k _ _ y q.1) fun _ => trivial
  · exact calls_funCall b f le_rfl fun _ => trivial
  · obtain ⟨r, w⟩ := q
    simp only [inner]
    split
    · exact ⟨Nat.zero_le _, fun _ => trivial⟩
    · exact calls_bind_plain (fresh_plain 64) fun a => calls_funCall b _ le_rfl fun _ => trivial

theorem calls_serve (p : Sq G β) (q : KemState G × ℕ) (n : ℕ) (h : Law.Calls isFR p n) :
    Law.Calls (onBelow isAsk) (p.serve (inner k b) q) n := by
  induction p generalizing q n with
  | ret a => trivial
  | draw r f ih => exact fun c hc => ih c q n (h c hc)
  | ask z f ih => exact calls_bind_le (inner_calls k b z q) (fun a => ih _ _ _ (h.2 _)) h.1

def isF : KemCall G ⊕ Fun → Bool | .inl _ => false | .inr _ => true

theorem calls_lift (p : Sf G β) (n : ℕ) (h : Law.Calls isF p n) : Law.Calls isFR (lift p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw r f ih => exact fun c hc => ih c n (h c hc)
  | ask z f ih => exact ⟨by rcases z with y | y <;> exact h.1, fun r => ih r _ (by rcases z with y | y <;> exact h.2 r)⟩

theorem calls_one {Q : Type} {R : Q → Type} (o : Q → Bool) (z : Q) : Law.Calls o (.ask z .ret : Prog Q R (R z)) (o z).toNat :=
  ⟨le_rfl, fun _ => trivial⟩
theorem calls_each {Q : Type} {R : Q → Type} {o : Q → Bool} (m : ℕ) {c : ℕ} (f : Fin m → Prog Q R β)
    (h : ∀ i, Law.Calls o (f i) c) : Law.Calls o (each m f) (m * c) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    refine calls_bind_le (h 0) (fun a => ?_) (by nlinarith)
    refine Law.calls_mono (calls_bind_le (ih _ fun i => h i.succ) (fun _ => trivial) le_rfl) ?_
    rw [Nat.succ_mul]; omega

theorem calls_source (s : Safe G) : Law.Calls isFR (SafeS.source s) 1 := ⟨le_rfl, fun _ => trivial⟩
theorem calls_next (s : Safe G) (n : ℕ) : Law.Calls isFR (SafeS.next s n) 1 := by
  refine Law.calls_map.2 ?_
  split
  · exact calls_source s
  · exact True.intro

theorem calls_source' (s : Safe G) : Law.Calls isF (Safe.source true s) 1 :=
  calls_bind_plain (fresh_plain 64) fun _ => calls_bind_le (calls_one isF _) (fun _ => True.intro) le_rfl
theorem calls_next' (s : Safe G) (n : ℕ) : Law.Calls isF (Safe.next true s n) 1 := by
  refine Law.calls_map.2 ?_
  split
  · exact calls_source' s
  · exact True.intro
theorem calls_encTail (h : Party G ⊕ Bytes) {γ : Type} (f : Option (Bytes × Bytes) → Sf G γ) (hf : ∀ o, Law.Calls isF (f o) 0) :
    Law.Calls isF ((h.elim (fun h => Safe.ringed (.enc h)) fun _ => pure (some ([], []))).bind f) 0 := by
  rcases h with h | h
  · exact ⟨le_rfl, fun o => hf o⟩
  · exact hf _

theorem safe_calls (s : Safe G) (x : SecretCall G) : Law.Calls isF (Safe.answer k true s x) 8 := by
  cases x with
  | hedge y n => exact True.intro
  | disclose n set => exact True.intro
  | source => exact Law.calls_map.2 (Law.calls_mono (calls_source' s) (by norm_num))
  | nonce => exact Law.calls_mono (calls_next' s 64) (by norm_num)
  | seed => exact Law.calls_map.2 (Law.calls_mono (calls_next' s 64) (by norm_num))
  | enc h =>
    refine calls_bind_le (calls_next' s 32) (fun p => Law.calls_mono (calls_encTail h _ fun o => ?_) (Nat.zero_le _))
      (by norm_num)
    rcases o with _ | x <;> exact True.intro
  | wideMask =>
    exact calls_bind_le (calls_source' s) (fun s => calls_bind_le (calls_next' s 64)
      (fun _ => Law.calls_map.2 (Law.calls_mono (calls_each 4 _ fun j => calls_one isF _) (by simp)))
      (by norm_num)) (by norm_num)
  | ask f => exact ⟨by simp [isF], fun _ => trivial⟩
  | hash y => exact ⟨by simp [isF], fun _ => trivial⟩
  | pair h ct n x y =>
    exact calls_bind_le (calls_one isF (.inl (.dec h ct))) (fun _ => calls_bind_le (calls_one isF _)
      (fun _ => calls_bind_le (calls_one isF _) (fun _ => True.intro) (by simp [isF])) (by simp [isF])) (by simp [isF])
  | outside h ct y =>
    exact calls_bind_le (calls_one isF (.inl (.dec h ct))) (fun _ => Law.calls_mono (Law.calls_map.2 (calls_one isF _))
      (by simp [isF])) (by simp [isF])
  | run n y => exact Law.calls_mono (Law.calls_map.2 (calls_one isF _)) (by simp [isF])
  | tag n y => exact Law.calls_mono (Law.calls_map.2 (calls_one isF _)) (by simp [isF])
  | check n y τ => exact Law.calls_mono (Law.calls_map.2 (calls_one isF _)) (by simp [isF])
  | commitHash n key y => exact Law.calls_mono (Law.calls_map.2 (calls_one isF _)) (by simp [isF])
  | onlinePad n y h => exact Law.calls_mono (Law.calls_map.2 (calls_one isF _)) (by simp [isF])
  | draws n x =>
    simp only [Safe.answer]
    cases x.input with
    | none => exact True.intro
    | some y => exact Law.calls_mono (Law.calls_map.2 (calls_one isF _)) (by simp [isF])
  | refused n x =>
    rcases x with x | ⟨y, h⟩
    · simp only [Safe.answer]
      cases x.input with
      | none => exact True.intro
      | some y => exact Law.calls_mono (Law.calls_map.2 (calls_one isF _)) (by simp [isF])
    · exact Law.calls_mono (Law.calls_map.2 (calls_one isF _)) (by simp [isF])
  | dither n y r =>
    exact Law.calls_map.2 (Law.calls_mono (calls_each 8 _ fun j => calls_one isF _) (by simp))

theorem answer_calls (s : Safe G) (x : SecretCall G) : Law.Calls isFR (SafeS.answer k s x) 8 := by
  cases x
  all_goals first
    | exact calls_lift _ _ (safe_calls k s _)
    | skip
  · exact Law.calls_map.2 (Law.calls_mono (calls_source s) (by norm_num))
  · exact Law.calls_mono (calls_next s 64) (by norm_num)
  · exact Law.calls_map.2 (Law.calls_mono (calls_next s 64) (by norm_num))
  · refine calls_bind_le (calls_next s 32) (fun p => Law.calls_mono (calls_lift _ _ (calls_encTail _ _ fun o => ?_))
      (Nat.zero_le _)) (by norm_num)
    rcases o with _ | x <;> exact True.intro
  · exact calls_bind_le (calls_source s) (fun s => calls_bind_le (calls_next s 64)
      (fun _ => calls_lift _ _ (Law.calls_map.2 (Law.calls_mono (calls_each 4 _ fun j => calls_one isF _) (by simp))))
      (by norm_num)) (by norm_num)
end MoulinMajority.KemSeed
