import MoulinMajority.Proof.KemSeedCount
import MoulinMajority.Proof.RealXKem
open Common.Hop
noncomputable section
namespace MoulinMajority.ByteMove
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Linking MoulinMajority.KemSeed
open Common (Layer Game Nothing onBelow)
open Common.Hop (Tools Lasts tools lasts Weigh)
open Common.Hop (calls_sample)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α : Type}

def AboveSteps : Prop := ∀ (G : Setup) (k : Kit G) (α : Type) (last : α → State G → X Bool), k.Ok →
  (∀ a s, Law.Calls (fun _ => true) (last a s) 1024) → ∃ Inv : (above k last).σ → Prop,
    (above k last).Steps isOra (Sum.elim Sec.isOra fun _ => true) Inv (2 ^ 39) ∧
    (above k last).Steps isOra (onBelow fun y => !Sec.isOra y) Inv (2 ^ 30)

theorem steps_mono {I Q β I' Q' β' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R β I' R' β'} {o : Q → Bool}
    {c : Q' ⊕ L.Z → Bool} {Inv : L.σ → Prop} {w w' : ℕ} (h : L.Steps o c Inv w) (l : w ≤ w') : L.Steps o c Inv w' :=
  ⟨fun i => spends_mono (h.first i) l, fun x t hx ht => spends_mono (h.host x t hx ht) l,
    fun b t ht => Law.calls_mono (h.last b t ht) l⟩

variable (k : Kit G)
theorem safe_calls_false (s : Safe G) (x : SecretCall G) : Law.Calls isF (Safe.answer k false s x) 8 := by
  have nx : ∀ m, Law.Calls isF (Safe.next false s m) 0 := fun m => Law.calls_map.2 (calls_true (fresh_plain m))
  cases x with
  | hedge y n => exact True.intro
  | disclose n set => exact True.intro
  | source => exact True.intro
  | nonce => exact Law.calls_mono (nx 64) (by norm_num)
  | seed => exact Law.calls_map.2 (Law.calls_mono (nx 64) (by norm_num))
  | enc h =>
    refine calls_bind_le (nx 32) (fun p => Law.calls_mono (calls_encTail h _ fun o => ?_) (Nat.zero_le _)) (by norm_num)
    rcases o with _ | x <;> exact True.intro
  | wideMask =>
    exact calls_bind_le (m := 0) True.intro (fun s => calls_bind_le (Law.calls_map.2 (calls_true (fresh_plain 64)))
      (fun _ => Law.calls_map.2 (Law.calls_mono (KemSeed.calls_each 4 _ fun j => KemSeed.calls_one isF _) (by simp)))
      (by norm_num)) (by norm_num)
  | ask f => exact ⟨by simp [isF], fun _ => trivial⟩
  | hash y => exact ⟨by simp [isF], fun _ => trivial⟩
  | pair h ct n x y =>
    exact calls_bind_le (KemSeed.calls_one isF (.inl (.dec h ct))) (fun _ => calls_bind_le (KemSeed.calls_one isF _)
      (fun _ => calls_bind_le (KemSeed.calls_one isF _) (fun _ => True.intro) (by simp [isF])) (by simp [isF])) (by simp [isF])
  | outside h ct y =>
    exact calls_bind_le (KemSeed.calls_one isF (.inl (.dec h ct))) (fun _ => Law.calls_mono (Law.calls_map.2 (KemSeed.calls_one isF _))
      (by simp [isF])) (by simp [isF])
  | run n y => exact Law.calls_mono (Law.calls_map.2 (KemSeed.calls_one isF _)) (by simp [isF])
  | tag n y => exact Law.calls_mono (Law.calls_map.2 (KemSeed.calls_one isF _)) (by simp [isF])
  | check n y τ => exact Law.calls_mono (Law.calls_map.2 (KemSeed.calls_one isF _)) (by simp [isF])
  | commitHash n key y => exact Law.calls_mono (Law.calls_map.2 (KemSeed.calls_one isF _)) (by simp [isF])
  | onlinePad n y h => exact Law.calls_mono (Law.calls_map.2 (KemSeed.calls_one isF _)) (by simp [isF])
  | draws n x =>
    simp only [Safe.answer]
    cases x.input with
    | none => exact True.intro
    | some y => exact Law.calls_mono (Law.calls_map.2 (KemSeed.calls_one isF _)) (by simp [isF])
  | dither n y r =>
    exact Law.calls_map.2 (Law.calls_mono (KemSeed.calls_each 8 _ fun j => KemSeed.calls_one isF _) (by simp))
  | refused n x =>
    rcases x with x | ⟨y, h⟩
    · simp only [Safe.answer]
      cases x.input with
      | none => exact True.intro
      | some y => exact Law.calls_mono (Law.calls_map.2 (KemSeed.calls_one isF _)) (by simp [isF])
    · exact Law.calls_mono (Law.calls_map.2 (KemSeed.calls_one isF _)) (by simp [isF])

abbrev isR : KemCall G ⊕ Fun → Bool := onBelow fun _ => true
theorem safe_rings (s : Safe G) (x : SecretCall G) : Law.Calls isR (Safe.answer k false s x) 1 := by
  have nx : ∀ m, Law.Calls isR (Safe.next false s m) 0 := fun m => Law.calls_map.2 (calls_true (fresh_plain m))
  cases x with
  | hedge y n => exact True.intro
  | disclose n set => exact True.intro
  | source => exact True.intro
  | nonce => exact Law.calls_mono (nx 64) (by norm_num)
  | seed => exact Law.calls_map.2 (Law.calls_mono (nx 64) (by norm_num))
  | enc h =>
    refine calls_bind_le (nx 32) (fun p => ?_) (by norm_num)
    rcases h with h | h
    · exact ⟨by simp, fun o => by rcases o with _ | x <;> exact True.intro⟩
    · exact True.intro
  | wideMask =>
    exact calls_bind_le (m := 0) True.intro (fun s => calls_bind_le (Law.calls_map.2 (calls_true (fresh_plain 64)))
      (fun _ => Law.calls_map.2 (Law.calls_mono (KemSeed.calls_each 4 _ fun j => KemSeed.calls_one isR _) (by simp)))
      (by norm_num)) (by norm_num)
  | ask f => exact ⟨by simp, fun _ => trivial⟩
  | hash y => exact ⟨by simp, fun _ => trivial⟩
  | pair h ct n x y =>
    exact calls_bind_le (KemSeed.calls_one isR (.inl (.dec h ct))) (fun _ => calls_bind_le (KemSeed.calls_one isR _)
      (fun _ => calls_bind_le (KemSeed.calls_one isR _) (fun _ => True.intro) (by simp)) (by simp)) (by simp)
  | outside h ct y =>
    exact calls_bind_le (KemSeed.calls_one isR (.inl (.dec h ct))) (fun _ => Law.calls_mono (Law.calls_map.2 (KemSeed.calls_one isR _))
      (by simp)) (by simp)
  | run n y => exact Law.calls_mono (Law.calls_map.2 (KemSeed.calls_one isR _)) (by simp)
  | tag n y => exact Law.calls_mono (Law.calls_map.2 (KemSeed.calls_one isR _)) (by simp)
  | check n y τ => exact Law.calls_mono (Law.calls_map.2 (KemSeed.calls_one isR _)) (by simp)
  | commitHash n key y => exact Law.calls_mono (Law.calls_map.2 (KemSeed.calls_one isR _)) (by simp)
  | onlinePad n y h => exact Law.calls_mono (Law.calls_map.2 (KemSeed.calls_one isR _)) (by simp)
  | draws n x =>
    simp only [Safe.answer]
    cases x.input with
    | none => exact True.intro
    | some y => exact Law.calls_mono (Law.calls_map.2 (KemSeed.calls_one isR _)) (by simp)
  | dither n y r =>
    exact Law.calls_map.2 (Law.calls_mono (KemSeed.calls_each 8 _ fun j => KemSeed.calls_one isR _) (by simp))
  | refused n x =>
    rcases x with x | ⟨y, h⟩
    · simp only [Safe.answer]
      cases x.input with
      | none => exact True.intro
      | some y => exact Law.calls_mono (Law.calls_map.2 (KemSeed.calls_one isR _)) (by simp)
    · exact Law.calls_mono (Law.calls_map.2 (KemSeed.calls_one isR _)) (by simp)

theorem safe_steps8 : (safe k false).Steps Sec.isOra (Sum.elim (fun _ : KemCall G => false) fun _ => true) (fun _ => True) 8 := by
  have e : (Sum.elim (fun _ : KemCall G => false) fun _ : (safe k false).Z => true) = isF := funext fun | .inl _ => rfl | .inr _ => rfl
  refine ⟨fun _ => trivial, fun x s _ _ => ?_, fun _ _ _ => trivial⟩
  rw [e]
  exact Law.calls_iff.1 (safe_calls_false k s x)
theorem safe_moves : (safe k false).Steps Sec.isOra (onBelow fun y => !(fun _ : KemCall G => false) y) (fun _ => True) 1 :=
  ⟨fun _ => trivial, fun x s _ _ => Law.calls_iff.1 (safe_rings k s x), fun _ _ _ => trivial⟩

theorem calls_none {Q' β : Type} {R' : Q' → Type} {V : Empty → Type} (p : Prog (Q' ⊕ Empty) (Two R' V) β) :
    Law.Calls (Sum.elim (fun _ => false) fun _ => true) p 0 := by
  induction p with
  | ret a => trivial
  | draw q f ih => exact fun b _ => ih b
  | ask y f ih =>
    rcases y with y | e
    · exact ⟨by simp, fun r => ih r⟩
    · exact e.elim
theorem kem_profile (n : ℕ) (h : Party G) : (toKem k n h).Profile (fun _ => false) (fun _ => false) (fun _ => 1) :=
  fun _ _ hx => absurd hx (by simp)
theorem kem_steps (n : ℕ) (h : Party G) :
    (toKem k n h).Steps (fun _ => false) (Sum.elim (fun _ => false) fun _ => true) (fun _ => True) 0 :=
  ⟨fun _ => Law.calls_iff.1 (calls_none _), fun _ _ _ _ => Law.calls_iff.1 (calls_none _), fun _ _ _ => calls_none _⟩

theorem safe_profile1 : (safe k false).Profile Sec.isOra (fun _ : KemCall G => false) (fun _ => 1) := by
  intro x s hx
  cases x with
  | ask f => exact ⟨.ask (.inr f) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  | _ => exact absurd hx (by simp [Sec.isOra])
theorem safeKem_profile (n : ℕ) (h : Party G) :
    ((safe k false).comp (toKem k n h)).Profile Sec.isOra (fun _ => false) (fun _ => 1) :=
  (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (safe_profile1 k)).2.2 _ _ _ _ _ _ _ (kem_profile k n h)
theorem safe_kem_steps (n : ℕ) (h : Party G) : ((safe k false).comp (toKem k n h)).Steps Sec.isOra
    (Sum.elim (fun _ => false) fun _ => true) (fun _ => True ∧ True) 8 :=
  steps_mono (tools.steps _ _ _ _ _ _ _ _ _ _ _ _ (safe k false) (toKem k n h) Sec.isOra (fun _ => false) (fun _ => false)
    (fun _ => 1) (fun _ => True) (fun _ => True) 8 1 0 (kem_profile k n h) (safe_steps8 k) (safe_moves k) (kem_steps k n h)) (by norm_num)

theorem safe_steps_of (above_steps : AboveSteps) : SafeSteps := by
  intro G k α last n h hk hl
  obtain ⟨Inv, s1, s2⟩ := above_steps G k α last hk hl
  exact ⟨_, steps_mono (tools.steps _ _ _ _ _ _ _ _ _ _ _ _ (above k last) ((safe k false).comp (toKem k n h)) isOra
    Sec.isOra (fun _ => false) (fun _ => 1) Inv (fun _ => True ∧ True) (2 ^ 39) (2 ^ 30) 8 (safeKem_profile k n h) s1 s2
    (safe_kem_steps k n h)) (by norm_num)⟩
end MoulinMajority.ByteMove
