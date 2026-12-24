import Ogive.Proof.Three.CoreBlocksEasy
/-! # The last game and the core: the draws at the toss -/
noncomputable section
namespace Ogive.Three.Proof.CoreTie
open Classical Common Common.Hop Three.Front
open Function hiding eval
open Finset hiding image
variable {Γ : Setting} {α : Type}

theorem group_one {S : Seats Γ} (s : Seated .three S) {c c' : Fin 3} (h : S.group c = S.group c') : c = c' := by
  have inj : Injective S := StrictMono.injective s
  have a : S c ∈ S.group c' := h ▸ (mem_group S c _).2 (.inl rfl)
  have b : S (c + 1) ∈ S.group c' := h ▸ (mem_group S c _).2 (.inr rfl)
  rw [mem_group] at a b
  exact (by decide : ∀ c c' : Fin 3, (c' = c ∨ c' + 1 = c) → (c' = c + 1 ∨ c' + 1 = c + 1) → c = c') c c' (a.imp (inj ·) (inj ·)) (b.imp (inj ·) (inj ·))
variable (Γ) in
def pairLaw : PMF (Γ.D.Coins × Option Γ.D.Noise) := Γ.D.coins.bind fun c => Γ.D.noise.bind fun n => .pure (c, n)
variable (Γ) in
def knownLaw : PMF (Known Γ) := each 3 fun _ => pairLaw Γ
/-- The new attempts of a toss. -/
def fresh (k : (model Γ).Kind) {J : ℕ} (xs : Fin J → Known Γ) : List ((model Γ).Kind × (model Γ).Known × Core.Stage) := List.ofFn fun j => (k, xs j, .tossed)
theorem rsem_tosses (g : Table Γ) (A x) (k : (model Γ).Kind) (J : ℕ) (σ : CoreState Γ) (key : σ.key.isSome) (room : σ.attempts.length + J ≤ Γ.Qa) :
    rsem g A x (each J fun _ => core (.toss k)) σ = (each J fun _ => knownLaw Γ).map fun xs =>
      (fun j => some (xs j), { σ with attempts := σ.attempts ++ fresh k xs }) := by
  induction J generalizing σ with
  | zero =>
    refine Eq.trans ?_ (PMF.pure_map _ _).symm
    refine congrArg PMF.pure (Prod.ext (funext fun j => j.elim0) ?_)
    simp [fresh]
  | succ n ih =>
    rw [each, each, rsem_bind, rsem_core]
    simp only [Core.answer]
    rw [if_pos ⟨key, show _ < Γ.Qa by omega⟩, fixed_map, fixed_sample, PMF.bind_map]
    refine Eq.trans (congrArg _ (funext fun y => ?_)) (PMF.map_bind _ _ _).symm
    simp only [Function.comp]
    rw [rsem_bind, ih { σ with attempts := σ.attempts ++ [(k, y, .tossed)] } key (by simp only [List.length_append, List.length_singleton]; omega)]
    refine (PMF.bind_map _ _ _).trans ?_
    refine Eq.trans (congrArg _ (funext fun v => ?_)) (PMF.map_bind _ _ _).symm
    refine Eq.trans ?_ (PMF.pure_map _ _).symm
    refine congrArg PMF.pure (Prod.ext (funext fun j => ?_) ?_)
    · cases j using Fin.cases <;> rfl
    · simp only [fresh, List.ofFn_succ, Function.comp, List.append_assoc]; rfl
section
variable (g : Table Γ) (S : Seats Γ) (pid : Hash)
/-- What the toss writes for the group c and the index j. -/
def tossed (j : ℕ) (c : Fin 3) (y : Γ.D.Coins × Option Γ.D.Noise) : Entries Γ := if Hidden S c then [] else
  [⟨.stream (g (.ora (ky (.pool (S.group c) pid)))) pid (S.group c) (.nonce (g (.toss pid)) j), y.1⟩,
    ⟨.stream (g (.ora (ky (.pool (S.group c) pid)))) pid (S.group c) (.noise (g (.toss pid)) j), y.2⟩]
def tossedAll {J : ℕ} (xs : Fin J → Known Γ) : Entries Γ := (List.ofFn fun j : Fin J => (List.ofFn fun c => tossed g S pid j c (xs j c)).flatten).flatten
/-- The cells that the toss reads for the index j. -/
def TossCell (j : ℕ) (z : Cell Γ) : Prop := ∃ G, z = .coins₀ pid G j ∨ z = .noise₀ pid G j
end
theorem le_tossOne (g : Table Γ) {S : Seats Γ} (s : Seated .three S) (pid : Hash) (j : ℕ) (T : Lazy Γ) (new : ∀ z, TossCell pid j z → T z = none) :
    Le (lz g (gather fun c : Fin 3 => if Hidden S c then pure [] else do
        let key ← cell (.ora (.inr (.inr (.pool (S.group c) pid))))
        pure [⟨.stream key pid (S.group c) (.nonce (g (.toss pid)) j), ← cell (.coins₀ pid (S.group c) j)⟩,
          ⟨.stream key pid (S.group c) (.noise (g (.toss pid)) j), ← cell (.noise₀ pid (S.group c) j)⟩]) T) (knownLaw Γ)
      fun y b => Off (TossCell pid j) T y.2 ∧ y.1 = (List.ofFn fun c => tossed g S pid j c (b c)).flatten := by
  rw [gather, lz_map, lz_each, knownLaw]
  refine Le.mapLeft ((le_each _ _ (fun _ => pairLaw Γ) (fun c z => z = .coins₀ pid (S.group c) j ∨ z = .noise₀ pid (S.group c) j) (fun _ => True)
    (fun c a b _ => a = tossed g S pid j c b) (fun c c' z h h' => ?_) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ h _ => h) (fun c T _ new => ?_) T trivial
    fun c z h => new z ⟨_, h⟩).mono fun y b ⟨off, r⟩ => ⟨fun z n => off z fun ⟨c, h⟩ => n ⟨_, h⟩, by rw [show y.1 = _ from funext r]⟩)
  · rcases h with rfl | rfl <;> rcases h' with h' | h' <;> first | cases h' | skip
    all_goals first | rfl | exact group_one s (by injection h')
  · show Le (lz g _ T) _ _
    by_cases h : Hidden S c
    · rw [if_pos h]; exact Le.all fun y hy b => by cases (PMF.mem_support_pure_iff ..).1 hy; exact ⟨Off.refl _ _, (if_pos h).symm⟩
    · rw [if_neg h, lz_bind, lz_off g T (p := cell (.ora _)) (only_call id), PMF.pure_bind, lz_bind, lz_cell g _ (z := .coins₀ pid (S.group c) j) trivial]
      refine (le_cell _ (new _ (.inl rfl))).bind fun y b ⟨e, _⟩ => ?_
      subst e
      rw [lz_bind, lz_cell g _ (z := .noise₀ pid (S.group c) j) trivial]
      refine (le_cell _ ((update_of_ne (by nofun) ..).trans (new _ (.inr rfl)))).bind fun y b' ⟨e, _⟩ => ?_
      subst e
      exact Le.pure ⟨(Off.update T (.inl rfl) _).trans (Off.update _ (.inr rfl) _) (fun _ => id) fun _ => id, (if_neg h).symm⟩
theorem le_toss (g : Table Γ) (A : Mat) {S : Seats Γ} (s : Seated .three S) (pid : Hash) (J : ℕ) (w : Written Γ) (T : Lazy Γ) (new : ∀ j z, TossCell pid j z → T z = none) :
    Le (lsem g A (sec (.toss pid S J)) w T) (each J fun _ => knownLaw Γ)
      fun y xs => Off (fun z => ∃ j, TossCell pid j z) T y.2 ∧ y.1 = (g (.toss pid), put w (tossedAll g S pid xs)) := by
  rw [lsem_sec]
  simp only [serveSec, writes, reduceCtorEq, if_false]
  rw [lz_bind, lz_off g T (p := cell (.toss pid)) (only_call id), PMF.pure_bind, lz_map, lz_map, gather, lz_map, lz_each, PMF.map_comp, PMF.map_comp]
  refine Le.mapLeft ((le_each _ _ (fun _ => knownLaw Γ) (fun j : Fin J => TossCell pid j) (fun _ => True)
    (fun j a b _ => a = (List.ofFn fun c => tossed g S pid j c (b c)).flatten) (fun j j' z ⟨_, h⟩ ⟨_, h'⟩ => ?_) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ h _ => h)
    (fun j T _ new => le_tossOne g s pid j T new) T trivial fun j => new j).mono fun y b ⟨off, r⟩ =>
      ⟨fun z n => off z fun ⟨j, h⟩ => n ⟨_, h⟩, by simp only [Function.comp]; rw [show y.1 = _ from funext r]; rfl⟩)
  rcases h with rfl | rfl <;> rcases h' with h' | h' <;> first | (injection h' with _ _ h; exact Fin.ext h) | cases h'
end Ogive.Three.Proof.CoreTie
