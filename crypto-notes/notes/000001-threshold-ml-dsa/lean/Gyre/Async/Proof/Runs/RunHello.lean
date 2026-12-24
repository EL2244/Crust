import Gyre.Async.Proof.Runs.RunArr
import Gyre.Async.Proof.Runs.RunEnter

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async
namespace JoinRun

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ}

def pairs : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (1, 3), (2, 0), (2, 1), (2, 3), (3, 0), (3, 1), (3, 2)]

def pairFrame (s : Sid ℕ A) (lives : ℕ → ℕ) (j l : ℕ) (pay : Pay ℕ A) : Frame ℕ A :=
  ⟨s, j + 1, lives j, l + 1, lives l, pay⟩

theorem helloNet {σ : State ℕ A} {s : Sid ℕ A} {pids : ℕ → ℕ} {xs : ℕ → Proc ℕ A} {sh : ℕ → Share A}
    (hS : Setting c σ s pids xs sh) :
    (List.range 4).flatMap (fun k => helloEvs s (pids k) k) =
      pairs.map fun p => ⟨pids p.1, p.1, (p.2, .frame (pairFrame s (fun k => (xs k).life) p.1 p.2 .hello))⟩ := by
  obtain ⟨hn, hf, hm⟩ := hS.four
  have hp : ∀ l, s.party l = (⟨[0, 1, 2, 3], 1, 3⟩ : Committee ℕ).party l := fun l => by rw [Sid.party, hS.committee]
  have hl0 := hS.life 0 (by norm_num)
  have hl1 := hS.life 1 (by norm_num)
  have hl2 := hS.life 2 (by norm_num)
  have hl3 := hS.life 3 (by norm_num)
  simp [helloEvs, hellos, hm, framed, hp, Committee.party, pairs, pairFrame, hl0, hl1, hl2, hl3, List.range_succ]

def others (l : ℕ) : List ℕ := [0, 1, 2, 3].filter fun j => decide (j ≠ l)

def helloGots (s : Sid ℕ A) (l : ℕ) : List (Fact ℕ A) := (others l).reverse.map fun j => .got s (j + 1) .hello

def helloArrs (s : Sid ℕ A) (pids : ℕ → ℕ) (lives : ℕ → ℕ) (n0 : ℕ) : List (Arr ℕ A) :=
  pairs.zipIdx.map fun pt => ⟨pids pt.1.2, n0 + pt.2, pt.1.1, pairFrame s lives pt.1.1 pt.1.2 .hello⟩

theorem pids_ne {pids : ℕ → ℕ} (h : ∀ k < 4, ∀ k' < 4, pids k = pids k' → k = k') {k k' : ℕ} (hk : k < 4)
    (hk' : k' < 4) (hne : k ≠ k') : pids k ≠ pids k' := fun e => hne (h k hk k' hk' e)

theorem helloArrs_adds {s : Sid ℕ A} {pids : ℕ → ℕ} {lives : ℕ → ℕ} {n0 : ℕ}
    (h : ∀ k < 4, ∀ k' < 4, pids k = pids k' → k = k') {l : ℕ} (hl : l < 4) :
    (helloArrs s pids lives n0).reverse.flatMap (·.adds (pids l)) = helloGots s l := by
  have h01 := pids_ne h (by norm_num : 0 < 4) (by norm_num : 1 < 4) (by norm_num)
  have h02 := pids_ne h (by norm_num : 0 < 4) (by norm_num : 2 < 4) (by norm_num)
  have h03 := pids_ne h (by norm_num : 0 < 4) (by norm_num : 3 < 4) (by norm_num)
  have h12 := pids_ne h (by norm_num : 1 < 4) (by norm_num : 2 < 4) (by norm_num)
  have h13 := pids_ne h (by norm_num : 1 < 4) (by norm_num : 3 < 4) (by norm_num)
  have h23 := pids_ne h (by norm_num : 2 < 4) (by norm_num : 3 < 4) (by norm_num)
  interval_cases l <;>
    simp [helloArrs, pairs, Arr.adds, helloGots, others, pairFrame, h01, h02, h03, h12, h13, h23, h01.symm,
      h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]

theorem live_joinedProc {σ : State ℕ A} {s : Sid ℕ A} {pids : ℕ → ℕ} {xs : ℕ → Proc ℕ A} {sh : ℕ → Share A}
    (hS : Setting c σ s pids xs sh) {k : ℕ} (hk : k < 4) :
    c.live (joinedProc s (xs k) k (sh k)) s = some (k + 1, sh k) := by
  simp [Ctx.live, Ctx.current, Proc.lg, joinedProc, logWith, hS.log k hk, Log.isOpen, Log.certified, Proc.joinedAt]

theorem frames_joinedProc {σ : State ℕ A} {s : Sid ℕ A} {pids : ℕ → ℕ} {xs : ℕ → Proc ℕ A} {sh : ℕ → Share A}
    (hS : Setting c σ s pids xs sh) {k : ℕ} (hk : k < 4) (h : ℕ) :
    (joinedProc s (xs k) k (sh k)).frames s h = [] := by
  simp only [Proc.frames, joinedProc, List.filterMap_cons, List.filterMap_eq_nil_iff]
  intro y hy
  rcases hS.clean k hk y hy with ⟨t, rfl⟩ | ⟨o, rfl⟩ <;> rfl

def helloProc (s : Sid ℕ A) (xs : ℕ → Proc ℕ A) (sh : ℕ → Share A) (k : ℕ) : Proc ℕ A :=
  addMem (helloGots s k) (joinedProc s (xs k) k (sh k))

end JoinRun
end Gyre.Async
