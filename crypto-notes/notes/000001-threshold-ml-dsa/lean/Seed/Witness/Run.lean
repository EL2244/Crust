import Seed.Statement.Game
import Seed.Proof.UniqueAlg
import Seed.Proof.Tree
/-! # Runs of adversaries that toss no coins

Such an adversary has one run on each draw, so a chance is the share of the draws on which that run ends in the event. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness
open Classical Finset Common Setup Uq

section General
variable {Q α St Ω : Type} {R : Q → Type}
/-- The program, served by h from the state s, ends with r. -/
def Runs (h : (x : Q) → St → R x × St) (A : Prog Q R α) (s : St) (r : α × St) : Prop :=
  lawWith (fun x s => PMF.pure (h x s)) A s = PMF.pure r
theorem Runs.ret (h : (x : Q) → St → R x × St) (a : α) (s : St) : Runs h (.ret a) s (a, s) := rfl
theorem Runs.ask {h : (x : Q) → St → R x × St} {x : Q} {k : R x → Prog Q R α} {s : St} {r : α × St}
    (hr : Runs h (k (h x s).1) (h x s).2 r) : Runs h (.ask x k) s r := by
  unfold Runs at *
  rw [lawWith, PMF.pure_bind]
  exact hr
theorem chance_of_runs [Fintype Ω] [Nonempty Ω] {h : Ω → (x : Q) → St → R x × St} {init : St} {A : Prog Q R α}
    {E : α → Ω → St → Prop} {G : Ω → Prop} (hr : ∀ ω, ∃ r, Runs (h ω) A init r ∧ (E r.1 ω r.2 ↔ G ω)) :
    chance h init A E = share G := by
  have e : ∀ ω, (lawWith (fun x s => PMF.pure (h ω x s)) A init).map (fun r => E r.1 ω r.2) = PMF.pure (G ω) :=
    fun ω => by
      obtain ⟨r, h1, h2⟩ := hr ω
      rw [show lawWith (fun x s => PMF.pure (h ω x s)) A init = PMF.pure r from h1, PMF.pure_map, propext h2]
  unfold chance share
  simp only [e]
  rw [PMF.bind_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, PMF.pure_apply, eq_iff_iff, true_iff, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_mul_inv]
theorem share_true [Fintype Ω] [Nonempty Ω] : share (fun _ : Ω => True) = 1 := by
  simp [share]
theorem share_false [Fintype Ω] : share (fun _ : Ω => False) = 0 := by
  simp [share]
end General

variable {F S U V P K Y α : Type} [Field F] {p : Setup F S U V P}
/-- The host of the game. -/
abbrev host (rule : p.State K → S → V → Bool → Prop) (real : Bool) (ω : p.Draws K Y) :
    (x : p.Call K) → p.State K → x.Reply Y × p.State K := fun x σ => (reply (step σ rule x) real ω x, step σ rule x)

theorem step_free {σ : p.State K} {rule : p.State K → S → V → Bool → Prop} {x : p.Call K}
    (h1 : (move σ x).seedTests = ∅) (h2 : (move σ x).tailTests = ∅) : step σ rule x = move σ x := by
  unfold step
  rw [if_pos (by simp [h1, h2])]

variable (s : S) (v : V) (k₀ : K)
/-- Each party of the list votes on the row v, and the adversary hashes the key that the vote shows into its pad. -/
def collect : List F → (F → p.Pair v) → ((F → p.Pair v) → p.Adversary K Y α) → p.Adversary K Y α
  | [], g, k => k g
  | j :: L, g, k => .ask (.vote s v j) fun r => .ask (.hashPad s v j 0 ((r 0).getD k₀)) fun y =>
      collect L (Function.update g j y) k

theorem collect_calls (mark : p.Call K → Bool) (c : ℕ) (hv : ∀ j, mark (.vote s v j) = false)
    (hp : ∀ j κ, (mark (.hashPad s v j 0 κ)).toNat = c) (n : ℕ) (k : (F → p.Pair v) → p.Adversary K Y α)
    (hk : ∀ g, (k g).Calls mark n) : ∀ (L : List F) g, (collect s v k₀ L g k).Calls mark (c * L.length + n)
  | [], g => by simpa [collect] using hk g
  | j :: L, g => by
    refine ⟨by simp [hv], fun r => ⟨by rw [hv, hp]; simp [mul_add]; omega, fun y => ?_⟩⟩
    rw [hv, hp]
    convert collect_calls mark c hv hp n k hk L _ using 1
    simp [mul_add]; omega

/-- The state σ' follows σ by votes of the list L on the row v and calls of H(pad; ·) alone. -/
structure After (ω : p.Draws K Y) (L : List F) (σ σ' : p.State K) : Prop where
  corrupt : σ'.corrupt = σ.corrupt
  deal : σ'.deal = σ.deal
  fix : σ'.fix = σ.fix
  sound : σ'.sound = σ.sound
  exposed : σ'.exposed = σ.exposed
  seedTests : σ'.seedTests = ∅
  tailTests : σ'.tailTests = ∅
  votes : ∀ j, (s, v, j) ∈ σ'.votes ↔ (s, v, j) ∈ σ.votes ∨ j ∈ L
  asked : ∀ y, y ∈ σ.asked ∨ (∃ j ∈ L, y = (s, v, j, 0, trueKey ω s v j 0)) → y ∈ σ'.asked

theorem collect_runs (rule : p.State K → S → V → Bool → Prop) (real : Bool) (ω : p.Draws K Y) {D : p.Deal}
    {X : p.Fix K} : ∀ (L : List F) (g : F → p.Pair v) (σ : p.State K), σ.deal s = some D → σ.fix s = some X →
      σ.seedTests = ∅ → σ.tailTests = ∅ → (∀ j ∈ L, j ∈ p.committee s ∧ j ∈ D.dealers) →
      ∃ g' σ', After s v ω L σ σ' ∧ (∀ j, g' j = if j ∈ L then truePad ω s v j 0 else g j) ∧
        ∀ (k : (F → p.Pair v) → p.Adversary K Y α) r, Runs (host rule real ω) (k g') σ' r →
          Runs (host rule real ω) (collect s v k₀ L g k) σ r
  | [], g, σ, _, _, h1, h2, _ =>
    ⟨g, σ, ⟨rfl, rfl, rfl, rfl, rfl, h1, h2, by simp, by simp⟩, by simp, fun _ _ h => h⟩
  | j :: L, g, σ, hD, hX, h1, h2, hL => by
    have hj := hL j (by simp)
    have m1 : move σ (.vote s v j) = { σ with votes := insert (s, v, j) σ.votes } := by
      simp [move, hX, hj.1]
    have s1 : step σ rule (.vote s v j) = { σ with votes := insert (s, v, j) σ.votes } := by
      rw [step_free (by rw [m1]; exact h1) (by rw [m1]; exact h2), m1]
    have r1 : ((reply (step σ rule (.vote s v j)) real ω (.vote s v j) : F → Option K) 0).getD k₀ =
        trueKey ω s v j 0 := by
      rw [s1]
      simp [reply, hD, hX, places, hj.2, derived]
    set σ₂ : p.State K := { σ with
      votes := insert (s, v, j) σ.votes, asked := insert (s, v, j, 0, trueKey ω s v j 0) σ.asked } with hσ₂
    have s2 : step { σ with votes := insert (s, v, j) σ.votes } rule (.hashPad s v j 0 (trueKey ω s v j 0)) = σ₂ := by
      exact step_free (x := .hashPad s v j 0 (trueKey ω s v j 0)) h1 h2
    obtain ⟨g', σ', ha, hg, hr⟩ := collect_runs rule real ω L (Function.update g j (truePad ω s v j 0)) σ₂ hD hX h1 h2
      fun i hi => hL i (by simp [hi])
    refine ⟨g', σ', ⟨ha.corrupt, ha.deal, ha.fix, ha.sound, ha.exposed, ha.seedTests, ha.tailTests, fun i => ?_,
      fun y hy => ha.asked y ?_⟩, fun i => ?_, fun k r h => ?_⟩
    · rw [ha.votes]
      simp only [hσ₂, mem_insert, Prod.mk.injEq, true_and, List.mem_cons]
      tauto
    · rcases hy with hy | ⟨i, hi, rfl⟩
      · exact .inl (mem_insert_of_mem hy)
      · rcases List.mem_cons.1 hi with rfl | hi
        · exact .inl (mem_insert_self _ _)
        · exact .inr ⟨i, hi, rfl⟩
    · rw [hg]
      by_cases e : i = j
      · subst e; simp
      · simp [e]
    · refine Runs.ask (Runs.ask ?_)
      dsimp only [host]
      rw [r1, s1, s2]
      exact hr k r h
end Seed.Witness
