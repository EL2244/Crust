import MoulinMajority.Sealed.Identify.Proof.OpensSix
/-! # Lists that fit and hold the honest entries give the true values -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common
open MoulinMajority.Correct (picksAt)
open MoulinMajority.Sealed.Core (Six)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {o : Oracles} {v : Correct.Phase G} {E : Party G → OutputShares} {b₂ b₃ b₅ : Party G → Message G}

theorem fit_same {t : Task G} (hG : G.Ok) (ok : t.Ok) {l l' : Party G → Vals} {c c'} (h : fit G.point t.parties t.f l = some c)
    (h' : fit G.point t.parties t.f l' = some c') (e : ∀ j ∈ t.parties \ G.corrupt, l j = l' j) : c 0 = c' 0 :=
  (fit_total (E := fun j _ => l' j) hG ok h (.name .key) e).trans (fit_total (E := fun j _ => l' j) hG ok h' (.name .key) fun _ _ => rfl).symm
/-- Party j sent its six messages on the named data, and read the entries of the honest parties. -/
def Heard (o : Oracles) (v : Correct.Phase G) (E : Party G → OutputShares) (b₂ b₃ b₅ : Party G → Message G) (j : Party G) : Prop :=
  ∃ pool e₂ e₃ e₅ L c₂ c₃ c₅ gv, Six o v.d.task j pool v.attempts v.msg (E j) e₂ e₃ e₅ (b₂ j) (b₃ j) (b₅ j) L c₂ c₃ c₅ gv ∧ pool.key = v.key ∧
    pool.A = o (.a v.key.rho) ∧ (∀ τ ∈ v.attempts, pool.on v.attempts τ = v.image (o (.a v.key.rho)) τ) ∧
    (∀ k ∈ v.d.task.parties \ G.corrupt, e₂ k = (b₂ k).entry j ∧ e₃ k = (b₃ k).entry j ∧ e₅ k = (b₅ k).entry j) ∧
    ∃ y₁ y₂ y₃ y₄ y₅ y₆, L.map (·.2) = [y₆, y₅, y₄, y₃, y₂, y₁] ∧ y₂.toCoordinator = v.lw j ∧ y₅.entry j = v.lb j ∧ y₆.toCoordinator = v.lz j
theorem lists_true (hG : G.Ok) (ok : v.d.task.Ok) (T : ∀ j ∈ v.d.task.parties \ G.corrupt, Heard o v E b₂ b₃ b₅ j)
    (fw : fit G.point v.d.task.parties v.d.task.f v.lw = some v.cw) (fb : fit G.point v.d.task.parties v.d.task.f v.lb = some v.cb)
    (fz : fit G.point v.d.task.parties v.d.task.f v.lz = some v.cz) : let tot := secretOf v.d.task.parties v.d.task.f E
    v.cw 0 = cut (0, 1536 * v.attempts.length) (signW (o (.a v.key.rho)) v.attempts tot) ∧
    v.cz 0 = ofQ (byAttempt (v.taken (picksAt o v)) 1280 fun τ => nth (signZ (fun τ => (picksAt o v τ).map (·.c)) tot τ)) := by
  intro tot
  set A := o (.a v.key.rho) with hA
  set n : ℕ × ℕ := (0, 1536 * v.attempts.length) with hn
  have T' (j) (hj : j ∈ v.d.task.parties \ G.corrupt) : ∃ pool e₂ e₃ e₅ L c₂ c₃ c₅ gv,
      Six o v.d.task j pool v.attempts v.msg (E j) e₂ e₃ e₅ (b₂ j) (b₃ j) (b₅ j) L c₂ c₃ c₅ gv ∧ pool.key = v.key ∧ pool.A = A ∧
      (∀ τ ∈ v.attempts, pool.on v.attempts τ = v.image A τ) ∧
      (∀ k ∈ v.d.task.parties \ G.corrupt, e₂ k = (b₂ k).entry j ∧ e₃ k = (b₃ k).entry j ∧ e₅ k = (b₅ k).entry j) ∧
      (b₂ j).toCoordinator = v.lw j ∧ (b₅ j).entry j = v.lb j ∧ ∃ y ∈ L.head?, y.2.toCoordinator = v.lz j := by
    obtain ⟨pool, e₂, e₃, e₅, L, c₂, c₃, c₅, gv, S, hk, a₁, a₂, cr, y₁, y₂, y₃, y₄, y₅, y₆, lg, lw, lb, lz⟩ := T j hj
    obtain ⟨-, -, z₁, s₂, z₃, z₄, s₅, s₆, -, hL⟩ := S.rest
    rw [hL] at lg
    simp only [List.map_cons, List.cons.injEq] at lg
    obtain ⟨h₆, h₅, -, -, h₂, -⟩ := lg
    exact ⟨pool, e₂, e₃, e₅, _, c₂, c₃, c₅, gv, S, hk, a₁, a₂, cr, h₂ ▸ lw, h₅ ▸ lb, _, by rw [hL]; rfl, h₆ ▸ lz⟩
  have two (k) (hk : k ∈ v.d.task.parties \ G.corrupt) : b₂ k = (spreadFlight v.d.task n (signW A v.attempts) .other).body (E k) := by
    obtain ⟨pool, _, _, _, _, _, _, _, _, S, -, a, -⟩ := T' k hk
    rw [S.two, a]
  have cw : v.cw 0 = cut n (signW A v.attempts tot) := fit_total hG ok fw ((lin_signW A v.attempts).cut n) fun j hj => by
    obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, lw, -⟩ := T' j hj
    rw [← lw, two j hj]; rfl
  have three (k) (hk : k ∈ v.d.task.parties \ G.corrupt) :
      (b₃ k).entry = fun _ => cat (blocks v.d.task n) (codeword v.d.task.f (v.cw 0) (G.point k)) 0 := by
    obtain ⟨pool, e₂, _, _, _, c₂, _, _, _, S, -, -, -, cr, -⟩ := T' k hk
    rw [S.three, cw, fit_total hG ok S.fit₂ (((lin_signW A v.attempts).cut n).symbols v.d.task.f (G.point k)) fun j hj => by
      rw [(cr j hj).1, two j hj]; exact if_pos (mem_sdiff.1 hk).1]
  have flat (k) (hk : k ∈ v.d.task.parties \ G.corrupt) (j) : (b₅ k).entry j = v.lb k := by
    obtain ⟨_, _, _, _, _, _, _, _, _, S, -, -, -, -, -, lb, -⟩ := T' k hk
    rw [← lb, S.rest.1]
  refine ⟨cw, fit_total hG ok fz (lin_signZs _ _) fun j hj => ?_⟩
  obtain ⟨pool, e₂, e₃, e₅, L, c₂, c₃, c₅, gv, S, hk, a, im, cr, -, -, y, hy, lz⟩ := T' j hj
  have w : (restOf v.d.task n c₃).1 = v.cw 0 := by
    rw [fit_rest (E := E) hG ok S.fit₃ .zero n (v.cw 0) fun k hk => by rw [(cr k hk).2.1, three k hk]; rfl, cw, cut_cut, min_self, min_self]
  have dig : tildes pool v.attempts (v.cw 0) = v.digits A := funext fun τ => by
    rw [Correct.Phase.digits, tildes]
    by_cases hτ : τ ∈ v.attempts
    · rw [im τ hτ]
    · rw [List.idxOf?_eq_none_iff.2 hτ, Option.map_none, Option.map_none]
  have cb : c₅ 0 = v.cb 0 := fit_same hG ok S.fit₅ fb fun k hk => (cr k hk).2.2.trans (flat k hk j)
  have r := S.rest
  rw [w, dig, hk, a, cb] at r
  obtain ⟨-, -, z₁, s₂, z₃, z₄, s₅, s₆, -, rfl⟩ := r
  cases hy
  have live : (v.attempts.filter fun τ => (picksAt o v τ).map (·.c) ≠ none) = v.attempts.filter (picksAt o v · ≠ none) := by
    congr 1; funext τ; simp
  rw [← lz, Correct.Phase.taken, ← live]; rfl
end MoulinMajority.Sealed.Identify
