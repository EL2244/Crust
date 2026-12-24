import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemChain
/-! # The key that the solver gets, and logged queries -/
noncomputable section
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.OnBytes.Code.Solver
attribute [local instance] Bad.none
open Classical Function Common Cost Cost.Val Moulin.Proof
open Cost.Data (code)
open MoulinMajority.Counted (Prices Forgery.steps)
open MoulinMajority.Counted.Join.Keyed (Top)
open MoulinMajority.Counted.Programs (Sim.lands)
open MoulinMajority.Counted.Forgery (Tolls)
open Counted (Call chunk)
open Counted.Kem (Asked Call.passes)
variable {G : Setup} {k : Kit G} {p : Party G × Party G} {E : Library}

instance : Inj (ManyKeys.Ask Unit) := ⟨by
  rintro (_ | ⟨_, c⟩) (_ | ⟨_, d⟩) h
  · rfl
  · cases (Val.pair.inj h).1
  · cases (Val.pair.inj h).1
  · exact congrArg _ (Inj.out (α := Bytes) (Val.pair.inj h).2)⟩
abbrev clipCode : Code := .ite (ap .shr .id (.num 32769)) (.num 1) .id
theorem ev_clip (y : Unit → Bytes) (h : (code y).size ≤ 2 ^ 16) : Ev E (code y) (clip y) shortKey clipCode (2 ^ 17) := by
  have e : run E (ap .shr .id (.num 32769)) (code y) = pure (num (Cost.pack (y ()) / 2 ^ 32769), _) := rfl
  have b : Nat.size 32769 = 16 := by decide +kernel
  change (Cost.pack (y ())).size + 1 ≤ _ at h
  unfold clip
  split_ifs with u
  · rw [(MoulinMajority.Counted.Programs.Part.short_iff _).2 u] at e
    exact ⟨_, _, run_else e rfl, ⟨rfl, u⟩, by simp only [Val.fst, Val.snd, Val.nat, code, Cost.pack, b] at h ⊢; omega⟩
  · exact ⟨_, _, run_then e (fun q => u ((MoulinMajority.Counted.Programs.Part.short_iff _).1 (num.inj q))) rfl, ⟨rfl, Nat.zero_le _⟩,
      by simp only [Val.fst, Val.snd, Val.nat, code, Cost.pack, b, Nat.size_one] at h ⊢; omega⟩
abbrev blankCode : Code := ap .shl (.num 1) (.num (8 * 2048))
theorem ev_zeros (v : Val) {n : ℕ} (h : (8 * n).size < 16) : Ev E v (fun _ => 0 : Fin n → Fin 256) (sized (8 * n + 2)) (ap .shl (.num 1) (.num (8 * n))) (8 * n + 64) := by
  refine (((ev_num (E := E) (v := v) 1 2).shl (ev_num (8 * n) 16 h) le_rfl).as fun _ q => ⟨q.1.trans ?_, q.2.trans (by omega)⟩).le (by omega)
  refine (congrArg num (Nat.zero_add _).symm).trans ((MoulinMajority.Counted.Programs.Code.code_bytes (Nat.two_pow_pos _)).symm.trans (congrArg code ?_))
  exact funext fun _ => Fin.ext (by simp)
theorem ev_blank (v : Val) (i : ℕ) : Ev E v (chunk i 0) (sized (2 ^ 15)) blankCode (2 ^ 15) := by
  rw [show chunk i 0 = fun _ => 0 from funext fun _ => by simp [chunk, Moulin.Engine.nth]]
  exact (ev_zeros v (by decide +kernel)).mono (fun _ => sized_le (by decide)) (by decide)

/-- Logged queries as the calls of a layer. -/
@[reducible] def peeking (ν : (z : KemZ) → PMF (KemV z)) : Layer Unit (fun _ : Bytes × Bytes × Fin (2 ^ 14) => Counted.Chunk) Unit Unit Asked Unit :=
  ⟨Keys G, KemZ, KemV, ν, fun _ => pure ((), { seeds := 0 }, [], [], false), fun x => peek ringK x.1 x.2.1 x.2.2,
    fun _ _ => pure ()⟩
/-- The code that counts a logged query and answers it by a. -/
def logCode (a : Code) : Code := .comp (.pair (.comp .fst .snd) (.pair (.comp .fst (.comp .snd .fst)) (.comp .snd .snd)))
  (.pair .id (.comp (Reduction.limited' ⟨.id, .id, a, .id⟩ (2 ^ 280) blankCode).host (.pair .fst (.comp .snd .snd))))
abbrev upper (k : Kit G) (M d₁ d₃ d₄) := (((wireL k M d₁).comp (vault false (Party G → Bytes) Win)).comp (coreL M d₃)).comp (safeL k M d₄)
theorem logs {a g M d₁ d₃ d₄} {S : ℕ → Rep (upper k M d₁ d₃ d₄).σ} {S' : ℕ → ℕ → Rep (Keys G)} [Tolls E g] (h : Peeks E (2 ^ 280) S' a) (key y i) {j s t} (hS : twice' S (counting' (2 ^ 280) S') j s t) :
    let z : Call G := .prf key (label "pair") y i
    Sim 0 (Port.low E Asked (2 ^ 14) kemAt kemOf) (fun (r : Counted.Chunk × (upper k M d₁ d₃ d₄).σ × ℕ × Keys G) (w : Val × ℕ) g' => sized (2 ^ 15) r.1 w.1.fst ∧
      ∃ j', twice' S (counting' (2 ^ 280) S') j' r.2 w.1.snd ∧ w.2 + (code z).size + g' + j' ≤ logSteps g (code z).size + 340 + j)
      (logged k p M d₁ d₃ d₄ z s) (run E (logCode a) (pair (code z) t)) := by
  intro z
  let size (x : Bytes × Bytes × Fin (2 ^ 14)) := (code (Call.prf (G := G) x.1 (label "pair") x.2.1 x.2.2)).size
  have le (ℓ) : ℓ + 2 ^ 15 ≤ logSteps g ℓ := by unfold logSteps; omega
  have C : CertTo' E 0 ⟨.id, .id, a, .id⟩ (fun _ => false) (2 ^ 280) (peeking (G := G) (chain k p M d₁ d₃ d₄).ν)
      ⟨fun x u => u = .inl (code (Call.prf (G := G) x.1 (label "pair") x.2.1 x.2.2)), fun _ => sized (2 ^ 15), fun x => logSteps g (size x) - size x⟩
      (Port.low E Asked (2 ^ 14) kemAt kemOf) S' never never never never 0 (fun _ => 0) fun _ => 0 :=
    ⟨fun _ _ => False.elim, fun _ _ _ _ _ _ _ => nofun, fun j hj x _ s t c _ e u => Sum.inl.inj e ▸
      (h g _ _ _ _ ringK (fun x => ⟨.inr x, id, rfl, fun _ => rfl, (LawfulFunctor.id_map _).symm⟩) j hj c s t x.1 x.2.1 x.2.2 u).mono
        fun _ _ _ ⟨a, c', b, d⟩ => ⟨a, c', b, by have := le (size x); simp only [size] at *; omega⟩, fun _ _ _ _ _ _ _ => False.elim⟩
  obtain ⟨j₁, j₂, rfl, h₁, h₂⟩ := hS
  have H := (C.limited (d := fun x => chunk x.2.2 0) (c := blankCode) fun x v _ _ => (ev_blank v _).le (by have := le (size x); simp only; omega)).host
    (key, y, i) _ s.2 t.snd j₂ nofun rfl h₂
  have e {α γ c} {d : Decidable c} (f : α → γ) {q q' : Prog (ManyKeys.Ask Unit ⊕ KemZ) (Two Asked KemV) α} : f <$> @ite _ c d q q' = @ite _ c d (f <$> q) (f <$> q') :=
    apply_ite (f <$> ·) ..
  rw [show logged k p M d₁ d₃ d₄ z s = (fun r => (r.1, s.1, r.2)) <$>
    (limited' (peeking (G := G) (chain k p M d₁ d₃ d₄).ν) (fun _ => false) (2 ^ 280) fun x => chunk x.2.2 0).host (key, y, i) s.2 from
    .symm ((e _).trans (if_congr Iff.rfl (bind_bind _ _ _) rfl))]
  refine ((H.right' _).right' _).map _ _ ?_
  rintro r _ g' ⟨_, ⟨w, ⟨a, j', b, d⟩, rfl⟩, rfl⟩
  have := le (size (key, y, i))
  exact ⟨a, j₁ + j', ⟨j₁, j', rfl, h₁, b⟩, by simp only [z, size, Nat.size_pow] at *; omega⟩
end MoulinMajority.Adaptive.OnBytes.Code.Solver
