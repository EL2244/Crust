import Potluck.Quantum.SignWorld
/-! The guarded game with the values of `ρ` taken from a table, which has `n` entries for each digest. -/
namespace Faest.Quantum.Sign
open Prog hiding pure bind
open Single.Detach (body q3 Det Other det_body det_digest det_finish det_preSign det_verify)
open Ctx (tg hasTag)
variable {C : Ctx} {d : Nat} {α : Type}

namespace Rho

structure Tab (C : Ctx) where
  live : Live C := {}
  log : List (Bits × C.Mu) := []
  tb : List (Req C × Option (Signature C.P)) := []

def clashes (l : List (Bits × C.Mu)) (msg : Bits) (mu : C.Mu) : Bool := l.any fun e => e.2 == mu && e.1 != msg
def cnt (l : List (Bits × C.Mu)) (mu : C.Mu) : Nat := l.countP (·.2 == mu)

def slot (n : Nat) (l : List (Bits × C.Mu)) (msg : Bits) (mu : C.Mu) : Option (Fin n) :=
  if h : clashes l msg mu = false ∧ cnt l mu < n then some ⟨_, h.2⟩ else none

variable (strong : Bool) (k : C.Key) (pk : PK C.P) (ss : List (Session C)) {n : Nat}

def reply (g : Req C → Prog C.O (Coin C)) (msg : Bits) (x : Req C) (s : Tab C) : Prog C.O (Option (Signature C.P) × Tab C) :=
  match s.tb.lookup x with
  | some σ => .pure (σ, { s with log := (msg, x.1) :: s.log })
  | none => (g x).bind fun c => (through s.live (body k pk x.1 c.1 c.2)).bind fun σ =>
    .pure (σ, ⟨{ s.live with signed := (msg, σ) :: s.live.signed }, (msg, x.1) :: s.log, (x, σ) :: s.tb⟩)

def tabled (g : Req C → Prog C.O (Coin C)) (ω : C.Mu × Fin n → C.Key) : Run C d → Tab C → QProg C.O C.P.M d Bool
  | .pure a, s => .ofProg (wins C strong pk (a, s.live))
  | .unif j f, s => .unif j fun i => tabled g ω (f i) s
  | .gate U h f, s => .gate U h (tabled g ω f s)
  | .measure b f, s => .measure b fun r => tabled g ω (f r) s
  | .qquery x put hk f, s => .qquery x (fun y w => put ((s.live.prog.lookup (x w)).getD y) w)
      (fun y w => ⟨(hk _ w).1, by simp only [(hk _ w).1, (hk _ w).2]⟩) (tabled g ω f s)
  | .query (.sign msg _) f, s => (QProg.ofProg (C.digest pk msg)).bind fun mu =>
    match slot n s.log msg mu with
    | none => .pure false
    | some i => (QProg.ofProg (reply k pk g msg (mu, ω (mu, i)) s)).bind fun r => tabled g ω (f r.1) r.2
  | .query (.ro x) f, s => (QProg.ofProg (oracles C pk ss (.ro x) s.live)).bind fun r => tabled g ω (f r.1) { s with live := r.2 }
  | .query .pre f, s => (QProg.ofProg (oracles C pk ss .pre s.live)).bind fun r => tabled g ω (f r.1) { s with live := r.2 }
  | .query (.fin j msg) f, s =>
    (QProg.ofProg (oracles C pk ss (.fin j msg) s.live)).bind fun r => tabled g ω (f r.1) { s with live := r.2 }

variable (H : Fn C.P.M)

noncomputable def val' (g : Req C → Prog C.O (Coin C)) (ω : C.Mu × Fin n → C.Key) (p : Run C d) (s : Tab C) (ψ : QState d) : Rat :=
  (tabled strong k pk ss g ω p s).runK H ψ fun b χ => b2r b * qnorm χ

theorem val_sign (g) (ω : C.Mu × Fin n → C.Key) (msg ρ) (f : _ → Run C d) (s ψ) :
    val' strong k pk ss H g ω (.query (.sign msg ρ) f) s ψ = (slot n s.log msg (muOf pk H msg)).elim 0 fun i =>
      (reply k pk g msg (muOf pk H msg, ω (muOf pk H msg, i)) s).ev H fun r => val' strong k pk ss H g ω (f r.1) r.2 ψ := by
  simp only [val', tabled, runK_ofProg_bind, ev_digest]
  cases slot n s.log msg (muOf pk H msg) with
  | none => exact Rat.zero_mul _
  | some i => exact runK_ofProg_bind ..

theorem val_unif (g) (ω : C.Mu × Fin n → C.Key) (j) (f : _ → Run C d) (s ψ) :
    val' strong k pk ss H g ω (.unif j f) s ψ = avg fun i => val' strong k pk ss H g ω (f i) s ψ := rfl

theorem val_measure (g) (ω : C.Mu × Fin n → C.Key) (b) (f : _ → Run C d) (s ψ) : val' strong k pk ss H g ω (.measure b f) s ψ =
    val' strong k pk ss H g ω (f true) s (cut b true ψ) + val' strong k pk ss H g ω (f false) s (cut b false ψ) := rfl

theorem val_other (g) (ω : C.Mu × Fin n → C.Key) {q : C.PreQ} (h : q.isSign = false) (f : _ → Run C d) (s ψ) :
    val' strong k pk ss H g ω (.query q f) s ψ =
      (oracles C pk ss q s.live).ev H fun r => val' strong k pk ss H g ω (f r.1) { s with live := r.2 } ψ := by
  cases q with
  | sign => cases h
  | _ => exact runK_ofProg_bind ..

theorem ev_reply (g msg x) (s : Tab C) (F) : (reply k pk g msg x s).ev H F = (s.tb.lookup x).elim
    ((g x).ev H fun c => (through s.live (body k pk x.1 c.1 c.2)).ev H fun σ =>
      F (σ, ⟨{ s.live with signed := (msg, σ) :: s.live.signed }, (msg, x.1) :: s.log, (x, σ) :: s.tb⟩))
    fun σ => F (σ, { s with log := (msg, x.1) :: s.log }) := by
  unfold reply; cases s.tb.lookup x
  · simp only [ev_bind, ev_pure, Option.elim]
  · rfl

theorem slot_some {l : List (Bits × C.Mu)} {msg mu} {i : Fin n} (h : slot n l msg mu = some i) :
    clashes l msg mu = false ∧ i.val = cnt l mu := by
  unfold slot at h; split at h <;> cases h
  exact ⟨‹_ ∧ _›.1, rfl⟩

theorem cnt_cons (l : List (Bits × C.Mu)) (msg mu mu') : cnt ((msg, mu) :: l) mu' = cnt l mu' + if mu = mu' then 1 else 0 := by
  simp [cnt, List.countP_cons]

/-- The run reads only entries that are still ahead, and coins of pairs that are not in memory. -/
theorem future {g g'} {ω ω' : C.Mu × Fin n → C.Key} (p : Run C d) (s : Tab C) (ψ)
    (h : ∀ i, cnt s.log i.1 ≤ i.2.val → ω i = ω' i)
    (hg : ∀ i, s.tb.lookup (i.1, ω i) = none → ∀ F, (g (i.1, ω i)).ev H F = (g' (i.1, ω i)).ev H F) :
    val' strong k pk ss H g ω p s ψ = val' strong k pk ss H g' ω' p s ψ := by
  induction p generalizing s ψ with
  | pure a => rfl
  | unif j f ih => exact avg_congr fun i => ih i s ψ h hg
  | gate U _ f ih => exact ih s _ h hg
  | measure b f ih => rw [val_measure, val_measure, ih true s _ h hg, ih false s _ h hg]
  | qquery x put _ f ih => exact ih s _ h hg
  | query q f ih =>
    cases q with
    | sign msg ρ =>
      rw [val_sign, val_sign]
      cases e : slot n s.log msg (muOf pk H msg) with
      | none => rfl
      | some i =>
        have h' : ∀ j : C.Mu × Fin n, cnt ((msg, muOf pk H msg) :: s.log) j.1 ≤ j.2.val → ω j = ω' j := fun j hj =>
          h j (by rw [cnt_cons] at hj; omega)
        simp only [Option.elim, ev_reply, ← h (muOf pk H msg, i) (Nat.le_of_eq (slot_some e).2.symm)]
        cases e' : s.tb.lookup (muOf pk H msg, ω (muOf pk H msg, i)) with
        | some σ => exact ih _ _ ψ h' hg
        | none =>
          dsimp only
          rw [hg (muOf pk H msg, i) e']
          refine congrArg _ (funext fun c => congrArg _ (funext fun σ => ih _ _ ψ h' fun j hj => hg j ?_))
          by_cases z : (j.1, ω j) = (muOf pk H msg, ω (muOf pk H msg, i))
          · rw [z]; exact e'
          · rwa [H3.lk_ne z] at hj
    | _ => rw [val_other (h := rfl), val_other (h := rfl)]; exact congrArg _ (funext fun r => ih r.1 _ ψ h hg)

def priv (T : Req C → C.Ans) (x : Req C) : Prog C.O (Coin C) := fromSeed x (T x)

attribute [local irreducible] Single.Detach.body avg in
/-- Each pair is used once, so fresh answers are a private random function. -/
theorem lazy' (ω : C.Mu × Fin n → C.Key) (p : Run C d) (s : Tab C) (ψ) :
    val' strong k pk ss H seeded ω p s ψ = avg fun T => val' strong k pk ss H (priv T) ω p s ψ := by
  induction p generalizing s ψ with
  | pure a => exact (avg_const _).symm
  | unif j f ih => exact (avg_congr fun i => ih i s ψ).trans (avg_comm _)
  | gate U _ f ih => exact ih s _
  | measure b f ih => simp only [val_measure, avg_add, ih]
  | qquery x put _ f ih => exact ih s _
  | query q f ih =>
    cases q with
    | sign msg ρ =>
      simp only [val_sign]
      cases slot n s.log msg (muOf pk H msg) with
      | none => exact (avg_const _).symm
      | some i =>
        simp only [Option.elim, ev_reply]
        generalize (muOf pk H msg, ω (muOf pk H msg, i)) = x
        cases s.tb.lookup x with
        | some σ => exact ih ..
        | none =>
          dsimp only
          simp only [seeded, ev_bind, ev_bits, ih, ev_avg]
          refine Eq.trans ?_ (avg_upd x _).symm
          refine avg_congr fun T => avg_congr fun a => ?_
          rw [show priv (upd T x a) x = fromSeed x a by rw [priv, upd_same]]
          refine congrArg _ (funext fun c => congrArg _ (funext fun σ => future strong k pk ss H _ _ ψ (fun _ _ => rfl) fun j hj F => ?_))
          rw [priv, priv, upd_ne]
          intro z; rw [z, List.lookup_cons_self] at hj; cases hj
    | _ => rw [val_other (h := rfl), avg_congr fun T => val_other (h := rfl) .., ← ev_avg]; exact congrArg _ (funext fun r => ih r.1 _ ψ)

end Rho
end Faest.Quantum.Sign
