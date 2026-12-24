import MoulinTracked.Signer.Statement.Tie
import Moulin.IdealSigner.Proof.Top
/-! # The game at the nonce of four attempts is Moulin's -/
noncomputable section
namespace MoulinTracked.Signer.Tied
open Common Moulin Classical Function
open IdealSigner (Oracle Caps Output Fresh Attempt)
variable (k : Size)
abbrev St := @State (four k)
def sync (σ : St k) : St k := letI := four k; { σ with drawn := σ.blocks.map fun b => (b.1, ()) }
def up (σ : St k) : IdealSigner.State := letI := four k
  ⟨σ.runs, σ.published, σ.key, σ.blocks.map fun b => ((b.1, k), b.2), σ.log⟩
variable {k}
theorem lookup_key {α : Type} (n : ℕ) (l : List (ℕ × α)) : (l.map fun b => ((b.1, k), b.2)).lookup (n, k) = l.lookup n := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have : ((n, k) == (b.1, k)) = (n == b.1) := by by_cases e : n = b.1 <;> simp [e]
    simp only [List.map_cons, List.lookup, this, ih]
theorem lookup_unit {α : Type} (n : ℕ) (l : List (ℕ × α)) : (l.map fun b => (b.1, ())).lookup n = (l.lookup n).map fun _ => () := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, List.lookup, ih]; cases n == b.1 <;> rfl
theorem up_attempt (σ : St k) (n j) : (up k σ).attempt (n, k) j = @State.attempt (four k) σ n j :=
  congrArg (Option.map _) (lookup_key n _)
theorem up_set (σ : St k) (n j τ) : (up k σ).setAttempt (n, k) j τ = up k (@State.setAttempt (four k) σ n j τ) := by
  simp only [up, IdealSigner.State.setAttempt, State.setAttempt, List.map_map]; congr 1
  refine List.map_congr_left fun b _ => ?_
  by_cases e : b.1 = n <;> simp [e]
theorem sync_set (σ : St k) (n j τ) : @State.setAttempt (four k) (sync k σ) n j τ = sync k (@State.setAttempt (four k) σ n j τ) := by
  simp only [sync, State.setAttempt, List.map_map]; congr 1
  refine List.map_congr_left fun b _ => ?_
  by_cases e : b.1 = n <;> simp [e]
theorem row_four : @row (four k) = k.row := rfl

theorem lazy_congr {α β : Type} {f g : α → Prog Oracle Oracle.Answer β} (h : ∀ a T, lazy Oracle.law (f a) T = lazy Oracle.law (g a) T)
    (q : Prog Oracle Oracle.Answer α) : ∀ T, lazy Oracle.law (q >>= f) T = lazy Oracle.law (q >>= g) T := by
  induction q with
  | ret a => exact h a
  | draw p r ih => exact fun T => congrArg p.bind (funext fun b => ih b T)
  | ask z r ih =>
    intro T
    show lazy _ (.ask z fun v => r v >>= f) T = lazy _ (.ask z fun v => r v >>= g) T
    simp only [lazy]
    split
    exacts [ih _ T, congrArg _ (funext fun v => ih v _)]
theorem both {β : Type} {s : Pair} (q : Prog Oracle Oracle.Answer (β × St k)) {a b} (ha : a = (fun r => (r.1, sync k r.2)) <$> q)
    (hb : b = (fun r => (r.1, up k r.2)) <$> q) {F : β × Pair × St k → Prog Oracle Oracle.Answer Bool}
    {G : β × Pair × IdealSigner.State → Prog Oracle Oracle.Answer Bool}
    (h : ∀ r σ T, lazy Oracle.law (F (r, s, sync k σ)) T = lazy Oracle.law (G (r, s, up k σ)) T) (T) :
    lazy Oracle.law (((fun y => (y.1, s, y.2)) <$> a) >>= F) T = lazy Oracle.law (((fun y => (y.1, s, y.2)) <$> b) >>= G) T := by
  simp only [ha, hb, bind_map_left]
  exact lazy_congr (fun r => h r.1 r.2) q T
variable (C : Caps) (s : Pair) (new : Fresh)
abbrev hostH := letI := four k; fun (x : Call) (σ : Pair × State) => (fun y => (y.1, σ.1, y.2)) <$> answer C σ.1 x σ.2
abbrev hostS := fun (x : IdealSigner.Call) (σ : Pair × IdealSigner.State) => (fun y => (y.1, σ.1, y.2)) <$> IdealSigner.answer C σ.1 x σ.2
theorem play (p : Prog IdealSigner.Call IdealSigner.Call.Reply Output) : ∀ (σ : St k) T,
    lazy Oracle.law ((p.via (drawFirst k)).serve (hostH C) (s, sync k σ) >>= fun r => @wins (four k) _ _ (call <| Oracle.hash ·) new r.1 r.2.2) T =
    lazy Oracle.law ((p.via (resize k)).serve (hostS C) (s, up k σ) >>= fun r => IdealSigner.wins (call <| Oracle.hash ·) new r.1 r.2.2) T := by
  letI := four k
  induction p with
  | ret a => exact fun σ T => rfl
  | draw q r ih => exact fun σ T => congrArg q.bind (funext fun b => ih b σ T)
  | ask x r ih =>
    intro σ T
    have go {β : Type} {a : Prog Oracle Oracle.Answer (β × Pair × St k)} {b : Prog Oracle Oracle.Answer (β × Pair × IdealSigner.State)}
        {F F' G G'} (h : lazy Oracle.law (a >>= fun y => F y >>= F') T = lazy Oracle.law (b >>= fun y => G y >>= G') T) :
        lazy (α := Bool) Oracle.law ((a >>= F : Prog _ _ (Output × Pair × St k)) >>= F') T =
          lazy Oracle.law ((b >>= G : Prog _ _ (Output × Pair × IdealSigner.State)) >>= G') T := by
      rwa [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
    cases x with
    | oracle z => exact go (both (answer C s (.oracle z) σ) (by simp only [answer, Functor.map_map]) (by
        simp only [answer, IdealSigner.answer, Functor.map_map]) ih T)
    | mask n sid =>
      refine go (both (answer C s (.mask n sid) σ) ?_ ?_ ih T) <;> simp only [answer, IdealSigner.answer] <;>
        exact (if_congr Iff.rfl (by simp only [_root_.map_bind, map_pure]; rfl) (by rfl)).trans (apply_ite ..).symm
    | seed n =>
      refine go (both (answer C s (.seed n) σ) ?_ ?_ ih T) <;> simp only [answer, IdealSigner.answer, sync, up] <;>
        rcases σ.runs.lookup n with _ | ⟨_, _ | _, _⟩ <;> rfl
    | sums n =>
      refine go (both (answer C s (.sums n) σ) ?_ ?_ ih T) <;> simp only [answer, IdealSigner.answer, sync, up] <;>
        rcases σ.runs.lookup n with _ | ⟨_, _ | _, _ | _⟩ <;> rfl
    | publish =>
      obtain ⟨runs, b, key, blocks, log, drawn⟩ := σ
      refine go (both (answer C s .publish ⟨runs, b, key, blocks, log, drawn⟩) ?_ ?_ ih T) <;>
        simp only [answer, IdealSigner.answer, sync, up] <;> rcases runs.lookup 0 with _ | ⟨_, _ | _, _⟩ <;> cases b <;> rfl
    | commit no j msg rest pub =>
      refine go (both (answer C s (.commit no.1 j msg rest pub) σ) ?_ ?_ ih T)
      · simp only [answer, show (sync k σ).key = σ.key from rfl, show (sync k σ).attempt no.1 j = σ.attempt no.1 j from rfl,
          show (sync k σ).log = σ.log from rfl, sync_set]
        rcases σ.key with _ | ⟨pk, t⟩ <;> rcases σ.attempt no.1 j with _ | ⟨_, _, _, _, _, _, _ | _ | _ | _⟩ <;> try rfl
        dsimp only; split_ifs
        · simp only [_root_.map_bind, map_pure]; rfl
        · rfl
      · simp only [answer, IdealSigner.answer, show (up k σ).key = σ.key from rfl, up_attempt, show (up k σ).log = σ.log from rfl, up_set]
        rcases σ.key with _ | ⟨pk, t⟩ <;> rcases σ.attempt no.1 j with _ | ⟨_, _, _, _, _, _, _ | _ | _ | _⟩ <;> try rfl
        dsimp only; split_ifs
        · simp only [_root_.map_bind, map_pure]; rfl
        · rfl
    | test no j c =>
      refine go (both (answer C s (.test no.1 j c) σ) ?_ ?_ ih T) <;>
        simp only [answer, IdealSigner.answer, show (sync k σ).attempt no.1 j = σ.attempt no.1 j from rfl, sync_set, up_attempt, up_set] <;>
        rcases σ.attempt no.1 j with _ | ⟨_, _, _, _, _, _, _ | _ | _ | _⟩ <;> rfl
    | release no j =>
      refine go (both (answer C s (.release no.1 j) σ) ?_ ?_ ih T) <;>
        simp only [answer, IdealSigner.answer, show (sync k σ).attempt no.1 j = σ.attempt no.1 j from rfl, sync_set, up_attempt, up_set] <;>
        rcases σ.attempt no.1 j with _ | ⟨_, _, _, _, _, _, _ | _ | ⟨_ | p, c, v⟩ | _⟩ <;> try rfl
      all_goals (dsimp only; by_cases h : p.c = c <;> simp only [h, if_true, if_false] <;> rfl)
    | block no a =>
      have mk : (up k σ).Makes C (no.1, k) ↔ σ.Makes C no.1 := by
        simp only [IdealSigner.State.Makes, State.Makes, up, List.length_map]
        exact and_congr_right' (and_congr_left' (by rw [← lookup_key (k := k)]))
      have dr : (sync k σ).Draws C no.1 ↔ σ.Makes C no.1 := by
        simp only [State.Draws, State.Makes, sync, List.length_map]
        exact and_congr_right' (and_congr_left' ((congrArg (· = none) (lookup_unit ..)).to_iff.trans Option.map_eq_none_iff))
      let σ₁ : St k := if σ.Makes C no.1 then { sync k σ with drawn := (sync k σ).drawn ++ [(no.1, ())] } else sync k σ
      have first (F : Option Unit × Pair × St k → Prog Oracle Oracle.Answer Bool) (hF : ∀ a b y, F (a, y) = F (b, y)) :
          lazy Oracle.law (hostH C (.draw no.1) (s, sync k σ) >>= F) T = lazy Oracle.law (F (none, s, σ₁)) T := by
        simp only [hostH, answer, dr, σ₁]
        split_ifs
        · refine (congrArg (unif Unit).bind (funext fun p => ?_)).trans (PMF.bind_const ..)
          exact congrArg (lazy Oracle.law · T) (hF ..)
        · rfl
      let q : Prog Oracle Oracle.Answer (Option (Fin 4 → Pair) × St k) := if σ.Makes C no.1 then do
          let (β, u) ← sample (unif (Block × (Fin 4 → Coin × Fp))); let d ← sample (each 4 fun _ => k.dither)
          let τ (j : Fin 4) := Attempt.make k (β.nonce j) (u j).1.E (u j).2 (a j) (d j)
          pure (some fun j => (τ j).e, { σ with blocks := σ.blocks ++ [(no.1, τ)] })
        else pure (none, σ)
      have ha : answer C s (.block no.1 a) σ₁ = (fun r => (r.1, sync k r.2)) <$> q := by
        by_cases h : σ.Makes C no.1
        · have l : σ₁.drawn.lookup no.1 = some () := by
            simp [σ₁, h, sync, List.lookup_append]; rfl
          have m : σ₁.Makes C no.1 := by simp only [σ₁, if_pos h]; exact h
          simp only [answer, l, if_pos m, q, if_pos h, _root_.map_bind, map_pure]
          simp only [σ₁, if_pos h, sync, List.map_append]; rfl
        · have m : ¬ (sync k σ).Makes C no.1 := h
          simp only [answer, σ₁, q, if_neg h, if_neg m]
          split <;> rfl
      have hb : IdealSigner.answer C s (.block (no.1, k) a) (up k σ) = (fun r => (r.1, up k r.2)) <$> q := by
        simp only [IdealSigner.answer, mk, q]
        split_ifs
        · simp only [_root_.map_bind, map_pure, up, List.map_append]; rfl
        · rfl
      have := go (F := fun y => ((r y.1).via (drawFirst k)).serve (hostH C) y.2) (G := fun y => ((r y.1).via (resize k)).serve (hostS C) y.2)
        (both q ha hb ih T)
      refine Eq.trans ?_ this
      show lazy _ ((hostH C (.draw no.1) (s, sync k σ) >>= _) >>= _) T = _
      rw [LawfulMonad.bind_assoc]
      exact first _ fun _ _ _ => rfl
end MoulinTracked.Signer.Tied
namespace MoulinTracked.Signer
open Common Moulin
theorem tie : Tie := fun k C new A => by
  unfold game IdealSigner.game
  rw [Hop.chance_on, Hop.chance_on]
  refine congrArg (fun x : PMF Bool => (x true).toReal) ?_
  simp only [Hop.play, bind_map_left]
  exact Tied.lazy_congr (fun s => Tied.play C s new (A ()) (@State.empty (four k))) _ _
end MoulinTracked.Signer
