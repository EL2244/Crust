import Rime.BoundSessions.Proof.Sessions.ShareBoxSignFold
import Rime.BoundSessions.Proof.Sessions.ShareEval
open Common.Hop Rime.BoundSessions.Masked
noncomputable section
namespace Rime.BoundSessions.Share.Box
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Masked (Wraps)
open Rime.BoundSessions.Share.Masked (Req)
variable {ρ : Row} {W : World ρ.n}
abbrev Coins (ρ : Row) := Fin ρ.K → Fin 64 → B 8
abbrev Sent (ρ : Row) := Dig × Fin ρ.K → Fin ρ.n → Option (Vec 5 Fq × Vec 5 Fq)
structure Job (ρ : Row) (W : World ρ.n) where
  (i : Fin ρ.n) (E : PieceSet (Gs ρ W) → Pair) (key : Fin ρ.n → Key) (c : Session ρ W) (x : Fin ρ.K → Pair)
  (p : Fin ρ.K → Option Pick) (X : Dig)
variable (g : Table ρ W) (J : Job ρ W)
def Job.flag (u : Coins ρ) (k : Fin ρ.K) : Bool :=
  ((J.p k).map (·.c)).any fun ch => accept ρ.Z ρ.L ρ.lnMZ ch (shareOf J.E J.i J.c.S) (J.x k) (u k)
def Job.out (k : Fin ρ.K) : Vec 5 Fq := outer J.i J.key J.c.S (g (.s (.mask J.X k)))
def Job.plain (k : Fin ρ.K) (ch : Challenge) : Vec 5 Fq := modq (J.x k).1 + scale ch ((ρ.L : Fq)⁻¹ • modq (shareOf J.E J.i J.c.S).1)
def Job.v (k : Fin ρ.K) : Vec 5 Fq := J.plain k ((J.p k).elim 0 (·.c)) + J.out g k
def Job.rest : Finset (Fin ρ.n) := (J.c.S.1 \ W.C).erase J.i
def Job.share (T : Fin ρ.n → Option (Vec 5 Fq × Vec 5 Fq)) (k : Fin ρ.K) : PMF (Vec 5 Fq) :=
  if ∀ h ∈ J.rest, (T h).isSome then .pure (J.v g k - ∑ h ∈ J.rest, (T h).elim 0 fun y => y.1 - y.2) else unif _
def Job.law (T : Sent ρ) (u : Coins ρ) (k : Fin ρ.K) : PMF (Option (Vec 5 Fq)) :=
  if J.flag u k then (J.share g (T (J.c.ssid, k)) k).map some else .pure none
def Job.put (k : Fin ρ.K) (b : Option (Vec 5 Fq)) (T : Fin ρ.n → Option (Vec 5 Fq × Vec 5 Fq)) :=
  b.elim T fun z => update T J.i (some (z, J.v g k))
def Job.upd (k : Fin ρ.K) (b : Option (Vec 5 Fq)) (K : Kept ρ W) : Kept ρ W := b.elim K fun z =>
  { K.note (.s (.mask J.X k)) (g.value (.s (.mask J.X k))) with
    sent := update K.sent (J.c.ssid, k) (update (K.sent (J.c.ssid, k)) J.i (some (z, J.v g k))) }
def Job.after (z : Fin ρ.K → Option (Vec 5 Fq)) (K : Kept ρ W) : Kept ρ W := foldE ρ.K (J.upd g) z K
theorem Job.after_same (z K) : (J.after g z K).cells = K.cells ∧ (J.after g z K).opened = K.opened ∧
    (J.after g z K).signed = K.signed := by
  have := foldE_same (fun K : Kept ρ W => (K.cells, K.opened, K.signed)) (J.upd g) (fun k b s => by cases b <;> rfl) z K
  simp only [Prod.mk.injEq] at this; exact this
theorem Job.after_here (z K k) : (J.after g z K).sent (J.c.ssid, k) = J.put g k (z k) (K.sent (J.c.ssid, k)) :=
  foldE_one (fun K : Kept ρ W => K.sent (J.c.ssid, k)) (J.upd g) k (J.put g k) (fun k' b s => by
    cases b with
    | none => simp [Job.upd, Job.put]
    | some y =>
      by_cases e : k' = k
      · subst e; simp [Job.upd, Job.put]
      · have : (J.c.ssid, k) ≠ (J.c.ssid, k') := fun h => e (Prod.mk.inj h).2.symm
        simp [Job.upd, e, update_of_ne this]) z K
theorem Job.after_away (z K) {ct} (h : ct ≠ J.c.ssid) (k) : (J.after g z K).sent (ct, k) = K.sent (ct, k) :=
  foldE_same (fun K : Kept ρ W => K.sent (ct, k)) (J.upd g) (fun k' b s => by
    cases b with
    | none => rfl
    | some y =>
      have : (ct, k) ≠ (J.c.ssid, k') := fun e => h (Prod.mk.inj e).1
      simp [Job.upd, update_of_ne this]) z K
theorem ks_then {α β : Type} (p : KS ρ W Low.Ans α) (f : α → KS ρ W Low.Ans β) (K : Kept ρ W) :
    fixed g ((p >>= f) K) = (fixed g (p K)).bind fun r => fixed g (f r.1 r.2) := fixed_bind g (p K) _
theorem fixed_part (a : Tok ρ) (ha : a.x = J.x) (u : Coins ρ) (k : Fin ρ.K) (K : Kept ρ W) :
    fixed g (((J.p k).elim (pure none) fun x => share flat J.i J.E J.key J.c a J.X (u k) k x.c : KS ρ W Low.Ans _) K) =
      (J.law g K.sent u k).map fun b => (b, J.upd g k b K) := by
  unfold Job.law Job.flag
  cases e : J.p k with
  | none => simp only [Option.elim, Option.map_none, Option.any_none, Bool.false_eq_true, if_false, PMF.pure_map]; rfl
  | some x =>
    simp only [Option.elim, Option.map_some, Option.any_some, share, ha]
    split_ifs with h
    · rw [ks_then, ← masked_summed, fixed_look, PMF.pure_bind, PMF.map_comp]
      have l : looked g (.mask J.X k) K = K.note (.s (.mask J.X k)) (g.value (.s (.mask J.X k))) := rfl
      have v : modq (J.x k).1 + scale x.c ((ρ.L : Fq)⁻¹ • modq (shareOf J.E J.i J.c.S).1) +
          outer J.i J.key J.c.S (readAt g K.cells (.mask J.X k)) = J.v g k := by simp only [Job.v, e]; rfl
      simp only [l, v]
      show fixed g (_ >>= _) = _
      simp only [masked, summed]
      rw [fixed_bind, fixed_map, PMF.bind_map]
      unfold Job.share Job.rest
      have t : (K.note (.s (.mask J.X k)) (g.value (.s (.mask J.X k)))).sent = K.sent := rfl
      simp only [t]
      split_ifs with h'
      · simp only [fixed_pure, PMF.pure_bind, PMF.pure_map]; rfl
      · exact congrArg (PMF.bind · _) (PMF.bind_pure _)
    · rw [PMF.pure_map]; rfl
theorem fixed_parts (a : Tok ρ) (ha : a.x = J.x) (u : Coins ρ) (K : Kept ρ W) :
    fixed g ((each ρ.K fun k => (J.p k).elim (pure none) fun x => share flat J.i J.E J.key J.c a J.X (u k) k x.c :
      KS ρ W Low.Ans _) K) = (each ρ.K (J.law g K.sent u)).map fun z => (z, J.after g z K) := by
  refine fixed_each_fold g _ (J.law g K.sent u) (fun _ b => b) (J.upd g) (fun k K' => K'.sent (J.c.ssid, k) = K.sent (J.c.ssid, k))
    (fun k K' h => ?_) (fun k k' b K' ne h => ?_) K fun _ => rfl
  · rw [fixed_part g J a ha]; unfold Job.law; rw [h]
  · cases b with
    | none => exact h
    | some y =>
      have : (J.c.ssid, k) ≠ (J.c.ssid, k') := fun e => ne (Prod.mk.inj e).2
      simp [Job.upd, update_of_ne this, h]

variable (G : Group (Gs ρ W)) (i : Fin ρ.n) (E : PieceSet (Gs ρ W) → Pair) (key : Fin ρ.n → Key) (room : Room) (n : ℕ)
  (u : Dig) (sd : Fin ρ.n → Seed) (off : Option Dig) (a : Tok ρ) (c : Session ρ W) (K : Kept ρ W)
theorem fixed_parts' (p : Fin ρ.K → Option Pick) (X : Dig) (u : Coins ρ) (K : Kept ρ W) :
    fixed g ((each ρ.K fun k => (p k).elim (pure none) fun x => share flat i E key c a X (u k) k x.c : KS ρ W Low.Ans _) K) =
      (each ρ.K (Job.law g ⟨i, E, key, c, a.x, p, X⟩ K.sent u)).map fun z => (z, Job.after g ⟨i, E, key, c, a.x, p, X⟩ z K) :=
  fixed_parts g ⟨i, E, key, c, a.x, p, X⟩ a rfl u K
abbrev padsOf : Fin ρ.n → Wraps ρ := fun h => (padsAt g G c sd K.cells h).2
abbrev picksOf : Fin ρ.K → Option Pick := picksAt g.f G c (∑ h, (padsAt g G c sd K.cells h).2)
abbrev Passes : Prop := ∀ h, (padsAt g G c sd K.cells h).1 = c.commits h
def jobOf : Job ρ W := ⟨i, E, key, c, a.x, picksOf g G sd c K, g (.s (.challenges c.ssid (cts (picksOf g G sd c K))))⟩
def Alike (l : List (Fin ρ.n × Tok ρ × Session ρ W × (Fin ρ.n → Wraps ρ))) (K K' : Kept ρ W) : Prop :=
  K'.cells = K.cells ∧ K'.opened = K.opened ∧ K'.sent = K.sent ∧ K'.signed = l ++ K.signed
theorem left_sign : ∃ K₁ K₂ K₃, Alike [] K K₁ ∧ Alike [(i, a, c, padsOf g G sd c K)] K K₂ ∧ Alike [(i, a, c, padsOf g G sd c K)] K K₃ ∧
    fixed g (step flat G i E key room n (.sign u sd) ⟨off, some ((u, a), some c)⟩ K) =
    if Passes g G sd c K then
      if ∃ k, (picksOf g G sd c K k).isSome then (unif (Coins ρ)).bind fun y =>
        (each ρ.K ((jobOf g G i E key sd a c K).law g K.sent y)).map fun z =>
          ((some z, ⟨off, none⟩, [.answer c.ssid (given (picksOf g G sd c K) z)]), (jobOf g G i E key sd a c K).after g z K₃)
      else .pure ((none, ⟨off, none⟩, []), K₂)
    else .pure ((none, ⟨off, none⟩, []), K₁) := by
  obtain ⟨K₁, g₁, -, e₁⟩ := fixed_pads g summed G c sd K
  obtain ⟨c₁, s₁, o₁, d₁⟩ := g₁.fields
  let K' : Kept ρ W := { K₁ with signed := (i, a, c, padsOf g G sd c K) :: K₁.signed }
  let K₂ := heard g (Masked.picks G call c (∑ h, (padsAt g G c sd K.cells h).2)) K'
  let K₃ := looked g (.challenges c.ssid (cts (picksOf g G sd c K))) K₂
  have a₂ : Alike [(i, a, c, padsOf g G sd c K)] K K₂ := ⟨c₁, o₁, s₁, congrArg (_ :: ·) d₁⟩
  have a₃ : Alike [(i, a, c, padsOf g G sd c K)] K K₃ := a₂
  refine ⟨K₁, K₂, K₃, ⟨c₁, o₁, s₁, d₁⟩, a₂, a₃, ?_⟩
  have ep (pad) : Hop.eval g.f (Masked.picks G call c pad) = picksAt g.f G c pad := eval_picks ..
  simp only [step, if_true]
  rw [ks_then, ← masked_summed, e₁, PMF.pure_bind]
  split_ifs with h h'
  · rw [ks_then]
    show (PMF.pure ((), K')).bind _ = _
    rw [PMF.pure_bind, ks_then, fixed_onF g (fun _ => rfl) (noDraw_picks noDraw_call ..), PMF.pure_bind, ep]
    dsimp only
    rw [if_pos h']
    rw [ks_then, fixed_look, PMF.pure_bind, ks_then]
    show (PMF.bind (PMF.bind _ _) _) = _
    rw [PMF.bind_bind]
    refine congrArg _ (funext fun y => ?_)
    show (PMF.pure (y, K₃)).bind _ = _
    rw [PMF.pure_bind, ks_then, masked_summed]
    have x (cells l) : readAt g cells (.challenges c.ssid l) = g (.s (.challenges c.ssid l)) := rfl
    dsimp only
    rw [x, fixed_parts' g i E key a c, PMF.bind_map, a₃.2.2.1]
    unfold jobOf picksOf
    generalize picksAt g.f G c _ = p
    rfl
  · rw [ks_then]
    show (PMF.pure ((), K')).bind _ = _
    rw [PMF.pure_bind, ks_then, fixed_onF g (fun _ => rfl) (noDraw_picks noDraw_call ..), PMF.pure_bind, ep]
    dsimp only
    rw [if_neg h']
    rfl
  · rfl
end Rime.BoundSessions.Share.Box
