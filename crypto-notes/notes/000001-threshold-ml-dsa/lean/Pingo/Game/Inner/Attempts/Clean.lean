import Pingo.Game.Inner.Base

/-! # Pingo: the game on attempts in a plain form

An attempt holds, for each signer that has opened, its nonce and the distribution of its score at each challenge. Steering is one
call of `steer`, without the cap that the key-only game puts on such calls. The counts `N.a` and `N.s` are tested as in `route`. -/
noncomputable section
namespace JointTest.Test
open Common Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal
variable (T : Test)

/-- An attempt in the plain form. -/
structure Clean extends T.Seen where
  nonce : T.Member → Pair := fun _ => 0
  law : T.Member → Chal → PMF ℤ := fun _ _ => pure 0
  score : T.Member → ℤ := fun _ => 0
/-- The draw of a nonce with the distributions of the score. -/
abbrev Drawer := T.Team → T.Member → T.Twist → PMF ((Chal → PMF ℤ) × Pair)
variable {T} in
def Clean.opened (A : Mat) (z : T.Clean) (i : T.Member) (d : (Chal → PMF ℤ) × Pair) : T.Clean :=
  { z with images := update z.images i (some (image A d.2)), nonce := update z.nonce i d.2, law := update z.law i d.1 }
variable {T} in
def Act.msgs : T.Act → List Bytes | .last _ _ msg _ => [msg] | _ => []
/-- The attempts, the number of releases and the messages. -/
abbrev Core := (ℕ → Option T.Clean) × ℕ × List Bytes
variable (N : Counts) (k : Key) (dr : T.Drawer)
/-- One allowed call on a started attempt. -/
def cleanAct : (x : T.Act) → T.Clean → P (x.Reply × T.Clean)
  | .start _, z => pure ((), z)
  | .toss e, z => (fun ω => (some ω, { z with tossed := some (e, ω) })) <$> sample (T.toss z.team)
  | .draw i tw, z => (fun d => (some (image k.1.2 d.2), z.opened k.1.2 i d)) <$> sample (dr z.team i tw)
  | .last i tw msg shift, z => do
    let d ← sample (dr z.team i tw)
    let p ← Pingo.steer T.rules k.pub (← digest call k.pub.pk msg) (cells (image k.1.2 d.2) + shift)
    pure (some (image k.1.2 d.2), { z.opened k.1.2 i d with closed := some (p.map (·.c), z.Others i (z.images · ≠ none)) })
  | .score i c, z => do
    let n ← sample (z.law i c)
    let z' := { z with scored := update z.scored i (some c), score := update z.score i n }
    if z.Others i (z.scored · ≠ none) then
      (fun E => (some (E.1 + ∑ j ∈ T.crew z.team, z'.score j), { z' with shown := some (E.1 + ∑ j ∈ T.crew z.team, z'.score j) })) <$>
        sample T.coin
    else pure (none, z')
  | .release _, z => pure (some (∑ j ∈ T.crew z.team, z.nonce j + shifted ((z.closed.bind (·.1)).getD 0) k.2), { z with released := True })
/-- All calls. -/
def cleanHost : (x : Bytes ⊕ T.Call) → T.Core → P (Two (fun _ => Out) T.Reply x × T.Core)
  | .inl y, s => (·, s) <$> call y
  | .inr (.inl _), s => pure (k.pub, s)
  | .inr (.inr (a, x)), s => match s.1 a with
    | none => pure (x.refuse, (match x with | .start A => if a < N.a then update s.1 a (some { team := A }) else s.1 | _ => s.1), s.2)
    | some z => if z.Allows x ∧ (x.isRelease → s.2.1 < N.s) then
        (fun r => (r.1, update s.1 a (some r.2), s.2.1 + x.isRelease.toNat, x.msgs ++ s.2.2)) <$> T.cleanAct k dr x z
      else pure (x.refuse, s)
/-- The host with the table of the hash. -/
def cleanAt : (x : Bytes ⊕ T.Call) → T.Core × Pingo.Game.Fips → PMF (Two (fun _ => Out) T.Reply x × T.Core × Pingo.Game.Fips) :=
  under (ro fun _ => unif Out) (T.cleanHost N k dr)
/-- The chance that the forgery `r` is accepted on a message outside `l`. -/
def won (k : Key) (r : Bytes × Sig) (l : List Bytes) (t : Pingo.Game.Fips) : ℝ≥0∞ :=
  mean (lawWith (ro fun _ => unif Out) (accepts call 55 k.pub.pk r.1 r.2) t) fun v => ind (v.1 ∧ r.1 ∉ l)
abbrev Forger := Prog (Bytes ⊕ T.Call) (Two (fun _ => Out) T.Reply) (Bytes × Sig)
def cleanWin (A : T.Forger) : ℝ≥0∞ :=
  mean (lawWith (T.cleanAt N k dr) A ((fun _ => none, 0, []), fun _ => none)) fun r => won k r.1 r.2.1.2.2 r.2.2
/-- The chance of a win in the game on attempts, for a fixed key. -/
def realWin (κ : T.Known) (A : T.Forger) : ℝ≥0∞ :=
  mean (lawWith (under (ro fun _ => unif Out) (hostAll (T.signer κ (T.seen κ) N (pure k)) ⟨N.a, 64, 0⟩ k)) A
    (((fun _ => none, 0), []), fun _ => none)) fun r => won k r.1 r.2.1.2 r.2.2
theorem forgery_eq (deal : PMF (T.Known × Pair)) (A : T.Player (Bytes × Sig)) : T.forgery N deal A =
    (mean (unif (Rho × Mat)) fun a => mean deal fun d => T.realWin N (a, d.2) d.1 (A (T.seen d.1))).toReal := by
  rw [forgery, Pingo.Game.pr_eq]
  simp only [play, bind_assoc, mean_lawWith_sample_seq, pure_bind]
  simp only [mean_lawWith_seq, mean_lawWith_serve, mean_lawWith_pure]
  rfl
/-- Nonce and score have the joint distribution of the game, at each challenge. -/
def Draws (κ : T.Known) : Prop := ∀ A, ∀ i ∈ T.crew A, ∀ tw c,
  ((dr A i tw).bind fun d => (d.1 c).map (d.2, ·)) = (T.draw κ k A i tw).bind fun d => (T.score κ k A i d.1 c).map fun n => (d.2, n.1)

variable {T N k dr}
/-- The attempt `a`, or a new one for the team. -/
def Core.slot (s : T.Core) (a : ℕ) (A : T.Team) : T.Clean := (s.1 a).getD { team := A }
/-- A start and an allowed call. -/
theorem start_act {a : ℕ} (ha : a < N.a) (A : T.Team) (x : T.Act) (s : T.Core) (t : Pingo.Game.Fips)
    (ok : (s.slot a A).Allows x) (few : x.isRelease → s.2.1 < N.s) :
    lawWith (T.cleanAt N k dr) (do
        let _ ← call (R := Two _ T.Reply) (.inr (.inr (a, .start A)))
        call (R := Two (fun _ => Out) T.Reply) (.inr (.inr (a, x)))) (s, t) =
      (lawWith (ro fun _ => unif Out) (T.cleanAct k dr x (s.slot a A)) t).map fun r =>
        (r.1.1, (update s.1 a (some r.1.2), s.2.1 + x.isRelease.toNat, x.msgs ++ s.2.2), r.2) := by
  rw [lawWith_call_seq]
  simp only [lawWith_call]
  rcases e : s.1 a with _ | z
  · simp only [Core.slot, e, Option.getD_none] at ok ⊢
    simp only [cleanAt, under, cleanHost, e, if_pos ha, lawWith_pure, PMF.pure_map, PMF.pure_bind, update_self,
      if_pos (And.intro ok few), lawWith_map, PMF.map_comp, update_idem]
    rfl
  · simp only [Core.slot, e, Option.getD_some] at ok ⊢
    have no : ¬ (z.Allows (.start A) ∧ ((Act.start A).isRelease → s.2.1 < N.s)) := fun h => h.1
    simp only [cleanAt, under, cleanHost, e, if_neg no, lawWith_pure, PMF.pure_map, PMF.pure_bind,
      if_pos (And.intro ok few), lawWith_map, PMF.map_comp]
    rfl
theorem cleanAt_hash (y : Bytes) (s : T.Core) (t : Pingo.Game.Fips) :
    T.cleanAt N k dr (.inl y) (s, t) = (ro (fun _ => unif Out) y t).map fun r => (r.1, s, r.2) := by
  simp only [cleanAt, under, cleanHost, lawWith_map, lawWith_call, PMF.map_comp]; rfl
end JointTest.Test
