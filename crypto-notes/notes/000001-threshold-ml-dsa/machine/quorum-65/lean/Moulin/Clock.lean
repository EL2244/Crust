import Moulin.Stmt
/-! The game with a clock. Starts read the period from it, processes expire, and clones count only while they act. -/
namespace Threshold.Moulin
open Skel Classical
open E2E (Y advMLWE succSTM)

/-- The length of a period and the lifetime of a process, in ticks. -/
structure Clock where
  (per life : Nat)
inductive Timed (Q : Type) where | tick (d : Nat) | base (c : Cmd Q)
/-- The time; for each process the time of its start and whether it is a second one (a clone, or a start that repeats the coins of its
party); and the parties whose second processes have started or taken a call, with the time. -/
structure Time where
  now : Nat := 0
  procs : List (Nat × Bool) := []
  acts : List (Id × Nat) := []
variable {Q σ : Type} (m : Machine Q σ) (W : Num → Com) (C : Clock)
/-- The coins of a start are 64 bytes of the adversary and the number of the period. An expired process takes no call. -/
noncomputable def stepT (s : World σ × Time) : Timed Q → Prog Q Y (Ans × World σ × Time)
  | .tick d => .ret (.seen [], s.1, if s.2.now + d < 2 ^ 64 then { s.2 with now := s.2.now + d } else s.2)
  | .base (.start p e other a b inp seed) =>
    let coins : Octets := seed ++ (List.range 8).map fun i => Fin.ofNat 256 (s.2.now / C.per / 256 ^ i)
    let again := s.1.procs.any fun P => P.who = p ∧ P.task.coins = coins.nat
    (step m W s.1 (.start p e other a b inp coins)).map fun r => (r.1, r.2, if r.2.procs.length = s.1.procs.length then s.2 else
      { s.2 with procs := s.2.procs ++ [(s.2.now, again)], acts := if again then (p, s.2.now) :: s.2.acts else s.2.acts })
  | .base (.call h e inp msg) => match s.1.procs[h]?, s.2.procs[h]? with
    | some P, some x => if x.1 + C.life ≤ s.2.now then .ret (.seen [], s) else (step m W s.1 (.call h e inp msg)).map fun r =>
        (r.1, r.2, if x.2 then { s.2 with acts := (P.who, s.2.now) :: s.2.acts } else s.2)
    | _, _ => .ret (.seen [], s)
  | .base (.copy h kg) => (step m W s.1 (.copy h kg)).map fun r => (r.1, r.2, if r.2.procs.length = s.1.procs.length then s.2 else
      { s.2 with procs := s.2.procs ++ [((s.2.procs.getD h (0, true)).1, true)] })
  | .base c => (step m W s.1 c).map fun r => (r.1, r.2, s.2)
/-- In each window as long as the longer of period and lifetime, fewer than b parties of a committee are corrupt or have acted in a second process. -/
def Calm (t : Time) : Prop := ∀ d u, ((List.range (W d).N).filter fun i =>
  i ∈ (W d).bad ∨ ∃ v, u ≤ v ∧ v < u + max C.per C.life ∧ ((d, i), v) ∈ t.acts).length < (W d).b
/-- As won, where Calm may stand in the place of the premise on sessions. -/
noncomputable def wonT (verify : Bytes → Bytes → Bytes → Prog Q Y (Option Bool)) (o : Forgery) (s : World σ × Time) : Prog Q Y Bool :=
  if s.1.flag then .ret true
  else if (Calm W C s.2 ∨ ¬ s.1.NoGood W) ∧ s.1.Born m o.1.nat ∧ ¬ s.1.Signed W o.1.nat o.2.1.nat then
    (verify o.1.nat o.2.1.nat o.2.2.nat).map (· != some false)
  else .ret false
def Timed.cost (f : Cmd Q → Nat) : Timed Q → Nat | .tick _ => 0 | .base c => f c

/-- As Secure, for all clocks. Ticks are free. -/
def SecureT (code : Entry → Lang.Proc) (red : (Num → Com) → Clock → Prog (Timed XQ) Ans Forgery → (n k r g : Nat) → Red) : Prop :=
  ∀ (W : Num → Com) (C : Clock) (A : Prog (Timed XQ) Ans Forgery) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → 0 < C.per → Spread γ →
    q ≤ 2 ^ 252 → n ≤ 2 ^ 59 → A.Budget (·.cost Cmd.isXof) q → A.Budget (·.cost Cmd.isCall) n → A.Budget (·.cost Cmd.isMake) k →
    A.Budget (·.cost Cmd.isKeyRun) r → A.Budget (·.cost Cmd.isKeygen) g →
    let all := q + 2 ^ 33 * (n + 1)
    let B := red W C A n k r g
    (((A.via (stepT (codeMachine code) W C) (start _, {})).bind fun s => wonT (codeMachine code) W C Fips.verify s.1 s.2).run
      (lazy (MM.univ Y)) []).Pr (·.1) ≤
      21 / 20 * (g * (153 / 100 * (advMLWE B.dist + succSTM B.solve) + 1 / 2 ^ 195 + seeds all n) + advKem k r B.kem + delta γ all n (k * r)) ∧
    (∀ sb M t, Prog.Budget (fun _ => 1) (B.solve sb M t) all) ∧ Prog.Budget (fun | .ek _ => 0 | _ => 1) B.kem (2 ^ 9 * n)
end Threshold.Moulin
