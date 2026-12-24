import ExactSeeds.SlotBatch.Statement.Claims
import Common.Tools.Coupled
import Common.Tools.Calls
/-! The offers that one call of the simulated engine makes. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SeedEngine.Setting

namespace Spent
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → ℕ} {c' : Q' → ℕ} {p : Prog Q R α} {a b n : ℕ}
theorem mono (h : p.Spent c a) (l : a ≤ b) : p.Spent c b := by
  induction p generalizing a b with
  | ret x => trivial
  | draw q k ih => exact fun x => ih x (h x) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _)⟩
theorem bind {f : α → Prog Q R β} (hp : p.Spent c a) (hf : ∀ x, (f x).Spent c b) (l : a + b ≤ n) : (p >>= f).Spent c n := by
  induction p generalizing a n with
  | ret x => exact mono (hf x) (by omega)
  | draw q k ih => exact fun x => ih x (hp x) l
  | ask x k ih => exact ⟨hp.1.trans (by omega), fun r => ih r (hp.2 r) (by have := hp.1; omega)⟩
theorem first {f : α → Prog Q R β} (hp : p.Spent c 0) (hf : ∀ x, (f x).Spent c n) : (p >>= f).Spent c n := bind hp hf (by omega)
theorem last {f : α → Prog Q R β} (hp : p.Spent c n) (hf : ∀ x, (f x).Spent c 0) : (p >>= f).Spent c n := bind hp hf (by omega)
theorem map {f : α → β} (hp : p.Spent c n) : (f <$> p).Spent c n := last (f := fun x => pure (f x)) hp fun _ => trivial
theorem pure' (x : α) : (pure x : Prog Q R α).Spent c n := trivial
theorem call' {x : Q} (l : c x ≤ n) : (call x : Prog Q R (R x)).Spent c n := ⟨l, fun _ => trivial⟩
theorem sample' (l : PMF α) : (sample l : Prog Q R α).Spent c n := fun _ => trivial
theorem drawn {l : PMF α} {f : α → Prog Q R β} (hf : ∀ x, (f x).Spent c n) : (sample l >>= f).Spent c n := hf
theorem ite {t : Prop} [Decidable t] {p' : Prog Q R α} (h : p.Spent c n) (h' : p'.Spent c n) : (if t then p else p').Spent c n := by
  split <;> assumption
theorem free (p : Prog Q R α) : p.Spent (fun _ => 0) 0 := by
  induction p with
  | ret x => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, (h x s).Spent c' (c x)) (hp : p.Spent c n) (s : σ) :
    (p.serve h s).Spent c' n := by
  induction p generalizing n s with
  | ret x => trivial
  | draw q k ih => exact fun x => ih x (hp x) s
  | ask x k ih => exact bind (hh x s) (fun r => ih r.1 (hp.2 r.1) r.2) (by have := hp.1; omega)
theorem via {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, (g x).Spent c' (c x)) (hp : p.Spent c n) : (p.via g).Spent c' n := by
  induction p generalizing n with
  | ret x => trivial
  | draw q k ih => exact fun x => ih x (hp x)
  | ask x k ih => exact bind (hg x) (fun r => ih r (hp.2 r)) (by have := hp.1; omega)
theorem scale (k : ℕ) (hp : p.Spent c n) : p.Spent (fun x => k * c x) (k * n) := by
  induction p generalizing n with
  | ret x => trivial
  | draw q f ih => exact fun x => ih x (hp x)
  | ask x f ih => exact ⟨Nat.mul_le_mul_left k hp.1, fun r => Nat.mul_sub k n (c x) ▸ ih r (hp.2 r)⟩
theorem calls {o : Q → Bool} (hp : p.Spent (fun x => (o x).toNat) n) : p.Calls o n := by
  induction p generalizing n with
  | ret x => trivial
  | draw q f ih => exact fun x => ih x (hp x)
  | ask x f ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
end Spent

/-! ## The simulator of the engine -/

section Front
variable {E : SeedEngine.Setting} [E.Chosen] {X : E.Profile} {M : E.Program → E.Matching}
/-- A call of the chain may end a view. -/
def chains : E.Hash → ℕ
  | .chain .. => 1
  | _ => 0
/-- The offers that a call to the functionality may cause. -/
def advCost : E.Adv → ℕ
  | .hash z => chains z
  | .name .. | .show .. | .enter .. | .spoil _ | .judge .. => 3
  | _ => 0
/-- The offers that a call of the engine may cause. -/
def callCost : E.Call → ℕ
  | .hash _ => 1
  | .join .. => 6
  | .reply .. => 16
  | .verdict .. | .aside .. => 3
  | _ => 0
/-- The simulator's way to the oracle. -/
abbrev hashes (z : E.Hash) : E.Acts (Hash.Ans E z) := call (Adv.hash z)

theorem spent_grow (g : E.Dg) (j : E.H) {part : ℕ → (ℕ → E.K.Λ) → E.Acts (E.K.Λ × E.K.Λ)} (hp : ∀ i z, (part i z).Spent advCost 0)
    (n : ℕ) : (grow hashes g j part n).Spent advCost 0 := by
  induction n with
  | zero => trivial
  | succ n ih => rw [grow]; exact Spent.first ih fun _ => Spent.first (hp _ _) fun _ => Spent.first (Spent.call' le_rfl) fun _ => trivial
theorem spent_trees (P : E.Program) (g : E.Dg) (m : E.Msg) (l : List E.H) : (trees hashes P g m l).Spent advCost 0 := by
  induction l with
  | nil => trivial
  | cons j l ih => rw [trees]; exact Spent.first (spent_grow _ _ (fun _ _ => Spent.pure' _) _) fun _ => Spent.first ih fun _ => trivial
theorem spent_advance (P : E.Program) (j : E.H) (v : E.View) (sent : E.Msg) (e : E.Str) :
    (advance hashes X P j v sent e).Spent advCost 1 := by
  unfold advance
  dsimp only
  split
  · trivial
  · refine Spent.ite trivial (Spent.last (Spent.call' le_rfl) fun _ => ?_)
    split_ifs
    all_goals first
      | exact Spent.first (Spent.call' le_rfl) fun _ => Spent.first (spent_trees ..) fun _ => trivial
      | exact Spent.first (Spent.call' le_rfl) fun _ => trivial
      | (rw [pure_bind]; exact Spent.first (spent_trees ..) fun _ => trivial)
      | trivial
theorem spent_fails (s : E.Sim) (i : E.H) (n : ℕ) : (fails s i n).Spent advCost 3 := Spent.map (Spent.call' le_rfl)
theorem spent_follows (P : E.Program) (v : E.View) (T : E.Track) : (follows P v T).Spent advCost 6 := by
  unfold follows
  dsimp only
  split_ifs
  all_goals first
    | exact And.intro (show 3 ≤ 6 by decide) fun _ _ => And.intro (show 3 ≤ 6 - 3 by decide) fun _ => trivial
    | exact And.intro (show 3 ≤ 6 by decide) fun _ _ => trivial
    | exact And.intro (show 3 ≤ 6 by decide) fun _ => trivial
    | trivial
theorem spent_spoils (D : E.Draw) (P : E.Program) (t : E.Table) (rid : E.Dg) (T : E.Track) :
    (SeedEngine.Setting.spoilsBy D P t rid T).Spent advCost 3 := by
  unfold SeedEngine.Setting.spoilsBy
  refine Spent.ite (Spent.last (Spent.call' le_rfl) fun a => ?_) trivial
  rcases a with _ | ⟨rest, car, priv⟩
  · trivial
  · dsimp only
    split_ifs
    exacts [Spent.map (Spent.sample' _), trivial]
theorem spent_sends (N : E.Matching) (s : E.Sim) (j : E.H) (n : ℕ) (L : E.Copy) (T : E.Track) :
    (sends X N s j n L T).Spent advCost 6 := by
  unfold sends
  dsimp only
  refine Spent.ite (Spent.ite (Spent.last ?_ fun _ => trivial) trivial)
    (Spent.bind (a := 3) (b := 0) (Spent.call' le_rfl) (fun _ => Spent.first (Spent.call' le_rfl) fun _ _ => trivial) (by decide))
  unfold sendsRound
  refine Spent.first (Spent.call' le_rfl) fun _ => Spent.bind (a := 3) (b := 3) (Spent.call' le_rfl) (fun _ =>
    Spent.drawn fun _ => Spent.drawn fun _ => Spent.last (Spent.call' le_rfl) fun _ => ?_) le_rfl
  exact Spent.first (spent_grow _ _ (fun _ _ => Spent.ite (Spent.pure' _) (Spent.sample' _)) _) fun _ => trivial
theorem spent_front {D : E.Draw} (c : E.Call) (s : E.Sim) :
    (SeedEngine.Setting.frontBy X M D c s).Spent (Sum.elim (fun _ => 0) advCost) (callCost c) := by
  have side {α : Type} {p : E.Acts α} {n} (h : p.Spent advCost n) : (acts p).Spent (Sum.elim (fun _ => 0) advCost) n :=
    Spent.via (fun _ => Spent.call' le_rfl) h
  have stop {i k n} (l : 3 ≤ n) : ((SeedEngine.Setting.Sent.stop (G := E), ·) <$> fails s i k).Spent advCost n :=
    Spent.map (Spent.mono (spent_fails ..) l)
  cases c with
  | hash z => exact Spent.map (Spent.call' (by cases z <;> simp [advCost, chains, callCost]))
  | fix k => exact side (Spent.map (Spent.call' le_rfl))
  | start i x priv =>
    refine Spent.first (Spent.call' le_rfl) fun a => ?_
    rcases a with _ | ⟨rid, k⟩
    · trivial
    refine Spent.map (side ?_)
    simp only [simulator]
    split
    exacts [trivial, fun _ => trivial]
  | join i k y entry =>
    refine Spent.first (Spent.call' le_rfl) fun _ => side ?_
    simp only [simulator]
    split
    · split
      · exact Spent.ite (Spent.first (Spent.call' le_rfl) fun _ => spent_sends ..) (stop (show 3 ≤ 6 by decide))
      · trivial
    · trivial
  | reply i k e entry =>
    refine Spent.first (Spent.call' le_rfl) fun _ => side ?_
    simp only [SeedEngine.Setting.simulatorBy]
    split
    · split
      · refine Spent.ite (Spent.bind (b := 15) (spent_advance ..) (fun a => ?_) le_rfl) (stop (show 3 ≤ 16 by decide))
        cases a with
        | none => exact stop (by decide)
        | some v =>
          dsimp only
          split
          · exact Spent.bind (a := 9) (Spent.bind (spent_follows ..) (fun _ => spent_spoils ..) le_rfl) (fun _ => spent_sends ..) le_rfl
          · exact Spent.mono (spent_sends ..) (by decide)
      · trivial
    · trivial
  | aside i k p y =>
    refine side ?_
    simp only [simulator]
    split
    exacts [Spent.ite trivial (Spent.map (spent_fails ..)), trivial]
  | verdict i k y =>
    refine side ?_
    simp only [simulator]
    split
    · split
      exacts [Spent.first (Spent.call' le_rfl) fun _ =>
        Spent.ite (Spent.last (Spent.call' le_rfl) fun _ => trivial) (Spent.map (spent_fails ..)), trivial]
    · trivial
  | _ => exact Spent.map (Spent.call' le_rfl)
theorem spent_user (c : E.User) (s : E.Func) : (user X c s).Spent chains 0 := by
  cases c with
  | draw i => exact Spent.ite (Spent.map (Spent.sample' _)) trivial
  | start i x priv =>
    simp only [user]
    split
    exacts [trivial, Spent.ite (Spent.first (Spent.call' le_rfl) fun _ => trivial) trivial]
  | _ => trivial
theorem spent_adversary (c : E.Adv) (s : E.Func) (h : ∀ z, c ≠ .hash z) : (adversary M c s).Spent chains 0 := by
  cases c with
  | hash z => exact absurd rfl (h z)
  | enter i n e offset =>
    simp only [adversary]
    repeat' split
    all_goals first | trivial | exact Spent.map (Spent.sample' _)
  | _ => trivial
end Front
end ExactSeeds.SlotBatch.Joined.Proof
