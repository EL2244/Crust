import MoulinTables.Proof.Engine.Opened.Plan
import MoulinTables.Proof.Engine.Opened.Spent

/-! # The weights that the clerk spends on one call -/
noncomputable section
namespace MoulinTables.Opened
open Finset Function Classical Common SeedEngine SeedEngine.Setting SeedEngine.Specified
open Setup.Setting (Serves Gate Look Draw)
set_option linter.unusedSectionVars false
variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {P : Setup.Setting} {α : Type}

/-- A weight on the calls of the clerk, with none on its own oracles. -/
abbrev onAsk (w : Ask S P → ℕ) : Ask S P ⊕ Own Y P → ℕ := Sum.elim w fun _ => 0
/-- Bounds on the weights of a name or a page, of the pages of a stream, of values, of an admission and of a call of `F`. -/
structure Light (w : Ask S P → ℕ) (nm pg vl ad sd : ℕ) : Prop where
  adv : ∀ z, (∀ y, z ≠ .hash y) → (∀ k, z ≠ .fix k) → w (.func (.inr z)) = 0
  give : ∀ i n y, w (.func (.inl (.give i n y))) = 0
  name : ∀ x, w (.func (.inr (.hash (.name x)))) ≤ nm
  page : ∀ y, w (.page y) ≤ nm
  first : ∀ κ, ((Y.pages Y.first κ).via raw).Spent (onAsk w) pg
  label : ∀ l κ, ((Y.pages (S.reach l) κ).via raw).Spent (onAsk w) pg
  (values : ∀ p rid, w (.values p rid) ≤ vl) (admit : ∀ x κ, w (.admit x κ) ≤ ad) (seed : ∀ c, w (.seed c) ≤ sd)
  keys : w .keys = 0

/-- Pages with weights of at most `k` each. -/
theorem pages_spent {w : Ask S P → ℕ} {k : ℕ} (h : ∀ y, w (.page y) ≤ k) (r : Reach Y.No) (κ) :
    ((Y.pages r κ).via raw).Spent (onAsk w) ((∑ i, r.count i) * k) := by
  refine Spend.via (w := fun | .inr (.page ..) => k | .inl x => w (.func (.inr (.hash (.name x)))) | _ => 0) ?_ ?_
  · rintro (x | z)
    · exact Spend.call le_rfl
    · cases z <;> first | exact Spend.call (h _) | exact Spend.call le_rfl
  · rw [sum_mul]
    exact Spend.every fun i => Spend.each fun p => Spend.call le_rfl

section Caps
variable (w : Ask S P → ℕ) (nm pg vl ad sd : ℕ)
/-- The weight of a call of the simulator. -/
def onBoth : G.Both → ℕ
  | .inr (.hash (.name _)) => nm | .inr (.hash (.coin _ false _)) => pg | .inr (.hash _) => 0 | c => w (.func c)
/-- What a call of the engine may spend. -/
def capCall : G.Call → ℕ
  | .hash _ => nm + pg | .fix k => w (.func (.inr (.fix fun p => (k p).src))) | .store k l v y => w (.func (.inl (.store k l v y)))
  | .draw i => w (.func (.inl (.draw i))) | .start i x y => w (.func (.inl (.start i x y))) | .reply .. => pg
  | .result i n => w (.func (.inl (.result i n))) | .peek i n l => w (.func (.inl (.peek i n l))) | _ => 0
def capRun : G.Call → ℕ
  | .fix _ | .draw _ => 0 | .start i x y => nm + w (.func (.inl (.start i x y))) + vl | c => capCall w nm pg c
variable {B : Type}
def capDown : (B ⊕ P.Look) ⊕ Down S P → ℕ
  | .inl _ => 0 | .inr (.fix _) => ad | .inr (.run c _) => capRun w nm pg vl c | .inr (.draw i _) => w (.func (.inl (.draw i)))
  | .inr (.stream ..) => pg | .inr (.hash _) => nm | .inr (.clock ..) => sd + pg
/-- What a call of the environment may spend. -/
def cap : Outer S P B → ℕ
  | .inl (.inl _) => 0 | .inl (.inr (.admit ..)) => ad | .inl (.inr (.run c)) => capRun w nm pg vl c
  | .inl (.inr (.draw i _)) => w (.func (.inl (.draw i))) | .inl (.inr (.stream ..)) => pg | .inl (.inr (.hash _)) => nm | .inr _ => sd
  | .inl (.inr (.clock ..)) => sd + pg
end Caps

variable {w : Ask S P → ℕ} {nm pg vl ad sd : ℕ} (h : Light w nm pg vl ad sd)
variable {B : Type} {RB : B → Type} (T : Serves G S.short P) (X : G.Profile) (I : Intake G) (M : G.Program → G.Matching)
  (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB) (F : P.Dg → S.short.Fn) (g : S.long.Streams)

theorem intake_spent (c : G.Call) (d : G.Desk) : (intake X I c d).Spent (capCall w nm pg) (capCall w nm pg c) := by
  cases c
  case reply => exact Spend.zero (Spend.forM (fun _ => Spend.call le_rfl) _) fun _ => Spend.map (Spend.call le_rfl)
  all_goals exact Spend.map (Spend.call le_rfl)
theorem gate_spent (c : (B ⊕ P.Look) ⊕ Top S P) (t : Gate G P) :
    (Specified.gate (RB := RB) T c t).Spent (capDown w nm pg vl ad sd) (cap w nm pg vl ad sd (.inl c)) := by
  have low (c : B ⊕ P.Look) : (Prog.ask (.inl c) .ret : Between S P B RB _).Spent (capDown w nm pg vl ad sd) 0 := Spend.call le_rfl
  rcases c with (c | (m | ⟨m, l, y⟩)) | (c | ⟨i, z⟩ | ⟨i, m⟩ | ⟨i, a, x⟩ | z | _) <;> simp only [Specified.gate, Setup.Setting.gate]
  · exact Spend.map (low _)
  · exact Spend.map (low _)
  · refine Spend.ite (Spend.zero (low _) fun a => ?_) (Spend.map (low _))
    cases a
    exacts [trivial, Spend.ite trivial (Spend.map (low _))]
  · exact Spend.map (Spend.call le_rfl)
  · exact Spend.ite (Spend.map (Spend.call le_rfl)) trivial
  · refine Spend.zero (low _) fun a => ?_
    cases a
    exacts [trivial, Spend.ite (Spend.map (Spend.call le_rfl)) trivial]
  · split
    exacts [Spend.ite (Spend.map (Spend.call le_rfl)) trivial, trivial]
  · exact Spend.map (Spend.call le_rfl)
  · exact Spend.map (Spend.call le_rfl)

include h
theorem raw_spent (z : Y.Raw) : (raw z : Code S P _).Spent (onAsk w) nm := by
  rcases z with x | z
  · exact Spend.call (h.name x)
  · cases z <;> first | exact Spend.call (h.page _) | exact Spend.call (Nat.zero_le _)
theorem expand_spent (z : G.Hash) : ((Y.expand z).via raw : Code S P _).Spent (onAsk w) (onBoth w nm pg (.inr (.hash z))) := by
  rcases z with x | _ | ⟨r, _ | _, o⟩ | _ <;> simp only [Hashing.expand, Hashing.ask, via_call, via_map, via_bind]
  · exact raw_spent h _
  · exact Spend.map (Spend.call le_rfl)
  · exact Spend.zero (Spend.call le_rfl) fun κ => Spend.map (h.first κ)
  · exact Spend.map (Spend.call le_rfl)
  · exact Spend.call le_rfl
theorem front_spent (c : G.Call) (s : G.Sim) : (front X M c s).Spent (onBoth w nm pg) (capCall w nm pg c) := by
  have z (z : G.Adv) (e : rare z = false) : onBoth w nm pg (.inr z) = 0 := by
    cases z
    case hash y => rcases y with _ | _ | ⟨_, _ | _, _⟩ | _ <;> first | rfl | cases e
    case fix => cases e
    all_goals exact h.adv _ nofun nofun
  have act {β : Type} {p : G.Acts β} {k} (e : p.Spent (fun z => onBoth w nm pg (.inr z)) k) : (acts p).Spent (onBoth w nm pg) k :=
    Spend.via (fun _ => Spend.call le_rfl) e
  cases c with
  | hash y => exact Spend.map (Spend.call (by rcases y with _ | _ | ⟨_, _ | _, _⟩ | _ <;> simp [onBoth, capCall]))
  | fix k => exact act (Spend.map (Spend.call le_rfl))
  | store | draw | result | peek => exact Spend.map (Spend.call le_rfl)
  | start i x y =>
    refine Spend.last (Spend.call le_rfl) fun a => ?_
    obtain _ | ⟨rid, n⟩ := a
    exacts [trivial, Spend.map (act (Spend.started ..))]
  | join => exact Spend.zero (Spend.call (h.give ..).le) fun _ => act (Spend.join z ..)
  | reply => exact Spend.zero (Spend.call (h.give ..).le) fun _ => act (Spend.reply z _ _ _ (fun _ _ => le_rfl) _)
  | aside => exact act (Spend.apart z ..)
  | verdict => exact act (Spend.verdict z ..)
theorem inner_spent (c : G.Call) (s : G.Desk × G.Sim) : (inner X I M c s : Code S P _).Spent (onAsk w) (capCall w nm pg c) := by
  refine Spend.map (Spend.via (w := onBoth w nm pg) ?_ (Spend.serve (front_spent h X M) (intake_spent X I c _) _))
  rintro (u | z)
  · exact Spend.call le_rfl
  · cases z
    case hash z => exact expand_spent h z
    all_goals exact Spend.call le_rfl
theorem begins_spent (i x y) (s : G.Desk × G.Sim) : (begins X I M i x y s : Code S P _).Spent (onAsk w) (capRun w nm pg vl (.start i x y)) := by
  refine Spend.ite trivial (Spend.bind (raw_spent h _) (fun _ => Spend.bind (inner_spent h X I M _ _) (fun o => ?_) le_rfl) (Nat.add_assoc ..).ge)
  split
  exacts [Spend.map (Spend.call (h.values ..)), trivial]
theorem timed_spent (k u) : (timed g k u : Code S P _).Spent (onAsk w) (sd + pg) := by
  cases u
  case seed rid U =>
    refine Spend.ite trivial (Spend.zero (Spend.call h.keys.le) fun κ => Spend.bind (Spend.call (h.seed _)) (fun a => ?_) le_rfl)
    exact (via_map ..).symm ▸ Spend.map (h.label (.inl (.seed rid U)) _)
  all_goals trivial
theorem clerk_spent (c : (B ⊕ P.Look) ⊕ Down S P) (s : Clerk S Z) :
    (clerk T X I M opens Z F g c s).Spent (onAsk w) (capDown w nm pg vl ad sd c) := by
  rcases c with c | (x | ⟨c, _⟩ | ⟨i, _⟩ | ⟨_, _, a, x⟩ | z | ⟨i, n, u, _⟩)
  · refine Spend.map (Spend.via (w := fun _ => 0) (fun _ => ?_) (Spend.none _ (fun _ => rfl) _))
    exact Spend.call le_rfl
  · exact Spend.ite trivial (Spend.zero (Spend.call le_rfl) fun _ => Spend.map (Spend.call (h.admit ..)))
  · cases c
    case fix | draw => trivial
    case start => exact Spend.map (begins_spent h X I M ..)
    all_goals exact Spend.map (inner_spent h X I M ..)
  · exact Spend.map (inner_spent h X I M ..)
  · refine Spend.map (Spend.ite trivial ?_)
    exact (via_map ..).symm ▸ Spend.map (h.label (.inr x) _)
  · exact Spend.map (raw_spent h z)
  · refine Spend.map ?_
    unfold clocked; split
    · refine Spend.ite (Spend.map ?_) trivial
      cases s.2.2
      exacts [trivial, timed_spent h g _ _]
    · trivial
/-- **One call of the environment.** -/
theorem counter_spent (c : Outer S P B) (s : Gate G P × Clerk S Z) :
    (counter T X I M opens Z F g c s).Spent (onAsk w) (cap w nm pg vl ad sd c) := by
  rcases c with c | ⟨x, κ, (_ | _ | _ | _ | _) | l⟩
  · exact Spend.map (Spend.serve (clerk_spent h T X I M opens Z F g) (gate_spent T c _) _)
  · exact Spend.map (Spend.call (h.seed _))
  all_goals trivial

end MoulinTables.Opened
