import QuantumEngine.RunToHashGames
import QuantumEngine.HistoryReading
/-! A compiled block proof: the reading Pf, its budget, and listed_proofs_link, the clause on listed proofs, from its oracle-free form. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical
variable {X Y Pt Val Pl Tab : Type} [Fintype X] [DecidableEq X] [LinearOrder X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val] [Nonempty Val] [Fintype Tab]
/-- Rounds are calls.  A round z has a step st z and holds the digest sd z of the round below; sp k is the place of
step k.  tb0 reads what hangs under round 0, the shape among it.  Given that table T, tb T z reads what hangs under a later
round z.  Each asks only places that owner T gives to its step, so the step at which a place is read may depend on the shape. -/
structure Blk (pl : X → Pl) (Y Pt Tab : Type) [Fintype Y] [DecidableEq Y] (R Γ : ℕ) where
  st : Pt → ℕ
  sd : Pt → Y
  call : Pt → X
  rnd : X → Option Pt
  rnd_call : ∀ z, rnd (call z) = some z
  sp : ℕ → Pl
  sp_inj : Function.Injective sp
  pl_call : ∀ z, pl (call z) = sp (st z)
  tb0 : Pt → Tr Pl X Y Tab
  tb : Tab → Pt → Tr Pl X Y Tab
  owner : Tab → Pl → Option ℕ
  owner_sp : ∀ T k, owner T (sp k) = none
  few0 : ∀ z D π, st z = 0 → (tb0 z).count (lk pl D) π ≤ if owner ((tb0 z).eval (lk pl D)) π = some 0 then Γ else 0
  few : ∀ T z D π, st z ≠ 0 → (tb T z).count (lk pl D) π ≤ if owner T π = some (st z) then Γ else 0
  one : 1 ≤ Γ
/-- Rounds and tables up to step k, coins below it. -/
abbrev View (Pt Tab Val : Type) (R : ℕ) := Option (Fin (R + 1) → Option (Pt × Tab) × Option Val)
def view (R : ℕ) (zs : ℕ → Pt) (T : ℕ → Tab) (ρ : ℕ → Val) (k : ℕ) : View Pt Tab Val R :=
  some fun i => (if i ≤ k then some (zs i, T i) else none, if i < k then some (ρ i) else none)
namespace Blk
variable {pl : X → Pl} {R Γ : ℕ} (B : Blk pl Y Pt Tab R Γ)
/-- Follow the states down from a round of step k; ⊥ if one is missing or has the wrong step. -/
def chain : ℕ → Pt → Tr Pl X Y (Option (ℕ → Pt))
  | 0, z => .ret (some fun _ => z)
  | k + 1, z => .ask (B.sp k) (B.sd z) fun c => ((Option.bind c B.rnd).filter fun z' => B.st z' = k).elim (.ret none)
      fun z' => (chain k z').bind fun o => .ret (o.map fun zs i => if i ≤ k then zs i else z)
def tabs (zs : ℕ → Pt) : ℕ → Tr Pl X Y (ℕ → Tab)
  | 0 => (B.tb0 (zs 0)).bind fun t => .ret fun _ => t
  | k + 1 => (tabs zs k).bind fun T => (B.tb (T 0) (zs (k + 1))).bind fun t => .ret fun i => if i ≤ k then T i else t
/-- The table of a step, when lookups are answered by f. -/
def tab (f : Pl → Y → WithTop X) (zs : ℕ → Pt) : ℕ → Tab
  | 0 => (B.tb0 (zs 0)).eval f
  | k + 1 => (B.tb ((B.tb0 (zs 0)).eval f) (zs (k + 1))).eval f
def pf (z : Pt) (g : Pt → Val) : Tr Pl X Y (View Pt Tab Val R) := (B.chain (B.st z) z).bind fun o => o.elim (.ret none)
  fun zs => (B.tabs zs (B.st z)).bind fun T => .ret (view R zs T (fun i => g (if zs i = z then zs 0 else zs i)) (B.st z)
    |>.filter fun _ => B.st z = 0 ∨ zs 0 ≠ z)
variable (f : Pl → Y → WithTop X)
theorem chain_spec (π : Pl) : ∀ k z, B.st z = k → (B.chain k z).count f π ≤ (if ∃ j < k, B.sp j = π then 1 else 0) ∧
    ∀ zs, (B.chain k z).eval f = some zs → ∀ i ≤ k, B.st (zs i) = i := by
  intro k
  induction k with
  | zero => exact fun z e => ⟨Nat.zero_le _, fun zs h i hi => by obtain rfl := Option.some.inj h; exact e.trans (by omega)⟩
  | succ k ih =>
    intro z e
    simp only [chain, Tr.count, Tr.eval]
    rcases h : (Option.bind (f (B.sp k) (B.sd z)) B.rnd).filter fun z' => B.st z' = k with _ | z'
    · refine ⟨?_, fun _ h => nomatch h⟩
      show _ + 0 ≤ _
      split_ifs with a b
      exacts [le_rfl, absurd ⟨k, by omega, a⟩ b, Nat.zero_le _, le_rfl]
    · obtain ⟨i1, i2⟩ := ih z' (by simpa using (Option.filter_eq_some_iff.1 h).2)
      simp only [Option.elim, Tr.count_bind, Tr.count, Tr.eval_bind, Tr.eval, add_zero]
      refine ⟨?_, fun zs h i hi => ?_⟩
      · by_cases a : B.sp k = π
        · rw [if_neg fun ⟨j, hj, c⟩ => hj.ne (B.sp_inj (c.trans a.symm))] at i1
          rw [if_pos a, if_pos ⟨k, by omega, a⟩]; omega
        · rw [if_neg a, zero_add]
          refine i1.trans ?_
          split_ifs with b c
          exacts [le_rfl, absurd (b.imp fun j hj => ⟨by omega, hj.2⟩) c, Nat.zero_le _, le_rfl]
      · obtain ⟨ys, h1, rfl⟩ := Option.map_eq_some_iff.1 h
        beta_reduce; split_ifs with c
        exacts [i2 ys h1 i c, by omega]
theorem tabs_eval (zs : ℕ → Pt) : ∀ k, ∀ i ≤ k, (B.tabs zs k).eval f i = B.tab f zs i := by
  intro k
  induction k with
  | zero => intro i hi; obtain rfl := Nat.le_zero.1 hi; simp only [tabs, tab, Tr.eval_bind, Tr.eval]
  | succ k ih =>
    intro i hi
    simp only [tabs, Tr.eval_bind, Tr.eval]
    split_ifs with c
    exacts [ih i c, by rw [show i = k + 1 by omega, ih 0 (Nat.zero_le _)]; rfl]
theorem tabs_count (D : DB X Y) (π : Pl) (zs : ℕ → Pt) : ∀ k, (∀ i ≤ k, B.st (zs i) = i) →
    (B.tabs zs k).count (lk pl D) π ≤ if ∃ i ≤ k, B.owner (B.tab (lk pl D) zs 0) π = some i then Γ else 0 := by
  intro k h
  induction k with
  | zero => simpa only [tabs, tab, Tr.count_bind, Tr.count, add_zero, Nat.le_zero, exists_eq_left]
      using B.few0 (zs 0) D π (h 0 le_rfl)
  | succ k ih =>
    have a := ih fun i hi => h i (by omega)
    have b := B.few (B.tab (lk pl D) zs 0) (zs (k + 1)) D π (by rw [h _ le_rfl]; omega)
    rw [h _ le_rfl] at b
    simp only [tabs, Tr.count_bind, Tr.count, add_zero, B.tabs_eval _ zs k 0 (Nat.zero_le _)]
    by_cases c : B.owner (B.tab (lk pl D) zs 0) π = some (k + 1)
    · rw [if_neg fun ⟨i, hi, e⟩ => by have := Option.some.inj (e.symm.trans c); omega] at a
      rw [if_pos c] at b; rw [if_pos ⟨_, le_rfl, c⟩]; omega
    · rw [if_neg c] at b
      refine le_trans (by omega) (a.trans ?_)
      split_ifs with d e
      exacts [le_rfl, absurd (d.imp fun j hj => ⟨by omega, hj.2⟩) e, Nat.zero_le _, le_rfl]
variable (Val) in
/-- Pf is a Γ-reading on every database. -/
def Pf : Reading pl Y Pt Val (View Pt Tab Val R) Γ where
  rd := B.pf
  own z g v := by
    unfold pf; congr; funext o; congr; funext zs; congr; funext T; congr 1
    by_cases c : B.st z = 0
    · simp only [view, c, Nat.not_lt_zero, if_false]
    by_cases d : zs 0 = z
    · simp [view, c, d]
    · congr; funext i; rw [Function.update_of_ne]; split_ifs <;> assumption
  few z g D π := by
    obtain ⟨a, b⟩ := B.chain_spec (lk pl D) π _ z rfl
    have o := B.one
    rw [pf, Tr.count_bind]
    rcases e : (B.chain (B.st z) z).eval (lk pl D) with _ | zs
    · show _ + 0 ≤ _
      split_ifs at a <;> omega
    · have c := B.tabs_count D π zs _ (b zs e)
      simp only [Option.elim, Tr.count_bind, Tr.count, add_zero]
      by_cases d : ∃ j < B.st z, B.sp j = π
      · rw [if_neg fun ⟨i, _, k⟩ => by obtain ⟨j, -, rfl⟩ := d; rw [B.owner_sp] at k; exact nomatch k] at c
        rw [if_pos d] at a; omega
      · rw [if_neg d] at a; split_ifs at c <;> omega
/-- The log holds the rounds zs 0, …, zs r as a chain. -/
def Logged (log : DB X Y) (zs : ℕ → Pt) (r : ℕ) : Prop :=
  (∀ i ≤ r, B.st (zs i) = i) ∧ ∀ i < r, log (B.call (zs i)) = some (B.sd (zs (i + 1)))
variable {B} {log D : DB X Y} (c : Cons pl log D) {zs : ℕ → Pt} {r : ℕ} (l : B.Logged log zs r)
include c l
theorem chain_log : ∀ k ≤ r, (B.chain k (zs k)).eval (lk pl D) = some fun i => zs (min i k) := by
  intro k hk
  induction k with
  | zero => simp [chain, Tr.eval]
  | succ k ih =>
    have e := c _ _ (l.2 k hk)
    rw [B.pl_call, l.1 k (by omega)] at e
    simp only [chain, Tr.eval]
    rw [e, show Option.bind (B.call (zs k) : WithTop X) B.rnd = some (zs k) from B.rnd_call _,
      Option.filter_some_pos (by simpa using l.1 k (by omega))]
    simp only [Option.elim, Tr.eval_bind, Tr.eval, ih (by omega), Option.map_some]
    congr; funext i; split_ifs <;> congr 1 <;> omega
/-- Under Cons, Pf of a logged round is the logged transcript with one table for each step. -/
theorem pf_log (g : Pt → Val) {k : ℕ} (hk : k ≤ r) : (B.pf (zs k) g).eval (lk pl D)
    = view R zs (B.tab (lk pl D) zs) (fun i => g (zs i)) k := by
  have ne : ∀ i < k, zs i ≠ zs k := fun i hi e => by have := l.1 i (by omega); rw [e, l.1 k hk] at this; omega
  simp only [pf, Tr.eval_bind, l.1 k hk, chain_log c l k hk, Option.elim, Tr.eval, view]
  rw [Option.filter_some_pos (by simpa using (Nat.eq_zero_or_pos k).imp_right (ne 0))]
  congr; funext i; congr 1 <;> split_ifs with a b
  any_goals rfl
  · rw [tabs_eval _ _ _ _ _ a]; generalize (i : ℕ) = j at a; cases j <;> simp [a, tab]
  · exact absurd (min_eq_left a.le ▸ b) (ne i a)
  · rw [min_eq_left a.le]
end Blk

/-- A chain of at most n logged calls, each named by a field of the one before. -/
inductive Path (pl : X → Pl) (fld : X → List (Pl × Y)) (log : DB X Y) : ℕ → X → X → Prop
  | one {n x x' y} : (pl x', y) ∈ fld x → log x' = some y → Path pl fld log (n + 1) x x'
  | step {n x x' x'' y} : (pl x', y) ∈ fld x → log x' = some y → Path pl fld log n x' x'' → Path pl fld log (n + 1) x x''
theorem Path.found {pl : X → Pl} {fld : X → List (Pl × Y)} {log D : DB X Y} (c : Cons pl log D) {n : ℕ} {x x' : X}
    (p : Path pl fld log n x x') : x' ∈ (down fld n x).eval (lk pl D) := by
  induction p with
  | one f e => exact down_log c f e _ (mem_insert_self _ _)
  | step f e _ ih => exact down_log c f e _ (mem_insert_of_mem ih)
/-- Trees with places of their own meet the clause few. -/
theorem few_places {pl : X → Pl} (P : Places pl Y) {owner : Pl → Option ℕ} {x : X} {k : ℕ}
    (h : ∀ π, P.sub (pl x) π → pl x ≠ π → owner π = some k) (n : ℕ) (D : DB X Y) (π : Pl) :
    (P.down n x).count (lk pl D) π ≤ if owner π = some k then 1 else 0 := by
  refine (P.down_count D π n x).trans ?_
  split_ifs with a b
  exacts [le_rfl, absurd (h π a.1 a.2) b, Nat.zero_le _, le_rfl]
/-- The clause on listed proofs from its oracle-free form.  The output lists proofs j with rounds zs, last step r and
openings op; In says that the openings stand in the table of a step. -/
theorem listed_proofs_link {W J Op : Type} [Fintype W] {pl : X → Pl} {R Γ : ℕ} (B : Blk pl Y Pt Tab R Γ) (𝒵 : Finset Pt)
    (shows : Pt → W → Prop) (log : W → DB X Y) (acc : W → (Pt → Val) → Prop) (Bad : View Pt Tab Val R → Finset Val)
    (lists : W → J → Prop) (zs : W → J → ℕ → Pt) (r : W → J → ℕ) (op : W → J → Op)
    (Acc : (ℕ → Pt) → (ℕ → Val) → ℕ → Op → Prop) (In : Op → ℕ → Tab → Prop) (Good : View Pt Tab Val R → Val → Prop)
    (RB : ∀ zs T ρ r op, Acc zs ρ r op → (∀ i ≤ r, In op i (T i)) → (∀ k ≤ r, ρ k ∉ Bad (view R zs T ρ k)) →
      Good (view R zs T ρ r) (ρ r))
    (val : ∀ w g j, acc w g → lists w j → Acc (zs w j) (fun i => g (zs w j i)) (r w j) (op w j) ∧
      B.Logged (log w) (zs w j) (r w j) ∧ (∀ i ≤ r w j, zs w j i ∈ 𝒵 ∧ shows (zs w j i) w) ∧
      ∀ D, Cons pl (log w) D → ∀ i ≤ r w j, In (op w j) i (B.tab (lk pl D) (zs w j) i))
    (b : B2 W X Y Pt Val) (a : acc b.1.1 b.2) (c : Cons pl (log b.1.1) b.1.2)
    (h : ∀ z ∈ 𝒵, shows z b.1.1 → b.2 z ∉ Bad ((B.Pf Val).val z b)) :
    ∀ j, lists b.1.1 j → Good ((B.Pf Val).val (zs b.1.1 j (r b.1.1 j)) b) (b.2 (zs b.1.1 j (r b.1.1 j))) := fun j hj => by
  obtain ⟨v1, v2, v3, v4⟩ := val _ _ j a hj
  have e : ∀ k ≤ r b.1.1 j, (B.Pf Val).val (zs b.1.1 j k) b = _ := fun k hk => Blk.pf_log c v2 b.2 hk
  rw [e _ le_rfl]
  exact RB _ _ _ _ _ v1 (v4 _ c) fun k hk => e k hk ▸ h _ (v3 k hk).1 (v3 k hk).2

end QueryEngine
