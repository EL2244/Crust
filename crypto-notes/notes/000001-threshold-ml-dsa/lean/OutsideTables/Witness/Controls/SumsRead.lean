import OutsideTables.Proof.Wire.Grid
import SeedEngine.Proof.Pads
import Common.KeyOnly.Proof.Fixed

/-! # What a coordinator reads, and code with one rule dropped

Under fixed oracles `g` the code of helpers and signers has closed forms. A coordinator adds the messages of the honest signers under one label, the weighed rows of
honest senders and the named points of corrupt ones. The result `read` is the term of the label on the true values. A rule on streams, screens or factors is dropped
by changing what honest code reads (`under`). With no rule dropped this is the code of the game. -/
noncomputable section
namespace OutsideTables.Wire.Controls.Sums
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables (Name Item Position Fp statistic index)
variable {p : Profile} {R : Rings p}

variable (R) in
/-- A value for each oracle beside `H`. -/
abbrev Tables := (z : Table R) → z.Val
/-- The functions `H` and `g` as oracles. -/
def oracles (g : Tables R) (H : Bytes → Out) : (z : Bytes ⊕ Table R) → Two (fun _ => Out) Table.Val z | .inl x => H x | .inr z => g z
variable (R) in
abbrev Honest := With R Bytes fun _ => Out

/-! ## Rules that are dropped -/
/-- No streams for the wraps, no screen modulo `P`, no screen in `K`, one factor for all places, one factor for both tokens in `K`, one stream for both tokens in `K`,
the same factors in all kits, no `κ¹` in the stream for `y`, and the same tokens in all attempts. -/
inductive Cut | wraps | screenP | screen2 | places | pair | marks | kits | cover | attempts
/-- What honest code gets when it reads `z`. -/
def reading (off : Option Cut) : (z : Table R) → Honest R z.Val
  | .parts n => do
    let π ← look (.parts n); let π₀ ← if off = some .attempts then look (.parts 0) else pure π
    pure fun a j => ((π a j).1, if off = some .wraps then 0 else (π a j).2.1, (π₀ a j).2.2.1,
      fun b => (π₀ a j).2.2.2 (if off = some .marks then true else b))
  | .guards κ => do
    let y ← look (.guards κ); let y₀ ← if off = some .kits then look (.guards 0) else pure y
    let t' (t : p.Place) := if off = some .places then 0 else t
    pure ((if off = some .screenP then 0 else y.1.1, fun t => y₀.1.2 (t' t)),
      (if off = some .screen2 then 0 else y.2.1, fun t b => y₀.2.2 (t' t) (if off = some .pair then true else b)))
  | .oracle (.cover n a x x') => look (.oracle (.cover n a x (if off = some .cover then 0 else x')))
  | z => look z
/-- The code `c` with this rule dropped. -/
def under {α : Type} (off : Option Cut) (c : Honest R α) : Honest R α :=
  c.via fun | .inl x => call (R := Two (fun _ => Out) Table.Val) (.inl x) | .inr z => reading off z
/-- The values that it reads under fixed oracles. -/
def bent (off : Option Cut) (g : Tables R) : Tables R
  | .parts n => let π := g (.parts n); let π₀ := if off = some .attempts then g (.parts 0) else π
    fun a j => ((π a j).1, if off = some .wraps then 0 else (π a j).2.1, (π₀ a j).2.2.1, fun b => (π₀ a j).2.2.2 (if off = some .marks then true else b))
  | .guards κ => let y := g (.guards κ); let y₀ := if off = some .kits then g (.guards 0) else y
    let t' (t : p.Place) := if off = some .places then 0 else t
    ((if off = some .screenP then 0 else y.1.1, fun t => y₀.1.2 (t' t)),
      (if off = some .screen2 then 0 else y.2.1, fun t b => y₀.2.2 (t' t) (if off = some .pair then true else b)))
  | .oracle (.cover n a x x') => g (.oracle (.cover n a x (if off = some .cover then 0 else x')))
  | z => g z
theorem reading_none (z : Table R) : reading none z = look z := by
  rcases z with (_ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl
/-- **With no rule dropped this is the code of the game.** -/
theorem under_none {α : Type} (c : Honest R α) : under none c = c := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih =>
    cases x with
    | inl x => exact congrArg (Prog.ask _) (funext ih)
    | inr z => exact (congrArg (Prog.bind · _) (reading_none z)).trans (congrArg (Prog.ask _) (funext ih))
/-- Under fixed oracles the changed code is the code on the changed values. -/
theorem fixed_under {α : Type} (off : Option Cut) (g : Tables R) (H : Bytes → Out) (c : Honest R α) :
    fixed (oracles g H) (under off c) = fixed (oracles (bent off g) H) c := by
  refine fixed_via _ _ _ (fun z => ?_) c
  rcases z with x | (_ | _ | _ | _) | _ | n | _ | _ | _ | _ | _ | κ
  case inr.parts => by_cases h : off = some .attempts <;> simp only [reading, bent, oracles, h, if_true, if_false] <;> rfl
  case inr.guards => by_cases h : off = some .kits <;> simp only [reading, bent, oracles, h, if_true, if_false] <;> rfl
  all_goals rfl

/-! ## Closed forms -/
variable (R) in
/-- The corrupt sets, the key, the items, what is named for each batch and its number of kits. -/
structure Scene where
  (C C' : Finset p.Helper) (Cs : Finset p.Holder) (key : Key) (V : Vault p) (ν : Name → Named R) (kits : Name → ℕ)
variable (s : Scene R) (g : Tables R)
namespace Scene
/-- The value at the place of an honest keeper, and zero at the others. -/
def honest {β : Type} [Zero β] (y : Item) (f : p.Helper → β) (t : p.Place) : β := if p.keeper y t ∈ s.C then 0 else f (p.keeper y t)
/-- The message of `j`. -/
def sent (j : p.Holder) (l : Label R) : l.Msg := let S := l.listing.signers; let z := homes (R := R) S l.position
  term (fun k => (k.grid R).weigh (R.senders (z k.group) k) s.C (g (.rows (z k.group)) k · j)) (s.honest (.attempt l.position.attempt) (g (.parts l.position.attempt) · j))
    (s.honest (.coin l.listing.coin) (g (.seeds l.listing.coin) · j)) l + ∑ i ∈ (S \ s.Cs).erase j, signed j i (g (.pads l) s(j, i))
/-- The true values of the key and of the batch `b`, and the points of a helper. -/
def values (b : Name) : Mine R := truth s.key s.V (g .locks) fun n => beyond (fun i : Fin p.most => g (.guards (nameOf b i))) n.unpair.2
def point (b : Name) (a : p.Helper) : Mine R := (s.values g b).fill s.C' (s.ν b).slot (s.ν b).points a
def count : Home p → ℕ | .kits b _ => s.kits b | _ => 0
/-- The rows of `a` for a home. -/
def rows (z : Home p) (S : Finset p.Holder) (a : p.Helper) : Rows R := (s.point g z.batch a).rows (s.count z) z a (S \ s.Cs) (g (.rows z))
/-- The sums of the streams of a keeper with all honest signers. -/
def parts (S : Finset p.Holder) (n : Name) (a : p.Helper) : Parts R := ∑ j ∈ S \ s.Cs, g (.parts n) a j
/-- The tokens of a keeper, and the values of `G` that it reads. -/
def token (S : Finset p.Holder) (n : Name) (a : p.Helper) : R.Tok × (Bool → R.K) := (s.parts g S n a).2.2 + (s.ν n.unpair.1).token n a
def cover (n : Name) (a : p.Helper) (κ : R.Tok × (Bool → R.K)) : Vec 5 Fq := g (.oracle (.cover n a κ.1 (κ.2 true)))
/-- The messages of `a` for `y` and for the wraps, with the noise `y`. -/
def covered (S : Finset p.Holder) (n : Name) (y : Pair) (a : p.Helper) : Vec 5 Fq :=
  let u := if a ∈ p.wide n then modq y.1 + (∑ l ∈ (p.wide n \ s.C).erase a, signed a l (g (.makers n) s(a, l))).1 else 0
  if ∃ t, p.keeper (.attempt n) t = a then u - (s.parts g S n a).1 - cover g n a (s.token g S n a) else u
def wrapped (S : Finset p.Holder) (n : Name) (a : p.Helper) : Wrap R := g (.oracle (.wrap n a (s.token g S n a).1)) - (s.parts g S n a).2.1
/-- What the coordinator holds: the weighed rows of honest senders and points of corrupt ones. -/
def known (S : Finset p.Holder) (x : Position) : Held R := fun k => let z := homes (R := R) S x k.group
  (k.grid R).weigh (R.senders z k) ∅ fun a => if a ∈ s.C then ((s.ν z.batch).points a).packed (s.count z) z a k else s.rows g z S a k
/-- The sum that it reads under a label. -/
def read (l : Label R) : l.Msg := ∑ j ∈ l.listing.signers \ s.Cs, s.sent g j l + term (s.known g l.listing.signers l.position) 0 0 l
/-- The true values under a label. -/
def held (S : Finset p.Holder) (x : Position) : Held R := fun k => let z := homes (R := R) S x k.group; (s.values g z.batch).vectors (s.count z) z k
end Scene

theorem fixed_each {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) {n : ℕ} {f : Fin n → Prog Z V α} {a : Fin n → α}
    (h : ∀ i, fixed g (f i) = .pure (a i)) : fixed g (each n f) = .pure a := by
  induction n with
  | zero => rw [each_zero, Subsingleton.elim a Fin.elim0]; rfl
  | succ n ih =>
    rw [each_succ, fixed_bind, h 0, PMF.pure_bind, fixed_bind, ih (a := fun i => a i.succ) fun i => h i.succ, PMF.pure_bind,
      show Fin.cons (a 0) (fun i => a i.succ) = a from Fin.cons_self_tail a]
    rfl
variable (H : Bytes → Out)
/-- **These are the messages of the game,** when the oracles are the functions `H` and `g`: of a signer, of a helper at enrolment, and of a maker or keeper. -/
theorem fixed_sent (j : p.Holder) (l : Label R) : fixed (oracles g H) (send s.C s.Cs j l) = .pure (s.sent g j l) := by
  rw [send, fixed_bind, fixed_each (a := fun i => g (.rows (homes (R := R) l.listing.signers l.position i))) _ fun _ => rfl, PMF.pure_bind]
  rfl
theorem fixed_point (b : Name) (a : p.Helper) : fixed (oracles g H) (points s.C' s.key s.V (s.ν b) b a) = .pure (s.point g b a) := by
  rw [points, fixed_bind, show fixed (oracles g H) (look .locks) = .pure (g .locks) from rfl, PMF.pure_bind, fixed_bind,
    fixed_each (a := fun i : Fin p.most => g (.guards (nameOf b i))) _ fun _ => rfl, PMF.pure_bind]
  rfl
theorem fixed_enrol (S : Finset p.Holder) (a : p.Helper) : fixed (oracles g H) (enrol s.Cs (s.point g 0 a) a S) = .pure (s.rows g (.enrol S) S a) := rfl
theorem fixed_gift (S : Finset p.Holder) (n : Name) (y : Pair) (M : Mat) (a : p.Helper) :
    ∀ r ∈ (fixed (oracles g H) (gift s.C s.Cs (s.point g n.unpair.1 a) (s.ν n.unpair.1) M a S n y)).support,
      r.1.1 = s.rows g (.attempt n) S a ∧ r.1.2.2.1 = s.covered g S n y a ∧ ((∃ t, p.keeper (.attempt n) t = a) → r.1.2.2.2 = s.wrapped g S n a ∧
        ∀ b, r.2 b = g (.oracle (.show n a b ((s.token g S n a).2 b)))) := fun r hr => by
  by_cases h : ∃ t, p.keeper (.attempt n) t = a
  · simp only [gift, if_pos h] at hr
    rw [(PMF.mem_support_pure_iff _ _).1 hr]
    exact ⟨rfl, (if_pos h).symm, fun _ => ⟨rfl, fun b => by cases b <;> rfl⟩⟩
  · simp only [gift, if_neg h] at hr
    rw [(PMF.mem_support_pure_iff _ _).1 hr]
    exact ⟨rfl, (if_neg h).symm, fun e => absurd e h⟩

theorem fixed_kits (noise : Name → PMF Pair) (b : Name) (x : Order p) (M : Mat) (a : p.Helper) (e : s.kits b = x.kits) :
    ∀ r ∈ (fixed (oracles g H) (hand s.C s.Cs (s.point g b a) (s.ν b) M a noise b x)).support, ∀ t : Fin p.most, R.κ * t < x.kits →
      r.kits t = s.rows g (.kits b t) x.signers a := fun r hr t ht => by
  rw [hand, fixed_bind] at hr
  obtain ⟨_, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  rw [fixed_bind, fixed_each (a := fun t : Fin p.most => if R.κ * t < x.kits then s.rows g (.kits b t) x.signers a else 0) _ fun t => by
    split_ifs
    exacts [congrArg (fun n => PMF.pure ((s.point g b a).rows n _ a _ _)) e.symm, rfl], PMF.pure_bind, fixed_bind] at hr
  obtain ⟨_, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  rw [fixed_bind] at hr
  obtain ⟨_, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  rw [(PMF.mem_support_pure_iff _ _).1 hr]
  exact if_pos ht

variable {s} {ε ε' : ℝ}
theorem honest_sum {β : Type} [AddCommMonoid β] (y : Item) (T : Finset p.Holder) (f : p.Helper → p.Holder → β) :
    ∑ j ∈ T, s.honest y (f · j) = s.honest y fun a => ∑ j ∈ T, f a j := by
  funext t; rw [Finset.sum_apply]; unfold Scene.honest; split_ifs <;> simp
/-- **What the coordinator reads is the term on the true values.** -/
theorem read_eq (h : Fine s.C s.C' s.Cs R ε ε') (l : Label R) : s.read g l = term (s.held g l.listing.signers l.position)
    (s.honest (.attempt l.position.attempt) (s.parts g l.listing.signers l.position.attempt))
    (s.honest (.coin l.listing.coin) fun a => ∑ j ∈ l.listing.signers \ s.Cs, g (.seeds l.listing.coin) a j) l := by
  simp only [Scene.read, Scene.sent, sum_add_distrib]
  rw [Proof.Pad.sum_signed, add_zero, term_sum, ← term_add, add_zero, add_zero, honest_sum, honest_sum]
  refine term_congr (fun k x hx => ?_) _ _
  have grp : k.group = (homes (R := R) l.listing.signers l.position k.group).group := by cases k <;> rfl
  simp only [Pi.add_apply, Finset.sum_apply, Scene.known, Scene.held]
  generalize homes (R := R) l.listing.signers l.position k.group = z at grp
  rw [← Grid.weigh_sum, Grid.weigh_off, ← Grid.weigh_add,
    ← Mine.weigh_packed h.rings (s.values g z.batch) s.C' (s.ν z.batch).slot (s.ν z.batch).points h.card (s.count z) z z k hx.slots]
  refine Grid.weigh_congr (fun a ha _ => ?_) x
  split_ifs with c
  · rw [zero_add, Mine.fill_mem h.rings _ _ _ _ (h.sub c)]
  · simp only [Scene.rows, Mine.rows, if_pos (And.intro grp ha), Scene.point]; abel

end OutsideTables.Wire.Controls.Sums
