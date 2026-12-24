import OutsideTables.Proof.Wire.Screens.Facts
import OutsideTables.Proof.Wire.Grid

/-! # The true values under the labels of a position, and what a later board keeps of them -/
noncomputable section
namespace OutsideTables.Wire.Screens
open Common SeedEngine Finset Function Classical
open MoulinTables (Name Item Position Fp)
variable {p : Profile} {R : Rings p} (C : Finset p.Helper) (Cs : Finset p.Holder)

variable (R) in
abbrev Guard := GuardP R × Guard2 R
variable (R) in
abbrev Sums := p.Place → R.Tok × (Bool → R.K)
/-- What a corrupt sender adds. -/
def part (W : Desk R) (z : Home p) (k : Kind) (a : p.Helper) : k.Val R :=
  ((W.naming z.batch).points a).packed (((W.book.orders z.batch).map (·.kits)).getD 0) z a k
/-- The value of `rest` on the rows `r`. -/
def restOf (W : Desk R) (l : Label R) (r : Fin 3 → p.Helper → Rows R) : l.Msg :=
  term (fun k => let z := homes (R := R) l.listing.signers l.position k.group
    (k.grid R).weigh (R.senders z k) ∅ fun a => if a ∈ C then part W z k a else r k.group a k) 0 0 l
/-- The cells of the rows of a position. -/
def rowCell (l : Listing p) (i : ℕ) (g : Fin 3) : Cell R := .inr (.rows (homes (R := R) l.signers (l.at i) g))
/-- The verdict bit at a told number. -/
def bitAt (B : Board R) (κ : Name) (v : Fp) : R.K := (B.values κ.unpair.1 0 0).bit κ (cellOf p v)
/-- What the screens hide: `λ(D - D*)` and `λ'(1 + b)`. -/
def inner (B : Board R) (l : Listing p) (i : ℕ) (π : Pick) (v : Fp) (lock : R.L × R.K) : R.L × R.K :=
  ((B.number l i π - v) • lock.1, lock.2 * (1 + bitAt B (l.at i).kit v))
def screens (g : Guard R) : R.L × R.K := (g.1.1, g.2.1)
/-- The sums under Answer, for the tokens `κ`, the wraps `w`, the factors of `g` and the values `y = e + a`. -/
def sums (κ : Sums R) (w : p.Place → Wrap R) (g : Guard R) (y : R.L × R.K) (lock : R.K) : Sums R := fun t =>
  ((κ t).1 + R.circ (g.1.2 t) y.1, fun b => (κ t).2 b + g.2.2 t b * (y.2 + if b then 0 else lock) + ∑ t', w t' t b)
/-- The true `e^P` and `e²`. -/
def told (B : Board R) (l : Listing p) (i : ℕ) (π : Pick) (v : Fp) (r : R.L × R.K) : R.L × R.K := ∑ j ∈ l.signers \ Cs, B.sent (.open l i π v) j + r

variable {C Cs} {B B' : Board R} {l : Listing p} {i : ℕ} {π : Pick} {v : Fp}
theorem rest_eq {Q : Type} {A : Q → Type} (W : Desk R) (l : Label R) : (rest C W l : Making R Q A l.Msg) =
    restOf C W l <$> each 3 fun g => mine (.rows (homes (R := R) l.listing.signers l.position g)) := rfl

/-- The values of the kit of a position. -/
theorem held_kit (h : B.Holds C l.signers (.kit (l.at i).kit)) (L : Label R) (e : L.listing = l ∧ L.position = l.at i) (lock g) :
    let s : Slot R := slotOf (l.at i).kit.unpair.2; let V := B.values (l.at i).kit.unpair.1 0 0; let m := (V.wiresP (l.at i).kit).1
    B.held L lock g .wiresP s = (m, g.1) ∧ B.held L lock g .wires2 s = g.2 ∧
    B.held L lock g .prodP s = (m • lock.1, fun t => R.circ (g.1.2 t) g.1.1) ∧
    B.held L lock g .prod2 s = (fun j => lock.2 * V.bit (l.at i).kit j, fun t b => g.2.2 t b * (g.2.1 + if b then 0 else lock.2)) := by
  obtain ⟨J, a, ⟨-, b⟩, -⟩ := h
  simp only [batch, named, Option.mem_def] at a b
  have k : homes (R := R) L.listing.signers L.position 2 = .kits (l.at i).kit.unpair.1 ((l.at i).kit.unpair.2 / R.κ) := by rw [e.2]; rfl
  simp only [Board.held, Kind.group, k, Home.batch, a, Mine.vectors, div_add_slotOf, Option.map_some, Option.getD_some, b, if_true, nameOf,
    Nat.pair_unpair, Board.values]
  exact ⟨trivial, trivial, trivial, trivial⟩
theorem along_smul (c) (u : Slot R → Fin 256 → Fp) (g : Fin 256 → Fp) (r : Fp) (x : R.L) :
    along c (fun s t => u s t • x) (fun i => g i • x) (r • x) = along c u g r • x := by
  simp only [along, add_smul, sum_smul, smul_assoc]
theorem term_mask (lock g π') : term (B.held (.mask l i π) lock g) π' 0 (.mask l i π : Label R) = B.number l i π := by
  have k : (B.held (.mask l i π) lock g .wiresP (slotOf (l.at i).kit.unpair.2)).1 = (B.held (.mask l i π) 0 0 .wiresP (slotOf (l.at i).kit.unpair.2)).1 := by
    have k : homes (R := R) (Label.mask l i π : Label R).listing.signers (Label.mask l i π : Label R).position 2 =
      .kits (l.at i).kit.unpair.1 ((l.at i).kit.unpair.2 / R.κ) := rfl
    simp only [Board.held, Kind.group, k, Mine.vectors, Board.values]
    split_ifs <;> rfl
  exact congrArg (along π.chal _ _) k
theorem number_eq (h : B.Holds C l.signers (.kit (l.at i).kit)) : B.number l i π = along π.chal (B.held (.mask l i π) 0 0 .second)
    (B.values 0 0 0).gram ((B.values (l.at i).kit.unpair.1 0 0).wiresP (l.at i).kit).1 :=
  congrArg (along π.chal _ _) (congrArg Prod.fst (held_kit h (.mask l i π) ⟨rfl, rfl⟩ 0 0).1)
theorem term_open (h : B.Holds C l.signers (.kit (l.at i).kit)) (lock g π') :
    term (B.held (.open l i π v) lock g) π' 0 (.open l i π v : Label R) = inner B l i π v lock - screens g := by
  obtain ⟨a, b, c, d⟩ := held_kit h (.open l i π v) ⟨rfl, rfl⟩ lock g
  refine Prod.ext ?_ ?_
  · show along π.chal (B.held _ lock g .secondProd) (B.held _ lock g .keyProd 0) (B.held _ lock g .prodP (slotOf (l.at i).kit.unpair.2)).1 -
      v • lock.1 - (B.held _ lock g .wiresP (slotOf (l.at i).kit.unpair.2)).2.1 = (B.number l i π - v) • lock.1 - g.1.1
    rw [a, c, number_eq h, sub_smul, ← along_smul]; rfl
  · show lock.2 + (B.held _ lock g .prod2 (slotOf (l.at i).kit.unpair.2)).1 (cellOf p v) - (B.held _ lock g .wires2 (slotOf (l.at i).kit.unpair.2)).1 =
      lock.2 * (1 + bitAt B (l.at i).kit v) - g.2.1
    rw [b, d, mul_add, mul_one]; rfl
theorem term_answer (h : B.Holds C l.signers (.kit (l.at i).kit)) (e lock g) (κ : Sums R) (w : p.Place → Wrap R) :
    term (B.held (.answer l i π v e) lock g) (fun t => (0, w t, κ t)) 0 (.answer l i π v e : Label R) = sums κ w g (e + screens g) lock.2 := by
  obtain ⟨a, b, c, d⟩ := held_kit h (.answer l i π v e) ⟨rfl, rfl⟩ lock g
  funext t
  refine Prod.ext ?_ (funext fun x => ?_)
  · show (κ t).1 + R.circ ((B.held _ lock g .wiresP (slotOf (l.at i).kit.unpair.2)).2.2 t) e.1 +
      (B.held _ lock g .prodP (slotOf (l.at i).kit.unpair.2)).2 t = (κ t).1 + R.circ (g.1.2 t) (e.1 + g.1.1)
    rw [a, c, map_add, add_assoc]
  · show (κ t).2 x + (B.held _ lock g .wires2 (slotOf (l.at i).kit.unpair.2)).2 t x * e.2 +
      (B.held _ lock g .prod2 (slotOf (l.at i).kit.unpair.2)).2 t x + ∑ t', w t' t x =
      (κ t).2 x + g.2.2 t x * (e.2 + g.2.1 + if x then 0 else lock.2) + ∑ t', w t' t x
    rw [b, d]; ring

/-! ## What a later board keeps -/
theorem Next.values (n : Next B B') (k : B.key ≠ none) {b J} (h : B.jobs b = some J) (lock g) : B'.values b lock g = B.values b lock g := by
  simp only [Board.values, n.key k, h, n.jobs _ _ h]
theorem Next.bit (n : Next B B') (k : B.key ≠ none) (h : Stands C B l i) : bitAt B' (l.at i).kit v = bitAt B (l.at i).kit v := by
  obtain ⟨J, a, -⟩ := h.2
  exact congrArg (fun m : Mine R => m.bit _ _) (n.values k a 0 0)
theorem Next.number (n : Next B B') (k : B.key ≠ none) (h : Stands C B l i) : B'.number l i π = B.number l i π := by
  obtain ⟨J, a, -⟩ := h.1; obtain ⟨J', a', -⟩ := h.2
  have a : B.jobs (l.at i).attempt.unpair.1 = some J := a
  have a' : B.jobs (l.at i).kit.unpair.1 = some J' := a'
  have e₁ : B'.held (.mask l i π) 0 0 .second = B.held (.mask l i π) 0 0 .second := by
    funext s t
    show ((B'.values (l.at i).attempt.unpair.1 0 fun _ => 0).vectors 0 (.attempt (l.at i).attempt) .second s t) =
      (B.values (l.at i).attempt.unpair.1 0 fun _ => 0).vectors 0 (.attempt (l.at i).attempt) .second s t
    rw [n.values k a]
  have e₂ : (B'.values 0 0 0).gram = (B.values 0 0 0).gram := by simp only [Board.values, n.key k]
  rw [number_eq h.2, number_eq (n.holds h.2), e₁, e₂, n.values k a']
theorem vectors_key {m m' : Mine R} (e : m.toKeyPart = m'.toKeyPart) {x : Kind} (g : x.group = 0) {k k' z} : m.vectors k z x = m'.vectors k' z x := by
  obtain ⟨m⟩ := m; obtain ⟨m'⟩ := m'; cases e
  cases x <;> first | rfl | cases g
theorem Next.rest (n : Next B B') (k : B.key ≠ none) (h : Stands C B l i) (r) :
    restOf C B'.desk (.open l i π v) r = restOf C B.desk (.open l i π v) r := by
  obtain ⟨J, a, -⟩ := h.1; obtain ⟨J', a', -⟩ := h.2
  have a : B.jobs (l.at i).attempt.unpair.1 = some J := a
  have a' : B.jobs (l.at i).kit.unpair.1 = some J' := a'
  have key : B'.desk.key = B.desk.key := by simp only [Board.desk, n.key k]
  have at' {b J} (h : B.jobs b = some J) (z : Home p) (e : z.batch = b) (x) : part B'.desk z x = part B.desk z x := by
    have o : B'.desk.book.orders b = B.desk.book.orders b := by simp only [Board.desk, h, n.jobs _ _ h]
    have : B'.desk.named b = B.desk.named b := by simp only [Board.desk, h, n.jobs _ _ h]
    funext c; simp only [part, e, o, Desk.naming, this, key]
  have all (x : Kind) : part B'.desk (homes (R := R) l.signers (l.at i) x.group) x = part B.desk (homes (R := R) l.signers (l.at i) x.group) x := by
    have zero (x : Kind) (g : x.group = 0) : part B'.desk (.enrol l.signers) x = part B.desk (.enrol l.signers) x := by
      funext c
      exact congrArg ((x.grid R).pack _ c) (vectors_key (congrFun key c) g)
    cases x
    all_goals first | exact zero _ rfl | exact at' a _ rfl _ | exact at' a' _ rfl _
  simp only [restOf, Label.listing, Label.position, all]
theorem Next.inner (n : Next B B') (k : B.key ≠ none) (h : Stands C B l i) (lock) : inner B' l i π v lock = inner B l i π v lock := by
  simp only [Screens.inner, n.number k h, n.bit k h]
theorem Next.told (n : Next B B') (d : Done Cs B (.open l i π v)) (r) : told Cs B' l i π v r = told Cs B l i π v r :=
  congrArg (· + r) (sum_congr rfl fun _ hj => n.sent _ _ (d.2 hj))
theorem Stands.key {cap} (j : Jobs C cap B) (h : Stands C B l i) : B.key ≠ none := by
  obtain ⟨J, a, -⟩ := h.1; exact (j.fine _ _ a).2
theorem bit_cases {cap} (j : Jobs C cap B) (h : Stands C B l i) : bitAt B (l.at i).kit v = 0 ∨ bitAt B (l.at i).kit v = 1 := by
  obtain ⟨J, a, -⟩ := h.2
  have a : B.jobs (l.at i).kit.unpair.1 = some J := a
  simpa only [bitAt, Board.values, a, Option.map_some, Option.getD_some] using (j.fine _ _ a).1.1 _ _

end OutsideTables.Wire.Screens
