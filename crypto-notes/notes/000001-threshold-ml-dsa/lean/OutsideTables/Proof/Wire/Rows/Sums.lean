import OutsideTables.Proof.Wire.Rows.Forms

/-! # Rows and sums of shares, from the relation between the tables -/
noncomputable section
namespace OutsideTables.Wire.RowStep
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables (Name Item Position)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Helper} {Cs : Finset p.Holder} {ε ε' : ℝ} {B : Board R} {T U T' : Cells R} {z : Home p}

variable (C' B) in
/-- The points `m` are those that the table gives. -/
def Holding (T : Cells R) (b : Name) (a : p.Helper) (m : Mine R) : Prop := ∃ lock, ∃ g : Fin p.most → GuardP R × Guard2 R, T lockAt = some lock ∧
  (∀ i : Fin p.most, T (guardAt (nameOf b i)) = some (g i)) ∧ m = pointsAt C' B b lock (fun n => beyond g n.unpair.2) a
theorem Holding.ext {b a m} (h : Holding C' B T b a m) (e : Ext T U) : Holding C' B U b a m :=
  let ⟨l, g, a, b, c⟩ := h; ⟨l, g, e _ _ a, fun i => e _ _ (b i), c⟩
theorem Holding.lock {b a m} (h : Holding C' B T b a m) : T lockAt ≠ none := by obtain ⟨l, g, a, -⟩ := h; simp [a]
theorem Holding.guard {b a m} (h : Holding C' B T b a m) (i) (hi : i < p.most) : T (guardAt (nameOf b i)) ≠ none := by
  obtain ⟨l, g, -, a, -⟩ := h; simp [a ⟨i, hi⟩]
theorem Holding.packed {a m kits} (h : Holding C' B T z.batch a m) (hk : ∀ b t, z = .kits b t → kits = kitsOf B z ∧ kits ≤ p.most) :
    m.packed kits z a = packs C' B T z a := by
  obtain ⟨l, g, h₁, h₂, rfl⟩ := h
  have l' : lockOf T = l := by rw [lockOf, h₁]; rfl
  funext k
  simp only [packs, Mine.packed, l']
  refine congrArg _ (congrFun (vectors_congr (m' := pointsAt C' B z.batch l (guardOf T) a) (key_points rfl ..) (fun n _ => by rfl) ?_) k)
  rintro b t rfl
  refine ⟨(hk b t rfl).1, fun i hi => ?_⟩
  have lt := hi.trans_le (hk b t rfl).2
  have : guardOf T (nameOf b i) = beyond g i := by rw [beyond, dif_pos lt]; exact congrArg (Option.getD · 0) (h₂ ⟨i, lt⟩)
  simp only [pointsAt, Mine.fill, Board.values, this, Nat.unpair_pair, and_self]
theorem Rowed.rows {r w a} {m : Mine R} {kits} (h : Rowed C' Cs B T z r w) (e : m.packed kits z a = packs C' B T z a) :
    m.rows kits z a (signersOf B z \ Cs) r = fun k => if k.group = z.group ∧ a ∈ R.senders z k then w a k else 0 := by
  funext k; rw [Mine.rows, e, h a k]

theorem held_eq (l : Label R) (lock) (g : Name → GuardP R × Guard2 R) {k : Kind} {s : Slot R} (h : Reads l.position k s) :
    let z := homes (R := R) l.listing.signers l.position k.group
    B.held l lock (g l.position.kit) k s = (B.values z.batch lock g).vectors (kitsOf B z) z k s := by
  intro z
  rcases h with ⟨h, -⟩ | h | ⟨h, rfl⟩
  · have e : z = .enrol l.listing.signers := by simp only [z, h]; rfl
    refine congrFun (congrFun (vectors_congr (m := B.values z.batch lock fun _ => g l.position.kit) (m' := B.values z.batch lock g)
      (kits := kitsOf B z) (z := z) rfl (fun _ _ => rfl) ?_) k) s
    simp [e]
  · have e : z = .attempt l.position.attempt := by simp only [z, h]; rfl
    refine congrFun (congrFun (vectors_congr (m := B.values z.batch lock fun _ => g l.position.kit) (m' := B.values z.batch lock g)
      (kits := kitsOf B z) (z := z) rfl (fun _ _ => rfl) ?_) k) s
    simp [e]
  · have e : z = .kits l.position.kit.unpair.1 (l.position.kit.unpair.2 / R.κ) := by simp only [z, h]; rfl
    show (B.values z.batch lock fun _ => g l.position.kit).vectors (kitsOf B z) z k _ = _
    generalize kitsOf B z = n
    rw [e]
    cases k <;> simp only [Mine.vectors, Board.values, div_add_slotOf, Nat.pair_unpair]
set_option synthInstance.maxSize 1024 in
/-- **The shares of the honest signers sum to the values less what is known.** -/
theorem sum_shares (F : Fine C C' Cs R ε ε') (l : Label R) {r : Fin 3 → Streams R} {w : Fin 3 → p.Helper → Rows R} (π : p.Holder → p.Place → Parts R)
    (e : p.Holder → Seeds p) : let S := l.listing.signers; let z := homes (R := R) S l.position
    (∀ g, signersOf B (z g) = S ∧ Rowed C' Cs B T (z g) (r g) (w g)) →
    ∑ j ∈ S \ Cs, term (fun k => (k.grid R).weigh (R.senders (z k.group) k) C (r k.group k · j)) (π j) (e j) l =
      term (B.held l (lockOf T) (guardOf T l.position.kit)) (∑ j ∈ S \ Cs, π j) (∑ j ∈ S \ Cs, e j) l -
        term (fun k => let y := z k.group; let kits := ((B.desk.book.orders y.batch).map (·.kits)).getD 0
          (k.grid R).weigh (R.senders y k) ∅ fun a => if a ∈ C then ((B.desk.naming y.batch).points a).packed kits y a k else w k.group a k) 0 0 l := by
  intro S z h
  rw [term_sum, ← term_sub, sub_zero, sub_zero]
  refine term_congr (fun k s hs => ?_) _ _
  have kits : ((B.desk.book.orders (z k.group).batch).map (·.kits)).getD 0 = kitsOf B (z k.group) := by
    simp only [Board.desk, kitsOf, Option.map_map]; rfl
  simp only [Finset.sum_apply, Pi.sub_apply, kits]
  rw [held_eq l _ _ hs, ← Mine.weigh_packed F.rings _ C' (B.desk.naming (z k.group).batch).slot (B.desk.naming (z k.group).batch).points F.card _ _
    (z k.group) k hs.slots, ← Grid.weigh_sub, ← Grid.weigh_sum, Grid.weigh_off]
  refine Grid.weigh_congr (fun a _ _ => ?_) s
  split_ifs with ha
  · rw [Mine.fill_mem F.rings _ _ _ _ (F.sub ha), sub_self]
  · rw [(h _).2 a k, (h _).1]; exact (sub_sub_cancel _ _).symm

end OutsideTables.Wire.RowStep
