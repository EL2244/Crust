import SeedEngine.Witness.PackedSetting
import SeedEngine.Witness.ProgramBundled
import SeedEngine.Witness.ProgramAtSize

/-! # A packed program under the bound `2⁻¹²⁰`

For each kind, slot and lane the program keeps a product of two drawn values in round 1, and opens the kept wire plus a third drawn
value at a bare place in round 2. All places of one kind and round travel in one bundle. Each of the three rings folds five times
by eight. -/
noncomputable section
namespace SeedEngine.Witness.Wide
open Finset Function Classical Common Setting Proof.Plain

variable (Z : Wide)

/-- A drawn value of a cell, in its slot. -/
def drawn (x : Z.Cell) (i : Fin 3) : Z.setting.Wire (Z.kind x.1) :=
  .drawn x.2.1 fun t => ⟨(Z.kind x.1).up (t.1 x i), (Z.kind x.1).up_mem _⟩

/-- The kept wire of a cell, as mask plus reply. -/
def kept (x : Z.Cell) : Z.setting.Wire (Z.kind x.1) := .held (G := Z.setting) (x, false) x.2.1 none fun t => t.2 x

/-- The roles. -/
def role : (p : Z.Place) → Z.setting.Role (Z.kind p.1.1)
  | (x, false) => .kept univ ⟨[(Z.drawn x 0, Z.drawn x 1)], []⟩
  | (x, true) => .opened univ ⟨[], [Z.kept x, Z.drawn x 2]⟩ .bare

/-- The program before its places are packed. Its outputs are the kept wires. -/
def core : Z.setting.Program where
  preparers := univ
  targets := univ
  round p := if p.2 then 2 else 1
  role := Z.role
  mask p t := t.2 p.1
  maskSlot p := p.1.2.1
  depth := 2
  test _ _ := True
  allowed _ _ := True
  claim c := c.elim
  reads _ c := c.elim
  needs _ l := l.elim
  out s o := some ⟨Z.kept ⟨s, o⟩, none, ∅⟩
  early _ _ := ()
  late _ _ := ()
  dealers := ∅
  numbers _ := ∅
  weight _ l := l.elim
  bit _ l := l.elim
  factor _ l := l.elim
  side ι := ι.2.elim
  tied := 0
  layers _ := 0
  leafAt _ _ := none
  wide := univ
  narrow := univ
  into := Z.ways
  lines := univ.toList
  pair l := (match l with | .place p => some p | _ => none, none)
  scale _ _ := 1
  blocks _ := List.replicate 5 8
  layout _ _ i := some i

/-- The way of a place into a bundle of its kind. -/
def pack (p : Z.Place) (b : Row3 × Bool) : (Z.kind p.1.1).Pack (Z.carrier b.1) :=
  if h : p.1.1 = b.1 then h ▸ Z.way p.1.1 p.1.2.2 else default

/-- The program. -/
def program : Z.setting.Program := bundled Z.core (fun p => some (p.1.1, p.2)) Z.pack

/-- Strings are numbers. -/
def decode (M : Type) [Finite M] (i : ℕ) : Option M := if h : i < Nat.card M then some ((Finite.equivFin M).symm ⟨i, h⟩) else none

theorem decode_encode {M : Type} [Finite M] (m : M) : decode M (Finite.equivFin M m).val = some m :=
  (dif_pos (Finite.equivFin M m).2).trans (congrArg some (Equiv.symm_apply_apply _ m))

/-- The profile. Each list of salts names the program, and all rings have rows. -/
def profile : Z.setting.Profile where
  parse x := some ⟨Z.program, x, fun _ c => c.elim⟩
  read _ _ i := decode Z.setting.Msg i
  used := univ
  rowed := univ
  width := 256

/-- The sources in a stream. -/
def layout : Z.setting.Layout := ⟨Z.Src, Prod.fst, .refl _⟩

theorem unlinked : ¬ Z.core.Linked := not_nonempty_empty

theorem placed {P : Z.setting.Program} {l : Prop} {k} (w : Z.setting.Wire k) : P.Placed l w := ⟨fun _ c => c.elim, fun _ l => l.elim⟩

theorem card_place : Fintype.card Z.Place ≤ 3 * (256 * 8) * 2 := by
  have κ : Z.κ ≤ 256 := le_trans (Nat.le_add_left _ _) Z.room
  have three : Fintype.card Row3 = 3 := rfl
  rw [Fintype.card_prod, Fintype.card_sigma, Fintype.card_bool]
  refine Nat.mul_le_mul_right _ ((sum_le_card_nsmul _ _ (256 * 8) fun s _ => ?_).trans (by simp [three]))
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact Nat.mul_le_mul κ (by cases s <;> decide)

variable {Z}

theorem shape (many : 2 * Z.f + 1 ≤ Z.N) : Z.core.Shape Z.profile := by
  have two : 2 * Z.f + 1 ≤ #(univ : Finset (Fin Z.N)) := by simpa using many
  have one : Z.f + 1 ≤ #(univ : Finset (Fin Z.N)) := by omega
  have checks (s : Row3) : Z.core.Checks s := by cases s; exacts [⟨.two, rfl⟩, ⟨.more (), rfl⟩, ⟨.odd (), rfl⟩]
  refine ⟨⟨Subset.rfl, two⟩, fun ⟨x, r⟩ => ?_, one_le_two, fun c => c.elim, fun s o u k => ?_, fun h => absurd h Z.unlinked,
    fun j hj => absurd hj (notMem_empty _), fun ι => ι.2.elim, ⟨Subset.rfl, two⟩, ⟨Subset.rfl, one⟩, fun _ _ _ => mem_univ _,
    ⟨nodup_toList _, fun l => mem_toList.2 (mem_univ l)⟩,
    fun c => ⟨le_rfl, fun b hb => by rw [List.eq_of_mem_replicate hb]; norm_num, fun _ => mem_univ _⟩, fun c o W v s => ?_, nofun,
    fun _ a b => absurd b a.not_ge, nofun, Program.fair_first rfl rfl, fun _ _ j hj => absurd hj (notMem_empty _),
    fun j hj => absurd hj (notMem_empty _), fun h => absurd h Z.unlinked, Program.joins_alone rfl⟩
  · cases r
    · refine ⟨⟨le_rfl, ⟨Subset.rfl, one, fun _ => two⟩, ⟨fun t ht => ?_, nofun⟩, checks _⟩, one_le_two⟩
      cases List.mem_singleton.1 ht
      exact ⟨Z.placed _, Z.placed _, rfl⟩
    · exact ⟨⟨one_le_two, ⟨Subset.rfl, one, fun _ => two⟩, ⟨nofun, fun _ _ => Z.placed _⟩, checks _⟩, le_rfl⟩
  · cases k
    exact ⟨Z.placed _, nofun⟩
  · have le := entries_le Z.core c o W v s 1 (row_prods_le _ _ o W v 1 (fun ⟨x, r⟩ S φ _ h => by
      cases r <;> rcases h with h | ⟨_, h⟩ <;> cases h <;> simp) (fun a => a.elim) fun _ _ => le_rfl)
    have a : Fintype.card Z.setting.Line ≤
      Fintype.card Z.Place + (Fintype.card Empty + (2 + Fintype.card (Fin Z.N) * (parts 0 + 1))) := card_line Z.setting
    have b := Z.card_place
    have c' := Z.room
    rw [Fintype.card_fin, Fintype.card_empty, show parts 0 + 1 = 1 from rfl] at a
    rw [show Z.core.lines = univ.toList from rfl, length_toList, card_univ] at le
    rw [if_pos (show Z.core.Folds c from nofun), Program.products_alone rfl]
    refine fun i hi => ⟨i, ⟨?_, rfl⟩, fun m hm => Option.some.inj hm.2⟩
    show i < 32768
    omega

theorem plain : Z.core.Plain Z.layout := by
  have built {v A B} (x i) : Z.core.Built Z.layout v A B (Z.drawn x i) :=
    .family (G := Z.setting) (L := Z.layout) (k := Z.kind x.1) _ _ fun a : Z.Src => ⟨(Z.kind x.1).up (a x i), (Z.kind x.1).up_mem _⟩
  have held {v A B} (x) (h : A (x, false)) : Z.core.Built Z.layout v A B (Z.kept x) :=
    .kept (G := Z.setting) (P := Z.core) (p := (x, false)) h rfl
  refine ⟨⟨⟨fun a b h h' => Prod.ext h (funext fun x => h' (x, false) trivial), fun a m => ⟨(a.1, fun x => m (x, false)), rfl, ?_⟩⟩,
    fun ⟨x, r⟩ => ?_, fun c => c.elim, fun j hj => absurd hj (notMem_empty j), fun ι => ι.2.elim,
    fun s o u h => ?_, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩, fun ⟨x, r⟩ ⟨S, φ, h⟩ => by cases r <;> cases h⟩
  · rintro ⟨x, _ | _⟩ h
    exacts [rfl, h.elim]
  · cases r
    · refine ⟨fun t ht => ?_, nofun⟩
      cases List.mem_singleton.1 ht
      exact ⟨built _ _, built _ _, rfl⟩
    · refine ⟨nofun, fun w hw => ?_⟩
      rcases List.mem_pair.1 hw with rfl | rfl
      exacts [held _ one_lt_two, built _ _]
  · cases h
    exact ⟨held _ trivial, Z.exact _⟩

theorem separates : Z.core.Separates := by
  have lies {c l} (h : Z.core.Lies c l) : ∃ p, l = .place p := by
    cases l with
    | place p => exact ⟨p, rfl⟩
    | claim n => exact n.elim
    | coin b => exact absurd h.2 Z.unlinked
    | layer j i => exact (i.cast (rfl : parts 0 = 0)).elim0
    | leaves j => exact absurd h.2 (notMem_empty j)
  refine pairsSeparate _ _ (fun c l l' h h' e => ?_) fun _ _ _ => isUnit_one
  obtain ⟨p, rfl⟩ := lies h
  obtain ⟨p', rfl⟩ := lies h'
  exact congrArg _ (Option.some.inj (congrArg Prod.fst e))

theorem when_bundle (p : Z.Place) : Z.program.round p = Z.program.when (.bundle (p.1.1, p.2)) :=
  round_bundle rfl fun _ e => congrArg (fun b : Bool => if b then 2 else 1) (Prod.mk.inj (Option.some.inj e)).2

/-- The places of a bundle in one slot are its lanes. -/
theorem members (b : Row3 × Bool) (s : Fin Z.κ) (p : Z.Place) :
    Z.program.bundle p = some b ∧ Z.program.maskSlot p = s ↔ ∃ c : Fin b.1.lanes, (⟨b.1, s, c⟩, b.2) = p :=
  ⟨fun ⟨h, k⟩ => by cases h; cases k; exact ⟨p.1.2.2, rfl⟩, fun ⟨c, h⟩ => h ▸ ⟨rfl, rfl⟩⟩

theorem lanes_injective (b : Row3 × Bool) (s : Fin Z.κ) : Injective fun c : Fin b.1.lanes => ((⟨b.1, s, c⟩, b.2) : Z.Place) :=
  fun _ _ e => congrArg Prod.snd (eq_of_heq (Sigma.mk.inj (congrArg Prod.fst e)).2)

theorem good (spare : Z.program.Spare) : Z.program.Good (Z.core.natural Z.layout 0) Z.profile := by
  have many : 2 * Z.f + 1 ≤ Z.N := by
    have a : 2 * Z.f + Fintype.card (Fin Z.κ) ≤ #(univ : Finset (Fin Z.N)) := spare.1
    have := NeZero.pos Z.κ
    simp only [Fintype.card_fin, card_univ] at a
    omega
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := plainRules _ _ _ _ 0 (shape many) plain
  refine good_bundled ⟨shape many, separates, fun _ _ _ c => c.elim, h₁, h₂, h₃, h₄, h₅, fun h => absurd h Z.unlinked⟩ ?_
  rintro ⟨x, r⟩ _ ⟨⟩
  refine ⟨spare, ?_⟩
  cases r
  · refine ⟨when_bundle (x, false), fun t ht => ?_, nofun⟩
    cases List.mem_singleton.1 ht
    exact ⟨rfl, rfl, rfl⟩
  · refine ⟨when_bundle (x, true), nofun, fun w hw => ?_⟩
    rcases List.mem_pair.1 hw with rfl | rfl <;> rfl

/-- **A packed program under the bound,** for all sizes and families of keys that meet the rule on spare parties. -/
theorem packed_at_size (spare : Z.program.Spare) : Close Z.profile := by
  have room := Z.room
  have ok : Z.profile.Ok fun _ => Z.core.natural Z.layout 0 := by
    refine ⟨fun x y e => ?_, show 2 ≤ 256 by norm_num, ⟨.two, mem_univ _⟩, Subset.rfl⟩
    cases e
    refine ⟨good spare, ((Exact.fields_le (G := Z.setting) _ fun _ c => Empty.elim c).trans_eq (Fintype.card_fin _)).trans ?_⟩
    show Z.N ≤ 256
    omega
  refine ⟨Z.setting_ok, Z.sized, Z.rings _, _, ok, fun α A N hN a b c d e =>
    atSize _ Z.setting_ok _ _ ok 256 Z.sized (Z.rings _) α A N hN ⟨?_, e, d, c, show 256 ≤ 2 ^ 32 by norm_num⟩⟩
  change N.hashes + (2 + (Fintype.card (Fin Z.N) + 1) * parts 0) * N.steps ≤ _
  rw [show parts 0 = 0 from rfl]
  omega

variable (Z) in
/-- **What the program holds.** Each cell has a kept product and a bare open place in its slot. A bundle carries eight bits, eight
values modulo 16 or one residue in each slot, and no place has senders of its own. Each ring folds and checks one kind. -/
theorem packed_holds : (∀ x : Z.Cell, (∃ φ, Z.program.role (x, false) = .kept univ φ ∧ φ.prods ≠ []) ∧ Z.program.Opens (x, true) .bare) ∧
    (∀ b s, #{p | Z.program.bundle p = some b ∧ Z.program.maskSlot p = s} = b.1.lanes) ∧
    (∀ p, Z.program.senders (.prog p) = ∅) ∧ (∀ c, Z.program.Folds c ∧ ∃ p, Z.program.Lies c (.place p)) ∧
    Fintype.card (Z.kind .bit).V = 2 ∧ Fintype.card (Z.kind .word).V = 16 ∧ Fintype.card (Z.kind .res).V = q := by
  refine ⟨fun x => ⟨⟨_, rfl, nofun⟩, _, _, rfl⟩, fun b s => ?_, fun ⟨x, r⟩ => by cases r <;> rfl, fun c => ⟨nofun, ?_⟩,
    ZMod.card 2, ZMod.card 16, ZMod.card q⟩
  · refine Eq.trans ?_ ((card_image_of_injective univ (lanes_injective b s)).trans (card_fin _))
    exact congrArg card (Finset.ext fun p => by simpa using members b s p)
  · rcases c with _ | _ | _
    exacts [⟨(⟨.bit, 0, 0⟩, false), .inl ⟨_, _, rfl⟩, rfl⟩, ⟨(⟨.res, 0, 0⟩, false), .inl ⟨_, _, rfl⟩, rfl⟩,
      ⟨(⟨.word, 0, 0⟩, false), .inl ⟨_, _, rfl⟩, rfl⟩]

end SeedEngine.Witness.Wide
