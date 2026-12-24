import Refine.Seed.Proof.BatchTop.Machine.Calls

/-! # Dealings on both sides -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Machine

open Aeneas Aeneas.Std varve Classical Finset Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Plan Env Member Body Ctx Step Inbox Got Post Part Point Dealing Slot Host Scene Act active nameOf
  runOf frameOf countedOf seedOf context view under catchUp recorded seedsIn joinsIn trueDeal trueShare trueSlices trueRead
  keyPair capsule streamTo sharing parts dealing checked nodes valuesOf maskedOf extract slices note late)
open _root_.Seed.Phase.Real (In)
open _root_.Refine.Seed.Session (Wide rising parties present following packF unpackF setOfPoints words octets numbers sourceOf)
open _root_.Refine.Seed.SessionTop (Block ofBlock toBlock Posts fit vec ringOf ran Ct Vk Msg ctBytes tabled decoded)
open _root_.Refine.Seed.SessionTop.Proof.Machine (Bytes)
open _root_.Refine.Seed.Batch.Proof (Inv Core Many Joined Noted Under)
attribute [local irreducible] rising ofBlock toBlock List.ofFn vec keysWidth ranks squaresList

variable {st : setup.Setup} {G : Given st} {T : Posts} {Nm : Names st} {y : Y G}
  {K : List (Part F (τ G))} {μ : Member F (τ G)} {J : F → Option (Block 1568)} {ρ : Dig} {jk : F → Option Dig}
  {sk : Key} {j : F} {H : Calls} {w : ℕ}

variable (Nm μ J) in
/-- The frame of μ's batch with the joins J, on the code's side and on the game's. -/
abbrev frA : _root_.Seed.Phase.Frame F (types st) := ⟨Nm (μ.batch, μ.out), committee st \ μ.out, joinsDown J⟩
variable (μ J) in
abbrev frB : _root_.Seed.Phase.Frame F (τ G) := ⟨(μ.batch, μ.out), committee st \ μ.out, J⟩
variable (H μ w) in
abbrev pA : Plan F (types st) := plan H st (ground G) (#(committee st \ μ.out)) w
variable (y μ J) in
abbrev tB : _root_.Seed.Phase.Tables F (τ G) := (host y).tables (μ.batch, μ.out) J

/-! ## Cutting points -/

/-- The cut of a point, as a linear map. -/
def cutL (st : setup.Setup) (a : ℕ) (κ : Bool) :
    ((Batch.Places st → F) × (Fin 36 → F)) →ₗ[F] ((Batch.Places st → F) × (Fin 36 → F)) where
  toFun p := (cut a κ p.1, p.2)
  map_add' p q := Prod.ext (funext fun c => by simp only [cut, Prod.fst_add, Pi.add_apply]; split <;> simp) rfl
  map_smul' r p := Prod.ext (funext fun c => by simp only [cut, Prod.smul_fst, Pi.smul_apply]; split <;> simp) rfl
theorem cutPoint_eq (a : ℕ) (κ : Bool) (p : Point F (τ G)) : cutPoint a κ p = cutL st a κ p := rfl
theorem cutPoint_zero (a : ℕ) (κ : Bool) : cutPoint (G := G) a κ 0 = 0 := (cutL st a κ).map_zero
theorem cutPoint_add (a : ℕ) (κ : Bool) (p q : Point F (τ G)) : cutPoint a κ (p + q) = cutPoint a κ p + cutPoint a κ q :=
  (cutL st a κ).map_add p q
theorem cutPoint_sub (a : ℕ) (κ : Bool) (p q : Point F (τ G)) : cutPoint a κ (p - q) = cutPoint a κ p - cutPoint a κ q :=
  (cutL st a κ).map_sub p q
theorem cutPoint_through (a : ℕ) (κ : Bool) (L : Finset F) (g : F → Point F (τ G)) (x : F) :
    cutPoint a κ (through L g x) = through L (fun l => cutPoint a κ (g l)) x := by
  simp only [cutPoint_eq, through]
  exact (map_sum (cutL st a κ) _ _).trans (sum_congr rfl fun l _ => (cutL st a κ).map_smul _ _)
theorem cut_pointOf (a : ℕ) (κ : Bool) (l : List F) :
    cut a κ (pointOf st (len st κ a) l).1 = (pointOf st (len st κ a) l).1 := funext fun c => by
  unfold cut
  split
  · rfl
  · exact (if_neg ‹_›).symm
theorem len_pos (hk : keys st ≠ 0) (κ : Bool) (a : ℕ) : 0 < len st κ a := by
  have h := Batch.Proof.le_len (st := st) κ a
  refine Nat.pos_of_ne_zero fun z => ?_
  rw [z, Nat.zero_mul] at h
  have : 0 < keys st * (if κ then 8224 else 8268) := Nat.mul_pos (Nat.pos_of_ne_zero hk) (by split <;> omega)
  omega

/-! ## The shape of a part -/

theorem checked_none {τ : _root_.Seed.Phase.Types} {q : Plan F τ} {U : _root_.Seed.Phase.Tables F τ}
    {fr : _root_.Seed.Phase.Frame F τ} {i d l s} {p : Part F τ} (h : ¬ ∀ κ, p.2 κ = none ↔ l ∈ nodes q fr κ i) :
    checked q U fr i d l s p = none := if_neg fun k => h fun κ => (k κ).1
theorem shown_mono {A : Finset F} {i l : F} (h0 : l ≠ 0) (h : l ∈ shownAt st A i false) : l ∈ shownAt st A i true := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ((List.mem_cons.1 h).resolve_left h0)
  exact List.mem_map.2 ⟨k, List.mem_range.2 (by have := List.mem_range.1 hk; omega), rfl⟩
theorem take_block {b : List ℕ} (hb : Bytes b) (hl : 1568 ≤ b.length) : ofBlock (toBlock 1568 b) = b.take 1568 := by
  have : toBlock 1568 b = toBlock 1568 (b.take 1568) := funext fun i => by
    unfold toBlock
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take]
  rw [this]
  exact SessionTop.Proof.Machine.ofBlock_toBlock (fun x hx => hb x (List.mem_of_mem_take hx)) (by simp; omega)
/-- The part that bytes stand for is the failing one, or its cut is the part that they hold. -/
theorem partUp_cases (known : List (Part F (τ G))) (a : ℕ) {b : List ℕ} (hb : b ≠ []) :
    (parsed G a b = none ∧ partUp known a b = some (failing G)) ∨
      ∃ p u, parsed G a b = some p ∧ partUp known a b = some u ∧ (u = p ∨ cutPart a u = p) := by
  unfold partUp
  rw [if_neg hb]
  rcases parsed G a b with _ | p
  · exact .inl ⟨rfl, rfl⟩
  · refine .inr ⟨p, _, rfl, rfl, ?_⟩
    show (known.find? _).getD p = p ∨ cutPart a ((known.find? _).getD p) = p
    rcases hf : known.find? (cutPart a · = p) with _ | u
    · exact .inl rfl
    · exact .inr (by simpa using List.find?_some hf)
/-- Bytes of the shape that the reader's place asks for are read alike by partOf and parsed, and no others fit it. -/
theorem parsed_fits (a : ℕ) {node : Bool → Prop} (hn : node false → node true) {b : List ℕ} (hb : b ≠ []) :
    (∃ r, partOf st a node b = some (b.take 1568, r) ∧ 1568 ≤ b.length ∧
      parsed G a b = some (some (toBlock _ b), r) ∧ ∀ κ, (r κ).map (cutPoint (G := G) a κ) = r κ) ∨
    ((∀ u ∈ partOf st a node b, ¬ ∀ κ, u.2 κ = none ↔ node κ) ∧ ∀ p ∈ parsed G a b, ¬ ∀ κ, p.2 κ = none ↔ node κ) := by
  have pos : ∀ κ, 0 < packedLen (len st κ a + 36) := fun κ => by unfold packedLen; omega
  have p0 := pos false
  have p1 := pos true
  unfold partOf parsed
  dsimp only
  rw [if_neg hb]
  by_cases h : b.length = 1568 + (if node false then 0 else packedLen (len st false a + 36)) +
      (if node true then 0 else packedLen (len st true a + 36)) ∧ ∀ κ, node κ ∨ (unpackF ((b.drop (1568 + if κ then
        (if node false then 0 else packedLen (len st false a + 36)) else 0)).take
        (if node κ then 0 else packedLen (len st κ a + 36))) (len st κ a + 36)).isSome
  · rw [if_pos h]
    obtain ⟨hl, hr⟩ := h
    refine .inl ⟨_, rfl, by omega, ?_, fun κ => ?_⟩
    · by_cases n0 : node false
      · have n1 := hn n0
        rw [if_pos n0, if_pos n1] at hl
        rw [if_pos hl]
        exact congrArg some (Prod.ext rfl (funext fun κ => by cases κ <;> simp [n0, n1]))
      · have r0 := (hr false).resolve_left n0
        by_cases n1 : node true
        · rw [if_neg n0, if_pos n1] at hl
          rw [if_neg (by omega), if_pos (by omega)]
          simp only [if_neg n0, Bool.false_eq_true, if_false] at r0 ⊢
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 r0
          rw [hv]
          exact congrArg some (Prod.ext rfl (funext fun κ => by cases κ <;> simp [n0, n1, hv]))
        · have r1 := (hr true).resolve_left n1
          rw [if_neg n0, if_neg n1] at hl
          simp only [if_neg n0, if_neg n1] at r0 r1
          rw [if_neg (by omega), if_neg (by omega), if_pos ⟨hl, fun κ => by rw [Option.isSome_map]; cases κ; exacts [r0, r1]⟩]
          exact congrArg some (Prod.ext rfl (funext fun κ => by cases κ <;> simp [n0, n1]))
    · split
      · rfl
      · rw [Option.map_map]
        exact congrArg (Option.map · _) (funext fun l => Prod.ext (cut_pointOf a κ l) rfl)
  · rw [if_neg h]
    refine .inr ⟨fun u hu k => h ?_, fun p hp k => h ?_⟩
    · obtain rfl := Option.some.inj hu
      by_cases hl : b.length = 1568
      · have n : ∀ κ, node κ := fun κ => (k κ).1 (if_neg fun c => c.1 hl)
        exact ⟨by rw [if_pos (n false), if_pos (n true), hl], fun κ => .inl (n κ)⟩
      · exfalso
        by_cases n : node false
        · have := (k false).2 n
          simp [hl, n] at this
        · exact n ((k false).1 (if_neg fun c => n c.2))
    · rw [Option.mem_def] at hp
      by_cases c1 : b.length = 1568
      · rw [if_pos c1] at hp
        obtain rfl := Option.some.inj hp
        have n : ∀ κ, node κ := fun κ => (k κ).1 rfl
        exact ⟨by rw [if_pos (n false), if_pos (n true)]; assumption, fun κ => .inl (n κ)⟩
      rw [if_neg c1] at hp
      by_cases c2 : b.length = 1568 + packedLen (len st false a + 36)
      · rw [if_pos c2] at hp
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hp
        have n0 : ¬ node false := fun n => by simpa using (k false).2 n
        have n1 : node true := (k true).1 rfl
        refine ⟨by rw [if_neg n0, if_pos n1]; assumption, fun κ => ?_⟩
        cases κ
        · refine .inr ?_
          obtain ⟨u, hu, -⟩ := Option.map_eq_some_iff.1 hv
          simp only [if_neg n0, Bool.false_eq_true, if_false] at hu ⊢
          rw [hu]; rfl
        · exact .inl n1
      rw [if_neg c2] at hp
      obtain ⟨c, hp⟩ := Option.ite_none_right_eq_some.1 hp
      · obtain rfl := Option.some.inj hp
        have n : ∀ κ, ¬ node κ := fun κ n => by
          exact Option.isSome_iff_ne_none.1 (c.2 κ) ((k κ).2 n)
        refine ⟨by rw [if_neg (n false), if_neg (n true)]; exact c.1, fun κ => .inr ?_⟩
        have := c.2 κ
        rw [Option.isSome_map] at this
        simp only [if_neg (n false), if_neg (n κ)]
        exact this

variable (e : H = callsOf T Nm K μ y J ρ jk sk j) (ok : Ok G) (hA : Many st (committee st \ μ.out))
  (hJ : Joined H (committee st \ μ.out) (joinsDown J))
include e ok hA hJ

theorem run_down : (frA Nm μ J).run (pA μ H w) = ((frB μ J).run (host y).plan, committee st \ μ.out) := by
  refine Prod.ext (run_is e ok _ fun l hl => ?_) (Batch.Proof.run_members hA hJ _ _ _)
  rcases hj : J l with _ | ek
  · rfl
  · exact absurd (List.mem_toFinset.1 (hA.1 ((hJ.1 l).1 (by simp [joinsDown, hj])))) hl
theorem capsule_down (i : F) (s : Key) (l : F) : capsule (pA μ H w) (tables H st) (frA Nm μ J) i s l =
    (capsule (host y).plan (tB y μ J) (frB μ J) i s l).map (fun c => (ctBytes c.1, c.2)) ∧
    ∀ c ∈ capsule (host y).plan (tB y μ J) (frB μ J) i s l, c.1.isSome := by
  unfold capsule
  show (joinsDown J l).map _ = ((J l).map _).map _ ∧ ∀ c ∈ (J l).map _, _
  have hv := hJ.2 l
  unfold joinsDown at hv ⊢
  rcases hj : J l with _ | ek
  · exact ⟨rfl, nofun⟩
  · rw [hj] at hv
    have := encaps_is (a := #(committee st \ μ.out)) (w := w) e ok ((frA Nm μ J).run (pA μ H w))
      ((frB μ J).run (host y).plan) i l s (valid_is e ▸ (hv _ rfl).2)
    exact ⟨congrArg some this.2, fun c hc => Option.some.inj hc ▸ this.1⟩
theorem streamTo_down (i : F) (s : Key) (κ : Bool) (l : F) : streamTo (pA μ H w) (tables H st) (frA Nm μ J) i s κ l =
    cutPoint (#(committee st \ μ.out)) κ (streamTo (host y).plan (tB y μ J) (frB μ J) i s κ l) := by
  unfold streamTo
  rw [(capsule_down e ok hA hJ i s l).1, run_down e ok hA hJ]
  rcases capsule (host y).plan (tB y μ J) (frB μ J) i s l with _ | c
  · exact (cutPoint_zero _ _).symm
  · exact stream_is e ..
omit e ok hA hJ in
theorem nodes_down (κ : Bool) (i : F) : nodes (pA μ H w) (frA Nm μ J) κ i = nodes (host y).plan (frB μ J) κ i := rfl

variable {i : F} (hi : i ∈ committee st \ μ.out)
include hi
theorem sharing_down (s : Key) (κ : Bool) (x : F) : sharing (pA μ H w) (tables H st) (frA Nm μ J) i s κ x =
    cutPoint (#(committee st \ μ.out)) κ (sharing (host y).plan (tB y μ J) (frB μ J) i s κ x) := by
  unfold sharing
  rw [cutPoint_through, nodes_down (y := y), run_down e ok hA hJ]
  refine congrArg (through _ · x) (funext fun l => ?_)
  split
  · cases κ
    · have := values_is e ((frB μ J).run (host y).plan) ((frB μ J).run (host y).plan) i s
      exact Prod.ext this.1 this.2
    · exact (cutPoint_zero _ _).symm
  · exact streamTo_down e ok hA hJ ..
theorem parts_down (s : Key) (l : F) : parts (pA μ H w) (tables H st) (frA Nm μ J) i s l =
    (parts (host y).plan (tB y μ J) (frB μ J) i s l).map (partDown (#(committee st \ μ.out))) := by
  unfold parts
  rw [(capsule_down e ok hA hJ i s l).1]
  split
  · rw [Option.map_map, Option.map_map]
    refine congrArg (Option.map · _) (funext fun c => Prod.ext rfl (funext fun κ => ?_))
    dsimp only [Function.comp, partDown]
    rw [apply_ite (Option.map _), Option.map_some, cutPoint_sub, sharing_down e ok hA hJ hi, streamTo_down e ok hA hJ]
    exact SessionTop.Proof.Machine.ite_same Iff.rfl (fun _ => rfl) fun _ => rfl
  · rfl
theorem parts_shape (s : Key) (l : F) {p} (hp : parts (host y).plan (tB y μ J) (frB μ J) i s l = some p) :
    p.1.isSome ∧ (p.2 false = none → p.2 true = none) := by
  unfold parts at hp
  split at hp
  · rename_i h
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hp
    have l0 : l ≠ 0 := hA.ne_zero ok.2.1 (SessionTop.Proof.Machine.in_erase.1 h).2
    refine ⟨(capsule_down (w := 0) e ok hA hJ i s l).2 c hc, fun n => if_pos ?_⟩
    have n : l ∈ nodes (pA μ H 0) (frA Nm μ J) false i := by_contra fun k => by
      cases (if_neg (show ¬ l ∈ nodes (host y).plan (frB μ J) false i from k)).symm.trans n
    exact (Batch.Proof.mem_nodes (H := H) (γ := ground G) 0 0 (frA Nm μ J) true i l).2
      (.inr (shown_mono l0 (((Batch.Proof.mem_nodes ..).1 n).resolve_left l0)))
  · cases hp
theorem dealing_canon (s : Key) :
    Canon y.2.2.1 (committee st \ μ.out) i (dealing (host y).plan (tB y μ J) (frB μ J) i s) := by
  refine ⟨fun l hl => ?_, fun κ x hx => ?_⟩
  · show (host y).plan.part (parts _ _ _ _ _ l) = _
    rw [parts, if_neg fun h => hl (List.mem_toFinset.1 (hA.1 (SessionTop.Proof.Machine.in_erase.1 h).2))]
    rfl
  · unfold dealing
    dsimp only
    split
    · rename_i h
      obtain rfl : x = 0 := ((Batch.Proof.mem_nodes (H := H) (γ := ground G) 0 0 (frA Nm μ J) κ i x).1 h).resolve_right hx
      obtain rfl : κ = true := by cases κ; exact absurd (by simp [shownAt]) hx; rfl
      have z : sharing (host y).plan (tB y μ J) (frB μ J) i s true 0 = 0 := by
        rw [sharing, Session.Proof.through_at_node _ h]; simp
      rw [z]; simp
    · rfl
/-- The dealing is the same on both sides, if each part is the first known part that its bytes fit. -/
theorem dealing_down (hl : μ.last = some .join ∨ μ.last = some .deal ∨ μ.last = some .reveal) (s : Key)
    (hk : ∀ l, ∀ p ∈ parts (host y).plan (tB y μ J) (frB μ J) i s l,
      K.find? (cutPart (#(committee st \ μ.out)) · = cutPart (#(committee st \ μ.out)) p) = some p) :
    dealing (pA μ H w) (tables H st) (frA Nm μ J) i s = dealing (host y).plan (tB y μ J) (frB μ J) i s := by
  have one : (fun l => (pA μ H w).part (parts (pA μ H w) (tables H st) (frA Nm μ J) i s l)) =
      fun l => (host y).plan.part (parts (host y).plan (tB y μ J) (frB μ J) i s l) := funext fun l => by
    rw [parts_down e ok hA hJ hi]
    rcases hp : parts (host y).plan (tB y μ J) (frB μ J) i s l with _ | p
    · exact part_nil e
    · have := parts_shape e ok hA hJ hi s l hp
      exact part_made e ok hA hl this.1 this.2 (hk l p hp)
  unfold dealing
  rw [one, run_down e ok hA hJ]
  refine Prod.ext rfl (funext fun κ => funext fun x => ?_)
  refine SessionTop.Proof.Machine.ite_same Iff.rfl (fun _ => ?_) fun _ => rfl
  rw [sharing_down e ok hA hJ hi]
  exact congrArg (_ + ·) ((check_cut ..).trans (weigh_is e ok ..))
theorem checked_cut (d : Dealing F (τ G)) (l : F) (s : Key) {p : Part F (τ G)} (hp : p.1.isSome) :
    checked (pA μ H w) (tables H st) (frA Nm μ J) i d l s (partDown (#(committee st \ μ.out)) p) =
      (checked (host y).plan (tB y μ J) (frB μ J) i d l s p).map (cutShares (#(committee st \ μ.out))) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hp
  have pt : ∀ κ, (tables H st).stream ((frA Nm μ J).run (pA μ H w)) κ i l ((pA μ H w).kem.decaps
      (keyPair (pA μ H w) (tables H st) (frA Nm μ J).name l s).2 (partDown (#(committee st \ μ.out)) p).1) +
      ((partDown (#(committee st \ μ.out)) p).2 κ).getD 0 = cutPoint (#(committee st \ μ.out)) κ
      ((tB y μ J).stream ((frB μ J).run (host y).plan) κ i l ((host y).plan.kem.decaps
        (keyPair (host y).plan (tB y μ J) (frB μ J).name l s).2 p.1) + (p.2 κ).getD 0) := fun κ => by
    rw [cutPoint_add, run_down e ok hA hJ, stream_is e]
    unfold partDown
    dsimp only
    rw [hx, show ctBytes (some x) = ofBlock x from rfl, decaps_is e]
    refine congrArg₂ (· + ·) rfl ?_
    rcases p.2 κ with _ | u
    · exact (cutPoint_zero _ _).symm
    · rfl
  unfold checked
  dsimp only
  simp only [pt]
  rw [apply_ite (Option.map _)]
  refine SessionTop.Proof.Machine.ite_same (forall_congr' fun κ => and_congr (iff_congr Option.map_eq_none_iff Iff.rfl) ?_)
    (fun _ => rfl) fun _ => rfl
  have c := (check_cut (committee st \ μ.out) κ _ _).trans (weigh_is e ok ((frB μ J).run (host y).plan) κ i d.1
    ((tB y μ J).stream ((frB μ J).run (host y).plan) κ i l ((host y).plan.kem.decaps
      (keyPair (host y).plan (tB y μ J) (frB μ J).name l s).2 p.1) + (p.2 κ).getD 0).1)
  rw [run_down e ok hA hJ]
  exact ⟨fun k => k.trans (congrArg₂ (· + ·) rfl c), fun k => k.trans (congrArg₂ (· + ·) rfl c.symm)⟩
/-- Bytes that came as a part pass the check on both sides or on neither, whatever parts are known. -/
theorem checked_read (d : Dealing F (τ G)) {l : F} (hl : l ∈ (committee st \ μ.out).erase i) (s : Key)
    (known : List (Part F (τ G))) {b : List ℕ} (hb : Bytes b) :
    let a := #(committee st \ μ.out)
    let u := partOf st a (fun κ => l ∈ shownAt st (committee st \ μ.out) i κ) b
    u.bind (checked (pA μ H w) (tables H st) (frA Nm μ J) i d l s) =
      ((partUp known a (partBytes a u)).bind (checked (host y).plan (tB y μ J) (frB μ J) i d l s)).map (cutShares a) := by
  intro a u
  have l0 : l ≠ 0 := hA.ne_zero ok.2.1 (mem_erase.1 hl).2
  have nd : ∀ κ, l ∈ nodes (pA μ H w) (frA Nm μ J) κ i ↔ l ∈ shownAt st (committee st \ μ.out) i κ := fun κ =>
    (Batch.Proof.mem_nodes ..).trans (or_iff_right l0)
  rw [show partBytes a u = b from Batch.Proof.partBytes_partOf _ _ hb]
  by_cases b0 : b = []
  · subst b0; rfl
  rcases parsed_fits (G := G) a (node := fun κ => l ∈ shownAt st (committee st \ μ.out) i κ) (shown_mono l0) b0 with
    ⟨r, h1, h2, h3, h4⟩ | ⟨h1, h2⟩
  · rcases partUp_cases known a b0 with ⟨k, -⟩ | ⟨p, v, k1, k2, k3⟩
    · rw [h3] at k; cases k
    obtain rfl := Option.some.inj (h3.symm.trans k1)
    have k : cutPart a v = (some (toBlock _ b), r) := k3.elim (fun k => by rw [k]; exact Prod.ext rfl (funext h4)) id
    have v1 : v.1 = some (toBlock _ b) := congrArg Prod.fst k
    have ev : partDown a v = (b.take 1568, r) :=
      Prod.ext (by show ctBytes v.1 = _; rw [v1]; exact take_block hb h2) (show (cutPart a v).2 = r by rw [k])
    rw [show u = _ from h1, k2, Option.bind_some, Option.bind_some, ← ev]
    exact checked_cut e ok hA hJ hi d l s (by rw [v1]; rfl)
  · have left : u.bind (checked (pA μ H w) (tables H st) (frA Nm μ J) i d l s) = none :=
      Option.bind_eq_none_iff.2 fun v hv => checked_none fun k => h1 v hv fun κ => (k κ).trans (nd κ)
    rw [left]
    rcases partUp_cases known a b0 with ⟨-, k⟩ | ⟨p, v, k1, k2, k3⟩
    · rw [k, Option.bind_some, checked_none]
      · rfl
      · intro c
        have := (c true).2 ((nd true).2 (shown_mono l0 ((nd false).1 ((c false).1 rfl))))
        cases this
    · rw [k2, Option.bind_some, checked_none]
      · rfl
      · refine fun c => h2 p k1 fun κ => Iff.trans ?_ ((c κ).trans (nd κ))
        rcases k3 with rfl | rfl
        · rfl
        · exact Option.map_eq_none_iff

omit e hA hJ hi in
theorem extract_cut (A : Finset F) (sh : F → Option (Bool → Batch.Places st → F)) (κ : Bool) (v : ℕ) :
    extract (τ := types st) A (fun l => (sh l).map (cutShares (#A))) κ (placeOf st κ A v) =
      extract (τ := τ G) A sh κ (placeOf st κ A v) := by
  unfold extract
  refine sum_congr rfl fun l _ => congrArg (_ * ·) ?_
  dsimp only
  rcases sh l with _ | u
  · rfl
  · refine if_pos ?_
    have := Nat.mod_lt v (len_pos ok.2.2.1 κ #A)
    exact (Nat.mod_le _ _).trans_lt this
omit e hA hJ hi in
theorem valuesOf_cut (a : ℕ) (A : Finset F) (sh : F → Option (Bool → Batch.Places st → F)) :
    valuesOf (plan H st (ground G) a w) A (fun l => (sh l).map (cutShares (#A))) = valuesOf (host y).plan A sh := by
  exact funext fun v => extract_cut ok A sh false v.val
omit e hA hJ hi in
theorem maskedOf_cut (a : ℕ) (A : Finset F) (sh : F → Option (Bool → Batch.Places st → F)) :
    maskedOf (plan H st (ground G) a w) A (fun l => (sh l).map (cutShares (#A))) = maskedOf (host y).plan A sh := by
  funext s
  unfold maskedOf
  rw [valuesOf_cut (y := y) ok, q_square, q_mask, show (plan H st (ground G) a w).square = square st from rfl,
    show (plan H st (ground G) a w).mask = mask st from rfl]
  unfold mask
  rcases square st s with _ | v
  · rfl
  · exact congrArg₂ (· + ·) rfl (extract_cut ok A sh true v.val)

end Refine.Seed.BatchTop.Proof.Machine
