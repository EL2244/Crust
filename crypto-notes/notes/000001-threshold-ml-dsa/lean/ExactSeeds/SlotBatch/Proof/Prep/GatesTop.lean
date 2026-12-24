import ExactSeeds.SlotBatch.Proof.Prep.GatesParts
import ExactSeeds.SlotBatch.Proof.Prep.GatesExtract
import ExactSeeds.Prep.Proof.GatesFigures
/-! # The program of the stated size in each slot -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Gates
open Classical Finset Batch Lines
open Common hiding shown
open ExactSeeds.Proof (bit_num num_lt bit_of_lt)
open SlotBatch.Proof.Batch (digitAt_some)
open ExactSeeds.Prep.Gates
open ExactSeeds.Prep.Sizes (carries schedule)
open scoped BigOperators

variable {N : ℕ} {D : Design N} {b : Stock → ℕ} {Λ : D.Pattern} {r : BatchReq N} {s : D.base.σ} {T : Finset (Gate (here Λ r s))}
variable (hT : D.times = schedule D.k D.sortRounds) (hN : D.Narrow) (hb : D.Within b) (drops : Λ.Drops) (steady : Λ.Steady)
variable (hp : ∀ P, ∀ i ∈ parts b Λ r s P, Placed T P i ∧ Slotted T P i)
theorem bit_zero (e : ℕ) : bit 0 e = 0 := bit_of_lt (Nat.two_pow_pos _)
include hb hp in
/-- The places of the test slots of all parts of the slot that are made. -/
theorem placed {P : Part} {i : ℕ} (m : Λ.part r P i = s) {j : ℕ} (hj : j < (D.lay P).slots) (e : ℕ) :
    Known T (D.times.theta - 1) fun ω => if i < made ω.s.r P then (D.lay P).place (ω.x.flag P i) j e else 0 := by
  by_cases a : i ∈ parts b Λ r s P
  · exact .ite ((public_request _).map fun r => i < made r P) (((hp P i a).2 j hj).1 e) .zero
  · exact .of_zero fun ω => if_neg fun c => a (made_mem hb ω m c)
include hT hb drops steady hp in
theorem thetas (hd : ∀ u, ∀ l ∈ mine b Λ r s (.digit u), Flat T 20 fun ω => bit (ω.x.ten u l)) (u l e)
    (m : Λ.opening r (.theta u l e) = s) : Opens T (.theta u l e) := by
  have late : 21 ≤ D.times.theta - 1 := by simp only [hT, schedule]; omega
  let i := l / (D.lay u.1).slots
  let j := l % (D.lay u.1).slots
  refine (routeIn (A := (univ.sigma fun v : Use => mine b Λ r s (.digit v)).map (Equiv.sigmaEquivProd ..).toEmbedding) ((public_digitAt u i j).mono (by rw [hT] at late ⊢; exact late))
    (fun ω l e => mem_map.2 ⟨⟨l.1, l.2⟩, mem_sigma.2 ⟨mem_univ _, mem_filter.2
      ⟨mem_range.2 ((digitAt_some e).2.2.1.trans_le (hb _ ω.fits (.digit l.1))), (digit_slot drops steady e).trans m⟩⟩, rfl⟩)
    (g := fun ω l => if e.val < u.bits then (if i < made ω.s.r u.1 then (D.lay u.1).place (ω.x.flag u.1 i) j (u.shift + e) else 0) +
      bit (ω.x.ten l.1 l.2) e else 0) fun l hl => .cond (fun _ => (placed hb hp m (Nat.mod_lt _ (D.lay u.1).pos) _).add
        (let ⟨_, h, z⟩ := mem_map.1 hl; z ▸ (hd _ _ (mem_sigma.1 h).2 e).mono (by omega))) fun _ => .zero).congr fun ω => ?_
  change bit (((digitAt D.batch ω.s.r ω.x.shown u i j).map (ω.x.link u i j)).getD 0) e = _
  cases c : digitAt D.batch ω.s.r ω.x.shown u i j with
  | none => exact bit_zero _
  | some y =>
    rw [Option.elim_some, if_pos (digitAt_some c).1]
    exact congrFun (bit_num ..) _
include hT hb drops steady in
theorem mids (hd : ∀ u, ∀ l ∈ mine b Λ r s (.digit u), Flat T 20 fun ω => bit (ω.x.ten u l)) (u l e)
    (m : Λ.opening r (.mid u l e) = s) : Opens T (.mid u l e) := by
  let i := l / (D.lay u.1).slots
  let j := l % (D.lay u.1).slots
  refine (routeIn (A := (univ.sigma fun v : Use => mine b Λ r s (.digit v)).map (Equiv.sigmaEquivProd ..).toEmbedding)
    (public_digitAt u i j) (fun ω l e => mem_map.2 ⟨⟨l.1, l.2⟩, mem_sigma.2 ⟨mem_univ _, mem_filter.2
      ⟨mem_range.2 ((digitAt_some e).2.2.1.trans_le (hb _ ω.fits (.digit l.1))), (digit_slot drops steady e).trans m⟩⟩, rfl⟩)
    (g := fun ω l => if e.val < 6 - u.bits then bit (ω.x.ten l.1 l.2) (u.bits + e) else 0) fun l hl => .cond (fun _ =>
      let ⟨_, h, z⟩ := mem_map.1 hl; z ▸ (hd _ _ (mem_sigma.1 h).2 _).mono (by rw [hT]; exact Nat.le_succ _)) fun _ => .zero).congr
    fun ω => ?_
  change (digitAt D.batch ω.s.r ω.x.shown u i j).elim 0 _ = _
  cases c : digitAt D.batch ω.s.r ω.x.shown u i j with
  | none => rfl
  | some y =>
    have form : ω.x.shown y.1 y.2 = Lines.shown u.bits (ω.x.ten y.1 y.2) := SlotBatch.Proof.Batch.tops_at c
    have kept := (digitAt_some c).2.2.2
    rw [form, Lines.shown] at kept
    refine if_congr Iff.rfl ?_ rfl
    rw [show ω.x.opened.digit y.1 y.2 = _ from form, Lines.shown, if_neg fun z => kept (if_pos z), Option.getD_some, ExactSeeds.Proof.bit_div]
include hT in
theorem public_gives' (P i) : (here Λ r s).Public D.times.depth fun ω => ω.x.opened.Gives D.batch 0 ω.s.r P i :=
  (public_gives P i).mono (by simp only [hT, schedule]; omega)
include hT hb hp in
/-- A digit of the high bits goes out as one gate. -/
theorem once (l e) (m : Λ.output r (.w1 l e) = s) : Once T (.w1 l e) := by
  have form (ω : Case D) : output (.w1 l e) ω = (if ω.x.opened.Gives D.batch 0 ω.s.r .low (l / 1536) then 1 else 0) *
      (ω.x.mid (l / 1536) ⟨l % 1536, Nat.mod_lt _ (by decide)⟩).w1 (ω.x.mid (l / 1536) ⟨l % 1536, Nat.mod_lt _ (by decide)⟩).z e := by
    simp only [output, Design.value, Handed.cut, computed]
    split_ifs
    · rw [Run.w1, ZMod.val_natCast, Nat.mod_eq_of_lt (b := 16) (num_lt 4 _), bit_num, one_mul]
      exact if_pos e.2
    · exact (bit_zero _).trans (zero_mul _).symm
  by_cases a : l.val / 1536 ∈ parts b Λ r s .low
  · exact .inr ⟨_, _, ((hp _ _ a).1.2.2 rfl _ e e.2).up Subset.rfl (by simp only [hT, schedule]; omega),
      (public_gives' hT .low (l / 1536)).map fun c => @ite _ c (propDecidable c) 1 0, form⟩
  · exact .inl fun ω => by rw [form, if_neg fun c => a (made_mem hb ω m c.1.1), zero_mul]
include hT hb hp in
theorem outputs (y : Out D.n) (m : Λ.output r y = s) : Gives T y := by
  have gate (P i) (m : Λ.part r P i = s) {g : Case D → Bit} (hg : i ∈ parts b Λ r s P → Known T D.times.depth g) :
      Known T D.times.depth fun ω => if ω.x.opened.Gives D.batch 0 ω.s.r P i then g ω else 0 := by
    by_cases a : i ∈ parts b Λ r s P
    exacts [.ite (public_gives' hT P i) (hg a) .zero, .of_zero fun ω => if_neg fun c => a (made_mem hb ω m c.1.1)]
  have slot (P) (l : Fin D.n) (a : l / (D.lay P).slots ∈ parts b Λ r s P) := (hp P _ a).2 _ (Nat.mod_lt l (D.lay P).pos)
  have cut (ω : Case D) (P) (l : Fin D.n) {f : Slot → Bit} (hf : f ⟨0, 0, 0, 0, 0, 0⟩ = 0) :
      f (((computed ω.x).cut D.batch ω.s.r (ω.x.opened.Gives D.batch 0 ω.s.r)).slot (l / (D.lay P).slots) P (l % (D.lay P).slots)) =
        if ω.x.opened.Gives D.batch 0 ω.s.r P (l / (D.lay P).slots) then
          f (ω.x.slot P (l / (D.lay P).slots) (l % (D.lay P).slots)) else 0 := by
    simp only [Handed.cut, computed, Nat.mod_lt _ (D.lay P).pos, and_true]
    split_ifs
    exacts [rfl, hf]
  cases y with
  | w1 l e =>
    rcases once hT hb hp l e m with z | ⟨a, c, one, pub, eq⟩
    exacts [.of_zero z, (Known.smul pub one.known).congr eq]
  | table P l high k =>
    cases high
    · exact (gate P _ m fun a => (slot P l a).2.2.1 k).congr fun ω => cut ω P l (f := (·.B k)) rfl
    · exact (gate P _ m fun a => (slot P l a).2.1 k).congr fun ω => cut ω P l (f := (·.A k)) rfl
  | lam P l => exact (gate P _ m fun a => (slot P l a).2.2.2).congr fun ω => cut ω P l (f := (·.lam)) rfl
  | part f i t => cases f <;> exact .zero
  | gate | vector | zeta | scaled => exact .zero

include hT hN hb drops steady in
theorem built (r : BatchReq N) : Λ.Built D.times (Λ.size b r) := by
  refine extract Λ steady r ?_ ?_ fun s => ((((lines hb steady).bind fun S _ h => (((nonces hT hb h).and (digits hT hN hb h)).seq
    fun S' sub k => allParts hT hN hb (fun c l e => (h c l e).up sub) drops steady k.1.2)).imp fun T _ k =>
      ⟨fun y m => ?_, outputs hT hb k.2, once hT hb k.2⟩).mono ?_)
  · refine hT ▸ ⟨fun F => ?_, ?_⟩
    · cases F <;> simp [schedule]
    · simp only [schedule, reduceCtorEq, if_true, if_false]
      omega
  · simp only [hT, schedule]
    omega
  · exact le_of_eq (by rw [Design.Pattern.size, ← add_assoc, ← add_assoc])
  · cases y
    exacts [k.1.1.1 _ _ m, k.1.2.1 _ _ _ m, mids hT hb drops steady k.1.2.2 _ _ _ m, thetas hT hb drops steady k.2 k.1.2.2 _ _ _ m]
theorem sized : Design.Sized := fun _ D Λ _ r hN hb drops steady =>
  built (D := { D with times := schedule D.k D.sortRounds }) (Λ := ⟨Λ.part, Λ.test, Λ.group, Λ.digit, Λ.top, Λ.spread⟩) rfl hN hb
    ⟨drops.nonces, drops.digits, drops.rounds, drops.masks⟩ steady r

/-- The size of a slot at the design's sortings, by stocks and parts. -/
theorem size_eq (Λ : D.Pattern) (b : Stock → ℕ) (r : BatchReq N) (s : D.base.σ)
    (h : D.lay .low = Sorter.lowLayout ∧ D.lay .kept = Sorter.keptLayout ∧ D.lay .fresh = Sorter.freshLayout) :
    Λ.size b r s = ∑ c : Stock,
        #((mine b Λ r s c).image fun l => D.spot r c l / D.M) • (carries D.chain c.width, carries D.chain c.width) +
      #(mine b Λ r s .nonce) • (20, 20) + ∑ u, #(mine b Λ r s (.digit u)) • (15, 15) + (#(parts b Λ r s .low) • (76562, 658423) +
        (#(parts b Λ r s .kept) • (14625, 195991) + #(parts b Λ r s .fresh) • (10472, 116222))) := by
  obtain ⟨⟨a, -⟩, ⟨a', -⟩, a'', -⟩ := figures
  rw [Design.Pattern.size, sum_part]
  simp only [parts]
  rw [h.1, h.2.1, h.2.2, a, a', a'']
  rfl
theorem sortRounds_eq
    (h : D.lay .low = Sorter.lowLayout ∧ D.lay .kept = Sorter.keptLayout ∧ D.lay .fresh = Sorter.freshLayout) : D.sortRounds = 28 := by
  obtain ⟨⟨-, a⟩, ⟨-, b⟩, -, c⟩ := figures
  rw [Design.sortRounds, show (univ : Finset Part) = {.low, .kept, .fresh} from rfl, sup_insert, sup_insert, sup_singleton,
    h.1, h.2.1, h.2.2, a, b, c]
  rfl
end ExactSeeds.SlotBatch.Prep.Gates
