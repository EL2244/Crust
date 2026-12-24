import Refine.SeedEngineFirm.Proof.Honest.Hands.Books
import Refine.SeedEngineFirm.Proof.Honest.Track.First
/-! # The claims of a check on mirrors are linear -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Honest.Hold
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
open Prove (Rows Grid Star Book Six)
open Account Refine.SeedEngineFirm.Proof Refine.SeedEngineFirm.Proof.Sheet
open Slots (smalls wholes claim TestOk LineOk Claims)
open Track (Sited small_facts whole_facts entry_eq ring_small ring_whole lanes_small)
open Refine.SeedEngine.Batch.Check.Proof
variable {ι R T : Type} [CommRing R] {M : (ι → R) → Prop} {C : Field R T} {pt slot : ℕ → R} {B : Plan} {t : Test} {x : ι → Mem} {K : Line}

/-- The points that the test reads lie in M, all hold the same public vectors, and lines have no products. -/
structure Seen (C : Field R T) (M : (ι → R) → Prop) (B : Plan) (t : Test) (x : ι → Mem) : Prop where
  lin : Lin M
  const : ∀ c, M fun _ => c
  small : ∀ i ∈ nats t.small.val, ∀ w < B.nodes.val.length, (node B w).ring = (line B i).ring → Each M fun l => C.lanes ((x l).points w)
  whole : ∀ w < B.nodes.val.length, (node B w).ring = C.whole → Each M fun l => C.values ((x l).points w)
  publics : ∃ u, ∀ l, (x l).publics = u
  plain : ∀ L ∈ B.lines.val, L.form.products.val = []
/-- The wires in the ring of a line lie in M. -/
def Wired (C : Field R T) (M : (ι → R) → Prop) (B : Plan) (x : ι → Mem) (K : Line) : Prop :=
  ∀ w < B.nodes.val.length, (node B w).ring = K.ring → Each M fun l => lanesIn C K ((x l).points w)
theorem line_wires (ok : LineOk B K) : (∀ a ∈ K.form.linear.toList ++ K.wire.toList, ∃ c, IsWire B a.val K.ring c) ∧
    ∀ a ∈ K.form.star, (∃ c, IsWire B a.1.val K.ring c) ∧ ∃ c, IsWire B a.2.val K.ring c := by
  have k := ok.2.2.2
  split at k
  · refine ⟨fun a m => (List.mem_append.1 m).elim (fun m => ⟨_, k.2.1.2.2 _ (by simpa [formWires] using .inr ⟨a, by simpa using m, rfl⟩)⟩)
      fun m => ⟨_, k.2.2.2.1 a (by simpa using m)⟩, fun a m => ?_⟩
    obtain ⟨p, a2, ⟨-, -, a1⟩ | ⟨-, -, -, a1⟩⟩ := k.2.1.1 a m <;> exact ⟨⟨_, a1⟩, _, a2⟩
  · obtain ⟨-, -, k1, k2, -, b, eb, hb⟩ := k
    exact ⟨by simpa [k2, Option.mem_def.1 eb] using ⟨_, hb⟩, by simp [k1]⟩
theorem each_side {y : ι → List R} (h : Each M y) (L : Lin M) (u : program.View) (n i b o : ℕ) : M fun l => sideLane (y l) u n i b o := by
  obtain ⟨c, hc⟩ := h.length
  simp only [sideLane, hc]
  cases Batch.entryOf u (c / n) i b
  exacts [L.zero, h.getD L.zero _]

section
variable (L : Sited C pt slot B) (ht : TestOk C B t) (S : Seen C M B t x)
include L S
theorem in_entry (h : Wired C M B x K) {w c} (hw : IsWire B w K.ring c) (i : ℕ) : M fun l => entry (ringOf C K) K ((x l).points w) i := by
  simpa only [entry_eq L] using (h w hw.1 hw.2.1).getD S.lin.zero i
theorem in_plain (h : Wired C M B x K) (ok : LineOk B K) (i : ℕ) : M fun l => plain (ringOf C K) (x l) K i := by
  obtain ⟨u, hu⟩ := S.publics
  have k := (line_wires ok).1
  simp only [plain, hu]
  refine S.lin.sub (S.lin.sub ?_ ?_) (S.const _)
  · cases e : K.form.linear with
    | none => exact S.lin.zero
    | some a => exact in_entry L S h (k a (by simp [e])).choose_spec i
  · cases e : K.wire with
    | none => exact S.lin.zero
    | some a => exact in_entry L S h (k a (by simp [e])).choose_spec i
include ht
theorem in_claim (w : List R) (s : ℕ) (now : ι → ℕ → Vec) : PartsIn M fun l => claim C B t (x l) w true s (now l) := by
  have small (l) (hl : l ∈ smalls C B t w) : l.1.ring ≠ C.whole ∧ LineOk B l.1 ∧ l.1.slot ≠ none ∧ l.1.form.products.val = [] ∧ Wired C M B x l.1 := by
    obtain ⟨i, mi, e, -, r, ok, a, ea, -⟩ := small_facts L ht hl
    exact ⟨r, ok, by simp [ea], S.plain _ (e ▸ line_eq (ht.small i mi).1 ▸ List.getElem_mem _), fun w hw k => by
      simpa only [lanes_small r] using S.small i mi w hw (e ▸ k)⟩
  have whole (l) (hl : l ∈ wholes C B t w) : l.1.ring = C.whole ∧ LineOk B l.1 ∧ l.1.form.products.val = [] ∧ Wired C M B x l.1 := by
    obtain ⟨i, mi, e, -, r, ok, -⟩ := whole_facts L ht hl
    exact ⟨r, ok, S.plain _ (e ▸ line_eq (ht.whole i mi).1 ▸ List.getElem_mem _), fun w hw k => by
      simpa only [lanesIn, if_pos r] using S.whole w hw (k.trans r)⟩
  have lanes {l} (hl : l ∈ smalls C B t w) {a} (h1 : a < B.nodes.val.length) (h2 : (node B a).ring = l.1.ring) :
      Each M fun i => C.lanes ((x i).points a) := by simpa only [lanes_small (small l hl).1] using (small l hl).2.2.2.2 a h1 h2
  have side {l} (hl : l ∈ smalls C B t w) {d} (e : l.1.dot = some d) : (Each M fun i => C.lanes ((x i).points (asRead d C.pack).left.wire.val)) ∧
      Each M fun i => C.lanes ((x i).points (asRead d C.pack).right.wire.val) := by
    obtain ⟨a, b, -⟩ := (small l hl).2.1.2.1 d e
    have a := lanes hl a.2.2.2.2.1 a.2.2.2.2.2.1
    have b := lanes hl b.1 b.2.1
    unfold asRead; split
    exacts [⟨b, a⟩, ⟨a, b⟩]
  have sum {α : Type} (A : List α) {f : ι → α → R} (h : ∀ a ∈ A, M (f · a)) : M fun i => (A.map (f i)).sum :=
    (Each.const A).sum S.lin (by rintro _ ⟨a, ha, rfl⟩; exact h a ha)
  have m {α : Type} {l : α} {A : List α} {q} (h : l ∈ A.filter q) := List.mem_of_mem_filter h
  simp only [PartsIn, claim, not_true, and_false, if_false]
  refine ⟨fun i => List.flatMap_eq_nil_iff.2 fun l hl => ?_, (Each.flatMap_const _ fun l hl => ?_).append ((Each.flatMap_const _ fun l hl => ?_).append
    ((Each.flatMap_const _ fun l hl => ?_).append (Each.map_const _ fun a ha => ?_))), (Each.flatMap_const _ fun l hl => ?_).append
    ((Each.flatMap_const _ fun l hl => ?_).append ((Each.flatMap_const _ fun l hl => ?_).append (Each.map_const _ fun _ _ => S.lin.zero))), ?_⟩
  · split at hl
    exacts [absurd hl List.not_mem_nil, by simp [lefts, (small l (m hl)).2.2.2.1]]
  · refine Each.flatMap_const _ fun a ha => ?_
    obtain ⟨⟨_, a1⟩, _, a2⟩ := (line_wires (small l (m hl)).2.1).2 a (by simpa using ha)
    obtain ⟨n, hn⟩ := (lanes (m hl) a2.1 a2.2.1).length
    simp only [hn]
    exact Each.map_const _ fun b _ => S.lin.sum _ fun i _ => S.lin.mul _ (S.lin.mul _ ((lanes (m hl) a1.1 a1.2.1).getD S.lin.zero _))
  · simpa only [lefts, (whole l (m hl)).2.2.1, List.flatMap_nil] using Each.nil
  · exact Each.flatMap_const _ fun d e => Each.map_const _ fun n _ => S.lin.sum _ fun _ _ =>
      S.lin.mul _ (each_side (side (m hl) (by simpa using e)).1 S.lin ..)
  · have := (ht.lasts.2.2.2 a (m ha)).2.1
    exact (S.whole _ this.1 this.2.1).getD S.lin.zero 0
  · refine Each.flatMap_const _ fun a ha => ?_
    obtain ⟨-, _, a2⟩ := (line_wires (small l (m hl)).2.1).2 a (by simpa using ha)
    exact lanes (m hl) a2.1 a2.2.1
  · simpa only [rights, (whole l (m hl)).2.2.1, List.flatMap_nil] using Each.nil
  · exact Each.flatMap_const _ fun d e => Each.map_const _ fun n _ => S.lin.sum _ fun _ _ =>
      S.lin.mul _ (each_side (side (m hl) (by simpa using e)).2 S.lin ..)
  simp only [List.sum_append]
  refine S.lin.neg (S.lin.add (sum _ fun l hl => ?_) (sum _ fun l hl => ?_))
  · obtain ⟨r, ok, sl, p, wd⟩ := small l hl
    have pl (i) : M fun j => plain (C.on l.1) (x j) l.1 i := ring_small r ▸ in_plain L S wd ok i
    simp only [Slots.small_at _ _ _ sl]
    refine S.lin.add (S.lin.add (sum _ fun a ha => S.lin.ite _ (S.lin.sum _ fun i _ => S.lin.mul _ ?_) S.lin.zero) (S.lin.ite _ ?_ S.lin.zero))
      (S.lin.ite _ ?_ S.lin.zero)
    · exact ring_small r ▸ in_entry L S wd (ok.2.2.1 a ha).1 i
    · refine S.lin.ite _ (S.lin.sum _ fun i _ => S.lin.mul _ ?_) S.lin.zero
      split
      · next k =>
        have : l.1.form.star = none := by simpa [p] using k.2
        simpa only [row, p, this, List.map_nil, List.sum_nil, zero_add, Option.elim_none, add_zero] using pl i
      · exact pl i
    · unfold dotPlain
      cases l.1.dot with
      | none => exact S.lin.zero
      | some d =>
        simp only [Option.elim_some, overLanes]
        exact S.lin.sum _ fun _ _ => S.lin.sum _ fun _ _ => S.lin.mul _ (S.lin.sum _ fun _ _ => S.lin.mul _ (pl _))
  · obtain ⟨r, ok, -, wd⟩ := whole l hl
    have pl (i) : M fun j => plain C.toChecks (x j) l.1 i := ring_whole r ▸ in_plain L S wd ok i
    unfold linearIn
    cases l.1.slot with
    | none => exact S.lin.mul _ (pl _)
    | some a => exact S.lin.ite _ (S.lin.sum _ fun _ _ => S.lin.mul _ (pl _)) S.lin.zero
/-- The claims after k levels. -/
theorem in_after (views c) {k} (hk : k ≤ t.levels.val.length) {σ : ι → Claims R} (e : ∀ l, Slots.after C B t (x l) views c true k = some (σ l)) :
    Each (fun p : ι → (ℕ → Vec) → Check.Parts R => PartsIn M fun l => p l (x l).points) σ := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
  · exact (funext fun l => isEmptyElim l : (fun _ => []) = σ) ▸ .nil
  induction k generalizing σ with
  | zero =>
    simp only [Slots.after, Slots.first, Option.map_map, Option.map_eq_some_iff] at e
    obtain ⟨w, ew, -⟩ := e i
    simp only [ew, Option.some.injEq, exists_eq_left'] at e
    exact (funext e : _ = σ) ▸ Each.map_const _ fun s _ => in_claim L ht S ..
  | succ k ih =>
    simp only [Slots.after, Slots.fold, Option.map_map, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    choose τ e1 e2 using e
    have h := ih (by omega) e1
    obtain ⟨z, ez, -⟩ := e2 i
    simp only [ez, Option.some.injEq, exists_eq_left', Function.comp] at e2
    rw [← (funext e2 : _ = σ)]
    split
    · exact h
    obtain ⟨-, o, eo, ho⟩ := ht.levels.2 k (ht.levels.1 ▸ hk)
    refine each_mapIdx h fun s p hp => ?_
    have apart (l b a kept z) : (p l (x l).points).next C.toChecks b a kept z = (p l (x l).points).next C.toChecks b false kept z := by
      have z (b : ℕ) : upto 0 b = 0 := by unfold upto; rcases b with _ | b <;> simp
      cases a <;> simp [Check.Parts.next, Check.Parts.near, hp.1 l, z]
    simp only [ite_self, apart]
    refine hp.next S.lin _ _ (fun i => ?_) _
    split
    · simpa only [keptAt, Option.mem_def.1 eo, Option.elim_some] using (S.whole _ ho.1 ho.2.1).getD S.lin.zero i
    · exact S.lin.zero
end

end Refine.SeedEngineFirm.Honest.Hold
