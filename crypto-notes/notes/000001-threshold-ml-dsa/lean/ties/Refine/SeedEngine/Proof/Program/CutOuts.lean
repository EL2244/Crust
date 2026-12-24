import Refine.SeedEngine.Proof.Program.Even
import Refine.SeedEngine.Proof.Program.CutBuilt
import Refine.SeedEngine.Proof.Program.Finish.Lines
/-! # The wire of each place exists, also in a program that is refused -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Code
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
variable {c d : Program} {n k : ℕ}

def Outs (c : Program) : Prop := ∀ s ∈ c.plan.steps.val, ∀ w ∈ s.out, w.val < c.plan.nodes.val.length
/-- At most k wires, and Outs as long as k is small. -/
structure Near (k : ℕ) (c : Program) : Prop where
  slots : c.plan.terms.slots.val ≤ 16
  le : c.plan.nodes.val.length ≤ k
  outs : k + 1 < 2 ^ 32 → Outs c
theorem snoc_le {α : Type} (v : alloc.vec.Vec α) (x : α) : (snoc v x).val.length ≤ v.val.length + 1 := by
  unfold snoc vec; split <;> simp
theorem mapM_length {α β : Type} (f : α → Makes β) (l : List α) (c : Program) : (l.mapM f c).1.length = l.length := by
  induction l generalizing c with
  | nil => rfl
  | cons x l ih => rw [List.mapM_cons]; exact congrArg (· + 1) (ih _)
theorem ite_near {p : Prop} [Decidable p] (a : Near k c) (b : Near k d) : Near k (if p then c else d) := by split <;> assumption
namespace Near
variable (h : Near k c)
include h
theorem mono {m : ℕ} (hm : k ≤ m) : Near m c := ⟨h.1, h.2.trans hm, fun x => h.3 (by omega)⟩
theorem same (e0 : d.plan.terms = c.plan.terms) (e1 : d.plan.nodes.val.length = c.plan.nodes.val.length) (e2 : d.plan.steps = c.plan.steps) :
    Near k d := ⟨e0 ▸ h.1, e1 ▸ h.2, fun x => by unfold Outs; rw [e1, e2]; exact h.3 x⟩
theorem need (p : Prop) : Near k (need c p) := ⟨h.1, h.2, h.3⟩
theorem node (x : Node) (e0 : d.plan.terms = c.plan.terms) (e1 : d.plan.nodes = snoc c.plan.nodes x) (e2 : d.plan.steps = c.plan.steps) :
    Near (k + 1) d := by
  have := h.2
  refine ⟨e0 ▸ h.1, e1 ▸ (snoc_le ..).trans (by omega), fun y s hs w hw => ?_⟩
  rw [e1, snoc_val _ (by omega), List.length_append]
  exact (h.3 (by omega) s (e2 ▸ hs) w hw).trans_le (Nat.le_add_right ..)
theorem addNode (x : Node) : Near (k + 1) (addNode x c).2 := h.node x rfl rfl rfl
theorem addShown (r u t y) : Near k (addShown r u t y c).2 := ⟨h.1, h.2, h.3⟩
theorem addStep {s : Step} (hs : s.out = none := by rfl) : Near k (addStep s c).2 :=
  ⟨h.1, h.2, fun x t ht => (mem_snoc ht).elim (h.3 x t) fun e => by rw [e, hs]; nofun⟩
/-- A new wire, and the place that gives it. -/
theorem outStep (x : Node) {s : Step} (hs : s.out = some (Build.addNode x c).1 := by rfl) : Near (k + 1) (Build.addStep s (Build.addNode x c).2).2 := by
  have a := h.addNode x
  have := h.2
  refine ⟨a.1, a.2, fun y t ht => (mem_snoc ht).elim (a.3 y t) fun e => ?_⟩
  rw [e, hs]
  rintro _ ⟨⟩
  show (word c.plan.nodes.val.length).val < (snoc c.plan.nodes x).val.length
  rw [word_val (by omega), snoc_val _ (by omega)]; simp
theorem addLine (r u f w v s i) : Near k (addLine r u f w v s i c) := ⟨h.1, h.2, h.3⟩
theorem drawnAs (u y r i t s x) : Near (k + 1) (drawnAs u y r i t s x c).2 := h.node _ rfl rfl rfl
theorem drawn (u y r i x) : Near (k + 1) (drawn u y r i x c).2 := h.drawnAs ..
theorem apartAs (u r i s o t x) : Near (k + 1) (apartAs u r i s o t x c).2 := h.node _ rfl rfl rfl
theorem apart (u r i s o) : Near (k + 1) (apart u r i s o c).2 := h.apartAs ..
theorem given (r i t U) : Near (k + 1) (given r i t U c).2 := (h.need _).addNode _
theorem second (w r x) : Near (k + 1) (second w r x c).2 := by
  unfold Build.second; split
  exacts [h.addNode _, h.mono (by omega)]
theorem told {s : Step} (hs : s.out = none := by rfl) : Near k (told s c).2 := (h.addShown ..).addStep hs
theorem masked (s : Step) (y i) : Near (k + 2) (masked s y i c).2 := by
  rw [Build.masked_eq]; exact ((h.drawn ..).addShown ..).outStep _
theorem mapM {α β : Type} (f : α → Makes β) (a : ℕ) (hf : ∀ x k d, Near k d → Near (k + a) (f x d).2) (l : List α) {b : ℕ}
    (hl : l.length ≤ b) : Near (k + a * b) (l.mapM f c).2 := by
  induction l generalizing c k b with
  | nil => exact h.mono (by omega)
  | cons x l ih =>
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by simp at hl; omega⟩
    rw [List.mapM_cons]
    exact (ih (hf x k c h) (b := b) (by simpa using hl)).mono (by rw [Nat.mul_succ]; omega)
theorem inAll (r i t x) : Near (k + 16) (inSlotsAs c r i t x c.plan.terms.slots.val).2 :=
  h.mapM _ 1 (fun _ _ _ e => e.apartAs ..) _ (b := 16) (by simpa using h.1)
theorem input (j r i t) : Near (k + 2) (input j r i t c).2 := (h.need _).masked ..
theorem opened (f U t i) : Near k (opened f U t i c).2 := (h.need _).told.addLine ..
theorem call (hk : k + 1 < 2 ^ 32) (x : Call) : Near (k + 20) (x.next c) := by
  have m {d j} (e : Near (k + j) d) (hj : j ≤ 20 := by omega) : Near (k + 20) d := e.mono (by omega)
  cases x <;> simp only [Call.next]
  case output w => exact m (j := 0) (h.same rfl (by have := h.2; show (vec _).val.length = _; rw [vec_val (by simp; omega)]; simp) rfl)
  case source => exact m ((h.need _).drawn ..)
  case paired =>
    unfold Build.paired; dsimp only; split
    exacts [m (h.apart ..), m (j := 2) ((h.apart ..).apart ..)]
  case input => exact m (h.input ..)
  case keep f U t => exact m (((h.need _).masked ..).addLine ..)
  case «open» f U t => exact m (j := 0) (h.opened ..)
  case keepUnder f U t w => exact m (j := 2) ((((((h.need _).need _).addNode _).addShown ..).outStep _).addLine ..)
  case loose => exact m ((h.need _).drawn ..).addStep
  case sum => exact m (j := 0) h.told
  case cut => exact m (j := 0) (((h.need _).addShown ..).addShown ..).addStep
  case note => exact m (j := 0) (h.need _).told
  case sourceInAll => exact m (h.inAll ..)
  case zeros => exact m (h.addNode _)
  case sourceUp => exact m (j := 2) ((h.drawnAs ..).second ..)
  case sourceDown => exact m (j := 2) ((h.drawnAs ..).second ..)
  case sourceSmall => exact m (j := 18) (((h.inAll ..).second ..).second ..)
  case given | ofSet | xor | not | and | flip | concat | sumOf | low => exact m ((h.need _).addNode _)
  all_goals exact m (j := 0) ⟨h.1, h.2, h.3⟩
theorem coin (t : ℕ) : Near (k + 1) (coin t c).2 := ((h.need _).drawn ..).opened ..
theorem link : Near (k + 400) (link c).2 := by
  rw [link_eq]
  have o := owners_le c.plan
  have e := ((((h.mapM nuStep 3 (fun _ _ _ e => ((e.need _).drawn ..).input ..) (ownersOf c.plan) o).coin (afterOf c.plan)).mapM
    (sumStep (afterOf c.plan)) 2 (fun _ _ _ e => e.told.input ..) ((ownersOf c.plan).mapM nuStep c).1 (b := 32)
      (by rwa [mapM_length])).coin (afterOf c.plan + 2)).mapM
    (fun x : ℕ × Sums => dealer (afterOf c.plan) x.1 x.2) 6 (fun _ _ _ e => by
      rw [dealer_eq]; exact (((((((e.need _).masked ..).given ..).given ..).given ..).given ..).addLine ..).addLine ..)
    (((ownersOf c.plan).mapM nuStep c).1.mapM (sumStep (afterOf c.plan)) (Build.coin (afterOf c.plan) ((ownersOf c.plan).mapM nuStep c).2).2).1
    (b := 32) (by rwa [mapM_length, mapM_length])
  exact (e.mono (by omega)).same rfl rfl rfl
theorem weighed : Near (k + 400) (weigh (linked (opening c))) := by
  have o : Near k (opening c) := ⟨h.1, h.2, h.3⟩
  have l : Near (k + 400) (linked (opening c)) := by unfold linked; split; exacts [o.link, o.mono (by omega)]
  exact ⟨l.1, l.2, l.3⟩
theorem levels (whole : Ring) (l : List ℕ) (hl : l.length ≤ 66) : Near (k + 132) (l.zipIdx.mapM (fun x => level whole x.1 x.2) c).2 :=
  (h.mapM (fun x : ℕ × ℕ => level whole x.1 x.2) 2 (fun _ _ _ e => by unfold level; exact e.masked ..) l.zipIdx (b := 66)
    (by simpa using hl)).mono (by omega)
theorem checkWith (small whole l s i) (hl : l.length ≤ 66) : Near (k + 200) (checkWith small whole l s i c) := by
  have e1 := h.levels whole l hl
  have sl := h.1
  simp only [Build.checkWith]
  generalize l.zipIdx.mapM (fun x => level whole x.1 x.2) c = p at *
  have e2 : Near (k + 132 + 1) (if l = [] then (none, p.2) else (some (lastMask whole i p.2).1, (lastMask whole i p.2).2)).2 := by
    split
    exacts [e1.mono (by omega), (e1.drawn ..).told]
  generalize (if l = [] then (none, p.2) else (some (lastMask whole i p.2).1, (lastMask whole i p.2).2)) = q at *
  have e3 (x y) (hy : y ≤ 16) : Near (k + 200) (blinded whole x y q.2).2 :=
    ((e2.drawn ..).mapM _ 1 (fun _ _ _ e => e.apart ..) _ (b := 16) (by simpa using hy)).mono (by omega)
  have le (p : Prop) [Decidable p] : (if p then c.plan.terms.slots.val - 1 else 0) ≤ 16 := by split <;> omega
  exact ite_near (e2.mono (by omega)) ((e3 _ _ (le _)).same rfl rfl rfl)
theorem spread (small whole l s i) (hl : l.length ≤ 66) : Near (k + 200) (Spread.spread small whole l s i c) := by
  have y : (Spread.claimed c.plan small whole).length ≤ 16 := (List.length_filter_le ..).trans (by simpa using h.1)
  have e (x u v) := ((((h.levels whole l hl).need (whole = .K ∨ whole = .F ∨ ∃ n, whole = .L n)).mapM (Spread.opening' whole x) 1
    (fun _ _ _ e => (e.apart ..).told) _ y).mapM (fun s => Build.apart .Blind whole u (word s) none) 1 (fun _ _ _ e => e.apart ..) _ y).mapM
    (fun s => Build.apart .Blind whole u (word s) (if 0 < s then some v else none)) 1 (fun _ _ _ e => e.apart ..) _ y
  exact ((e ..).mono (by omega)).same rfl rfl rfl
theorem check (small whole p l) : Near (k + 200) (Spread.check small whole p l c) := by
  have b (l) : (Spread.blocks c.plan small whole p l).length ≤ 66 := by
    unfold Spread.blocks; dsimp only
    have m (l n : ℕ) : (cuts 64 l n).length + 1 ≤ 66 ∧ (cuts 64 l n).length + 1 + 1 ≤ 66 := by have := Rows.cuts_length 64 l n; omega
    split_ifs <;> simp only [List.length_cons, List.length_nil, m, Nat.zero_le]
  exact ite_near (h.spread _ _ _ _ _ (b _)) (h.checkWith _ _ _ _ _ (b _))
theorem checked : Near (k + 1000) (Spread.checked c) := ((((h.check ..).check ..).check ..).check ..).check ..
end Near
theorem near_of (h : Sound c n) (o : Outs c) : Near n c := ⟨h.slots_le, h.lengths.1, fun _ => o⟩
theorem outs_of (h : Spread.Built c n) : Outs c := by
  induction h with
  | new => simp [Outs, Build.new]
  | call x b _ _ _ ih => have := b.lt; exact ((near_of b.sound ih).call (by omega) x).3 (by omega)
  | onCovering _ ih => exact ih
  | inParts _ ih => exact ih
  | pack _ _ ih => exact ih
theorem outs_checked (h : Spread.Built c n) : Outs (Spread.checked (weigh (linked (opening c)))) := by
  have := h.lt
  exact (near_of h.sound (outs_of h)).weighed.checked.3 (by omega)

end Refine.SeedEngine.Batch.Build.Code
