import Refine.Flat203.Proof.Model.Trees
import Refine.Flat203.Proof.Model.Boundaries
import Refine.Flat203.Proof.Registered
/-! # The product trees of the registered form -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Flat203.Reg
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.WordReading Aggregate.Flat3 Refine.Flat Refine.Flat.Tape
open Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Flat (cat)
open Aggregate.Registered (Rows OnEntries headed merged four Apart powerSteps treeSteps)
open Aggregate.Bottom (fourSteps)

variable [Fr : Frame] {g : Cell Srt → Val} {E : Type} [Field E] [Fintype E] (c : Coder E) {S : Type}

theorem quiet_headed {A : Type} (d : Decode A) (k : ℕ) {n : ℕ} (ks : List ℕ) (hn : ks.length = n) (ok : A → Prop) (f : A → E)
    (q : ℕ → E) {next : A → E × (ℕ → E) → Prot S} {a : A → E × (ℕ → E) → Soft St S} {ss} (h : ∀ x s, Quiet g (next x s) ss (a x s)) :
    Quiet g (headed k ks ok f q next) (c.rounds 1 (d.pair (Decode.pi 4 c.el)) ++ (c.rounds n (Decode.pi 4 c.el) ++ ss))
      (via words d >>= fun x => Flat.Soft.need (ok x) >>= fun _ => along ((c.tape g).eqRound 4) (k :: ks) (f x, q) >>= a x) := by
  refine (Quiet.send _ fun m => .check (.draw _ fun y => (c.quiet_over (c.runs_eqRound 4) ks hn _).bind fun s => h _ s)).congr ?_
  rw [via_pair source_words]
  simp only [bind_assoc, pure_bind, along, Tape.eqRound]
  refine bind_congr fun x => ?_
  rw [Soft.need_comm]
  refine c.reads_eq 4 fun v => bind_congr fun _ => ?_
  rw [c.draw_eq]
  simp only [Finset.sum_range, point, Fin.is_lt, dif_pos]
theorem quiet_four (o : BotOut E) (s : E × (ℕ → E)) : Quiet g (four o s) (fourSteps c.el)
    ((c.tape g).readEs 4 >>= fun h => Flat.Soft.need (∏ b ∈ range 4, (1 + o.rb b * h b) = s.1) >>= fun _ =>
      many (c.tape g).drawE 2 >>= fun y => pure (Flat.ext 2 h y, cat 2 y s.2)) :=
  (Quiet.send _ fun _ => .check (.draw _ fun _ => .ret _)).congr (c.reads_eq 4 fun h =>
    Soft.need_congr_bind (by simp [Finset.prod_range, point]) fun _ => c.draws_eq 2 fun y => rfl)
theorem leafRounds_eq (w : ℕ) (o : BotOut E) : (c.tape g).leafRounds (w + 4) o = Flat.Soft.need (Apart w o) >>= fun _ =>
    along ((c.tape g).eqRound 4) (List.range (w + 4)) (merged w o) >>= fun s => (c.tape g).readEs 4 >>= fun h =>
      Flat.Soft.need (∏ b ∈ range 4, (1 + o.rb b * h b) = s.1) >>= fun _ =>
      many (c.tape g).drawE 2 >>= fun y => pure (Flat.ext 2 h y, cat 2 y s.2) := by
  simp only [Tape.leafRounds, c.drawMap_eq, pure_bind, id]
  rfl
theorem coords_cons {e : ℕ} (he : 3 ≤ e) (np : ℕ) : layerCoords (e + 1) np = e :: (layerCoords (e + 1) np).tail := by
  obtain ⟨m, rfl⟩ : ∃ m, e = m + 3 := ⟨e - 3, by omega⟩
  simp [layerCoords, show m + 3 + 1 - 3 = m + 1 from rfl, List.range_succ]

/-- The tests of the tree of powers, for the claim s on the leaves. -/
def PowerTests (o : Rows) (η : ℕ → E) (s : E × (ℕ → E)) (w : Powers E) : Prop :=
  (w.twisted.1 = ext2 (o.hx + 5) 5 (fun x g => ∑ a ∈ range 23, w.lt ^ a * o.twist s.2 a x g) w.twisted.2 * (w.vb + 1) ∧
    w.bits.BitHolds (o.hx + 5) 7 o.digit ∧ w.leaves.1 = Flat.ext 13 (Rows.square η) w.leaves.2) ∧
  s.1 = (Flat.ext (o.hx + 16) (o.first η) s.2 + eqv 2 (drop (o.hx + 14) s.2) 1 * (1 + s.2 13) * ∑ a ∈ range 23, w.ya a ^ 2 ^ a) *
    Flat.ext (o.hx + 16) (o.second η) s.2
theorem quiet_powers (o : Rows) (η : ℕ → E) (s : E × (ℕ → E)) : Quiet g (o.powers η s) (powerSteps c.el o.hx)
    (powers (c.tape g) (o.hx + 4) >>= fun w => Flat.Soft.need (PowerTests o η s w)) := by
  have hl : (layerCoords (o.hx + 4 + 1) 5).tail.length = o.hx + 9 := by simp [layerCoords]
  refine (Quiet.send _ fun ya => .check (.draw _ fun lt => (c.quiet_plains _ _).bind fun t =>
    quiet_headed c c.el _ _ hl _ _ _ fun _ x =>
    (Quiet.send _ fun _ => .draw _ fun _ => .check (.ret _)).bind fun d =>
    (c.quiet_layers (by omega) _ _ _ (by decide)).bind fun n => (c.quiet_bottom _ _ _).bind fun b => .check
    ((c.quiet_over (c.runs_eqRound 4) _ List.length_range _).bind fun s => (quiet_four c b s).bind fun v =>
      .check (.ret _)))).congr ?_
  rw [powers, show layers 6 = [2, 2, 2] from rfl]
  simp only [bind_assoc, pure_bind, bind_pure_unit]
  refine c.reads_eq 23 fun ya => ?_
  rw [c.draw_eq, c.read_eq (g := g)]
  refine need_step fun lt => ?_
  rw [show ∑ a : Fin 23, lt ^ a.val * ya a = ∑ a ∈ range 23, lt ^ a * point ya a by
    simp only [Finset.sum_range, point, Fin.is_lt, dif_pos]]
  refine need_step fun t => need_step fun vb => ?_
  rw [Soft.need_and_bind, Tape.dense, Tape.layer, c.drawMap_eq, ← coords_cons (by omega)]
  simp only [bind_assoc, pure_bind, id, c.readWholes_eq]
  refine need_step fun x => ?_
  rw [Soft.need_comm]
  refine c.reads_eq 4 fun v => ?_
  rw [Soft.need_comm]
  refine c.draws_eq 2 fun y => ?_
  rw [Soft.need_comm]
  refine Soft.need_congr_bind (by simp [Finset.prod_range_succ, point]) fun _ => need_step fun n => need_step fun b => ?_
  rw [leafRounds_eq c 7 b, Soft.need_and_bind, ← and_assoc, and_comm, ← Soft.need_and_bind]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun _ => need_step fun u => need_step fun h => need_step fun _ => need_step fun y => ?_
  rw [Soft.need_and]
  refine congrArg _ (propext ?_)
  simp only [PowerTests, Finset.sum_range (n := 23), point, Fin.is_lt, dif_pos]
  exact ⟨fun h => ⟨⟨h.1.1.2, h.1.2, h.2⟩, h.1.1.1⟩, fun h => ⟨⟨⟨h.2, h.1.1⟩, h.1.2.1⟩, h.1.2.2⟩⟩

/-- The trees after the long sums. -/
def treesFrom {σ : Type} (T : Tape σ E) (r hx b : ℕ) (V : ℕ → ℕ → ℕ) : Soft σ (Grown E) := do
  T.grind b
  let η ← many T.drawWhole 14
  let τ ← many T.drawE r
  let n ← T.dense r (layers hx) 0 (Flat.ext r (fun y => ∏ t ∈ range 14, η t ^ V y t) τ, τ)
  let va ← T.readE
  let sg ← many T.drawE 2
  let x ← T.dense r (layers 12) (hx + 2) ((eqv 2 sg 0 + eqv 2 sg 2) * va + eqv 2 sg 1 * n.1 + eqv 2 sg 3, cat (r + hx) n.2 sg)
  let o ← T.bot r (hx + 10) x
  let v ← T.readEs 3
  let sd := eqv 2 (drop (hx + 8) o.word)
  Flat.Soft.need (o.value = sd 0 * v 0 + sd 1 * (1 + o.word 7) * v 1 + sd 2 * eqv 4 (drop 4 o.word) 0 * v 2)
  let t ← T.table (hx + 14) true o
  let w ← powers T (hx + 4)
  pure ⟨⟨V, η, o, t.1, t.2.1, t.2.2⟩, v, w⟩
theorem trees_eq {σ : Type} (T : Tape σ E) (P : Aggregate.Registered.Pub) (b : ℕ) : trees T P b = T.words (14 * 2 ^ P.r) >>= fun low =>
    T.words ((5 * (P.top - 64) * 2 ^ P.r + 63) / 64) >>= fun high => treesFrom T P.r (P.e - 4) b (sumsOf P low high) := rfl
theorem treesFrom_congr {σ B : Type} (T : Tape σ E) (r hx b : ℕ) (V) {k k' : Grown E → Soft σ B}
    (h : ∀ l, l.V = V → k l = k' l) : (treesFrom T r hx b V >>= k) = treesFrom T r hx b V >>= k' := by
  simp only [treesFrom, bind_assoc, pure_bind]
  iterate 12 refine bind_congr fun _ => ?_
  exact h _ rfl

theorem runs_trees (o : Rows) (hr : 3 ≤ o.r) {b : ℕ} (hb : b ≠ 0) :
    Runs g (o.trees (E := E) b) (treeSteps c.el o.r o.hx) (b :: List.replicate (rounds (treeSteps c.el o.r o.hx) - 1) 0)
      (treesFrom (c.tape g) o.r o.hx b o.V >>= fun l => Flat.Soft.need (l.Powered o ∧ l.Leaved o) >>= fun _ =>
        pure (l.planes o.r o.hx, l.entries o.hx, l.records o.hx)) := by
  rw [Rows.trees]
  refine ((Runs.ground ((Decode.pi 14 c.el).pair (Decode.pi o.r c.el)) hb fun d => (c.quiet_dense hr 0 o.hx _).bind fun n =>
    .send c.el fun va => .draw (Decode.pi 2 c.el) fun sg =>
    (c.quiet_dense hr (o.hx + 2) 12 _).bind fun x => (c.quiet_bottom o.r (o.hx + 10) _).bind fun b =>
    quiet_headed c (c.el.pair (c.el.pair c.el)) 0 (List.range' 1 (o.hx + 10 + 3)) List.length_range' _ _ _ fun v s =>
    (quiet_four c b s).bind fun t => (c.quiet_over (c.runs_eqRound 2) (List.range (o.hx + 10 + 6)) List.length_range _).bind fun u =>
    (quiet_powers c o _ u).map _).steps rfl rfl).congr ?_
  rw [treesFrom, via_pair (source_bare g)]
  simp only [bind_assoc, pure_bind, c.drawWhole_eq]
  refine bind_congr fun _ => c.draws_eq _ fun η => c.draws_eq _ fun τ => ?_
  simp only [Rows.raise, Nat.zero_add]
  refine bind_congr fun n => ?_
  rw [c.read_eq (g := g)]
  refine bind_congr fun va => c.draws_eq 2 fun sg => bind_congr fun x => bind_congr fun b => ?_
  rw [via_pair source_words, via_pair source_words, c.read_eq (g := g), Tape.table,
    show o.hx + 14 = o.hx + 10 + 4 from rfl, leafRounds_eq c (o.hx + 10) b,
    show List.range (o.hx + 10 + 4) = 0 :: List.range' 1 (o.hx + 10 + 3) from by rw [List.range_eq_range', List.range'_succ],
    c.readEs_many 3]
  simp only [bind_assoc, pure_bind, c.drawMap_eq, id, if_true, show ∀ a : Soft St E, Flat.many a 3 =
    a >>= fun x => a >>= fun y => a >>= fun z => pure (Function.update (Function.update (Function.update (0 : ℕ → E) 0 x) 1 y) 2 z) from
      fun a => by simp only [Flat.many, bind_assoc, pure_bind], ← Soft.need_and_bind]
  refine bind_congr fun v₀ => bind_congr fun v₁ => bind_congr fun v₂ => Soft.need_congr_bind (by simp) fun _ =>
    bind_congr fun _ => bind_congr fun s => bind_congr fun h => bind_congr fun _ => bind_congr fun y => bind_congr fun u =>
    bind_congr fun w => Eq.trans (Soft.need_congr_bind Iff.rfl fun _ => ?_) (Soft.need_and_bind ..).symm
  simp [Grown.planes, Grown.entries, Grown.records, Grown.served]

end Refine.Flat203.Reg
