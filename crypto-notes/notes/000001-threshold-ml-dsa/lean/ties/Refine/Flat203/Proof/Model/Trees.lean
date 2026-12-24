import Refine.Flat203.Proof.Model.Coder
import Aggregate.Flat.Statement.Bottom
/-! # Product trees -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Flat203
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.WordReading Aggregate.Flat3 Refine.Flat Refine.Flat.Tape
open Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Circuit.Rounds.Prot (ret check)
open Aggregate.Flat (cat)

theorem rounds_append : ∀ a b : List Step, rounds (a ++ b) = rounds a + rounds b
  | [], _ => (Nat.zero_add _).symm
  | .msg _ :: a, b => rounds_append a b
  | .draw _ :: a, b => by simp only [List.cons_append, rounds, rounds_append a b]; omega

variable [F : Frame] {g : Cell Srt → Val}
variable (g) in
/-- Rounds with no nonce. -/
def Quiet {S : Type} (q : Prot S) (ss : List Step) (a : Soft St S) : Prop := Runs g q ss (List.replicate (rounds ss) 0) a
namespace Quiet
variable {S T : Type} {q : Prot S} {ss ss₂ : List Step} {a a' : Soft St S}
theorem ret (x : S) : Quiet g (ret x) [] (pure x) := Runs.ret x
theorem congr (h : Quiet g q ss a) (e : a = a') : Quiet g q ss a' := e ▸ h
theorem steps {ss'} (h : Quiet g q ss a) (e : ss = ss') : Quiet g q ss' a := e ▸ h
theorem bind {r : S → Prot T} {b : S → Soft St T} (h : Quiet g q ss a) (hr : ∀ x, Quiet g (r x) ss₂ (b x)) :
    Quiet g (q.bind r) (ss ++ ss₂) (a >>= b) :=
  (Runs.bind h hr).steps rfl (by rw [rounds_append, List.replicate_add])
theorem map (f : S → T) (h : Quiet g q ss a) : Quiet g (q.map f) ss (a >>= fun x => pure (f x)) := Runs.map f h
theorem check {P : Prop} [Decidable P] (h : Quiet g q ss a) : Quiet g (check P q) ss (Flat.Soft.need P >>= fun _ => a) :=
  Runs.check h
theorem send {M : Type} {k : M → Prot S} {b : M → Soft St S} (d : Decode M) (h : ∀ m, Quiet g (k m) ss (b m)) :
    Quiet g (.send M k) (.msg d :: ss) (via words d >>= b) := Runs.send d h
theorem draw {C : Type} [Fintype C] [Nonempty C] {k : C → Prot S} {b : C → Soft St S} (d : Decode C)
    (h : ∀ m, Quiet g (k m) ss (b m)) : Quiet g (draw C k) (.draw d :: ss) (via (bare g) d >>= b) := Runs.draw d h
end Quiet

theorem along_append {σ L : Type} (r : L → L → Soft σ (L × L)) : ∀ (ks ks' : List ℕ) st,
    along r (ks ++ ks') st = along r ks st >>= along r ks'
  | [], _, _ => by rw [along, pure_bind]; rfl
  | _ :: ks, ks', _ => by
    rw [List.cons_append, along, along, bind_assoc]
    exact bind_congr fun _ => along_append r ks ks' _

variable {E : Type} [Field E] [Fintype E] (c : Coder E)
namespace Coder
omit F in
theorem rounds_rounds {M : Type} (d : Decode M) : ∀ n, WordReading.rounds (c.rounds n d) = n
  | 0 => rfl
  | n + 1 => by rw [c.rounds_succ, WordReading.rounds, WordReading.rounds, rounds_rounds d n]
theorem quiet_over {M : Type} {d : Decode M} {round : E → E → Prot (E × E)} {r : E → E → Soft St (E × E)}
    (h : ∀ p x, Runs g (round p x) [.msg d, .draw c.el] [0] (r p x)) {n : ℕ} (ks : List ℕ) (hn : ks.length = n) (st) :
    Quiet g (overCoords round ks st) (c.rounds n d) (along r ks st) := by
  subst hn
  exact (c.runs_over h ks st).steps rfl (by rw [c.rounds_rounds])
theorem quiet_plains (n : ℕ) (x : E) : Quiet g (plainRounds n x) (c.rounds n (c.el.pair c.el)) ((c.tape g).plains n x) :=
  (c.runs_plains n x).steps rfl (by rw [c.rounds_rounds])

theorem quiet_layer {nr : ℕ} (hnr : 3 ≤ nr) (np : ℕ) {a : ℕ} (ha : a = 1 ∨ a = 2) (st) :
    Quiet g (Trees.layer nr np a st) (c.rounds (nr + np) (Decode.pi (2 ^ a) c.el) ++
      if a = 1 then [.msg (c.el.pair c.el), .draw c.el] else [.msg (Decode.pi 4 c.el), .draw (Decode.pi 2 c.el)])
      ((c.tape g).layer nr np a st) := by
  have hl : (layerCoords nr np).length = nr + np := by simp [layerCoords]; omega
  rw [Tape.layer, c.drawMap_eq, pure_bind]
  refine (c.quiet_over (c.runs_eqRound _) _ hl st).bind fun o => ?_
  rcases ha with rfl | rfl
  · rw [if_pos rfl, if_pos rfl]
    refine (Quiet.map _ (Quiet.send _ fun _ => .draw _ fun _ => .check (.ret _))).congr ?_
    simp only [c.two_eq (g := g), c.draw_eq, c.readWholes_eq, many, bind_assoc, pure_bind, pow_one, id]
    refine bind_congr fun v => bind_congr fun y => Soft.need_congr_bind (by simp [Finset.prod_range_succ]) fun _ => ?_
    congr 2
    · simp [Flat.ext, eqv, Finset.sum_range_succ]; ring
    · funext k
      unfold shiftIn
      split_ifs with h1 h2
      · rfl
      · rw [show k - nr = 0 by omega]; simp
      · rfl
  · rw [if_neg (by decide), if_neg (by decide)]
    refine (Quiet.map _ (Quiet.send _ fun _ => .draw _ fun _ => .check (.ret _))).congr ?_
    simp only [bind_assoc, pure_bind, id, c.readWholes_eq]
    refine c.reads_eq 4 fun v => c.draws_eq 2 fun y => Soft.need_congr_bind (by simp [Finset.prod_range_succ, point]) fun _ => ?_
    congr 2
theorem quiet_layers {nr : ℕ} (hnr : 3 ≤ nr) : ∀ (as : List ℕ) np st, (∀ a ∈ as, a = 1 ∨ a = 2) →
    Quiet g (layersFrom nr as np st) (Aggregate.Bottom.denseSteps c.el nr as np) ((c.tape g).dense nr as np st)
  | [], _, st, _ => .ret st
  | a :: as, np, st, h => (c.quiet_layer hnr np (h a (by simp)) st).bind fun _ =>
    quiet_layers hnr as _ _ fun b hb => h b (by simp [hb])
theorem quiet_dense {nr : ℕ} (hnr : 3 ≤ nr) (np h : ℕ) (st) :
    Quiet g (Trees.dense nr np h st) (Aggregate.Bottom.denseSteps c.el nr (layers h) np) ((c.tape g).dense nr (layers h) np st) :=
  c.quiet_layers hnr _ _ _ fun a ha => by
    simp only [layers, List.mem_append, List.mem_replicate] at ha
    omega

theorem quiet_bottom (nr w : ℕ) (st) :
    Quiet g (Aggregate.Bottom.bottom nr w st) (Aggregate.Bottom.bottomSteps c.el nr w) ((c.tape g).bot nr w st) := by
  rw [Tape.bot, c.drawMap_eq, pure_bind]
  refine (c.quiet_plains _ _).bind fun o => ?_
  refine (Quiet.send _ fun d => .check (.draw _ fun y₀ =>
    (c.quiet_over c.runs_eqDiff _ List.length_range' _).bind fun a =>
    (Quiet.send _ fun _ => .draw _ fun _ => .check (.ret _)).bind fun e =>
    (c.quiet_over c.runs_eqDiff _ List.length_range _).bind fun b =>
    .send _ fun x => .check (.draw _ fun ν => .ret _))).congr ?_
  rw [via_pair source_words, via_pair source_words c.el c.el, c.read_eq (g := g), c.readWholes_eq, c.readEs_one,
    show List.range (nr + w + 4) = 0 :: List.range' 1 (nr + w + 3) from by rw [List.range_eq_range', List.range'_succ]]
  simp only [bind_assoc, pure_bind, id, along, Function.update_self]
  refine bind_congr fun t => bind_congr fun d => ?_
  rw [Tape.eqDiff, bind_assoc, Soft.need_comm, ← c.two_eq (g := g) (fun m => Flat.Soft.need (t * d = o.1) >>= fun _ =>
    ((c.tape g).drawE >>= fun y => pure (_ + _ * m.1 + y * (m.1 + m.2 + y * m.2), y)) >>= _), via_pair source_words,
    c.read_eq (g := g)]
  simp only [bind_assoc, pure_bind, c.draw_eq, many]
  refine bind_congr fun m₀ => bind_congr fun m₁ => Soft.need_congr_bind (by rw [mul_comm]) fun _ =>
    bind_congr fun y₀ => bind_congr fun a => ?_
  simp only [Function.update_self]
  refine (c.readEs_two _).symm.trans (bind_congr fun v => bind_congr fun y => bind_congr fun _ => bind_congr fun _ =>
    bind_congr fun b => c.reads_eq 4 fun x => Soft.need_congr_bind (by simp [point]) fun _ => ?_)
  refine Eq.trans (c.draws_eq (g := g) 2 (k' := fun ν => pure (⟨fun t => if t < 3 then b.2 (nr + w - 5 + 6 + t) else b.2 (t - 3),
    fun t => if t < 2 then b.2 (nr + w - 5 + 4 + t) else b.2 (nr - 3 + (t - 2)), cat 2 ν (drop (nr + w - 5) b.2),
    Flat.ext 2 (point x) ν, o.2, drop nr st.2, cat 4 (fun k => if k < 3 then o.2 (w + 5 + k) else o.2 4) fun k => o.2 (5 + k),
    t⟩ : BotOut E)) fun ν => rfl) ?_
  simp only [many, bind_assoc, pure_bind]
end Coder

end Refine.Flat203
