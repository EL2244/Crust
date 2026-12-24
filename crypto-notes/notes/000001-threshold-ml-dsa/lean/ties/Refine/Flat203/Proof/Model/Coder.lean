import Refine.Flat203.Proof.Model.Walk
import Aggregate.Flat3.Statement.Words
/-! # Elements in messages and draws, and the round forms -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Flat203
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.WordReading Aggregate.Flat3 Refine.Flat Refine.Flat.Tape
open Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Circuit.Rounds.Prot (ret check)

/-- How the model and the code read elements of d words, alone and in lists that come limb by limb. -/
structure Coder (E : Type) where
  d : ℕ
  e : (ℕ → Word) → E
  el : Decode E
  lst : ∀ n, Decode (Fin n → E)
  el_w : el.w = d
  el_rd : ∀ f, rd el f = e f
  lst_w : ∀ n, (lst n).w = d * n
  lst_rd : ∀ n f i, rd (lst n) f i = e fun l => f (l * n + i)

variable [F : Frame] {g : Cell Srt → Val} {E : Type} [Field E] (c : Coder E) {B : Type}
namespace Coder
variable (g) in
/-- The tape of the code. -/
abbrev tape : Tape St E := tapeWhole g c.d c.e
/-- n rounds with one message d and one draw each. -/
def rounds {M : Type} (n : ℕ) (d : Decode M) : List Step := (List.range n).flatMap fun _ => [.msg d, .draw c.el]
omit F [Field E] in
theorem rounds_succ {M : Type} (n : ℕ) (d : Decode M) : c.rounds (n + 1) d = .msg d :: .draw c.el :: c.rounds n d := by
  simp only [rounds, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]; rfl
omit F [Field E] in
theorem rounds_zero {M : Type} (d : Decode M) : c.rounds 0 d = [] := rfl
omit F [Field E] in
theorem rounds_one {M : Type} (d : Decode M) : c.rounds 1 d = [.msg d, .draw c.el] := rfl

theorem read_eq : via words c.el = (c.tape g).readE := by
  simp only [via, readE, c.el_w, c.el_rd]
  exact bind_congr fun w => congrArg _ (congrArg _ (funext fun i => by simp [wordsAt]))
theorem draw_eq : via (bare g) c.el = (c.tape g).drawE := by
  simp only [via, drawE, c.el_w, c.el_rd]
  exact bind_congr fun w => congrArg _ (congrArg _ (funext fun i => by simp [wordsAt]))
theorem drawWhole_eq : (c.tape g).drawWhole = (c.tape g).drawE := rfl
theorem readWholes_eq (n : ℕ) : (c.tape g).readWholes n = (c.tape g).readEs n := rfl
theorem drawMap_eq : (c.tape g).drawMap = pure id := rfl
theorem reads_eq (n : ℕ) {k : (Fin n → E) → Soft St B} {k' : (ℕ → E) → Soft St B} (h : ∀ v, k v = k' (point v)) :
    (via words (Decode.pi n c.el) >>= k) = (c.tape g).readEs n >>= k' := by
  simp only [via, readEs, bind_assoc, pure_bind]
  rw [show (Decode.pi n c.el).w = c.d * n by rw [← c.el_w]; exact Nat.mul_comm _ _]
  refine bind_congr fun w => (h _).trans (congrArg _ (funext fun i => ?_))
  unfold point
  split
  · rw [rd_pi, c.el_rd, c.el_w, Nat.mul_comm]; rfl
  · rfl
/-- Elements that are read together may be read one by one. -/
theorem readEs_many (n : ℕ) : (c.tape g).readEs n = many (c.tape g).readE n := by
  have h := c.reads_eq (g := g) n (k := fun v => pure (point v)) (k' := pure) fun _ => rfl
  rw [via_pi source_words c.el n (k' := pure) fun _ => rfl, c.read_eq (g := g)] at h
  simpa only [bind_pure] using h.symm
theorem draws_eq (n : ℕ) {k : (Fin n → E) → Soft St B} {k' : (ℕ → E) → Soft St B} (h : ∀ v, k v = k' (point v)) :
    (via (bare g) (Decode.pi n c.el) >>= k) = many (c.tape g).drawE n >>= k' := by
  rw [via_pi (source_bare g) c.el n h, c.draw_eq]
theorem list_eq (n : ℕ) {k : (Fin n → E) → Soft St B} {k' : (ℕ → E) → Soft St B} (h : ∀ v, k v = k' (point v)) :
    (via words (c.lst n) >>= k) = (c.tape g).readList n >>= k' := by
  simp only [via, readList, bind_assoc, pure_bind, c.lst_w]
  refine bind_congr fun w => (h _).trans (congrArg _ (funext fun i => ?_))
  unfold point
  split
  · rw [c.lst_rd]; rfl
  · rfl
theorem readEs_one (k : (ℕ → E) → Soft St B) :
    ((c.tape g).readEs 1 >>= k) = (c.tape g).readE >>= fun a => k (Function.update 0 0 a) := by
  simp only [readEs_many, many, bind_assoc, pure_bind]
theorem readEs_two (k : E → E → Soft St B) : ((c.tape g).readEs 2 >>= fun m => k (m 0) (m 1)) =
    (c.tape g).readE >>= fun a => (c.tape g).readE >>= fun b => k a b := by
  simp [readEs_many, many]
theorem readEs_three (k : E → E → E → Soft St B) : ((c.tape g).readEs 3 >>= fun m => k (m 0) (m 1) (m 2)) =
    (c.tape g).readE >>= fun a => (c.tape g).readE >>= fun b => (c.tape g).readE >>= fun d => k a b d := by
  simp [readEs_many, many]
theorem readEs_four (k : E → E → E → E → Soft St B) : ((c.tape g).readEs 4 >>= fun m => k (m 0) (m 1) (m 2) (m 3)) =
    (c.tape g).readE >>= fun a => (c.tape g).readE >>= fun b => (c.tape g).readE >>= fun d => (c.tape g).readE >>= fun e =>
      k a b d e := by
  simp [readEs_many, many]
theorem two_eq (k : E × E → Soft St B) :
    (via words (c.el.pair c.el) >>= k) = (c.tape g).readEs 2 >>= fun m => k (m 0, m 1) := by
  rw [c.readEs_two fun a b => k (a, b), via_pair source_words, c.read_eq (g := g)]
  simp only [bind_assoc, pure_bind]

variable [Fintype E]
/-- A round form on the listed coordinates. -/
theorem runs_over {M : Type} {d : Decode M} {round : E → E → Prot (E × E)} {r : E → E → Soft St (E × E)}
    (h : ∀ p x, Runs g (round p x) [.msg d, .draw c.el] [0] (r p x)) :
    ∀ (ks : List ℕ) st, Runs g (overCoords round ks st) (c.rounds ks.length d) (List.replicate ks.length 0) (along r ks st)
  | [], st => .ret st
  | _ :: ks, _ => ((h _ _).bind fun _ => runs_over h ks _).steps (c.rounds_succ ..).symm rfl
theorem runs_plain (x : E) : Runs g (plainRound x) [.msg (c.el.pair c.el), .draw c.el] [0] ((c.tape g).plain x) :=
  (Runs.send _ fun _ => .draw _ fun _ => .ret _).congr (by rw [c.two_eq (g := g), c.draw_eq]; rfl)
theorem runs_eqDiff (p x : E) :
    Runs g (eqRoundDiff p x) [.msg (c.el.pair c.el), .draw c.el] [0] ((c.tape g).eqDiff p x) :=
  (Runs.send _ fun _ => .draw _ fun _ => .ret _).congr (by rw [c.two_eq (g := g), c.draw_eq]; rfl)
theorem runs_eqRound (n : ℕ) (p x : E) :
    Runs g (Trees.eqRound n p x) [.msg (Decode.pi n c.el), .draw c.el] [0] ((c.tape g).eqRound n p x) :=
  (Runs.send _ fun _ => .draw _ fun _ => .ret _).congr (c.reads_eq n fun v => by
    rw [c.draw_eq]
    simp only [Finset.sum_range, point, Fin.is_lt, dif_pos])
theorem runs_plains (n : ℕ) (x : E) :
    Runs g (plainRounds n x) (c.rounds n (c.el.pair c.el)) (List.replicate n 0) ((c.tape g).plains n x) := by
  have := c.runs_over (g := g) (fun _ x => c.runs_plain x) (List.range n) (x, 0)
  rw [List.length_range] at this
  exact this
/-- Rounds that bind the m variables from low on, the highest first. -/
theorem runs_bind (low : ℕ) : ∀ (m : ℕ) (h : E) pt,
    Runs g (Aggregate.Flat3.bind low m h pt) (bindSteps c.el m) (List.replicate m 0) (bindAt (c.tape g) low m (h, pt))
  | 0, _, _ => .ret _
  | m + 1, h, pt => by
    refine ((Runs.send (c.el.pair c.el) fun _ => .draw c.el fun _ => runs_bind low m _ _).steps
      (c.rounds_succ m _).symm rfl).congr ?_
    rw [c.two_eq (g := g), c.draw_eq, bindAt, List.range'_concat, List.reverse_append, List.reverse_singleton,
      List.singleton_append, along, plain]
    simp only [bind_assoc, pure_bind, Nat.one_mul]
    rfl
end Coder

/-- Elements of four words. -/
def coderFour : Coder Fields.E4 where
  d := 4
  e w := Aggregate.Reader.e4 fun i => w i
  el := el
  lst := list4
  el_w := rfl
  el_rd f := congrArg Aggregate.Reader.e4 (funext fun j => congrArg f (by simp [Decode.word]))
  lst_w _ := rfl
  lst_rd n f i := congrArg Aggregate.Reader.e4 (funext fun j => congrArg f (by simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]))

end Refine.Flat203
