import Refine.Flat203.Proof.Model.Trees
/-! # The zerocheck and the closing rounds -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Flat203
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.WordReading Aggregate.Flat3 Refine.Flat Refine.Flat.Tape
open Aggregate.Iop.Inner
open Aggregate.Iop.Fields (K)
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Circuit.Rounds.Prot (ret check)
open Aggregate.Flat (cat middle ending rowPoint)

variable [F : Frame] {g : Cell Srt → Val} {E : Type} [Field E] [Fintype E] (c : Coder E) {S : Type}

theorem quiet_bool {M : Type} {d : Decode M} {step : ℕ → E → M → E → E} {r : E → E → Soft St (E × E)} (ro : ℕ → E) :
    ∀ (ks : List ℕ) (st : E × (ℕ → E)), ks.Nodup → (∀ k ∈ ks, st.2 k = ro k) →
      (∀ k x, (via words d >>= fun m => (c.tape g).drawE >>= fun y => pure (step k x m y, y)) = r (ro k) x) →
      Quiet g (boolRounds step ks st) (c.rounds ks.length d) (along r ks st)
  | [], st, _, _, _ => .ret st
  | k :: ks, st, hn, hs, h => by
    obtain ⟨hk, hn⟩ := List.nodup_cons.1 hn
    refine ((Quiet.send d fun m => .draw c.el fun x => quiet_bool ro ks _ hn (fun j hj => ?_) h).steps
      (c.rounds_succ ..).symm).congr ?_
    · exact (Function.update_of_ne (by rintro rfl; exact hk hj) _ _).trans (hs j (by simp [hj]))
    · rw [along, hs k (by simp), ← h, c.draw_eq]
      simp only [bind_assoc, pure_bind]
theorem quiet_free {M : Type} {d : Decode M} {step : ℕ → E → M → E → E} {r : E → Soft St (E × E)}
    (h : ∀ k x, (via words d >>= fun m => (c.tape g).drawE >>= fun y => pure (step k x m y, y)) = r x) :
    ∀ (ks : List ℕ) (st : E × (ℕ → E)), Quiet g (boolRounds step ks st) (c.rounds ks.length d) (along (fun _ => r) ks st)
  | [], st => .ret st
  | k :: ks, st => by
    refine ((Quiet.send d fun m => .draw c.el fun x => quiet_free h ks _).steps (c.rounds_succ ..).symm).congr ?_
    rw [along, ← h k, c.draw_eq]
    simp only [bind_assoc, pure_bind]
theorem plain_eq (k : ℕ) (x : E) : (via words (c.el.pair c.el) >>= fun m => (c.tape g).drawE >>= fun y =>
    pure (plainStep k x m y, y)) = (c.tape g).plain x := c.two_eq _
theorem eqDiff_eq (ro : ℕ → E) (k : ℕ) (x : E) : (via words (c.el.pair c.el) >>= fun m => (c.tape g).drawE >>= fun y =>
    pure (eqStep ro k x m y, y)) = (c.tape g).eqDiff (ro k) x := c.two_eq _
theorem cubic_eq (k : ℕ) (x : E) : (via words (c.el.pair (c.el.pair c.el)) >>= fun m => (c.tape g).drawE >>= fun y =>
    pure (laneStep k x m y, y)) = (c.tape g).cubic x := by
  simp only [via_pair source_words, c.read_eq (g := g), bind_assoc, pure_bind]
  exact (c.readEs_three _).symm
theorem quiet_slots (ro : ℕ → E) : ∀ (ks : List ℕ) st,
    Quiet g (boolRounds (fun k (x : E × E) (m : (E × E) × E × E) y => (eqStep ro k x.1 m.1 y, plainStep k x.2 m.2 y)) ks st)
      (c.rounds ks.length ((c.el.pair c.el).pair (c.el.pair c.el))) ((c.tape g).slotRounds ro ks st)
  | [], st => .ret st
  | k :: ks, st => by
    refine ((Quiet.send _ fun m => .draw c.el fun x => quiet_slots ro ks _).steps (c.rounds_succ ..).symm).congr ?_
    simp only [Tape.slotRounds, via_pair source_words, c.read_eq (g := g), c.draw_eq, bind_assoc, pure_bind]
    exact (c.readEs_four _).symm

variable [Algebra K E] (B : Bool8 K E) (n : ℕ)
/-- The whole zerocheck for the claims C, and its steps. -/
def halfProt (C : Carry E) (out : (ℕ → E) → (ℕ → E) → E → S) : Prot S :=
  draw (Fin (n + 7) → E) fun r => .send (Fin 63 → E) fun gs => draw (E × (Fin C.count → E)) fun zu =>
  middle B n (point r) (B.skip gs zu.1) (∑ i ∈ range C.count, point zu.2 i * C.val i)
    (fun q (m : Fin C.count → E) => ∑ i ∈ range C.count, point zu.2 i * eqPt n (C.pl i) q * point m i)
    fun rt zo zt zy f cb mv => draw (Fin (6 + C.links) → E) fun a =>
    ending B n ⟨B.lag zu.1, point a, rt, zt, zy⟩ zo
      (point a 0 * f 0 + point a 1 * f 1 + point a 2 * f 2 + point a 3 * f 3 + point a 4 * cb + point a 5 * point mv C.links +
        ∑ i ∈ range C.links, point a (6 + i) * point mv i)
      (C.weight (point a)) (fun q x => x + C.msg q) (Prod.fst : E × E → E) (out zo)
@[inherit_doc halfProt]
def halfSteps (count links : ℕ) : List Step :=
  let two := c.el.pair c.el
  .draw (Decode.pi (n + 7) c.el) :: .msg (c.lst 63) :: .draw (c.el.pair (Decode.pi count c.el)) ::
    (c.rounds n (two.pair two) ++ .msg ((c.el.pair (Decode.pi count c.el)).pair two) :: .draw c.el ::
    (c.rounds 7 two ++ (c.rounds 5 (c.el.pair two) ++ .msg (Decode.pi 4 c.el) :: .draw (Decode.pi (6 + links) c.el) ::
    (c.rounds 19 two ++ .msg (c.el.pair two) :: .draw c.el :: (c.rounds 19 two ++ [.msg two, .draw two])))))

theorem quiet_half (C : Carry E) (hC : C.absorbed = []) (out : (ℕ → E) → (ℕ → E) → E → S) :
    Quiet g (halfProt B n C out) (halfSteps c n C.count C.links)
      ((c.tape g).half B n C 0 0 >>= fun x => (c.tape g).drawE >>= fun _ => pure (out x.1 x.2.1 x.2.2)) := by
  refine (Quiet.draw _ fun r => .send _ fun gs => .draw _ fun zu =>
    ((quiet_slots c _ _ _).steps (by rw [List.length_reverse, List.length_range])).bind fun s₁ =>
    .send _ fun m => .check (.draw _ fun x =>
    (quiet_bool c _ (List.range 7).reverse _ (by decide) (fun k hk => by exact Function.update_of_ne (show k ≠ 7 by rintro rfl; simp at hk) _ (rowPoint B n (point r)))
      (eqDiff_eq c _)).bind fun s₂ =>
    (quiet_free c (cubic_eq c) (List.range 5).reverse _).bind fun s₃ =>
    .send _ fun f => .check (.draw _ fun a =>
    (quiet_free c (plain_eq c) (List.range 19) _).bind fun s => .send _ fun v => .draw _ fun y =>
    (quiet_free c (plain_eq c) (List.range' 1 19) _).bind fun t => .send _ fun m => .check (.draw _ fun x =>
      .check (.ret _))))).congr ?_
  rw [Tape.half, Tape.middle, hC, show (List.range 8).reverse = 7 :: (List.range 7).reverse from rfl]
  simp only [Tape.ending, Tape.plains, show List.range 20 = 0 :: List.range' 1 19 from rfl, along,
    show List.forM ([] : List (List Word)) (c.tape g).absorb = pure () from rfl,
    show ∀ x, (c.tape g).grindSub x = pure () from fun _ => rfl, bind_assoc, pure_bind]
  refine c.draws_eq _ fun r => c.list_eq _ fun gs => ?_
  rw [via_pair (source_bare g), c.draw_eq]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun z => c.draws_eq _ fun u => ?_
  rw [show (fun i : Fin 63 => point gs i) = gs from funext fun i => dif_pos i.2]
  refine bind_congr fun s₁ => ?_
  rw [via_pair source_words, via_pair source_words c.el (Decode.pi _ _), c.read_eq (g := g), ← c.readEs_many]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun cb => c.reads_eq _ fun mv => ?_
  rw [show (if 7 = 0 then B.r0 else point r (n + 7 - 1)) = rowPoint B n (point r) 7 from rfl, ← eqDiff_eq c _ 7, bind_assoc,
    Soft.need_comm]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun m => bind_congr fun _ => bind_congr fun x => bind_congr fun s₂ => bind_congr fun s₃ =>
    c.reads_eq _ fun f => Soft.need_congr_bind Iff.rfl fun _ => c.draws_eq _ fun a => bind_congr fun s => ?_
  rw [via_pair source_words, c.read_eq (g := g)]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun v => ?_
  rw [← plain_eq c 0]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun m => bind_congr fun y => bind_congr fun t => (c.two_eq _).trans
    (bind_congr fun m => bind_congr fun _ => ?_)
  rw [via_pair (source_bare g), c.draw_eq]
  simp only [bind_assoc, pure_bind]
  exact bind_congr fun x => (Soft.need_comm ..).symm
theorem half_absorbed {σ : Type} (T : Tape σ E) (C : Carry E) (gz gk : ℕ) :
    T.half B n C gz gk = C.absorbed.forM T.absorb >>= fun _ => T.half B n { C with absorbed := [] } gz gk := by
  simp only [Tape.half, Tape.middle, show List.forM ([] : List (List Word)) T.absorb = pure () from rfl, bind_assoc, pure_bind]
  rfl

end Refine.Flat203
