import MoulinHelped.Counted.Proof.Programs.AlgRoot
import MoulinHelped.Counted.Proof.Programs.ByteLeanCut
import MoulinHelped.Counted.Proof.Programs.SeatCode
import MoulinHelped.Counted.Proof.Programs.WirePay
open Cost MoulinMajority
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Programs.Wire
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
variable {E : Library} {v w : Val} {c c' d : Code} {a j m m' n N : ℕ}

theorem evPackOne {b : Bool} {x y : Vals} (hb : Ev E v b (sized a) c' m') (hn : Ev E v n (upto N) d j) (hN : N ≤ 16384)
    (h : ∀ i : Held (upto N), i.a < n → Ev E (pair v i.w) (y i.a) twin c m) (e : ∀ i < n, if b then (x i).2 = (y i).2 else (x i).1 = (y i).1) :
    Ev E v (pack [(b, n)] x) (sized 720898) (.comp Byte.packBy_made.code (.pair (.pair (.pair c' d) (.num 0))
      (fill d (.comp (.pair .fst .snd) c)))) (m' + 2 * j + N * (m + 128) + 2 ^ 30 + 2 ^ 27 + 2 ^ 15) := by
  have le := hn.most
  have F : Ev E v [(b, n)] (hefty 1) (.pair (.pair c' d) (.num 0)) (m' + j + 3) :=
    (((hb.two hn).two evEnd).as (by
      rintro _ ⟨_, _, rfl, ⟨_, _, rfl, p, q⟩, rfl⟩
      refine ⟨⟨many.cons (k := 5) ⟨⟨p.1, p.1 ▸ Small.out b⟩, q.1, q.2.trans (hN.trans (by decide))⟩ (many_nil.2 rfl), by simp, ?_⟩, ?_⟩
      · simpa using le.trans (hN.trans (by decide))
      · have := Byte.lots_spec n; rw [Byte.heft_one]; dsimp only; omega)).le (by omega)
  have Y : Ev E v (fun i => if i < n then y i else 0) vals _ _ := ev_vals hn (hN.trans (by decide)) (fun i l => by rw [if_pos l]; exact h i l)
    fun i l => if_neg (by omega)
  have P : pack [(b, n)] x = pack [(b, n)] fun i => if i < n then y i else 0 := by
    simp only [pack]; congr 2
    refine sum_congr rfl fun i l => ?_
    have := e i (mem_range.1 l); rw [if_pos (mem_range.1 l)]
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at this ⊢ <;> rw [this]
  rw [P]
  exact ((F.two Y).comp (m' := 2 ^ 30 + 2 ^ 27 + 2 ^ 14) (r' := sized 720898) fun _ ⟨u, w, p, g, g'⟩ =>
    p ▸ (Byte.packBy_made.spec E _ _ u w g.1 g'.1.1).mono (fun _ => sized_le (by have := g.2; omega)) (by have := g.2; omega)).le (by omega)
def maskBytes (x : Vals) : Bytes := pack [(false, 2816)] (ofP fun n => slot (fun k => (x k).1) (n / 256) (n % 256))
theorem mask_length (x : Vals) : (maskBytes x).length = 15488 := by rw [maskBytes, Byte.pack_length]; rfl
def masking : _root_.Cost.Rep Vals := fun x w => sized (2 ^ 17) (maskBytes x) w
theorem mask_made : Made (2 ^ 12) fun g => ∀ E (x : Vals) w, lower 2816 fp (fun k => (x k).1) w → Ev E w x masking g (2 ^ 35) := by
  apply Exists.intro; refine ⟨fun E x w h => ?_, ?_⟩
  · have A := evPackOne (E := E) (v := w) (b := false) (N := 2816) (x := ofP fun n => slot (fun k => (x k).1) (n / 256) (n % 256))
      (y := ofP fun n => slot (fun k => (x k).1) (n / 256) (n % 256)) (a := 2) ⟨num 0, 1, (rfl : run E (.num 0) _ = _), ⟨rfl, by decide⟩, le_rfl⟩
      (ev_upto (by decide)) (by decide) (fun i l => by
        have I : Ev E (pair w i.w) i.a (sized 13) .snd 1 := ev_snd (sized_le (by decide +kernel) (upto_sized i.ok))
        have X : Ev E (pair w i.w) (fun k => (x k).1) (lower 2816 fp) .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
        have B : Ev E (pair w i.w) (i.a / 256) (sized 20) _ _ := Ev.within Ev.wantCode (by decide)
        have K : Ev E (pair w i.w) (i.a % 256) (sized 20) _ _ := Ev.within Ev.wantCode (by decide)
        exact ev_pair ((ev_pair X (ev_pair B K)).comp fun u p => slotAt_made.spec E 2816 ⟨_, u, p⟩ (by dsimp only; omega)) Ev.blank)
      fun _ _ => rfl
    exact (A.as (e' := x) (r' := masking) fun _ p => sized_pack.2 ⟨(sized_pack.1 p).1, by rw [mask_length]; decide⟩).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem evNoMask : Ev E v (0 : Vals) masking (.comp mask_made.code (.num 0)) (1 + 2 ^ 35 + 1) :=
  (⟨_, _, rfl, rfl, le_rfl⟩ : Ev E v () (fun _ u => u = num 0) (.num 0) 1).comp fun _ e =>
    mask_made.spec E 0 _ fun i _ => by rw [e, get_zero]; exact ⟨rfl, by decide⟩
instance (priority := 2000) : Want E v (0 : Vals) masking (.comp mask_made.code (.num 0)) (1 + 2 ^ 35 + 1) := ⟨evNoMask⟩
instance {x : Vals} [h : Ev E v x masking c m] : Ev E v (maskBytes x) (sized (2 ^ 17)) c m := h.as fun _ => id
end MoulinHelped.Counted.Programs.Wire
