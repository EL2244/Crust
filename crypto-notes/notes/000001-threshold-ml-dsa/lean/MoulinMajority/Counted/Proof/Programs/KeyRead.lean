import MoulinMajority.Counted.Proof.Programs.KeyTries
import MoulinMajority.Counted.Proof.Programs.Plan
open Cost Moulin.Proof.Chain
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1200
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Programs.Key
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof Moulin.Proof.Chain Cost.Val Common MoulinMajority.Counted.Programs.Box
open Cost.Data (code)
variable {E : Library} {δ : ENNReal} {v t : Val} {c c' : Code} {a b j m m' n B f : ℕ} {set : Cover} {y : Bytes}

def cells (n : ℕ) : Cost.Rep Cover := fun f w => w.size ≤ n ∧ (∀ y, w.get (code y).path = (f y).elim (num 0) code) ∧
  ∀ y : Val, ∃ n, w.get y.path = num n ∧ n.size ≤ 2049
theorem cells_le (h : cells n set t) (e : n ≤ m) : cells m set t := ⟨h.1.trans e, h.2⟩
theorem written_succ (h : written j set t) : written (j + 1) set t := cells_le h (by omega)
theorem written_zero : written 0 (fun _ => none) (num 0) := ⟨le_rfl, fun _ => get_zero _, fun _ => ⟨0, get_zero _, by decide⟩⟩
theorem code_out {k : ℕ} (o : Fin k → Fin 256) : ∃ n, code o = num n ∧ n ≠ 0 :=
  ⟨Cost.pack (List.ofFn o), rfl, fun e => by have := size_pack (List.ofFn o); rw [e] at this; simp at this⟩
theorem cells_put {o : Out} {u u' : Val} (h : cells n set t) (hy : sized 6658 y u) (ho : out256' o u') :
    cells (n + 28682) (Function.update set y (some o)) (t.put u.path u') := by
  obtain ⟨rfl, hy⟩ := hy
  refine ⟨?_, fun z => ?_, fun z => ?_⟩
  · have := size_put u' (code y).path t; have := length_path (code y); have := h.1; have := ho.2; omega
  · rw [get_put, Function.update_apply, h.2.1]
    by_cases e : z = y
    · rw [if_pos e, if_pos (congrArg code e)]; exact ho.1
    · rw [if_neg e, if_neg fun e' => e (Inj.out e')]
  · rw [get_put]; split_ifs
    · obtain ⟨k, e, -⟩ := code_out o
      have l := ho.2; rw [ho.1, e] at l ⊢; exact ⟨_, rfl, Nat.le_of_succ_le_succ l⟩
    · exact h.2.2 z
theorem put_cells : Made 100 fun c => ∀ E j (x : Cover × (Fin 16 → Bytes) × (Fin 16 → Out)) w,
    Cost.both (written j) (Cost.both (table (sized 6658)) (table out256')) x w → Ev E w (x.1.put x.2.1 x.2.2) (written (j + 1)) c (2 ^ 18) := by
  refine ⟨upTo 16 .fst (ap .put .snd (.pair (ap .get (.comp .fst (.comp .snd (.comp .fst .fst))) (.comp .snd .fst))
    (ap .get (.comp .snd (.comp .snd (.comp .fst .fst))) (.comp .snd .fst)))), fun E j x w h => ?_, by decide +kernel⟩
  refine (Ev.upTo (m := 14000) (fun i s => cells (2 ^ 19 * j + 1 + i * 28682)
    (((List.finRange 16).take i).foldl (fun T k => Function.update T (x.2.1 k) (some (x.2.2 k))) x.1) s) (ev_fst' h.1)
    (fun _ => id) (fun i e s p => ?_) fun s p => cells_le (n := 2 ^ 19 * j + 1 + 16 * 28682) (m := 2 ^ 19 * (j + 1) + 1) p (by omega)).le (by decide +kernel)
  have l : i.size ≤ 5 := Nat.size_le.2 (by omega)
  have hy := h.2.1 ⟨i, e⟩
  refine ⟨s.put (w.snd.fst.get (num i).path).path (w.snd.snd.get (num i).path), _, rfl, ?_, ?_⟩
  · rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using e), List.getElem_finRange, Option.toList_some, List.foldl_append,
      Nat.succ_mul, ← Nat.add_assoc]
    exact cells_put p hy (h.2.2 ⟨i, e⟩)
  · have : (w.snd.fst.get (num i).path).size ≤ 6658 := hy.2
    simp only [Val.fst, Val.snd, Val.size] at *; omega
instance (priority := 1100) evPointsShort {A mu wt k ρ} [h : Ev E v (A, mu, wt, k) ρ c m]
    [s : Cost.Sub ρ (Cost.both mat (Cost.both (sized 520) (Cost.both (pad 14) shifts)))] :
    Ev E v (pointsAt A mu wt k) (table (sized 6658)) (.comp pointsAt_made.code c) (m + 2 ^ 34 + 1) := by
  obtain ⟨_, _, -, p, -⟩ := h.out
  have l := (sized_pack.1 (s.out _ _ p).2.1).2
  refine (evPointsAt (h := h)).as fun _ g i => sized_pack.2 ⟨(g i).1, ?_⟩
  simp only [pointsAt, w1Encode_form, bitPack, List.length_append, List.length_ofFn] at *; omega

def readCode : Code := .comp (.ite .snd .snd (.comp .ask (.comp .snd .fst))) (.pair .id (.op .get))
instance : Sized readCode 12 := ⟨by decide⟩
theorem read_cell (h : written j set t) (hy : (code y).size ≤ B) :
    Cost.Ex E δ (hashPort B f) (pair t (code y)) (Chain.read set y) out256' readCode (3 * (code y).size + f + 12) := ⟨by
  have e := h.2.1 y
  change Sim _ _ _ _ (Prog.bind (Prog.bind (if t.get (code y).path = num 0 then _ else _) _) _)
  unfold Chain.read
  cases g : set y with
  | none =>
    rw [g] at e; rw [if_pos (show t.get (code y).path = num 0 from e)]
    exact .ask ⟨rfl, hy⟩ fun r w hr => .ret ⟨hr, by simp only [hashPort, Val.fst, Val.snd]; omega⟩
  | some o =>
    rw [g] at e; change _ = code o at e
    obtain ⟨k, e', z⟩ := code_out o
    rw [if_neg fun e'' => z (Val.num.inj (e'.symm.trans (e.symm.trans e'')))]
    exact .ret ⟨⟨e, (congrArg Val.size e).trans_le (Small.out (α := Out) o)⟩, by simp only [Val.snd]; omega⟩⟩
instance viaRead [h : Ev E v set (written j) c m] : Via E δ (hashPort B f) v (Chain.read set) (hashPort B (3 * B + f + 19)) c readCode m :=
  via_hash (n := 3 * B + f + 12) h le_rfl fun t p y hy => (read_cell p hy).mono (fun _ _ => id) (by omega)
instance exRead [h : Ev E v set (written j) c m] [h' : Ev E v y (sized b) c' m'] [l : Le' b B] :
    Cost.Ex E δ (hashPort B f) v (Chain.read set y) out256' (.comp readCode (.pair c c')) (m + m' + 1 + (3 * b + f + 12) + 1) :=
  Ex.from (h.two h') fun _ ⟨_, _, e, p, p'⟩ => e ▸ p'.1 ▸
    (read_cell (y := y) p (p'.1 ▸ p'.2.trans l.out)).mono (fun _ _ => id) (by have : (code y).size ≤ b := p'.1 ▸ p'.2; omega)
end MoulinMajority.Counted.Programs.Key
