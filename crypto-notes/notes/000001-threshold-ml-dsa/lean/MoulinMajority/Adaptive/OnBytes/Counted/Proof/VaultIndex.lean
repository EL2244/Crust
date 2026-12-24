import Moulin.Counted.UfEndWalk
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.VaultStop
/-! # Tables of what a fall shows -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Safe
attribute [local instance] Bad.none
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open scoped ENNReal MoulinMajority.Counted.Programs.Safe
variable {α γ : Type} {E : Library} {v : Val} {c c' : Code} {b k m n p : ℕ} {G : Setup}

/-- A list of keys and values as a table by key. -/
theorem evIndex [Data α] [i : Inj α] [BEq α] [LawfulBEq α] {l : List (α × γ)} {r : α → Cost.Rep γ}
    (h : Ev E v l (many (fun y w => sized b y.1 w.fst ∧ r y.1 y.2 w.snd) n) c m) :
    Ev E v l (fun l w => ∀ x, maybe (r x) (l.lookup x) (w.get (code x).path)) (walk (walk c (.num 0) (.pair .snd (.comp .snd .fst))) (.num 0)
      (ap .put (.comp .snd .fst) (.pair (.comp .fst .snd) (.pair (.num 1) (.comp .snd .snd))))) (m + n * (2 * b + 2 * n.size + 66) + 40) :=
  (Ev.walk (l := l.reverse) (x := ()) (s₀ := fun _ w => w = num 0) (m'' := 2 * b + 15)
    (fun d t => ∀ x, maybe (r x) (d.reverse.lookup x) (t.get (code x).path)) inferInstance evEnd (fun _ e x => by rw [e, get_zero]; rfl)
    (fun d y _ _ u t p q => ⟨t.put u.fst.path (pair (num 1) u.snd), _, rfl, fun x => by
      rw [p.1.1, get_put, List.reverse_append, List.reverse_singleton, List.singleton_append, List.lookup_cons]
      by_cases e : x = y.1
      · subst e; simpa using ⟨rfl, p.2⟩
      · rw [if_neg fun g => e (i.out g), beq_false_of_ne e]; exact q x,
      by have := p.1.2; change 3 + (3 + (Nat.size 1 + 1 + 3 + 1) + 1) + 1 + 2 * u.fst.size + 1 ≤ _; rw [Nat.size_one]; omega⟩)
    fun _ p => by simpa using p).le (by ring_nf; omega)
/-- The lists that f gives on the cells, joined. The number g bounds the length and pays p steps for each unit. -/
theorem evGather {l : List α} {f : α → List γ} {r : Cost.Rep α} {s : Cost.Rep γ} (g : α → ℕ) (h : Ev E v l (many r k) c m)
    (h' : ∀ z : Cost.Held r, z.a ∈ l → Ev E (pair v z.w) (f z.a) (many s (g z.a)) c' (g z.a * p)) (one : ∀ a ∈ l, 1 ≤ g a) (e : (l.map g).sum < 2 ^ 320) :
    Ev E v (l.flatMap f) (many s (l.map g).sum) (walk (walk c (.num 0) (walk (atCell c') (.comp .snd .fst) (.pair .snd (.comp .snd .fst))))
      (.num 0) (.pair .snd (.comp .snd .fst))) (m + (l.map g).sum * (p + 1100) + 40) := by
  have len : l.length ≤ (l.map g).sum := by simpa using List.card_nsmul_le_sum (l.map g) 1 (by simpa using one)
  have K : Ev E v (l.flatMap f).reverse (many s (l.map g).sum) _ _ := (h.fewer le_rfl).walkBy (fun a => g a * (p + 400))
    (fun d q t => q = 0 ∧ many s (d.map g).sum (d.flatMap f).reverse t) (Cost.evNil (r := s) (k := 0)) (fun _ u => ⟨rfl, u⟩)
    (fun d y t e' u w q hu ⟨hq, hw⟩ => by
      have hy : y ∈ l := by simp [e']
      obtain ⟨w', j, h1, h2, h3⟩ := ((h' ⟨y, u, hu⟩ hy).atCell.revAppend (Ev.soFar hw)).out
      have := Nat.mul_le_mul_left (g y) (Nat.size_le.2 ((List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hy)).trans_lt e))
      have := one y hy
      exact ⟨w', j, 0, h1, ⟨rfl, by simpa [Nat.add_comm] using h2⟩, by dsimp only at h3; ring_nf at *; omega⟩) fun _ _ u => u.2
  have R := (inferInstance : Ev E v (l.flatMap f).reverse.reverse _ _ _)
  rw [List.reverse_reverse] at R
  have := Nat.mul_le_mul_left (l.map g).sum (Nat.size_le.2 e)
  have := Nat.mul_le_mul len (Nat.add_le_add_right (Nat.size_le.2 (len.trans_lt e)) 23)
  exact R.le (by rw [List.sum_map_mul_right]; ring_nf at *; omega)
theorem rank_made : Made 200 fun c => ∀ (G : Setup) (γ : Type) [Zero γ] E (r : Cost.Rep γ) (j : Party G) f e u w a b z, byRank r j f u w → seat j a →
    cnt e b → r 0 z → Ev E (pair (pair (pair (pair u w) a) b) z) (f e) r c (2 ^ 12) := by
  apply Exists.intro; refine ⟨fun G γ _ E r j f e u w a b z ⟨o, d, hu, hw, hf⟩ ha hb hz => ?_, ?_⟩
  · have : Has (table (maybe (Cost.both seat cnt))) o u := ⟨hu⟩
    have : Has (table (maybe r)) d w := ⟨hw⟩
    have : Has seat j a := ⟨ha⟩
    have : Has cnt e b := ⟨hb⟩
    rw [hf]
    exact (Ev.caseOption (r := r) (·.getD 0) Ev.want (ev_snd hz) fun y => ev_snd y.ok).le (by norm_num)
  · exact Sized.out.trans (by decide +kernel)
/-- What the steps hold of the places that fall, by place. -/
def shelved (B : ℕ) : Cost.Rep (List (Party G × OnBytes.Held G)) := fun P w => ∀ j, maybe (heldAt B true j) (P.lookup j) (w.get (code j).path)
theorem evShelved {B} {P : List (Party G × OnBytes.Held G)} {j : Party G} {m'} (h : Ev E v P (shelved B) c m) (h' : Ev E v j seat c' m') :
    Ev E v (P.lookup j) (maybe (heldAt B true j)) (ap .get c c') (m + m' + 1 + 514 + 1) :=
  h.op .get h' fun _ _ p q => ⟨q.1 ▸ p j, Nat.mul_le_mul_left 2 q.2⟩
def row (I : SessionId G) (P : List (Party G × OnBytes.Held G)) (i j : Party G) : Option (PairStreams × PairStreams) :=
  (P.lookup i).map fun y => (y.rows.lookup I).getD 0 j
theorem row_made : Made 200 fun c => ∀ (G : Setup) E B (I : SessionId G) P i j t u a b, shelved B P t → rid I u → seat i a → seat j b → j ∈ seats I.1 →
    Ev E (pair (pair (pair t u) a) b) (row I P i j) (maybe arcs) c (2 ^ 31 + 2 ^ 11) := by
  apply Exists.intro; refine ⟨fun G E B I P i j t u a b ht hu ha hb hj => ?_, ?_⟩
  · have : Has (shelved B) P t := ⟨ht⟩
    have : Has rid I u := ⟨hu⟩
    have : Has seat i a := ⟨ha⟩
    have : Has seat j b := ⟨hb⟩
    have zero : arc 0 (num 0) := ⟨fun _ _ => by rw [get_zero, get_zero]; exact ⟨⟨rfl, by decide⟩, rfl, by decide⟩, by decide⟩
    apply Ev.le
    · apply Ev.caseOption (Option.map fun y : OnBytes.Held G => (y.rows.lookup I).getD 0 j) (evShelved (B := B) Ev.want Ev.want) evNone
      intro y
      apply Ev.caseOption (r := atSeats I.1 arcs) (fun o => some (o.getD 0 j))
        (Ev.op .get (k := 2 ^ 31) ((ev_snd y.ok).place (r' := fun _ w => rowsAt y.a.rows w) (y := ()) 0 fun _ p => (p.2 rfl).1) (Ev.want (e := I) (r := rid))
          fun _ _ p q => ⟨q.2.1.1 ▸ p I q.1, Nat.mul_le_mul_left 2 q.2.1.2⟩)
        ⟨pair (num 1) (num 0), _, (rfl : run E (.pair (.num 1) (.num 0)) _ = _), ⟨rfl, ⟨zero, zero⟩, by decide⟩, le_rfl⟩
      exact fun x => (evAt (b := 257) (ev_snd x.ok) Ev.want hj).tag 1 fun _ p => ⟨rfl, p⟩
    · norm_num
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Safe
