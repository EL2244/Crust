import MoulinHelped.Counted.Proof.Coordinator.FormReply
import MoulinHelped.Counted.Proof.Coordinator.JudgeBase
import MoulinHelped.Counted.Proof.Programs.GameTab
open Cost MoulinMajority MoulinHelped.ByteBlame MoulinHelped.Counted.Programs
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Cheaters.Form
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common MoulinHelped.Counted.Programs
open Cost.Data (code)
open MoulinHelped.ByteBlame (Parts sentForm)
variable {G : Setup} {k : Kit G} {E : Library} {X Y : Type} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s β π : ℕ}
  {l : Link G} {t : Task G} {i j : Party G} {f : Field G}
open MoulinHelped.Counted.Programs.Wire (wl)
open MoulinHelped.Counted.Programs.Byte (tagOf formOf vector)

def front (s : List Twin) (n : ℕ) : Vals := fun i => if i < n then s.getD i 0 else 0
theorem twin_code (x : Twin) : twin x (code x) :=
  ⟨⟨rfl, (Small.out x.1).trans (by decide +kernel)⟩, rfl, (Small.out x.2).trans (by decide +kernel)⟩
theorem front_made : Made 400 fun g => ∀ E (s : List Twin), Ev E (code s) (front s long) vals g (2 ^ 31) := by
  apply Exists.intro; refine ⟨fun E s => ?_, ?_⟩
  · have step (i : Cost.Held (upto long)) (_ : i.a < long) (u : Val) (p : u.fst = code (s.drop i.a) ∧ table twin (front s i.a) u.snd) :
        Ev E (pair (pair (code s) i.w) u) (s.drop (i.a + 1), front s (i.a + 1)) (fun x w => w.fst = code x.1 ∧ table twin x.2 w.snd) _ 80 :=
      Ev.le (Ev.branch (p := s.drop i.a ≠ []) (t := ()) (rt := fun _ w => w = u.fst) (c := .comp .fst .snd) (m := 3) ⟨_, _, rfl, rfl, le_rfl⟩
        (by rintro _ rfl; rw [p.1]; cases s.drop i.a <;> simp [code]) (fun e => by
          obtain ⟨x, r, e⟩ := List.exists_cons_of_ne_nil e
          have q : s.getD i.a 0 = x := by rw [List.getD_eq_getElem?_getD, ← List.head?_drop, e]; rfl
          have T := table.put (E := E) (v := pair (pair (code s) i.w) u) (f' := front s (i.a + 1)) (x := i.a) (y := x) (b := 24)
            (c := .comp .snd .snd) (m := 3) ⟨_, _, rfl, p.2, le_rfl⟩ (c' := .comp .snd .fst) (m' := 3)
            ⟨_, _, rfl, sized_le (by decide +kernel) (upto_sized i.ok), le_rfl⟩ (c'' := .comp .fst (.comp .fst .snd)) (m'' := 5)
            ⟨_, _, rfl, by change twin x u.fst.fst; rw [p.1, e]; exact twin_code x, le_rfl⟩ (by simp [front, ← q])
            fun j g => by simp only [front]; split_ifs <;> first | rfl | omega
          exact ((⟨_, 5, rfl, rfl, le_rfl⟩ : Ev E _ () (fun _ w => w = u.fst.snd) (.comp .snd (.comp .fst .snd)) 5).two T).as
            fun _ ⟨_, _, g, g₁, g₂⟩ => g ▸ ⟨by rw [show _ = _ from g₁, p.1, ← List.drop_drop, e]; rfl, g₂⟩)
        (c'' := .snd) (m'' := 1) fun e => ⟨_, _, rfl, by
          have e := not_not.1 e
          have z : s.length ≤ i.a := List.drop_eq_nil_iff.1 e
          refine ⟨by rw [show (pair (pair (code s) i.w) u).snd = u from rfl, p.1, e, List.drop_eq_nil_of_le (by omega)], ?_⟩
          rw [show front s (i.a + 1) = front s i.a from funext fun j => by
            simp only [front]; split_ifs <;> first | rfl | omega | exact List.getD_eq_default _ _ (by omega)]
          exact p.2, le_rfl⟩) (by decide)
    have A := ev_loop (f := fun i => (s.drop i, front s i)) (fun x w => w.fst = code x.1 ∧ table twin x.2 w.snd) (ev_upto long_le)
      (c' := .pair .id (.num 0)) (m' := 3) ⟨_, _, rfl, ⟨rfl, fun j => (get_zero _).symm ▸ by simpa [front] using (Blank.out : twin 0 (num 0))⟩, le_rfl⟩ step
    refine (A.comp (e' := front s long) fun u p => ev_vals (ev_upto long_le) le_rfl (m := 60) (c := ap .get (.comp .snd .fst) .snd)
      (fun i _ => (table.get (c := .comp .snd .fst) (m := 3) ⟨_, _, rfl, p.2, le_rfl⟩ (b := 24)
        (ev_snd (sized_le (by decide +kernel) (upto_sized i.ok)))).le (by decide)) fun i e => if_neg (by omega)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
def sumAt (x : Vals) (f : Field G) : Bytes := if tagOf f = 3 then pack (formOf f) x else []
theorem shortSum_eq (x : Vals) : (summed l x).common = l.fields.flatMap (sumAt x) :=
  List.flatMap_congr fun f _ => by cases f <;> simp [sumAt, tagOf, formOf, fieldParts]
theorem shortSum_bits [Programs.Fair G] (h : Fit l) (x : Vals) : 8 * (summed l x).common.length + 2 ≤ 2 ^ 28 := by
  have := (fields_most h).1
  have : (summed l x).common.length ≤ (l.fields.map commonMost).sum := by
    rw [summed, List.length_flatMap]
    exact List.sum_le_sum fun f _ => by cases f <;> first | exact (Byte.pack_len ..).le | exact Nat.zero_le _
  omega
variable (G) in
theorem shortSum_forms : Forms G (19 * 2 ^ 14) (onLink (G := G) fun _ _ (s : List Twin) w => w = code s) (fun x => summed x.1 (x.2.getD · 0))
    (fun _ _ => view) ⟨2 ^ 42, 0, 0, 2 ^ 10, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun k E β π _ x w h => ?_, ?_⟩
  · have F := fit_of h.1
    have L : Ev E w x.1 (wl β) .fst 1 := ⟨_, _, rfl, h.1.1, le_rfl⟩
    have A : Ev E w (front x.2 long) vals _ _ := (⟨_, 1, rfl, h.2, le_rfl⟩ : Ev E w () (fun _ u => u = code x.2) .snd 1).comp
      fun _ e => e ▸ front_made.spec E x.2
    apply Ev.le
    · apply A.keep; intro u p
      have : Has _ _ u := ⟨p⟩
      have B := evJoin (g := sumAt (x.2.getD · 0)) (b := 2 ^ 28) (2 ^ 31) (inferInstance : Ev E w x.1.fields _ _ _).inRound fun z _ =>
        have ok : Form.Ok (formOf z.a) := z.ok.1.2.2.2.1.2
        evAs (show sumAt _ z.a = if tagOf z.a = 3 then pack (formOf z.a) (front x.2 long) else [] from by
          have := Byte.span_sum (formOf z.a); have := ok.2
          rw [sumAt, Byte.pack_congr _ _ (front x.2 long) (fun i e => by simp [front, show i < long by omega])
            fun i e => by simp [front, show i < long by omega]]) (ev_into (E := E) (v := pair (pair w u) z.w) (r := sized (2 ^ 28)))
      exact (B.two evEnd).as fun _ ⟨_, _, e, q, q'⟩ => e ▸ q' ▸ ⟨sized_pack.2 ⟨by rw [shortSum_eq]; exact (sized_pack.1 q).1, shortSum_bits F _⟩,
        fun _ => (get_zero _).symm ▸ ⟨none, rfl, rfl⟩⟩
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

theorem olds_among (B : Batch l) {s : Finset (Party G)} (e : s ⊆ l.task.parties) : (l.task.among s).partyList = l.task.partyList.filter (· ∈ s) := by
  obtain ⟨S, key, K, g⟩ := B
  rw [g] at e ⊢
  exact sort_eq_of ((sortedLT_sort _).pairwise.filter _) fun j => by simpa [Task.partyList, Task.parties, Task.among] using fun q => e q
def onlyOf (s : Finset (Party G)) (w : Party G → Option Bytes) (j : Party G) : Option Bytes := if j ∈ s then w j else none
def sift (p : Party G → Bool) (y : Finding G) : Finding G := { blamed := y.blamed.filter p, disputes := y.disputes, silent := y.silent.filter p }
theorem taken_among (B : Batch l) {s : Finset (Party G)} (e : s ⊆ l.task.parties) (y : Party G → Option Bytes) (P : Party G → Bytes → Prop) (S) :
    let z := ByteBlame.sortMessages { l with task := l.task.among s } y P S
    z = sift (· ∈ s) (ByteBlame.sortMessages l (onlyOf s y) P S) ∧ z.blamed = (ByteBlame.sortMessages l y P S).blamed.filter (· ∈ s) ∧
      z.silent = (ByteBlame.sortMessages l y P S).silent.filter (· ∈ s) := by
  have q (j d S) : complainedOf { l with task := l.task.among s } j d S = complainedOf l j d S := by
    obtain ⟨_, key, K, g⟩ := B
    simp only [complainedOf, g]; rfl
  simp only [ByteBlame.sortMessages, sift, olds_among B e, q, List.filter_filter, List.filterMap_filter, Finding.mk.injEq, and_true]
  refine ⟨⟨List.filter_congr fun j _ => ?_, List.filterMap_congr fun j _ => ?_, List.filter_congr fun j _ => ?_⟩,
    List.filter_congr fun j _ => ?_, List.filter_congr fun j _ => ?_⟩ <;> by_cases g : j ∈ s <;> simp [onlyOf, g]
def Keeps (K : Finset (Party G)) (inside on : Bool) (j : Party G) : Prop := on = true ∧ (inside = true ↔ j ∈ K)
theorem sift_made : Made (2 ^ 11) fun g => ∀ (G : Setup) [Programs.Fair G] E ρ (K : Finset (Party G)) i o y wk wi wo wy, seatSet K wk → sized 2 i wi →
    sized 2 o wo → found ρ y wy → Ev E (pair (pair wk (pair wi wo)) wy) (sift (Keeps K i o ·) y) (found ρ) g (17 * 2 ^ 23) := by
  apply Exists.intro; refine ⟨fun G _ E ρ K i o y wk wi wo wy hk hi ho hy => ?_, ?_⟩
  · have : Has _ K wk := ⟨hk⟩; have : Has _ i wi := ⟨hi⟩; have : Has _ o wo := ⟨ho⟩
    have Y := ev_snd (E := E) (v := pair wk (pair wi wo)) hy
    have F {L : List (Party G)} {c m} (h : Ev E (pair (pair wk (pair wi wo)) wy) L (seatsOn ρ 128) c m) :
        Ev E (pair (pair wk (pair wi wo)) wy) (L.filter (Keeps K i o ·)) (seatsOn ρ 128) _ _ :=
      have A := h.as (r' := many seat 128) fun _ q => Judge.seats_of q.1
      have B (z : Cost.Held (seat (G := G))) : Ev E (pair (pair (pair wk (pair wi wo)) wy) z.w) (decide (Keeps K i o z.a)) (sized 2) _ _ :=
        (Ev.want (e := o = true ∧ (i = true ∧ z.a ∈ K ∨ ¬ i = true ∧ ¬ z.a ∈ K)) (r := sized 2)).bool (by cases i <;> simp [Keeps])
      (inferInstance : Ev E _ (L.filter fun j => decide (Keeps K i o j)) (many seat 128) _ _).as fun _ q =>
        ⟨Judge.cnts_of q q.1, fun j g => h.fact (fun _ u => u.2) j (List.mem_of_mem_filter g)⟩
    obtain ⟨_, _, _, _, e, p₀, p₁, p₂, p₃, -⟩ := id hy
    exact (evFound (y := sift (Keeps K i o ·) y) (F (Y.place 0 fun _ ⟨_, _, _, _, e, q⟩ => e ▸ q.1)) (Y.place 1 fun _ ⟨_, _, _, _, e, q⟩ => e ▸ q.2.1)
      (F (Y.place 2 fun _ ⟨_, _, _, _, e, q⟩ => e ▸ q.2.2.1)) (p₃.filter _) evNone).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Cheaters.Form
