-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.ByteFieldRoute`.
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.ByteFieldMake
namespace MoulinMajority.Adaptive.OnBytes.Code
namespace Byte
end Byte
export MoulinMajority.Adaptive.Code (signerCount sizes slots_le sort_eq_of)
export MoulinMajority.Adaptive.Code.Seats (Grants)
export MoulinMajority.Counted.Programs (call1 call2 exact form form_of long many_imp padded)
namespace Form
export MoulinMajority.Counted.Programs.Form (Ok)
end Form
end MoulinMajority.Adaptive.OnBytes.Code
open Cost MoulinMajority.Check MoulinMajority.Packed MoulinMajority.Adaptive.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace MoulinMajority.Adaptive.OnBytes.Code.Byte
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
variable {G : Setup} {k : Adaptive.Code.Kit G} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n x y N N' β π : ℕ} {t : Task G}
variable {f : Field G} {j : Party G}

abbrev tagOf (f : Field G) : ℕ := (fieldParts f).1
abbrev byOf (f : Field G) : List (Party G) := (fieldParts f).2.1
abbrev toOf (f : Field G) : List (Party G) := (fieldParts f).2.2.1
abbrev formOf (f : Field G) : Form := (fieldParts f).2.2.2.1
abbrev moreOf (f : Field G) : Form := (fieldParts f).2.2.2.2.1
abbrev countOf (f : Field G) : ℕ := (fieldParts f).2.2.2.2.2.2.1
abbrev sideOf (f : Field G) : Bool := (fieldParts f).2.2.2.2.2.2.2
theorem Ev.seats [Fair G] {s : List (Party G)} (h : Ev E v s seatList c m) : Ev E v s (many seat 256) c m := h.as fun _ => seatList_many
theorem Ev.listed {s : List (Party G)} (h : Ev E v s (many seat a) c m) (e : a ≤ 256) : Ev E v s seatList c m := h.as fun _ u => many_seatList u e
theorem Ev.formed {g : Form} (h : Ev E v g (many (_root_.Cost.both (sized 2) (upto long)) a) c m) (ok : Form.Ok g) : Ev E v g form c m :=
  h.as fun _ u => ⟨u.le ok.1, ok⟩
theorem Ev.given {α : Type} {p : Prop} [Decidable p] {s t : α} {r : _root_.Cost.Rep α} (h : Ev E v p (sized a) c m) (h' : p → Ev E v s r c' m')
    (h'' : Ev E v t r c'' m'') : Ev E v (if p then s else t) r (.ite c c' c'') (m + max m' m'' + 1) :=
  h.branch (fun _ => test_zero) (fun e => by rw [if_pos e]; exact h' e) fun e => by rw [if_neg e]; exact h''

theorem senders_eq (t : Task G) (f : Field G) : f.senders t = if tagOf f = 0 then seats t else
    if tagOf f = 2 ∨ tagOf f = 4 then t.dealers else if tagOf f = 6 ∨ tagOf f = 11 then t.partyList else byOf f := by
  cases f <;> simp [Field.senders, fieldParts, tagOf, byOf, toOf, formOf, moreOf, countOf, sideOf, seats]
theorem senders_made (G : Setup) : Grants G (2 ^ 13) (_root_.Cost.both task field) (fun x : Task G × Field G => x.2.senders x.1) (many seat 256) (2 ^ 17) 3 :=
  ⟨_, fun k E β π _ z => by
    have := Ev.seats (inferInstance : Ev E z.w (byOf z.a.2) _ _ _)
    simp only [senders_eq]
    exact Ev.want.le (by simp only [wd_eq, sizes, show Nat.size 12 = 4 ∧ Nat.size 11 = 4 ∧ Nat.size 6 = 3 by decide]; omega), Sized.out.trans (by decide +kernel)⟩

def entryOn (D : List (Party G)) (j : Party G) (f : Field G) : Form :=
  if tagOf f = 4 then formOf f else if tagOf f = 5 then (if j ∈ D then formOf f ++ moreOf f else formOf f) else []
def listers (t : Task G) : List (Party G) := if t.slots = 0 then t.dealers else holders t true
theorem listers_eq (t : Task G) : listers t = if t.slots = 0 then t.dealers else t.partyList.take (signerCount t) := by
  rcases t with _ | ⟨S, _, _, _ | _, w⟩ | _ <;> try rfl
  exact sort_eq_of (sortedLT_sort _).pairwise.take fun _ => List.mem_toFinset
theorem listers_made (G : Setup) : Grants G (2 ^ 12) task (listers (G := G)) (many seat 128) (2 ^ 16 + 2 ^ 10) 3 :=
  ⟨_, fun k E β π _ z => by
    have := (inferInstance : Ev E z.w z.a.partyList _ _ _).firsts (i := signerCount z.a) Ev.wantCode (by decide) (by have := slots_le z.ok.2.1; omega)
    rw [listers_eq]; exact Ev.want.le (by (try simp only [wd_eq, Nat.reduceMul, Nat.reduceAdd, sizes]); omega), Sized.out.trans (by decide +kernel)⟩
instance [Adaptive.Code.Lends E G k β π] [h : Ev E v t task c m] :
    Ev E v (listers t) (many seat 128) (.comp (listers_made G).code c) (m + (2 ^ 16 + 2 ^ 10 + 3 * π) + 1) := (listers_made G).ev h
theorem entry_eq (t : Task G) (j : Party G) (f : Field G) : f.entry t j = entryOn (listers t) j f := by
  unfold Field.entry; rw [show (if t.slots = 0 then t.dealers else holders t true) = listers t from rfl]
  cases f <;> simp [entryOn, fieldParts, tagOf, byOf, toOf, formOf, moreOf, countOf, sideOf]; split_ifs <;> simp
theorem entryOn_made : Made 600 fun g => ∀ (G : Setup) [Fair G] E (z : Held (_root_.Cost.both (many (seat (G := G)) 128) (_root_.Cost.both seat field))),
    Ev E z.w (entryOn z.a.1 z.a.2.1 z.a.2.2) form g (2 ^ 17) := ⟨_, fun G _ E z => by
  have := Ev.formed (inferInstance : Ev E z.w (formOf z.a.2.2 ++ moreOf z.a.2.2) _ _ _) z.ok.2.2.2.1
  unfold entryOn
  exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance [Fair G] {D : List (Party G)} [h : Ev E v D (many seat 128) c m] [h' : Ev E v j (sized a) c' m'] [h'' : Ev E v f field c'' m''] :
    Ev E v (entryOn D j f) form (.comp entryOn_made.code (.pair c (.pair c' c''))) (m + (m' + m'' + 1) + 1 + 2 ^ 17 + 1) :=
  have := h'.party
  call2 (f := fun D (y : _ × _) => entryOn D y.1 y.2) (entryOn_made.spec G E) h (inferInstance : Ev E v (j, f) (_root_.Cost.both seat field) _ _)
theorem entry_made (G : Setup) : Grants G (2 ^ 13) (_root_.Cost.both task (_root_.Cost.both seat field))
    (fun x : Task G × Party G × Field G => x.2.2.entry x.1 x.2.1) form (2 ^ 18) 3 :=
  ⟨_, fun k E β π _ z => by simp only [entry_eq]; exact Ev.want.le (by omega), Sized.out.trans (by decide +kernel)⟩

theorem ev_padded {g : Form} (h : Ev E v g form c m) (n : ℕ) (e : n ≤ 2048 := by decide) :
    Ev E v (g, n) padded (.pair c (.num n)) (m + 14) :=
  ((h.two (⟨_, _, rfl, ⟨rfl, e⟩, Nat.succ_le_succ (Nat.size_le.2 (by omega))⟩ : Ev E v n (upto 2048) (.num n) 13)).as
    fun _ ⟨_, _, e, p, p'⟩ => e ▸ ⟨p, p'⟩).le (by omega)
theorem piece_eq (t : Task G) (f : Field G) : f.piece t = if tagOf f = 1 then ([], 1568) else if tagOf f = 2 then (dealForm t (sideOf f), 0)
    else if tagOf f = 5 then ([], 32) else if tagOf f = 6 then ((formOf f).map fun x => (x.1, ceilDiv x.2 (t.f + 1)), 32) else ([], 0) := by
  cases f <;> simp [Field.piece, fieldParts, tagOf, byOf, toOf, formOf, moreOf, countOf, sideOf, Task.groups]
theorem per_le (x y : ℕ) : ceilDiv x (y + 1) ≤ x := by
  rw [ceilDiv]; rcases Nat.eq_zero_or_pos x with rfl | h
  · simp
  · exact Nat.div_le_of_le_mul (by obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_lt h; simp only [zero_add]; rw [Nat.add_sub_assoc (by omega)]; simp; nlinarith)
theorem grouped_made : Made 200 fun g => ∀ E (z : Held (_root_.Cost.both form (upto 63))),
    Ev E z.w (z.a.1.map fun x => (x.1, ceilDiv x.2 (z.a.2 + 1))) form g (2 ^ 12) := ⟨_, fun E z => by
  have ok := z.ok.1.2
  have S : Ev E z.w z.a.1 (many (_root_.Cost.both (sized 2) (upto long)) 5) _ _ := Ev.want
  have P := fun y : Held (_root_.Cost.both (sized (α := Bool) 2) (upto long)) =>
    Ev.wantCode (E := E) (v := pair z.w y.w) (e := ceilDiv y.a.2 (z.a.2 + 1))
  have A : Ev E z.w (z.a.1.map fun x => (x.1, ceilDiv x.2 (z.a.2 + 1))) (many (_root_.Cost.both (sized 2) (sized _)) 5) _ _ := inferInstance
  refine (A.as fun _ u => form_of u ⟨by simpa using ok.1, le_trans ?_ ok.2⟩).le (by decide +kernel)
  rw [List.map_map]; exact List.sum_le_sum fun x _ => per_le .., Sized.out.trans (by decide +kernel)⟩
theorem piece_made (G : Setup) : Grants G (2 ^ 16) (_root_.Cost.both task field) (fun x : Task G × Field G => x.2.piece x.1) padded (2 ^ 19) 4 :=
  ⟨_, fun k E β π _ z => by
    have N : Ev E z.w ([] : Form) form _ _ := Ev.want
    have := ev_padded N 1568; have := ev_padded N 32; have := ev_padded N 0
    have := ev_padded ((dealForm_made G).ev₂ (inferInstance : Ev E z.w z.a.1 _ _ _) (inferInstance : Ev E z.w (sideOf z.a.2) _ _ _)) 0
    have := ev_padded (call2 (f := fun (g : Form) y => g.map fun x => (x.1, ceilDiv x.2 (y + 1))) (grouped_made.spec E)
      (inferInstance : Ev E z.w (formOf z.a.2) _ _ _) (inferInstance : Ev E z.w z.a.1.f _ _ _)) 32
    simp only [piece_eq]
    exact Ev.want.le (by simp only [wd_eq, sizes, show Nat.size 12 = 4 ∧ Nat.size 6 = 3 ∧ Nat.size 5 = 3 by decide]; omega),
    Sized.out.trans (by decide +kernel)⟩

def commonOn (D S : List (Party G)) (f : Field G) : List (Form × ℕ) :=
  if tagOf f = 0 then S.map fun _ => ([], 64) else if tagOf f = 3 then [(formOf f, 0)] else if tagOf f = 9 then [([], countOf f)]
  else if tagOf f = 10 then [([(true, countOf f)], 0)] else if tagOf f = 12 then [([(false, countOf f)], 0)] else if tagOf f = 4 ∨ tagOf f = 5 then S.map fun j => (entryOn D j f, 0) else []
theorem common_eq (t : Task G) (f : Field G) : f.common t = commonOn (listers t) (f.senders t) f := by
  cases f <;> simp [Field.common, commonOn, fieldParts, tagOf, byOf, toOf, formOf, moreOf, countOf, sideOf, entry_eq, Field.senders]
theorem commonOn_made : Made 1400 fun g => ∀ (G : Setup) [Fair G] E (z : Held (_root_.Cost.both (many (seat (G := G)) 128) (_root_.Cost.both (many seat 256) field))),
    Ev E z.w (commonOn z.a.1 z.a.2.1 z.a.2.2) (many padded 256) g (2 ^ 26) := ⟨_, fun G _ E z => by
  have N (v) : Ev E v ([] : Form) form _ _ := Ev.want
  have S : Ev E z.w z.a.2.1 (many seat 256) _ _ := inferInstance
  have P := fun y : Held (seat (G := G)) => ev_padded (N (pair z.w y.w)) 64
  have A : Ev E z.w (z.a.2.1.map fun _ => (([] : Form), 64)) (many padded 256) _ _ := Ev.want
  have Q := fun y : Held (seat (G := G)) => ev_padded (inferInstance : Ev E (pair z.w y.w) (entryOn z.a.1 y.a z.a.2.2) _ _ _) 0
  have B : Ev E z.w (z.a.2.1.map fun j => (entryOn z.a.1 j z.a.2.2, 0)) (many padded 256) _ _ := Ev.want
  have := ev_padded (inferInstance : Ev E z.w (formOf z.a.2.2) _ _ _) 0
  have := ev_padded (Writes.form (f := [(true, countOf z.a.2.2)]) (inferInstance : Writes E z.w _ _ _ _ _) (by decide) (by decide)) 0
  have := ev_padded (Writes.form (f := [(false, countOf z.a.2.2)]) (inferInstance : Writes E z.w _ _ _ _ _) (by decide) (by decide)) 0
  have W : tagOf z.a.2.2 = 9 → Ev E z.w [(([] : Form), countOf z.a.2.2)] (many padded 256) _ _ := fun e =>
    (inferInstance : Ev E z.w [(([] : Form), countOf z.a.2.2)] (many (_root_.Cost.both form (upto long)) 1) _ _).as fun _ u =>
      (many_imp u fun x hx _ p => ⟨p.1, p.2.1, by
        obtain rfl := List.mem_singleton.1 hx
        have := z.ok.2.2.2.2; revert this e; cases z.a.2.2 <;> simp [fieldParts, tagOf, byOf, toOf, formOf, moreOf, countOf, sideOf]; omega⟩).le (by simp)
  have R : Ev E z.w (if tagOf z.a.2.2 = 10 then [([(true, countOf z.a.2.2)], 0)] else if tagOf z.a.2.2 = 12 then [([(false, countOf z.a.2.2)], 0)]
      else if tagOf z.a.2.2 = 4 ∨ tagOf z.a.2.2 = 5 then
      z.a.2.1.map fun j => (entryOn z.a.1 j z.a.2.2, 0) else []) (many padded 256) _ _ := Ev.want
  have := Ev.given (inferInstance : Ev E z.w (tagOf z.a.2.2 = 9) _ _ _) W R
  unfold commonOn
  exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem common_made (G : Setup) : Grants G (2 ^ 14) (_root_.Cost.both task field) (fun x : Task G × Field G => x.2.common x.1) (many padded 256) (2 ^ 27) 6 :=
  ⟨_, fun k E β π _ z => by
    have := (senders_made G).spec k E β π z
    simp only [common_eq]
    exact (call1 (f := fun y : _ × _ × _ => commonOn y.1 y.2.1 y.2.2) (commonOn_made.spec G E)
      (inferInstance : Ev E z.w (listers z.a.1, z.a.2.senders z.a.1, z.a.2) _ _ _)).le (by omega), Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Adaptive.OnBytes.Code.Byte
