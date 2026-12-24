import MoulinMajority.Counted.Proof.Coordinator.FormBase
import MoulinMajority.Counted.Proof.Coordinator.FormHeft
import MoulinMajority.Counted.Proof.Coordinator.FormWhole
import MoulinMajority.Counted.Proof.Programs.SeatPack
open Cost MoulinMajority.ByteBlame MoulinMajority.Check MoulinMajority.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Cheaters.Form
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Moulin.Engine (nth)
open MoulinMajority.ByteBlame (Parts sentForm)
variable {G : Setup} {k : Kit G} {E : Library} {X Y : Type} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s β π : ℕ}
  {l : Link G} {t : Task G} {i j : Party G} {f : Field G}
open MoulinMajority.Counted.Programs.Wire (wl)
open MoulinMajority.Counted.Programs.Byte (tagOf formOf byOf countOf ev_padded vector)

theorem octets_eq (p : ByteBlame.Parts G) : p.octets = (p.find? fun x => decide (tagOf x.1 = 8)).elim [] (·.2) := by
  unfold Parts.octets; congr 2; funext x; cases x.1 <;> simp [tagOf, fieldParts]
theorem octets_made : Made (2 ^ 10) fun c => ∀ (G : Setup) E (p : ByteBlame.Parts G) w, parted p w →
    Ev E w p.octets (many (Cost.sized 1538) 129) c (2 ^ 10) := by
  apply Exists.intro; refine ⟨fun G E p w h => ?_, ?_⟩
  · have : Has _ p w := ⟨h.1⟩
    have A : Ev E w p.octets (many piece 129) _ _ := evAs (octets_eq p) Ev.want
    refine A.mono (fun _ u => (many_imp u fun y hy _ g => sized_pack.2 ⟨(sized_pack.1 g).1, ?_⟩).le u.1) (by decide +kernel)
    unfold Parts.octets at hy
    rcases e : p.find? _ with _ | x <;> rw [e] at hy
    · cases hy
    · have q := List.find?_some e
      have := h.2 x (List.mem_of_find?_eq_some e) (.inr (by revert q; cases x.1 <;> simp)) y hy; omega
  · exact Sized.out.trans (by decide +kernel)
def opened (o : Option (Form × Bytes)) : Vals := o.elim 0 fun y => unpack y.1 y.2
theorem values_eq (q : Field G → Option Form) : ∀ p : ByteBlame.Parts G,
    p.values q = opened (p.findSome? fun x => (q x.1).map (·, x.2.headD []))
  | [] => rfl
  | x :: p => by
    have := values_eq q p
    unfold Parts.values opened at this ⊢
    simp only [List.findSome?_cons]; cases q x.1; exacts [this, rfl]
theorem opened_made : Made (2 ^ 12) fun c => ∀ E (z : Cost.Held (maybe (Cost.both form piece))), Ev E z.w (opened z.a) Programs.vals c 243800000000 :=
  ⟨_, fun E z => Ev.le (by unfold opened; exact ev_into) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem told_eq (p : ByteBlame.Parts G) : p.toCoordinator = p.values fun f => if tagOf f = 7 ∨ tagOf f = 6 then some (formOf f) else none := by
  unfold Parts.toCoordinator; congr 1; funext f; cases f <;> simp [tagOf, formOf, fieldParts]
theorem told_made : Made (2 ^ 13) fun c => ∀ (G : Setup) E (p : ByteBlame.Parts G) w, parted p w → Ev E w p.toCoordinator Programs.vals c 244000000000 := by
  apply Exists.intro; refine ⟨fun G E p w h => ?_, ?_⟩
  · have : Has _ p w := ⟨h.1⟩
    rw [told_eq, values_eq]
    apply Ev.le
    · exact call1 (f := opened) (r := maybe (Cost.both form piece)) (opened_made.spec E) ev_into
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
instance {p : ByteBlame.Parts G} [h : Ev E v p parted c m] : Ev E v p.toCoordinator Programs.vals (.comp told_made.code c) (m + 244000000000 + 1) :=
  h.comp (told_made.spec G E p)

def telling (t : Task G) (i : Party G) (d : Bool) (n : ℕ) : ℕ := ceilDiv n (Packed.width t) * tellings t d i
variable (G) in
theorem telling_forms : Forms G (2 ^ 15) (fun _ => Cost.both task (Cost.both seat (Cost.both (Cost.sized 2) (upto 1230728))))
    (fun x : Task G × Party G × Bool × ℕ => telling x.1 x.2.1 x.2.2.1 x.2.2.2) (fun _ _ => upto 1230855) ⟨2 ^ 18, 0, 0, 8, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun k E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    have := told_most (i := x.2.1) h.1.2.1 (x.2.2.1, false, x.2.2.2); rw [told_length] at this
    have A : Ev E w (tellings x.1 x.2.2.1 x.2.1) _ _ _ :=
      Ev.wantCode (e := (holders x.1 x.2.2.1).length - degree x.1 x.2.2.1 - 1 - if x.2.1 ∈ holders x.1 x.2.2.1 then 1 else 0)
    have B : Ev E w (ceilDiv x.2.2.2 (Packed.width x.1)) _ _ _ := Ev.wantCode (e := (x.2.2.2 + Packed.width x.1 - 1) / Packed.width x.1)
    apply Ev.le
    · exact Ev.upto (Ev.wantCode (e := ceilDiv x.2.2.2 (Packed.width x.1) * tellings x.1 x.2.2.1 x.2.1)) (this.trans (by have := h.2.2.2.2; dsimp only; omega))
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem evCons {x : X} {L : List X} {r : Cost.Rep X} (h : Ev E v x r c m) (h' : Ev E v L (many r n) c' m') :
    Ev E v (x :: L) (many r (n + 1)) (.pair c c') (m + m' + 1) := (h.two h').as fun _ ⟨_, _, e, g, g'⟩ => e ▸ many.cons g g'
def packed (t : Task G) (i : Party G) (n : ℕ) : List (Bool × ℕ) := if n = 2 then
  [(false, telling t i false (Packed.count t false).1), (false, telling t i true (Packed.count t true).1),
    (true, telling t i true (Packed.count t true).2), (false, (t.slots - 1) * coverDealings t)] else [(false, openedIn t n)]
theorem packed_eq (y : Message G) : (packing t i n y).map (·.1) = packed t i n := by
  unfold packing packed; split_ifs with e e' e' <;> simp_all [vectors, gives, told_length, telling]
variable (G) in
theorem packed_forms : Forms G (2 ^ 17 + 2 ^ 16) (fun _ => Cost.both task (Cost.both seat (upto long)))
    (fun x : Task G × Party G × ℕ => packed x.1 x.2.1 x.2.2) (fun _ _ => many vector 4) ⟨2 ^ 20, 0, 0, 2 ^ 5, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun k E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    have : Ev E w ((x.1.slots - 1) * coverDealings x.1) (upto 645574) _ _ := Ev.upto Ev.wantCode (Pk.told_le h.1.2.1)
    have V (d : Bool) {n N c m} (g : Ev E w n (upto N) c m) (e : N ≤ long := by decide) : Ev E w (d, n) vector (.pair (.num d.toNat) c) (2 + m + 1) :=
      ev_pair ⟨_, _, rfl, by cases d <;> exact ⟨rfl, by decide⟩, by cases d <;> decide⟩ (g.as fun _ u => ⟨u.1, u.2.trans e⟩)
    have T (d : Bool) {n c m} (g : Ev E w (d, n) (Cost.both (Cost.sized 2) (upto 1230728)) c m) : Ev E w (telling x.1 x.2.1 d n) _ _ _ :=
      (telling_forms G).call (x := (x.1, x.2.1, d, n)) (ev_pair inferInstance (ev_pair inferInstance g))
    apply Ev.le
    · exact Byte.Ev.given (Ev.wantCode (e := x.2.2 = 2)) (fun _ => evCons (V false (T false (n := (Packed.count x.1 false).1) ev_into))
        (evCons (V false (T true (n := (Packed.count x.1 true).1) ev_into)) (evCons (V true (T true (n := (Packed.count x.1 true).2) ev_into))
          (evCons (V false this) (evNil (k := 0)))))) (evCons (V false (inferInstance : Ev E w (openedIn x.1 x.2.2) _ _ _)) (evNil (k := 3)))
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem evSingle {y : Bool × ℕ} (h : Ev E v y vector c m) : Ev E v [y] form (.pair c (.num 0)) (m + 1 + 1) :=
  Byte.Ev.formed (inferInstance : Ev E v [y] _ _ _) (let ⟨_, u⟩ := Wire.Ev.held h; ⟨by simp, by simpa using u.2.2⟩)
theorem sent_eq : sentForm l j f = if j ∈ f.senders l.task then
    (if tagOf f = 8 then (if l.n = 0 then (List.range l.task.candidates).map fun _ => ([], 192) else if l.n = 1 then
      (l.task.partners j).map fun _ => ([], 192) else (List.range l.task.audits).map fun _ => ([], 64))
    else if tagOf f = 2 then (f.targets l.task j).map fun _ => f.piece l.task
    else if tagOf f = 11 then (packed l.task j (countOf f)).map fun y => ([y], 0)
    else (if tagOf f = 0 then ([], 64) else (if tagOf f = 5 then f.entry l.task j else formOf f, 0)) ::
      (f.targets l.task j).map fun _ => ([], 32)) else [] := by
  unfold sentForm; cases f <;> simp [tagOf, formOf, countOf, fieldParts, Field.entry, Field.targets, ← packed_eq {}, Function.comp_def]
variable (G) in
theorem sent_forms : Forms G (2 ^ 19) (fun β x w => onLink (fun _ _ => Cost.both seat field) β x w ∧ x.2.2 ∈ x.1.fields)
    (fun x : Link G × Party G × Field G => sentForm x.1 x.2.1 x.2.2) (fun _ _ => many padded 129) ⟨2 ^ 26, 0, 0, 2 ^ 6, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun k E β π _ x w h => ?_, ?_⟩
  · have := has_link h.1
    have N (v) : Ev E v ([] : Form) form _ _ := Ev.want
    have T : Ev E w (x.2.2.targets x.1.task x.2.1) _ _ _ := inferInstance
    have := evCopies (inferInstance : Ev E w (List.range x.1.task.candidates) (many _ _) _ _) (ev_padded (N w) 192)
    have := evCopies (inferInstance : Ev E w (List.range x.1.task.audits) (many _ _) _ _) (ev_padded (N w) 64)
    have := evCopies (inferInstance : Ev E w (x.1.task.partners x.2.1) (many _ _) _ _) (ev_padded (N w) 192)
    have := evCopies T (ev_padded (N w) 32)
    have := (inferInstance : Ev E w (x.2.2.piece x.1.task) _ _ _).keep fun u p => evCopies T.inRound (ev_snd p)
    have := ev_padded (N w) 64
    have := ev_padded (Ev.want : Ev E w (if tagOf x.2.2 = 5 then x.2.2.entry x.1.task x.2.1 else formOf x.2.2) form _ _) 0
    have := evMap (g := fun y => (([y], 0) : Form × ℕ)) ((packed_forms G).call (E := E) (v := w) (x := (x.1.task, x.2.1, countOf x.2.2)) Ev.want)
      fun z _ => ev_padded (evSingle (ev_snd z.ok)) 0
    have A : Ev E w (sentForm x.1 x.2.1 x.2.2) (many padded _) _ _ := evAs sent_eq inferInstance
    exact (A.fewer (sent_le (fit_of h.1.1) h.2)).le (paid₀ E (by decide +kernel))
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Cheaters.Form
