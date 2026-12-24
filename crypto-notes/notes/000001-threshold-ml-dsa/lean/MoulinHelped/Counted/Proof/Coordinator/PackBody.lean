import MoulinHelped.Counted.Proof.Coordinator.FormParts
import MoulinHelped.Counted.Proof.Programs.WirePack
open Cost MoulinMajority MoulinHelped.ByteBlame MoulinHelped.Counted.Programs MoulinHelped.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Cheaters.Pack
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common MoulinHelped.Counted.Programs
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {k : Kit G} {E : Library} {X Y : Type} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s β π : ℕ} {t : Task G} {i j : Party G}
open MoulinHelped.ByteBlame (Parts)
open MoulinHelped.Counted.Cheaters.Form MoulinHelped.Counted.Programs.Pk
open MoulinHelped.Counted.Programs.Byte (tagOf countOf vector)
open MoulinHelped.Counted.Programs.Wire (toldIn gotIn sieve marks tells sieve_marks)

def packOf (p : ByteBlame.Parts G) : Option (Field G × List Bytes) := p.find? fun x => decide (tagOf x.1 = 11)
def toldOf (t : Task G) (p : ByteBlame.Parts G) : Vals := (packOf p).elim p.toCoordinator fun x =>
  if countOf x.1 = 2 then unpack [(false, (t.slots - 1) * coverDealings t)] (x.2.getD 3 []) else p.toCoordinator
def shownOf (t : Task G) (p : ByteBlame.Parts G) : Vals := (packOf p).elim 0 fun x =>
  if countOf x.1 = 2 then 0 else unpack [(false, openedIn t (countOf x.1))] (x.2.getD 0 [])
def dealOf (p : ByteBlame.Parts G) : List Bytes := (packOf p).elim [] fun x => if countOf x.1 = 2 then x.2 else []
def sown (l : List (Party G × ℕ)) (q : Bool) (y : Bytes) (a : Party G × ℕ) : Twin := if a ∈ l then unpack [(q, l.length)] y (l.idxOf a) else 0
def entries3 (t : Task G) (i : Party G) (y : List Bytes) : (Party G × ℕ → Twin) × (Party G × ℕ → Twin) × (Party G × ℕ → Twin) :=
  (sown (toldAt t i (false, false, (Packed.count t false).1)) false (y.getD 0 []), sown (toldAt t i (true, false, (Packed.count t true).1)) false (y.getD 1 []),
    sown (toldAt t i (true, true, (Packed.count t true).2)) true (y.getD 2 []))
def side (d : Bool) (x : (X → Twin) × (X → Twin) × (X → Twin)) (a : X) : Twin := if d = true then x.2.1 a + x.2.2 a else x.1 a
theorem sown_nil (l : List (Party G × ℕ)) (q a) : sown l q [] a = 0 := by simp [sown, Road.unpack_nil]
theorem body_eq (p : ByteBlame.Parts G) : (p.body t i).toCoordinator = toldOf t p ∧ (p.body t i).covered = shownOf t p ∧
    ∀ d j g, (p.body t i).deal d j g = side d (entries3 t i (dealOf p)) (j, g) := by
  have z (d a) : side d (entries3 t i []) a = 0 := by simp [side, entries3, sown_nil]
  unfold Parts.body toldOf shownOf dealOf
  rw [show List.find? _ p = packOf p by unfold packOf; congr 1; funext x; cases x.1 <;> simp [tagOf, fieldParts]]
  rcases q : packOf p with _ | ⟨f, y⟩
  · exact ⟨rfl, rfl, fun d j g => (z d _).symm⟩
  · have := List.find?_some q
    cases f <;> simp [tagOf, fieldParts] at this
    rename_i o
    by_cases u : o = 2
    · subst u
      refine ⟨rfl, rfl, fun d j g => ?_⟩
      rcases y with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, y⟩⟩⟩ <;> cases d <;>
        simp [side, entries3, sown_nil, vectors, gives, countOf, fieldParts] <;> simp [sown]
    · have u' : ¬ countOf (Field.packed o : Field G) = 2 := u
      simp only [Option.elim, if_neg u']
      exact ⟨trivial, by cases y <;> rfl, fun d j g => (z d _).symm⟩
theorem packOf_made : Made (2 ^ 8) fun c => ∀ (G : Setup) E (z : Cost.Held (parted (G := G))), Ev E z.w (packOf z.a) (maybe (Cost.both field (many piece 129))) c (2 ^ 10) :=
  ⟨_, fun G E z => Ev.le (by unfold packOf; exact Ev.want) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {p : ByteBlame.Parts G} [h : Ev E v p parted c m] : Ev E v (packOf p) (maybe (Cost.both field (many piece 129))) (.comp packOf_made.code c) (m + 2 ^ 10 + 1) :=
  call1 (packOf_made.spec G E) h
theorem evOne (A : ℕ) {q : Bool} {d : Bytes} (h : Ev E v (q, n) vector c m) (h' : Ev E v d piece c' m') (e : n ≤ 16384 * A) (e' : A ≤ 256 := by decide) :
    Ev E v (unpack [(q, n)] d) Programs.vals (.comp unpackOne_made.code (.pair c c')) (m + m' + 1 + (A * 785000000 + 14 * 2 ^ 28 + 4000) + 1) :=
  ((ev_pair h h').comp (e' := unpack [(q, n)] d) fun u p => unpackOne_made.spec E A _ ⟨_, u, p⟩ e' e).as fun _ q => short.le q (by unfold long; omega)
theorem toldOf_made : Made (2 ^ 15) fun c => ∀ (G : Setup) E (z : Cost.Held (Cost.both (dims (G := G)) parted)), Ev E z.w (toldOf z.a.1 z.a.2) Programs.vals c 252800000000 := by
  apply Exists.intro; refine ⟨fun G E z => ?_, ?_⟩
  · have := z.ok.1.1; have e := told_le z.ok.1.2.1
    have (x : Cost.Held (Cost.both (field (G := G)) (many piece 129))) := evOne (E := E) (v := pair z.w x.w) 40 (q := false) (d := x.a.2.getD 3 [])
      (ev_pair Ev.want (Ev.upto Ev.wantCode (e.trans (by decide)))) ev_into (e.trans (by decide))
    exact Ev.le (by unfold toldOf; exact ev_into) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem shownOf_made : Made (2 ^ 13) fun c => ∀ (G : Setup) E (z : Cost.Held (Cost.both (dims (G := G)) parted)), Ev E z.w (shownOf z.a.1 z.a.2) Programs.vals c 52500000000 := by
  apply Exists.intro; refine ⟨fun G E z => ?_, ?_⟩
  · have := z.ok.1.1
    have (x : Cost.Held (Cost.both (field (G := G)) (many piece 129))) := evOne (E := E) (v := pair z.w x.w) 62 (q := false) (d := x.a.2.getD 0 [])
      (n := openedIn z.a.1 (countOf x.a.1)) ev_into ev_into ((shown_le z.ok.1.2.1 _).trans (by decide))
    exact Ev.le (by unfold shownOf; exact ev_into) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem dealOf_made : Made (2 ^ 9) fun c => ∀ (G : Setup) E (z : Cost.Held (parted (G := G))), Ev E z.w (dealOf z.a) (many piece 129) c (2 ^ 11) :=
  ⟨_, fun G E z => Ev.le (by unfold dealOf; exact ev_into) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
section
variable {p : ByteBlame.Parts G} [h : Want E v (t, p) (Cost.both dims parted) c m]
instance : Ev E v (toldOf t p) Programs.vals (.comp toldOf_made.code c) (m + 252800000000 + 1) := h.out.comp fun u q => toldOf_made.spec G E ⟨_, u, q⟩
instance : Ev E v (shownOf t p) Programs.vals (.comp shownOf_made.code c) (m + 52500000000 + 1) := h.out.comp fun u q => shownOf_made.spec G E ⟨_, u, q⟩
end

def opens (t : Task G) (d : Bool) : ℕ := (dealtTo t d).length - degree t d - 1
theorem toldAt_eq [Programs.Fair G] (ok : t.Ok) (x : Bool × Bool × ℕ) : toldAt t i x = toldIn (dealtTo t x.1) (opens t x.1) i (Check.ceilDiv x.2.2 (Packed.width t)) := by
  refine List.flatMap_congr fun j _ => congrArg _ ?_
  rw [← sieve_marks (k := 1) (d := fun _ => inferInstance) (length_packSeats ok _) (by simp [tells])]
  refine List.filter_congr fun g _ => decide_eq_decide.2 ?_
  have N := opened_nodup t x.1 g
  rw [Nat.div_one]; unfold toldParties tells; dsimp only
  rw [show ((dealtTo t x.1).rotate g).take (opens t x.1) = openParties t x.1 g from rfl, List.mem_rotate, List.drop_one]
  split_ifs with a b
  · simp [a, b, N.mem_erase_iff, and_comm]
  · simp [a, b]
  · simp [a, show i ∉ openParties t x.1 g from fun q => a (opened_sub q)]
theorem gotAt_eq [Programs.Fair G] (ok : t.Ok) (x : Bool × Bool × ℕ) :
    gotAt t j n x = gotIn (dealtTo t x.1) (opens t x.1) (Packed.width t) t.f j (n = 2) x.2.2 := by
  unfold gotIn
  rw [← sieve_marks (d := fun _ => inferInstance) (length_packSeats ok _) (by simp)]
  refine List.filter_congr fun g _ => decide_eq_decide.2 ?_
  split_ifs with e <;> simp [e, openParties, opens]
theorem sieve_made : Made 400 fun g => ∀ E (z : Cost.Held (Cost.both (table (Cost.sized (α := Bool) 2) : Cost.Rep (ℕ → Bool)) (Cost.both (upto 128) (upto 615364)))),
    Ev E z.w (sieve z.a.1 z.a.2.1 1 z.a.2.2) (many (upto 615364) 615364) g (2 ^ 29) :=
  ⟨_, fun E z => by unfold sieve; simp only [Nat.div_one]; exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem toldIn_made : Made 3000 fun g => ∀ (G : Setup) E (z : Cost.Held (Cost.both (Wire.turn (G := G)) (Cost.both seat (upto 615364)))),
    Ev E z.w (toldIn z.a.1.1 z.a.1.2 z.a.2.1 z.a.2.2) (many (Cost.both seat (upto 615364)) (128 * 615364)) g 104100000000 := by
  apply Exists.intro; refine ⟨fun G E z => ?_, ?_⟩
  · apply Ev.le
    · unfold toldIn; apply Wire.evFlat inferInstance; intro j
      have T := Wire.evMarks (E := E) (v := pair z.w j.w) (L := z.a.1.1) (q := fun R => tells z.a.2.1 j.a R (R.take z.a.1.2)) Ev.want fun R =>
        have := Wire.evTake (E := E) (v := pair (pair z.w j.w) R.w) (L := R.a) (n := z.a.1.2) Ev.want Ev.want
        call1 (f := fun y : (_ × _) × _ × _ => tells y.1.1 y.1.2 y.2.1 y.2.2) (Wire.tells_made.spec G E)
          (Ev.want (e := ((z.a.2.1, j.a), R.a, R.a.take z.a.1.2)) (r := Cost.both (Cost.both seat seat) (Cost.both (many seat 128) (many seat 128))))
      have := call1 (f := fun y : _ × _ × _ => sieve y.1 y.2.1 1 y.2.2) (sieve_made.spec E)
        (ev_pair T (ev_pair (Wire.evLength (L := z.a.1.1) inferInstance) (inferInstance : Ev E _ z.a.2.2 _ _ _)))
      exact Ev.want (r := many (Cost.both seat (upto 615364)) 615364)
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem lookup_sown {d : BEq X} [LawfulBEq X] (U : ℕ → Y) (a : X) (y : Y) : ∀ (L : List X) (o : ℕ),
    (((L.zipIdx o).map fun x => (x.1, U x.2)).lookup a).getD y = if a ∈ L then U (o + L.idxOf a) else y
  | [], _ => by simp
  | x :: L, o => by
    rw [List.zipIdx_cons, List.map_cons, List.lookup_cons]
    by_cases e : a = x
    · simp [e]
    · rw [beq_false_of_ne e, lookup_sown U a y L, List.idxOf_cons_ne _ (Ne.symm e)]; simp [e, Nat.add_assoc, Nat.add_comm 1]
theorem evNumbered {L : List X} {r : Cost.Rep X} (h : Ev E v L (many r n) c m) (e : n < 2 ^ 23) : Ev E v L.zipIdx.reverse (many (Cost.both r (Cost.sized 24)) n)
    (.comp .snd (Cost.walk c (.pair (.num 0) (.num 0)) (.pair (ap .add (Wire.sofar .fst) (.num 1)) (.pair (.pair .snd (Wire.sofar .fst)) (Wire.sofar .snd)))))
    (m + n * 100 + 30) := by
  have := Nat.size_le.2 e
  have := Nat.mul_le_mul_left n (show 54 + n.size + 23 ≤ 100 by omega)
  refine ((h.walk (e := ()) (s₁ := fun _ s => many (Cost.both r (Cost.sized 24)) n L.zipIdx.reverse s.snd) (m'' := 54)
    (fun p s => s.fst = num p.length ∧ many (Cost.both r (Cost.sized 24)) p.length p.zipIdx.reverse s.snd) (x := ())
    (s₀ := fun _ s => s = pair (num 0) (num 0)) (m' := 3) ⟨_, 3, rfl, rfl, le_rfl⟩ (fun _ e => e ▸ ⟨rfl, many_nil.2 rfl⟩) (fun p x t q u s g g' => ?_)
    fun _ g => g.2.le (by simpa using h.long)).comp (m' := 1) fun _ g => ⟨_, _, rfl, g, le_rfl⟩).le (by omega)
  have l := (done_lt q h.long).trans e
  have B : Ev E (pair (pair v s) u) () (fun _ t => t = pair (pair u s.fst) s.snd) (.pair (.pair .snd (Wire.sofar .fst)) (Wire.sofar .snd)) 13 :=
    ⟨_, _, rfl, rfl, le_rfl⟩
  refine ((Wire.evCount g'.1 l).two B).as fun _ ⟨_, _, g₁, g₂, g₃⟩ => ?_
  rw [g₁, g₂, g₃, List.zipIdx_append, List.length_append, List.reverse_append]
  exact ⟨rfl, many.cons ⟨g, g'.1.trans (by simp [code]), by rw [Val.snd, g'.1]; exact size_le_of_lt l⟩ g'.2⟩
theorem sown_made : Made 3000 fun g => ∀ (G : Setup) E (z : Cost.Held (Cost.both (many (Cost.both (seat (G := G)) (upto 615364)) 1230855) (Cost.both (Cost.sized 2) piece))),
    Ev E z.w (sown z.a.1 z.a.2.1 z.a.2.2) (table twin) g 66000000000 := by
  apply Exists.intro; refine ⟨fun G E z => ?_, ?_⟩
  · have U := evOne (E := E) (v := z.w) 76 (q := z.a.2.1) (n := z.a.1.length) (d := z.a.2.2) ev_into inferInstance (z.ok.1.1.trans (by decide))
    apply Ev.le
    · apply U.keep; intro u p
      have e : sown z.a.1 z.a.2.1 z.a.2.2 = fun a => ((z.a.1.zipIdx.map fun x => (x.1, unpack [(z.a.2.1, z.a.1.length)] z.a.2.2 x.2)).lookup a).getD
        ((0 : Party G × ℕ → Twin) a) := by funext a; rw [lookup_sown, Nat.zero_add]; rfl
      rw [e]; generalize unpack _ _ = y at p
      have : Has _ y u := ⟨p⟩
      have := evNumbered (inferInstance : Ev E (pair z.w u) z.a.1 _ _ _) (by decide)
      have A := evMap (g := fun x : (Party G × ℕ) × ℕ => (x.1, y x.2)) (evAs (List.reverse_reverse _).symm (inferInstance : Ev E (pair z.w u) z.a.1.zipIdx.reverse.reverse _ _ _)) fun x _ =>
        ev_pair (evAs (y := (x.a.1.1, x.a.1.2)) rfl Ev.wantCode) (Ev.want (e := y x.a.2) (r := twin))
      exact (Wire.evOver (ρ := fits 70 twin) A (Wire.evZero (r := table (fits 70 twin))) fun y u q =>
        (ev_id q).encoded.as fun _ q => ⟨q.1 ▸ twin_code _, q.2⟩).as fun _ q a => (q.1 a).1
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Cheaters.Pack
