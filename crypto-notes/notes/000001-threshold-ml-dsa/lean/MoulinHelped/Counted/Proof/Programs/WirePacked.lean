import MoulinHelped.Counted.Proof.Programs.ByteFieldStub
import MoulinHelped.Counted.Proof.Programs.SeatRead
import MoulinHelped.Counted.Proof.Programs.WireDeck
import MoulinHelped.Counted.Proof.Programs.WireTab
open Cost MoulinMajority MoulinHelped.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Programs.Wire
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' : Code} {a b m m' n β π : ℕ} {t : Task G} {i j : Party G}

theorem evSingle {d : Bool} (h : Ev E v d (sized 2) c m) (h' : Ev E v n (upto long) c' m') :
    Ev E v [(d, n)] form (.pair (.pair c c') (.num 0)) (m + m' + 1 + 1 + 1) :=
  (inferInstance : Ev E v [(d, n)] (many (_root_.Cost.both (sized 2) (upto long)) 1) _ _).as fun _ u => ⟨u.le (by simp), by simp, by simpa using h'.most⟩
theorem evLong {X : Type} {l : List X} {r : _root_.Cost.Rep X} (h : Ev E v l (many r long) c m) :
    Ev E v l.length (upto long) (walk c (.num 0) (ap .add (.comp .snd .fst) (.num 1))) (m + 2 ^ 29) :=
  (inferInstance : Up E v l.length long _ _).ev.le (by rw [show Nat.size long = 23 by decide +kernel]; unfold long; omega)

theorem pack_most (E) (f : Form) (x : Vals) (u w) (h : form f u) (h' : table twin x w) :
    Ev E (pair u w) (pack f x) (sized (2 ^ 28)) Byte.packBy_made.code (316 * 2 ^ 30) :=
  have := Byte.heft_le h.2
  (Byte.packBy_made.spec E f x u w h h').mono (fun _ => sized_le (by omega)) (by omega)

def packs (t : Task G) (i : Party G) (n : ℕ) (b : Message G) : List Bytes := (packing t i n b).map fun x => pack [x.1] x.2
theorem packs_flatten (b : Message G) : (packs t i n b).flatten = (packing t i n b).flatMap fun x => pack [x.1] x.2 := by
  rw [packs, List.flatMap_def]
def packOne (q : Bool) (f : Party G → Vals) (l : List (Party G × ℕ)) : Bytes :=
  pack [(q, l.length)] fun e => (l.map fun y => f y.1 y.2).getD e 0
theorem packOne_made : Made 3000 fun g => ∀ (G : Setup) E (z : Held (_root_.Cost.both (sized 2) (_root_.Cost.both (table vals) (many (_root_.Cost.both (seat (G := G)) (upto long)) long)))),
    Ev E z.w (packOne z.a.1 z.a.2.1 z.a.2.2) (sized (2 ^ 28)) g (2 ^ 38 + 2 ^ 36 + 2 ^ 33) := ⟨_, fun G E z => by
  have L : Ev E z.w z.a.2.2 (many (_root_.Cost.both seat (upto long)) long) _ _ := inferInstance
  have R := fun y : Held (_root_.Cost.both (seat (G := G)) (upto long)) => evRead (E := E) (v := pair z.w y.w) (f := z.a.2.1 y.a.1) (x := y.a.2) (r := twin)
    ((evRead (f := z.a.2.1) (x := y.a.1) (r := vals) Ev.want (Ev.want (r := seat))).as fun _ u => u.1.1) Ev.wantCode
  have A := evIndex (d := (0 : Twin)) (Ev.want (E := E) (v := z.w) (e := z.a.2.2.map fun y => z.a.2.1 y.1 y.2) (r := many twin long)) (by decide)
  exact (((evSingle (d := z.a.1) inferInstance (evLong L)).two A).comp fun _ ⟨u, w, e, g, g'⟩ => e ▸ pack_most E _ _ u w g g').le
    (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem packs_eq (b : Message G) : packs t i n b = if n = 2 then ((vectors t 2).map fun x => packOne x.2.1 (b.deal x.1) (toldAt t i x)) ++
    [pack [(false, (t.slots - 1) * coverDealings t)] b.toCoordinator] else [pack [(false, openedIn t n)] b.covered] := by
  unfold packs packing; split_ifs with e e' <;> try first | rfl | contradiction
  rw [List.map_append, List.map_map]; congr 2; funext x
  simp only [Function.comp, packOne]; congr 1; funext e
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]; cases (toldAt t i x)[e]? <;> rfl
theorem evPack {f : Form} {x : Vals} (h : Ev E v f form c m) (h' : Ev E v x vals c' m') :
    Ev E v (pack f x) (sized (2 ^ 28)) (.comp Byte.packBy_made.code (.pair c c')) (m + m' + 1 + 316 * 2 ^ 30 + 1) :=
  (h.two h').comp fun _ ⟨u, w, e, g, g'⟩ => e ▸ pack_most E f x u w g g'.1.1
abbrev asked : _root_.Cost.Rep (Task G × Party G × ℕ × Message G) := _root_.Cost.both deck (_root_.Cost.both seat (_root_.Cost.both (upto long) body))
theorem packAt_made : Made (2 ^ 14) fun g => ∀ (G : Setup) E (z : Held (asked (G := G))) (x : Held vector), Slight z.a.1 x.a → Ev E (pair z.w x.w)
    (packOne x.a.2.1 (z.a.2.2.2.deal x.a.1) (toldAt z.a.1 z.a.2.1 x.a)) (sized (2 ^ 28)) g (2 ^ 40 + 2 ^ 38 + 2 ^ 36 + 2 ^ 34) := ⟨_, fun G E z x s =>
  (call1 (f := fun y : _ × _ × _ => packOne y.1 y.2.1 y.2.2) (packOne_made.spec G E) (ev_pair (inferInstance : Ev E _ x.a.2.1 _ _ _)
    (ev_pair (inferInstance : Ev E _ (z.a.2.2.2.deal x.a.1) _ _ _) (evToldAt (v := pair z.w x.w) (i := z.a.2.1) s)))).le
    (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem covered_made : Made (2 ^ 14) fun g => ∀ (G : Setup) E (z : Held (asked (G := G))),
    Ev E z.w (pack [(false, (z.a.1.slots - 1) * coverDealings z.a.1)] z.a.2.2.2.toCoordinator) (sized (2 ^ 28)) g (2 ^ 38 + 2 ^ 36) := ⟨_, fun G E z => by
  have := z.ok.1.1.1
  have B := (inferInstance : Ev E z.w z.a.2.2.2.toCoordinator _ _ _)
  have D := (inferInstance : Dimmed E z.w z.a.1 _ _).ev
  exact (evPack (evSingle (d := false) inferInstance ((Ev.wantCode (e := (z.a.1.slots - 1) * coverDealings z.a.1)).upto
    ((Pk.told_le z.ok.1.1.2.1).trans (by decide)))) B).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem shownAt_made : Made (2 ^ 13) fun g => ∀ (G : Setup) E (z : Held (asked (G := G))),
    Ev E z.w (pack [(false, openedIn z.a.1 z.a.2.2.1)] z.a.2.2.2.covered) (sized (2 ^ 28)) g (2 ^ 38 + 2 ^ 36) := ⟨_, fun G E z =>
  (evPack (evSingle (d := false) inferInstance (evWider (inferInstance : Ev E z.w (openedIn z.a.1 z.a.2.2.1) (upto 1003456) _ _) (by decide)))
    inferInstance).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem evOnly {X : Type} {y : X} {r : _root_.Cost.Rep X} (h : Ev E v y r c m) : Ev E v [y] (many r 1) (.pair c (.num 0)) (m + 1 + 1) :=
  (h.two (evNil (r := r) (k := 0))).as fun _ ⟨_, _, e, g, g'⟩ => e ▸ many.cons g g'
theorem packsOn_made : Made (2 ^ 16 + 2 ^ 15 + 2 ^ 14) fun g => ∀ (G : Setup) E (z : Held (asked (G := G))),
    Ev E z.w (packs z.a.1 z.a.2.1 z.a.2.2.1 z.a.2.2.2) (many (sized (2 ^ 28)) 4) g (2 ^ 42 + 2 ^ 38 + 2 ^ 36) := ⟨_, fun G E z => by
  have V : Ev E z.w (vectors z.a.1 2) (many vector 3) _ _ :=
    call2 (f := vectors) (vectors_made.spec G E) (inferInstance : Ev E z.w z.a.1 deck _ _) ((ev_num 2 3).upto (N := long) (by decide))
  have := z.ok.1.1.1
  replace V := V.as (r' := many (such vector (Slight z.a.1)) 3) fun _ u =>
    (many_imp u fun x m _ p => ⟨p, slight_vectors z.ok.1.1.2.1 x m⟩).le u.1
  have T : Ev E z.w (z.a.2.2.1 = 2) (sized 2) _ _ := Ev.want
  have C := packAt_made.spec G E z
  have M := V.revMap (f := fun x => packOne x.2.1 (z.a.2.2.2.deal x.1) (toldAt z.a.1 z.a.2.1 x)) fun x => by
    have := C ⟨x.a, x.w, x.ok.1⟩ x.ok.2
    dsimp only at this
    with_reducible exact this
  have R := M.revAppend (evOnly (covered_made.spec G E z))
  rw [List.reverse_reverse] at R
  rw [packs_eq]
  exact (Byte.Ev.given T (fun _ => R) ((evOnly (shownAt_made.spec G E z)).fewer (b := 3 + 1) (by simp))).le (by decide +kernel),
  Sized.out.trans (by decide +kernel)⟩

def gotForm (t : Task G) (j : Party G) (n : ℕ) : Form := (vectors t n).map fun x => (x.2.1, (gotAt t j n x).length)
theorem gotForm_made : Made (2 ^ 16 + 2 ^ 14) fun g => ∀ (G : Setup) E (z : Held (_root_.Cost.both (deck (G := G)) (_root_.Cost.both seat (upto long)))),
    Ev E z.w (gotForm z.a.1 z.a.2.1 z.a.2.2) form g (2 ^ 34 - 2 ^ 30) := ⟨_, fun G E z => by
  have := z.ok.1.1.1; have ok := z.ok.1.1.2.1
  have C := fun x : Held vector => evLong (inferInstance : Ev E (pair z.w x.w) (gotAt z.a.1 z.a.2.1 z.a.2.2 x.a) _ _ _)
  have A : Ev E z.w ((vectors z.a.1 z.a.2.2).map fun x => (x.2.1, (gotAt z.a.1 z.a.2.1 z.a.2.2 x).length)) (many (_root_.Cost.both (sized 2) (upto long)) 3) _ _ :=
    Ev.want
  refine (A.as fun _ u => ⟨u.le (u.1.trans (by decide)), u.1.trans (by decide), ?_⟩).le (by decide +kernel)
  have f (x) := (gotAt_facts (t := z.a.1) (j := z.a.2.1) (n := z.a.2.2) x).2.2
  have := Pk.reply_le ok z.a.2.2
  simp only [gotForm, vectors, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  refine le_trans (Nat.add_le_add (f _) (Nat.add_le_add (f _) (Nat.add_le_add_right (f _) _))) ?_
  dsimp only; split_ifs <;> omega, Sized.out.trans (by decide +kernel)⟩
theorem pieceAt_eq (f : Field G) : f.pieceAt t j = if (fieldParts f).1 = 11 then (gotForm t j (fieldParts f).2.2.2.2.2.2.1, 0) else f.piece t := by
  cases f <;> rfl
def spreadOne (t : Task G) (j : Party G) (n : ℕ) (x : Bool × Bool × ℕ) (y : Bytes) : Vals :=
  scatter (gotAt t j n x) (unpack [(x.2.1, (gotAt t j n x).length)] y)
theorem spreadOne_made : Made (2 ^ 14) fun g => ∀ (G : Setup) E
    (z : Held (_root_.Cost.both (_root_.Cost.both (deck (G := G)) (_root_.Cost.both (_root_.Cost.both seat (upto long)) vector)) (sized (α := Bytes) (2 ^ 28)))),
    Ev E z.w (spreadOne z.a.1.1 z.a.1.2.1.1 z.a.1.2.1.2 z.a.1.2.2 z.a.2) vals g (2 ^ 38 - 2 ^ 33) := by
  apply Exists.intro; refine ⟨fun G E z => ?_, ?_⟩
  · have f := gotAt_facts (t := z.a.1.1) (j := z.a.1.2.1.1) (n := z.a.1.2.1.2) z.a.1.2.2
    have := z.ok.1.2.2.2.2.2
    apply Ev.le
    · apply (call1 (f := fun y : _ × (_ × _) × _ => gotAt y.1 y.2.1.1 y.2.1.2 y.2.2) (gotAt_made.spec G E) (inferInstance : Ev E z.w z.a.1 _ _ _)).keep
      intro u hu
      have L := ev_snd (E := E) (v := z.w) hu
      have F := evSingle (d := z.a.1.2.2.2.1) Ev.want (evLong L)
      have U : Ev E (pair z.w u) (unpack [(z.a.1.2.2.2.1, (gotAt z.a.1.1 z.a.1.2.1.1 z.a.1.2.1.2 z.a.1.2.2).length)] z.a.2) vals _ _ :=
        inferInstance
      exact (ev_pair L U).comp fun t p => scatter_made.spec E ⟨_, t, p⟩ f.1 fun g e => (f.2.1 g e).trans_le (by unfold long; omega)
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
def gather (t : Task G) (j : Party G) (n : ℕ) (d : Bool) (V : List (Bool × Bool × ℕ)) (Y : List Bytes) : Vals :=
  if d then spreadOne t j n (V.getD 1 0) (Y.getD 1 []) + spreadOne t j n (V.getD 2 0) (Y.getD 2 []) else spreadOne t j n (V.getD 0 0) (Y.getD 0 [])
theorem placed_eq (y : Bytes) (d : Bool) :
    placed t j n y d = gather t j n d (vectors t n) (pieces ((gotForm t j n).map fun x => Form.size [x]) y) := by
  funext g; cases d <;> simp [placed, gather, gotForm, vectors, pieces, spreadOne, scatter]
theorem gather_made : Made (2 ^ 16 - 2 ^ 12) fun g => ∀ (G : Setup) E (z : Held (_root_.Cost.both (_root_.Cost.both (_root_.Cost.both (deck (G := G)) (_root_.Cost.both seat (upto long))) (sized 2))
    (_root_.Cost.both (many vector 3) (many (sized (α := Bytes) (2 ^ 28)) 3)))),
    Ev E z.w (gather z.a.1.1.1 z.a.1.1.2.1 z.a.1.1.2.2 z.a.1.2 z.a.2.1 z.a.2.2) vals g (2 ^ 39) := ⟨_, fun G E z => by
  have : Ev E z.w (0 : Bool × Bool × ℕ) vector (.num 0) 1 := ⟨_, _, rfl, ⟨⟨rfl, by decide⟩, ⟨rfl, by decide⟩, rfl, by decide⟩, le_rfl⟩
  have A := spreadOne_made.spec G E
  have A0 := call2 (f := fun (x : _ × (_ × _) × _) y => spreadOne x.1 x.2.1.1 x.2.1.2 x.2.2 y) A
    (Ev.want (v := z.w) (e := (z.a.1.1.1, z.a.1.1.2, z.a.2.1.getD 0 0)) (r := _root_.Cost.both deck (_root_.Cost.both (_root_.Cost.both seat (upto long)) vector)))
    (Ev.within (b := 2 ^ 28) (Ev.wantCode (e := z.a.2.2.getD 0 [])) (by decide +kernel))
  have A1 := call2 (f := fun (x : _ × (_ × _) × _) y => spreadOne x.1 x.2.1.1 x.2.1.2 x.2.2 y) A
    (Ev.want (v := z.w) (e := (z.a.1.1.1, z.a.1.1.2, z.a.2.1.getD 1 0)) (r := _root_.Cost.both deck (_root_.Cost.both (_root_.Cost.both seat (upto long)) vector)))
    (Ev.within (b := 2 ^ 28) (Ev.wantCode (e := z.a.2.2.getD 1 [])) (by decide +kernel))
  have A2 := call2 (f := fun (x : _ × (_ × _) × _) y => spreadOne x.1 x.2.1.1 x.2.1.2 x.2.2 y) A
    (Ev.want (v := z.w) (e := (z.a.1.1.1, z.a.1.1.2, z.a.2.1.getD 2 0)) (r := _root_.Cost.both deck (_root_.Cost.both (_root_.Cost.both seat (upto long)) vector)))
    (Ev.within (b := 2 ^ 28) (Ev.wantCode (e := z.a.2.2.getD 2 [])) (by decide +kernel))
  clear A
  dsimp only at A0 A1 A2
  unfold gather; exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem placedOn_made : Made (2 ^ 18 - 2 ^ 15 - 2 ^ 10) fun g => ∀ (G : Setup) E
    (z : Held (_root_.Cost.both (_root_.Cost.both (deck (G := G)) (_root_.Cost.both seat (upto long))) (_root_.Cost.both (sized (α := Bytes) (2 ^ 28)) (sized 2)))),
    Ev E z.w (placed z.a.1.1 z.a.1.2.1 z.a.1.2.2 z.a.2.1 z.a.2.2) vals g (2 ^ 39 + 2 ^ 36) := ⟨_, fun G E z => by
  have F := (call1 (f := fun y : _ × _ × _ => gotForm y.1 y.2.1 y.2.2) (gotForm_made.spec G E) (inferInstance : Ev E z.w z.a.1 _ _ _)).as
    (r' := many (_root_.Cost.both (sized 2) (upto long)) 3) fun _ u => u.1.le (by simp [gotForm, vectors])
  have S := fun x : Held (_root_.Cost.both (sized (α := Bool) 2) (upto long)) => ((evSingle (E := E) (v := pair z.w x.w) (d := x.a.1) (n := x.a.2) Ev.want
    Ev.want).comp (size_made.spec E _)).as (r' := sized 27) fun _ u => sized_le (by decide +kernel) (upto_sized u)
  have P : Ev E z.w (pieces ((gotForm z.a.1.1 z.a.1.2.1 z.a.1.2.2).map fun x => Form.size [x]) z.a.2.1) (many (sized (2 ^ 28)) 3) _ _ := inferInstance
  have V : Ev E z.w (vectors z.a.1.1 z.a.1.2.2) (many vector 3) _ _ := inferInstance
  rw [placed_eq]
  exact (call2 (f := fun (x : (_ × _ × _) × _) (y : _ × _) => gather x.1.1 x.1.2.1 x.1.2.2 x.2 y.1 y.2) (gather_made.spec G E)
    (inferInstance : Ev E z.w (z.a.1, z.a.2.2) _ _ _) (ev_pair V P)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
variable (G)
theorem packs_made : Grants G (2 ^ 17 + 2 ^ 16) (_root_.Cost.both task (_root_.Cost.both seat (_root_.Cost.both (upto long) body))) (fun x : Task G × Party G × ℕ × Message G => packs x.1 x.2.1 x.2.2.1 x.2.2.2)
    (many (sized (2 ^ 28)) 4) (2 ^ 42 + 2 ^ 39) 135 :=
  ⟨_, fun k E β π _ z => (call2 (f := fun t (y : _ × _ × _) => packs t y.1 y.2.1 y.2.2) (packsOn_made.spec G E)
    ((deck_made G).ev (inferInstance : Ev E z.w z.a.1 _ _ _)) (inferInstance : Ev E z.w z.a.2 _ _ _)).le (by omega),
    Sized.out.trans (by decide +kernel)⟩
theorem pieceAt_made : Grants G (2 ^ 17 + 2 ^ 16 + 2 ^ 14) (_root_.Cost.both task (_root_.Cost.both seat field)) (fun x : Task G × Party G × Field G => x.2.2.pieceAt x.1 x.2.1)
    padded (2 ^ 34) 264 :=
  ⟨_, fun k E β π _ z => by
    have := Byte.ev_padded (call2 (f := fun t (y : _ × _) => gotForm t y.1 y.2) (gotForm_made.spec G E) ((deck_made G).ev
      (inferInstance : Ev E z.w z.a.1 _ _ _)) (inferInstance : Ev E z.w (z.a.2.1, (fieldParts z.a.2.2).2.2.2.2.2.2.1) _ _ _)) 0
    simp only [pieceAt_eq]
    exact Ev.want.le (Lin.le π (by decide +kernel)), Sized.out.trans (by decide +kernel)⟩
theorem placed_made : Grants G (2 ^ 18 + 2 ^ 14) (_root_.Cost.both (_root_.Cost.both task (_root_.Cost.both seat (upto long))) (_root_.Cost.both (sized (2 ^ 28)) (sized 2)))
    (fun x : (Task G × Party G × ℕ) × Bytes × Bool => placed x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) vals (2 ^ 39 + 2 ^ 37) 135 :=
  ⟨_, fun k E β π _ z => (call2 (f := fun (x : _ × _ × _) (y : _ × _) => placed x.1 x.2.1 x.2.2 y.1 y.2) (placedOn_made.spec G E)
    (ev_pair ((deck_made G).ev (inferInstance : Ev E z.w z.a.1.1 _ _ _)) (inferInstance : Ev E z.w z.a.1.2 _ _ _))
    (inferInstance : Ev E z.w z.a.2 _ _ _)).le (by omega), Sized.out.trans (by decide +kernel)⟩
variable {G} [Lends E G k β π] {c₂ c₃ c₄ : Code} {m₂ m₃ m₄ : ℕ} [h : Ev E v t task c m] [h' : Ev E v j (sized a) c' m']
instance {x : Message G} [h₂ : Ev E v n (upto long) c₂ m₂] [h₃ : Ev E v x body c₃ m₃] : Ev E v (packs t j n x) (many (sized (2 ^ 28)) 4)
    (.comp (packs_made G).code (.pair c (.pair c' (.pair c₂ c₃)))) (m + (m' + (m₂ + m₃ + 1) + 1) + 1 + (2 ^ 42 + 2 ^ 39 + 135 * π) + 1) :=
  (packs_made G).ev (ev_pair h (ev_pair h'.party (ev_pair h₂ h₃)))
instance {f : Field G} [h₂ : Ev E v f field c₂ m₂] : Ev E v (f.pieceAt t j) padded
    (.comp (pieceAt_made G).code (.pair c (.pair c' c₂))) (m + (m' + m₂ + 1) + 1 + (2 ^ 34 + 264 * π) + 1) :=
  (pieceAt_made G).ev (ev_pair h (ev_pair h'.party h₂))
instance {y : Bytes} {d : Bool} [h₂ : Ev E v n (upto long) c₂ m₂] [h₃ : Ev E v y (sized (2 ^ 28)) c₃ m₃] [h₄ : Ev E v d (sized 2) c₄ m₄] :
    Ev E v (placed t j n y d) vals (.comp (placed_made G).code (.pair (.pair c (.pair c' c₂)) (.pair c₃ c₄)))
      (m + (m' + m₂ + 1) + 1 + (m₃ + m₄ + 1) + 1 + (2 ^ 39 + 2 ^ 37 + 135 * π) + 1) :=
  (placed_made G).ev (ev_pair (ev_pair h (ev_pair h'.party h₂)) (ev_pair h₃ h₄))
end MoulinHelped.Counted.Programs.Wire
