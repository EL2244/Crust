import MoulinMajority.Counted.Proof.Coordinator.FormHeard
open Cost MoulinMajority.ByteBlame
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
open MoulinMajority.Counted.Programs.Byte (tagOf formOf vector)
open MoulinMajority.ByteBlame.Road (atN pieceAt)

variable {given : Bool → Party G → Vals}

theorem evJoin {L : List X} {r : Cost.Rep X} {g : X → Bytes} (D : ℕ) (h : Ev E v L (many r n) c m)
    (h' : ∀ z : Cost.Held r, z.a ∈ L → Ev E (pair v z.w) (g z.a) (sized b) c' m') (e : n * (b - 2) + 2 ≤ D := by decide) :
    Ev E v (L.flatMap g) (sized D) (Cost.walk c (.num 1) (.comp (ap .add (ap .low .fst (Cost.span .fst)) (ap .shl .snd (Cost.span .fst)))
      (.pair (.comp .snd .fst) (atCell c')))) (m + 18 + n * (m' + 10 * D + 2 * b + n.size + 66)) := by
  refine Ev.flatMap h h' (le_trans ?_ e)
  obtain ⟨_, u⟩ := Wire.Ev.held h
  have := Linking.Count.flat_le (L := L) (f := fun x => List.replicate (8 * (g x).length) ()) (n := b - 2) fun x e => by
    obtain ⟨y, p⟩ := held_of_many u x e
    obtain ⟨_, q⟩ := Wire.Ev.held (h' ⟨x, y, p⟩ e)
    have := (sized_pack.1 q).2; simp at this ⊢; omega
  have := Nat.mul_le_mul_right (b - 2) h.long
  simp only [List.length_flatMap, List.length_replicate, List.sum_map_mul_left] at *; omega
instance {y : Party G → ByteBlame.Parts G} {r} [h : Ev E v ((y j)[n]?.elim [] (·.2)) r c m] : Ev E v (atN y j n) r c m := h
theorem flat_part {L : List X} {g : X → List Y} {x : X} (h : x ∈ L) : (g x).length ≤ (L.flatMap g).length := by
  rw [List.length_flatMap]; exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f := fun x => (g x).length) h)
def commonAt (t : Task G) (y : Party G → ByteBlame.Parts G) (word : Bytes) (x : Field G × ℕ) : Bytes :=
  if tagOf x.1 = 3 then pack (formOf x.1) ((x.1.senders t).map fun j => unpack (formOf x.1) ((atN y j x.2).headD [])).sum
  else if tagOf x.1 = 0 ∨ tagOf x.1 = 4 ∨ tagOf x.1 = 5 then (x.1.senders t).flatMap fun j => (atN y j x.2).headD []
  else if tagOf x.1 = 9 ∨ tagOf x.1 = 10 ∨ tagOf x.1 = 12 then word else []
theorem common_eq (y : Party G → ByteBlame.Parts G) (word : Bytes) : (ByteBlame.formReply l y word given).common = l.fields.zipIdx.flatMap (commonAt l.task y word) :=
  List.flatMap_congr fun ⟨f, n⟩ _ => by cases f <;> simp [commonAt, tagOf, formOf, fieldParts, atN, Field.senders]
variable (G) in
theorem common_forms : Forms G (2 ^ 19) (onLink (G := G) fun _ t => Cost.both (msgs t) piece) (fun x => x.1.fields.zipIdx.flatMap (commonAt x.1.task x.2.1 x.2.2))
    (fun _ _ => sized (2 ^ 37)) ⟨166 * 2 ^ 40, 0, 0, 2 ^ 5, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun k E β π _ x w h => ?_, ?_⟩
  · beta_reduce
    have := has_link h
    have F := fit_of h.1
    apply Ev.le
    · apply evJoin (b := 2 ^ 35) (2 ^ 37) (inferInstance : Ev E w x.1.fields.zipIdx _ _ _) (e := by decide)
      intro z e
      have e := List.fst_mem_of_mem_zipIdx e
      have S := evIn (inferInstance : Ev E (pair w z.w) (z.a.1.senders x.1.task) _ _ _) (senders_seats F e) (senders_le F e)
      have A (y : Cost.Held (seatIn x.1.task)) : Ev E (pair (pair w z.w) y.w) ((atN x.2.1 y.a z.a.2).headD []) piece _ _ := ev_into
      have B := evJoin (g := fun j => (atN x.2.1 j z.a.2).headD []) (2 ^ 35) S fun y _ => A y
      unfold commonAt; exact ev_into
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

def lone (f : Form) : Bool × ℕ := f.headD (false, 0)
theorem lone_made : Made 64 fun c => ∀ E (z : Cost.Held form), Ev E z.w (lone z.a) vector c 200 :=
  ⟨_, fun E z => Ev.le (by unfold lone; exact ev_into) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {x : Form} [h : Ev E v x form c m] : Ev E v (lone x) vector (.comp lone_made.code c) (m + 200 + 1) := call1 (lone_made.spec E) h
def shortOf (y : Bool × ℕ) (d : Bytes) : Vals := if y.2 ≤ lit 49152 then unpack [y] d else 0
theorem shortOf_made : Made 1500 fun c => ∀ E (z : Cost.Held (Cost.both vector piece)), Ev E z.w (shortOf z.a.1 z.a.2) (short 49152) c 6120000000 :=
  ⟨_, fun E z => (Byte.Ev.given (inferInstance : Ev E z.w (z.a.1.2 ≤ lit 49152) _ _ _) (fun e => unpackOne_made.spec E 3 _ z (by decide) e)
    Ev.blank).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def spreadOf (p : ByteBlame.Parts G) : Vals := p.head?.elim 0 fun x => shortOf (lone (formOf x.1)) (x.2.headD [])
theorem spread_eq {y : Party G → ByteBlame.Parts G} (F : Fit l) (S : Shaped l y) {o x} (e : .batched o x ∈ l.fields) : (y i).toCoordinator = spreadOf (y i) := by
  obtain ⟨e, q⟩ := spread_at F e
  rcases S i with g | g
  · rw [g]; rfl
  · obtain ⟨z, g⟩ := Road.one_part (g.1.trans e)
    simp [g, spreadOf, shortOf, lone, formOf, fieldParts, Parts.toCoordinator, Parts.values, lit, q]
def symbolsOf (y : Bool × ℕ) (x : Vals) : Bytes := if y.2 ≤ lit 32768 then pack [y] x else []
theorem symbolsOf_made : Made 1500 fun c => ∀ E (z : Cost.Held (Cost.both (table twin) vector)), Ev E z.w (symbolsOf z.a.2 z.a.1) (sized 1441794) c 2340003000 :=
  ⟨_, fun E z => (Byte.Ev.given (inferInstance : Ev E z.w (z.a.2.2 ≤ lit 32768) _ _ _) (fun e => packOne_made.spec E 2 z (by decide) e)
    (Ev.within (inferInstance : Ev E z.w ([] : Bytes) (sized 2) _ _) (by decide))).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

def handing (l : Link G) (given : Bool → Party G → Vals) (j : Party G) : Bytes :=
  if l.task.slots ≠ 0 ∧ l.n < 11 then handed l.task (l.n + 1) given j else []
def pieceBy (t : Task G) (y : Party G → ByteBlame.Parts G) (told : Party G → Vals) (d : Bytes) (j : Party G) (x : Field G × ℕ) (i : Party G) : Bytes :=
  if tagOf x.1 = 2 then (atN y i x.2).getD ((x.1.targets t i).idxOf j) []
  else if tagOf x.1 = 5 then (atN y i x.2).getD ((x.1.targets t i).idxOf j + 1) []
  else if tagOf x.1 = 6 then symbolsOf (lone (x.1.piece t).1) (codeword t.f (told i) (G.point j)) ++
    (atN y i x.2).getD ((x.1.targets t i).idxOf j + 1) []
  else if tagOf x.1 = 11 then d else []
def Routed (x : Field G × ℕ) : Prop := tagOf x.1 = 2 ∨ tagOf x.1 = 5 ∨ tagOf x.1 = 6 ∨ tagOf x.1 = 11
instance {x : Field G × ℕ} {r} [h : Ev E v (tagOf x.1 = 2 ∨ tagOf x.1 = 5 ∨ tagOf x.1 = 6 ∨ tagOf x.1 = 11) r c m] : Ev E v (Routed x) r c m := h
theorem flatMap_filter {p : X → Bool} {g : X → List Y} : ∀ L : List X, (∀ x ∈ L, p x = false → g x = []) → L.flatMap g = (L.filter p).flatMap g
  | [], _ => rfl
  | x :: L, h => by
    rw [List.flatMap_cons, List.filter_cons, flatMap_filter L fun y q => h y (by simp [q])]; cases e : p x <;> simp [h x, e]
theorem own_eq [Fair G] {y : Party G → ByteBlame.Parts G} (F : Fit l) (S : Shaped l y) (word : Bytes) : (ByteBlame.formReply l y word given).own j =
    (l.fields.zipIdx.filter fun x => decide (Routed x)).flatMap
      fun x => (x.1.sources l.task j).flatMap (pieceBy l.task y (fun i => spreadOf (y i)) (handing l given j) j x) := by
  rw [← flatMap_filter]
  · refine List.flatMap_congr fun ⟨f, n⟩ e => List.flatMap_congr fun i _ => ?_
    have e := List.fst_mem_of_mem_zipIdx e
    cases f with
    | packed o => obtain ⟨⟨rfl, q⟩, q'⟩ := packed_at F e; simp [pieceBy, tagOf, fieldParts, handing, handed, q, q']
    | batched o x =>
      have := (spread_at F e).2; have := Pk.per_half (x := x.2) (y := l.task.f + 1) (by have := task_f F.ok; omega)
      have : l.task.groups x.2 ≤ 32768 := by unfold Task.groups; omega
      simp [pieceBy, tagOf, fieldParts, atN, spread_eq F S e, symbolsOf, lone, Field.piece, lit, this]
    | _ => simp [pieceBy, tagOf, fieldParts, atN]
  · intro x _ e
    have e := of_decide_eq_false e
    simp only [Routed, not_or] at e
    exact List.flatMap_eq_nil_iff.2 fun i _ => by simp [pieceBy, e]
theorem routed_le (h : Fit l) : (l.fields.zipIdx.filter fun x => decide (Routed x)).length ≤ 2 := by
  refine le_trans ?_ (Wire.neat_fields h.toFine).2.1
  conv_rhs => rw [← List.zipIdx_map_fst 0 l.fields, List.countP_map]
  rw [← List.countP_eq_length_filter]
  exact List.countP_mono_left fun ⟨f, _⟩ _ => by cases f <;> simp [Routed, tagOf, fieldParts, Wire.routed]
attribute [local irreducible] symbolsOf shortOf codeword atN lone
variable (G) in
theorem formed_forms : Forms G (2 ^ 20 + 2 ^ 19) (fun β (x : Link G × (Party G → ByteBlame.Parts G) × Bytes × (Bool → Party G → Vals)) w =>
      onLink (G := G) (fun _ t => Cost.both (msgs t) (Cost.both (sized (2 ^ 21)) (atSeats t piece))) β (x.1, x.2.1, x.2.2.1, handing x.1 x.2.2.2) w ∧ Shaped x.1 x.2.1)
    (fun x => ByteBlame.formReply x.1 x.2.1 x.2.2.1 x.2.2.2) (fun _ _ => view) ⟨142 * 2 ^ 42, 0, 0, 2 ^ 19, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun k E β π _ ⟨l, y, word, given⟩ w ⟨h, S⟩ => ?_, ?_⟩
  · dsimp only at S ⊢
    have W : word.length ≤ 2 ^ 18 := by have := (sized_pack.1 h.2.2.1).2; dsimp only at this; omega
    have F : Fit l := fit_of h.1
    have O (j) := own_bits (j := j) (word := word) (given := given) F S
    have Q (j) := own_eq (j := j) (given := given) F S word
    generalize handing l given = d at h Q
    have := varAt (x := l) 0 h.1.1; have := varAt (x := y) (r := msgs l.task) 1 h.2.1
    have := varAt (x := word) (r := piece) 2 (sized_le (by decide) h.2.2.1); have := var3 (x := d) (r := atSeats l.task piece) h.2.2.2
    have (z : Cost.Held (seatIn l.task)) : Ev E (pair w z.w) (y z.a).head? (maybe (Cost.both field (many piece 129))) _ _ := Ev.want
    have (z : Cost.Held (seatIn l.task)) (x : Cost.Held (Cost.both (field (G := G)) (many piece 129))) := call2 (f := shortOf) (shortOf_made.spec E)
      (inferInstance : Ev E (pair (pair w z.w) x.w) (lone (formOf x.a.1)) _ _ _) (ev_into (e := x.a.2.headD []) (r := piece))
    have T := (evOlds (g := fun i => spreadOf (y i)) (r := short 49152) F.batch (Ev.want (E := E) (v := w) (r := wl β))
      fun z => ev_into (e := (y z.a).head?.elim 0 fun x => shortOf (lone (formOf x.1)) (x.2.headD []))).as fun _ => only_at F.batch
    apply Ev.le
    · apply Ev.as (r := Cost.both (sized (2 ^ 37)) (only l.task.partyList (withDefault [] (sized (2 ^ 28)))))
        (e := ((ByteBlame.formReply l y word given).common, (ByteBlame.formReply l y word given).own))
      · apply ev_pair (evAs (common_eq ..) ((common_forms G).call (evOn (x := (y, word)) h.1.2 inferInstance Ev.want)))
        apply T.keep; intro u p
        apply evOlds F.batch (Ev.want (r := wl β)); intro j
        apply Ev.as (r := maybe (sized (2 ^ 28))) (e := some ((ByteBlame.formReply l y word given).own j.a)) (hr := fun _ q => ⟨_, q, rfl⟩)
        have O := O j.a
        rw [Q] at O ⊢
        generalize (fun i => spreadOf (y i)) = o at p O
        have : Has _ o u := ⟨p⟩
        have R := (inferInstance : Ev E (pair (pair w u) j.w) (l.fields.zipIdx.filter fun x => decide (Routed x)) (many _ _) _ _).fewer (routed_le F)
        apply Ev.le; apply Ev.tag 1 (e := fun _ q => ⟨rfl, q⟩)
        · apply Ev.flatMap (b := 2 ^ 28) R (hD := O)
          intro z e
          have O := (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (flat_part e)) 2).trans O
          have e := List.fst_mem_of_mem_zipIdx (List.mem_of_mem_filter e)
          have S := evIn (inferInstance : Ev E (pair (pair (pair w u) j.w) z.w) (z.a.1.sources l.task j.a) _ _ _) (sources_seats F e j.ok.2) (sources_le F e)
          apply Ev.flatMap (b := 2 ^ 28) S (hD := O)
          intro i q
          have := (call2 (f := fun x y => symbolsOf y x) (symbolsOf_made.spec E)
            (evSymbols (E := E) (v := pair (pair (pair (pair w u) j.w) z.w) i.w) (n := l.task.f) (x := o i.a) (o := G.point j.a) 24576 Ev.want (task_f F.ok).1)
            (inferInstance : Ev E _ (lone (z.a.1.piece l.task).1) _ _ _)).within (b := 2 ^ 28) (by decide)
          have : Ev E (pair (pair (pair (pair w u) j.w) z.w) i.w) (d j.a) piece _ _ := Ev.want
          have : Ev E (pair (pair (pair (pair w u) j.w) z.w) i.w) ((atN y i.a z.a.2).getD (List.idxOf j.a (Field.targets l.task i.a z.a.1)) []) piece _ _ := ev_into
          have : Ev E (pair (pair (pair (pair w u) j.w) z.w) i.w) (if tagOf z.a.1 = 11 then d j.a else []) piece _ _ := ev_into
          have : Ev E (pair (pair (pair (pair w u) j.w) z.w) i.w) (symbolsOf (lone (Field.piece l.task z.a.1).1) (codeword l.task.f (o i.a) (G.point j.a)) ++
            (atN y i.a z.a.2).getD (List.idxOf j.a (Field.targets l.task i.a z.a.1) + 1) []) (sized (2 ^ 29)) _ _ := ev_into
          apply Wire.evShort (a := 2 ^ 29) (e := (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (flat_part q)) 2).trans O)
          unfold pieceBy; exact ev_into
        · exact le_rfl
      · refine fun _ q => ⟨sized_pack.2 ⟨(sized_pack.1 q.1).1, common_bits F S W⟩, fun j => ?_⟩
        exact only_table q.2 (fun j e => ⟨none, rfl, formed_off F (seats_eq F.batch ▸ e) y word given⟩) j
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Cheaters.Form
