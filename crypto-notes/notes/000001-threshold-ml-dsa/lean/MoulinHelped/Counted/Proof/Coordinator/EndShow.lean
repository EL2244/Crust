import MoulinHelped.Counted.Proof.Coordinator.EndOwn
open Cost MoulinHelped.ByteBlame MoulinHelped.Counted.Programs
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Cheaters.Ending
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common MoulinHelped.Counted.Programs
open Cost.Data (code)
open MoulinHelped.Counted.Programs.Safe (exLe exMap exMapM exAs exPure exBind evAt size_lit evBoth evIte)
open MoulinHelped.Counted.Programs.Wire (evOnList onList)
variable {G : Setup} {E : Library} {v w : Val} {c c' : Code} {a m m' n β : ℕ}

theorem pieces_short : ∀ (n : ℕ) (d : Bytes), ∀ y ∈ pieces (.replicate n 64) d, y.length ≤ 64
  | 0, _ => by simp [pieces]
  | n + 1, d => by
    simp only [List.replicate_succ, pieces, List.forall_mem_cons]
    exact ⟨by simp, pieces_short n _⟩
theorem cands_le [Programs.Fair G] {t : Task G} (h : t.Ok) : t.candidates ≤ 64 := by
  have := tries_le h; unfold Task.candidates Task.audits; split_ifs <;> omega

def showOf (t : Task G) (i : Party G) (d : Bytes) : List Bytes × (Party G → Bytes) :=
  let p := pieces (.replicate (shows t i + (t.partners i).length) 64) d
  (p.take (shows t i), fun j => p.getD (shows t i + (t.partners i).idxOf j) [])
def cutOf (x : (ℕ × List (Party G) × List (Party G)) × List Bytes) : List Bytes × (Party G → Bytes) :=
  (x.2.take x.1.1, fun j => x.2.getD (x.1.1 + x.1.2.1.idxOf j) [])
variable (k : Kit G)
theorem cutOf_makes : Makes k (2 ^ 11) (fun _ => Cost.both (Cost.both (upto 64) (Cost.both (many seat 128) (many seat 128))) (many short 192))
    (cutOf (G := G)) (fun _ x => fits (2 ^ 19) (Cost.both (many short 64) (onList x.1.2.2 short (128 * (4 * 257 + 1538) + 1))))
    ⟨2 ^ 26, 0, 0, 0, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w p => ?_, ?_⟩
  · have : Has _ x w := ⟨p⟩
    have A := ((Ev.want (E := E) (v := w) (e := x.2) (r := many short 192)).firsts (i := x.1.1) Ev.wantCode (by decide)
      (p.1.1.2.trans_lt (by decide))).fewer ((List.length_take_le ..).trans p.1.1.2)
    have B := evOnList (E := E) (v := w) (L := x.1.2.2) (f := fun j => x.2.getD (x.1.1 + x.1.2.1.idxOf j) []) (r := short) inferInstance
      fun _ _ => Safe.evCode
    refine ((A.two B).as ?_).le (paid₀ E (by decide +kernel))
    rintro _ ⟨_, _, rfl, g, g'⟩
    exact ⟨⟨g, g'⟩, by have := Narrow'.out _ _ g; have := g'.1; simp only [Val.size]; omega⟩
  · exact Sized.out.trans (by decide +kernel)
theorem showOf_makes : Makes k (21 * 2 ^ 12) (onLink (G := G) fun _ t => Cost.both (seatIn t) (sized (2 ^ 17)))
    (fun x => showOf x.1.task x.2.1 x.2.2) (fun _ x => fits (2 ^ 19) (showing x.1.task)) ⟨53 * 2 ^ 25, 0, 0, 400, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w p => ?_, ?_⟩
  · have : Has (Cost.both (hl β) (Cost.both (seatIn x.1.task) (sized (2 ^ 17)))) x w := ⟨p⟩
    have : Ev E w x.1.task.attempts _ _ _ := (taskTries_made G).ev (inferInstance : Ev E w x.1.task task _ _)
    have : Ev E w x.1.task.slots _ _ _ := (slots_made G).ev (inferInstance : Ev E w x.1.task task _ _)
    have K : Ev E w x.1.task.candidates (sized _) _ _ :=
      Ev.wantCode (e := x.1.task.attempts + if x.1.task.slots = 0 then x.1.task.attempts else max 4 (x.1.task.attempts / 4))
    have A := (Ev.wantCode (E := E) (v := w) (e := if x.2.1 ∈ x.1.task.rounders then x.1.task.candidates else 0)).upto (N := 64) (by
      have := cands_le (hl_ok p.1); split_ifs <;> omega)
    have B := (Ev.want (E := E) (v := w) (e := x.1.task.partners x.2.1) (r := many seat 256)).fewer (partners_le p.1 _)
    apply Ev.le
    · apply (evBoth A (evBoth B (Ev.want (e := x.1.task.partyList) (r := many seat 128)))).keep
      intro u q
      generalize e : ((if x.2.1 ∈ x.1.task.rounders then x.1.task.candidates else 0), x.1.task.partners x.2.1, x.1.task.partyList) = y at q
      have : Has _ y u := ⟨q⟩
      have D : Ev E (pair w u) (y.1 + y.2.1.length) (upto (64 + 128)) _ _ := Ev.want
      have F : Ev E (pair w u) (List.range (y.1 + y.2.1.length)) (many _ _) _ _ := inferInstance
      have F : Ev E (pair w u) ((List.range (y.1 + y.2.1.length)).map fun _ => 64) (many (sized _) _) _ _ := inferInstance
      have C := (inferInstance : Ev E (pair w u) (pieces ((List.range (y.1 + y.2.1.length)).map fun _ => 64) x.2.2)
        (many (sized _) _) _ _).as (r' := many short 192) (e' := pieces (.replicate (y.1 + y.2.1.length) 64) x.2.2) fun _ g => by
          rw [List.map_const', List.length_range] at g
          exact (many_imp g fun z e _ g => sized_pack.2 ⟨(sized_pack.1 g).1, by have := pieces_short _ _ z e; omega⟩).le g.1
      exact ((cutOf_makes k).call (β := β) (x := (y, pieces (.replicate (y.1 + y.2.1.length) 64) x.2.2)) (evBoth Ev.want C)).as fun _ g => by
        subst e; exact ⟨⟨g.1.1, fun j e => (g.1.2.2 j).1 (batch_seats p.1.2.1 ▸ e)⟩, g.2⟩
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
def showsOf (t : Task G) (w : Party G → Option Bytes) (i : Party G) := showOf t i ((w i).getD [])
abbrev brief (t : Task G) : Cost.Rep (Party G → Option Bytes) := atSeats t (maybe (sized (2 ^ 17)))
theorem showsOf_makes : Makes k (2 ^ 17) (onLink (G := G) fun _ t => brief t)
    (fun x => showsOf x.1.task x.2) (fun _ x => atSeats x.1.task (showing x.1.task)) ⟨107 * 2 ^ 31, 0, 0, 101 * 2 ^ 9, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w p => ?_, ?_⟩
  · have : Has (Cost.both (hl β) (brief x.1.task)) x w := ⟨p⟩
    apply Ev.mono
    · apply evOnList (L := x.1.task.partyList) (r := fits (2 ^ 19) (showing x.1.task)) inferInstance
      intro z e
      have := evAt (E := E) (v := pair w z.w) (f := x.2) (j := z.a) (t := x.1.task) inferInstance (Ev.want (r := seat)) (Wire.olds_sub e)
      exact (showOf_makes k).call (x := (x.1, z.a, (x.2 z.a).getD [])) ((evBoth (Ev.want (r := hl β))
        (evBoth (r := seatIn x.1.task) (ev_snd ⟨z.ok, Wire.olds_sub e⟩) Safe.evCode)).as fun _ => id)
    · exact fun _ g j e => ((g.2 j).1 (batch_seats p.1.2.1 ▸ e)).1
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

def unboundOn (l : Link G) (h : ByteBlame.RoundLog G) (i : Party G) (s : List Bytes × (Party G → Bytes)) : Acts G Bool := do
  let hashes ← (l.task.partners i).mapM fun j => (·.read 0 192) <$> gLow "key" (s.2 j :: l.sid ::
    if l.task.number i < l.task.number j then [le 2 (l.task.number i), le 2 (l.task.number j)] else [le 2 (l.task.number j), le 2 (l.task.number i)])
  (fun b : Bool => decide (b ∨ hashes ≠ h.octets 1 i)) <$> fails l h i (s.1.zipIdx.map .swap)
theorem unbound_on (l : Link G) (h : ByteBlame.RoundLog G) (w : Party G → Option Bytes) (i : Party G) :
    unbound l h w i = unboundOn l h i (showsOf l.task w i) := by
  simp only [unbound, unboundOn, Link.ends, apply_ite (List.map _)]; rfl
theorem unboundOn_runs : Runs k (2 ^ 17) (onLink (G := G) fun β t => Cost.both (begun β t) (Cost.both (seatIn t) (showing t)))
    (fun x => unboundOn x.1 x.2.1 x.2.2.1 x.2.2.2) (fun _ _ => sized 2) ⟨2 ^ 32, 0, 0, 1296, 0, 192, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ δ φ x w p => ?_, ?_⟩
  · have : Has (Cost.both (hl β) (Cost.both (begun β x.1.task) (Cost.both (seatIn x.1.task) (showing x.1.task)))) x w := ⟨p⟩
    apply exLe
    · apply exBind (r := many short 128)
      · apply exMapM (evPartners p.1 Ev.want)
        intro j
        have := evKey (E := E) (v := pair w j.w) (f := x.2.2.2.2) (i := j.a) (t := x.1.task) Ev.want Ev.want
        exact exMap (exG Ev.want inferInstance (by norm_num)) fun _ => Safe.evCode
      intro y
      have : Ev E (pair w y.w) x.2.2.2.1.zipIdx (many (Cost.both short (sized (wd 64))) 64) _ _ := Ev.want
      have A : Ev E (pair w y.w) (x.2.2.2.1.zipIdx.map .swap) seedList _ _ := (inferInstance : Ev E _ (x.2.2.2.1.zipIdx.map fun z => (z.2, z.1))
        (many _ _) _ _).as fun _ g => many_mono (fun _ _ g => ⟨sized_le (by decide +kernel) g.1, g.2⟩) g g.1
      apply exMap ((fails_runs k).call (x := (x.1, x.2.1, x.2.2.1, x.2.2.2.1.zipIdx.map .swap))
        ((Ev.want (r := Cost.both (hl β) (Cost.both (begun β x.1.task) (Cost.both (seatIn x.1.task) seedList)))).as fun _ => id))
      intro b
      have := ((octets_makes k).call (E := E) (β := β) (x := (x.1.task, x.2.1, 1, x.2.2.1)) (v := pair (pair w y.w) b.w)
        ((Ev.want (e := (x.2.1, 1, x.2.2.1)) (r := Cost.both (begun β x.1.task) (Cost.both (upto 1) (seatIn x.1.task)))).as fun _ q => ⟨q.1.1, q.2⟩)).coded
      have := (Ev.want (E := E) (v := pair (pair w y.w) b.w) (e := y.a) (r := many short 128)).coded
      exact Ev.want
    · exact Programs.paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
def pairAt (t : Task G) (T : Party G → List Bytes × (Party G → Bytes)) (i j : Party G) : Option (Finset (Party G)) :=
  if i < j ∧ j ∈ t.partners i ∧ (T i).2 j ≠ (T j).2 i then some {i, j} else none
def unpairedOn (t : Task G) (T : Party G → List Bytes × (Party G → Bytes)) := t.partyList.flatMap fun i => t.partyList.filterMap (pairAt t T i)
theorem unpaired_on (t : Task G) (w : Party G → Option Bytes) : unpaired t w = unpairedOn t (showsOf t w) := by
  simp only [unpaired, unpairedOn, List.product, List.filterMap_flatMap, List.filterMap_map]; rfl
theorem pairAt_makes : Makes k (65 * 2 ^ 10) (onLink (G := G) fun _ t => Cost.both (atSeats t (showing t)) (Cost.both (seatIn t) (seatIn t)))
    (fun x => pairAt x.1.task x.2.1 x.2.2.1 x.2.2.2) (fun _ _ => maybe seatSet) ⟨73 * 2 ^ 23, 0, 0, 268, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w p => ?_, ?_⟩
  · have : Has (Cost.both (hl β) (Cost.both (atSeats x.1.task (showing x.1.task)) (Cost.both (seatIn x.1.task) (seatIn x.1.task)))) x w := ⟨p⟩
    have := evAt (E := E) (v := w) (f := x.2.1) (j := x.2.2.1) (t := x.1.task) inferInstance (Ev.want (r := seat)) p.2.2.1.2
    have := evAt (E := E) (v := w) (f := x.2.1) (j := x.2.2.2) (t := x.1.task) inferInstance (Ev.want (r := seat)) p.2.2.2.2
    have := evKey (E := E) (v := w) (f := (x.2.1 x.2.2.1).2) (i := x.2.2.2) (t := x.1.task) Ev.want Ev.want
    have := evKey (E := E) (v := w) (f := (x.2.1 x.2.2.2).2) (i := x.2.2.1) (t := x.1.task) Ev.want Ev.want
    apply Ev.le
    · apply evIte Ev.wantCode
      · intro e
        have := (((Ev.want (E := E) (v := w) (e := x.2.2.1) (r := seat)).two ((Ev.want (e := x.2.2.2) (r := seat)).two evEnd)).as
          (e' := [x.2.2.1, x.2.2.2]) (r' := many seat 2) (by
            rintro _ ⟨_, _, rfl, g, _, _, rfl, g', rfl⟩; exact .cons g (.cons g' (many_nil.2 rfl)))).rising (S := {x.2.2.1, x.2.2.2})
          (sort_eq_of (by simpa using e.1) (by simp)) (card_le_two.trans (by decide))
        exact Ev.want
      · exact fun _ => evNone
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem evOlds [Programs.Fair G] {t : Task G} (h : Ev E v t.partyList (many seat 128) c m) : Ev E v t.partyList (many (seatIn t) 128) c m :=
  h.as fun _ p => olds_in (many_mem p) Wire.olds_sub
theorem unpairedOn_makes : Makes k (67 * 2 ^ 10) (onLink (G := G) fun _ t => atSeats t (showing t))
    (fun x => unpairedOn x.1.task x.2) (fun _ x => pairsOn x.1.task.committee (2 ^ 14)) ⟨37 * 2 ^ 38, 0, 0, 17 * 2 ^ 18, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w p => ?_, ?_⟩
  · have : Has (Cost.both (hl β) (atSeats x.1.task (showing x.1.task))) x w := ⟨p⟩
    apply Ev.mono
    · apply Wire.evFlat (r' := seatSet) (j := 128) (evOlds Ev.want)
      intro i
      have := evOlds (E := E) (v := pair w i.w) (t := x.1.task) Ev.want
      have (j : Cost.Held (seatIn x.1.task)) := (pairAt_makes k).call (E := E) (β := β) (v := pair (pair w i.w) j.w) (x := (x.1, x.2, i.a, j.a))
        ((Ev.want (r := Cost.both (hl β) (Cost.both (atSeats x.1.task (showing x.1.task)) (Cost.both (seatIn x.1.task) (seatIn x.1.task))))).as fun _ => id)
      exact Ev.want
    · refine fun _ g => ⟨g, fun e he => ?_⟩
      obtain ⟨i, hi, he⟩ := List.mem_flatMap.1 he
      obtain ⟨j, hj, he⟩ := List.mem_filterMap.1 he
      unfold pairAt at he; split_ifs at he with q; cases he
      exact ⟨card_pair q.1.ne, by simpa [insert_subset_iff] using ⟨(hl_ok p.1).1 ((mem_sort _).1 hi), (hl_ok p.1).1 ((mem_sort _).1 hj)⟩⟩
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Cheaters.Ending
