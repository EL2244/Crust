import MoulinHelped.Counted.Proof.Coordinator.PackSlot
open Cost MoulinMajority MoulinHelped.ByteBlame MoulinHelped.Packed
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
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s β π : ℕ} {t : Task G} {i j : Party G}
open MoulinHelped.ByteBlame (Parts)
open MoulinHelped.Counted.Cheaters.Form MoulinHelped.Counted.Programs.Pk
open MoulinHelped.Counted.Programs.Wire (wl gotIn toldIn turn)
variable {l : Link G} {A : ℕ}

def spelt (q : Bool) (M : List Twin) : Bytes := pack [(q, M.length)] fun y => M.getD y 0
theorem spelt_eq (q : Bool) {L : List ℕ} {F F' : ℕ → Twin} (h : ∀ g ∈ L, F g = F' g) :
    (pack [(q, L.length)] fun y => F (L.getD y 0)) = spelt q (L.map F') := by
  rw [spelt, List.length_map]
  exact pack_below q fun y e => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e, h _ (List.getElem_mem e)]
theorem spelt_made : Made 1500 fun c => ∀ E A n (z : Cost.Held (Cost.both (Cost.sized (α := Bool) 2) (many twin n))), A ≤ 256 → n ≤ 16384 * A →
    Ev E z.w (spelt z.a.1 z.a.2) (Cost.sized (720896 * A + 2)) c (n * 300 + A * 1170000000 + 2200) := by
  apply Exists.intro; refine ⟨fun E A n z e e' => ?_, ?_⟩
  · have M : Ev E z.w z.a.2 (many twin n) .snd 1 := ⟨_, _, rfl, z.ok.2, le_rfl⟩
    have N := (inferInstance : Ev E z.w z.a.2.length (upto n) _ _).as (r' := upto long) (e' := z.a.2.length) fun _ u => ⟨u.1, u.2.trans (by unfold long; omega)⟩
    refine ((ev_pair (Wire.evIndex (d := 0) M (by omega)) (ev_pair (inferInstance : Ev E z.w z.a.1 _ _ _) N)).comp (e' := spelt z.a.1 z.a.2)
      fun u p => packOne_made.spec E A ⟨_, u, p⟩ e (z.ok.2.1.trans e')).le ?_
    have : n * n.size ≤ n * 23 := Nat.mul_le_mul_left _ (Nat.size_le.2 (by omega))
    ring_nf at this ⊢; omega
  · exact Sized.out.trans (by decide +kernel)
theorem evFlag (q : Bool) : Ev E v q (Cost.sized 2) (.num q.toNat) 2 := by cases q <;> exact ⟨_, _, rfl, ⟨rfl, by decide⟩, by decide⟩
theorem evSpelt (A : ℕ) (q : Bool) {L : List ℕ} {F : ℕ → Twin} {r} (h : Ev E v L (many r n) c m)
    (h' : ∀ z : Cost.Held r, z.a ∈ L → Ev E (pair v z.w) (F z.a) twin c' m') (e : n ≤ 16384 * A := by decide) (e' : A ≤ 256 := by decide) :
    Ev E v (spelt q (L.map F)) (Cost.sized (720896 * A + 2)) (.comp spelt_made.code (.pair (.num q.toNat) (Form.mapCode c c')))
      (2 + (m + n * (m' + 2 * n.size + 61) + 34) + 1 + (n * 300 + A * 1170000000 + 2200) + 1) :=
  (ev_pair (evFlag q) (evMap h h')).comp
    fun u p => spelt_made.spec E A n ⟨_, u, p⟩ e' e
theorem join_made : Made 200 fun c => ∀ E (z : Cost.Held (Cost.both (Cost.sized (α := Bytes) (2 ^ 27)) (Cost.sized (2 ^ 24)))), Ev E z.w (z.a.1 ++ z.a.2) piece c (2 ^ 30) :=
  ⟨_, fun E z => Ev.le (Ev.within Ev.wantCode (by decide +kernel)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem evTwo {x y : Bytes} (h : Ev E v x (Cost.sized a) c m) (h' : Ev E v y (Cost.sized b) c' m') (e : a ≤ 2 ^ 27 := by decide) (e' : b ≤ 2 ^ 24 := by decide) :
    Ev E v (x ++ y) piece (.comp join_made.code (.pair c c')) (m + m' + 1 + 2 ^ 30 + 1) :=
  (ev_pair (h.within e) (h'.within e')).comp fun u p => join_made.spec E ⟨_, u, p⟩
theorem handed_eq (given : Bool → Party G → Vals) : handed t n given j =
    (pack [(false, (gotAt t j n (false, false, gives t false n)).length)] fun y => given false j ((gotAt t j n (false, false, gives t false n)).getD y 0)) ++
    ((pack [(false, (gotAt t j n (true, false, gives t true n)).length)] fun y => given true j ((gotAt t j n (true, false, gives t true n)).getD y 0)) ++
    (pack [(true, (gotAt t j n (true, true, if n = 2 then (Packed.count t true).2 else 0)).length)] fun y =>
      given true j ((gotAt t j n (true, true, if n = 2 then (Packed.count t true).2 else 0)).getD y 0))) := by simp [handed, vectors]
theorem opens_le [Programs.Fair G] (ok : t.Ok) (d : Bool) : opens t d ≤ 128 := by have := length_packSeats ok d; unfold opens; omega
variable (G) in
theorem turn_forms : Forms G (9 * 2 ^ 12) (fun _ => Cost.both task (Cost.sized 2)) (fun x : Task G × Bool => (dealtTo x.1 x.2, opens x.1 x.2)) (fun _ _ => turn)
    ⟨17 * 2 ^ 25, 0, 0, 272, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun k E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    exact (ev_pair inferInstance (Ev.upto (Ev.wantCode (e := (dealtTo x.1 x.2).length - degree x.1 x.2 - 1)) (opens_le h.1.2.1 _))).le
      (paid₀ E (by decide +kernel))
  · exact Sized.out.trans (by decide +kernel)
variable (G) in
theorem got_forms : Forms G (11 * 2 ^ 12) (fun _ => Cost.both task (Cost.both seat (Cost.both (upto long) (Cost.both (Cost.sized 2) (upto long)))))
    (fun x : Task G × Party G × ℕ × Bool × ℕ => gotAt x.1 x.2.1 x.2.2.1 (x.2.2.2.1, false, x.2.2.2.2)) (fun _ x => many (upto long) x.2.2.2.2)
    ⟨19 * 2 ^ 28, 0, 0, 288, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun k E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    have A := (turn_forms G).call (E := E) (v := w) (x := (x.1, x.2.2.2.1)) Ev.want
    have B := (ev_pair A (ev_pair (ev_into (e := (Packed.width x.1, x.1.f)) (r := Cost.both (upto 128) (upto 128)))
      (ev_into (e := (x.2.1, x.2.2.1 = 2, x.2.2.2.2)) (r := Cost.both seat (Cost.both (Cost.sized 2) (upto long)))))).comp
      (e' := gotIn (dealtTo x.1 x.2.2.2.1) (opens x.1 x.2.2.2.1) (Packed.width x.1) x.1.f x.2.1 (x.2.2.1 = 2) x.2.2.2.2) fun u p => Wire.gotIn_made.spec G E ⟨_, u, p⟩
    exact ((evAs (gotAt_eq h.1.2.1 _) B).fewer (got_le _)).le (paid₀ E (by decide +kernel))
  · exact Sized.out.trans (by decide +kernel)
theorem evGot [Lends E G k β π] {d q : Bool} {o : ℕ} (N : ℕ) (h : Ev E v (t, j, n, d, o) (Cost.both task (Cost.both seat (Cost.both (upto long) (Cost.both (Cost.sized 2) (upto long))))) c m)
    (e : o ≤ N) : Ev E v (gotAt t j n (d, q, o)) (many (upto long) N) (.comp (Made.code (got_forms G)) c)
      (m + Poly.pure ⟨19 * 2 ^ 28, 0, 0, 288, 0, 0, 0, 0⟩ β π + 1) := ((got_forms G).call h).fewer ((got_le _).trans e)

abbrev Dealt (G : Setup) := (ℕ → Twin) × (Party G × ℕ → Twin) × (Party G × ℕ → Twin) × (Party G × ℕ → Twin)
abbrev dealt : Cost.Rep (Dealt G) := Cost.both (lower 128 twin) (Cost.both (table twin) (Cost.both (table twin) (table twin)))
def outAt (R : List (Dealt G)) (W : ℕ) (d : Bool) (j : Party G) (g : ℕ) : Twin := (R.map fun y => y.1 (g % W) * side d y.2 (j, g / W)).sum
def dealers (t : Task G) (y : Party G → ByteBlame.Parts G) : List (Dealt G) := t.partyList.map fun i => (fun e => (G.point i : Twin) ^ e, entries3 t i (dealOf (y i)))
theorem gives_two (h : RoundLog G) (y : Party G → ByteBlame.Parts G) (d : Bool) (g : ℕ) :
    h.gives l.task 2 (bodies l y) d j g = outAt (dealers l.task y) (Packed.width l.task) d j g := by
  rw [outAt, dealers, List.map_map, Task.partyList, (Lists.sort l.task.parties).sum, RoundLog.gives, if_pos rfl, outputs]
  exact sum_congr rfl fun i _ => congrArg _ ((body_eq _).2.2 ..)
theorem outAt_made : Made (2 ^ 11) fun c => ∀ (G : Setup) E (z : Cost.Held (Cost.both (Cost.both (many (dealt (G := G)) 128) (upto 127)) (Cost.both (Cost.both (Cost.sized 2) seat) (upto long)))),
    0 < z.a.1.2 → Ev E z.w (outAt z.a.1.1 z.a.1.2 z.a.2.1.1 z.a.2.1.2 z.a.2.2) twin c 630000 := by
  apply Exists.intro; refine ⟨fun G E z e => ?_, ?_⟩
  · have A := ev_pair (Ev.upto (N := 127) (Ev.wantCode (E := E) (v := z.w) (e := z.a.2.2 % z.a.1.2)) ((Nat.mod_lt _ e).le.trans z.ok.1.2.2))
      (Ev.wantCode (e := (z.a.2.1.2, z.a.2.2 / z.a.1.2)))
    apply Ev.le
    · apply A.keep; intro u p
      unfold outAt side; generalize z.a.2.2 % z.a.1.2 = a, (z.a.2.1.2, z.a.2.2 / z.a.1.2) = b at p
      have := varIn (varAt (x := a) 0 p.1); have := varIn (var1 (x := b) p.2)
      exact ev_dotT inferInstance (by decide) fun y _ => Ev.want
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
variable (G) in
theorem sow_forms : Forms G (3 * 2 ^ 14) (fun _ x w => Cost.both (Cost.both task seat) (Cost.both (Cost.both (Cost.sized 2) (Cost.both (Cost.sized 2) (upto 1230728))) piece) x w ∧
      x.1.1.cap.1 ≠ 2)
    (fun x : (Task G × Party G) × (Bool × Bool × ℕ) × Bytes => sown (toldAt x.1.1 x.1.2 x.2.1) x.2.1.2.1 x.2.2) (fun _ _ => table twin)
    ⟨159 * 2 ^ 30, 0, 0, 288, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun k E β π _ x w ⟨h, cap⟩ => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    have ok := h.1.1.2.1
    have A := (turn_forms G).call (E := E) (v := w) (x := (x.1.1, x.2.1.1)) Ev.want
    have D : Ev E w (Check.ceilDiv x.2.1.2.2 (Packed.width x.1.1)) (upto 615364) _ _ := Ev.upto (Ev.wantCode (e := (x.2.1.2.2 + Packed.width x.1.1 - 1) / Packed.width x.1.1))
      ((per_half (.inr (width_le ok cap).1)).trans (by have := h.2.1.2.2.2; omega))
    have B := (evAs (toldAt_eq ok x.2.1) (call1 (f := fun y : (List (Party G) × ℕ) × Party G × ℕ => toldIn y.1.1 y.1.2 y.2.1 y.2.2) (toldIn_made.spec G E)
      (ev_pair A (ev_pair (inferInstance : Ev E w x.1.2 _ _ _) D)))).fewer (b := 1230855) ((told_most ok _).trans (by have := h.2.1.2.2.2; omega))
    exact (call1 (f := fun y : List (Party G × ℕ) × Bool × Bytes => sown y.1 y.2.1 y.2.2) (sown_made.spec G E)
      (ev_pair B (Ev.want (e := (x.2.1.2.1, x.2.2)) (r := Cost.both (Cost.sized 2) piece)))).le (paid₀ E (by decide +kernel))
  · exact Sized.out.trans (by decide +kernel)
variable (G) in
theorem entries_forms : Forms G (3 * 2 ^ 16) (fun _ x w => Cost.both (Cost.both task seat) (many piece 129) x w ∧ x.1.1.cap.1 ≠ 2)
    (fun x : (Task G × Party G) × List Bytes => entries3 x.1.1 x.1.2 x.2) (fun _ _ => Cost.both (table twin) (Cost.both (table twin) (table twin)))
    ⟨15 * 2 ^ 35, 0, 0, 896, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun k E β π _ x w ⟨h, cap⟩ => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    have S {v y c m} (g : Ev E v y (Cost.both (Cost.both task seat) (Cost.both (Cost.both (Cost.sized 2) (Cost.both (Cost.sized 2) (upto 1230728))) piece)) c m)
        (e : y.1.1.cap.1 ≠ 2 := by exact cap) :
        Ev E v (sown (toldAt y.1.1 y.1.2 y.2.1) y.2.1.2.1 y.2.2) (table twin) _ _ := (sow_forms G).call (g.as fun _ q => ⟨q, e⟩)
    have A := S (v := w) (y := (x.1, (false, false, (Packed.count x.1.1 false).1), x.2.getD 0 [])) ev_into
    have B := S (v := w) (y := (x.1, (true, false, (Packed.count x.1.1 true).1), x.2.getD 1 [])) ev_into
    have C := S (v := w) (y := (x.1, (true, true, (Packed.count x.1.1 true).2), x.2.getD 2 [])) ev_into
    dsimp only at A B C
    unfold entries3
    exact (ev_pair A (ev_pair B C)).le (paid₀ E (by decide +kernel))
  · exact Sized.out.trans (by decide +kernel)
variable (G) in
theorem dealers_forms : Forms G (25 * 2 ^ 13) (onLink (G := G) fun _ t => msgs t) (fun x => dealers x.1.task x.2) (fun _ _ => many dealt 128)
    ⟨61 * 2 ^ 40, 0, 0, 29 * 2 ^ 12, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun k E β π _ x w h => ?_, ?_⟩
  · have := has_link h
    have A := evMap (r' := dealt) (g := fun i => (fun e => (G.point i : Twin) ^ e, entries3 x.1.task i (dealOf (x.2 i))))
      (olds_in (E := E) (v := w) (t := x.1.task) inferInstance) fun (i : Cost.Held (seatIn x.1.task)) _ =>
      have D := call1 (f := dealOf) (dealOf_made.spec G E)
        (((Ev.want : Ev E (pair w i.w) x.2 (msgs x.1.task) _ _).as (r' := atSeats x.1.task parted) fun _ p => p.1).atParty (ev_snd i.ok.1) i.ok.2)
      ev_pair (call1 (f := fun a : ℕ => fun e : ℕ => (a : Twin) ^ e) (powers_made.spec E) (inferInstance : Ev E _ (G.point i.a) _ _ _))
        ((entries_forms G).call (x := ((x.1.task, i.a), dealOf (x.2 i.a))) ((ev_pair ev_into D).as fun _ q => ⟨q, cap_batch h.1.2.1⟩))
    exact A.le (paid₀ E (by decide +kernel))
  · exact Sized.out.trans (by decide +kernel)
theorem evOut {R : List (Dealt G)} {W g : ℕ} {d : Bool} (h : Ev E v ((R, W), (d, j), g) (Cost.both (Cost.both (many dealt 128) (upto 127)) (Cost.both (Cost.both (Cost.sized 2) seat) (upto long))) c m)
    (e : 0 < W) : Ev E v (outAt R W d j g) twin (.comp outAt_made.code c) (m + 630000 + 1) := h.comp fun u p => outAt_made.spec G E ⟨_, u, p⟩ e
def summedAt (t : Task G) (j : Party G) (R : List (Dealt G)) (W : ℕ) : Bytes :=
  spelt false ((gotAt t j 2 (false, false, gives t false 2)).map (outAt R W false j)) ++
    spelt false ((gotAt t j 2 (true, false, gives t true 2)).map (outAt R W true j)) ++
    spelt true ((gotAt t j 2 (true, true, (Packed.count t true).2)).map (outAt R W true j))
variable (G) in
theorem summedAt_forms : Forms G (27 * 2 ^ 13) (fun _ x w => Cost.both (Cost.both task seat) (Cost.both (many dealt 128) (upto 127)) x w ∧ 0 < x.2.2)
    (fun x : (Task G × Party G) × List (Dealt G) × ℕ => summedAt x.1.1 x.1.2 x.2.1 x.2.2) (fun _ _ => piece) ⟨9 * 2 ^ 37, 0, 0, 896, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun k E β π _ x w ⟨h, W⟩ => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    have ok : x.1.1.Ok := h.1.1.2.1
    have C := gives_le ok false 2; have C' := gives_le ok true 2
    have N (v) : Ev E v 2 (upto long) _ _ := (ev_num 2 3).upto (by decide)
    have A := evSpelt (E := E) (v := w) 76 false (evGot (q := false) (t := x.1.1) (j := x.1.2) (n := 2) (d := false) (o := gives x.1.1 false 2)
      1230728 ev_into (count_le ok false).1) fun z _ => evOut (R := x.2.1) (d := false) (j := x.1.2) (g := z.a) Ev.want W
    have B := evSpelt (E := E) (v := w) 18 false (evGot (q := false) (t := x.1.1) (j := x.1.2) (n := 2) (d := true) (o := gives x.1.1 true 2)
      284826 ev_into (count_le ok true).1) fun z _ => evOut (R := x.2.1) (d := true) (j := x.1.2) (g := z.a) Ev.want W
    have D := evSpelt (E := E) (v := w) 14 true (evGot (q := true) (t := x.1.1) (j := x.1.2) (n := 2) (d := true) (o := (Packed.count x.1.1 true).2)
      214816 ev_into (count_le ok true).2) fun z _ => evOut (R := x.2.1) (d := true) (j := x.1.2) (g := z.a) Ev.want W
    unfold summedAt
    exact (evTwo (Wire.evShort (b := 2 ^ 27) (evTwo A B) (by
      simp only [spelt, List.length_append, Byte.pack_len, List.length_map, Form.size, MoulinHelped.width, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      have := got_le (t := x.1.1) (j := x.1.2) (n := 2) (false, false, gives x.1.1 false 2)
      have := got_le (t := x.1.1) (j := x.1.2) (n := 2) (true, false, gives x.1.1 true 2)
      simp only [Bool.false_eq_true, if_false, if_true] at *; omega)) D).le (paid₀ E (by decide +kernel))
  · exact Sized.out.trans (by decide +kernel)
theorem summed_eq (h : RoundLog G) (y : Party G → ByteBlame.Parts G) :
    handed l.task 2 (h.gives l.task 2 (bodies l y)) j = summedAt l.task j (dealers l.task y) (Packed.width l.task) := by
  rw [handed_eq, spelt_eq _ fun g _ => gives_two _ y false g, spelt_eq _ fun g _ => gives_two _ y true g, spelt_eq _ fun g _ => gives_two _ y true g,
    if_pos rfl, ← List.append_assoc, summedAt]
variable (G) in
theorem summed_forms : Forms G 440000 (onLink (G := G) fun β t => Cost.both (past β t) (msgs t))
    (fun x => handed x.1.task 2 ((typed x.1.task x.2.1).gives x.1.task 2 (bodies x.1 x.2.2))) (fun _ x => atSeats x.1.task piece)
    ⟨13 * 2 ^ 44, 0, 0, 29 * 2 ^ 13, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun k E β π _ x w g => ?_, ?_⟩
  · have := has_link g
    have F : Fit x.1 := fit_of g.1
    have W : 0 < Packed.width x.1.task := by have := width_le F.ok (cap_batch F.batch); omega
    have A := ((dealers_forms G).call (E := E) (v := w) (Form.evOn (x := x.2.2) g.1.2 inferInstance inferInstance)).keep
      (y := handed x.1.task 2 ((typed x.1.task x.2.1).gives x.1.task 2 (bodies x.1 x.2.2))) (r' := atSeats x.1.task piece) fun u p =>
      (evOlds (r := piece) F.batch (Ev.want (r := wl β)) fun j => evAs (summed_eq ..)
        ((summedAt_forms G).call (x := ((x.1.task, j.a), dealers x.1.task x.2.2, Packed.width x.1.task))
          ((ev_pair ev_into (ev_pair (ev_snd p).inRound Ev.want)).as fun _ q => ⟨q, W⟩))).as fun _ => only_at F.batch
    exact A.le (paid₀ E (by decide +kernel))
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Cheaters.Pack
