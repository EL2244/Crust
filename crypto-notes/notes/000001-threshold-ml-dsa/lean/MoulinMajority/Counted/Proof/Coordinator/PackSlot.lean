import MoulinMajority.Counted.Proof.Coordinator.FormHeard
import MoulinMajority.Counted.Proof.Coordinator.PackBody
import MoulinMajority.Counted.Proof.Coordinator.PackGive
import MoulinMajority.Counted.Proof.Programs.SeatRead
open Cost Moulin MoulinMajority.ByteBlame MoulinMajority.Counted.Cheaters.Form MoulinMajority.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Cheaters.Pack
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s β π : ℕ} {t : Task G} {i j : Party G}
open MoulinMajority.ByteBlame (Parts)
open MoulinMajority.Counted.Cheaters.Form MoulinMajority.Counted.Programs.Pk
open MoulinMajority.Counted.Programs.Wire (wl)
variable {l : Link G}

instance (priority := 420) [Lends E G k β π] [h : Ev E v t task c m] : Ev E v t dims (.comp (Made.code (dims_made G)) c) (m + (2 ^ 14 + 2 * π) + 1) :=
  (dims_made G).ev h
theorem olds_in [Lends E G k β π] (h : Ev E v t task c m) : Ev E v t.partyList (many (seatIn t) 128)
    (.comp (Made.code (old_made G)) c) (m + (2 ^ 11 + 1 * π) + 1) := Form.evIn inferInstance Wire.olds_sub (olds_le h.ok)

def liveBy (C : ℕ) (A : Finset ℕ) (o : ℕ) : ℕ := ((List.range C).filter (· ∉ A)).getD o 0
theorem liveBy_made : Made (2 ^ 11) fun c => ∀ E (z : Cost.Held (Cost.both (upto 64) audits)), Ev E z.w (liveBy z.a.1 z.a.2) (table (upto 63)) c (2 ^ 19) := by
  apply Exists.intro; refine ⟨fun E z => ?_, ?_⟩
  · have A : Ev E z.w ((List.range z.a.1).filter (· ∉ z.a.2)) (many (upto 64) 64) _ _ := Ev.want
    exact ((Wire.evIndex (d := 0) A (by decide)).as fun _ q o => ⟨(q o).1, by
      unfold liveBy
      rcases lt_or_ge o ((List.range z.a.1).filter (· ∉ z.a.2)).length with e | e
      · rw [List.getD_eq_getElem _ _ e]
        have := List.mem_range.1 (List.mem_of_mem_filter (List.getElem_mem e)); have := z.ok.1.2; omega
      · rw [List.getD_eq_default _ _ e]; decide⟩).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
def auditedIn (h : ByteBlame.RoundLog G) : Finset ℕ := h[2]?.elim ∅ (·.2.2.2.audited)
theorem lives_eq (h : ByteBlame.RoundLog G) : lives t (typed t h) = liveBy t.candidates (auditedIn h) := by
  unfold lives typed auditedIn; rw [List.getElem?_map]; cases h[2]? <;> rfl
variable (G) in
theorem lives_forms : Forms G (2 ^ 13) (onLink (G := G) past) (fun x => lives x.1.task (typed x.1.task x.2)) (fun _ _ => table (upto 63))
    ⟨2 ^ 20, 0, 0, 2, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun k E β π _ x w h => ?_, ?_⟩
  · have := has_link h
    have N (v) : Ev E v (∅ : Finset ℕ) audits (.num 0) 1 := Ev.blank
    have A : Ev E w (auditedIn x.2) audits _ _ := ev_into (e := x.2[2]?.elim ∅ (·.2.2.2.audited))
    exact (evAs (lives_eq _) (call2 (f := liveBy) (liveBy_made.spec E) (inferInstance : Ev E w x.1.task.candidates _ _ _) A)).le (paid₀ E (by decide +kernel))
  · exact Sized.out.trans (by decide +kernel)

def laneBy (N : List (Party G × ℕ)) (p : Party G × ℕ) : (ℕ → Twin) × (ℕ → Twin) := (fun s => weightOn N p (slotAt s), fun e => (p.2 : Twin) ^ e)
theorem powers_made : Made (2 ^ 11) fun c => ∀ E (z : Cost.Held (Cost.sized (α := ℕ) 32)), Ev E z.w (fun e : ℕ => (z.a : Twin) ^ e) (lower 128 twin) c (2 ^ 25 + 2 ^ 14) :=
  ⟨_, fun E z => (ev_lower (ev_upto (N := 128) (by decide)) fun e q => call2 (f := fun a b : ℕ => (a : Twin) ^ b) (powT.spec E) (ev_id z.ok).inRound
    ((ev_snd e.ok).as (r' := Cost.sized 8) fun _ u => ⟨u.1, u.1 ▸ size_le_of_lt q⟩)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem laneBy_made : Made (2 ^ 13) fun c => ∀ (G : Setup) E (z : Cost.Held (Cost.both (many (node (ι := Party G)) 256) node)),
    Ev E z.w (laneBy z.a.1 z.a.2) (Cost.both (lower 64 twin) (lower 128 twin)) c (2 ^ 31 + 2 ^ 26) :=
  ⟨_, fun G E z => (ev_pair (ev_lower (ev_upto (N := 64) (by decide)) fun s _ =>
    call1 (f := fun y : List (Party G × ℕ) × (Party G × ℕ) × ℕ => weightOn y.1 y.2.1 y.2.2) (weight_made.spec _ E)
      (ev_into (e := (z.a.1, z.a.2, slotAt s.a)) (r := Cost.both (many node 256) (Cost.both node (Cost.sized 32)))))
    (call1 (f := fun a : ℕ => fun e : ℕ => (a : Twin) ^ e) (powers_made.spec E) (inferInstance : Ev E z.w z.a.2.2 _ _ _))).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
def coverTold (t : Task G) (h : ByteBlame.RoundLog G) (i : Party G) : Vals := h[1]?.elim 0 fun y => toldOf t (y.2.1 i)
theorem lanes_eq (h : ByteBlame.RoundLog G) (x : Party G → Vals) : lanes t x (told (typed t h)) = t.partyList.map fun i =>
    (fun y : (ℕ → Twin) × (ℕ → Twin) => (y.1, y.2, x i, coverTold t h i)) (laneBy (t.partyList.map fun a => (a, G.point a)) (i, G.point i)) := by
  refine List.map_congr_left fun i _ => Prod.ext (funext fun s => weight_eq (Lists.sort t.parties) ..) (Prod.ext rfl (Prod.ext rfl ?_))
  unfold told typed coverTold; rw [List.getElem?_map]; cases h[1]?; exacts [rfl, (body_eq _).1]
def slotsBy (t : Task G) (h : ByteBlame.RoundLog G) (x : Party G → Vals) (n : ℕ) : ℕ → Fp :=
  below (t.slots * openedIn t n) (reads t (lanes t x (told (typed t h))) (lives t (typed t h)) n)
theorem slots_eq (h : ByteBlame.RoundLog G) (y : Party G → Message G) : slots t (typed t h) n y = slotsBy t h (fun i => (y i).covered) n :=
  congrArg (below _) (funext fun _ => read_eq ..)
variable (G) in
theorem slots_forms : Forms G (2 ^ 17) (onLink (G := G) fun β t => Cost.both (past β t) (Cost.both (atSeats t Programs.vals) (upto long)))
    (fun x => slotsBy x.1.task x.2.1 x.2.2.1 x.2.2.2) (fun _ _ => table fp) ⟨2 ^ 45 + 2 ^ 44, 0, 0, 2 ^ 10, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun k E β π _ x w h => ?_, ?_⟩
  · beta_reduce
    have := has_link h
    have O := olds_in (E := E) (v := w) (t := x.1.task) inferInstance
    have N : Ev E w (x.1.task.partyList.map fun a => (a, G.point a)) (many node 256) _ _ := ev_into
    have L : Ev E w (lanes x.1.task x.2.2.1 (told (typed x.1.task x.2.1))) (many lane 128) _ _ := evAs (lanes_eq ..) (N.keep fun u p =>
      evMap O.inRound fun i _ => Byte.ev_let (f := fun y : (ℕ → Twin) × (ℕ → Twin) => (y.1, y.2, x.2.2.1 i.a, coverTold x.1.task x.2.1 i.a))
        (call2 (f := laneBy) (laneBy_made.spec G E) (ev_snd p).inRound (ev_into (e := (i.a, G.point i.a)) (r := node))) fun y =>
          ev_pair Ev.want (ev_pair Ev.want (ev_pair Ev.want (ev_into (e := x.2.1[1]?.elim 0 fun z => toldOf x.1.task (z.2.1 i.a))))))
    have V := (lives_forms G).call (E := E) (v := w) (Form.evOn (x := x.2.1) h.1.2 inferInstance inferInstance)
    unfold slotsBy
    generalize lanes _ _ _ = a, lives _ _ = b at L V
    exact (call1 (f := fun z : Task G × List Lane × (ℕ → ℕ) × ℕ => below (z.1.slots * openedIn z.1 z.2.2.2) (reads z.1 z.2.1 z.2.2.1 z.2.2.2))
      (reads_made.spec G E) (ev_pair (Ev.want (e := x.1.task) (r := dims)) (ev_pair L (ev_pair V (inferInstance : Ev E w x.2.2.2 _ _ _))))).le
      (paid₀ E (by decide +kernel))
  · exact Sized.out.trans (by decide +kernel)
variable (G) in
theorem shown_forms : Forms G (2 ^ 14) (onLink (G := G) fun _ t => msgs t) (fun x i => shownOf x.1.task (x.2 i)) (fun _ x => atSeats x.1.task Programs.vals)
    ⟨2 ^ 42 + 2 ^ 41 + 2 ^ 38, 0, 0, 2 ^ 9, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun k E β π _ x w h => ?_, ?_⟩
  · have := has_link h
    exact ((evOlds (r := Programs.vals) h.1.2.1 (Ev.want (E := E) (v := w) (r := wl β)) fun z => Ev.want (e := shownOf x.1.task (x.2 z.a))).as
      fun _ => only_at h.1.2.1).le (paid₀ E (by decide +kernel))
  · exact Sized.out.trans (by decide +kernel)
def slotsOf (l : Link G) (h : ByteBlame.RoundLog G) (y : Party G → ByteBlame.Parts G) (n : ℕ) : ℕ → Fp := slots l.task (typed l.task h) n (bodies l y)
abbrev slotsFee : Programs.Poly := ⟨2 ^ 46, 0, 0, 2 ^ 11, 0, 0, 0, 0⟩
variable (G) in
theorem slotsOf_forms : Forms G (2 ^ 17 + 2 ^ 15) (onLink (G := G) fun β t => Cost.both (past β t) (Cost.both (msgs t) (upto long)))
    (fun x => slotsOf x.1 x.2.1 x.2.2.1 x.2.2.2) (fun _ _ => table fp) slotsFee := by
  apply Exists.intro; refine ⟨fun k E β π _ x w h => ?_, ?_⟩
  · have := has_link h
    have e : slotsOf x.1 x.2.1 x.2.2.1 x.2.2.2 = slotsBy x.1.task x.2.1 (fun i => shownOf x.1.task (x.2.2.1 i)) x.2.2.2 :=
      (slots_eq ..).trans (congrArg (slotsBy _ _ · _) (funext fun i => (body_eq _).2.1))
    exact (evAs e ((slots_forms G).call (Form.evOn (x := (x.2.1, fun i => shownOf x.1.task (x.2.2.1 i), x.2.2.2)) h.1.2 inferInstance (ev_pair inferInstance
      (ev_pair ((shown_forms G).call (Form.evOn (x := x.2.2.1) h.1.2 inferInstance inferInstance)) inferInstance))))).le (paid₀ E (by decide +kernel))
  · exact Sized.out.trans (by decide +kernel)

def AllSquares (N : ℕ) (V : ℕ → Fp) : Prop := ∀ x < N, ¬ V x = 0 ∧ IsSquare (V x)
theorem squares_eq (h : ByteBlame.RoundLog G) (y : Party G → ByteBlame.Parts G) : Squares l h y ↔ AllSquares (l.task.slots * openedIn l.task 3) (slotsOf l h y 3) := by
  have e : openedIn l.task 3 = roots l.task := by simp [openedIn, ahead, zeroed]
  refine ⟨fun q x u => ?_, fun q g u s u' => ?_⟩
  · have p : 0 < l.task.slots := Nat.pos_of_ne_zero fun g => by simp [g] at u
    rw [slotsOf, slots, below, if_pos u]
    exact q _ (e ▸ Nat.div_lt_of_lt_mul u) _ (Nat.mod_lt _ p)
  · rw [← slots_at (e ▸ u) u']; exact q _ (by rw [e]; nlinarith)
theorem allSquares_made : Made (2 ^ 10) fun c => ∀ E (z : Cost.Held (Cost.both (upto 2534408) (table fp))), Ev E z.w (AllSquares z.a.1 z.a.2) (Cost.sized 2) c (2 ^ 41 + 2 ^ 39) :=
  ⟨_, fun E z => Ev.le (by unfold AllSquares; exact Ev.want) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
variable (G) in
theorem squares_forms : Forms G (2 ^ 18) (onLink (G := G) fun β t => Cost.both (past β t) (msgs t)) (fun x => Squares x.1 x.2.1 x.2.2)
    (fun _ _ => Cost.sized 2) squaresFee := by
  apply Exists.intro; refine ⟨fun k E β π _ x w h => ?_, ?_⟩
  · have := has_link h
    have A := (slotsOf_forms G).call (E := E) (v := w) (Form.evOn (x := (x.2.1, x.2.2, 3)) h.1.2 inferInstance
      (ev_pair inferInstance (ev_pair inferInstance ((ev_num 3 3).upto (by decide)))))
    exact ((call2 (f := AllSquares) (allSquares_made.spec E) (Ev.upto Ev.wantCode (shown_all (fit_of h.1).ok 3)) A).test (squares_eq ..).symm).le
      (paid₀ E (by decide +kernel))
  · exact Sized.out.trans (by decide +kernel)
theorem pack_below (q : Bool) {x y : Vals} (h : ∀ i < n, x i = y i) : pack [(q, n)] x = pack [(q, n)] y := by
  simp only [pack]; congr 2; exact sum_congr rfl fun i e => by rw [h i (mem_range.1 e)]
theorem clear_eq (h : ByteBlame.RoundLog G) (y : Party G → ByteBlame.Parts G) :
    clearWord l h y = pack [(false, l.task.slots * openedIn l.task 11)] (below 32768 (ofP (slotsOf l h y 11))) ∨ 32768 < l.task.slots * openedIn l.task 11 :=
  (lt_or_ge 32768 _).symm.imp_left fun q => pack_below _ fun i e => by
    rw [below, if_pos (e.trans_le q), ofP, slotsOf, slots, below, if_pos e]; rfl
variable (G) in
theorem clear_forms : Forms G (2 ^ 18) (onLink (G := G) fun β t => Cost.both (past β t) (msgs t)) (fun x => clearWord x.1 x.2.1 x.2.2)
    (fun _ _ => Cost.sized (2 ^ 21)) ⟨2 ^ 46 + 2 ^ 32, 0, 0, 2 ^ 12, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun k E β π _ x w h => ?_, ?_⟩
  · have := has_link h
    have e := clear_le (fit_of h.1).ok
    have A := (slotsOf_forms G).call (E := E) (v := w) (Form.evOn (x := (x.2.1, x.2.2, 11)) h.1.2 inferInstance
      (ev_pair inferInstance (ev_pair inferInstance ((ev_num 11 5).upto (by decide)))))
    have B := A.once (f := fun y => below 32768 (ofP y)) (r' := table twin) fun z => ev_table (ev_upto (N := 32768) (by decide))
      (fun i e => evAs (y := (z.a i.a, 0)) (if_pos e) ev_into) fun i e => by rw [below, if_neg (not_lt.2 e)]; exact Blank.out
    have C := (ev_pair B (ev_pair (Ev.want (e := false) (r := Cost.sized 2)) (Ev.upto (N := long) (Ev.wantCode (e := x.1.task.slots * openedIn x.1.task 11))
      (e.trans (by decide))))).comp (e' := pack [(false, x.1.task.slots * openedIn x.1.task 11)] (below 32768 (ofP (slotsOf x.1 x.2.1 x.2.2 11))))
      fun u p => packOne_made.spec E 2 ⟨_, u, p⟩ (by decide) (e.trans (by decide))
    exact (evAs ((clear_eq ..).resolve_right (by omega)) (C.within (by decide))).le (paid₀ E (by decide +kernel))
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Cheaters.Pack
