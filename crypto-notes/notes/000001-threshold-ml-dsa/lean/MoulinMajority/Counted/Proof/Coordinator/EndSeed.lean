import MoulinMajority.Counted.Proof.Coordinator.EndDefs
import MoulinMajority.Counted.Proof.Coordinator.EndRep
import MoulinMajority.Counted.Proof.Coordinator.FormStub
import MoulinMajority.Counted.Proof.Programs.BackThin
open Cost MoulinMajority.ByteBlame MoulinMajority.Counted.Programs
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Cheaters.Ending
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open MoulinMajority.ByteBlame (Parts)
open Moulin.Engine (nth)
open MoulinMajority.Counted.Programs.Safe (exLe exMap exMapM exAs exIte exPure exBind evAt evLe evCode noPair_made size_lit)
variable {G : Setup} {k : Kit G} {X Y : Type} {E : Library} {δ : ENNReal} {φ : Fees} {v w : Val} {c c' : Code} {a b m m' n s β π ρ : ℕ}

instance {r : ℕ → Cost.Rep X} {f r' P} {H : Runs (Y := Y) k s r f r' P} : Sized (Made.code H) s := ⟨H.choose_spec.2⟩
instance {r : ℕ → Cost.Rep X} {f r' P} {H : Makes (Y := Y) k s r f r' P} : Sized (Made.code H) s := ⟨H.choose_spec.2⟩
abbrev short : Cost.Rep Bytes := sized 1538
def seatIn (t : Task G) : Cost.Rep (Party G) := fun j w => seat j w ∧ j ∈ seats t
instance (priority := 430) {t : Task G} {j : Party G} [h : Ev E v j (seatIn t) c m] : Ev E v j (sized 257) c m := h.as fun _ p => p.1
instance (priority := 430) {l : Link G} [h : Ev E v l (hl β) c m] : Ev E v l (Wire.wl β) c m := h.as fun _ p => p.1
theorem olds_in [Fair G] {t : Task G} {s : List (Party G)} (h : many (fun x u => seat x u ∧ x ∈ s) n s w) (e : s ⊆ seats t) :
    many (seatIn t) n s w := many_mono (fun _ _ p => ⟨p.1, e p.2⟩) h h.1
theorem evWith {x : X} {y : Y} {r r'} (h : Ev E v x r c m) (h' : Ev E v x r c m → Ev E v y r' c' m') : Ev E v y r' c' m' := h' h
theorem evOr {o : Option X} {r : Cost.Rep X} {r' : Cost.Rep Y} {d : Y} {f : X → Y} {c'' m''} (h : Ev E v o (maybe r) c m) (h' : Ev E v d r' c' m')
    (h'' : ∀ z : Cost.Held r, Ev E (pair v z.w) (f z.a) r' c'' m'') : Ev E v (o.elim d f) r' (onSome c c' c'') (m + max m' m'' + 11) :=
  Ev.caseOption (·.elim d f) h h' h''
theorem evMsg {t : Task G} {f : Party G → ByteBlame.Parts G} {j : Party G} (h : Ev E v f (msgs t) c m) (h' : Ev E v j (seatIn t) c' m') :
    Ev E v (f j) parted (ap .get c c') (m + m' + 1 + 2 * 257 + 1) :=
  let ⟨_, _, _, p, _⟩ := h'.out; evAt (h.as fun _ p => p.1) (h'.as fun _ p => p.1) p.2
variable (k)

theorem octets_makes : Makes k (2 ^ 11) (fun β (x : Task G × ByteBlame.RoundLog G × ℕ × Party G) w =>
    Cost.both (past β x.1) (Cost.both (upto 1) (seatIn x.1)) x.2 w) (fun x => x.2.1.octets x.2.2.1 x.2.2.2) (fun _ _ => many short 129)
    ⟨2 ^ 12, 0, 0, 0, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ ⟨t, x⟩ w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    apply Ev.le
    · apply evOr (inferInstance : Ev E w x.1[x.2.1]? _ _ _) evNil
      intro z
      have := evMsg (E := E) (v := pair w z.w) (f := z.a.2.1) (j := x.2.2) (t := t) Ev.want Ev.want
      exact Ev.want
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem nonce_makes : Makes k (2 ^ 11) (fun β (x : Task G × ByteBlame.RoundLog G × Party G) w => Cost.both (begun β x.1) (seatIn x.1) x.2 w)
    (fun x => nonceOf x.2.1 x.2.2) (fun _ _ => short) ⟨2 ^ 12, 0, 0, 0, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ ⟨t, x⟩ w p => ?_, ?_⟩
  · have : Has (Cost.both (past β t) (seatIn t)) x w := ⟨p.1.1, p.2⟩
    apply Ev.le
    · apply Ev.as (r := piece) (e := nonceOf x.1 x.2)
      · apply evOr (inferInstance : Ev E w x.1[0]? _ _ _) evCode
        intro z
        have := (evMsg (E := E) (v := pair w z.w) (f := z.a.2.1) (j := x.2) (t := t) Ev.want Ev.want).as
          (r' := many (Cost.both field (many piece 129)) 4) fun _ p => p.1
        apply evOr inferInstance evCode
        intro y
        rw [List.headD_eq_getD]
        exact evCode
      · refine fun u q => sized_pack.2 ⟨(sized_pack.1 q).1, ?_⟩
        obtain ⟨h, i⟩ := x
        have F : First h := p.1.2
        dsimp only; unfold nonceOf
        rcases e : h[0]? with _ | y
        · simp
        rcases e' : (y.2.1 i)[0]? with _ | x
        · simp [e']
        obtain ⟨u, q⟩ := held_of_many p.1.1 y (List.mem_of_getElem? e)
        have := (q.2.1.1 i p.2.2).2 x (List.mem_of_getElem? e') (by rw [F y e i x e']; simp)
        simp only [Option.elim_some, e']
        rcases e'' : x.2 with _ | ⟨z, s⟩
        · simp
        · have := this z (by simp [e'']); simp only [List.headD_cons]; omega
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

abbrev seedList : Cost.Rep (List (ℕ × Bytes)) := many (Cost.both (sized 8) short) 64
def failsOn (x : Bytes × ℕ × List Bytes × List (ℕ × Bytes)) : Acts G Bool := x.2.2.2.anyM fun y =>
  (fun s => decide (s.read 0 192 ≠ x.2.2.1.getD y.1 [])) <$> gLow "seed" [y.2, x.1, le 2 x.2.1, le 2 y.1]
theorem failsOn_runs : Runs k (2 ^ 12) (fun _ => Cost.both short (Cost.both (upto 256) (Cost.both (many short 129) seedList))) (failsOn (G := G))
    (fun _ _ => sized 2) ⟨2 ^ 30 + 2 ^ 23, 0, 0, 0, 0, 64, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ δ φ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    apply exLe
    · apply exAnyM inferInstance
      intro z
      apply exMap (exG Ev.want inferInstance (by norm_num))
      exact fun u => Ev.want
    · exact Programs.paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem fails_runs : Runs k (2 ^ 14) (onLink (G := G) fun β t => Cost.both (begun β t) (Cost.both (seatIn t) seedList))
    (fun x => fails x.1 x.2.1 x.2.2.1 x.2.2.2) (fun _ _ => sized 2) ⟨2 ^ 30 + 2 ^ 24, 0, 0, 2, 0, 64, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ δ φ x w p => ?_, ?_⟩
  · have : Has (Cost.both (hl β) (Cost.both (begun β x.1.task) (Cost.both (seatIn x.1.task) seedList))) x w := ⟨p⟩
    apply exLe
    · apply (failsOn_runs k).call (x := (nonceOf x.2.1 x.2.2.1, x.1.task.number x.2.2.1, x.2.1.octets 0 x.2.2.1, x.2.2.2))
      have := (nonce_makes k).call (E := E) (β := β) (x := (x.1.task, x.2.1, x.2.2.1)) (v := w) ((Ev.want (e := (x.2.1, x.2.2.1))
        (r := Cost.both (begun β x.1.task) (seatIn x.1.task))).as fun _ => id)
      have := (octets_makes k).call (E := E) (β := β) (x := (x.1.task, x.2.1, 0, x.2.2.1)) (v := w) ((Ev.want (e := (x.2.1, 0, x.2.2.1))
        (r := Cost.both (begun β x.1.task) (Cost.both (upto 0) (seatIn x.1.task)))).as fun _ q => ⟨q.1.1, ⟨q.2.1.1, zero_le_one⟩, q.2.2⟩)
      exact Ev.want
    · exact Programs.paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem dithers_runs : Runs k (2 ^ 17) (fun β => Cost.both (hl (G := G) β) (Cost.both seat (Cost.both (sized 8) short)))
    (fun x => dithers x.1 x.2.1 x.2.2.1 x.2.2.2) (fun _ _ => pairs 70) ⟨45 * 2 ^ 28, 0, 0, 17, 0, 8, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ δ φ x w p => ?_, ?_⟩
  · have : Has _ x w := ⟨p⟩
    apply exLe
    · apply exIte Ev.wantCode (fun _ => exPure (noPair_made.spec E w))
      intro _
      apply exMap (Ex.each (N := 8) (s := fun _ => stream) (e := ⟨rfl⟩) (h := fun i => exG Ev.want inferInstance (by norm_num)))
      exact fun u => Ev.want
    · exact Programs.paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem seedsOf_makes : Makes k (2 ^ 12) (onLink (G := G) fun _ t => Cost.both (msgs t) (seatIn t)) (fun x => seedsOf x.1 x.2.1 x.2.2)
    (fun _ _ => seedList) ⟨2 ^ 18, 0, 0, 0, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w p => ?_, ?_⟩
  · have : Has (Cost.both (hl β) (Cost.both (msgs x.1.task) (seatIn x.1.task))) x w := ⟨p⟩
    apply Ev.le
    · have A : Ev E w x.2.1 (atSeats x.1.task parted) _ _ := (Ev.want (r := msgs x.1.task)).as fun _ p => p.1
      have := evAt A (Ev.want (e := x.2.2) (r := seat)) p.2.2.2
      have B : Ev E w x.1.audited audits _ _ := (Ev.want (r := picked)).as fun _ => id
      have : Ev E w (x.1.audited.sort (· ≤ ·)) (many (sized 8) 64) _ _ := (Ev.want (r := many (upto 63) 64)).into'
      exact Ev.want (e := (x.1.audited.sort (· ≤ ·)).zip (x.2.1 x.2.2).octets)
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem rounders_in [Fair G] {t : Task G} (h : Ev E v t.rounders seatSet c m) (e : t.Ok) :
    Ev E v (t.rounders.sort (· ≤ ·)) (many (seatIn t) 127) c m := (evSort (h := h)).as fun _ p =>
  (olds_in (many_mem p) Wire.rounders_sub).le (by rw [sort_rounders]; have := task_f e; simp; omega)
theorem on_home [Fair G] {t : Task G} {s s' : List (Party G)} (e : t.Ok) (h : many (fun x u => seatIn t x u ∧ x ∈ s') n s w)
    (hs : ∀ j ∈ s', j ∈ t.parties) (hn : n ≤ 128) : seatsOn t.committee 128 s w :=
  ⟨many_mono (fun _ _ p => sized_le (by decide) p.1.1) h (h.1.trans hn), fun j g => let ⟨_, p⟩ := held_of_many h j g; e.1 (hs j p.2)⟩
theorem hl_ok {l : Link G} (h : hl β l w) : l.task.Ok := (Wire.wl.fine h.1).ok
theorem seedNames_done : Runs k (2 ^ 16) (onLink (G := G) fun β t => Cost.both (begun β t) (msgs t))
    (fun x => seedNames x.1 x.2.1 x.2.2) (fun _ x => seatsOn x.1.task.committee 128) namesFee := by
  apply Exists.intro; refine ⟨fun E β π _ δ φ x w p => ?_, ?_⟩
  · have : Has (Cost.both (hl β) (Cost.both (begun β x.1.task) (msgs x.1.task))) x w := ⟨p⟩
    apply Ex.mono
    · apply exFilterM (rounders_in Ev.want (hl_ok p.1))
      intro z _
      have := (seedsOf_makes k).call (E := E) (x := (x.1, x.2.2, z.a)) (v := pair w z.w)
        ((Ev.want (r := Cost.both (hl β) (Cost.both (msgs x.1.task) (seatIn x.1.task)))).as fun _ => id)
      exact (fails_runs k).call (x := (x.1, x.2.1, z.a, seedsOf x.1 x.2.2 z.a))
        ((Ev.want (r := Cost.both (hl β) (Cost.both (begun β x.1.task) (Cost.both (seatIn x.1.task) seedList)))).as fun _ => id)
    · exact fun _ _ q => on_home (hl_ok p.1) q (fun j g => rounders_sub _ ((mem_sort _).1 g)) (by decide)
    · exact Programs.paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem seedDithers_done : Runs k (2 ^ 18) (onLink (G := G) fun _ t => msgs t)
    (fun x => seedDithers x.1 x.2) (fun _ _ => Cheaters.shown) dithersFee := by
  apply Exists.intro; refine ⟨fun E β π _ δ φ x w p => ?_, ?_⟩
  · have : Has (Cost.both (hl β) (msgs x.1.task)) x w := ⟨p⟩
    apply Ex.mono
    · apply exMapM (r' := Cost.both (seatIn x.1.task) (many (Cost.both (sized 8) (pairs 70)) 64)) (rounders_in Ev.want (hl_ok p.1))
      intro z
      have A := (seedsOf_makes k).call (E := E) (x := (x.1, x.2, z.a)) (v := pair w z.w)
        ((Ev.want (r := Cost.both (hl β) (Cost.both (msgs x.1.task) (seatIn x.1.task)))).as fun _ => id)
      exact exMap (exMapM (r' := Cost.both (sized 8) (pairs 70)) A fun y => exMap ((dithers_runs k).call (x := (x.1, z.a, y.a.1, y.a.2))
        ((Ev.want (r := Cost.both (hl β) (Cost.both (seatIn x.1.task) (Cost.both (sized 8) short)))).as fun _ g => ⟨g.1, g.2.1.1, g.2.2⟩)) fun _ => Ev.want)
        fun _ => Ev.want
    · exact fun _ _ q => many_mono (fun _ _ g => ⟨sized_le (by decide) g.1.1,
        many_mono (fun _ _ g => ⟨sized_le (by decide) g.1, g.2⟩) g.2 (g.2.1.trans (by decide))⟩) q (q.1.trans (by decide))
    · exact Programs.paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Cheaters.Ending
