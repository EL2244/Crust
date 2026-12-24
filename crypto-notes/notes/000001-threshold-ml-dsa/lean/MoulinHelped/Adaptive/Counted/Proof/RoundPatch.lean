import Moulin.Counted.PhiState
import MoulinHelped.Adaptive.Counted.Proof.PlanBank
import MoulinHelped.Adaptive.Counted.Proof.RoundLink
/-! # The patch of a round at a fall -/
open Common Cost Moulin Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinMajority MoulinHelped Cost.Val Common Simulator Safe
open Cost.Data (code)
open Moulin.Engine (nth)
open Stored (Note up)
open scoped ENNReal
variable {G : Setup} (k : Kit G)

/-- The own part of the run that formed the message of party i on d, with the step that it sent. -/
def spoken (β : ℕ) (d : Transcript G) (i : Party G) : Cost.Rep (OnlineRun G × Outgoing G OutputShares) := fun y w =>
  y.1.transcript = d ∧ Cost.both cnt keep y.1.own w.fst ∧ ∃ c, spokeAt β d i (c, y.2) w.snd
theorem sender_made : Made (2 ^ 17) fun c => ∀ E β π [Lends E G k β π] (z : Stand G × Stored.Side G) d (i : Party G) wl wc, lates β z.1.s.runs wl →
    sideCell β d (cellOf z.2 d) wc → Ev E (pair (pair wl wc) (code i)) (Stored.sender z d i) (maybe (spoken β d i)) c (46 * 2 ^ 33 + π) :=
  ⟨_, fun E β π _ z d i wl wc hl hc => by
    refine (Ev.caseOption (fun o => o.bind fun y => z.1.s.runs[y.1]?.map fun a => ({ a with transcript := d }, y.2))
      (cell_spoke (fetch (v := pair (pair wl wc) (code i)) hc) (ev_snd (r := seat) ⟨rfl, seat_size i⟩)) evNone fun y =>
      Ev.caseOption (Option.map fun a : OnlineRun G => ({ a with transcript := d }, y.a.2)) (use2 (fetch hl) ((ev_snd y.ok).place 0 fun _ p => p.1)
        ((lateAt_made k).spec E β π _ z.1.s.runs y.a.1)) evNone fun a =>
        have := ev_snd (E := E) (v := pair (pair (pair wl wc) (code i)) y.w) a.ok
        (((ev a.a.own).two (fetch y.ok)).as (r' := spoken β d i) fun _ ⟨_, _, e, p, q⟩ => e ▸ ⟨rfl, p, _, q⟩).some).le ?_
    omega, Sized.out.trans (by decide +kernel)⟩
theorem reflag_made : Made (2 ^ 8) fun c => ∀ E β π [Lends E G k β π] n (z : Stand G) (j : Party G) wz, stand β n z wz →
    Ev E (pair (code j) wz) z.s (@state G β (Bad.of (insert j z.fallen)) n) c (2 ^ 10) :=
  ⟨_, fun E β π _ n z j wz hz => by
    have Z := ev_snd (E := E) (v := code j) hz
    have F : Ev E (pair (code j) wz) (@Setup.corrupt (Bad.of (insert j z.fallen)) G) flags _ _ :=
      (table.put (f := (· ∈ z.fallen)) (f' := (· ∈ insert j z.fallen)) ((stand_flags Z).as fun _ => id) (fetch (r := seat) ⟨rfl, seat_size j⟩)
        (ev_true trivial) (by simp) fun i e => by simp [e]).as fun _ p => mem_fallen.symm ▸ p
    let _ := Bad.of z.fallen
    have S := stand_state Z
    exact (@ev_state G β E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Bad.of (insert j z.fallen)) z.s n hz.2.1.1.1 hz.2.1.1.2 (ev z.s.runs) (ev z.s.tags) (ev z.s.stored)
      (ev z.s.reports) (ev z.s.sessions) F _ _ (ev z.s.fast) le_rfl le_rfl).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem allSpoke_made (G : Setup) : Made (2 ^ 8) fun c => ∀ E [Fair G] β d (y : Stored.Side G) H wH wc, seatSet H wH → sideCell β d (cellOf y d) wc →
    Ev E (pair wH wc) (∀ i ∈ H, (y.spoke d i).isSome) (sized 2) c (2 ^ 18) :=
  ⟨_, fun E _ β d y H wH wc hH hc => by
    have : Has _ H wH := ⟨hH⟩
    have (i : Held seat) : Ev E (pair (pair wH wc) i.w) (y.spoke d i.a).isSome (sized 2) _ _ :=
      have : Ev E (pair (pair wH wc) i.w) (y.spoke d i.a) _ _ _ := cell_spoke (x := cellOf y d) (Ev.soFar hc) (ev_snd i.ok); ev _
    exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
/-- The tables with their cell for d. -/
abbrev celled (β : ℕ) (d : Transcript G) : Cost.Rep (Stored.Side G) := fun y => Cost.both (aside β) (sideCell β d) (y, cellOf y d)
theorem wanted_made (hC : Closing k) : Made (2 ^ 24 + 2 ^ 21) fun c => ∀ E β π [Lends E G k β π] δ φ n (z : Stand G × Stored.Side G) (j h : Party G) d H pads
    wz wd wH wp, n < 2 ^ 299 → standing β n z wz → digest β d wd → seatSet H wH → vals pads wp → j ∈ d.task.signers → H ⊆ d.task.signers →
    Cost.Ex E δ (notePort β φ) (pair (pair (pair (code j) wz) (pair wd (code h))) (pair wH wp)) (wanted j h z d H pads) (Cost.both vals (celled β d)) c
      (105 * 2 ^ 38 + 720 * π + if Stored.sender z d j = none ∧ ∀ i ∈ H, (z.2.spoke d i).isSome then shutFee π φ else 0) := by
  obtain ⟨cC, hC, sC⟩ := hC
  have : Sized cC (2 ^ 24) := ⟨sC⟩
  exact ⟨_, fun E β π L δ φ n z j h d H pads wz wd wH wp hn hz hd hH hp hj e => by
    generalize hv : pair (pair (pair (code j) wz) (pair wd (code h))) (pair wH wp) = v
    have at' {α} {r : Cost.Rep α} {x u c n} (p : r x u) [Inside (pair (pair (pair (code j) wz) (pair wd (code h))) (pair wH wp)) u c n] :
      Ev E v x r c n := hv ▸ fetch p
    have Z := at' hz; have D := at' hd; have S := at' hH
    have J := at' (r := seat) (x := j) ⟨rfl, seat_size j⟩; have I := at' (r := seat) (x := h) ⟨rfl, seat_size h⟩
    have Z₁ := Z.place (y := z.1) 0 fun _ p => p.1
    have N : Ev E v z.2 (aside β) _ _ := Z.comp fun _ p => evAt .snd p.2 rfl
    let cell := Held fun _ : Unit => sideCell β d (cellOf z.2 d)
    have same (u : cell) : Ev E (pair v u.w) z.2 (celled β d) _ _ := (ev_pair N.inRound (ev_snd (r := sideCell β d) u.ok)).as fun _ => id
    have idle (u : cell) := ev_pair (at' hp).inRound (same u)
    have who (u : cell) {i : Party G} {c m} (g : Ev E v i seat c m) := use2 ((((stand_state Z₁).place (r' := lates β) 0 fun _ p => p.2.1).inRound).two
      (ev_snd (r := sideCell β d) u.ok)) g.inRound (e := Stored.sender z d i) (by
        rintro _ _ ⟨_, _, rfl, p₀, p₁⟩ ⟨rfl, -⟩; exact (sender_made k).spec E β π z d i _ _ p₀ p₁)
    have all (u : cell) := use2 S.inRound (ev_snd (r := sideCell β d) u.ok) ((allSpoke_made G).spec E β d z.2 H)
    have step {u i} (y : Held (spoken β d i)) : Ev E (pair u y.w) y.a.2 (speaks β d i) _ _ := evAt (.comp .snd .snd) y.ok.2.2 rfl
    have shut (u) (y : Held (spoken β d h)) : Cost.Ex E δ (notePort β φ) (pair (pair v u) y.w) (@Stored.close G (Bad.of (insert j z.1.fallen))
        { y.a.1 with party := h } y.a.2 z.1.s z.2) (Cost.both vals (aside β)) _ _ :=
      Ex.from (D.inRound.inRound.two ((evAt (.comp .fst (.comp .fst .snd)) y.ok.2.1.1 rfl).two ((step y).two (I.inRound.inRound.two
        ((use2 J Z₁ (by rintro _ _ ⟨rfl, -⟩; exact (reflag_made k).spec E β π n z.1 j _)).inRound.inRound.two (N.inRound.inRound.two evEnd)))))) (by
        rintro _ ⟨_, _, rfl, p₀, _, _, rfl, p₁, _, _, rfl, p₂, _, _, rfl, ⟨rfl, -⟩, _, _, rfl, p₃, _, _, rfl, p₄, rfl⟩
        exact @hC E β π L δ φ (Bad.of _) n { y.a.1 with party := h } _ _ _ _ _ _ _ _ hn (y.ok.1.symm ▸ p₀) p₁ (y.ok.1.symm ▸ p₂) p₃ p₄)
    have rest (u u') (r : Held (Cost.both vals (aside β))) : Ev E (pair (pair (pair v u) u') r.w) (r.a.1 - ∑ i ∈ H, r.a.2.sent d i, r.a.2)
        (Cost.both vals (celled β d)) _ _ :=
      have Y := evAt (E := E) (v := pair (pair (pair v u) u') r.w) (.comp .snd .snd) r.ok.2 rfl
      (ev_cellAt Y D.inRound.inRound.inRound).keep fun w p => ev_pair (ev_subV (evAt (.comp .fst .snd) r.ok.1 rfl).inRound ((cell_sent (ev_snd p)).keep fun w p =>
        ev_over S.inRound.inRound.inRound.inRound.inRound (few_signers hd.1.2.1 e) fun i g =>
          (Ev.soFar p).atParty (ev_snd (r := seat) ⟨rfl, seat_size i⟩) (signer_seat (e g)))) ((ev_pair Y.inRound (ev_snd p)).as fun _ => id)
    have := L.large
    generalize hB : (if Stored.sender z d j = none ∧ ∀ i ∈ H, (z.2.spoke d i).isSome then shutFee π φ else 0) = B
    refine exLe (Ex.once (x := ()) (fun _ => wanted j h z d H pads) ((ev_cellAt N D).as fun _ => id) fun u =>
      Chain.Ex.some (who u J) (fun q => exAs _ (congrArg (Option.elim · _ _) q) (Ex.caseOption (o := Stored.sender z d h) (·.elim _ _) (who u I)
        (exPure (idle u)) fun y => exIte (all u).inRound (fun p => exLe (n' := B) (exMap (shut u.w y) (rest _ _)) ?_)
          fun _ => exPure (idle u).inRound)) fun y wy q p => exAs _ (congrArg (Option.elim · _ _) q)
      (exPure (ev_pair (ev_subV ((cell_sent (Ev.soFar (s := sideCell β d) u.ok)).atParty J.inRound.inRound (signer_seat hj))
        (ev_sentSum (ev_says D.inRound.inRound J.inRound.inRound (step ⟨y, wy, p⟩) (ev_shares (ev (v := v) d.task).inRound.inRound J.inRound.inRound
          (evAt (.comp .snd (.comp .fst .snd)) p.2.1.2 rfl) (signer_seat hj))))) (same u).inRound))) ?_
    · rw [← hB, if_pos ⟨q, p⟩]; simp only [shutFee, keyBits]; omega
    clear rest shut step all who idle same N Z₁ I J S D Z at'
    simp only [wd_eq, Code.sizes, keyBits]; omega, Sized.out.trans (by decide +kernel)⟩
theorem patched_made : Made (2 ^ 18) fun c => ∀ E β π [Lends E G k β π] n (z : Stand G × Stored.Side G) (j h : Party G) d H T pads r wz wd wH wT wp wr,
    standing β n z wz → digest β d wd → seatSet H wH → streams d.task (lateOf T) wT → vals pads wp → Cost.both vals (celled β d) r wr →
    j ∈ d.task.signers → h ∈ d.task.signers → j ≠ h → H ⊆ d.task.signers → (z.1.links.lookup d).isSome →
    Ev E (pair (pair (pair (pair (code j) wz) (pair wd (code h))) (tuple [wH, wT, wp])) wr) (patched j h z d H T pads r) (standing β n) c
      (181 * 2 ^ 38 + 608 * π) :=
  ⟨_, fun E β π L n z j h d H T pads r wz wd wH wT wp wr hz hd hH hT hp hr hj hh e e' e'' => by
    rw [tuple3]
    generalize hv : pair (pair (pair (pair (code j) wz) (pair wd (code h))) (pair wH (pair wT (pair wp (num 0))))) wr = v
    have at' {α} {r : Cost.Rep α} {x u c n} (p : r x u)
      [Inside (pair (pair (pair (pair (code j) wz) (pair wd (code h))) (pair wH (pair wT (pair wp (num 0))))) wr) u c n] : Ev E v x r c n := hv ▸ fetch p
    have D := at' hd; have R := at' hr; have J := at' (r := seat) (x := j) ⟨rfl, seat_size j⟩
    have Z := (at' hz).place (y := z.1) 0 fun _ p => p.1
    have N : Ev E v r.2 (aside β) _ _ := R.comp fun _ p => evAt (.comp .fst .snd) p.2.1 rfl
    have C : Ev E v (cellOf r.2 d) (sideCell β d) _ _ := R.comp fun _ p => evAt (.comp .snd .snd) p.2.2 rfl
    let T' := @relinked G (Bad.of z.1.fallen) T j h (r.1 - pads)
    have X : Ev E v T' (fun T => streams d.task (lateOf T)) _ _ := use2 ((at' (r := streams d.task) hT).two ((stand_flags Z).two
      (ev_subV (R.place 0 fun _ p => p.1) (at' hp)))) (J.two (at' (r := seat) (x := h) ⟨rfl, seat_size h⟩)) (by
        rintro _ _ ⟨_, _, rfl, p₀, _, _, rfl, p₁, p₂⟩ ⟨_, _, rfl, ⟨rfl, -⟩, rfl, -⟩
        exact @Made.spec _ _ (relinked_made G) E _ (Bad.of _) _ T j h _ _ _ _ p₀ (mem_fallen.symm ▸ p₁) p₂ (signer_seat hj) (signer_seat hh) e)
    have last u (p : streams d.task (lateOf T') u) : Ev E (pair v u) (patched j h z d H T pads r) (standing β n) _ _ :=
      have Z := Z.inRound (s := u); have D := D.inRound (s := u); have C := C.inRound (s := u)
      ev_pair (ev_stand (z := (patched j h z d H T pads r).1) (stand_world (z := z.1) Z) (stand_state (z := z.1) Z) (Z.place 2 fun _ g => g.2.2.1) (Z.place 3 fun _ g => g.2.2.2.1)
        (use3 (stand_links Z) D (fetch (r := streams d.task) p) fun _ _ _ g g' g'' => (linkSet_made k).spec E β π _ d T' _ _ _ g g' g'' e''))
        (use3 N.inRound D (ev_recell C (cell_sum C) (use2 (((ev d.task).two (fetch (r := streams d.task) p)).two ((at' hH).two J).inRound)
          ((cell_spokes C).two (cell_sent C)) (e := unpadded H j T' (r.2.spoke d) (r.2.sent d)) (by
            rintro _ _ ⟨_, _, rfl, ⟨_, _, rfl, p₀, p₁⟩, _, _, rfl, p₂, rfl, -⟩ ⟨_, _, rfl, p₃, p₄⟩
            exact (unpadded_made k).spec E β π _ _ _ H j T' _ _ _ _ _ _ _ p₀ p₁ p₂ (p₃ · trivial) p₄ hj e'))) fun _ _ _ g g' g'' =>
          (cellPut_made k).spec E β π _ _ d _ _ _ g g' (by simpa only [cellOf, patched, update_self] using g'')
            (fun y q => by simp only [cellOf, patched, update_of_ne q]) rfl rfl)
    refine (X.keep last).le ?_
    clear last X C N Z J R D at'
    omega, Sized.out.trans (by decide +kernel)⟩
theorem patchRounds (hC : Closing k) : PatchRounds k :=
  ⟨_, fun E β π L δ φ n z j d wz wd hn hz hd e => by
    have hj : j ∈ d.task.signers := by
      obtain ⟨y, p, rfl⟩ := List.mem_map.1 e; simpa using (List.mem_filter.1 p).2
    have hl : (z.1.links.lookup d).isSome := by
      obtain ⟨y, p, rfl⟩ := List.mem_map.1 e; exact List.lookup_isSome_iff.2 ⟨y, (List.mem_filter.1 p).1, beq_self_eq_true _⟩
    rw [tuple3, patchRound_eq, Stored.Closes]; dsimp only
    generalize hv : pair (code j) (pair wz (pair wd (num 0))) = v
    have at' {α} {r : Cost.Rep α} {x u c n} (p : r x u) [Inside (pair (code j) (pair wz (pair wd (num 0)))) u c n] : Ev E v x r c n := hv ▸ fetch p
    have Z := at' hz; have D := at' hd; have J := at' (r := seat) (x := j) ⟨rfl, seat_size j⟩
    have Z₁ := Z.place (y := z.1) 0 fun _ p => p.1
    have F := stand_flags Z₁
    have S : Ev E v (d.task.signers \ insert j z.1.fallen) seatSet _ _ := (ev ((d.task.signers \ z.1.fallen).erase j)).as fun _ p => by rwa [sdiff_insert]
    generalize hH : d.task.signers \ insert j z.1.fallen = H at S ⊢
    have sub : H ⊆ d.task.signers := hH ▸ sdiff_subset
    have T := Ev.caseOption (·.getD 0) (r' := fun T => streams d.task (lateOf T)) (ev_linkAt (stand_links Z₁) D)
      (evEnd.as fun _ p a _ b _ => by rw [p, get_zero, get_zero]; exact (congrArg (arc · _) (funext fun _ => ite_self _)).mpr arc_zero) fun y => ev_snd y.ok
    generalize (z.1.links.lookup d).getD 0 = X at T ⊢
    have go (u : Held fun _ : Unit => seatSet H) (t : Held fun _ : Unit => streams d.task (lateOf X)) (h wh) (q : H.min = some h) (p : seat h wh) :
        Cost.Ex E δ (notePort β φ) (pair (pair (pair v u.w) t.w) wh) (patched j h z d H X (padAmong X (insert j H) j) <$> wanted j h z d H (padAmong X (insert j H) j))
        (standing β n) _ _ :=
      have m := mem_of_min q
      have V := ((J.two Z).inRound.inRound.inRound.two (D.inRound.inRound.inRound.two (ev_snd (v := pair (pair v u.w) t.w) p)))
      Ex.once (fun y => patched j h z d H X y <$> wanted j h z d H y) (use2 ((ev (v := v) d.task).inRound.inRound.inRound.two (fetch (r := streams d.task) t.ok))
        (((fetch (r := seatSet) u.ok).insertParty J.inRound.inRound.inRound ((few_signers hd.1.2.1 (insert_subset hj sub)).trans (by decide))).two
          J.inRound.inRound.inRound) (by
          rintro _ _ ⟨_, _, rfl, p₀, p₁⟩ ⟨_, _, rfl, p₂, rfl, -⟩
          exact (among_made k).spec E β π _ X _ j 128 _ _ _ p₀ p₁ p₂ (signer_seat hj) (fun i g => signer_seat (insert_subset hj sub g))
            (few_signers hd.1.2.1 (insert_subset hj sub)) le_rfl)) fun y =>
        exMap (exUse2 V.inRound ((fetch (r := seatSet) u.ok).two (ev_snd y.ok)) (by
          rintro _ _ ⟨_, _, rfl, ⟨_, _, rfl, ⟨rfl, -⟩, p₀⟩, _, _, rfl, p₁, rfl, -⟩ ⟨_, _, rfl, p₂, p₃⟩
          exact (wanted_made k hC).spec E β π δ φ n z j h d H _ _ _ _ _ hn p₀ p₁ p₂ p₃ hj sub)) fun r =>
        use2 (V.inRound.inRound.two (ev_three (fetch (r := seatSet) u.ok) (fetch (r := streams d.task) t.ok) (fetch y.ok))) (ev_snd r.ok) (by
          rintro _ _ ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, ⟨rfl, -⟩, p₀⟩, _, _, rfl, p₁, rfl, -⟩, _, _, _, rfl, p₂, p₃, p₄⟩ p₅
          exact (patched_made k).spec E β π n z j h d H X _ _ _ _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ p₅ hj (sub m)
            (fun g => (mem_sdiff.1 (hH ▸ m)).2 (g ▸ mem_insert_self ..)) sub hl)
    have := L.large
    refine exLe (Ex.once (x := ()) (fun _ => _) (S.as fun _ => id) fun u => Ex.once (x := ()) (fun _ => _) (T.inRound.as fun _ => id) fun t =>
      have := fetch (E := E) (v := pair (pair v u.w) t.w) (r := seatSet) u.ok
      Chain.Ex.some (ev (α := Option (Party G)) H.min) (fun q => exAs _ (congrArg (Option.elim · _ _) q) (exPure Z.inRound.inRound)) fun h wh q p =>
        exAs _ (congrArg (Option.elim · _ _) q) (go u t h wh q p)) ?_
    clear go T S F Z₁ J D Z at'
    simp only [wd_eq, Code.sizes, keyBits, padFee]; split_ifs <;> omega, Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Adaptive.Code
