import MoulinHelped.Counted.Proof.Programs.GameSide
import MoulinHelped.Counted.Proof.Programs.SimBefore
import MoulinHelped.Counted.Proof.Programs.SimLow
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.checkSynthOrder false
namespace MoulinHelped.Counted.Programs.Simulator
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
variable {G : Setup} {α : Type} {E : Library} {v : Val} {c c' : Code} {m m' n b : ℕ}
variable (k : Kit G)

theorem summedTries_made : Made (2 ^ 17 + 2 ^ 12) fun g => ∀ E β φ δ (z : Held (scene β)) (x : Held step),
    _root_.Cost.Ex E δ (boxPort β φ) (pair z.w x.w) (summedTries z.a x.a) keep g (110 * 2 ^ 38 + 32 * β + 32 * φ.move) :=
  ⟨_, fun E β φ δ z x => ((tries_made.spec E β φ δ z x).mapThrough' fun y =>
    have : Has (table keep) y.a y.w := ⟨fun τ => (y.ok τ).1⟩
    Ev.want (e := ∑ τ, y.a τ) (r := keep)).mono (fun _ _ => id) (by simp only [wd_eq, nsz]; omega), Sized.out.trans (by decide +kernel)⟩

theorem gap_made : Made (2 ^ 11) fun g => ∀ E β π [Lends E G k β π] n (s : State G) d i ws wd wi wo, state β n s ws → digest β d wd → upto 128 i wi →
    digest β ⟨d.task, d.past.drop (i + 1)⟩ wo → Ev E (tuple [ws, wd, wi, wo]) (gap s d i) cellsT g (82 * 2 ^ 38 + 176 * π) :=
  ⟨_, fun E β π l n s d i ws wd wi wo hs hd hi ho => by
    have at' {α} {r : _root_.Cost.Rep α} {x : α} (j : ℕ) (p : r x (place j (tuple [ws, wd, wi, wo]))) := evAt (E := E) (placeCode j) p (run_place j _)
    have S := at' 0 hs
    have W := use2 (at' 1 hd) (at' 2 hi) fun u w p p' => (pastAt_made G).spec E β d i u w (lends_low l (by decide)) p p'
    have C := (ev_sideAt (inferInstance : Ev E _ s.fast _ _ _) (at' 3 ho)).comp (e' := s.fast.notes.lookup ⟨d.task, d.past.drop (i + 1)⟩)
      fun u p => evAt (.comp .snd .snd) p.2.2 rfl
    have := l.large
    refine (ev_cells (call2 (f := (· - ·)) (subV.spec E) (inferInstance : Ev E _ (d.past.getD i {}).sum vals _ _)
      (ev_orZero (x := 0) C Blank.out))).le ?_
    rw [keyBits]; omega, Sized.out.trans (by decide +kernel)⟩
theorem ev_drop {β} {d : Transcript G} {i : ℕ} (h : Ev E v (⟨d.task, d.past.drop i⟩ : Transcript G) (digest β) c m) :
    Ev E v (⟨d.task, d.past.drop (i + 1)⟩ : Transcript G) (digest β) (.comp (three (placeCode 0)
      (.comp .snd (placeCode 1)) (.pair (placeCode 0) (.comp (.comp .snd .snd) (placeCode 2)))) c) (m + 22) :=
  (ev_older h).as fun _ p => by rwa [List.tail_drop] at p
theorem eight_made : Made (2 ^ 12) fun g => ∀ E β π [Lends E G k β π] (z : Held (task (G := G))),
    Ev E z.w (8 * #z.a.signers) (upto 1024) g (2 ^ 23 + 130 * π) :=
  ⟨_, fun E β π l z => (Ev.wantCode.upto (by have := (card_le_card (signers_sub z.a)).trans (card_old z.ok.2.1); omega)).le
    (by simp only [wd_eq, nsz]; omega), Sized.out.trans (by decide +kernel)⟩
theorem tries_at (G : Setup) : Made (2 ^ 11) fun g => ∀ E β (d : Transcript G) i wd wi, 2 ≤ β → digest β d wd → upto 128 i wi →
    Ev E (pair wd wi) (d.past.getD i {}).request.1 tried g (2 ^ 17) :=
  ⟨_, fun E β d i wd wi e hd hi => by
    have := (pastAt_made G).spec E β d i wd wi e hd hi
    exact (inferInstance : Ev E (pair wd wi) (d.past.getD i {}).request.1 tried _ _).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem shade_made : Made (2 ^ 15) fun g => ∀ E β π [Lends E G k β π] n (s : State G) (a : OnlineRun G) T u ws wa wT wu, state β n s ws →
    lateRun β a wa → keep T wT → cellsT u wu → Ev E (tuple [ws, wa, wT, wu]) (shadeOf s a T u) shade g (247 * 2 ^ 38 + 660 * π) :=
  ⟨_, fun E β π l n s a T u ws wa wT wu hs ha hT hu => by
    have at' {α} {r : _root_.Cost.Rep α} {x : α} (j : ℕ) (p : r x (place j (tuple [ws, wa, wT, wu]))) := evAt (E := E) (placeCode j) p (run_place j _)
    have A := at' 1 ha
    have D : Ev E (tuple [ws, wa, wT, wu]) a.transcript _ _ _ := inferInstance
    have Y : Ev E (tuple [ws, wa, wT, wu]) a.transcript.task task _ _ := inferInstance
    have I (i : ℕ) (e : i < 4) : Ev E (tuple [ws, wa, wT, wu]) i (upto 128) (.num i) 3 := ⟨_, _, rfl, ⟨rfl, by omega⟩, size_le_of_lt (d := 2) e⟩
    have P (i : ℕ) (e : i < 4) {c m} (h : Ev E (tuple [ws, wa, wT, wu]) (⟨a.transcript.task, a.transcript.past.drop (i + 1)⟩ : Transcript G) (digest β) c m) :=
      ((at' 0 hs).two (ev_three D (I i e) h)).comp (e' := gap s a.transcript i) (by
        rintro _ ⟨_, _, rfl, p₀, _, _, _, rfl, p₁, p₂, p₃⟩; exact (gap_made k).spec E β π n s a.transcript i _ _ _ _ p₀ p₁ p₂ p₃)
    have D₁ := ev_drop (i := 0) D; have D₂ := ev_drop D₁; have D₃ := ev_drop D₂
    have L (i : ℕ) (e : i < 4) := use2 D (I i e) fun u w p p' => (tries_at G).spec E β a.transcript i u w (lends_low l (by decide)) p p'
    have N := call1 (f := fun t : Task G => 8 * #t.signers) ((eight_made k).spec E β π) Y
    have R : Ev E (tuple [ws, wa, wT, wu]) a.transcript.task.row row _ _ := inferInstance
    refine (ev_pair (ev_pair N (at' 3 hu)) (ev_pair (ev_pair (P 0 (by decide) D₁) (ev_pair (P 1 (by decide) D₂) (P 2 (by decide) D₃)))
      (ev_pair (ev_pair (L 1 (by decide)) (ev_pair (L 2 (by decide)) (L 3 (by decide)))) (ev_pair (at' 2 hT) R)))).le ?_
    clear N R L D₁ D₂ D₃ P I Y D A at'
    omega, Sized.out.trans (by decide +kernel)⟩

theorem ev_sentOn {s : State G} {d : Transcript G} (h : Ev E v (sideAt s.fast d) (sideCell d) c m) :
    Ev E v (sentOn s d) (atSeats d.task vals) (onSome (.comp .fst c) (.num 0) .snd) (m + 14) :=
  (ev_orZero (x := 0) (h.comp (e' := s.fast.pads.lookup d) fun u p => evAt .fst p.1 rfl) Blank.out).le (by omega)
theorem markedAs_made : Made (2 ^ 13) fun g => ∀ E β π [Lends E G k β π] n (s : State G) a (f : Outgoing G OutputShares) x y N ws wa wg wx wy wc wn,
    state β n s ws → lateRun β a wa → gated f.holds f.shown wg → vals x wx → vals y wy → sideCell a.transcript (sideAt s.fast a.transcript) wc →
    maybe vals (N.lookup a.transcript) wn → (∀ z, z ≠ a.transcript → N.lookup z = s.fast.notes.lookup z) →
    Ev E (tuple [ws, wa, wg, wx, wc, wy, wn]) (markedAs s a f x y N) (_root_.Cost.both vals (state β n)) g (83 * 2 ^ 38 + 176 * π) :=
  ⟨_, fun E β π l n s a f x y N ws wa wg wx wy wc wn hs ha hg hx hy hc hn e => by
    have at' {α} {r : _root_.Cost.Rep α} {x : α} (j : ℕ) (p : r x (place j (tuple [ws, wa, wg, wx, wc, wy, wn]))) := evAt (E := E) (placeCode j) p (run_place j _)
    have A := at' 1 ha; have C := at' 4 hc
    have P := (ev_sentOn C).setSeat (d := inferInstance) (inferInstance : Ev E _ a.party cnt _ _) (at' 5 hy)
    have C' := (ev_pair P.some (ev_pair (C.comp (e' := (sideAt s.fast a.transcript).2.1) fun u p => evAt (.comp .fst .snd) p.2.1 rfl) (at' 6 hn))).as
      (e' := sideAt { s.fast with pads := (a.transcript, Function.update (sentOn s a.transcript) a.party y) :: s.fast.pads, notes := N } a.transcript) (r' := sideCell a.transcript)
      fun _ p => by simpa [sideAt, sideCell] using p
    refine (use2 ((at' 0 hs).two A) (ev_three (at' (r := fun _ => gated f.holds f.shown) (x := ()) 2 hg)
      (call2 (f := (· + ·)) (addV.spec E) (at' 5 hy) (at' 3 hx)) C') (s := _root_.Cost.both vals (state β n)) (by
        rintro _ _ ⟨_, _, rfl, p₀, p₁⟩ ⟨_, _, _, rfl, p₂, p₃, p₄⟩
        exact (formedAt_made k).spec E β π n s _ N a f _ _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ fun z q => ⟨lookup_ne q, e z q⟩)).le ?_
    omega, Sized.out.trans (by decide +kernel)⟩

theorem fieldAt_made : Made (2 ^ 19 + 2 ^ 18) fun g => ∀ E β π [Lends E G k β π] n (s : State G) a (f : Outgoing G OutputShares) p i ws wa wf (j : Party G),
    state β n s ws → lateRun β a wa → going β (shortKind β G) a.transcript a.party i (.send f p) wf → j ∈ seats a.transcript.task →
    Ev E (pair (tuple [ws, wa, wf]) (code j)) (fieldAt s a f j) vals g (17 * 2 ^ 37 + 1560 * π) :=
  ⟨_, fun E β π l n s a f p i ws wa wf j hs ha hf hj => by
    have at' {α} {r : _root_.Cost.Rep α} {x : α} (i : ℕ) (p : r x (place i (tuple [ws, wa, wf]))) := (evAt (E := E) (placeCode i) p (run_place i _)).inRound (s := code j)
    have S := at' 0 hs; have A := at' 1 ha
    have J : Ev E (pair (tuple [ws, wa, wf]) (code j)) j seat .snd 1 := ev_snd ⟨rfl, seat_size j⟩
    have T : Ev E (pair (tuple [ws, wa, wf]) (code j)) a.transcript.task task _ _ := inferInstance
    have N : Ev E (pair (tuple [ws, wa, wf]) (code j)) a.own.1 cnt _ _ := (inferInstance : Ev E _ a.own _ _ _).comp fun u p => evAt .fst p.1 rfl
    have H := use2 (ev_pair S N) J (e := s.sharesOf a.own.1 j) fun u w p p' => p'.1 ▸ (heldAt_made k).spec E β π n s _ j u p
    have X := table.get (inferInstance : Ev E (pair (tuple [ws, wa, wf]) (code j)) s.fast.extra _ _ _) N
    have O := ev_trimMac H (ev_zAt (inferInstance : Ev E _ a.transcript.task.committee _ _ _) (inferInstance : Ev E _ (G.point j) (upto 128) _ _)) X
    have B := call2 (f := trimShares) (trimShares_made.spec E) ((ev_pair (inferInstance : Ev E _ a.transcript.task.signers seatSet _ _) J).comp
      fun u p => (Late.weight_made k).spec E β π _ j u p) O
    rw [fieldAt, reads_going ha hf (close_shares _ _ _)]
    refine (ev_sentSum (use3 A (at' 2 hf) B fun _ _ _ => (shortSent_made k).spec E β π a f p i _ _ _ _)).le ?_
    clear B O X H N T J S A at'
    omega, Sized.out.trans (by decide +kernel)⟩
theorem unpart : Made 3000 fun g => ∀ E (z : Held keep), Ev E z.w (Function.update z.a .part 0) keep g (2 ^ 15) :=
  ⟨_, fun E z => Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem lastAs_made : Made (2 ^ 20 + 2 ^ 19) fun g => ∀ E β π [Lends E G k β π] n (s : State G) a (f : Outgoing G OutputShares) p i x T y ws wa wg wx wc wf wT wy,
    state β n s ws → lateRun β a wa → gated f.holds f.shown wg → vals x wx → sideCell a.transcript (sideAt s.fast a.transcript) wc →
    going β (shortKind β G) a.transcript a.party i (.send f p) wf → keep T wT → vals y wy →
    Ev E (tuple [ws, wa, wg, wx, wc, wf, wT, wy]) (lastAs s a f x T y) (_root_.Cost.both vals (state β n)) g
      (1182 * 2 ^ 38 + 200800 * π) :=
  ⟨_, fun E β π l n s a f p i x T y ws wa wg wx wc wf wT wy hs ha hg hx hc hf hT hy => by
    have at' {α} {r : _root_.Cost.Rep α} {x : α} (j : ℕ) (p : r x (place j (tuple [ws, wa, wg, wx, wc, wf, wT, wy]))) := evAt (E := E) (placeCode j) p (run_place j _)
    have A := at' 1 ha
    have Y : Ev E (tuple [ws, wa, wg, wx, wc, wf, wT, wy]) a.transcript.task task _ _ := inferInstance
    have H : Ev E (tuple [ws, wa, wg, wx, wc, wf, wT, wy]) (a.transcript.task.signers \ G.corrupt) seatSet _ _ := inferInstance
    have H' : Ev E (tuple [ws, wa, wg, wx, wc, wf, wT, wy]) ((a.transcript.task.signers \ G.corrupt).erase a.party) seatSet _ _ := inferInstance
    have few : #(a.transcript.task.signers \ G.corrupt) ≤ 128 := (card_le_card (sdiff_subset.trans (signers_sub _))).trans (card_old Y.ok)
    have sub (j) (e : j ∈ a.transcript.task.signers \ G.corrupt) : j ∈ seats a.transcript.task := mem_seats.2 (mem_union_left _ (signers_sub _ (mem_sdiff.1 e).1))
    have F := ev_over H few fun j e => evAfter (v := pair (tuple [ws, wa, wg, wx, wc, wf, wT, wy]) (code j)) (k := 23)
      (c' := .pair (.comp (three (placeCode 0) (placeCode 1) (placeCode 5)) .fst) .snd) ((fieldAt_made k).spec E β π n s a f p i ws wa wf j hs ha hf (sub j e)) rfl
    have B := ev_over H' (card_erase_le.trans few) fun j e => (ev_sentOn (at' 4 hc).inRound).atParty (ev_snd (r := seat) ⟨rfl, seat_size j⟩)
      (sub j (mem_of_mem_erase e))
    have M := call2 (f := (· - ·)) (subV.spec E) (call2 (f := (· + ·)) (addV.spec E) F (at' 7 hy)) B
    have N := call2 (f := (· + ·)) (addV.spec E) (ev_sentSum (use3 A (at' 5 hf) (call1 (f := fun o => Function.update o .part 0) (unpart.spec E) (at' 6 hT))
      fun _ _ _ => (shortSent_made k).spec E β π a f p i _ _ _ _)) (at' 7 hy)
    refine (((at' 0 hs).two (A.two ((at' (r := fun _ => gated f.holds f.shown) (x := ()) 2 hg).two ((at' 3 hx).two (ev_three (at' 4 hc) M N.some))))).comp
      (e' := lastAs s a f x T y) (by
        rintro _ ⟨_, _, rfl, p₀, _, _, rfl, p₁, _, _, rfl, p₂, _, _, rfl, p₃, _, _, _, rfl, p₄, p₅, p₆⟩
        exact (markedAs_made k).spec E β π n s a f x _ _ _ _ _ _ _ _ _ p₀ p₁ p₂ p₃ p₅ p₄ (by simpa using p₆) fun z q => lookup_ne q)).le ?_
    clear N M B F H' H Y A at'
    omega, Sized.out.trans (by decide +kernel)⟩
theorem withExtra_made (G : Setup) : Made (2 ^ 12) fun g => ∀ E β n (s : State G) no y ws wn wy, state β n s ws → cnt no wn → keep y wy →
    Ev E (tuple [ws, wn, wy]) (withExtra s no y) (state β n) g (46 * 2 ^ 33) :=
  ⟨_, fun E β n s no y ws wn wy hs hn hy => by
    have at' {α} {r : _root_.Cost.Rep α} {x : α} (j : ℕ) (p : r x (place j (tuple [ws, wn, wy]))) := evAt (E := E) (placeCode j) p (run_place j _)
    have S := at' 0 hs
    have X : Ev E (tuple [ws, wn, wy]) s.fast _ _ _ := inferInstance
    have Y : Ev E (tuple [ws, wn, wy]) s.fast.extra _ _ _ := inferInstance
    have P := table.put (f' := Function.update s.fast.extra no (s.fast.extra no + y)) Y (at' 1 hn)
      (call2 (f := (· + ·)) (addK.spec E) (table.get Y (at' 1 hn)) (at' 2 hy)) (by simp) fun z q => Function.update_of_ne q _ _
    refine (use2 S (ev_sideHeld (x := (withExtra s no y).fast) (inferInstance : Ev E _ s.fast.waits _ _ _)
      (inferInstance : Ev E _ (sideAt s.fast) _ _ _) (ev_sideDrawn (x := s.fast) (h := X)) P) ((beside_made G).spec E β n s _)).le ?_
    omega, Sized.out.trans (by decide +kernel)⟩
theorem ex_noise {β φ δ} [Dice E] : _root_.Cost.Ex E δ (boxPort β φ) v (sample (unif Noise)) (fun U => vals (nth U))
    (.comp (pass (2 ^ 21) nthC.code .id) (column_made (2 ^ 21) le_rfl).code) (2 ^ 30) :=
  (((column_made (2 ^ 21) le_rfl).spec E _ _ δ _ v).recode fun z =>
    have : Has (table twin) z.a z.w := ⟨fun j => (z.ok.1 j).1⟩
    (inferInstance : Ev E z.w (nth z.a) (short (2 ^ 21)) _ _).as fun _ p => p.le (by decide)).mono (fun _ _ => id) (by omega)
abbrev padded (β n : ℕ) (s : State G) : _root_.Cost.Rep (MoulinMajority.Vals × State G) := fun y w => _root_.Cost.both vals (state β n) y w ∧ y.2.runs = s.runs ∧ y.2.fast.waits = s.fast.waits
theorem closing_made : Made (2 ^ 20 + 2 ^ 19 + 2 ^ 17) fun g => ∀ E β π [Lends E G k β π] δ φ n (s : State G) a (f : Outgoing G OutputShares) p i x T y ws wa wg wx wc wf wz wT wy,
    state β n s ws → lateRun β a wa → gated f.holds f.shown wg → vals x wx → sideCell a.transcript (sideAt s.fast a.transcript) wc →
    going β (shortKind β G) a.transcript a.party i (.send f p) wf → step f.step wz → keep T wT → keep y wy →
    _root_.Cost.Ex E δ (boxPort β φ) (pair (pair (tuple [ws, wa, wg, wx, wc, wf, wz]) wT) wy) (closing s a f x T y) (padded β n s) g
                  (1433 * 2 ^ 38 + 201500 * π) :=
  ⟨_, fun E β π l δ φ n s a f p i x T y ws wa wg wx wc wf wz wT wy hs ha hg hx hc hf hz hT hy => by
    let V := pair (pair (tuple [ws, wa, wg, wx, wc, wf, wz]) wT) wy
    have at' {α} {r : _root_.Cost.Rep α} {x : α} (j : ℕ) (p : r x (place j (tuple [ws, wa, wg, wx, wc, wf, wz]))) {u w} :=
      (((((evAt (E := E) (placeCode j) p (run_place j _)).inRound (s := wT)).inRound (s := wy)).inRound (s := u)).inRound (s := w))
    have T' := call2 (f := (· + ·)) (addK.spec E) (v := V) (evAt (.comp .snd .fst) hT rfl) (ev_snd hy)
    have K (t : Held keep) (U : Held fun U : Noise => vals (nth U)) :=
      have A := at' 1 ha (u := t.w) (w := U.w)
      have N : Ev E (pair (pair V t.w) U.w) a.own.1 cnt _ _ := (inferInstance : Ev E _ a.own _ _ _).comp fun u p => evAt .fst p.1 rfl
      have W := use2 (((at' 0 hs).two (ev_three A (ev_snd t.ok).inRound (ev_cells (ev_snd (x := nth U.a) (r := vals) U.ok)))).comp
        (e' := shadeOf s a t.a (nth U.a)) (by
          rintro _ ⟨_, _, rfl, p₀, _, _, _, rfl, p₁, p₂, p₃⟩; exact (shade_made k).spec E β π n s a _ _ _ _ _ _ p₀ p₁ p₂ p₃)) (at' 6 hz)
        fun u w p p' => veilAt_made.spec E ⟨_, u, p⟩ ⟨_, w, p'⟩
      ((use3 (at' 0 hs) N (ev_snd hy).inRound.inRound fun _ _ _ => (withExtra_made G).spec E β n s _ y _ _ _).two (A.two
        ((at' (r := fun _ => gated f.holds f.shown) (x := ()) 2 hg).two ((at' 3 hx).two ((at' 4 hc).two
          (ev_three (at' 5 hf) (ev_snd t.ok).inRound W)))))).comp (r' := padded β n s)
        (e' := lastAs (withExtra s a.own.1 y) a f x t.a (veilAt (shadeOf s a t.a (nth U.a)) f.step)) (by
          rintro _ ⟨_, _, rfl, p₀, _, _, rfl, p₁, _, _, rfl, p₂, _, _, rfl, p₃, _, _, rfl, p₄, _, _, _, rfl, p₅, p₆, p₇⟩
          exact ((lastAs_made k).spec E β π n _ a f p i x _ _ _ _ _ _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇).as fun _ q => ⟨q, rfl, rfl⟩)
    refine (Ex.once (fun t => (fun U : Noise => lastAs (withExtra s a.own.1 y) a f x t (veilAt (shadeOf s a t (nth U)) f.step)) <$> sample (unif Noise))
      T' fun t => ex_noise.mapThrough' (K t)).mono (fun _ _ => id) ?_
    clear K T' at'
    omega, Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Counted.Programs.Simulator
