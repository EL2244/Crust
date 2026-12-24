import MoulinHelped.Adaptive.Counted.Proof.AidsBefore
import MoulinHelped.Adaptive.Counted.Proof.Code.GameSide
import MoulinHelped.Adaptive.Counted.Proof.Code.SimVeil
import MoulinHelped.Adaptive.Counted.Proof.RoundNear
/-! # A round of four closes -/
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
open Stored (Note)
open scoped ENNReal
open Aid
variable {G : Setup} (k : Kit G)

/-! ## The mask -/
theorem sentGap_made : Made (2 ^ 11) fun g => ∀ E β π [Lends E G k β π] (y : Stored.Side G) d i wy wd wi wo, aside β y wy → digest β d wd → upto 128 i wi →
    digest β ⟨d.task, d.past.drop (i + 1)⟩ wo → Ev E (pair (pair wy wd) (pair wi wo)) (gap y d i) cellsT g (82 * 2 ^ 38 + 176 * π) :=
  ⟨_, fun E β π l y d i wy wd wi wo hy hd hi ho => by
    have W := use2 (E := E) (v := pair (pair wy wd) (pair wi wo)) (fetch hd) (fetch hi) fun u w p p' =>
      (pastAt_made G).spec E β d i u w (lends_low l (by decide)) p p'
    have := l.large
    refine ((ev_subV (ev (d.past.getD i {}).sum) (cell_sum (ev_cellAt (fetch hy) (fetch ho)))).as fun _ p => p.1.1).le ?_
    rw [keyBits]; omega, Sized.out.trans (by decide +kernel)⟩
theorem shade_made : Made (2 ^ 15) fun g => ∀ E β π [Lends E G k β π] (y : Stored.Side G) d T wy wd wT, aside β y wy → digest β d wd → keep T wT →
    Ev E (tuple [wy, wd, wT]) (shadeOf y d T) shade g (329 * 2 ^ 38 + 840 * π) :=
  ⟨_, fun E β π l y d T wy wd wT hy hd hT => by
    rw [tuple3]
    generalize hv : pair wy (pair wd (pair wT (num 0))) = v
    have at' {α} {r : Cost.Rep α} {x u c n} (p : r x u) [Inside (pair wy (pair wd (pair wT (num 0)))) u c n] : Ev E v x r c n := hv ▸ fetch p
    have Y := at' hy; have D := at' hd
    have I (i : ℕ) (e : i < 4) : Ev E v i (upto 128) (.num i) 3 := ⟨_, _, rfl, ⟨rfl, by omega⟩, size_le_of_lt (d := 2) e⟩
    have older {i c m} (h : Ev E v (⟨d.task, d.past.drop i⟩ : Transcript G) (digest β) c m) :=
      (ev_older h).as (e' := (⟨d.task, d.past.drop (i + 1)⟩ : Transcript G)) (r' := digest β) fun _ p => by rwa [List.tail_drop] at p
    have P (i : ℕ) (e : i < 4) {c m} (h : Ev E v (⟨d.task, d.past.drop (i + 1)⟩ : Transcript G) (digest β) c m) :=
      use2 (Y.two D) ((I i e).two h) (e := gap y d i) (by
        rintro _ _ ⟨_, _, rfl, p₀, p₁⟩ ⟨_, _, rfl, p₂, p₃⟩; exact (sentGap_made k).spec E β π y d i _ _ _ _ p₀ p₁ p₂ p₃)
    have D₁ := older (i := 0) D; have D₂ := older D₁; have D₃ := older D₂
    have L (i : ℕ) (e : i < 4) : Ev E v (d.past.getD i {}).request.1 tried _ _ :=
      have := use2 D (I i e) fun u w p p' => (pastAt_made G).spec E β d i u w (lends_low l (by decide)) p p'
      ev _
    have N : Ev E v (8 * #d.task.signers) (upto 1024) _ _ := Ev.wantCode.upto (by have := (card_signers' hd.1.2.1).2; omega)
    have := l.large
    refine (ev_pair (ev_pair N ((cell_mask (ev_cellAt Y D)).as fun _ p => p.1.1)) (ev_pair (ev_pair (P 0 (by decide) D₁)
      (ev_pair (P 1 (by decide) D₂) (P 2 (by decide) D₃))) (ev_pair (ev_pair (L 1 (by decide)) (ev_pair (L 2 (by decide)) (L 3 (by decide))))
      (ev_pair (at' hT) (ev d.task.row))))).le ?_
    clear N L D₁ D₂ D₃ P older I Y D at'
    simp only [wd_eq, nsz, Code.sizes, keyBits]; omega, Sized.out.trans (by decide +kernel)⟩

/-! ## The sum -/
section
variable [Bad] (d : Transcript G) (no : ℕ) (f : Outgoing G OutputShares) (s : State G)
/-- The term of signer i, where the calls have added x. -/
def termOf (x : OutputShares) (i : Party G) : Vals := (f.body (additiveShares d.task i (s.sharesOf no i + vanishing d.task.committee i • x))).sum
/-- The sum and the tables, where the record holds the secrets o and the calls add x. -/
def closed (y : Stored.Side G) (o x : OutputShares) : Vals × Stored.Side G := let extra := y.extra no + x; let mask := y.notes.mask d (o + extra) f.step
  (∑ i ∈ d.task.signers \ G.corrupt, termOf d no f s extra i + mask,
    { y with extra := update y.extra no extra, sums := update y.sums d ((f.body (update (o + extra) .part 0)).sum + mask) })
variable {a : OnlineRun G} (y : Stored.Side G)
theorem close_batch {S key K} (e : a.transcript.task = .batch S key K) : Stored.close a f s y = call (Note.marked a.own.1) >>= fun o =>
    o.elim (pure (0, y)) fun z => matrixFor G key f.step >>= fun M => closed a.transcript a.own.1 f s y z.secret <$>
      Stored.up (Sim.step key a (a.transcript.past.getD 0 {}).request (z.secret + y.extra a.own.1) f.step M) := by
  obtain ⟨_, ⟨t, past⟩, _⟩ := a; subst e
  refine congrArg (Prog.bind _) (funext fun o => ?_)
  cases o; rfl
  rw [show past.getD 0 {} = past.headD {} by cases past <;> rfl]
  obtain ⟨_, _, _, _, x, _⟩ := f; cases x <;> rfl
theorem close_other (e : a.transcript.task.cap.1 ≠ 1) : Stored.close a f s y = pure (0, y) := by
  obtain ⟨_, ⟨t, past⟩, _⟩ := a; cases t; exacts [rfl, absurd rfl e, rfl]
end
theorem termOf_made : Made (2 ^ 20) fun c => ∀ E β π [Lends E G k β π] [Bad] n d (no : ℕ) f (s : State G) x (j i : Party G) wd wf ws wn wx, digest β d wd →
    speaks β d j f wf → state β n s ws → cnt no wn → keep x wx →
    Ev E (pair (pair (tuple [wd, code j, wf]) (tuple [ws, wn, wx])) (code i)) (termOf d no f s x i) vals c (135 * 2 ^ 34 + 1560 * π) :=
  ⟨_, fun E β π _ _ n d no f s x j i wd wf ws wn wx hd hf hs hn hx => by
    rw [tuple3, tuple3]
    generalize hv : pair (pair (pair wd (pair (code j) (pair wf (num 0)))) (pair ws (pair wn (pair wx (num 0))))) (code i) = v
    have at' {α} {r : Cost.Rep α} {x u c n} (p : r x u)
      [Inside (pair (pair (pair wd (pair (code j) (pair wf (num 0)))) (pair ws (pair wn (pair wx (num 0))))) (code i)) u c n] : Ev E v x r c n := hv ▸ fetch p
    have D := at' hd; have S := at' hs; have I := at' (r := seat) (x := i) ⟨rfl, seat_size i⟩
    have O := ev_trimMac (use3 S I (at' hn) (by rintro _ _ _ p ⟨rfl, -⟩; exact (ownAt_made k).spec E β π n s i no _ _ p))
      (ev_zAt (ev d.task.committee) (ev (G.point i)) (state_flags S)) (at' hx)
    rw [termOf, reads_speaks hd.1.2.1 hf (close_shares _ _ _)]
    refine (ev_sentSum (ev_says D (at' (r := seat) (x := j) ⟨rfl, seat_size j⟩) (at' hf) (call2 (f := trimShares) (trimShares_made.spec E)
      ((ev_pair (ev d.task.signers) I).comp ((Late.weight_made k).spec E β π _ i)) O))).le ?_
    clear O I S D at'
    omega, Sized.out.trans (by decide +kernel)⟩
theorem closed_made : Made (2 ^ 21) fun c => ∀ E β π [Lends E G k β π] [Bad] n d (no : ℕ) f (s : State G) y o x (j : Party G) wd wf ws wn wy wz wo wx,
    digest β d wd → speaks β d j f wf → state β n s ws → cnt no wn → aside β y wy → step f.step wz → keep o wo → keep x wx → Quiet x →
    Ev E (pair (pair (tuple [wd, code j, wf]) (tuple [ws, wn, wy])) (tuple [wz, wo, wx])) (closed d no f s y o x) (Cost.both vals (aside β)) c
      (1584 * 2 ^ 38 + 201200 * π) :=
  ⟨_, fun E β π l _ n d no f s y o x j wd wf ws wn wy wz wo wx hd hf hs hn hy hz ho hx q => by
    simp only [tuple3]
    generalize hv : pair (pair (pair wd (pair (code j) (pair wf (num 0)))) (pair ws (pair wn (pair wy (num 0))))) (pair wz (pair wo (pair wx (num 0)))) = v
    have at' {α} {r : Cost.Rep α} {x u c n} (p : r x u) [Inside (pair (pair (pair wd (pair (code j) (pair wf (num 0)))) (pair ws (pair wn (pair wy (num 0)))))
      (pair wz (pair wo (pair wx (num 0))))) u c n] : Ev E v x r c n := hv ▸ fetch p
    have D := at' hd; have S := at' hs; have N := at' hn; have Y := at' hy; have F := at' hf; have J := at' (r := seat) (x := j) ⟨rfl, seat_size j⟩
    have last u (p : keep (y.extra no + x) u) u' (p' : keep (o + (y.extra no + x)) u') u'' (p'' : vals (y.notes.mask d (o + (y.extra no + x)) f.step) u'') :
        Ev E (pair (pair (pair v u) u') u'') (closed d no f s y o x) (Cost.both vals (aside β)) _ _ :=
      have D := D.inRound (s := u) |>.inRound (s := u') |>.inRound (s := u''); have := state_flags S |>.inRound (s := u) |>.inRound (s := u') |>.inRound (s := u'')
      have C := ev_cellAt Y.inRound.inRound.inRound D
      have T := fun i (e : i ∈ d.task.signers \ G.corrupt) => use2 ((ev_three D J.inRound.inRound.inRound F.inRound.inRound.inRound).two
        (ev_three S.inRound.inRound.inRound N.inRound.inRound.inRound (fetch p))).inRound (ev_snd (r := seat) ⟨rfl, seat_size i⟩)
        (e := termOf d no f s (y.extra no + x) i) (by
          rintro _ _ ⟨_, _, rfl, ⟨_, _, _, rfl, p₀, ⟨rfl, -⟩, p₁⟩, _, _, _, rfl, p₂, p₃, p₄⟩ ⟨rfl, -⟩
          exact (termOf_made k).spec E β π n d no f s _ j i _ _ _ _ _ p₀ p₁ p₂ p₃ p₄)
      have U := fetch (E := E) (v := pair (pair (pair v u) u') u'') p'
      ev_pair (ev_addV (ev_over (ev (d.task.signers \ G.corrupt)) (few_signers hd.1.2.1 sdiff_subset) T) (ev_snd p''))
        (use3 (use3 Y.inRound.inRound.inRound N.inRound.inRound.inRound (fetch p) fun _ _ _ g g' g'' =>
          (extraPut_made G).spec E β y no _ _ _ _ g g' g'' ((hy.2.2.2 no).add q)) D (C.keep fun w g => ev_recell (ev_snd g)
          (ev_addV (ev_sentSum (ev_says D J.inRound.inRound.inRound F.inRound.inRound.inRound (ev (update (o + (y.extra no + x)) .part 0)))) (ev_snd p'')).inRound
          (cell_sent (ev_snd g))) fun _ _ _ g g' g'' => (cellPut_made k).spec E β π _ _ d _ _ _ g g'
          (by simpa only [cellOf, update_self] using g'') (fun z e => by simp only [cellOf, update_of_ne e]) rfl rfl)
    have := l.large
    refine ((call2 (f := (· + ·)) (addK.spec E) (table.get (ev_extra Y) N) (at' hx)).keep fun u p =>
      (call2 (f := (· + ·)) (addK.spec E) (at' ho).inRound (ev_snd p)).keep fun u' p' => (use2 (use3 Y.inRound.inRound D.inRound.inRound (ev_snd p')
        ((shade_made k).spec E β π y d _)) (at' hz).inRound.inRound fun w w' g g' => (veilAt_made.spec E ⟨_, w, g⟩ ⟨_, w', g'⟩).as
          fun _ g => (veil_eq ..).symm ▸ g).keep (last u p u' p')).le ?_
    clear last D S N Y F J at'
    simp only [wd_eq, nsz, keyBits]; omega, Sized.out.trans (by decide +kernel)⟩
theorem closing : Closing k :=
  ⟨_, fun E β π l δ φ _ n a f s y wd wf wo ws wy hn hd ho hf hs hy => by
    generalize hv : tuple [wd, wo, wf, code a.party, ws, wy] = v
    have at' {α} {r : Cost.Rep α} {x : α} (i : ℕ) (p : r x (place i (tuple [wd, wo, wf, code a.party, ws, wy]))) : Ev E v x r (placeCode i) (2 * i + 1) :=
      hv ▸ evAt (placeCode i) p (run_place i _)
    have D := at' 0 hd; have N := at' 1 ho; have F := at' (r := speaks β a.transcript a.party) 2 hf; have Y := at' 5 hy
    have J := at' (r := seat) (x := a.party) 3 ⟨rfl, seat_size _⟩
    have S := at' 4 hs
    clear at'
    have idle := ev_pair (Ev.blank (x := (0 : Vals)) (r := vals)) Y
    have T := ev (E := E) (v := v) a.transcript.task
    have := l.large.2.1
    refine' exLe (exAs _ (ite_self _).symm (exIte (d := inferInstance) (ev (a.transcript.task.cap.1 = 1)) (fun e => ?ga)
      fun e => close_other f s y e ▸ exPure idle)) ?gb
    case ga =>
      obtain ⟨S', key, K, e⟩ : ∃ S key K, a.transcript.task = .batch S key K := by cases h : a.transcript.task <;> simp_all [Task.cap]
      have B := T.comp (e' := key) fun w p => evAt (.comp .fst (.comp .snd .snd)) (task_batch (e ▸ p)).2.2.1 rfl
      have W := use2 D (evAt (r := upto 128) (x := 0) (.num 0) ⟨rfl, by decide⟩ rfl)
        fun u w p p' => (pastAt_made G).spec E β a.transcript 0 u w (lends_low l (by decide)) p p'
      have V := ev (E := E) (v := v) (a.transcript.past.getD 0 {}).request
      have move u (z : Held (moved (G := G))) (x : Held fun _ : Unit => step f.step) (M : Held matrix) := ex_up (G := G) (ex_meets
        (exUse2 (v := pair (pair (pair (pair v u) z.w) x.w) M.w) (s := brief)
        (p := Sim.step key a (a.transcript.past.getD 0 {}).request (z.a.secret + y.extra a.own.1) f.step M.a) (T.inRound.inRound.inRound.inRound.two
          (N.inRound.inRound.inRound.inRound.two (V.inRound.inRound.inRound.inRound.two (B.inRound.inRound.inRound.inRound.two
          ((call2 (f := (· + ·)) (addK.spec E) ((fetch z.ok).place (y := z.a.secret) 1 fun _ p => p.2.1)
            (table.get (ev_extra Y) N).inRound.inRound.inRound.inRound).two ((ev_snd M.ok).two evEnd)))))) (fetch (r := step) x.ok) (by
            rintro _ _ ⟨_, _, rfl, p₀, _, _, rfl, p₁, _, _, rfl, p₂, _, _, rfl, p₃, _, _, rfl, p₄, _, _, rfl, p₅, rfl⟩ p₆
            exact (move_made k).spec E β π δ φ a key _ _ _ _ _ _ _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ p₅ p₆)) (quiet_step ..))
      rw [close_batch f s y e]
      exact exBind (ex_marked N) fun o => Ex.caseOption (·.elim _ _) (ev_snd o.ok) (exPure idle.inRound) fun z =>
        Ex.once (x := ()) (fun _ => _) ((ev_sentStep (ev_says D J F (Ev.blank (x := (0 : OutputShares))))).inRound.inRound.as fun _ => id) fun x =>
        exBind (exUse2 B.inRound.inRound.inRound (ev_snd (r := step) x.ok) (matrixFor_made.spec G E δ β φ key _)) fun M => exMap (move o.w z x M) fun w =>
          use2 ((ev_three D J F).two (ev_three S N Y)).inRound.inRound.inRound.inRound.inRound (ev_three (fetch (r := step) x.ok)
            ((fetch z.ok).place (y := z.a.secret) 1 fun _ p => p.2.1) (ev_snd w.ok.1.1)) (by
            rintro _ _ ⟨_, _, rfl, ⟨_, _, _, rfl, p₀, ⟨rfl, -⟩, p₁⟩, _, _, _, rfl, p₂, p₃, p₄⟩ ⟨_, _, _, rfl, p₅, p₆, p₇⟩
            exact (closed_made k).spec E β π n _ _ f s y _ _ _ _ _ _ _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ w.ok.2)
    case gb => simp only [wd_eq, Code.sizes, closeFee]; omega, Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Adaptive.Code
