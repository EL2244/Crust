-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.SimFirst`.
import MoulinHelped.Adaptive.Counted.Proof.Code.SimEnd
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.checkSynthOrder false
namespace MoulinHelped.Adaptive.Code.Simulator
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
variable {G : Setup} {α : Type} {E : Library} {v : Val} {c c' : Code} {m m' n b : ℕ}

theorem noDith_made : Made (2 ^ 8) fun g => ∀ E v, Ev E v (0 : ℕ → Pair) diths g (2 ^ 18 + 2 ^ 17) :=
  ⟨_, fun E v => by
    have A (n : ℕ) (e : n ≤ longer) [Bits n 12] := ev_fin_fits (E := E) (v := v) (f := (0 : Fin n → ℤ)) (r := sized 3) (ev_upto e)
      fun _ => evAt (x := (0 : ℤ)) (.pair (.num 0) (.num 0)) ⟨rfl, by decide⟩ rfl
    have P := ((A (5 * 256) (by decide)).two (A (6 * 256) (by decide))).as (e' := (0 : Pair)) (r' := pairs 70) fun _ ⟨x, y, e, p, p'⟩ =>
      e ▸ ⟨⟨fun i => sized_le (by decide) (p.1 i), fun i => sized_le (by decide) (p'.1 i)⟩, by
        have := p.2; have := p'.2; simp only [Val.size]; omega⟩
    exact ((P.once (f := fun x (_ : ℕ) => x) fun x => ev_lower_fits (ev_upto (N := 64) (by decide)) fun _ _ => evAt .fst x.ok rfl).as
      fun _ p => ⟨p.2.trans (by decide), p.1⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem noOwn_made : Made (2 ^ 9) fun g => ∀ (G : Setup) E (t : Task G) v, Ev E v (⟨0, 0, 0⟩ : PartyState G) (own t) g (2 ^ 19) :=
  ⟨_, fun G E t v => by
    have Z : fits (2 ^ 39) (atSeats t vals) (0 : Party G → Vals) (num 0) := ⟨Blank.out, by decide⟩
    exact ((ev_three (x := (0 : Party G → PairStreams × PairStreams)) (r := atSeats t arcs) Ev.blank (y := (0 : Bool → Party G → Vals))
      (r' := sides (fits (2 ^ 39) (atSeats t vals))) (evAt (n := 3) (u := pair (num 0) (num 0)) (.pair (.num 0) (.num 0)) ⟨Z, Z, rfl⟩ rfl)
      (noDith_made.spec E v)).as fun _ => id).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

section
variable [Bad]
def bentAt (z : World G) (d : Transcript G) (tot : OutputShares) (h : Party G) (l : ℕ → ℕ) (R : Fin 32 → Pair) : OutputShares :=
  bend tot (castK (nth R) id - ∑ j ∈ (least (d.task.holders \ G.corrupt) d.task.f).toFinset, standing z d h l j)
theorem bentAt_nx (z : World G) (d tot h l R τ) :
    bentAt z d tot h l R (.nonce τ) = bent (tot (.nonce τ)) (casted (nth R τ - z.otherDithers d h (l τ))) := by
  rw [casted_sub, ← others_eq]; rfl
def mateOf (z : World G) (d : Transcript G) (h : Party G) : PartyState G := ((z.peerRun d h).map z.own).getD ⟨0, 0, 0⟩
def aimAt (z : World G) (d : Transcript G) (tot : OutputShares) (h : Party G) (u : Fresh) (R : Fin 32 → Pair) : OverIdeal (OutputShares × Vals) :=
  match d.task with
  | .keygen ρ => makeAim (G.params ρ) (d.reply 1).sid u.1
  | .batch _ key K => let l := liveOf d.task.candidates (d.reply 3).audited
    batchAim (key.keyNo, z.committed.length, bentAt z d tot h l R, d.task.plan.additiveShare d.task h (mateOf z d h), l) K.attempts
      (d.task.plan.roundedShare d.task h (mateOf z d h)) u
  | .reshare .. => pure (0, 0)
variable {z : World G} {d : Transcript G} {a : PrepRun G} {tot : OutputShares} {h : Party G} {u : Fresh} {R : Fin 32 → Pair}
theorem aimAt_make {ρ} (e : d.task = .keygen ρ) : aimAt z d tot h u R = makeAim (G.params ρ) (d.reply 1).sid u.1 := by
  obtain ⟨t, past⟩ := d; subst e; rfl
theorem aimAt_batch {S key K} (e : d.task = .batch S key K) : aimAt z d tot h u R = let l := liveOf d.task.candidates (d.reply 3).audited
    batchAim (key.keyNo, z.committed.length, bentAt z d tot h l R, d.task.plan.additiveShare d.task h (mateOf z d h), l) K.attempts
      (d.task.plan.roundedShare d.task h (mateOf z d h)) u := by
  obtain ⟨t, past⟩ := d; subst e; rfl
theorem aimAt_hand {S key ρ} (e : d.task = .reshare S key ρ) : aimAt z d tot h u R = pure (0, 0) := by
  obtain ⟨t, past⟩ := d; subst e; rfl
/-- The excess of the dithers that the least party of the task names. -/
def excessOf (t : Task G) (ω : Coins G) : Fin 32 → Pair := if e : t.parties.Nonempty then ω.R (t.parties.min' e) else 0
theorem opening_eq {κ : PrepResult G} {ω : Coins G} (e : (a.transcript.task.holders \ G.corrupt).min = some h)
    (e' : G.params a.transcript.task.committee = .c32) (ne : a.transcript.task.cap.1 ≠ 2) : Sim.opening z a κ 0 ω =
      (fun y => ⟨0, a.transcript.task.holders, y.1 - z.secrets a κ, y.1 - z.secrets a κ, y.1, y.2⟩) <$>
        aimAt z a.transcript (z.secrets a κ) h (fun i => nth (ω.u i), κ.revealed) (excessOf a.transcript.task ω) := by
  have o : mateOf z a.transcript h = (z.peerRun a.transcript h).elim ⟨0, 0, 0⟩ z.own := by unfold mateOf; cases z.peerRun a.transcript h <;> rfl
  unfold aimAt; simp only [o]
  unfold Sim.opening; simp only [e]
  obtain ⟨_, ⟨t, past⟩, _⟩ := a
  cases t
  · rfl
  · refine Eq.trans ?_ (bind_bind _ _ _).symm
    rename_i key _
    refine congrArg₂ Prog.bind (congrArg (each _) (funext fun b => congrArg (fun a => (·.isSome) <$> under key.keyNo (.use (.block _ a)))
      (funext fun i => ?_))) (funext fun _ => ?_)
    · dsimp only at e' ⊢; rw [bentAt_nx, offset_bent, Task.row, e']; rfl
    · unfold batchKeep; simp only [bentAt_nx, lessY_bent]; rfl
  · exact absurd rfl ne
theorem opening_none {κ : PrepResult G} {ω : Coins G} (e : a.transcript.task.cap.1 = 2 ∨ (a.transcript.task.holders \ G.corrupt).min = none) :
    Sim.opening z a κ 0 ω = pure ⟨0, a.transcript.task.holders, 0, 0, 0, 0⟩ := by
  unfold Sim.opening
  obtain ⟨_, ⟨t, past⟩, _⟩ := a
  rcases e with e | e
  · cases t <;> cases e
    dsimp only; split <;> rfl
  · simp only [e]
end
theorem ex_kind {Q : Type} {R : Q → Type} {δ} {J : Port Q R} {t : Task G} {p : Prog Q R α} {r : Cost.Rep α} {tag c₀ c₁ c₂}
    (h : run E tag v = pure (num t.cap.1, m)) (h₀ : ∀ ρ, t = .keygen ρ → Cost.Ex E δ J v p r c₀ n)
    (h₁ : ∀ S key K, t = .batch S key K → Cost.Ex E δ J v p r c₁ n) (h₂ : ∀ S key ρ, t = .reshare S key ρ → Cost.Ex E δ J v p r c₂ n) :
    Cost.Ex E δ J v p r (Cost.pick tag [c₀, c₁, c₂] 0) (n + 3 * (m + 12)) := by
  have := Code.sizes
  cases t
  · exact (Ex.pick h rfl (h₀ _ rfl)).mono (fun _ _ => id) (by simp only [Task.cap, this]; omega)
  · exact (Ex.pick h rfl (h₁ _ _ _ rfl)).mono (fun _ _ => id) (by simp only [Task.cap, this]; omega)
  · exact (Ex.pick h rfl (h₂ _ _ _ rfl)).mono (fun _ _ => id) (by simp only [Task.cap, this]; omega)
section
variable {β : ℕ} {φ : Fees} {δ : ℝ≥0∞}
theorem ex_makeAim {x rid u} (h : Ev E v (x, rid, u) (Cost.both (sized 2) (Cost.both (sized 514) three')) c m) :
    Cost.Ex E δ (boxPort β φ) v (makeAim x rid u) aims (.comp makeAim_made.code c) (m + (2 ^ 37 + 5 * φ.move) + 1) :=
  Ex.from h fun w p => makeAim_made.spec E β φ δ ⟨_, w, p⟩
theorem ex_batchAim {z K y u} (h : Ev E v (z, K, y, u) (Cost.both stock (Cost.both (upto 32) (Cost.both (lower 64 (pairs 72)) fresh))) c m) :
    Cost.Ex E δ (boxPort β φ) v (batchAim z K y u) aims (.comp batchAim_made.code c) (m + (2 ^ 43 + 8 * φ.move) + 1) :=
  Ex.from h fun w p => batchAim_made.spec E β φ δ ⟨_, w, p⟩
end
theorem class_eq [Fair G] {t : Task G} (h : t.Ok) : G.params t.committee = .c32 :=
  (((Fair.ok (G := G)).2 t.committee).2.2.resolve_left (manned_home h).out.ne_empty).2.2
variable (k : Kit G)
theorem revealed_made : Made (2 ^ 24 + 2 ^ 10) fun g => ∀ E β π [Lends E G k β π] (a : PrepRun G) κ wa wκ, earlyRun β a wa → passedBy β a κ wκ →
    Ev E (pair wa wκ) κ.revealed (table (maybe vecP)) g (130 * 2 ^ 36 + 2 ^ 9 * π) :=
  ⟨_, fun E β π _ a κ wa wκ ha hκ => by
    obtain ⟨l, hl, e⟩ := hκ.played
    have A : Ev E (pair wa wκ) a (earlyRun β) .fst 1 := ev_fst' ha
    have := outs_le a.transcript.task
    exact ((use2 (e := κ) (s := keptAt a.party ⟨0, 0, 0⟩) (ev_three (ev a.transcript.task) (ev a.party) (noOwn_made.spec G E a.transcript.task _))
      (evAt (.comp .snd .snd) hl rfl) (by
      rintro _ w ⟨u, _, u', rfl, p, ⟨rfl, -⟩, p'⟩ q
      exact (outsFor_made k).spec E β π _ a.party a.party _ l κ u u' w p ha.1.1 p' q e)).comp fun u p => evAt .fst p.1 rfl).le (by omega),
    Sized.out.trans (by decide +kernel)⟩
theorem bentAt_made : Made (2 ^ 19) fun g => ∀ E β π [Lends E G k β π] [Bad] n (z : World G) (a : PrepRun G) tot h l R wz wa wt wl wR,
    world β n z wz → earlyRun β a wa → keep tot wt → lower 32 (upto 63) l wl → table (pairs 70) R wR →
    Ev E (pair (tuple [wz, wa, code h, wl]) (pair wt wR)) (bentAt z a.transcript tot h l R) keep g (2 ^ 45 + 2 ^ 16 * π) :=
  ⟨_, fun E β π _ _ n z a tot h l R wz wa wt wl wR hz ha ht hl hR => by
    have S := use2 (ev_id (E := E) (w := tuple [wz, wa, code h, wl]) (r := same (tuple [wz, wa, code h, wl])) (x := ()) rfl)
      (use2 (evAt (placeCode 0) hz (run_place 0 _)) (evAt (placeCode 1) ha (run_place 1 _)) ((crew_made k).spec E β π n z a))
      (e := ∑ j ∈ (least (a.transcript.task.holders \ G.corrupt) a.transcript.task.f).toFinset, standing z a.transcript h l j) fun u w p p' =>
        (sum_made (standing_made k).code _).spec G k E β π u _ ⟨_, w, p'⟩ _ fun j _ =>
          p ▸ (standing_made k).spec E β π n z a h l wz wa wl j hz ha hl
    refine (call2 (f := bend) (bend_made.spec E) (evAt (.comp .fst .snd) ht rfl) (call2 (f := (· - ·)) (subK.spec E)
      (call1 (f := fun R => castK (nth R) id) (castR_made.spec E) (evAt (.comp .snd .snd) hR rfl)) S.inRound)).le ?_
    omega, Sized.out.trans (by decide +kernel)⟩
theorem aimAt_made : Made (2 ^ 22) fun g => ∀ E β π [Lends E G k β π] [Bad] δ φ n, n < 2 ^ 299 → ∀ (z : World G) a tot h u R wz wa wt wu wR,
    world β n z wz → earlyRun β a wa → keep tot wt → h ∈ seats a.transcript.task → fresh u wu →
    (a.transcript.task.attempts ≠ 0 → table (pairs 70) R wR) → Cost.Ex E δ (boxPort β φ) (tuple [wz, wa, wt, code h, wu, wR])
      (aimAt z a.transcript tot h u R) aims g (2 ^ 46 + 2 ^ 17 * π + 8 * φ.move) := by
  apply Exists.intro; refine ⟨fun E β π l _ δ φ n hn z a tot h u R wz wa wt wu wR hz ha ht hh hu hR => ?_, ?_⟩
  · generalize hv : tuple [wz, wa, wt, code h, wu, wR] = v
    have at' {α} {r : Cost.Rep α} {x : α} (i : ℕ) (p : r x (place i (tuple [wz, wa, wt, code h, wu, wR]))) : Ev E v x r (placeCode i) (2 * i + 1) :=
      hv ▸ evAt (placeCode i) p (run_place i _)
    have A := at' 1 ha; have U := at' 4 hu; have Z := at' 0 hz
    have H := at' (r := fun (j : Party G) w => w = code j) (x := h) 3 rfl
    have D := ev (E := E) (v := v) a.transcript
    have T := ev (E := E) (v := v) a.transcript.task
    have P (i : ℕ) (e : i < 4) := use2 D (evAt (r := upto 128) (x := i) (.num i) ⟨rfl, by omega⟩ rfl)
      fun u w p p' => (reply_made G).spec E β a.transcript i u w (lends_low l (by decide)) p p'
    have tag : run E (.comp .fst (.comp (placeCode 0) (.comp (placeCode 1) (placeCode 1)))) v = pure (num a.transcript.task.cap.1, 11) := by
      rw [← hv, ← show (place 0 (place 1 wa)).fst = num a.transcript.task.cap.1 by rw [ha.2.2.1.1.1.1]; cases a.transcript.task <;> rfl]; rfl
    have make ρ (e : a.transcript.task = .keygen ρ) := by
      have R₁ := P 1 (by decide)
      have P := T.comp (e' := ρ) fun w p => evAt .snd (task_make (e ▸ p)).2 rfl
      exact ex_makeAim (β := β) (φ := φ) (δ := δ) (ev_pair (x := G.params ρ) inferInstance (ev_pair (x := (a.transcript.reply 1).sid) inferInstance
        (U.comp fun w p => evAt .fst p.1 rfl)))
    have hand : Cost.Ex E δ (boxPort β φ) v (pure (0, 0)) aims _ _ := Ex.pure (h := ev_pair Ev.blank Ev.blank)
    have batch S key K (e : a.transcript.task = .batch S key K) := by
      have R₃ := P 3 (by decide)
      have P := T.comp (e' := (S, key, K)) fun w p => evAt .snd (task_batch (e ▸ p)).2 rfl
      have Y := P.comp (e' := key) fun u p => evAt (.comp .fst .snd) p.2.1 rfl
      have X := P.comp (e' := K) fun u p => evAt (.comp .snd .snd) p.2.2 rfl
      have O := (ev (E := E) (v := v) key.keyNo).as (r' := sized (2 ^ 16)) fun _ => sized_le (by decide)
      have N := (ev_count (ev (E := E) (v := v) z.committed) (fun _ p => p.1) hz.1.2.2).cnt (by omega)
      have L := (ev_pair (ev (E := E) (v := v) a.transcript.task.candidates (r := upto 64)) (ev (a.transcript.reply 3).audited (r := audits))).comp
        (e' := liveOf a.transcript.task.candidates (a.transcript.reply 3).audited) (r' := lower 32 (upto 63)) fun w p => liveOf_made.spec E ⟨_, w, p⟩
      have M := Ev.caseOption (·.getD ⟨0, 0, 0⟩)
        (use3 Z A H fun u u' _ p p' q => q ▸ (mateOwn_made k).spec E β π n z a h u u' p p') (noOwn_made.spec G E a.transcript.task _) fun y => ev_snd y.ok
      have B := use3 T H M fun u _ w p q p' => q ▸ ev_pair ((shareAt_made k).spec E β π _ h _ u w p hh p') ((yAt_made k).spec E β π _ h _ u w p hh p')
      have V := use2 (Z.two (A.two (H.two (L.two evEnd)))) ((at' 2 ht).two (at' 5 (hR (by have := (e ▸ T.ok :).2.2.2.1; rw [e, Task.attempts]; omega))))
        (e := bentAt z a.transcript tot h (liveOf a.transcript.task.candidates (a.transcript.reply 3).audited) R) (s := keep) (by
          rintro _ _ ⟨_, _, rfl, p₀, _, _, rfl, p₁, _, _, rfl, rfl, _, _, rfl, p₂, rfl⟩ ⟨_, _, rfl, p₃, p₄⟩
          exact (bentAt_made k).spec E β π n z a tot h _ _ _ _ _ _ _ p₀ p₁ p₃ p₂ p₄)
      exact ex_batchAim (β := β) (φ := φ) (δ := δ) (B.keep fun w p => ev_pair (ev_pair O.inRound (ev_pair N.inRound (ev_pair V.inRound
        (ev_pair (evAt (.comp .fst .snd) p.1 rfl) L.inRound)))) (ev_pair (ev (v := v) K.attempts).inRound (ev_pair (evAt (.comp .snd .snd) p.2 rfl) U.inRound)))
    refine (ex_kind (n := 2 ^ 46 + 2 ^ 17 * π + 8 * φ.move - 100) tag
      (fun ρ e => aimAt_make e ▸ (make ρ e).mono (fun _ _ => id) ?_) (fun S key K e => aimAt_batch e ▸ (batch S key K e).mono (fun _ _ => id) ?_)
      fun _ _ _ e => aimAt_hand e ▸ hand.mono (fun _ _ => id) ?_).mono (fun _ _ => id) ?_
    all_goals clear make batch hand tag P T D H Z U A at'; (try simp only [Code.sizes]); omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Adaptive.Code.Simulator
