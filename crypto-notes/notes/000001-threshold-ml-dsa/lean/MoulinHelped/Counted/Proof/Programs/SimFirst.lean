import Cost.Proof.StepPick
import MoulinHelped.Counted.Proof.Programs.SimEnd
open Cost MoulinMajority MoulinHelped.Sim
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

theorem noOwn_made : Made (2 ^ 9) fun g => ∀ (G : Setup) E (t : Task G) v, Ev E v (⟨0, 0, 0⟩ : PartyState G) (own t) g (2 ^ 19) :=
  ⟨_, fun G E t v => by
    have A (n : ℕ) (e : n ≤ longer) [Bits n 12] := ev_fin_fits (E := E) (v := v) (f := (0 : Fin n → ℤ)) (r := sized 3) (ev_upto e)
      fun _ => evAt (x := (0 : ℤ)) (.pair (.num 0) (.num 0)) ⟨rfl, by decide⟩ rfl
    have P := ((A (5 * 256) (by decide)).two (A (6 * 256) (by decide))).as (e' := (0 : Pair)) (r' := pairs 70) fun _ ⟨x, y, e, p, p'⟩ =>
      e ▸ ⟨⟨fun i => sized_le (by decide) (p.1 i), fun i => sized_le (by decide) (p'.1 i)⟩, by
        have := p.2; have := p'.2; simp only [Val.size]; omega⟩
    have D := (P.once (f := fun x (_ : ℕ) => x) fun x => ev_lower_fits (ev_upto (N := 64) (by decide)) fun _ _ => evAt .fst x.ok rfl).as
      (e' := (0 : ℕ → Pair)) (r' := diths) fun _ p => ⟨p.2.trans (by decide), p.1⟩
    refine ((ev_three (x := (0 : Party G → PairStreams × PairStreams)) (r := atSeats t arcs) Ev.blank (y := (0 : Bool → Party G → Vals))
      (r' := sides (fits (2 ^ 39) (atSeats t vals))) (evAt (n := 3) (u := pair (num 0) (num 0)) (.pair (.num 0) (.num 0))
        ⟨⟨Blank.out (r := atSeats t vals) (x := (0 : Party G → Vals)), by decide⟩, ⟨Blank.out (r := atSeats t vals) (x := (0 : Party G → Vals)), by decide⟩, rfl⟩ rfl) D).as fun _ => id).le ?_
    decide +kernel, Sized.out.trans (by decide +kernel)⟩
theorem fresh_made : Made (2 ^ 9) fun g => ∀ (E : Library) [Dice E] (Q : Type) (R : Q → Type) δ (J : Port Q R) u,
    Cost.Ex E δ J u (sample (unif Fresh)) fresh g (2 ^ 23) := by
  have A := column_made 5912 (by decide)
  refine ⟨Cost.times (.num 3) (.num 0) (eachBody A.code), fun E _ Q R δ J u => ?_, Sized.out.trans (by decide +kernel)⟩
  have : Up E u 3 3 (.num 3) 3 := ⟨_, _, rfl, ⟨rfl, le_rfl⟩, by decide +kernel⟩
  have H : Cost.Ex E δ J u (each 3 fun _ => sample (unif (Fin 5912 → Twin))) _ _ _ :=
    Ex.each (s := fun _ => fits _ (table cell)) (h := fun i => A.spec E Q R δ J _)
  exact (inferInstance : Cost.Ex E δ J u (sample (unif Fresh)) _ _ _).mono (fun _ _ p i j => ((p i).1 j).1) (by decide +kernel)

def bentAt (z : World G) (d : Transcript G) (tot : OutputShares) (h : Party G) (l : ℕ → ℕ) (R : Fin 32 → Pair) : OutputShares :=
  bend tot (castK (nth R) id - ∑ j ∈ (least d.task.holders d.task.f).toFinset, standing z d h l j)
theorem bentAt_nx (z : World G) (d tot h l R τ) :
    bentAt z d tot h l R (.nonce τ) = bent (tot (.nonce τ)) (casted (nth R τ - z.otherDithers d h (l τ))) := by
  rw [casted_sub, ← others_eq]; rfl
def aimAt (z : World G) (a : PrepRun G) (tot : OutputShares) (h : Party G) (u : Fresh) : OverIdeal (OutputShares × Vals) := match a.transcript.task with
  | .keygen ρ => makeAim (G.params ρ) (a.transcript.reply 1).sid u
  | .batch _ key K => let o := ((z.peerRun a.transcript h).map z.own).getD ⟨0, 0, 0⟩; let l := liveOf a.transcript.task.candidates (a.transcript.reply 3).audited
    sample (each 32 fun _ => a.transcript.task.excess) >>= fun R => batchAim (key.keyNo, z.committed.length, bentAt z a.transcript tot h l R,
      a.transcript.task.plan.additiveShare a.transcript.task h o, l) K.attempts (a.transcript.task.plan.roundedShare a.transcript.task h o) u
  | .reshare .. => pure (handAim (z.Doomed a.transcript) (tot .keyMask) u, 0)
section
variable {z : World G} {a : PrepRun G} {tot : OutputShares} {h : Party G} {u : Fresh}
theorem aimAt_make {ρ} (e : a.transcript.task = .keygen ρ) : aimAt z a tot h u = makeAim (G.params ρ) (a.transcript.reply 1).sid u := by
  obtain ⟨_, ⟨t, past⟩, _⟩ := a; subst e; rfl
theorem aimAt_batch {S key K} (e : a.transcript.task = .batch S key K) : aimAt z a tot h u = sample (each 32 fun _ => a.transcript.task.excess) >>= fun R =>
    batchAim (key.keyNo, z.committed.length, bentAt z a.transcript tot h (liveOf a.transcript.task.candidates (a.transcript.reply 3).audited) R,
    a.transcript.task.plan.additiveShare a.transcript.task h (((z.peerRun a.transcript h).map z.own).getD ⟨0, 0, 0⟩), liveOf a.transcript.task.candidates (a.transcript.reply 3).audited) K.attempts
    (a.transcript.task.plan.roundedShare a.transcript.task h (((z.peerRun a.transcript h).map z.own).getD ⟨0, 0, 0⟩)) u := by
  obtain ⟨_, ⟨t, past⟩, _⟩ := a; subst e; rfl
theorem aimAt_hand {S key ρ} (e : a.transcript.task = .reshare S key ρ) : aimAt z a tot h u = pure (handAim (z.Doomed a.transcript) (tot .keyMask) u, 0) := by
  obtain ⟨_, ⟨t, past⟩, _⟩ := a; subst e; rfl
end
theorem ex_kind {Q : Type} {R : Q → Type} {δ} {J : Port Q R} {t : Task G} {p : Prog Q R α} {r : Cost.Rep α} {tag c₀ c₁ c₂}
    (h : run E tag v = pure (num t.cap.1, m)) (h₀ : ∀ ρ, t = .keygen ρ → Cost.Ex E δ J v p r c₀ n)
    (h₁ : ∀ S key K, t = .batch S key K → Cost.Ex E δ J v p r c₁ n) (h₂ : ∀ S key ρ, t = .reshare S key ρ → Cost.Ex E δ J v p r c₂ n) :
    Cost.Ex E δ J v p r (Cost.pick tag [c₀, c₁, c₂] 0) (n + 3 * (m + 12)) := by
  have := Programs.sizes
  cases t
  · exact (Ex.pick h rfl (h₀ _ rfl)).mono (fun _ _ => id) (by simp only [Task.cap, this]; omega)
  · exact (Ex.pick h rfl (h₁ _ _ _ rfl)).mono (fun _ _ => id) (by simp only [Task.cap, this]; omega)
  · exact (Ex.pick h rfl (h₂ _ _ _ rfl)).mono (fun _ _ => id) (by simp only [Task.cap, this]; omega)
theorem first_eq (z : World G) (a : PrepRun G) (κ : PrepResult G) {h : Party G} (e : (a.transcript.task.holders \ G.corrupt).min = some h)
    (e' : G.params a.transcript.task.committee = .c32) : firstCommit z a κ = sample (unif (Table G × Fresh)) >>= fun x => aimAt z a (z.secrets a κ) h x.2 >>= fun y =>
      pure (added a.transcript.task (y.1 - z.secrets a κ) y.2 h (a.transcript.task.holders \ G.corrupt, a.transcript.task.receivers \ G.corrupt) x.1) := by
  have o : ((z.peerRun a.transcript h).map z.own).getD ⟨0, 0, 0⟩ = (z.peerRun a.transcript h).elim ⟨0, 0, 0⟩ z.own := by cases z.peerRun a.transcript h <;> rfl
  have q (j) : (if j ∈ a.transcript.task.receivers then a.transcript.task.receivers \ G.corrupt else a.transcript.task.holders \ G.corrupt) = a.transcript.task.padSet j \ G.corrupt := by
    unfold Task.padSet; split_ifs <;> rfl
  unfold added aimAt; simp only [← aimed_eq e, o, q]
  unfold firstCommit; simp only [e]
  obtain ⟨_, ⟨t, past⟩, _⟩ := a
  cases t
  · rfl
  · refine congrArg (Prog.bind _) (funext fun x => Eq.trans ?_ (bind_bind _ _ _).symm)
    refine congrArg (Prog.bind _) (funext fun R => Eq.trans ?_ (bind_bind _ _ _).symm)
    rename_i key _
    refine congrArg₂ Prog.bind (congrArg (each _) (funext fun b => congrArg (fun a => (·.isSome) <$> under key.keyNo (.use (.block _ a)))
      (funext fun i => ?_))) (funext fun _ => ?_)
    · dsimp only at e' ⊢; rw [bentAt_nx, offset_bent, Task.row, e']; rfl
    · unfold batchKeep; simp only [bentAt_nx, lessY_bent]; rfl
  · rfl
theorem first_none (z : World G) (a : PrepRun G) (κ : PrepResult G) (e : (a.transcript.task.holders \ G.corrupt).min = none) : firstCommit z a κ = pure 0 := by
  unfold firstCommit; simp only [e]
section
variable {β : ℕ} {φ : Fees} {δ : ℝ≥0∞}
theorem ex_makeAim {x rid u} (h : Ev E v (x, rid, u) (Cost.both (sized 2) (Cost.both (sized 514) fresh)) c m) :
    Cost.Ex E δ (boxPort β φ) v (makeAim x rid u) aims (.comp makeAim_made.code c) (m + (2 ^ 37 + 5 * φ.move) + 1) :=
  Ex.from h fun w p => makeAim_made.spec E β φ δ ⟨_, w, p⟩
theorem ex_batchAim {z K y u} (h : Ev E v (z, K, y, u) (Cost.both stock (Cost.both (upto 32) (Cost.both (lower 64 (pairs 72)) fresh))) c m) :
    Cost.Ex E δ (boxPort β φ) v (batchAim z K y u) aims (.comp batchAim_made.code c) (m + (2 ^ 43 + 8 * φ.move) + 1) :=
  Ex.from h fun w p => batchAim_made.spec E β φ δ ⟨_, w, p⟩
abbrev lates (t : Task G) : Cost.Rep (Table G) := fun T => streams t fun j i => lateArc (T j i)
theorem ex_lates [Dice E] {t : Task G} (h : Ev E v (seats t) (many cnt 256) c m) : Cost.Ex E δ (boxPort β φ) v (sample (unif (Table G))) (lates t)
    (.comp (lates_made G).code c) (m + 212 * 2 ^ 37 + 1) := Ex.from h fun w => (lates_made G).spec E _ _ δ _ t w
theorem added_late (t : Task G) (D y h S) (T : Table G) : added t D y h S (fun j i => lateArc (T j i)) = added t D y h S T := rfl
end
theorem class_eq [Fair G] {t : Task G} (h : t.Ok) : G.params t.committee = .c32 :=
  (((Fair.ok (G := G)).2 t.committee).2.2.resolve_left (manned_home h).out.ne_empty).2.2
variable (k : Kit G)
theorem bentAt_made : Made (2 ^ 19) fun g => ∀ E β π [Lends E G k β π] n (z : World G) (a : PrepRun G) tot h l R wz wa wt wl wR,
    world β true n z wz → earlyRun β a wa → keep tot wt → lower 32 (upto 63) l wl → table (pairs 70) R wR →
    Ev E (pair (tuple [wz, wa, code h, wl]) (pair wt wR)) (bentAt z a.transcript tot h l R) keep g (2 ^ 45 + (2 ^ 19 + 2 ^ 9) * π) :=
  ⟨_, fun E β π _ n z a tot h l R wz wa wt wl wR hz ha ht hl hR => by
    have A : Ev E (tuple [wz, wa, code h, wl]) a (earlyRun β) _ _ := evAt (placeCode 1) ha (run_place 1 _)
    have T : Ev E (tuple [wz, wa, code h, wl]) a.transcript.task task _ _ := inferInstance
    have S := use2 (ev_id (E := E) (w := tuple [wz, wa, code h, wl]) (r := same (tuple [wz, wa, code h, wl])) (x := ()) rfl)
      (ev_pair (x := a.transcript.task.holders) inferInstance (inferInstance : Ev E _ a.transcript.task.f (upto 63) _ _))
      (e := ∑ j ∈ (least a.transcript.task.holders a.transcript.task.f).toFinset, standing z a.transcript h l j) fun u w p p' =>
        (sum_made (standing_made k).code _).spec G k E β π u _ ⟨_, w, p'⟩ _ fun j _ =>
          p ▸ (standing_made k).spec E β π n z a h l wz wa wl j hz ha hl
    refine (call2 (f := bend) (bend_made.spec E) (evAt (.comp .fst .snd) ht rfl) (call2 (f := (· - ·)) (subK.spec E)
      (call1 (f := fun R => castK (nth R) id) (castR_made.spec E) (evAt (.comp .snd .snd) hR rfl)) S.inRound)).le ?_
    omega, Sized.out.trans (by decide +kernel)⟩
theorem aimAt_made : Made (2 ^ 22) fun g => ∀ E β π [Lends E G k β π] δ [Gauss E δ π] φ n, n < 2 ^ 299 → ∀ (z : World G) a tot h u wz wa wt wu,
    world β true n z wz → earlyRun β a wa → keep tot wt → h ∈ seats a.transcript.task → fresh u wu →
    Cost.Ex E δ (boxPort β φ) (tuple [wz, wa, wt, code h, wu]) (aimAt z a tot h u) aims g
           (if a.transcript.task.receivers = ∅ then 44 * 2 ^ 40 + (2 ^ 19 + 2 ^ 16 + 2 ^ 15 + 2 ^ 11) * π + 8 * φ.move else 2 ^ 46 + 2 ^ 41 + (2 ^ 16 + 2 ^ 15 + 2 ^ 11) * π) := by
  apply Exists.intro; refine ⟨fun E β π l δ _ φ n hn z a tot h u wz wa wt wu hz ha ht hh hu => ?_, ?_⟩
  · have at' {α} {r : Cost.Rep α} {x : α} (i : ℕ) (p : r x (place i (tuple [wz, wa, wt, code h, wu]))) := evAt (E := E) (placeCode i) p (run_place i _)
    have A := at' 1 ha; have U := at' 4 hu; have Z := at' 0 hz
    have H := at' (r := fun (j : Party G) w => w = code j) (x := h) 3 rfl
    have D : Ev E (tuple [wz, wa, wt, code h, wu]) a.transcript _ _ _ := inferInstance
    have T : Ev E (tuple [wz, wa, wt, code h, wu]) a.transcript.task task _ _ := inferInstance
    have R (i : ℕ) (e : i < 4) := use2 D (evAt (r := upto 128) (x := i) (.num i) ⟨rfl, by omega⟩ rfl)
      fun u w p p' => (reply_made G).spec E β a.transcript i u w (lends_low l (by decide)) p p'
    have tag : run E (.comp .fst (.comp (placeCode 0) (.comp (placeCode 1) (placeCode 1)))) (tuple [wz, wa, wt, code h, wu]) =
        pure (num a.transcript.task.cap.1, 11) := by
      rw [← show (place 0 (place 1 wa)).fst = num a.transcript.task.cap.1 by rw [ha.2.2.1.1.1.1]; cases a.transcript.task <;> rfl]; rfl
    have make ρ (e : a.transcript.task = .keygen ρ) := by
      have R₁ := R 1 (by decide)
      have P := T.comp (e' := ρ) fun w p => evAt .snd (task_make (e ▸ p)).2 rfl
      exact ex_makeAim (β := β) (φ := φ) (δ := δ) (ev_pair (x := G.params ρ) inferInstance (ev_pair (x := (a.transcript.reply 1).sid) inferInstance U))
    have hand : Cost.Ex E δ (boxPort β φ) (tuple [wz, wa, wt, code h, wu]) (pure (handAim (z.Doomed a.transcript) (tot .keyMask) u, 0)) aims _ _ :=
      Ex.pure (h := ev_pair ((ev_pair (use2 Z A fun u w p p' => (doomed_made k).spec E β π n z a u w p p') (ev_pair
        (ev_under .keyMask 1 (at' 2 ht)) U)).comp
        fun w p => handAim_made.spec E ⟨_, w, p⟩) Ev.blank)
    have batch S key K (e : a.transcript.task = .batch S key K) := by
      have R₃ := R 3 (by decide)
      have P := T.comp (e' := (S, key, K)) fun w p => evAt .snd (task_batch (e ▸ p)).2 rfl
      have Y := P.comp (e' := key) fun u p => evAt (.comp .fst .snd) p.2.1 rfl
      have X := P.comp (e' := K) fun u p => evAt (.comp .snd .snd) p.2.2 rfl
      have O := (inferInstance : Ev E (tuple [wz, wa, wt, code h, wu]) key.keyNo _ _ _).as (r' := sized (2 ^ 16)) fun _ => sized_le (by decide)
      have N := (ev_count (inferInstance : Ev E (tuple [wz, wa, wt, code h, wu]) z.committed _ _ _) (fun _ p => p.1) hz.1.2.2).cnt (by omega)
      have L := (ev_pair (inferInstance : Ev E (tuple [wz, wa, wt, code h, wu]) a.transcript.task.candidates (upto 64) _ _)
        (inferInstance : Ev E (tuple [wz, wa, wt, code h, wu]) (a.transcript.reply 3).audited audits _ _)).comp
        (e' := liveOf a.transcript.task.candidates (a.transcript.reply 3).audited) (r' := lower 32 (upto 63)) fun w p => liveOf_made.spec E ⟨_, w, p⟩
      have X' : Ev E (tuple [wz, wa, wt, code h, wu]) K.attempts _ _ _ := inferInstance
      have F := Ex.from (inferInstance : Ev E (tuple [wz, wa, wt, code h, wu]) a.transcript.task.f (upto 63) _ _) fun w p =>
        p.1 ▸ excess_made.spec G E δ π _ _ (boxPort β φ) a.transcript.task (task_f T.ok).1 p.2 (class_eq T.ok)
      have M := Ev.caseOption (·.getD ⟨0, 0, 0⟩) (use3 Z A H fun u u' _ p p' q => q ▸ (mateOwn_made k).spec E β π n z a h u u' p p')
        (noOwn_made.spec G E a.transcript.task _) fun y => ev_snd y.ok
      have B := ev_three T H M
      have sh w (p : ∃ u u' u'', w = tuple [u, u', u''] ∧ task a.transcript.task u ∧ u' = code h ∧ own a.transcript.task (((z.peerRun a.transcript h).map z.own).getD ⟨0, 0, 0⟩) u'') :
          Ev E w (a.transcript.task.plan.additiveShare a.transcript.task h (((z.peerRun a.transcript h).map z.own).getD ⟨0, 0, 0⟩),
            a.transcript.task.plan.roundedShare a.transcript.task h (((z.peerRun a.transcript h).map z.own).getD ⟨0, 0, 0⟩)) (Cost.both vecP (lower 64 (pairs 72)))
            (.pair (shareAt_made k).code (yAt_made k).code) (97 * 2 ^ 34 + 2 ^ 9 * π + (99 * 2 ^ 34 + 2 ^ 9 * π) + 1) := by
        obtain ⟨u₁, _, u₃, rfl, p₁, rfl, p₃⟩ := p
        exact ev_pair ((shareAt_made k).spec E β π _ h _ u₁ u₃ p₁ hh p₃) ((yAt_made k).spec E β π _ h _ u₁ u₃ p₁ hh p₃)
      have V (x : Held (table (pairs 70) : Cost.Rep (Fin 32 → Pair))) := use2 (v := pair (tuple [wz, wa, wt, code h, wu]) x.w)
        (Z.two (A.two (H.two (L.two evEnd)))).inRound ((at' 2 ht).inRound.two (ev_snd x.ok))
        (e := bentAt z a.transcript tot h (liveOf a.transcript.task.candidates (a.transcript.reply 3).audited) x.a) (s := keep) (by
          rintro _ _ ⟨_, _, rfl, p₀, _, _, rfl, p₁, _, _, rfl, rfl, _, _, rfl, p₂, rfl⟩ ⟨_, _, rfl, p₃, p₄⟩
          exact (bentAt_made k).spec E β π n z a tot h _ _ _ _ _ _ _ p₀ p₁ p₃ p₂ p₄)
      exact Ex.next (k := fun R => batchAim (key.keyNo, z.committed.length, bentAt z a.transcript tot h (liveOf a.transcript.task.candidates (a.transcript.reply 3).audited) R,
        a.transcript.task.plan.additiveShare a.transcript.task h (((z.peerRun a.transcript h).map z.own).getD ⟨0, 0, 0⟩), liveOf a.transcript.task.candidates (a.transcript.reply 3).audited) K.attempts
        (a.transcript.task.plan.roundedShare a.transcript.task h (((z.peerRun a.transcript h).map z.own).getD ⟨0, 0, 0⟩)) u) F fun x => ex_batchAim (β := β) (φ := φ) (δ := δ) ((B.comp sh).inRound.keep fun w p =>
        ev_pair (ev_pair O.inRound.inRound (ev_pair N.inRound.inRound (ev_pair (V x).inRound (ev_pair (evAt (.comp .fst .snd) p.1 rfl)
          L.inRound.inRound)))) (ev_pair X'.inRound.inRound (ev_pair (evAt (.comp .snd .snd) p.2 rfl) U.inRound.inRound)))
    refine (ex_kind (n := (if a.transcript.task.receivers = ∅ then 44 * 2 ^ 40 + (2 ^ 19 + 2 ^ 16 + 2 ^ 15 + 2 ^ 11) * π + 8 * φ.move else 2 ^ 46 + 2 ^ 41 + (2 ^ 16 + 2 ^ 15 + 2 ^ 11) * π) - 100) tag
      (fun ρ e => aimAt_make e ▸ (make ρ e).mono (fun _ _ => id) ?a) (fun S key K e => aimAt_batch e ▸ (batch S key K e).mono (fun _ _ => id) ?b)
      fun S key ρ e => aimAt_hand e ▸ hand.mono (fun _ _ => id) ?c).mono (fun _ _ => id) ?d
    all_goals clear make batch hand tag R T D H Z U A at'
    case a => rw [if_pos (by rw [e]; rfl)]; simp only [Programs.sizes]; omega
    case b => rw [if_pos (by rw [e]; rfl)]; simp only [Programs.sizes]; omega
    case c =>
      have ok : (Task.reshare S key ρ : Task G).Ok := e ▸ ha.2.2.1.1.2.1
      rw [if_neg (by rw [e]; exact ok.2.2.2.2.2.ne_empty)]; omega
    split_ifs <;> omega
  · exact Sized.out.trans (by decide +kernel)
theorem ex_aimAt {β π} [Lends E G k β π] {δ φ n} [Gauss E δ π] (hn : n < 2 ^ 299) {z : World G} {a tot h u c₀ c₁ c₂ c₃ c₄ m₀ m₁ m₂ m₃ m₄}
    (h₀ : Ev E v z (world β true n) c₀ m₀) (h₁ : Ev E v a (earlyRun β) c₁ m₁) (h₂ : Ev E v tot keep c₂ m₂) (h₃ : Ev E v h seat c₃ m₃)
    (h₄ : Ev E v u fresh c₄ m₄) (e : h ∈ seats a.transcript.task) : Cost.Ex E δ (boxPort β φ) v (aimAt z a tot h u) aims
      (.comp (aimAt_made k).code (.pair c₀ (.pair c₁ (three c₂ c₃ c₄)))) (m₀ + (m₁ + (m₂ + m₃ + m₄ + 4) + 1) + 1 +
        (if a.transcript.task.receivers = ∅ then 44 * 2 ^ 40 + (2 ^ 19 + 2 ^ 16 + 2 ^ 15 + 2 ^ 11) * π + 8 * φ.move else 2 ^ 46 + 2 ^ 41 + (2 ^ 16 + 2 ^ 15 + 2 ^ 11) * π) + 1) :=
  Ex.from (h₀.two (h₁.two (ev_three h₂ h₃ h₄))) (by
    rintro _ ⟨u₀, _, rfl, p₀, u₁, _, rfl, p₁, u₂, _, u₄, rfl, p₂, ⟨rfl, -⟩, p₄⟩
    exact (aimAt_made k).spec E β π δ φ n hn z a _ _ _ u₀ u₁ u₂ u₄ p₀ p₁ p₂ e p₄)
theorem ev_added {β π} [Lends E G k β π] {t : Task G} {D y h S T c₀ c₁ c₂ c₃ c₄ c₅ m₀ m₁ m₂ m₃ m₄ m₅}
    (h₀ : Ev E v t task c₀ m₀) (h₁ : Ev E v D keep c₁ m₁) (h₂ : Ev E v y vals c₂ m₂) (h₃ : Ev E v h seat c₃ m₃)
    (h₄ : Ev E v S (Cost.both seatSet seatSet) c₄ m₄) (h₅ : Ev E v T (streams t) c₅ m₅) (e : S.1 ⊆ t.parties) (e' : S.2 ⊆ t.receivers) : Ev E v (added t D y h S T) (atSeats t keep)
      (.comp (added_made k).code (.pair c₀ (.pair c₁ (.pair c₂ (three c₃ c₄ c₅)))))
      (m₀ + (m₁ + (m₂ + (m₃ + m₄ + m₅ + 4) + 1) + 1) + 1 + (21 * 2 ^ 46 + (2 ^ 19 + 2 ^ 11) * π) + 1) :=
  (h₀.two (h₁.two (h₂.two (ev_three h₃ h₄ h₅)))).comp (by
    rintro _ ⟨u₀, _, rfl, p₀, u₁, _, rfl, p₁, u₂, _, rfl, p₂, u₃, u₄, u₅, rfl, p₃, p₄, p₅⟩
    exact (added_made k).spec E β π _ _ _ _ _ _ u₀ u₁ u₂ u₃ u₄ u₅ p₀ p₁ p₂ p₃ p₄ p₅ e e')
def finishing (z : World G) (a : PrepRun G) (tot : OutputShares) (h : Party G) : OverIdeal (Party G → OutputShares) :=
  sample (unif (Table G)) >>= fun x => sample (unif Fresh) >>= fun u => aimAt z a tot h u >>= fun y =>
    pure (added a.transcript.task (y.1 - tot) y.2 h (a.transcript.task.holders \ G.corrupt, a.transcript.task.receivers \ G.corrupt) x)
theorem finishing_made : Made (2 ^ 23) fun c => ∀ E β π [Lends E G k β π] δ [Gauss E δ π] φ n, n < 2 ^ 299 → ∀ (z : World G) a tot h wz wa wκ wt wh,
    world β true n z wz → earlyRun β a wa → keep tot wt → seat h wh → h ∈ seats a.transcript.task →
    Cost.Ex E δ (boxPort β φ) (pair (pair (tuple [wz, wa, wκ]) wh) wt) (finishing z a tot h) (atSeats a.transcript.task keep) c
           (43 * 2 ^ 45 + (2 ^ 19 + 2 ^ 12) * π +
             if a.transcript.task.receivers = ∅ then 44 * 2 ^ 40 + (2 ^ 19 + 2 ^ 16 + 2 ^ 15 + 2 ^ 11) * π + 8 * φ.move else 2 ^ 46 + 2 ^ 41 + (2 ^ 16 + 2 ^ 15 + 2 ^ 11) * π) := by
  apply Exists.intro; refine ⟨fun E β π l δ _ φ n hn z a tot h wz wa wκ wt wh hz ha ht hh e => ?_, ?_⟩
  · have Z : Ev E (tuple [wz, wa, wκ]) z _ _ _ := evAt (placeCode 0) hz (run_place 0 _)
    have A : Ev E (tuple [wz, wa, wκ]) a (earlyRun β) _ _ := evAt (placeCode 1) ha (run_place 1 _)
    have T : Ev E (tuple [wz, wa, wκ]) a.transcript.task task _ _ := inferInstance
    have S : Ev E (tuple [wz, wa, wκ]) (a.transcript.task.holders \ G.corrupt, a.transcript.task.receivers \ G.corrupt) _ _ _ := ev_pair inferInstance inferInstance
    have L := (inferInstance : Ev E (tuple [wz, wa, wκ]) (seats a.transcript.task) _ _ _).as (r' := many cnt 256)
      fun _ p => many_mono (fun _ _ => sized_le (by decide)) p p.1
    have last (x : Held (lates a.transcript.task)) (u : Held fresh) (y : Held aims) :=
      ev_added k (v := pair (pair (pair (pair (pair (tuple [wz, wa, wκ]) wh) wt) x.w) u.w) y.w) T.inRound.inRound.inRound.inRound.inRound
        (D := y.a.1 - tot) (call2 (f := (· - ·)) (subK.spec E) (evAt (.comp .fst .snd) y.ok.1 rfl) (ev_snd ht).inRound.inRound.inRound)
        (evAt (.comp .snd .snd) y.ok.2 rfl) (ev_snd hh).inRound.inRound.inRound.inRound S.inRound.inRound.inRound.inRound.inRound
        (T := fun j i => lateArc (x.a j i)) (ev_snd (r := streams a.transcript.task) x.ok).inRound.inRound (sdiff_subset.trans (holders_sub _)) sdiff_subset
    have aim (x : Held (lates a.transcript.task)) (u : Held fresh) :=
      ex_aimAt k (v := pair (pair (pair (pair (tuple [wz, wa, wκ]) wh) wt) x.w) u.w) (δ := δ) (φ := φ) hn Z.inRound.inRound.inRound.inRound
        A.inRound.inRound.inRound.inRound (ev_snd ht).inRound.inRound (ev_snd hh).inRound.inRound.inRound (ev_snd u.ok) e
    have K₃ (x : Held (lates a.transcript.task)) (u : Held fresh) := Ex.next (k := fun y => pure (added a.transcript.task (y.1 - tot) y.2 h (a.transcript.task.holders \ G.corrupt, a.transcript.task.receivers \ G.corrupt) x.a)) (aim x u)
      fun y => @Ex.pure _ _ _ δ (boxPort β φ) E _ _ _ _ (added a.transcript.task (y.a.1 - tot) y.a.2 h (a.transcript.task.holders \ G.corrupt, a.transcript.task.receivers \ G.corrupt) x.a) (added_late a.transcript.task _ _ _ _ x.a ▸ last x u y)
    have K₂ (x : Held (lates a.transcript.task)) := Ex.next (k := fun u => aimAt z a tot h u >>= fun y =>
      pure (added a.transcript.task (y.1 - tot) y.2 h (a.transcript.task.holders \ G.corrupt, a.transcript.task.receivers \ G.corrupt) x.a)) (fresh_made.spec E _ _ δ (boxPort β φ) _) (K₃ x)
    have K₁ := Ex.next (k := fun x => sample (unif Fresh) >>= fun u => aimAt z a tot h u >>= fun y =>
      pure (added a.transcript.task (y.1 - tot) y.2 h (a.transcript.task.holders \ G.corrupt, a.transcript.task.receivers \ G.corrupt) x)) (ex_lates (L.inRound (s := wh)).inRound) K₂
    refine K₁.mono (fun _ _ => id) ?_
    clear K₁ K₂ K₃ aim last L S T A Z
    split_ifs <;> omega
  · exact Sized.out.trans (by decide +kernel)
def firstFee (π f : ℕ) (t : Task G) : ℕ :=
  if t.receivers = ∅ then 64 * Early.outsFor t + 54 * 2 ^ 45 + (2 ^ 20 + 2 ^ 19 + 2 ^ 17 + 2 ^ 15) * π + 8 * f
  else 128 * Early.outsFor t + 64 * 2 ^ 45 + (2 ^ 20 + 2 ^ 19 + 2 ^ 17 + 2 ^ 16 + 2 ^ 13) * π
theorem first_proved : Made (2 ^ 25 + 2 ^ 24) fun c => ∀ E β π [Lends E G k β π] δ [Gauss E δ π] φ n, n < 2 ^ 299 → ∀ (z : World G) a κ wz wa wκ,
    world β true n z wz → earlyRun β a wa → passedBy β a κ wκ → Cost.Ex E δ (boxPort β φ) (tuple [wz, wa, wκ]) (firstCommit z a κ)
      (atSeats a.transcript.task keep) c (firstFee π φ.move a.transcript.task) := by
  apply Exists.intro; refine ⟨fun E β π l δ _ φ n hn z a κ wz wa wκ hz ha hκ => ?_, ?_⟩
  · have Z : Ev E (tuple [wz, wa, wκ]) z _ _ _ := evAt (placeCode 0) hz (run_place 0 _)
    have A : Ev E (tuple [wz, wa, wκ]) a (earlyRun β) _ _ := evAt (placeCode 1) ha (run_place 1 _)
    have T : Ev E (tuple [wz, wa, wκ]) a.transcript.task task _ _ := inferInstance
    have S : Ev E (tuple [wz, wa, wκ]) (a.transcript.task.holders \ G.corrupt) seatSet _ _ := inferInstance
    have sub (j) (e : j ∈ a.transcript.task.holders \ G.corrupt) : j ∈ seats a.transcript.task := mem_seats.2 (mem_union_left _ (holders_sub _ (mem_sdiff.1 e).1))
    have M : Ev (α := Option (Party G)) E (tuple [wz, wa, wκ]) (a.transcript.task.holders \ G.corrupt).min (maybe fun j w => seat j w ∧ (a.transcript.task.holders \ G.corrupt).min = some j) _ _ :=
      (inferInstance : Ev (α := Option (Party G)) E (tuple [wz, wa, wκ]) (a.transcript.task.holders \ G.corrupt).min (maybe seat) _ _).as fun w p => by
        have (o : Option (Party G)) (e : (a.transcript.task.holders \ G.corrupt).min = o) (p : maybe seat o w) :
            maybe (fun j w => seat j w ∧ (a.transcript.task.holders \ G.corrupt).min = some j) o w := by cases o; exacts [p, ⟨p.1, p.2, e⟩]
        exact this _ rfl p
    have tot := (totals_made k).spec E β π n z a κ wz wa wκ hz ha hκ
    have rest (h : Held fun j w => seat j w ∧ (a.transcript.task.holders \ G.corrupt).min = some j) := Ex.once (δ := δ) (J := boxPort β φ)
      (fun tot => finishing z a tot h.a) (tot.inRound (s := h.w)) fun tot =>
        (finishing_made k).spec E β π δ φ n hn z a tot.a h.a wz wa wκ tot.w h.w hz ha tot.ok h.ok.1 (sub _ (mem_of_min h.ok.2))
    have yes (h : Held fun j w => seat j w ∧ (a.transcript.task.holders \ G.corrupt).min = some j) := (rest h).alike (p := firstCommit z a κ) (by
      rw [first_eq z a κ h.ok.2 (class_eq T.ok), unif_pair]
      refine ((alike_bind _ _).bind_left _).trans ?_
      change Alike (Prog.bind (Prog.bind _ _) _) _
      rw [bind_bind]
      exact Alike.bind_right _ fun x => ((alike_map _ _).bind_left _).trans (by
        change Alike (Prog.bind (Prog.bind _ _) _) _
        rw [bind_bind]; exact .refl _)) (by
      rw [first_eq z a κ h.ok.2 (class_eq T.ok), unif_pair]
      exact .right fun x => .right fun y => .left (x, y) (.refl _))
    have no : Cost.Ex E δ (boxPort β φ) (tuple [wz, wa, wκ]) (pure 0) (atSeats a.transcript.task keep) (.num 0) 1 := Ex.pure (h := Ev.blank)
    have K := Ex.caseOption (α := Party G) (o := (a.transcript.task.holders \ G.corrupt).min)
      (fun o => if o = (a.transcript.task.holders \ G.corrupt).min then firstCommit z a κ else pure 0) M (c' := .num 0) (n' := 1)
      (show Cost.Ex E δ (boxPort β φ) _ _ (atSeats a.transcript.task keep) _ _ by split_ifs with e; exacts [first_none z a κ e.symm ▸ no, no])
      fun h => (yes h).alike (by split_ifs with e; exacts [.refl _, absurd h.ok.2.symm e])
        (by split_ifs with e; exacts [.refl _, absurd h.ok.2.symm e])
    refine (K.alike (by split_ifs with e; exacts [.refl _, absurd rfl e]) (by split_ifs with e; exacts [.refl _, absurd rfl e])).mono (fun _ _ => id) ?_
    clear K no yes rest tot M S T A Z
    unfold firstFee; split_ifs <;> omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Programs.Simulator
