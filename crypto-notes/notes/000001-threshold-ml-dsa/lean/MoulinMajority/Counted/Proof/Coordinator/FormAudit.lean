import MoulinMajority.Counted.Proof.Coordinator.FormTests
import MoulinMajority.Counted.Proof.Programs.SeatKey
open Cost Moulin MoulinMajority.ByteBlame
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
open MoulinMajority.Counted.Cheaters.Pack (olds_in)

theorem sum_places (g : X → ℤ) : ∀ L : List X, ∑ a ∈ range L.length, L[a]?.elim 0 g = (L.map g).sum
  | [] => by simp
  | x :: L => by rw [List.length_cons, sum_range_succ']; simp [sum_places g L, add_comm]
theorem evSumZ {g : ℕ → ℤ} {N o : ℕ} (hn : Ev E v n (upto N) c' o) (h : ∀ i : Cost.Held (upto N), Ev E (pair v i.w) (g i.a) (sized b) c m) :
    Ev E v (∑ i ∈ range n, g i) (sized (wd N + b + 2)) (upToBy c' (.pair (.num 0) (.num 0)) (.comp add_made.code (.pair .snd (.comp c .fst))))
      (N * (1 + (1 + m + 1) + 1 + (12 * (wd N + b + 2 + b) + 120) + 1 + 2 * N.size + 17) + 3 + o + 9) := have : Up E v n N c' o := ⟨hn⟩; inferInstance
theorem flat_made : Made (2 ^ 9) fun c => ∀ E (z : Cost.Held (Cost.both (pairs 70) (sized (α := ℕ) 20))), Ev E z.w (flat z.a.1 z.a.2) (sized 70) c (2 ^ 9) :=
  ⟨_, fun E z => by
    have : Has (Cost.both (Cost.both (table (sized 70)) (table (sized 70))) (sized 20)) z.a z.w := ⟨z.ok.1.1, z.ok.2⟩
    exact Ev.le (by unfold flat nth; exact ev_into) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {p : Pair} [h : Want E v (p, n) (Cost.both (pairs 70) (sized 20)) c m] : Ev E v (flat p n) (sized 70) (.comp flat_made.code c) (m + 2 ^ 9 + 1) :=
  call1 (f := fun y : Pair × ℕ => flat y.1 y.2) (flat_made.spec E) h.out
def seedAt (d : List (Party G × List (ℕ × Pair))) (i : Party G) (c : ℕ) : Option Pair := ((d.lookup i).getD []).lookup c
theorem seedAt_made : Made (2 ^ 10) fun c => ∀ (G : Setup) E (z : Cost.Held (Cost.both shown (Cost.both (seat (G := G)) (sized (α := ℕ) 20)))),
    Ev E z.w (seedAt z.a.1 z.a.2.1 z.a.2.2) (maybe (pairs 70)) c (2 ^ 17) := by
  apply Exists.intro; refine ⟨fun G E z => ?_, ?_⟩
  · have A : Ev E z.w (z.a.1.lookup z.a.2.1) (maybe (many (Cost.both cnt (pairs 70)) 129)) _ _ := Ev.want
    have A : Ev E z.w ((z.a.1.lookup z.a.2.1).getD []) (many (Cost.both cnt (pairs 70)) 129) _ _ := Ev.want
    apply Ev.le
    · unfold seedAt; exact Ev.want
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
instance {d} {o : ℕ} [h : Want E v (d, i, o) (Cost.both shown (Cost.both seat (sized 20))) c m] :
    Ev E v (seedAt d i o) (maybe (pairs 70)) (.comp seedAt_made.code c) (m + 2 ^ 17 + 1) := h.out.comp fun u p => seedAt_made.spec G E ⟨_, u, p⟩
def noise (R : List (Party G)) (d : List (Party G × List (ℕ × Pair))) (c n : ℕ) : ℤ :=
  ∑ a ∈ range R.length, R[a]?.elim 0 fun i => (seedAt d i c).elim 0 fun p => flat p n
theorem noise_made : Made (2 ^ 12) fun c => ∀ (G : Setup) E
    (z : Cost.Held (Cost.both (many (seat (G := G)) 128) (Cost.both shown (Cost.both (sized (α := ℕ) 20) (sized (α := ℕ) 20))))),
    Ev E z.w (noise z.a.1 z.a.2.1 z.a.2.2.1 z.a.2.2.2) (sized 81) c (2 ^ 25) := by
  apply Exists.intro; refine ⟨fun G E z => ?_, ?_⟩
  · have A : Ev E z.w z.a.1.length (upto 128) _ _ := Ev.want
    have (a : Cost.Held (upto 128)) : Ev E (pair z.w a.w) z.a.1[a.a]? (maybe seat) _ _ := Ev.want
    have (a : Cost.Held (upto 128)) (i : Cost.Held (seat (G := G))) : Ev E (pair (pair z.w a.w) i.w)
      ((seedAt z.a.2.1 i.a z.a.2.2.1).elim 0 fun p => flat p z.a.2.2.2) _ _ _ := Ev.wantCode
    have (a : Cost.Held (upto 128)) : Ev E (pair z.w a.w) (z.a.1[a.a]?.elim 0 fun i => (seedAt z.a.2.1 i z.a.2.2.1).elim 0 fun p => flat p z.a.2.2.2)
      _ _ _ := Ev.wantCode
    apply Ev.le
    · exact Ev.within (evSumZ A this) (by decide +kernel)
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem rowAt_made : Made (2 ^ 6) fun c => ∀ E (z : Cost.Held (Cost.both (Cost.both (upto (2 ^ 17)) (table (α := ℕ) (sized (α := Bool) 2)))
    (Cost.both (sized (α := ℕ) 20) (sized (α := ℕ) 20)))), Ev E z.w (z.a.1.2 (z.a.1.1 * z.a.2.1 + z.a.2.2)) (sized 2) c (2 ^ 10) :=
  ⟨_, fun E z => Ev.le Ev.want (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem evRow {y : ℕ → ℕ → Bool} {g : ℕ} (h : Ev E v (y, g, n) (Cost.both rows (Cost.both (sized 20) (sized 20))) c m) :
    Ev E v (y g n) (sized 2) (.comp rowAt_made.code c) (m + 2 ^ 10 + 1) := h.comp fun u ⟨⟨_, s, p, q, T, _, H⟩, e⟩ =>
  evAs (H g n) <| rowAt_made.spec E ⟨((s, y 0), g, n), u, ⟨⟨q, p⟩, T⟩, e⟩
def gap (R : List (Party G)) (d : List (Party G × List (ℕ × Pair))) (A : List ℕ) (y : Vals) (n : ℕ) : ℤ :=
  (lit Moulin.P : ℕ) * ((y (2816 * A.getD (n / 2816) 0 + n % 2816)).2.val : ℤ) - noise R d (A.getD (n / 2816) 0) (n % 2816)
def Within (K R : ℕ) (rows : ℕ → ℕ → Bool) (Z : ℕ → ℤ) (y : Vals) : Prop := ∀ g < 40,
  500 * (((∑ n ∈ range (2816 * K), if rows g n = true then Z n else 0) + (((lit Moulin.P * (y g).2.val : ℕ) : ℤ) - ((lit q * (y g).1.val : ℕ) : ℤ)) : ℤ) :
    ZMod (Moulin.P * q)).valMinAbs ^ 2 ≤ ((8027 * (2816 * K * R) * (lit Moulin.P * lit Moulin.P) : ℕ) : ℤ)
theorem flat_zero (n : ℕ) : flat (0 : Pair) n = 0 := by unfold flat nth; split_ifs <;> rfl
theorem audits_eq (h : ByteBlame.RoundLog G) (r : Broadcast G) (y : Party G → ByteBlame.Parts G) (d) : Audits l h r y d ↔
    ((fit G.point l.task.signers l.task.f fun i => (y i).toCoordinator).map (· 0)).elim False (Within l.task.audits #l.task.rounders r.rows
      (gap (l.task.rounders.sort (· ≤ ·)) d (r.audited.sort (· ≤ ·)) (dyOf l.task h))) := by
  unfold Audits RoundLog.audit
  dsimp only
  cases fit G.point l.task.signers l.task.f fun i => (y i).toCoordinator with
  | none => simp
  | some C =>
    simp only [Option.mem_def, Option.some.injEq, exists_eq_left', Option.map_some, Option.elim_some, Within]
    refine forall₂_congr fun g _ => Iff.of_eq ?_
    have e (c n : ℕ) : ∑ i ∈ l.task.rounders, flat ((((d.lookup i).getD []).lookup ((2816 * c + n % 2816) / 2816)).getD 0) ((2816 * c + n % 2816) % 2816) =
        noise (l.task.rounders.sort (· ≤ ·)) d c (n % 2816) := by
      rw [noise, sum_places, ← sum_sort, show (2816 * c + n % 2816) / 2816 = c by omega, show (2816 * c + n % 2816) % 2816 = n % 2816 by omega]
      exact sum_congr rfl fun i _ => by unfold seedAt; cases List.lookup c _ <;> simp [flat_zero]
    simp only [e, dy_eq, ← sum_filter, gap, lit, sum_sub_distrib, ← mul_sum]
    congr 5; push_cast; ring
instance : NeZero (Moulin.P * q) := ⟨by decide⟩
theorem within_made : Made (2 ^ 12) fun c => ∀ E (z : Cost.Held (Cost.both (Cost.both (upto 32) (upto 256)) (Cost.both rows (Cost.both (lower 90113 (sized (α := ℤ) 90)) vals)))),
    Ev E z.w (Within z.a.1.1 z.a.1.2 z.a.2.1 z.a.2.2.1 z.a.2.2.2) (sized 2) c (2 ^ 36) :=
  ⟨_, fun E z => by
    have (g : Cost.Held (upto 40)) (n : Cost.Held (upto (2816 * 32))) :=
      evRow (E := E) (v := pair (pair z.w g.w) n.w) (y := z.a.2.1) (g := g.a) (n := n.a) ev_into
    exact Ev.le (by unfold Within; exact Ev.want) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem gap_made : Made (2 ^ 13) fun c => ∀ (G : Setup) E
    (z : Cost.Held (Cost.both (many (seat (G := G)) 128) (Cost.both shown (Cost.both (many (upto 63) 64) vals)))),
    Ev E z.w (gap z.a.1 z.a.2.1 z.a.2.2.1 z.a.2.2.2) (lower 90113 (sized 90)) c (2 ^ 43) :=
  ⟨_, fun G E z => Ev.le (ev_lower (ev_upto (N := 90113) (by decide)) fun n _ => by
    have := call1 (f := fun y : _ × _ × ℕ × ℕ => noise y.1 y.2.1 y.2.2.1 y.2.2.2) (noise_made.spec G E)
      (ev_into (v := pair z.w n.w) (e := (z.a.1, z.a.2.1, z.a.2.2.1.getD (n.a / 2816) 0, n.a % 2816))
        (r := Cost.both (many seat 128) (Cost.both shown (Cost.both (sized 20) (sized 20)))))
    have : Ev E (pair z.w n.w) (z.a.2.2.2 (2816 * z.a.2.2.1.getD (n.a / 2816) 0 + n.a % 2816)).2.val _ _ _ := Ev.wantCode
    unfold gap; exact Ev.within Ev.wantCode (by decide +kernel)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
variable (G) in
theorem audits_forms : Forms G (2 ^ 18) (onLink (G := G) fun β t => Cost.both (past β t) (Cost.both (common β) (Cost.both (msgs t) shown)))
    (fun x => Audits x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) (fun _ _ => sized 2) auditsFee := by
  apply Exists.intro; refine ⟨fun k E β π _ x w h => ?_, ?_⟩
  · beta_reduce
    have := has_link h
    have F := fit_of h.1
    have O := evIn (t := x.1.task) (inferInstance : Ev E w (x.1.task.signers.sort (· ≤ ·)) _ _ _) Wire.signers_sub (length_packSeats F.ok true)
    have B := ev_fit (E := E) (v := w) (S := x.1.task.signers) (y := fun i => (x.2.2.2.1 i).toCoordinator) (f := x.1.task.f) ((signers_sub _).trans F.ok.1)
      (by have := task_f (after_ok F.ok); rw [after_f, after_old] at this; omega) ev_into
    have (z : Cost.Held (lower (x.1.task.f + 1) vals)) : Ev E (pair w z.w) (z.a 0) _ _ _ := ev_at (ev_snd z.ok) (ev_num 0 1) (by omega)
    have C : Ev E w ((fit G.point x.1.task.signers x.1.task.f fun i => (x.2.2.2.1 i).toCoordinator).map (· 0)) (maybe vals) _ _ := Ev.want
    have D := call1 (f := fun y : _ × _ × _ × Vals => gap y.1 y.2.1 y.2.2.1 y.2.2.2) (gap_made.spec G E)
      (ev_pair (rounders_in (t := x.1.task) inferInstance) (ev_pair (inferInstance : Ev E w x.2.2.2.2 _ _ _) (ev_pair
        (inferInstance : Ev E w (x.2.2.1.audited.sort (· ≤ ·)) _ _ _) ((dy_forms G).call (evOn (x := x.2.1) h.1.2 inferInstance inferInstance)))))
    apply Ev.le
    · apply Ev.test (e := (audits_eq ..).symm) (a := 2)
      apply Ev.caseOption (fun o : Option Vals => o.elim False (Within x.1.task.audits #x.1.task.rounders x.2.2.1.rows
        (gap (x.1.task.rounders.sort (· ≤ ·)) x.2.2.2.2 (x.2.2.1.audited.sort (· ≤ ·)) (dyOf x.1.task x.2.1)))) C (ev_false id)
      intro z
      have A := ev_pair (Ev.want (E := E) (v := pair w z.w) (e := (x.1.task.audits, #x.1.task.rounders)) (r := Cost.both (upto 32) (upto 256)))
        (ev_pair (inferInstance : Ev E _ x.2.2.1.rows rows _ _) (ev_pair D.inRound (ev_snd z.ok)))
      exact A.comp (e' := Within x.1.task.audits #x.1.task.rounders x.2.2.1.rows
        (gap (x.1.task.rounders.sort (· ≤ ·)) x.2.2.2.2 (x.2.2.1.audited.sort (· ≤ ·)) (dyOf x.1.task x.2.1)) z.a) fun u p => within_made.spec E ⟨_, u, p⟩
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Cheaters.Form
