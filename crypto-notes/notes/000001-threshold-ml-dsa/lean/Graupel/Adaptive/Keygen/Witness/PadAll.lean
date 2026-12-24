import Graupel.Adaptive.Keygen.Witness.PadRun
import Graupel.Adaptive.Keygen.Witness.PadIdle
/-! # The game with pads: the claims -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Control.Padding
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_bind sure_map sure_serve_bind sure_pure Opens)
open Graupel.Keygen.Whole (View Point Padded Public honest)
open Graupel.Keygen.Whole.Control (Sizes)
open Graupel.Keygen.Whole.Relay (Path Gives mem_honest keeps_same t_true opens_at)
open Plan
attribute [local irreducible] rowsUnderSk rowsUnderOk Keygen.Whole.places Keygen.Whole.group Keygen.Whole.Group.read Keygen.Whole.phi
variable {T N : ℕ} {D : Tape} {E : Evaluator} {F : Primitives E} {u : Party → Keygen.Whole.Held} {g : (z : Ask) → z.Ans}
  {U : Pads.Edge → Padded} {ω : Party → D.Ω} {when : Party → ℕ} {d : Keygen.Whole.Drawn} {x : Party → Party → Point}
  {K : Party × Party → Key} {P : Public}

/-- What an honest run with pads leaves. -/
structure Done (q : Plan) (z : Board D E × Pads.Cover × Bool × Stand T N D F) : Prop where
  (round : z.2.2.2.2.1.round = q.level N 32) (stored : z.2.2.2.2.1.handle.isSome) (sync : z.2.1.fallen = q.down N 32)
  (fallen : fallen T N F z.2.2.2.2.2.1 = q.down N 32) (quiet : Quiet z.2.2.2.2.2.1.log)
  (pub : z.2.2.2.2.2.1.log.pub = (q.ρ.v31 T N ∅).table) (table : z.1.view.table = (q.ρ.v31 T N ∅).table)
  (kept : ∀ j ∈ honest N (q.down N 31), (z.2.2.2.2.2.1.state j).1.secrets.share = q.ρ.share T N ∅ j)
  (seen : ∀ j ∈ q.down N 32, z.1.share T N j = q.ρ.share T N ∅ j)
theorem sure_honest (one : 1 ≤ T) (room : T ≤ N) (most : N ≤ 128) (few : #(falling N when) < T) (e : P.coin = d.coin) (bit : d.made.bit = 1)
    (sizes : Sizes T N ∅ d.made (D.read ∘ ω) P) (gives : Gives (still g) P) :
    Sure g ((relay T N D F when).serve (served T N D F d u U)
      (.start 0, false, ω, .start (D.read ∘ ω) x K, ⟨⟨View.start.table, []⟩, blank T N, ()⟩, [])) (Done (upright T N u ω when d x K P)) := by
  generalize hq : upright T N u ω when d x K P = q
  obtain ⟨rfl, rfl, hf, rfl, rfl, rfl⟩ : when = q.when ∧ d = q.ρ.d ∧ D.read ∘ ω = q.ρ.f ∧ x = q.ρ.x ∧ K = q.ρ.K ∧ P = q.ρ.P :=
    hq ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h : Fixed T N u q := ⟨one, most, left (few.trans_le room) most, e, hq ▸ rfl, hq ▸ rfl, hq ▸ rfl, hq ▸ rfl⟩
  have same (v J) : q.ρ.sums v J = J := hq ▸ rfl
  have zero : q.ρ.δ = 0 := hq ▸ rfl
  have set : q.O = honest N (q.down N 30) := by
    rw [show q.O = ({j | j.val < N ∧ ¬ (j.val < N ∧ 21 ≤ q.when j ∧ q.when j ≤ 30)} : Finset Party) from hq ▸ rfl]
    ext j; simp only [mem_filter, mem_univ, true_and, mem_honest, mem_down]
  rw [hf] at sizes ⊢
  clear hq
  have point (j) : (covering T N U q).point T N j = q.ρ.point T N ∅ j + q.ρ.e j := by rw [h.none, Pi.zero_apply, add_zero, point_eq room]; rfl
  refine (sure_relay (p := covering T N U q) rfl ⟨room, hf, Nat.le_sub_one_of_lt few, can_real⟩ h gives zero same set
    fun ι low high b j hj O o => passes' room h sizes bit (keeps_same same)
      (Path.k4_true (fit_none one room most) sizes same fun _ => by simp only [zero, Pi.zero_apply, mul_zero, sum_const_zero])
      same set rfl low high b hj o).mono ?_
  rintro ⟨y, k, _⟩ ⟨c, rfl, sync, hc, quiet, pub, states, view, knows⟩
  dsimp only at view knows
  have all (i : Party) (lt : i.val < T) : 24 ≤ (covering T N U q).level N 32 i ↔ i ∉ (covering T N U q).down N 23 :=
    level_dealt (by omega) (lt.trans_le room)
  refine ⟨state_round, rfl, sync, hc, quiet, pub, (congrArg View.table view).trans rfl, fun j m => ?_, fun j m => ?_⟩
  · dsimp only
    rw [states j m, Path.share, ← point, ← points_eq (b := true) all (by rw [(level_up (p := covering T N U q) (by omega) le_rfl m).2]; omega)]
    rfl
  · obtain ⟨z, a⟩ := Option.isSome_iff_exists.1 ((knows.some j).2 m)
    dsimp only
    rw [Board.share, a, Option.elim_some, knows.gathered (fun i lt out => (all i lt).2 fun c => out (down_mono (by omega) c)) a, view, point]
    rfl
theorem ends : Ends := fun T N D E F when one room most few => trial_ge _ _ fun d _ u ω _ x K P e bit sizes g gives => sure_padded fun U =>
  (sure_honest one room most few e bit sizes gives).mono fun ⟨y, _, _, _, s, c, _⟩ h => by
    have round (i : Party) (lt : i.val < N) : s.round i = 32 ↔ i ∉ (upright T N u ω when d x K P).down N 31 := by
      rw [show s.round = _ from h.round]
      unfold level last
      rw [if_pos lt]
      split_ifs with m <;> simp only [mem_down] at m ⊢ <;> omega
    refine ⟨h.fallen, fun i lt => (round i lt).trans ?_, ?_, all_shares (ρ := (upright T N u ω when d x K P).ρ) one room most sizes rfl
      fun i lt => ?_⟩
    · simp only [mem_down, falling, mem_filter, mem_univ, true_and]
      show ¬ (_ ∧ 21 ≤ when i ∧ when i ≤ 31) ↔ _
      omega
    · rw [show c.log.pub = _ from h.pub]
      exact (t_true (ρ := (upright T N u ω when d x K P).ρ) sizes).trans (add_zero _)
    · split_ifs with a
      · exact h.kept i (mem_honest.2 ⟨lt, (round i lt).1 a⟩)
      · exact h.seen i (down_mono (by omega) (not_not.1 fun b => a ((round i lt).2 b)))

/-! ## Counts, and the win -/
theorem signer_calls {o : Pads.Call T N F → Bool} {a b : ℕ} (name : ∀ σ, (o (.inl (.inr σ))).toNat ≤ a)
    (falls : ∀ i, (o (.inl (.inl (.fall i)))).toNat ≤ a) (step : ∀ i r O y, (o (.inl (.inl (.reply i r O y)))).toNat ≤ a)
    (ora : ∀ z, (o (.inl (.inl (.move (.oracle z))))).toNat ≤ b) (stream : ∀ z, (o (.inl (.inl (.stream z)))).toNat ≤ b)
    (pad : ∀ z, (o (.inr z)).toNat ≤ b) (msg) : (signer T N D F when msg ()).Calls o (2817 * a + 163850 * b) := by
  have lift {α : Type} {p : Player T N D F α} {n} (h : p.Calls (o ∘ .inl) n) : (up T N D F p).Calls o n := by
    induction p generalizing n with
    | ret a => trivial
    | draw q k ih => exact fun b => ih b (h b)
    | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
  have one (ι y r) : (turn T N D F when ι y r).Calls o (128 * a + (128 * (128 * b) + (128 * a + b * Keygen.Whole.Relay.Rates.cost ι))) := by
    unfold turn
    refine (lift (Small.fall_calls falls ..)).bind fun _ => Prog.Calls.bind (Prog.Calls.each fun j => .ite (.map (.each fun i =>
      .ite (.map ⟨pad _, fun _ => trivial⟩) (.pure ..))) (.pure ..)) fun _ =>
      Prog.Calls.bind (Prog.Calls.each fun i => ⟨step .., fun _ => trivial⟩) fun _ => ?_
    exact Prog.Calls.bind (b := 0) (lift (Small.asks_calls ora stream (Keygen.Whole.Relay.Rates.take_calls ..))) fun _ => Prog.Calls.pure ..
  have last (pk s) : (Keygen.Whole.onOracle (Reuse.signZero pk msg s)).Calls (fun _ => true) 4 :=
    ⟨Nat.le_add_left 1 3, fun _ => ⟨Nat.le_add_left 1 2, fun _ => ⟨Nat.le_add_left 1 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
  unfold signer relay
  refine (((lift (Small.fall_calls falls ..)).bind fun _ => ((Prog.Calls.call _).mono (name _)).bind fun _ => (one 22 ..).bind fun _ =>
    (one 23 ..).bind fun _ => (one 24 ..).bind fun _ => (one 25 ..).bind fun _ => (one 26 ..).bind fun _ => (one 27 ..).bind fun _ =>
    (one 28 ..).bind fun _ => (one 29 ..).bind fun _ => (one 30 ..).bind fun _ => (one 31 ..).bind fun _ =>
    lift (Small.fall_calls falls ..)).bind fun y => lift (Small.asks_calls ora stream (last ..)).map).mono ?_
  simp [Keygen.Whole.Relay.Rates.cost]; omega
theorem counted (msg) : Pads.Counted T N D F (signer T N D F when msg) 163850 2817 :=
  ⟨(signer_calls (a := 0) (b := 1) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
      (fun _ => le_rfl) _).law,
    (signer_calls (a := 1) (b := 0) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
      (fun _ => le_rfl) _).law⟩
attribute [local irreducible] relay in
theorem sure_signer {q : Plan} {s} (msg) (few : #(q.down N 32) < T) (c : Count) (key : ∃ v, Opens (q.ρ.v31 T N ∅).table.pk v)
    (run : Sure g ((relay T N D F when).serve (served T N D F d u U) s) (Done q)) :
    Sure g ((signer T N D F when msg ()).serve (served T N D F d u U) s) fun r =>
      Sure g ((host T N (fun _ => True) D F c).last r.1 r.2.2.2) id := by
  refine sure_serve_bind.2 (run.mono fun z h => ?_)
  rw [← h.table] at key
  exact (sure_up (Law.calls_map.2 (asks_quiet _)) (h.sync.trans h.fallen.symm)
    (sure_sign z.2.2 h.quiet (congrArg Table.pk (h.pub.trans h.table.symm)) h.stored (epsilon_spec key) msg)).mono fun r a =>
    a.1.2.1 (h.fallen ▸ few) _ c
theorem forge_eq' (c : Count) (A : Pads.Adversary T N D F) : Pads.forge T N (fun _ => True) D F c A = trial T N D F (own T N) (model F T N)
    (padded T N D F (A ())) fun _ => (host T N (fun _ => True) D F c).last := (same T N D E F c).2 (Pads.padding T N (fun _ => True) D F c A)
attribute [local irreducible] signer Pads.forge Pads.Counted trial padded in
theorem won : Won := fun T N D E F when one room most few c msg => by
  refine ⟨counted msg, ?_⟩
  rw [forge_eq']
  refine trial_ge _ _ fun d hd u ω _ x K P e bit sizes g gives => sure_padded fun U => ?_
  exact sure_signer (q := upright T N u ω when d x K P) msg few c ⟨_, opens_at (f := D.read ∘ ω) (x := x) (K := K) hd sizes⟩
    (sure_honest one room most few e bit sizes gives)
theorem witnesses : Witnesses := ⟨ends, won, hidden, reads, cancels, carries, targets, idle⟩
theorem controls : Controls := ⟨unsigned, uncarried⟩
end Graupel.Adaptive.Keygen.Control.Padding
