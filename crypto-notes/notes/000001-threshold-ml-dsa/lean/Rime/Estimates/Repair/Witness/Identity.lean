import Rime.Estimates.Repair.Proof.HashBytes.OneLen
import Rime.Estimates.Repair.Proof.Identity.Layers
import Rime.Estimates.Repair.Proof.JoinWit
import Rime.Estimates.Repair.Proof.Runs.Top
import Rime.Estimates.Repair.Witness.Game.Base
import Rime.Estimates.Repair.Witness.IdentityStatement
import Rime.Estimates.Repair.Witness.Idle.Base
open Rime.Estimates.Bound Rime.Estimates.Repair.Bound Rime.Estimates.Repair.Still.Identity
noncomputable section
namespace Rime.Estimates.Repair.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Live
open Rime.Estimates.Repair.Reductions
open Rime.Identity (hedged strip)
open Rime.Model.Identity (Rarely)
open Rime.Estimates.Bound.Idle (Only Any None only_all only_sample run_quiet)

theorem script_hedged {G : Setting} {T : Signer G} (f : Forgery G) {l : Play (Call.Reply (T := T))} (h : ∀ c ∈ l, ∀ i y, c.1 ≠ .away i y) :
    Hedged fun _ => (fun _ => f) <$> script l := fun _ => by
  refine alike_quiet (c := (· matches .away ..)) (fun y e => by cases y <;> first | rfl | cases e) (Law.calls_map.2 ?_)
  induction l with
  | nil => trivial
  | cons c l ih =>
    have o : (c.1 matches .away ..) = false := by
      have := h c List.mem_cons_self
      revert this; cases c.1 <;> first | exact fun _ => rfl | exact fun e => (e _ _ rfl).elim
    exact ⟨Nat.le_of_eq (congrArg Bool.toNat o), fun _ => Law.calls_map.2 (Law.calls_mono (ih fun y hy => h y (List.mem_cons_of_mem _ hy)) (Nat.zero_le _))⟩
theorem toy_rarely : Rarely Rime.Live.toyScheme 0 := ⟨le_rfl, fun _ _ _ _ => by simp [Rime.Live.toyScheme]⟩
section
open Rime.Live (Toy fine forged p0)
open Rime.Estimates.Live (rowW Good row row_mem row_good stock_sizes stock_good sess0 sess_support wins_by)
attribute [local irreducible] keyCheck gaussianSample accept fine Masked.ready Masked.rest verdict check
theorem wins_at {ρ : Row} (h : Good ρ) {f : ℕ} (l : f < ρ.t) (hn : ρ.t + 1 ≤ ρ.n) : WinsAt ρ f := by
  obtain ⟨C, -, e⟩ := exists_subset_card_eq (s := (univ : Finset (Fin ρ.n))) (n := f) (by simp; omega)
  obtain ⟨i, -, hi⟩ := exists_mem_notMem_of_card_lt_card (s := C) (t := univ) (by simp; omega)
  let y := rowToy ρ C i (rowF ρ fun _ => 0)
  let T := Masked.signer ρ (rowW ρ C i fun _ => 0)
  have hy : y.Fit := h.fit ..
  obtain ⟨C', ld, g⟩ := Join.fit_toy hy hi (e.trans_le (Nat.le_sub_one_of_lt l))
  refine ⟨rowW ρ C i fun _ => 0, C', ld, ⟨e, l, hi, toyScheme_binds⟩, g, toy_rarely, fun M c => ⟨_, (keyPlay (y := y) T).length,
    script_hedged _ ?_, fun _ => script_calls _ _ _, wins_by (Plain.game T c) _ (toyTable_support T sess0 (fun _ => 0) (sess_support _)) _
      (first_mem (y := y) c) (Plain.goes_plain (y := y) hy hn c (goes_key (y := y) (T := T) hy fun j _ => passes h sess0 rfl j))
      (last_mem T c _ ⟨rec0 y, [], [], forged 0, forged 0⟩ (keyState (y := y) T) (p0 y) rfl
        (ev_last (y := y) (sess := sess0) T (masked_given ρ _) c))⟩⟩
  simp only [keyPlay, play5, play4, play3, play2, play1, starts, steps, recovers, List.mem_append, List.mem_cons, List.mem_map]
  rintro x (((((((rfl | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩)) | ⟨_, -, rfl⟩) <;>
    exact fun _ _ e => by cases e
theorem wins : Wins := ⟨⟨row, row_mem, by decide, fun _ l => wins_at row_good l (by decide)⟩,
  fun ρ m e _ l => wins_at (stock_good m e) l (stock_sizes ρ m e).2.2.2.2.2⟩
end

theorem env_zero {Q : Type} {R : Q → Type} (E : Common.Env Q R) {p : Prog Q R Prop} (h : Only Any (¬ ·) p) : E.Pr p = 0 := by
  have z (s : E.σ) : (lawWith E.answer p s).map Prod.fst True = 0 := by
    induction p generalizing s with
    | ret a => rw [lawWith, PMF.pure_map]; exact (PMF.pure_apply _ _).trans (if_neg fun e : True = a => h (e ▸ trivial))
    | draw q k ih => simp only [lawWith, PMF.map_bind, PMF.bind_apply, ih _ (h _), mul_zero, tsum_zero]
    | ask x k ih => simp only [lawWith, PMF.map_bind, PMF.bind_apply, ih _ (h.2 _), mul_zero, tsum_zero]
  simp only [Common.Env.Pr, Common.Env.law, PMF.bind_apply, z, mul_zero, tsum_zero, ENNReal.toReal_zero]
theorem hedged_zero {L : Scheme} (d : L.Sig) {B : Forger L} (h : ∀ vk, Only None (· = none) (B vk)) : hedged L ((strip L d).run B) = 0 := by
  have e vk : Only Any (·.1 = []) ((strip L d).run B vk) := run_quiet (strip L d) Any vk trivial h fun a s e _ => by subst e; exact rfl
  refine env_zero _ ((only_all _).bind fun k _ => ((e k.1).serve (K := Any) (fun _ _ _ _ => only_all _) trivial).bind fun y u v => ?_)
  obtain ⟨z, m, -⟩ := v.1
  rw [u.1] at m; cases m
theorem forger_zero {G : Setting} {T : Signer G} (free i d) {B : Still.Attacker T} (b : ∀ j, Only None Any (B j)) :
    hedged G.W.identity (Still.Identity.forger free T i d B) = 0 := by
  refine hedged_zero d fun vk => run_quiet (P := (· = none)) (toSigner G.W.identity i) Any vk ((only_sample _).map fun _ _ => trivial) (fun j => ?_)
    fun a s e _ => by subst e; exact rfl
  refine run_quiet (toRedraw free T) (fun s : Still.Keygen.Shell.Now T => s.1.description = none ∧ s.2.forged = none) j ⟨rfl, rfl⟩ b
    fun a s _ k => ?_
  show Only _ _ (Still.Keygen.Shell.low (Still.Keygen.Shell.found a s))
  unfold Still.Keygen.Shell.found; rw [k.1, k.2]; exact rfl
variable [Caps]
theorem both_zero {G : Setting} {T : Signer G} (i d) (f : Forgery G) :
    hedged G.W.identity (forger T i d fun _ => .ret f) = 0 ∧ hedged G.W.identity (forgerHeads T i d fun _ => .ret f) = 0 :=
  have b (j) : Only None Any ((Whole.toRec T).run (fun _ => .ret f) j) :=
    run_quiet (P := Any) (Whole.toRec T) Any j trivial (fun _ => trivial) fun _ _ _ _ => trivial
  ⟨forger_zero false i d (Idle.still_quiet f),
    forger_zero true i d fun j => run_quiet (Moves.moves 0 T) Any j trivial b fun _ _ _ _ => trivial⟩
theorem idle {p : Bound.Route} (q : Idle.Quiet p) : Idle p := fun g ρ hl => by
  obtain ⟨t, n, -⟩ := row_sizes ρ hl
  obtain ⟨C, -, c⟩ := exists_subset_card_eq (s := (univ : Finset (Fin ρ.n))) (n := ρ.t - 1) (by simp; omega)
  obtain ⟨h, -, hh⟩ := exists_mem_notMem_of_card_lt_card (s := C) (t := univ) (by simp; omega)
  obtain ⟨ld, e⟩ := Rime.Live.lead_some (G := Masked.setting ρ (Runs.world ρ.n C h g)) t n.le ⟨C, c⟩
  refine ⟨Runs.world ρ.n C h g, ⟨C, c⟩, ld, Idle.still (Idle.junk _ (0, [], [])), (0, [], []), c,
    ⟨hh, subset_rfl, e, by show 2 ^ 24 ≤ _; norm_num, fun _ _ _ _ _ e => by cases e; exact decide_eq_true rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩,
    Idle.keeps _, fun _ => .refl _, toy_rarely, fun k => ?_⟩
  have H := Idle.hardFlags q (W := Runs.world ρ.n C h g) (fun _ _ => rfl) ⟨C, c⟩ ld (Idle.junk _ (0, [], [])) k
  exact ⟨fun i => ((both_zero i _ _).1.trans (zero_div 2).symm).le, H.1.2.1, H.1.2.2, .inl H.2⟩
theorem idleBoth : IdleBoth := fun ρ W w f hK => ⟨fun _ => .refl _, fun d C' ld c ε => by
  have K := Closed.covers_nothing hK C' ld c f ε
  refine ⟨?_, K.repair, K.kem, K.prf, K.mlwe, K.last, K.msis⟩
  exact ((congrArg₂ (· + ·) (sum_eq_zero fun i _ => (both_zero (T := signer ρ W) i d f).1)
    (sum_eq_zero fun i _ => (both_zero (T := signer ρ W) i d f).2)).trans (add_zero _)).le⟩
omit [Caps]

theorem alike_reads {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {r r' : (x : Q) → Prog Q' R' (R x)} (h : ∀ x, Alike (r x) (r' x))
    (p : Prog Q R α) : Alike (p.via r) (p.via r') := by
  induction p with
  | ret a => exact .refl _
  | draw q k ih => exact Alike.draw q fun b _ => ih b
  | ask x k ih => exact Alike.bind (h x) ih
open Rime.Identity (alike_again) in
theorem served : Served := fun G T => by
  refine ⟨fun A vk => ?_, fun C A vk => ?_⟩ <;> rw [Rime.Keygen.via_via] <;> refine alike_reads (fun x => ?_) _
  · cases x
    case away j x => cases x <;> first | exact alike_again _ _ | exact .refl _
    all_goals exact .refl _
  · rcases x with p | ⟨y | ⟨x, ok⟩, u⟩
    · exact .refl _
    · exact .refl _
    · cases x
      case away j x => cases x <;> first | exact alike_again _ _ | exact .refl _
      all_goals exact .refl _
theorem not_alike {Q α : Type} {R : Q → Type} (x : Key → Q) (inj : x (fun _ => 1) ≠ x 0) (k : R (x 0) → Prog Q R α)
    (k' : (r : Key) → R (x r) → Prog Q R α) (h0 : ∀ v, Law.Calls (fun c => decide (c ≠ x 0)) (k v) 0) :
    ¬ Alike (.ask (x 0) k) (.draw (unif Key) fun r => .ask (x r) (k' r)) := fun h => by
  have r := ((h.calls_iff (o := fun c => decide (c ≠ x 0)) 0).1 ⟨by simp, fun v => by simpa using h0 v⟩) (fun _ => 1)
    (by simp [PMF.support_uniformOfFintype])
  have r1 := r.1
  simp [inj] at r1
theorem named : Named := fun G T j gid f => by
  have ne : (fun _ : Fin 32 => (1 : Fin 256)) ≠ 0 := fun e => by simpa using congrFun e 0
  refine ⟨fun h => not_alike (fun r => Call.away (T := T) j (.ack gid r)) (fun e => ne (by injection e with _ e; injection e)) (fun _ => .ret f) (fun _ _ => .ret f)
    (fun _ => trivial) (h fun _ => none), fun C h => not_alike (R := Wide.Ask.Reply Whole.Ask.Reply)
      (fun r => Wide.Ask.send (ok := Wide.Bare C) (Whole.Ask.send (.away j (.ack gid r)) trivial) nofun) (fun e => ne ?_) (fun _ => .ret f) (fun _ _ => .ret f)
      (fun _ => trivial) (h fun _ => none)⟩
  injection e with e; injection e with e; injection e with _ e; injection e
/-- The witnesses and the control hold. -/
theorem witnessed : Witnessed := ⟨wins, ⟨idle Idle.quiet_tested, idle quiet_digested, idleBoth⟩, served, named⟩
end Rime.Estimates.Repair.Identity
