import Graupel.Proof.IdealKeygen.Resharing.Transport
import Graupel.Reshare.Strong.Witness.Marks
import Graupel.Witness.IdealKeygen.Resharing.Release
import Graupel.Witness.Resharing.ReleaseExcuses
open Common.Hop Graupel.Proof
/-! # Graupel across resharing: a true release excuses a point, and a rejecting bit or a false value excuses none -/
noncomputable section
namespace Graupel.Reshare.Strong.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_map sure_bind sure_skip sure_all sure_pure chance_zero within_round stopped)
open Graupel.Out (serve_onto)
open Graupel.Luck.Tie (Only only_via)
open Graupel.Live (random_le fixed_le fixed_one fixed_zero)
open Graupel.Reshare.Control hiding Rings
open Graupel.Reshare.Release (Entry)
set_option maxRecDepth 100000
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {g : (z : Oracles) → z.Ans} {α : Type}
attribute [local irreducible] rings
theorem dealing_eq : (AfterKeygen.dealing L).via baseOracle = dealer >>= fun κ => sample (unif _) >>= fun a =>
    (pure (κ, shares (L := L) κ a) : Prog Oracles Oracles.Ans _) := Hop.via_bind ..
theorem none_excused {w : Log (scheme F)} {msg} (a : α) : Sure g (excusing msg F [] a w) Not :=
  sure_map.2 ((sure_picked ..).mono fun _ e u => u (e.trans (pickedVal_nil ..)))
theorem some_excused {W : Conf F} {l msg sig} (h : Whole g W l) (a : α) (safe : (model F).Protects W.log true ⟨W.log.pub.1.pk, committee 0⟩)
    (signed : ¬ Release.Unsigned F l W.log ⟨⟨W.log.pub.1.pk, committee 0⟩, msg, sig⟩) : Sure g (excusing msg F l a W.log) id :=
  sure_map.2 ((sure_picked ..).mono fun _ e => e ▸ picks_some h.1 h.2 (f := ⟨_, msg, sig⟩) safe signed)
/-- A signature that counts under the empty record counts under the record l, or some point is excused. -/
theorem either {W : Conf F} {l msg sig} (h : Whole g W l) (a : α)
    (valid : Sure g ((model F).forged 4 (Release.Unsigned F []) ⟨⟨W.log.pub.1.pk, committee 0⟩, msg, sig⟩ W) id) :
    Sure g (excusing msg F l a W.log) id ∨ Sure g ((model F).forged 4 (Release.Unsigned F l) ⟨⟨W.log.pub.1.pk, committee 0⟩, msg, sig⟩ W) id := by
  refine (Classical.em _).symm.imp (some_excused (sig := sig) h a ?_) fun new => (sure_bind.1 valid).bind fun _ v => ⟨v.1, new⟩
  obtain ⟨_, v, -⟩ := (sure_bind.1 (sure_bind.1 valid)).may.exists
  exact v.1.2

/-! ## A dealt key -/
namespace Dealt
open Strong.Dealt (course onCiphertexts)
theorem success_noted (win : Win E L kem α) (A) : (course F C (onCiphertexts F)).success win A = (Env.random Oracles.dist).Pr
    (dealtThen fun k κ a => (A ((κ.table, k.1), Reshare.Control.shown C (start F C k κ a).state)).serve (host F) (start F C k κ a, []) >>= fun r =>
      win F r.2.2 r.1 r.2.1.log) := by
  have same (f : Seat L → (scheme F).State) : Reshare.Control.shown C f = fun i => if i ∈ C then some (f i) else none :=
    funext fun i => by unfold Reshare.Control.shown; split_ifs <;> rfl
  unfold Course.success dealtThen
  simp only [same, dealing_eq, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine congrArg _ (bind_congr fun k => bind_congr fun κ => bind_congr fun a => ?_)
  exact (congrArg (· >>= _) (serve_onto (H := host F) (fun s => (κ, s)) (fun _ _ => Text.map_twice ..) _ (start F C k κ a, [])).symm).trans
    (Text.map_then ..)
theorem sure_breaker {pk msg W l} {f : _ → Prog Oracles Oracles.Ans Prop} {P} : Sure g ((breaker F pk msg).serve (host F) (W, l) >>= f) P ↔
    Sure g (f (AfterKeygen.Control.signed g pk msg, W, l)) P := .rfl
theorem whole_start (k κ a) : Whole g (start F C k κ a) [] := ⟨.cores F _ _ _, nofun⟩
theorem rejectedPicks : RejectedPicks := fun E L kem F C S r t I msg fits _ y lie fixed shut => by
  rw [success_noted]
  refine chance_zero _ fun g => sure_skip fun k => sure_skip fun κ => sure_skip fun a => ?_
  refine (noted_moves (c := fun _ => True) (cmd := fun _ => True) (K := fun _ => False) (fun _ _ _ _ => trivial) (fun w x _ _ kept e m => ?_)
    (only_all _) (steady_start k) fun _ m => by cases m).bind fun z ⟨_, empty⟩ => List.eq_nil_iff_forall_not_mem.2 empty ▸ none_excused _
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, o, -⟩ := mem_entries m
  have := o.2
  rw [reads_key fits kept, fixed] at this
  exact shut (by simpa only [phase, zero_mul, add_zero] using this)
theorem truePicks : TruePicks := fun E L kem F C S r t I msg fits tol ε h opened pos right alike passes => by
  refine (le_sub_comm.1 (trueExcuses E L kem F C S r t I msg fits tol ε h opened pos right alike passes)).trans (sub_le_iff_le_add.2 ?_)
  rw [success_noted, forge_eq, ← Graupel.Control.chance_one Oracles.dist (p := dealtThen fun k κ a => (signedAt F C S r t I msg id
    ((κ.table, k.1), Reshare.Control.shown C (start F C k κ a).state)).serve (host F) (start F C k κ a, []) >>= fun _ => pure True)
    fun g => sure_skip fun _ => sure_skip fun _ => sure_skip fun _ => sure_skip fun _ => trivial]
  refine random_le _ fun g => fixed_le (sure_all _ fun k => fixed_le (sure_dealer.mono fun κ opens => fixed_le (sure_all _ fun a => ?_)))
  obtain ⟨_, p, only, e⟩ : ∃ β, ∃ p : Player F β, Only (Reshare.Control.Asks r t False) p ∧ signedAt F C S r t I msg id
      ((κ.table, k.1), Reshare.Control.shown C (start F C k κ a).state) = p >>= fun _ => breaker F κ.table.pk msg := by
    refine ⟨_, _, ?_, (signedAt_eq ..).trans (LawfulMonad.bind_assoc ..).symm⟩
    exact ((asks_reaching ..).bind fun _ => asks_played (named_first ..) _).bind fun _ =>
      asks_played (within_round _ fun _ _ _ _ => by exact not_false) _
  simp only [e, Text.serve_then, LawfulMonad.bind_assoc]
  refine fixed_le (((noted_moves (K := fun _ => True) (fun _ _ _ u => u.1 _ _ _ rfl) (fun _ _ _ _ _ _ _ => trivial) only (steady_start k)
    fun _ _ => trivial).and ((whole_start k κ a).serve p)).mono ?_)
  rintro ⟨_, W, l⟩ ⟨⟨steady, -⟩, whole, -⟩
  obtain ⟨_, sh⟩ := steady.1
  have valid := sure_breaker.1 (sure_counts (g := g) (pub := (κ.table, k.1)) (msg := msg) fits tol steady opens (.inl rfl))
  have pk : κ.table.pk = W.log.pub.1.pk := congrArg (·.1.pk) sh.pub.symm
  refine (PMF.coe_le_one ..).trans ?_
  dsimp only at valid ⊢
  rw [pk] at valid ⊢
  rcases either whole (AfterKeygen.Control.signed (L := L) (kem := kem) g W.log.pub.1.pk msg) valid with u | u
  exacts [le_add_right (fixed_one (sure_breaker.2 u)).ge, le_add_left (fixed_one (sure_breaker.2 u)).ge]
end Dealt

/-! ## After the ideal key generation -/
namespace Generated
open Strong.Generated (course)
open Graupel.Tamper.Release (Opens Test)
open AfterKeygen (Phase changed handles)
open AfterKeygen.Control (front game_after after acting forger Books Signs atChange)
attribute [local irreducible] Tamper.Short AfterKeygen.dealing
/-- The test of the run and the goal, read on the phase. -/
def lastStep (win : Win E L kem α) (a : α) : Phase F → Prog Oracles Oracles.Ans Prop
  | .running κ h g l formed => if Tamper.Short κ ∧ ∀ y ∈ h, y ∉ formed then win F l a g.log else pure False
  | _ => pure False
theorem success_after (test : Test E) (win : Win E L kem α) (c d p) : (course F C test).success win (after F c d p) =
    (Env.random Oracles.dist).Pr (front L kem c >>= AfterKeygen.Control.back F C test d p (lastStep win)) := by
  unfold Course.success
  refine congrArg _ (Eq.trans (bind_congr fun k => bind_congr fun y => ?_) (game_after F C test c d p (lastStep win)))
  refine (congrArg (· >>= _) (serve_onto (H := AfterKeygen.answer F C test k y.2) (fun s => ((k, y.2), s)) (fun _ _ => rfl) _
    (.dealt y.1)).symm).trans ((Text.map_then ..).trans (bind_congr fun r => ?_))
  obtain ⟨a, _ | _ | _⟩ := r
  exacts [rfl, rfl, by simp only [course, lastStep]; split_ifs <;> rfl]
theorem signs_stopped (v' pk) (a : Task) (I msg) : Only (Signs (F := F) v') (carried F 0 (stopped F.base _ _ (fun _ => v') pk a I msg a.signers)) := by
  refine only_via (fun z u => ?_) (only_does (Graupel.Control.valued_stopped v' _))
  rcases z with z | ⟨j, run, (_ | _ | _ | _ | _) | z⟩ | _ | ⟨_, z⟩
  case step.inr => cases z <;> first | exact ⟨trivial, fun _ => trivial⟩ | exact ⟨u Output.refused [], fun _ => trivial⟩
  all_goals first | exact ⟨trivial, fun _ => trivial⟩ | exact trivial
/-- A run with no move of the key keeps the shape of the log, forms no handle and meets the invariant of the record. -/
theorem runs_signs {v' κ d x} {k : AfterKeygen.Rings L kem} {p : Player F α} (only : Only (Signs (F := F) v') p) :
    AfterKeygen.Control.Runs Opens g (d.moved κ) p (changed F C d κ x k, [], []) fun r => (∃ n, Shape (d.table κ.table, k.1) C n
      (fun q => ∀ h new aux, q ≠ .reshare h new aux) r.2.1.log) ∧ r.2.2.2 = [] ∧ Whole g r.2.1 r.2.2.1 := by
  refine .keeps (I := fun w : Books F => (∃ n, Shape (d.table κ.table, k.1) C n (fun q => ∀ h new aux, q ≠ .reshare h new aux) w.1.log) ∧
    w.2.2 = [] ∧ Whole g w.1 w.2.1) only ?_ ⟨⟨0, (AfterKeygen.Control.shape_changed ..).more le_rfl nofun⟩, rfl, ?_, nofun⟩
  swap
  · simp only [changed, AfterKeygen.machines_naming]
    exact .cores ..
  rintro z ⟨w, l, _⟩ u ⟨⟨n, sh⟩, ⟨⟩, whole⟩
  have none (r) : handles F (fun i => (w.state i).1) z r = [] := by unfold handles; split; exacts [u.elim, rfl]
  have next := whole.move z (e := AfterKeygen.entries F Opens (d.moved κ) (fun i => (w.state i).1) z) fun _ => alive_of
  rcases z with z | ⟨i, run, z⟩ | i | ⟨_, z⟩
  · exact ⟨⟨n, sh⟩, rfl, whole⟩
  · refine sure_map.2 (((answer_log w i run z).and next).mono fun r ⟨e, v⟩ => ⟨?_, (List.append_nil _).trans (none _), v.1⟩)
    rcases e with e | ⟨o, m, e⟩ <;> dsimp only <;> rw [e]
    exacts [⟨n, sh⟩, ⟨n + 1, sh.pub, Nat.succ_le_succ sh.short, fun j => corrupt_add.trans (sh.corrupt j),
      fun _ _ q s => (started_add s).elim (sh.started _ _ _) fun e _ _ _ e' => by subst e'; rw [e.2] at u; exact u⟩]
  · exact sure_map.2 (sure_pure.2 (by rw [if_neg fun c => c.1]; exact ⟨⟨n, sh⟩, rfl, whole⟩))
  · exact z.elim
theorem picks : Picks := fun E L kem F C a I msg fits many good any has pass x y fixed v' c d => by
  have counts := AfterKeygen.Control.excused E L kem F C a I msg fits many good any has pass x y fixed v' c d
  dsimp only at counts ⊢
  have start g := AfterKeygen.Control.sure_front (L := L) (kem := kem) (g := g) (M := fun _ => True) c (sure_all _ fun _ => trivial)
  rw [success_after]
  split_ifs at counts ⊢ with opens
  swap
  · refine chance_zero _ fun g => (start g).bind ?_
    rintro ⟨k, κ₀, b, κ⟩ ⟨-, -, ok, table⟩
    rw [AfterKeygen.Control.back_eq ok table]
    refine sure_bind.2 (AfterKeygen.Control.Runs.acting (w := (_, [], [])) (Sure.mono (AfterKeygen.Control.Runs.keeps
      (I := fun w : Books F => w.2.1 = []) (signs_stopped ..) (fun z w u e => ?_) rfl) ?_))
    · have none := AfterKeygen.Control.quiet (κ := d.moved κ) fixed opens u fun i => (w.1.state i).1
      rcases z with z | ⟨i, run, z⟩ | i | ⟨_, z⟩
      exacts [e, sure_map.2 (sure_all _ fun r => by simp only [none, e, List.append_nil]),
        sure_map.2 (sure_all _ fun r => by simp only [none, e, List.append_nil]), z.elim]
    · rintro ⟨_, w, _, f⟩ ⟨⟩
      simp only [lastStep]
      split_ifs
      exacts [none_excused _, id]
  have moves := AfterKeygen.Control.ends_sure F C c d (fun t => acting F (carried F 0 (stopped F.base _ _ (fun _ => v') t.pk a I msg a.signers)))
    (fun _ _ _ => True) (M := fun _ => True) (fun _ => sure_all _ fun _ => trivial) fun g k κ b _ _ =>
      (AfterKeygen.Control.sure_running F C _ _).mono fun _ ⟨w, l, f, e⟩ => ⟨w, l, f, e, trivial⟩
  unfold AfterKeygen.Control.ends at moves
  unfold AfterKeygen.forge at counts
  rw [game_after F C Opens c d _ (AfterKeygen.goal F)] at counts
  erw [game_after F C Opens c d _ fun a s => pure (match s with | .running κ _ g .. => Tamper.Short κ ∧ True | _ => False)] at moves
  refine fun some => pos_of_lt_add_left ((counts some).trans_le (moves.trans_le ?_))
  refine random_le _ fun g => fixed_le ((start g).mono ?_)
  rintro ⟨k, κ₀, b, κ⟩ ⟨-, o, ok, table⟩
  rw [AfterKeygen.Control.back_eq ok table, AfterKeygen.Control.back_eq ok table, AfterKeygen.Control.back_eq ok table, Text.serve_then,
    LawfulMonad.bind_assoc]
  refine fixed_le (AfterKeygen.Control.Runs.acting (w := (_, [], [])) (Sure.mono (runs_signs (signs_stopped ..)) ?_))
  rintro ⟨z, W, l, _⟩ ⟨⟨n, sh⟩, ⟨⟩, whole⟩
  by_cases short : Tamper.Short (d.moved κ)
  swap; · exact (fixed_zero (p := pure _) fun u => short u.1).trans_le zero_le
  have valid := AfterKeygen.Control.sure_counts (g := g) (msg := msg) (r := 0) sh fits ((card_filter_le ..).trans_lt fits.1)
    (fun _ _ _ u => (u _ _ _ rfl).elim) o (.inl rfl)
  refine (PMF.coe_le_one ..).trans ?_
  dsimp only at sh whole valid ⊢
  rcases either whole z (by rw [sh.pub]; exact valid) with u | u
  · refine le_add_right (fixed_one ?_).ge
    rw [lastStep, if_pos ⟨short, fun _ _ => List.not_mem_nil⟩]
    exact u
  · refine le_add_left (fixed_one (sure_bind.2 (AfterKeygen.Control.sure_forger (sure_map.2 ?_)))).ge
    rw [sh.pub] at u
    exact u.mono fun _ v => ⟨short, fun _ _ => List.not_mem_nil, v⟩
end Generated
end Graupel.Reshare.Strong.Control
