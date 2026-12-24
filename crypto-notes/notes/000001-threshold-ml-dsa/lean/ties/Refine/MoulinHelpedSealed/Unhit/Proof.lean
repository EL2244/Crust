import Refine.MoulinHelpedSealed.Unhit.Statement
import Refine.MoulinHelpedSealed.Refused.Proof
import MoulinHelped.Sealed.OnBytes.Unhit.Main
import MoulinHelped.Sealed.OnBytes.Tables.Claims
/-! # A clean attacker leaves a record with no hit -/
noncomputable section
namespace Refine.MoulinHelpedSealed.Unhit
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof
open MoulinHelped.Sessions (types)
open Refine.Helped (Tables Rest upper)
variable {G : Setup} {V α : Type}
open scoped ENNReal
variable {N : Setting G V}

theorem unhit_serve (g) (p : Prog (Call G V) Call.Reply α) : ∀ (s : Used G) (c : Config (onBytes N)), Clean p s → Unhit c.log →
    (∀ i, ∀ x ∈ draws c.log i, (i, x) ∈ s) →
    ∀ z ∈ (fixed g ((p.via (passed N)).serve (Model.static fun c => c.T - 1 : Model (onBytes N)).answer c)).support, Unhit z.2.log := by
  induction p with
  | ret a => exact fun s c _ u _ z m => by cases (PMF.mem_support_pure_iff ..).1 m; exact u
  | draw q k ih => exact fun s c h u v z m => let ⟨b, mb, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih b s c (h b mb) u v z m
  | ask x k ih =>
    intro s c ⟨s', e, h⟩ u v z m
    have e₂ : fixed g (((Prog.ask x k).via (passed N)).serve (Model.static fun c => c.T - 1 : Model (onBytes N)).answer c) = _ :=
      (congrArg _ (Prog.serve_bind ..)).trans (Hop.fixed_bind ..)
    rw [e₂] at m
    obtain ⟨y, my, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    have sub : s ⊆ s' := by
      unfold after at e; split at e
      · cases e
      · split_ifs at e <;> cases e; exact List.subset_cons_self ..
      · cases e; exact List.Subset.refl _
    suffices Unhit y.2.log ∧ ∀ i, ∀ x ∈ draws y.2.log i, (i, x) ∈ s' from ih _ s' _ (h _) this.1 this.2 z m
    have still : Unhit c.log ∧ ∀ i, ∀ x ∈ draws c.log i, (i, x) ∈ s' := ⟨u, fun i x m => sub (v i x m)⟩
    refine leaves_at (P := fun y : _ × Config (onBytes N) => Unhit y.2.log ∧ ∀ i, ∀ x ∈ draws y.2.log i, (i, x) ∈ s') ?_ y my
    cases x with
    | ora z => exact fun _ => still
    | fn f => exact fun _ => still
    | step i run x =>
      rw [passed]; split
      swap; · exact still
      refine Hop.leaves_bind (P := fun y : _ × Config (onBytes N) => Unhit y.2.log ∧ ∀ i, ∀ x ∈ draws y.2.log i, (i, x) ∈ s') ?_ fun _ h => h
      rw [Model.answer]; split
      swap; · exact still
      refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun ⟨⟨w, t⟩, _⟩ _ => ?_
      show Unhit (c.log.add (.step i run x w.1 w.2)) ∧ ∀ j, ∀ y ∈ draws (c.log.add (.step i run x w.1 w.2)) j, (j, y) ∈ s'
      have plain (a : ∀ p p', x ≠ .inr (.copy p p')) (b : ∀ j, draws (c.log.add (.step i run x w.1 w.2)) j = draws c.log j) :
          Unhit (c.log.add (.step i run x w.1 w.2)) ∧ ∀ j, ∀ y ∈ draws (c.log.add (.step i run x w.1 w.2)) j, (j, y) ∈ s' :=
        ⟨⟨fun _ _ _ _ _ _ m => (List.mem_cons.1 m).elim (fun e => by cases e; exact a _ _ rfl) (u.1 _ _ _ _ _ _), fun j => b j ▸ u.2 j⟩, fun j => b j ▸ still.2 j⟩
      rcases x with _ | ⟨p, task, period, seed⟩ | _ | _
      · exact plain nofun fun _ => rfl
      · have new : (i, period, seed) ∉ s ∧ s' = (i, period, seed) :: s := by
          simp only [after] at e; split_ifs at e with n <;> cases e; exact ⟨n, rfl⟩
        have b (j) : draws (c.log.add (.step i run (.inr (.open p task period seed)) w.1 w.2)) j =
            if i = j then (period, seed) :: draws c.log j else draws c.log j := by
          split_ifs with n
          exacts [List.filterMap_cons_some (if_pos n), List.filterMap_cons_none (if_neg n)]
        refine ⟨⟨fun _ _ _ _ _ _ m => (List.mem_cons.1 m).elim nofun (u.1 _ _ _ _ _ _), fun j => ?_⟩, fun j y m => ?_⟩
        · rw [b]; split_ifs with n
          exacts [List.nodup_cons.2 ⟨fun m => new.1 (n ▸ v j _ m), u.2 j⟩, u.2 j]
        · rw [b] at m; split_ifs at m with n
          exacts [(List.mem_cons.1 m).elim (fun e => by rw [new.2, e, n]; exact .head _) (still.2 j y), still.2 j y m]
      · cases e
      · exact plain nofun fun _ => rfl
theorem all_le (K r) (hN : Suits N) (hK : Refine.Helped.Sized K) {win : Goal (layered N.form) α} (hw : Reads win) {A : Adversary G V α} (h : ∀ i, Clean (A i) []) :
    chanceAll N K r win A ≤ reachUnhit N win (lifted N A) := by
  refine upper_le K r _ _ fun d e => (play_le onlinePart batch_holds hN hK hw (fun _ => True) A e).trans (le_of_eq ?_)
  simp only [Model.game, Model.play, Hop.fixed_bind, PMF.bind_bind, PMF.bind_apply]
  refine tsum_congr fun y => congrArg _ (tsum_congr fun z => ?_)
  by_cases m : z ∈ (fixed (tab (tablesOf K r d) e) ((lifted N A (y.1, fun i => if i ∈ G.corrupt then some (y.2.1 i) else none)).serve
      (Model.static fun c => c.T - 1 : Model (onBytes N)).answer ⟨⟨y.1, G.corrupt.toList.map .corrupt⟩, y.2.1, y.2.2⟩)).support
  swap; · rw [(PMF.apply_eq_zero_iff _ _).2 m, zero_mul, zero_mul]
  rw [lifted_eq] at m
  have no (i) : draws (N := N) ⟨y.1, G.corrupt.toList.map .corrupt⟩ i = [] := by
    simp only [draws, List.filterMap_map]; exact List.filterMap_eq_nil_iff.2 fun _ _ => rfl
  have := unhit_serve _ _ [] _ (h _) ⟨fun _ _ _ _ _ _ m => by simp at m, fun i => no i ▸ .nil⟩ (fun i x m => by rw [no] at m; cases m) z m
  rw [eq_true this]
theorem transfer : Transfer := fun G V N K r v M hN hK =>
  ⟨fun level _ h hv m => (all_le K r hN hK (reads_forged level) h).trans
      (bytes_unhit_borne G V _ N _ _ v M hN.laid.ok hN.apart (lifted_gains m hv) (lifted_sends m)),
    fun _ h hv m => (all_le K r hN hK reads_found h).trans (bytes_unhit_borne G V _ N _ _ v M hN.laid.ok hN.apart (lifted_gains m hv) (lifted_sends m))⟩
theorem unforgeable : Unforgeable := fun G V N K r n₀ M₀ S₀ n M level A hN hK f h a m =>
  ((transfer G V N K r _ M hN hK).1 level A h ((Hop.meets _ _ _ _ Call.isOra).1 A n a) m).trans
    (add_le_add (bytes_unforgeable G V N n₀ M₀ S₀ n M level _ f hN.apart (lifted_calls a) (lifted_sends m)) le_rfl)
theorem secret : Secret := fun G V N K r n₀ M₀ S₀ n M pre A hN hK f h a m =>
  ((transfer G V N K r _ M hN hK).2 A h ((Hop.meets _ _ _ _ Call.isOra).1 A n a) m).trans
    (add_le_add (bytes_secret G V N n₀ M₀ S₀ n M pre _ f hN.apart (lifted_calls a) (lifted_sends m)) le_rfl)
theorem quantum : UnforgeableQuantum := fun G V N K r n₀ M₀ S₀ n d h M level A hN hK f c a m => by
  have g := (Hop.meets _ _ _ _ Call.isOra).2 A n d h a
  refine near_add ((transfer G V N K r _ M hN hK).1 level _ c g m)
    (bytes_unforgeable_by G V N n₀ M₀ S₀ n d h M level _ f hN.apart (lifted_gains m g) (lifted_sends m)) ?_ (root_nonneg ..) (by simp only [Gains.quantum]; positivity)
  exact add_nonneg (add_nonneg (loss_nonneg fun _ => add_nonneg (nma_nonneg _) (search_nonneg ..)) (collide_nonneg ..)) (add_nonneg (added_nonneg' ..) (by positivity))
theorem plain : Plain := fun G V N K r n₀ M₀ S₀ n M level A hN hK f h a m =>
  (all_le K r hN hK (Refused.Proof.reads_voided (reads_forged level)) h).trans ((bytes_unhit_borne G V _ N _ _ _ M hN.laid.ok hN.apart
    (lifted_gains m ((Hop.meets _ _ _ _ Call.isOra).1 A n a)) (lifted_sends m)).trans (add_le_add ((Refused.Proof.reach_voided ..).trans_le
      (bytes_unforgeable G V N n₀ M₀ S₀ n M level _ f hN.apart (Common.Threshold.Refused.swap_oracles (lifted_calls a)) (Common.Threshold.Refused.swap_sends (lifted_sends m)))) le_rfl))

/-- Calls that neither copy nor start. -/
def Calm {β : Type} : Prog (Call G V) Call.Reply β → Prop
  | .ret _ => True | .draw _ k => ∀ b, Calm (k b) | .ask x k => (∀ s, after s x = some s) ∧ ∀ r, Calm (k r)
theorem Calm.bind {β γ : Type} {p : Prog (Call G V) Call.Reply β} {f : β → Prog (Call G V) Call.Reply γ} (h : Calm p) (k : ∀ a, Calm (f a)) : Calm (p >>= f) := by
  induction p with
  | ret a => exact k a
  | draw q g ih => exact fun b => ih b (h b)
  | ask x g ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Calm.clean {p : Prog (Call G V) Call.Reply α} (h : Calm p) (s) : Clean p s := by
  induction p with
  | ret a => trivial
  | draw q g ih => exact fun b _ => ih b (h b)
  | ask x g ih => exact ⟨s, h.1 s, fun r => ih r (h.2 r)⟩
theorem Calm.mapM {β γ : Type} {f : γ → Prog (Call G V) Call.Reply β} (h : ∀ a, Calm (f a)) : ∀ l : List γ, Calm (l.mapM f)
  | [] => trivial
  | a :: l => by rw [List.mapM_cons]; exact (h a).bind fun _ => (Calm.mapM h l).bind fun _ => trivial
theorem Calm.ora {β : Type} (p : Moulin.Proof.Box.X β) : Calm (G := G) (V := V) (p.via fun z => .ask (.ora z) .ret) := by
  induction p with
  | ret a => trivial
  | draw q g ih => exact ih
  | ask x g ih => exact ⟨fun _ => rfl, ih⟩
theorem signs_clean : SignsClean := fun key task B W r => by
  have all {run x} (h : ∀ i s, after s (.step i run (x i)) = some s) : Calm (atAll run x) :=
    ⟨h _, fun _ => ⟨h _, fun _ => ⟨h _, fun _ => trivial⟩⟩⟩
  have start {i : Party ByteMove.Two.Tri} {s} (h : (i, 0, 0) ∉ s) : (i, 0, 0) :: s ∈ after (V := Unit) s (.step i 0 (.inr (.open 0 task 0 0))) := if_neg h
  refine ⟨_, start List.not_mem_nil, fun _ => ⟨_, start ?_, fun _ => ⟨_, start ?_, fun _ => Calm.clean ?_ _⟩⟩⟩
  · exact fun m => absurd (congrArg (·.1.val) (List.mem_singleton.1 m)) (by decide)
  · exact fun m => (List.mem_cons.1 m).elim (fun e => absurd (congrArg (·.1.val) e) (by decide)) fun m => absurd (congrArg (·.1.val) (List.mem_singleton.1 m)) (by decide)
  exact (Calm.mapM (fun _ => all fun _ _ => rfl) _).bind fun _ => (all fun _ _ => rfl).bind fun _ => (all fun _ _ => rfl).bind fun _ =>
    (Calm.mapM (fun _ => all fun _ _ => rfl) _).bind fun _ => (Calm.ora _).bind fun _ => trivial
theorem binds : Binds := fun _ _ _ _ _ _ _ _ _ _ => ⟨fun ⟨_, e, _⟩ => (nomatch e), fun ⟨_, e, h⟩ => by
  obtain ⟨_, e', -⟩ := h none
  simp only [after, List.not_mem_nil, if_false, Option.mem_def, Option.some.injEq] at e
  subst e; simp [after] at e'⟩
set_option exponentiation.threshold 600 in
theorem small : Small := fun G h => by
  have c : (hashed G (2 ^ 59) : ℝ) ≤ 2 ^ 84 := by
    have : hashed G (2 ^ 59) ≤ 2 ^ 84 := by unfold hashed; omega
    exact_mod_cast this
  have c₀ : (0 : ℝ) ≤ hashed G (2 ^ 59) := Nat.cast_nonneg _
  simp only [Gains.counted, Gains.quantum]
  generalize (hashed G (2 ^ 59) : ℝ) = x at c c₀
  refine ⟨?_, ?_⟩
  · calc _ ≤ (2 ^ 128 + 2 ^ 84) * (2 ^ 128 + 2 ^ 84) / 2 * (1 / 2 ^ 512 : ℝ) := by
          push_cast; gcongr <;> linarith
      _ ≤ _ := by norm_num
  · have m : max (2 * ((1 : ℕ) : ℝ) - 1) 0 = 1 := by norm_num
    have s : √(2 * (1 * ((2 ^ 32 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * ((2 ^ 64 : ℕ) : ℝ)) * (1 * ((2 ^ 128 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * ((2 ^ 64 : ℕ) : ℝ))) ≤ 2 ^ 97 :=
      Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
    rw [m]
    calc _ ≤ (2 * 2 ^ 97 + 2 ^ 84) ^ 2 * ((1 * ((2 ^ 128 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * ((2 ^ 64 : ℕ) : ℝ) + 2 ^ 84) * (1 / 2 ^ 512 : ℝ)) := by gcongr
      _ ≤ _ := by norm_num
end Refine.MoulinHelpedSealed.Unhit
