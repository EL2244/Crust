import Rime.OpenForm.Proof.Keys
import Rime.OpenForm.Proof.Sess
import Rime.Proof.Game.End
import Rime.Proof.Game.SimBase
/-! # The outer game with the checks on zero outputs loses to the inner game -/
noncomputable section
namespace Rime.Tie.OpenTie.Outer
open Classical Finset Function Shared.Games Shared.GamesRime Common Common.Hop Rime.Model.Caps
open Rime.Open (setting signer)
open Model (Counts Links Face avg_draw avg_sample)
open Model.End (avg_bind' avg_map' avg_pure' avg_mono ind_le)
open Model.Sim (bare nested val_aside val_serve fixed_play lazy_mono)
open scoped ENNReal
variable {ℓ : Line} {W : World ℓ.n} {O α β : Type} {Rep : O → Type} {g : Table ℓ W} {k : Counts}

theorem Rel.shape {s L b} (h : Rel g s L b) : ∃ lk l, b = ⟨s.seed, s.vk, s.description, [], s.runs, s.processes, lk, l⟩ :=
  ⟨b.links, b.log, by rw [← h.seed, ← h.vk, ← h.params, ← h.away, ← h.runs, ← h.procs]⟩
theorem moves_name (p) : Moves g k (.name p) := fun O Rep γ s L b F F' h hF _ => by
  obtain ⟨lk, l, rfl⟩ := h.shape
  simp only [answer, relay, avg_pure']
  by_cases short : p.name.length < 256
  · rw [dif_pos short, avg_send]
    simp only [Rime.answer, avg_pure', short, List.not_mem_nil, true_and, not_false_eq_true, Honest]
    refine hF _ _ _ _ ?_
    split
    · next c => exact { h with params := rfl, named := by rintro _ ⟨rfl⟩; exact c.2.2 }
    · exact h
  · rw [dif_neg short, if_neg fun c => short c.2.1]
    exact (hF _ _ _ _ h).trans_eq (avg_pure _ F').symm
theorem moves_recover (j r) : Moves g k (.recover j r) := fun O Rep γ s L b F F' h hF _ => by
  obtain ⟨lk, l, rfl⟩ := h.shape
  refine le_of_le_of_eq ?_ (avg_send γ (.recover j r) (fun r : Bool × Bytes => (r.1, L)) _ F').symm
  obtain ⟨seed, vk, _ | p, runs, procs, kept, log⟩ := s <;> simp only [answer, Rime.answer]
  · simp only [avg_pure']; exact hF _ _ _ _ h
  by_cases c : j ∉ W.C
  · simp only [if_pos c, if_pos (show Honest (G := setting ℓ W) j from c), avg_bind', avg_map', avg_pure']
    exact avg_mono fun o => (avg_const _ _).symm.trans_le (avg_mono fun y => hF _ _ _ _ { h with procs := rfl })
  · simp only [if_neg c, if_neg (show ¬ Honest (G := setting ℓ W) j from c), avg_pure']; exact hF _ _ _ _ h
theorem moves_ack (sound : Sound W) (j gid) : Moves g k (.ack j gid) := fun O Rep γ s L b F F' h hF _ => by
  obtain ⟨lk, l, rfl⟩ := h.shape
  simp only [relay]
  rw [avg_draw]
  refine le_of_le_of_eq ?_ (congrArg (avg _) (funext fun rnd => avg_send γ (.ack j gid rnd) (·, L) _ F')).symm
  simp only [answer, Rime.answer, Honest, Away.root, Away.answer, ne_eq, reduceCtorEq, not_false_eq_true, implies_true, and_true]
  by_cases c : j ∉ W.C
  · simp only [if_pos c, avg_bind', avg_sample, avg_map', fixed_hostSign sound]
    exact avg_mono fun rnd => avg_mono fun o => hF _ _ _ _ h
  · simp only [if_neg c, avg_pure']; exact (hF _ _ _ _ h).trans_eq (avg_const _ _).symm
theorem moves (sound : Sound W) (cover : Covers W k) : ∀ y, Moves g k y
  | .name p => moves_name p | .start j => moves_start cover j | .deliver m r => moves_deliver sound m r
  | .recover j r => moves_recover j r | .ack j gid => moves_ack sound j gid | .drop m n u => moves_drop m n u
  | .request m .offer => moves_offer cover m | .request m (.commit ..) => moves_commit cover m _ _ _
  | .request m (.reveal ..) => moves_reveal cover m _ _ _ _ _ _ | .request m (.sign ..) => moves_sign m _ _ _

theorem fixed_hosts {n : ℕ} (seed : Fin n → Key) (P : Fin n → Prop) (d : ∀ j, Decidable (P j)) :
    fixed g (each n fun j => @ite _ _ (d j) (H (T := signer ℓ W) (.identity (seed j))).run (pure none)) =
      .pure fun j => @ite _ (P j) (propDecidable _) (some (g (.h (.identity (seed j))))) none := by
  rw [fixed_eval g (noDraw_each fun j => by split; exacts [fun _ => trivial, trivial]), eval_each]
  congr 1; funext j
  by_cases c : P j
  · rw [if_pos c, if_pos c]; rfl
  · rw [if_neg c, if_neg c]; rfl
abbrev first : Links := ⟨0, fun _ => none, fun _ => none, fun _ => none⟩
theorem opening (c) (F : Keys ℓ W × State ℓ W → ℝ≥0∞) (F' : Keys ℓ W × Low ℓ W → ℝ≥0∞)
    (hF : ∀ vk s b, Rel g s first b → F (vk, s) ≤ F' (vk, b)) :
    avg (fixed g setup) F ≤ avg (fixed g (raise ((Rime.game (signer ℓ W) c).first ()))) F' := by
  simp only [Rime.game, raise_lower, setup, avg_bind', avg_pure', fixed_hosts, avg_pure]
  refine avg_mono fun seed => hF _ _ _ ?_
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun j hj => ?_, nofun, nofun, nofun, fun _ _ _ => rfl, ?_, ?_, fun j _ _ => by cases j <;> rfl, rfl, le_rfl⟩
  · simp only [if_pos hj]; rfl
  · rintro ⟨_ | _ | _, _⟩ _ e <;> cases e
  · rintro ⟨_ | _ | _, _⟩ _ _ e <;> cases e
theorem given {l l' : Log ℓ W} (h : Logs l l') (gid msg x) :
    Open.Given (under (G := setting ℓ W) l' gid) msg x → Open.Given (under (G := setting ℓ W) l gid) msg x := by
  rintro ⟨S, ct, k, a, i, hi, pts, b, c⟩
  exact ⟨S, ct, k, fun j hj ho => mem_under.2 ((mem_eq h.same (by simp)).2 (mem_under.1 (a j hj ho))), i, hi, pts,
    mem_under.2 ((mem_eq h.same (by simp)).2 (mem_under.1 b)), c⟩
theorem last_le (c f) {s L b} (h : Rel g s L b) :
    fixed g (final k False c f s) true ≤ fixed g (raise ((Rime.game (signer ℓ W) c).last f b)) true := by
  simp only [Rime.game, raise_lower, final, h.params, ← avg_true]
  cases s.description with
  | none => exact le_rfl
  | some p =>
    simp only [Option.elim_some, avg_bind']
    refine avg_mono fun o => ?_
    cases o with
    | none => exact le_rfl
    | some gr =>
      simp only [Option.elim_some, verdict, avg_bind', avg_map', avg_pure', ← Bool.decide_and]
      refine avg_mono fun a => avg_mono fun a' => ind_le ?_
      rintro ⟨⟨hc, y, hy, e⟩, -⟩
      refine ⟨hc, y, hy, ?_⟩
      cases c
      · exact fun j S c m => e j S c (mem_under.2 ((mem_eq h.logs.same (by simp)).2 (mem_under.1 m)))
      · exact fun m => e (given h.logs _ _ _ m)
      · exact e.imp_left fun e m => e (given h.logs _ _ _ m)

variable (g) (a : (o : O) → Rep o)
def above (y : O ⊕ Move ℓ W) (s : State ℓ W) : PMF (Upper ℓ W Rep y × State ℓ W) :=
  match y with | .inl o => .pure (a o, s) | .inr y => fixed g (answer true y s)
def inner (y : O ⊕ Send ℓ W) (t : Low ℓ W) : PMF (Lower ℓ W Rep y × Low ℓ W) :=
  match y with | .inl o => .pure (a o, t) | .inr y => fixed g (Rime.answer y.call t)
theorem bare_inner : bare (inner g a) = low g a := by
  funext c b; rcases c with (o | y) | e
  exacts [rfl, rfl, e.elim]
theorem val_down (fin : Forgery (setting ℓ W) → Low ℓ W → ℝ≥0∞) (A : Keys ℓ W → Prog (O ⊕ Move ℓ W) (Upper ℓ W Rep) (Forgery (setting ℓ W)))
    (vk) (t : Low ℓ W) : val (inner g a) fin ((down ℓ W Rep).run A vk) t =
      val (nested (low g a) (down ℓ W Rep).host) (fun f u => fin f u.2) (A vk) (first, t) := by
  refine (val_aside _ _ fin _ t).trans ((val_serve _ (down ℓ W Rep).host (down ℓ W Rep).last fin (A vk) first t).trans ?_)
  rw [bare_inner]
  exact congrArg (val _ · _ _) (funext₂ fun f u => val_ret ..)
theorem host_step (all : ∀ y, Moves g k y) (x : O ⊕ Move ℓ W) (s : State ℓ W) (u : Links × Low ℓ W)
    (F : Upper ℓ W Rep x × State ℓ W → ℝ≥0∞) (F' : Upper ℓ W Rep x × Links × Low ℓ W → ℝ≥0∞) (h : Rel g s u.1 u.2)
    (hF : ∀ r s (u : Links × Low ℓ W), Rel g s u.1 u.2 → F (r, s) ≤ F' (r, u)) (dF : ∀ r s, Over k s → F (r, s) = 0) :
    avg (above g a x s) F ≤ avg (nested (low g a) (down ℓ W Rep).host x u) F' := by
  refine le_of_le_of_eq ?_ (avg_map ..).symm
  rcases x with o | y
  · refine (avg_pure _ _).trans_le ((hF _ _ _ h).trans_eq ?_)
    have e : lawWith (low g a) ((down ℓ W Rep).host (.inl o) u.1) u.2 = .pure ((a o, u.1), u.2) := PMF.pure_bind ..
    exact ((congrArg (avg · (F' ∘ fun r => (r.1.1, r.1.2, r.2))) e).trans (avg_pure _ _)).symm
  · exact all y O Rep a s u.1 u.2 F _ h (fun r s L b e => hF r s (L, b) e) dF
theorem same : Same := fun ℓ W Φ k c A st so un => by
  have := st.1
  rw [game, below, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_mono _ fun G => ?_)
  choose g hg using fun z => Model.Sim.Drawless.pure G (st.2.2 z)
  choose a ha using fun o => Model.Sim.Drawless.pure G (st.2.1 o)
  have e {σ : Type} (o) (s : σ) : fixed G ((·, s) <$> Φ.shown o) = .pure (a o, s) :=
    (fixed_map ..).trans (by rw [ha]; exact PMF.pure_map ..)
  refine (fixed_play (H := above g a) (L := fun f s => fixed g (final k False c f s) true) (Model.Sim.fixed_via hg _)
    (fun | .inl o, s => e o s | .inr _, _ => Model.Sim.fixed_via hg _) fun _ _ => congrArg (· true) (Model.Sim.fixed_via hg _)).trans_le ?_
  refine le_of_le_of_eq ?_ (fixed_play (H := inner g a)
    (L := fun f t => fixed g (raise ((Rime.game (signer ℓ W) c).last f t)) true) (Model.Sim.fixed_via hg _)
    (fun | .inl o, s => e o s | .inr _, _ => Model.Sim.fixed_via hg _) fun _ _ => congrArg (· true) (Model.Sim.fixed_via hg _)).symm
  simp only [val_down]
  refine opening c _ _ fun vk s b h => ?_
  refine Roster.Core.Sim.live _ _ _ _ (fun s (u : Links × Low ℓ W) => Rel g s u.1 u.2) (Over k)
    (fun f s d => loses g k c f d) ?_ (fun f s u r => last_le c f r) (host_step g a (moves so un)) (A vk) s (first, b) h
  rintro (o | y) s d r hr
  · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact d
  · exact stays g _ k y d r hr
end Rime.Tie.OpenTie.Outer
