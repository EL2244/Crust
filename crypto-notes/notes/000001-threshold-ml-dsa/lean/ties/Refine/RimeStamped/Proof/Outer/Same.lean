import Refine.RimeStamped.Proof.Outer.Keys
import Refine.RimeStamped.Proof.Outer.Sess
import Rime.Mldsa87.Proof.Game.End
import Rime.Mldsa87.Proof.Game.SimBase
/-! # The outer game with the checks on zero outputs loses to the inner game -/
noncomputable section
namespace Rime.Mldsa87.StampedTie.Model
open Classical Finset Function Shared.Games Shared.GamesRime Common Common.Hop MaskedForm.Model.Caps
open MaskedForm.Model (Links avg_draw avg_sample)
open MaskedForm.Model.End (avg_bind' avg_map' avg_pure' avg_mono ind_le)
open MaskedForm.Model.Sim (nested val_aside val_serve fixed_play lazy_mono)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {O α β : Type} {Rep : O → Type} {g : Table ρ W} {k : Counts}

theorem Rel.shape {s L b} (h : Rel g s L b) : ∃ lk l, b = ⟨s.seed, s.vk, s.description, [], s.runs, s.processes, lk, l⟩ :=
  ⟨b.links, b.log, by rw [← h.seed, ← h.vk, ← h.params, ← h.away, ← h.runs, ← h.procs]⟩
theorem moves_name (p) : Moves g k (.name p) := fun O Rep γ s L b F F' h hF _ => by
  obtain ⟨lk, l, rfl⟩ := h.shape
  simp only [answer, relay, avg_pure']
  by_cases short : p.name.length < 256
  · rw [dif_pos short, avg_send]
    simp only [Mldsa87.answer, avg_pure', short, List.not_mem_nil, true_and, not_false_eq_true, Honest]
    refine hF _ _ _ _ ?_
    split
    · next c => exact { h with params := rfl, named := by rintro _ ⟨rfl⟩; exact c.2.2 }
    · exact h
  · rw [dif_neg short, if_neg fun c => short c.2.1]
    exact (hF _ _ _ _ h).trans_eq (avg_pure _ F').symm
theorem moves_recover (j r) : Moves g k (.recover j r) := fun O Rep γ s L b F F' h hF _ => by
  obtain ⟨lk, l, rfl⟩ := h.shape
  refine le_of_le_of_eq ?_ (avg_send γ (.recover j r) (fun r : Bool × Bytes => (r.1, L)) _ F').symm
  obtain ⟨seed, vk, _ | p, runs, procs, kept, log⟩ := s <;> simp only [answer, Mldsa87.answer]
  · simp only [avg_pure']; exact hF _ _ _ _ h
  by_cases c : j ∉ W.C
  · simp only [if_pos c, if_pos (show Honest (G := setting ρ W) j from c), avg_bind', avg_map', avg_pure']
    exact avg_mono fun o => (avg_const _ _).symm.trans_le (avg_mono fun y => hF _ _ _ _ { h with procs := rfl })
  · simp only [if_neg c, if_neg (show ¬ Honest (G := setting ρ W) j from c), avg_pure']; exact hF _ _ _ _ h
theorem moves_ack (sound : Sound W) (j gid) : Moves g k (.ack j gid) := fun O Rep γ s L b F F' h hF _ => by
  obtain ⟨lk, l, rfl⟩ := h.shape
  simp only [relay]
  rw [avg_draw]
  refine le_of_le_of_eq ?_ (congrArg (avg _) (funext fun rnd => avg_send γ (.ack j gid rnd) (·, L) _ F')).symm
  simp only [answer, Mldsa87.answer, Honest, Away.root, Away.answer, ne_eq, reduceCtorEq, not_false_eq_true, implies_true, and_true]
  by_cases c : j ∉ W.C
  · simp only [if_pos c, avg_bind', avg_sample, avg_map', fixed_hostSign sound]
    exact avg_mono fun rnd => avg_mono fun o => hF _ _ _ _ h
  · simp only [if_neg c, avg_pure']; exact (hF _ _ _ _ h).trans_eq (avg_const _ _).symm
theorem moves (sound : Sound W) (cover : Covers W k) : ∀ y, Moves g k y
  | .name p => moves_name p | .start j => moves_start cover j | .deliver m r => moves_deliver sound m r
  | .recover j r => moves_recover j r | .ack j gid => moves_ack sound j gid | .drop m n u => moves_drop m n u
  | .request m .offer => moves_offer cover m | .request m (.commit ..) => moves_commit cover m _ _ _
  | .request m (.bind ..) => moves_bind m _ _ _ | .request m (.sign ..) => moves_sign cover m _ _ _ _ _

theorem fixed_hosts {n : ℕ} (seed : Fin n → Key) (P : Fin n → Prop) (d : ∀ j, Decidable (P j)) :
    fixed g (each n fun j => @ite _ _ (d j) (H (T := signer ρ W) (.identity (seed j))).run (pure none)) =
      .pure fun j => @ite _ (P j) (propDecidable _) (some (g (.h (.identity (seed j))))) none := by
  rw [fixed_eval g (noDraw_each fun j => by split; exacts [fun _ => trivial, trivial]), eval_each]
  congr 1; funext j
  by_cases c : P j
  · rw [if_pos c, if_pos c]; rfl
  · rw [if_neg c, if_neg c]; rfl
abbrev first : Links := ⟨0, fun _ => none, fun _ => none, fun _ => none⟩
theorem opening (F : Keys ρ W × State ρ W → ℝ≥0∞) (F' : Keys ρ W × Low ρ W → ℝ≥0∞)
    (hF : ∀ vk s b, Rel g s first b → F (vk, s) ≤ F' (vk, b)) :
    avg (fixed g setup) F ≤ avg (fixed g (raise ((Mldsa87.game (signer ρ W) .weak).first ()))) F' := by
  simp only [Mldsa87.game, raise_lower, setup, avg_bind', avg_pure', fixed_hosts, avg_pure]
  refine avg_mono fun seed => hF _ _ _ ?_
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun j hj => ?_, nofun, nofun, nofun, fun _ _ _ => rfl, ?_, ?_, fun j _ _ => by cases j <;> rfl, rfl, le_rfl⟩
  · simp only [if_pos hj]; rfl
  · rintro ⟨_ | _ | _, _⟩ _ e <;> cases e
  · rintro ⟨_ | _ | _, _⟩ _ _ e <;> cases e
abbrev forgery (f : Output ρ W) : Forgery (setting ρ W) := ⟨f.recoveryData, f.ctx, f.msg, f.sig, f.sig⟩
theorem last_le (c f) {s L b} (h : Rel g s L b) :
    fixed g (final k False c f s) true ≤ fixed g (raise (ending ρ W c (forgery f) b)) true := by
  have up {gid} {y : Fin ρ.n × Note (setting ρ W)} (n : y.2 ≠ .offer) (m : y ∈ under (G := setting ρ W) b.log gid) :
      y ∈ under (G := setting ρ W) s.log gid := mem_under.2 ((mem_eq h.logs.same n).2 (mem_under.1 m))
  cases c <;> simp only [ending, Joined.pairLast, Bool.false_eq_true, if_false, if_true, Mldsa87.game, raise_lower, final, h.params, ← avg_true] <;>
    cases s.description <;> (try exact le_rfl) <;> simp only [Option.elim_some, avg_bind'] <;> refine avg_mono fun o => ?_ <;>
    cases o <;> (try exact le_rfl) <;> simp only [Option.elim_some, verdict, avg_bind', avg_map', avg_pure']
  · refine avg_mono fun a => (avg_const _ _).ge.trans (avg_mono fun a' => ind_le ?_)
    rintro ⟨hc, ⟨y, hy, e⟩, -⟩
    refine ⟨hc, y, hy, fun ⟨S, ct, k, ⟨j, a⟩, c⟩ => e ⟨S, ct, k, ⟨j, up (by simp) a⟩, fun i hi ho => ?_⟩⟩
    exact (c i hi ho).imp fun pts d => ⟨up (by simp) d.1, d.2⟩
  · refine avg_mono fun a => ind_le ?_
    rintro ⟨hc, ⟨y, hy, l, e⟩, -⟩
    exact ⟨l, hc, by rw [Option.mem_def.1 hy]; rfl, fun ⟨j, S, ct, st, m⟩ => e ⟨j, S, ct, st, up (by simp) m⟩⟩

section
variable (g) (a : (o : O) → Rep o)
def above (y : O ⊕ Move ρ W) (s : State ρ W) : PMF (Upper ρ W Rep y × State ρ W) :=
  match y with | .inl o => .pure (a o, s) | .inr y => fixed g (answer strict y s)
def within (y : O ⊕ Send ρ W) (t : Low ρ W) : PMF (Lower ρ W Rep y × Low ρ W) :=
  match y with | .inl o => .pure (a o, t) | .inr y => fixed g (Mldsa87.answer y.call t)
theorem bare_inner : MaskedForm.Model.Sim.bare (within g a) = low g a := by
  funext c b; rcases c with (o | y) | e
  exacts [rfl, rfl, e.elim]
theorem val_down (fin : Forgery (setting ρ W) → Low ρ W → ℝ≥0∞) (A : Keys ρ W → Prog (O ⊕ Move ρ W) (Upper ρ W Rep) (Output ρ W))
    (vk) (t : Low ρ W) : val (within g a) fin ((down ρ W Rep).run A vk) t =
      val (nested (low g a) (down ρ W Rep).host) (fun f u => fin (forgery f) u.2) (A vk) (first, t) := by
  refine (val_aside _ _ fin _ t).trans ((val_serve _ (down ρ W Rep).host (down ρ W Rep).last fin (A vk) first t).trans ?_)
  rw [bare_inner]
  exact congrArg (val _ · _ _) (funext₂ fun f u => val_ret ..)
theorem host_step (all : ∀ y, Moves g k y) (x : O ⊕ Move ρ W) (s : State ρ W) (u : Links × Low ρ W)
    (F : Upper ρ W Rep x × State ρ W → ℝ≥0∞) (F' : Upper ρ W Rep x × Links × Low ρ W → ℝ≥0∞) (h : Rel g s u.1 u.2)
    (hF : ∀ r s (u : Links × Low ρ W), Rel g s u.1 u.2 → F (r, s) ≤ F' (r, u)) (dF : ∀ r s, Over k s → F (r, s) = 0) :
    avg (above g a x s) F ≤ avg (nested (low g a) (down ρ W Rep).host x u) F' := by
  refine le_of_le_of_eq ?_ (avg_map ..).symm
  rcases x with o | y
  · refine (avg_pure _ _).trans_le ((hF _ _ _ h).trans_eq ?_)
    have e : lawWith (low g a) ((down ρ W Rep).host (.inl o) u.1) u.2 = .pure ((a o, u.1), u.2) := PMF.pure_bind ..
    exact ((congrArg (avg · (F' ∘ fun r => (r.1.1, r.1.2, r.2))) e).trans (avg_pure _ _)).symm
  · exact all y O Rep a s u.1 u.2 F _ h (fun r s L b e => hF r s (L, b) e) dF
end
theorem same (Φ : Face (signer ρ W)) (c) (A : Player Φ (Output ρ W)) (st : Φ.Steady) (so : Sound W) (un : Covers W k) :
    chance strict Φ k False c A ≤ (below Φ (ending ρ W c)).chance ((down ρ W Φ.Rep).run A) := by
  have := st.1
  rw [chance, game, below, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_mono _ fun G => ?_)
  choose g hg using fun z => MaskedForm.Model.Sim.Drawless.pure G (st.2.2 z)
  choose a ha using fun o => MaskedForm.Model.Sim.Drawless.pure G (st.2.1 o)
  have e {σ : Type} (o) (s : σ) : fixed G ((·, s) <$> Φ.shown o) = .pure (a o, s) :=
    (fixed_map ..).trans (by rw [ha]; exact PMF.pure_map ..)
  refine (fixed_play (H := above g a) (L := fun f s => fixed g (final k False c f s) true) (MaskedForm.Model.Sim.fixed_via hg _)
    (fun | .inl o, s => e o s | .inr _, _ => MaskedForm.Model.Sim.fixed_via hg _) fun _ _ => congrArg (· true) (MaskedForm.Model.Sim.fixed_via hg _)).trans_le ?_
  refine le_of_le_of_eq ?_ (fixed_play (H := within g a)
    (L := fun f t => fixed g (raise (ending ρ W c f t)) true) (MaskedForm.Model.Sim.fixed_via hg _)
    (fun | .inl o, s => e o s | .inr _, _ => MaskedForm.Model.Sim.fixed_via hg _) fun _ _ => congrArg (· true) (MaskedForm.Model.Sim.fixed_via hg _)).symm
  simp only [val_down]
  refine opening _ _ fun vk s b h => ?_
  refine Roster.Core.Sim.live _ _ _ _ (fun s (u : Links × Low ρ W) => Rel g s u.1 u.2) (Over k)
    (fun f s d => loses g k c f d) ?_ (fun f s u r => last_le c f r) (host_step g a (moves so un)) (A vk) s (first, b) h
  rintro (o | y) s d r hr
  · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact d
  · exact stays g _ k y d r hr
end Rime.Mldsa87.StampedTie.Model
