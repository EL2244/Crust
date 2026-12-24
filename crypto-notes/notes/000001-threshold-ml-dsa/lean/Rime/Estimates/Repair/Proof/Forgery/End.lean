import Rime.Estimates.Repair.Proof.Forgery.Caps
import Rime.Estimates.Repair.Witness.Controls.Step
import Rime.Proof.Game.End
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Model
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Model.Caps
open Rime.Model.End (avg_bind' avg_map' avg_pure' avg_mono ind_le)
open Rime.Model (avg_draw avg_sample)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {O α β : Type} {Rep : O → Type} {g : Table ρ W} {k : Counts}

theorem avg_send (γ : (o : O) → Rep o) (y : Send ρ W) (f : y.Reply → α) (b : Low ρ W) (F : α × Low ρ W → ℝ≥0∞) :
    avg (lawWith (low g k γ) (f <$> send y) b) F = avg (fixed g (Plain.answer (M := k.caps) y.call b)) fun r => F (f r.1, r.2) :=
  (avg_bind (fixed g (Plain.answer (M := k.caps) y.call b)) _ F).trans
    (congrArg (avg _) (funext fun r : y.Reply × Low ρ W => avg_pure (f r.1, r.2) F))
theorem fixed_hosts {n : ℕ} (seed : Fin n → Key) (P : Fin n → Prop) (d : ∀ j, Decidable (P j)) :
    fixed g (each n fun j => @ite _ _ (d j) (H (T := signer ρ W) (.identity (seed j))).run (pure none)) =
      .pure fun j => @ite _ (P j) (propDecidable _) (some (g (.h (.identity (seed j))))) none := by
  rw [fixed_eval g (noDraw_each fun j => by split; exacts [fun _ => trivial, trivial]), eval_each]
  congr 1; funext j
  by_cases c : P j
  · rw [if_pos c, if_pos c]; rfl
  · rw [if_neg c, if_neg c]; rfl
theorem Tied.mono {P P' lk hd u o} (h : Tied g P lk hd u o) (e : ∀ a ∈ P, a ∈ P') : Tied g P' lk hd u o :=
  ⟨h.noted, fun y hy l hl => let ⟨s, a, b, c, d⟩ := h.link y hy l hl; ⟨s, a, b, e b c, d⟩⟩
theorem Kept.mono {P P' st L L' lk m hd} (h : Kept g P st L lk m hd) (e : ∀ a ∈ P, a ∈ P')
    (f : L'.offered = L.offered ∧ L'.committed = L.committed ∧ L'.revealed = L.revealed ∧ L'.flagged = L.flagged) :
    Kept g P' st L' lk m hd where
  offered := f.1 ▸ h.offered
  offer l hl := have o := h.offer l (f.1 ▸ hl); ⟨by obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 o.1; rw [e a ha]; rfl, o.2⟩
  committed := f.2.1 ▸ h.committed.mono e
  revealed := f.2.2.1 ▸ h.revealed.mono e
  flagged := f.2.2.2 ▸ h.flagged.mono e
theorem Rel.shape {s L b} (h : Rel g s L b) : ∃ lk l, b =
    ⟨s.seed, s.vk, s.description, [], s.runs, s.processes, lk, l, s.devices, s.homes, s.keys, s.shown, s.helped, s.restores⟩ :=
  ⟨b.links, b.log, by
    rw [← h.seed, ← h.vk, ← h.params, ← h.away, ← h.runs, ← h.procs, ← h.more, ← h.homes, ← h.pairs, ← h.shown, ← h.gifts, ← h.takes]⟩
theorem Rel.made {s L b} (h : Rel g s L b) (o : Option (Proc ρ W)) (q : Fin ρ.n) (home) (e : ∀ a ∈ o, a.2.i = q) :
    Rel g { s with processes := s.processes ++ o.toList, homes := s.homes ++ o.toList.map fun _ => home } (L.placed q o.isSome)
      { b with signers := b.signers ++ o.toList, homes := b.homes ++ o.toList.map fun _ => home } := by
  cases o with
  | none => simpa [Links.placed] using h
  | some a =>
    exact { h with
      procs := by rw [h.procs], homes := by rw [h.homes]
      places := by simp [Links.placed, h.places, e a rfl]
      kept := fun m hd => (h.kept m hd).mono (fun a ha => by
        obtain ⟨lt, -⟩ := List.getElem?_eq_some_iff.1 ha
        exact (List.getElem?_append_left lt).trans ha) ⟨rfl, rfl, rfl, rfl⟩ }
theorem load_place (P : Public (setting ρ W)) (i x) : Yields (·.i = i) (load (T := signer ρ W) P i x) :=
  .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ => .bind _ fun _ =>
    .bind _ fun _ => .pure rfl
theorem Yields.then {P : α → Prop} {P' : β → Prop} {p : Y (signer ρ W) α} (h : Yields P p) {f : α → Y (signer ρ W) β}
    (h' : ∀ a, P a → Yields P' (f a)) : Yields P' (p >>= f) :=
  leaves_bind h fun o e => by
    cases o with
    | none => exact fun _ e => nomatch e
    | some a => exact h' a (e a rfl)
theorem recover_place (p seed i r) : Yields (·.2.i = i) (recover (T := signer ρ W) p seed i r) :=
  .bind _ fun _ => .bind _ fun _ => (load_place ..).then fun _ e => .pure e

theorem released {l l' : Notes (setting ρ W)} (h : quiet l = quiet l') {gid : Dig} {msg y : Bytes}
    (e : Masked.Released (under l' gid) msg y) : Released (under l gid) y := by
  obtain ⟨S, c, n, ⟨j, hj⟩, e⟩ := e
  refine ⟨S, c, n, ⟨j, msg, mem_under.2 ((mem_eq h (by simp)).2 (mem_under.1 hj))⟩, fun i hi ho => ?_⟩
  obtain ⟨pts, a, b⟩ := e i hi ho
  exact ⟨pts, mem_under.2 ((mem_eq h (by simp)).2 (mem_under.1 a)), b⟩
namespace Plan
theorem final' : Final := fun ρ W g k _ c f s L b h => by
  have hl := h.logs.quiet
  simp only [Repair.game, raise_lower, final, h.params, ← avg_true]
  cases s.description with
  | none => exact le_rfl
  | some p =>
    simp only [Option.elim_some, avg_bind']
    refine avg_mono fun o => ?_
    cases o with
    | none => exact le_rfl
    | some gr =>
      simp only [Option.elim_some, verdict, avg_bind', avg_pure']
      refine avg_mono fun a => avg_mono fun a' => ind_le ?_
      rintro ⟨hc, ⟨y, hy, e⟩, -⟩
      refine ⟨hc, y, hy, ?_⟩
      cases c
      · exact fun j S c m => e j S c (mem_under.2 ((mem_eq hl (by simp)).2 (mem_under.1 m)))
      · exact fun m => e (released hl m)
      · exact e.imp_left fun e m => e (released hl m)
theorem name : Name := fun ρ W g k _ p O Rep γ s L b F F' h hF _ => by
  obtain ⟨lk, l, rfl⟩ := h.shape
  simp only [answer, relay, avg_pure']
  by_cases short : p.name.length < 256
  · rw [dif_pos short, avg_send]
    rw [Plain.answer.eq_def (M := k.caps)]; dsimp only; rw [Repair.answer.eq_def (M := k.caps)]; dsimp only
    simp only [avg_pure', short, List.not_mem_nil, true_and, not_false_eq_true, Honest]
    refine hF _ _ _ _ ?_
    split
    · exact { h with params := rfl }
    · exact h
  · rw [dif_neg short, if_neg fun c => short c.2.1]
    exact (hF _ _ _ _ h).trans_eq (avg_pure _ F').symm
theorem recover' : Recover := fun ρ W g k _ j r O Rep γ s L b F F' h hF _ => by
  obtain ⟨lk, l, rfl⟩ := h.shape
  refine le_of_le_of_eq ?_ (avg_send γ (.recover j r) (fun r : Bool × Bytes => (r.1, L.placed j r.1)) _ F').symm
  rw [Plain.answer.eq_def (M := k.caps)]; dsimp only; rw [Repair.answer.eq_def (M := k.caps)]; dsimp only
  obtain ⟨seed, vk, _ | p, runs, procs, kept, log, more, homes, pairs, shown, gifts, takes⟩ := s <;> simp only [answer]
  · simp only [avg_pure']; exact hF _ _ _ _ h
  by_cases c : j ∉ W.C
  · simp only [if_pos c, if_pos (show Honest (G := setting ρ W) j from c), avg_bind', avg_map']
    exact avg_le_avg fun o ho => (avg_const _ _).symm.trans_le (avg_mono fun y => hF _ _ _ _
      (h.made o j _ (fixed_leaves g (recover_place ..) o ho)))
  · simp only [if_neg c, if_neg (show ¬ Honest (G := setting ρ W) j from c), avg_pure']; exact hF _ _ _ _ h
theorem ack : Ack := fun ρ W g k _ j gid O Rep γ s L b F F' h hF _ => by
  obtain ⟨lk, l, rfl⟩ := h.shape
  simp only [relay]
  rw [avg_draw]
  refine le_of_le_of_eq ?_ (congrArg (avg _) (funext fun rnd => avg_send γ (.ack j gid rnd) (·, L) _ F')).symm
  simp only [answer, Plain.answer, Honest, Away.root, Plain.away, ne_eq, reduceCtorEq, not_false_eq_true,
    implies_true, and_true]
  by_cases c : j ∉ W.C
  · simp only [if_pos c, avg_bind', avg_sample, avg_map']
    exact avg_mono fun rnd => avg_mono fun o => hF _ _ _ _ h
  · simp only [if_neg c, avg_pure']; exact (hF _ _ _ _ h).trans_eq (avg_const _ _).symm
theorem opening' : Opening := fun ρ W g k _ c F F' hF => by
  simp only [Repair.game, raise_lower, setup, avg_bind', avg_pure', fixed_hosts, avg_pure]
  refine avg_mono fun seed => avg_mono fun more => hF _ _ _ ?_
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl,
    fun _ _ => ⟨rfl, nofun, ⟨rfl, nofun⟩, ⟨rfl, nofun⟩, ⟨rfl, nofun⟩⟩, rfl, le_rfl⟩
theorem start : Start := fun ρ W g k hu j O Rep γ s L b F F' h hF out => by
  obtain ⟨lk, l, rfl⟩ := h.shape
  refine le_of_le_of_eq ?_ (avg_send γ (.start j) (fun r : Option (Message (setting ρ W)) => (r.bind seen, L)) _ F').symm
  rw [Plain.answer.eq_def (M := k.caps)]; dsimp only; rw [Repair.answer.eq_def (M := k.caps)]; dsimp only
  obtain ⟨seed, vk, _ | p, runs, procs, kept, log, more, homes, pairs, shown, gifts, takes⟩ := s <;> simp only [answer]
  · simp only [avg_pure']; exact hF _ _ _ _ h
  by_cases hj : j ∈ W.C
  · rw [if_neg (not_not.2 hj), if_neg fun c => c.1 hj]; simp only [avg_pure']; exact hF _ _ _ _ h
  rw [if_pos hj, avg_map']
  split
  · rw [avg_map']
    exact avg_mono fun o => by cases o <;> exact hF _ _ _ _ { h with runs := rfl }
  · rename_i c
    refine ((avg_mono fun o => (out _ _ ?_).le).trans_eq (avg_const _ 0)).trans zero_le
    by_contra n
    exact c ⟨hj, (room' ρ W g k hu).2.1 ⟨seed, vk, some p, runs, procs, kept, log, more, homes, pairs, shown, gifts, takes⟩ j _ n⟩
theorem deliver : Deliver := fun ρ W g k _ m r O Rep γ s L b F F' h hF _ => by
  obtain ⟨lk, l, rfl⟩ := h.shape
  refine le_of_le_of_eq ?_ (avg_send γ (.step m r) (fun r : Option (Message (setting ρ W)) => (r.bind seen, L)) _ F').symm
  obtain ⟨seed, vk, _ | p, runs, procs, kept, log, more, homes, pairs, shown, gifts, takes⟩ := s <;>
    simp only [answer, Plain.answer]
  · simp only [avg_pure']; exact hF _ _ _ _ h
  rcases runs[m]? with _ | ⟨j, _ | a⟩
  · simp only [avg_pure']; exact hF _ _ _ _ h
  · simp only [avg_pure']; exact hF _ _ _ _ h
  simp only [avg_bind', avg_map']
  refine avg_mono fun o => ?_
  cases o with
  | some y => rw [Option.elim_some, avg_pure']; exact hF _ _ _ _ { h with runs := rfl }
  | none =>
    obtain ⟨ks, x, ps, v⟩ := Control.val_spill (T := signer ρ W) g j a r
    rw [Option.elim_none, Rime.Live.fixed_of_noDraw g (Control.sure_spill (T := signer ρ W) j a r), avg_pure]
    rw [show Rime.Live.ev g (Run.spill (T := signer ρ W) j a r).run = _ from v]
    exact hF _ _ _ _ { h with runs := rfl }
end Plan
end Rime.Estimates.Repair.Model
