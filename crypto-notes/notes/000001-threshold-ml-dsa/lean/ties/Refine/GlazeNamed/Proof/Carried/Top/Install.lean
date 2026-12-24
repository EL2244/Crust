import Refine.GlazeNamed.Proof.Carried.Base
import Common.Threshold.Proof.Fixed
/-! # A file is installed alike in both games -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
open Named (Sn Shelf Public₇)
open Common.Threshold.Witness (fixed_bind fixed_bind' fixed_map)
variable {Y : Setup} {α β : Type}

theorem below_bind' (g : Y.Tables) (p : Below Y α) (f : α → Below Y β) (c : Config Y.S) :
    below g (p.bind f) c = (below g p c).bind fun r => below g (f r.1) r.2 := by
  rw [below, Common.Prog.serve_bind, fixed_bind']; rfl

/-- A public program reads the table and leaves the coins as they are. -/
theorem public_law (g : Y.Tables) {Q σ : Type} {V : Q → Type} (h : (y : Q) → σ → Prog Y.Point (Streams.Hashes₈ Y.N) (V y × σ)) (z : σ)
    (F : (y : Bytes ⊕ Named.Ora₇) → Prog Q V (Two (fun _ => Out) Named.Ora₇.Ans y))
    (hF : ∀ y, fixed g ((F y).serve h z) = .pure (publicly g y, z)) (p : Public₇ α) :
    fixed g ((p.via F).serve h z) = (fixed (publicly g) p).map (·, z) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, z) a).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask y k ih =>
    show fixed g (((F y).bind fun r => (k r).via F).serve h z) = _
    rw [Common.Prog.serve_bind, fixed_bind', hF, PMF.pure_bind]
    exact ih _
/-- The relation on pools reads no file of the front or of the shelf. -/
theorem Pooled.refiled {K : Funs Y} {g : Y.Tables} {i a file} {t : Notes Y} {s : Y.S.State} {σ} (h : Pooled K g i a file t s σ) (f f') :
    Pooled K g i a file { t with files := f } (s.1, { s.2 with files := f' }) σ := by
  unfold Pooled at h ⊢
  dsimp only
  split
  · rename_i e; rwa [e] at h
  rename_i id B e
  rw [e] at h
  obtain ⟨h, r, m, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, z⟩ := h
  refine ⟨h, r, m, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, ?_⟩
  split
  · rename_i e'; rwa [e'] at z
  · rename_i p e'
    rw [e'] at z
    exact ⟨z.named, z.lengths, z.own, z.paths, z.lines, z.link, z.sent, z.tag, z.early, z.retired, z.stages⟩

variable (K : Calls Y) (g : Y.Tables) (pub : Public × Pair) (dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G)
/-- A public call, from a step of the game. -/
def published : (y : Bytes ⊕ Named.Ora₇) →
    Prog (Y.Point ⊕ Ask₃ Y.G) (Two (Streams.Hashes₈ Y.N) fun x => x.1.Ans) (Two (fun _ => Out) Named.Ora₇.Ans y)
  | .inl y => call (R := Two (Streams.Hashes₈ Y.N) fun x : Ask₃ Y.G => x.1.Ans) (.inl (.inl (.inl (.inl y))))
  | .inr z => call (R := Two (Streams.Hashes₈ Y.N) fun x : Ask₃ Y.G => x.1.Ans) (.inl (.inr z))
theorem step_install (i : Party Y.ρ) (run r file kept seed) (s : Y.S.State) : Y.S.step i run (.inr (.install r file kept)) seed s =
    (fun r => ((r.1, []), r.2)) <$> (fun sn => (.installed sn, s.1, sn.elim s.2 fun x => { s.2 with files := update s.2.files x (some file) })) <$>
      (Named.install Y.G s.1.1.1.1.1.1 r file kept).via published := by
  simp only [Streams.scheme₈, Named.wrapped]
  generalize Named.install Y.G s.1.1.1.1.1.1 r file kept = p
  congr 3
theorem below_install (c : Config Y.S) (hc : ∀ i, c.log.Corrupt i ↔ i ∈ Y.C) (i : Party Y.ρ) (hi : i ∉ Y.C) (r file kept) :
    below g (stepAt i 0 (.inr (.install r file kept))) c =
      (fixed (publicly g) (Named.install Y.G (c.state i).1.1.1.1.1.1 r file kept)).map fun sn => (some (.installed sn),
        stepped c i 0 (.inr (.install r file kept)) (.installed sn) ((c.state i).1,
          sn.elim (c.state i).2 fun x => { (c.state i).2 with files := update (c.state i).2.files x (some file) }) c.shared) := by
  show below g (Prog.bind (call _) _) c = _
  rw [below_bind', below, Common.serve_call, Common.Threshold.Model.answer, if_pos ⟨fun h => hi ((hc i).1 h), trivial, nofun⟩, fixed_bind,
    PMF.bind_bind]
  refine (congrArg (PMF.bind · _) (PMF.bind_pure _)).trans ((congrArg _ (funext fun seed => ?_)).trans (PMF.bind_const _ _))
  rw [fixed_bind, step_install]
  generalize Named.install Y.G (c.state i).1.1.1.1.1.1 r file kept = p
  show ((fixed g ((Prog.bind (Prog.bind (p.via published) _) _).serve _ _)).bind _).bind _ = _
  rw [Common.Prog.serve_bind, fixed_bind', Common.Prog.serve_bind, fixed_bind', public_law g _ _ _ fun y => by cases y <;> rfl,
    PMF.bind_bind, PMF.bind_bind, PMF.bind_bind, PMF.bind_map]
  refine congrArg _ (funext fun sn => ?_)
  exact (PMF.pure_bind _ _).trans ((PMF.pure_bind _ _).trans (PMF.pure_bind _ _))
theorem coupled_install (i r file kept) : Coupled K g pub dealt (.inr (.install i r file kept)) := fun s t c h => by
  have e : below g (front K.φ pub.1 (.inr (.install i r file kept)) t) c = (below g (stepAt i 0 (.inr (.install r file kept))) c).map fun z =>
      let sn := z.1.bind fun | .installed sn => sn | .inner _ => none
      ((sn, sn.elim t fun x => { t with files := update t.files i (update (t.files i) x (some file)) }), z.2) := below_bind' ..
  by_cases hi : i ∈ Y.C
  · refine ⟨.pure (none, s, t, c), by rw [host, if_pos hi, PMF.pure_map], ?_, fun a ha => ?_⟩
    · have : below g (stepAt i 0 (.inr (.install r file kept))) c = .pure (none, c) := by
        show below g (Prog.bind (call _) _) c = _
        rw [below_bind', below, Common.serve_call, Common.Threshold.Model.answer, if_neg fun n => n.1 ((h.corrupt i).2 hi)]
        exact PMF.pure_bind _ _
      rw [e, this, PMF.pure_map, PMF.pure_map]; rfl
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 ha; exact h
  refine ⟨(fixed (publicly g) (Named.install Y.G (dealt i).1.1 r file kept)).map fun sn =>
    (sn, sn.elim s fun x => { s with files := update s.files i (update (s.files i) x (some file)) },
      sn.elim t fun x => { t with files := update t.files i (update (t.files i) x (some file)) },
      stepped c i 0 (.inr (.install r file kept)) (.installed sn) ((c.state i).1,
        sn.elim (c.state i).2 fun x => { (c.state i).2 with files := update (c.state i).2.files x (some file) }) c.shared), ?_, ?_, fun a ha => ?_⟩
  · rw [host, if_neg hi, PMF.map_comp]; rfl
  · rw [e, below_install g c h.corrupt i hi, (h.keys i).2.1, ← (h.keys i).1, PMF.map_comp, PMF.map_comp]; rfl
  obtain ⟨sn, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
  have key (fs : Party Y.ρ → Sn → Option Bytes) (ft) (f) (same : ∀ j ∉ Y.C, ft j = fs j ∧ (j = i → f = fs j) ∧ (j ≠ i → fs j = s.files j)) :
      Sim K g pub dealt { s with files := fs } { t with files := ft }
        (stepped c i 0 (.inr (.install r file kept)) (.installed sn) ((c.state i).1, { (c.state i).2 with files := f }) c.shared) := by
    have st (j) : ∃ f', (stepped c i 0 (.inr (.install r file kept)) (.installed sn) ((c.state i).1, { (c.state i).2 with files := f })
        c.shared).state j = ((c.state j).1, { (c.state j).2 with files := f' }) ∧ (j = i → f' = f) ∧ (j ≠ i → f' = (c.state j).2.files) := by
      by_cases a : j = i
      · subst a; exact ⟨f, stepped_self .., fun _ => rfl, fun n => (n rfl).elim⟩
      · exact ⟨_, stepped_other c a .., fun n => (a n).elim, fun _ => rfl⟩
    refine ⟨h.sound, h.public, fun j => Iff.trans (by simp [stepped, Log.add, Log.Corrupt]) (h.corrupt j), h.ideal, h.asked, h.answered,
      fun j run x ⟨o, n, m⟩ => h.started j run x ⟨o, n, by simpa [stepped, Log.add] using m⟩, fun j => ?_, fun j hj => ⟨(same j hj).1, ?_⟩,
      h.sizes, fun j hj id => ?_, h.last, fun j a hj => ⟨(h.signers j a hj).1, ?_⟩⟩
    all_goals obtain ⟨f', e, e1, e2⟩ := st j; rw [e]
    · exact h.keys j
    · by_cases a : j = i
      · exact (e1 a).trans ((same j hj).2.1 a)
      · exact (e2 a).trans ((h.files j hj).2.trans ((same j hj).2.2 a).symm)
    · exact h.took j hj id
    · exact (h.signers j a hj).2.refiled _ _
  cases sn with
  | none => exact key s.files t.files _ fun j hj => ⟨(h.files j hj).1, fun a => a ▸ (h.files j hj).2, fun _ => rfl⟩
  | some x =>
    refine key _ _ _ fun j hj => ?_
    by_cases a : j = i
    · subst a; simp [(h.files j hj).1, (h.files j hj).2]
    · simp [a, (h.files j hj).1]

end Refine.Glaze.Play
