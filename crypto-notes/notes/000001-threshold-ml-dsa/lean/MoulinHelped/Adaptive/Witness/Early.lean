import MoulinHelped.Adaptive.Witness.Across
import MoulinHelped.Adaptive.Witness.InBatchFall
import MoulinHelped.Adaptive.Witness.Midway
/-! # A session goes on after a fall before its commit point -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness.Early
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Correct (Tables Accepted)
open MoulinHelped.Witness (waveDg PathN)
open MoulinHelped.Witness.Across (Shares PhaseRun key_cut)
variable {G : Setup} {g : Tables}

theorem after_six {t K M z I T} (h : MoulinHelped.Witness.Across.Cut (G := three.static ∅) g t K M z I T) {xs z'} (more : MoulinHelped.Witness.Path MoulinHelped.Task.plan g z xs z')
    (hw : z'.1 = z.1) (slow : ∀ x ∈ xs, ∀ c ts m v, x ≠ .online (.fastSign c ts m v)) (j : Party three) :
    ∃ (xs₀ : _) (z₀ : Stand three) (ys : _) (z₂ : Stand three), Path g .init xs₀ z₀ ∧ z₀.falls = [] ∧
      static z₀ = upGame (M.1, M.2.1) ∧ Calm z₀ ∧ z₀.opened = [] ∧ Path g (z₀.without j) ys z₂ ∧
      Follows j (upSid I) (upTable T) (z₀.without j).w z₀.s.stored (upGame (z'.1, z'.2.1)) z₂ ∧
      weight z₂.opened ≤ ((xs.map (·.up)).map cost).sum ∧ List.Forall₂ (Alike j) z.1.up.runs z₂.w.runs := by
  obtain ⟨xs₀, z₀, a, b, c, d, o, -, -, go⟩ := after_halt three_alone ⟨h.first, h.idle, h.second, h.third, h.len, h.table, h.named, h.fresh⟩ more hw slow
  obtain ⟨ys, z₂, p, fol, q, like⟩ := go j
  exact ⟨xs₀, z₀, ys, z₂, a, b, c, d, o, p, fol, by simpa [weight, o, show (z₀.without j).opened = [] from o] using q.spent, like⟩
theorem capped_after {z₀ z₂ : Stand three} {I T B y} (f₀ : z₀.falls = []) (calm : Calm z₀)
    (h : Follows 2 I T (z₀.without 2).w B y z₂) (wt : weight z₂.opened ≤ 32) : z₂.Capped :=
  capped_few f₀ calm (h.2.1.heads.trans (without_runs z₀ 2)) (by simp [Stand.fallen, h.1]) wt
theorem each_up {t K M z I T} (h : MoulinHelped.Witness.Across.Cut (G := three.static ∅) g t K M z I T) (i) (hi : i ∈ t.parties) : ∃ a ∈ M.1.up.runs, a.party = i ∧
    a.transcript.task = t.up ∧ a.transcript.sid = some (upSid I) ∧ a.transcript.past.length = 2 ∧ a.wait.isSome := by
  obtain ⟨a, m, e₁, e₂, e₃, e₄, e₅⟩ := h.each i hi
  exact ⟨upPrep a, List.mem_map_of_mem m, e₁, congrArg (·.up) e₂, (up_sid _).trans (by rw [e₅]; rfl), by simpa [upPrep, MoulinHelped.Run.up, MoulinHelped.Transcript.up] using e₃,
    by simpa [upPrep, MoulinHelped.Run.up] using e₄⟩
theorem passed_up {t K M z I T W w'} (h : MoulinHelped.Witness.Across.Cut (G := three.static ∅) g t K M z I T) (n : Near (2 : Party three) (upSid I) (upTable T) W z.1.up w')
    (h0 : 0 ∈ t.parties := by decide) : (w'.committed.lookup (upSid I)).isSome := by
  obtain ⟨a, m, e₁, e₂, e₃⟩ := h.ended 0 h0
  exact n.done (upPrep a) (List.mem_map_of_mem m) (by rw [show (upPrep a).party = 0 from e₁]; decide) ((up_sid _).trans (by rw [e₂]; rfl))
    (by simpa [upPrep, MoulinHelped.Run.up] using e₃)
theorem kept_share {j : Party G} {B f s s'} (h : At j B f s s') {y} (m : y ∈ s.stored) (n : y.1 ≠ j) : y ∈ s'.stored :=
  List.mem_of_mem_filter (h.stored ▸ List.mem_filter.2 ⟨m, decide_eq_true n⟩)

theorem _root_.MoulinHelped.Adaptive.Witness.commits_across_fall : CommitsAcrossFall := ⟨three, three_fit, fun g s rng hb => by
  obtain ⟨T, δ, r, N, κ, wd, key, he, hl, hT, c, h0, tags, hc⟩ := MoulinHelped.Witness.Keyed.key_made g s rng hb
  obtain ⟨xs, w, sM, hp, hlen, -, hst, hrep, -, hfrom, -, M, I, cut⟩ := key_cut he hl
  obtain ⟨xs₀, z₀, ys, z₂, p₀, f₀, st, calm, o₀, p₂, fol, wt, like⟩ := after_six (g := g) cut (.nil _) rfl nofun 2
  have ew : z₀.w = MoulinHelped.World.up (G := three) (C := ∅) M.1 := congrArg (·.1) st
  have home : key.up.committee = 0 := hl.home
  have none₀ : z₀.s.stored = [] := (congrArg (·.2.stored) st).trans (by simp only [upGame, cut.same]; rfl)
  obtain ⟨_, q₂⟩ := cut.second
  have tabs : M.1.tables = [(I, T)] := by
    have nd := (MoulinHelped.Witness.More.sane_reached (MoulinHelped.Witness.trio_ok 1) ⟨_, q₂.1⟩).tables
    have all : ∀ y ∈ M.1.tables.map (·.1), y = I := fun y m => by
      obtain ⟨a, ma, e⟩ := MoulinHelped.Witness.tables_runs q₂.1 y m
      obtain ⟨c, hc⟩ := List.getElem?_of_mem ma
      exact Option.some.inj (e.symm.trans (cut.fresh c a (Nat.zero_le _) hc).1)
    have tb := cut.table
    rcases hM : M.1.tables with _ | ⟨⟨I', T'⟩, _ | ⟨y, l⟩⟩ <;> rw [hM] at nd all tb
    · cases tb
    · obtain rfl := all I' (by simp)
      simpa using tb
    · exact absurd ((all I' (by simp)).trans (all y.1 (by simp)).symm) (by simp at nd; exact nd.1.1)
  have tabs' : z₀.w.tables = [(upSid I, upTable T)] := by rw [ew]; simp only [MoulinHelped.World.up, tabs]; rfl
  obtain ⟨n, f, k⟩ := fol.2
  obtain ⟨a₀, -, -, t₀, s₀, -⟩ := each_up cut 0 (by decide)
  have task : (upSid (G := three) (C := ∅) I).1 = .keygen 0 := by
    obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 s₀
    exact (congrArg (·.1) e).symm.trans t₀
  refine ⟨xs₀, ys, z₀, z₂, 2, key.up, c, _, upSid I, upTable T, p₀, f₀, by rw [ew]; simp only [MoulinHelped.World.up, cut.committed]; rfl,
    by rw [home]; simp only [Task.dealers, Task.holders, Task.parties, three_members, Fin.sort_univ]; decide, fun i _ => ?_, answer_fall (may_three f₀ 2), tabs', ?_, p₂, fol.1,
    by simpa [heads, Stand.without] using congrArg List.length n.heads, ?_, ⟨⟨rng, hT⟩, ⟨h0, tags⟩, fun i mi => ?_⟩, fun y m e => ?_,
    capped_after f₀ calm fol (wt.trans (Nat.zero_le _))⟩
  · rw [ew, home]; exact each_up cut i (by show i ∈ (MoulinHelped.Witness.trio 1).members 0; rw [MoulinHelped.Witness.trio_on_zero]; exact mem_univ _)
  · simp only [Stand.history, tabs', List.filter_cons, task, Task.parties, three_members]; simp
  · have wc : w.committed = [(I, 0)] := cut.passed
    have one : pass (upSid I) z₂.w.committed = [(upSid I, fun _ => upShares 0)] := n.committed.trans (by
      simp only [upGame, MoulinHelped.World.up, wc]
      show pass (upSid (G := three) (C := ∅) I) [(upSid (G := three) (C := ∅) I, fun _ => upShares 0)] = _
      exact if_pos (by simp))
    rw [pass, if_pos (passed_up cut n)] at one
    rw [one]; rfl
  · have ne : i ≠ 2 := by simpa using (mem_sdiff.1 mi).2
    obtain ⟨v, hv⟩ := hst i (mem_sdiff.2 ⟨by rw [MoulinHelped.Witness.trio_on_zero]; exact mem_univ _, notMem_empty _⟩)
    refine ⟨k.reports _ (List.mem_map_of_mem (f := fun y : _ × MoulinHelped.KeyInfo => (y.1, y.2.up)) (hrep i)) ne, kept_share k ?_ ne⟩
    rw [three_f]
    exact List.mem_map.2 ⟨_, hv, by rw [show v = _ from (hfrom _ hv).trans (hc i)]; rfl⟩
  · exact absurd (k.mine y m e) (by rw [none₀]; exact List.not_mem_nil)⟩
theorem _root_.MoulinHelped.Adaptive.Witness.signs_after_early_fall : SignsAfterEarlyFall := by
  obtain ⟨g, key, s, c, w, b, s₀, s₁, s₂, s₃, s₄, e, D₀, msg, share, x, k, σ, ys, hk, hs, h⟩ := phase_three
  obtain ⟨K, M, I, T, cut, same, sid⟩ := h.cut
  obtain ⟨⟨_, m₁⟩, -⟩ := h.first
  obtain ⟨⟨_, m₂⟩, -⟩ := h.second
  obtain ⟨_, m₃⟩ := h.third
  have one {x s s' y} (m : fixed g (MoulinHelped.State.answer MoulinHelped.realHooks x s) = .pure (y, s')) :=
    MoulinHelped.Witness.Path.single g (MoulinHelped.Witness.after_mem g w s b x y s' m)
  obtain ⟨xs₀, z₀, zs, z, p₀, f₀, st, calm, o₀, p₂, fol, wt, like⟩ := after_six cut
    (MoulinHelped.Witness.Path.append g (one m₁) (MoulinHelped.Witness.Path.append g (one m₂) (MoulinHelped.Witness.Path.append g (one m₃) h.rest.1))) rfl (fun x m => by
      simp only [List.mem_append, List.mem_singleton] at m
      rcases m with rfl | rfl | rfl | m
      exacts [nofun, nofun, nofun, by obtain ⟨c, r, p, rfl⟩ := h.rest.2 x m; nofun]) 2
  have ew : z₀.w = MoulinHelped.World.up (G := three) (C := ∅) M.1 := congrArg (·.1) st
  have holds := holds_up hk (y := z₀) ((congrArg (·.2.stored) st).trans (by simp only [upGame, up_stored, same]))
  obtain ⟨n, f, at'⟩ := fol.2
  let d : Transcript three := (waveDg D₀ [0] msg).up
  have dt : d.task = .batch univ key.up ⟨4, 0, 0, {1, 2, 3}⟩ := congrArg (·.up) h.task
  have m : three.members key.up.committee = univ := (show key.up.committee = 0 from hk.home) ▸ three_members
  have tb : z₀.w.tables.lookup (upSid I) = some (upTable T) := by rw [ew, up_tables, cut.table]; rfl
  have keep : ∀ y ∈ s₀.stored, y ∈ s₄.stored := fun y u => MoulinHelped.Witness.recs_path g
    (MoulinHelped.Witness.Path.append g (one m₁) (MoulinHelped.Witness.Path.append g (one m₂) (MoulinHelped.Witness.Path.append g (one m₃) h.rest.1))) y u
  obtain ⟨no, hno⟩ := List.getElem?_of_mem (kept_share at' (y := (0, key.up, _))
    (List.mem_map_of_mem (f := fun y : _ × MoulinHelped.KeyInfo × Vals => (y.1, y.2.1.up, y.2.2)) (keep _ ((hk.stored 0 _).2 rfl))) (show (0 : Party three) ≠ 2 by decide))
  have few : weight z.opened ≤ 32 := wt.trans (by
    have : ((ys.map (MoulinHelped.Move.up (C := ∅))).map cost).sum = 0 := List.sum_eq_zero fun n m => by
      simp only [List.map_map, List.mem_map] at m
      obtain ⟨x, m, rfl⟩ := m
      obtain ⟨_, _, _, rfl⟩ := h.rest.2 x m
      rfl
    simp only [List.map_append, List.sum_append, this]; exact (by decide : 1 + (1 + (1 + 0)) ≤ 32))
  obtain ⟨a₀, -, -, t₀, i₀, -⟩ := each_up cut 0 (mem_univ _)
  have task : (upSid (G := three) (C := ∅) I).1 = .batch univ key.up ⟨4, 0, 0, {1, 2, 3}⟩ := by
    obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 i₀
    exact (congrArg (·.1) e).symm.trans t₀
  have f₁ : (Task.batch univ key.up ⟨4, 0, 0, {1, 2, 3}⟩ : Task three).f = 1 := three_f _
  refine ⟨three, g, xs₀, zs, z₀, z, 2, univ, key.up, s, c, ⟨4, 0, 0, {1, 2, 3}⟩, 0, no, msg, d, upSid I, upTable T, _, share, x, k, σ, three_fit, p₀, f₀, holds, hs,
    by simp only [Task.dealers, Task.holders, Task.parties, f₁, Fin.sort_univ]; decide,
    by simp only [Task.rounders, Task.holders, Task.parties, f₁, Fin.sort_univ]; decide,
    fun i _ => ew ▸ each_up cut i (mem_univ _), fun u => ?_, tb, answer_fall (may_three f₀ 2), ?_, p₂, fol.1,
    by simpa [heads, Stand.without] using congrArg List.length n.heads, (let ⟨_, e⟩ := Option.isSome_iff_exists.1 (passed_up cut n (mem_univ _)); List.mem_map_of_mem (MoulinHelped.Witness.lookup_mem e)), dt,
    (up_sid _).trans (congrArg (Option.map upSid) (?_ : _ = some I)), ⟨_, rfl, rfl⟩, fun i mi => ?_, fun i mi => ?_, ?_,
    h.accepted, h.others, h.less, ⟨_, hno, rfl⟩, capped_after f₀ calm fol few, fun y my => ?_⟩
  · obtain ⟨_, q⟩ := cut.first
    have sane := MoulinHelped.Witness.More.sane_reached (MoulinHelped.Witness.trio_ok 1) ⟨_, q.1⟩
    rw [ew] at u
    simp only [MoulinHelped.World.up, List.map_map, cut.committed, List.mem_map] at u
    obtain ⟨y, my, ey⟩ := u
    obtain ⟨a, ma, ea, -⟩ := (sane.passed.2 I).1 (List.mem_map.2 ⟨y, my, sid_up_inj.1 ey⟩)
    exact (cut.idle a ma).2 ea
  · exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨MoulinHelped.Witness.lookup_mem tb, by simp [task, Task.parties]⟩, rfl⟩
  · obtain ⟨t, _ | ⟨r, l⟩⟩ := D₀
    · cases sid
    · exact sid
  · obtain ⟨a, ma, e₁, e₂, e₃, e₄, y, my, e₅⟩ := h.sent i
    obtain ⟨u, hn⟩ := List.getElem?_of_mem ma
    refine ⟨upOnline a, List.mem_of_getElem? (at'.runs u _ ((List.getElem?_map ..).trans (by rw [hn]; rfl)) fun q => (mem_erase.1 mi).1 (e₁.symm.trans q)), e₁,
      congrArg (·.up) e₂, ?_, by simpa [upOnline, MoulinHelped.Run.up] using e₄, _, by
        simp only [upOnline, MoulinHelped.Run.up, List.head?_map, Option.mem_def.1 my]; rfl, e₅⟩
    show (a.transcript.past.map _).drop 5 = _
    rw [← List.map_drop, e₃]; rfl
  · obtain ⟨a, ma, κ, mκ, r⟩ := h.shown i
    have := peer_alike like d i
    rw [up_peerRun, Option.mem_def.1 ma] at this
    generalize hy : z.w.peerRun d i = y at this
    cases this with
    | some u =>
      have pa : a.party = i := by have := List.find?_some ma; simp only [decide_eq_true_eq] at this; exact this.1
      refine ⟨_, rfl, κ.up, ?_, r⟩
      rw [u.2.2.2 fun q => (mem_erase.1 mi).1 (pa.symm.trans q)]; simp only [upPrep, MoulinHelped.Run.up, Option.mem_def.1 mκ]; rfl
  · rw [h.response]
    funext i
    have e (n) : told z.w d n = MoulinHelped.Witness.More.dy w (waveDg D₀ [0] msg) n := (told_alike like d n).trans (told_up w _ n)
    rw [e, up_reply]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl rfl) rfl) rfl
  · obtain rfl := Option.some.inj (hno.symm.trans my)
    simp [Stand.fallen, fol.1]
end MoulinHelped.Adaptive.Witness.Early
