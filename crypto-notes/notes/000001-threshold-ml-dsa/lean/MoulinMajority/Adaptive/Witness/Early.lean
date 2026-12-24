import MoulinMajority.Adaptive.Witness.Across
import MoulinMajority.Adaptive.Witness.EarlyPath
import MoulinMajority.Adaptive.Witness.Midway
/-! # A session goes on after a fall before its commit point -/
noncomputable section
namespace MoulinMajority.Adaptive.Witness.Early
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open MoulinMajority.Correct (Tables Accepted)
open MoulinMajority.Witness (waveDg PathN)
open MoulinMajority.Witness.Across (Shares PhaseRun key_cut)
variable {G : Setup} {g : Tables}

def Alike (j : Party G) (a b : PrepRun G) : Prop := b.party = a.party ∧ b.transcript.sid = a.transcript.sid ∧
  b.log.reverse[2]? = a.log.reverse[2]? ∧ (a.party ≠ j → b.result = a.result)
theorem find_alike {α} {R : α → α → Prop} {p : α → Bool} (hp : ∀ a b, R a b → p b = p a) :
    ∀ {l l' : List α}, List.Forall₂ R l l' → Option.Rel R (l.find? p) (l'.find? p)
  | _, _, .nil => .none
  | a :: _, b :: _, .cons h t => by
    simp only [List.find?_cons, hp a b h]
    cases p a
    exacts [find_alike hp t, .some h]
theorem peer_alike {j} {w w' : World G} (h : List.Forall₂ (Alike j) w.runs w'.runs) (d i) : Option.Rel (Alike j) (w.peerRun d i) (w'.peerRun d i) :=
  find_alike (fun a b u => by rw [u.1, u.2.1]) h
theorem told_alike {j} {w w' : World G} (h : List.Forall₂ (Alike j) w.runs w'.runs) (d n) : told w' d n = told w d n := sum_congr rfl fun i _ => by
  have := peer_alike h d i
  generalize w.peerRun d i = x, w'.peerRun d i = y at this
  cases this with
  | none => rfl
  | some u => simp only [Option.elim_some, u.2.2.1]
theorem after_cut {t K M z I T} (h : MoulinMajority.Witness.Across.Cut (G := three.static ∅) g t K M z I T) {xs z'} (more : MoulinMajority.Witness.Path MoulinMajority.Task.plan g z xs z')
    (hw : z'.1 = z.1) (j : Party three) : ∃ (xs₀ : _) (z₀ : Stand three) (ys : _) (z₂ : Stand three), Path g .init xs₀ z₀ ∧ z₀.falls = [] ∧
      static z₀ = upGame (M.1, M.2.1) ∧ Calm z₀ ∧ z₀.opened = [] ∧ Path g (z₀.without j) ys z₂ ∧
      Follows j (upSid I) (upTable T) (z₀.without j).w z₀.s.stored (upGame (z'.1, z'.2.1)) z₂ ∧
      weight z₂.opened ≤ ((xs.map (·.up)).map cost).sum ∧ List.Forall₂ (Alike j) z.1.up.runs z₂.w.runs := by
  let _ := Bad.of (G := three) ∅
  obtain ⟨_, p₁⟩ := h.first
  obtain ⟨_, p₂⟩ := h.second
  obtain ⟨x₃, p₃⟩ := h.third
  obtain ⟨xs₀, z₀, q₀, f₀, st, calm, o₀⟩ := reach_three (PathN.append g p₁ p₂)
  have ew : z₀.w = M.1.up := congrArg (·.1) st
  have kind (c : ℕ) (a) (e : M.1.up.runs[c]? = some a) : a.wait = none ∧ a.transcript.sid ≠ some (upSid I) ∨
      a.transcript.sid = some (upSid I) ∧ 3 ≤ a.log.length ∧ a.result = none := by
    rcases lt_or_ge c K.1.runs.length with u | u
    · obtain ⟨k₁, k₂⟩ := h.idle _ (List.getElem_mem u)
      obtain ⟨b, e', v⟩ := went_path (still_of_path (C := ∅) p₂.1) (i := c) (a := upPrep K.1.runs[c]) (by simp [upGame, u])
      have w₀ : (upPrep (C := ∅) K.1.runs[c]).wait = none := by simp only [upPrep, MoulinMajority.Run.up, k₁]; rfl
      obtain rfl := (Option.some.inj (e.symm.trans e')).trans (v.2.2.2 w₀)
      refine .inl ⟨w₀, fun q => k₂ ?_⟩
      obtain ⟨I', e₁, e₂⟩ := Option.map_eq_some_iff.1 ((sid_up _).symm.trans q)
      exact sid_up_inj.1 e₂ ▸ e₁
    · rw [up_prepRuns, List.getElem?_map, Option.map_eq_some_iff] at e
      obtain ⟨b, e, rfl⟩ := e
      obtain ⟨k₁, k₂, k₃⟩ := h.fresh c b u e
      exact .inr ⟨(sid_up _).trans (by rw [k₁]; rfl), by simpa [upPrep, MoulinMajority.Run.up] using k₂, by simp only [upPrep, MoulinMajority.Run.up, k₃]; rfl⟩
  have fol := follows_fall (j := j) (I := upSid I) (T := upTable T) f₀ (by rw [ew, up_tables, h.table]; rfl) (fun a m => by
      rw [ew] at m
      obtain ⟨c, e⟩ := List.getElem?_of_mem m
      refine ⟨fun u => (kind c a e).elim (fun v => by rw [v.1] at u; cases u) (·.1), ?_⟩
      obtain ⟨b, mb, rfl⟩ := List.mem_map.1 m
      simp only [upPrep, MoulinMajority.Run.up, MoulinMajority.Private.up, h.named b mb]; rfl) fun a m u => by
    obtain ⟨c, e⟩ := List.getElem?_of_mem (ew ▸ m)
    exact (kind c a e).elim (fun v => absurd u v.2) (·.2.2)
  rw [st] at fol
  have rest := still_of_path (C := ∅) (MoulinMajority.Witness.Path.append g p₃.1 more)
  have len : z'.1.up.runs.length = M.1.up.runs.length := by simp [hw, h.len]
  obtain ⟨ys, z₂, q₂, fol₂, wt⟩ := follow_path rest len.le fol
  refine ⟨xs₀, z₀, ys, z₂, q₀, f₀, st, calm, o₀, q₂, fol₂, wt.trans (le_of_eq ?_), ?_⟩
  · have : ((x₃.map (MoulinMajority.Move.up (C := ∅))).map cost).sum = 0 := List.sum_eq_zero fun n m => by
      simp only [List.map_map, List.mem_map] at m
      obtain ⟨x, m, rfl⟩ := m
      rcases x with _ | _ | _ | _ | (_ | _ | _ | _) <;> first | rfl | exact absurd rfl (p₃.2 _ m _ _ _)
    simp only [List.map_append, List.sum_append, this, show (z₀.without j).opened = [] from o₀, weight, List.map_nil, List.sum_nil, zero_add]
  · have n := fol₂.2.1
    have l₂ : z₂.w.runs.length = M.1.up.runs.length := by simpa [heads, Stand.without, ew] using congrArg List.length n.heads
    rw [← hw]
    refine List.forall₂_of_length_eq_of_get (len.trans l₂.symm) fun c u u' => ?_
    have e : z'.1.up.runs[c]? = some (z'.1.up.runs.get ⟨c, u⟩) := List.getElem?_eq_getElem u
    have e' : z₂.w.runs[c]? = some (z₂.w.runs.get ⟨c, u'⟩) := List.getElem?_eq_getElem u'
    generalize z'.1.up.runs.get ⟨c, u⟩ = a at e
    generalize z₂.w.runs.get ⟨c, u'⟩ = b at e'
    by_cases q : a.party = j
    · have e₀ : M.1.up.runs[c]? = some M.1.up.runs[c] := List.getElem?_eq_getElem (len ▸ u)
      generalize M.1.up.runs[c] = a₀ at e₀
      obtain ⟨a', e₁, v⟩ := went_path rest e₀
      obtain rfl := Option.some.inj (e.symm.trans e₁)
      obtain ⟨b₀, eb, b₁, b₂, b₃⟩ : ∃ b₀, (z₀.without j).w.runs[c]? = some b₀ ∧ b₀.party = a₀.party ∧ b₀.transcript = a₀.transcript ∧ b₀.log = a₀.log :=
        ⟨_, (List.getElem?_map ..).trans (congrArg (Option.map _) (show z₀.w.runs[c]? = some a₀ from ew ▸ e₀)), rfl, rfl, rfl⟩
      have eb' : b = b₀ := Option.some.inj (e'.symm.trans (n.still c _ eb (b₁.trans (v.1.symm.trans q))))
      rw [eb', Alike, b₁, b₂, b₃]
      rcases kind c a₀ e₀ with k | k
      · rw [v.2.2.2 k.1] at q ⊢; exact ⟨rfl, rfl, rfl, fun u => absurd q u⟩
      · refine ⟨v.1.symm, k.1.trans (v.2.2.1 _ k.1).symm, ?_, fun u => absurd q u⟩
        obtain ⟨l, e⟩ := v.2.1
        rw [← e, List.reverse_append, List.getElem?_append_left (by simp; omega)]
    · obtain ⟨nm, e₁, -⟩ := n.runs c a e q
      obtain rfl := Option.some.inj (e'.symm.trans e₁)
      exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
theorem capped_after {z₀ z₂ : Stand three} {I T B y} (f₀ : z₀.falls = []) (calm : Calm z₀) (o₀ : z₀.opened = [])
    (h : Follows 2 I T (z₀.without 2).w B y z₂) (wt : weight z₂.opened ≤ 32) : z₂.Capped := by
  have c := capped_congr (z := z₀.without 2) (z' := { z₂ with opened := (z₀.without 2).opened })
    (by show z₂.falls.toFinset = (z₀.falls ++ [2]).toFinset; rw [h.1, f₀]; rfl) rfl h.2.1.heads (capped_three f₀ calm o₀ (by decide))
  exact ⟨c.1, ((List.filter_sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _).trans wt⟩
theorem each_up {t K M z I T} (h : MoulinMajority.Witness.Across.Cut (G := three.static ∅) g t K M z I T) (i) (hi : i ∈ t.parties) : ∃ a ∈ M.1.up.runs, a.party = i ∧
    a.transcript.task = t.up ∧ a.transcript.sid = some (upSid I) ∧ a.transcript.past.length = 2 ∧ a.wait.isSome := by
  obtain ⟨a, m, e₁, e₂, e₃, e₄, e₅⟩ := h.each i hi
  exact ⟨upPrep a, List.mem_map_of_mem m, e₁, congrArg (·.up) e₂, (sid_up _).trans (by rw [e₅]; rfl), by simpa [upPrep, MoulinMajority.Run.up, MoulinMajority.Transcript.up] using e₃,
    by simpa [upPrep, MoulinMajority.Run.up] using e₄⟩
theorem passed_up {t K M z I T W w'} (h : MoulinMajority.Witness.Across.Cut (G := three.static ∅) g t K M z I T) (n : Near (2 : Party three) (upSid I) (upTable T) W z.1.up w')
    (h0 : 0 ∈ t.parties := by decide) : (w'.committed.lookup (upSid I)).isSome := by
  obtain ⟨a, m, e₁, e₂, e₃⟩ := h.ended 0 h0
  exact n.done (upPrep a) (List.mem_map_of_mem m) (by rw [show (upPrep a).party = 0 from e₁]; decide) ((sid_up _).trans (by rw [e₂]; rfl))
    (by simpa [upPrep, MoulinMajority.Run.up] using e₃)
theorem kept_share {j : Party G} {B f s s'} (h : At j B f s s') {y} (m : y ∈ s.stored) (n : y.1 ≠ j) : y ∈ s'.stored :=
  List.mem_of_mem_filter (h.stored ▸ List.mem_filter.2 ⟨m, decide_eq_true n⟩)

theorem _root_.MoulinMajority.Adaptive.Witness.commits_across_fall : CommitsAcrossFall := ⟨three, three_fit, fun g s rng hb => by
  obtain ⟨T, δ, r, N, κ, wd, key, he, hl, hT, c, h0, hc⟩ := MoulinMajority.Witness.Keyed.key_made g s rng hb
  obtain ⟨xs, w, sM, hp, hlen, -, hst, hrep, -, hfrom, -, M, I, cut⟩ := key_cut he hl
  obtain ⟨xs₀, z₀, ys, z₂, p₀, f₀, st, calm, o₀, p₂, fol, wt, like⟩ := after_cut (g := g) cut (.nil _) rfl 2
  have ew : z₀.w = MoulinMajority.World.up (G := three) (C := ∅) M.1 := congrArg (·.1) st
  have home : key.up.committee = 0 := hl.home
  have none₀ : z₀.s.stored = [] := (congrArg (·.2.stored) st).trans (by simp only [upGame, cut.same]; rfl)
  obtain ⟨_, q₂⟩ := cut.second
  have tabs : M.1.tables = [(I, T)] := by
    have nd := (MoulinMajority.Witness.More.sane_reached (MoulinMajority.Witness.trio_ok 1) ⟨_, q₂.1⟩).tables
    have all : ∀ y ∈ M.1.tables.map (·.1), y = I := fun y m => by
      obtain ⟨a, ma, e⟩ := MoulinMajority.Witness.tables_runs q₂.1 y m
      obtain ⟨c, hc⟩ := List.getElem?_of_mem ma
      exact Option.some.inj (e.symm.trans (cut.fresh c a (Nat.zero_le _) hc).1)
    have tb := cut.table
    rcases hM : M.1.tables with _ | ⟨⟨I', T'⟩, _ | ⟨y, l⟩⟩ <;> rw [hM] at nd all tb
    · cases tb
    · obtain rfl := all I' (by simp)
      simpa using tb
    · exact absurd ((all I' (by simp)).trans (all y.1 (by simp)).symm) (by simp at nd; exact nd.1.1)
  have tabs' : z₀.w.tables = [(upSid I, upTable T)] := by rw [ew]; simp only [MoulinMajority.World.up, tabs]; rfl
  obtain ⟨n, f, k⟩ := fol.2
  obtain ⟨a₀, -, -, t₀, s₀, -⟩ := each_up cut 0 (by decide)
  have task : (upSid (G := three) (C := ∅) I).1 = .keygen 0 := by
    obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 s₀
    exact (congrArg (·.1) e).symm.trans t₀
  refine ⟨xs₀, ys, z₀, z₂, 2, key.up, c, _, upSid I, upTable T, p₀, f₀, by rw [ew]; simp only [MoulinMajority.World.up, cut.committed]; rfl,
    by rw [home]; simp only [Task.dealers, Task.parties, three_members, Fin.sort_univ]; decide, fun i _ => ?_, answer_fall (may_three f₀ 2), tabs', ?_, p₂, fol.1,
    by simpa [heads, Stand.without] using congrArg List.length n.heads, ?_, ⟨⟨rng, hT⟩, h0, fun i mi => ?_⟩, fun y m e => ?_,
    capped_after f₀ calm o₀ fol (wt.trans (Nat.zero_le _))⟩
  · rw [ew, home]; exact each_up cut i (by show i ∈ (MoulinMajority.Witness.trio 1).members 0; rw [MoulinMajority.Witness.trio_on_zero]; exact mem_univ _)
  · simp only [Stand.history, tabs', List.filter_cons, task, Task.parties, three_members]; simp
  · have wc : w.committed = [(I, 0)] := cut.passed
    have one : pass (upSid I) z₂.w.committed = [(upSid I, fun _ => upShares 0)] := n.committed.trans (by
      simp only [upGame, MoulinMajority.World.up, wc]
      show pass (upSid (G := three) (C := ∅) I) [(upSid (G := three) (C := ∅) I, fun _ => upShares 0)] = _
      exact if_pos (by simp))
    rw [pass, if_pos (passed_up cut n)] at one
    rw [one]; rfl
  · have ne : i ≠ 2 := by simpa using (mem_sdiff.1 mi).2
    obtain ⟨v, hv⟩ := hst i (mem_sdiff.2 ⟨by rw [MoulinMajority.Witness.trio_on_zero]; exact mem_univ _, notMem_empty _⟩)
    refine ⟨k.reports _ (List.mem_map_of_mem (f := fun y : _ × MoulinMajority.KeyInfo => (y.1, y.2.up)) (hrep i)) ne, kept_share k ?_ ne⟩
    rw [three_f]
    exact List.mem_map.2 ⟨_, hv, by rw [show v = _ from (hfrom _ hv).trans (hc i)]; rfl⟩
  · exact absurd (k.mine y m e) (by rw [none₀]; exact List.not_mem_nil)⟩
theorem _root_.MoulinMajority.Adaptive.Witness.signs_after_early_fall : SignsAfterEarlyFall := by
  obtain ⟨g, key, s, c, w, b, s₀, s₁, s₂, s₃, s₄, e, D₀, msg, share, x, k, σ, ys, hk, hs, h⟩ := phase_three
  obtain ⟨K, M, I, T, cut, same, sid⟩ := h.cut
  obtain ⟨⟨_, m₁⟩, -⟩ := h.first
  obtain ⟨⟨_, m₂⟩, -⟩ := h.second
  obtain ⟨_, m₃⟩ := h.third
  have one {x s s' y} (m : fixed g (MoulinMajority.State.answer MoulinMajority.realHooks x s) = .pure (y, s')) :=
    MoulinMajority.Witness.Path.single g (MoulinMajority.Witness.after_mem g w s b x y s' m)
  obtain ⟨xs₀, z₀, zs, z, p₀, f₀, st, calm, o₀, p₂, fol, wt, like⟩ := after_cut cut
    (MoulinMajority.Witness.Path.append g (one m₁) (MoulinMajority.Witness.Path.append g (one m₂) (MoulinMajority.Witness.Path.append g (one m₃) h.rest.1))) rfl 2
  have ew : z₀.w = MoulinMajority.World.up (G := three) (C := ∅) M.1 := congrArg (·.1) st
  have holds := holds_up hk (y := z₀) ((congrArg (·.2.stored) st).trans (by simp only [upGame, up_stored, same]))
  obtain ⟨n, f, at'⟩ := fol.2
  let d : Transcript three := (waveDg D₀ [0] msg).up
  have dt : d.task = .batch univ key.up (4 : ℕ) := congrArg (·.up) h.task
  have m : three.members key.up.committee = univ := (show key.up.committee = 0 from hk.home) ▸ three_members
  have tb : z₀.w.tables.lookup (upSid I) = some (upTable T) := by rw [ew, up_tables, cut.table]; rfl
  have keep : ∀ y ∈ s₀.stored, y ∈ s₄.stored := fun y u => MoulinMajority.Witness.recs_path g
    (MoulinMajority.Witness.Path.append g (one m₁) (MoulinMajority.Witness.Path.append g (one m₂) (MoulinMajority.Witness.Path.append g (one m₃) h.rest.1))) y u
  obtain ⟨no, hno⟩ := List.getElem?_of_mem (kept_share at' (y := (0, key.up, _))
    (List.mem_map_of_mem (f := fun y : _ × MoulinMajority.KeyInfo × Vals => (y.1, y.2.1.up, y.2.2)) (keep _ ((hk.stored 0 _).2 rfl))) (show (0 : Party three) ≠ 2 by decide))
  have few : weight z.opened ≤ 32 := wt.trans (by
    have : ((ys.map (MoulinMajority.Move.up (C := ∅))).map cost).sum = 0 := List.sum_eq_zero fun n m => by
      simp only [List.map_map, List.mem_map] at m
      obtain ⟨x, m, rfl⟩ := m
      obtain ⟨_, _, _, rfl⟩ := h.rest.2 x m
      rfl
    simp only [List.map_append, List.sum_append, this]; exact (by decide : 1 + (1 + (1 + 0)) ≤ 32))
  obtain ⟨a₀, -, -, t₀, i₀, -⟩ := each_up cut 0 (mem_univ _)
  have task : (upSid (G := three) (C := ∅) I).1 = .batch univ key.up (4 : ℕ) := by
    obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 i₀
    exact (congrArg (·.1) e).symm.trans t₀
  have f₁ : (Task.batch univ key.up (4 : ℕ) : Task three).f = 1 := three_f _
  refine ⟨three, g, xs₀, zs, z₀, z, 2, univ, key.up, s, c, 4, 0, no, msg, d, upSid I, upTable T, _, share, x, k, σ, three_fit, p₀, f₀, holds, hs,
    by simp only [Task.dealers, Task.parties, f₁, Fin.sort_univ]; decide, by simp only [Task.rounders, Task.parties, f₁, Fin.sort_univ]; decide,
    fun i _ => ew ▸ each_up cut i (mem_univ _), fun u => ?_, tb, answer_fall (may_three f₀ 2), ?_, p₂, fol.1,
    by simpa [heads, Stand.without] using congrArg List.length n.heads, (let ⟨_, e⟩ := Option.isSome_iff_exists.1 (passed_up cut n (mem_univ _)); List.mem_map_of_mem (MoulinMajority.Witness.lookup_mem e)), dt,
    (sid_up _).trans (congrArg (Option.map upSid) (?_ : _ = some I)), ⟨_, rfl, rfl⟩, fun i mi => ?_, fun i mi => ?_, ?_,
    h.accepted, h.others, h.less, ⟨_, hno, rfl⟩, capped_after f₀ calm o₀ fol few, fun y my => ?_⟩
  · obtain ⟨_, q⟩ := cut.first
    have sane := MoulinMajority.Witness.More.sane_reached (MoulinMajority.Witness.trio_ok 1) ⟨_, q.1⟩
    rw [ew] at u
    simp only [MoulinMajority.World.up, List.map_map, cut.committed, List.mem_map] at u
    obtain ⟨y, my, ey⟩ := u
    obtain ⟨a, ma, ea, -⟩ := (sane.passed.2 I).1 (List.mem_map.2 ⟨y, my, sid_up_inj.1 ey⟩)
    exact (cut.idle a ma).2 ea
  · exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨MoulinMajority.Witness.lookup_mem tb, by simp [task, Task.parties]⟩, rfl⟩
  · obtain ⟨t, _ | ⟨r, l⟩⟩ := D₀
    · cases sid
    · exact sid
  · obtain ⟨a, ma, e₁, e₂, e₃, e₄, y, my, e₅⟩ := h.sent i
    obtain ⟨u, hn⟩ := List.getElem?_of_mem ma
    refine ⟨upOnline a, List.mem_of_getElem? (at'.runs u _ ((List.getElem?_map ..).trans (by rw [hn]; rfl)) fun q => (mem_erase.1 mi).1 (e₁.symm.trans q)), e₁,
      congrArg (·.up) e₂, ?_, by simpa [upOnline, MoulinMajority.Run.up] using e₄, _, by
        simp only [upOnline, MoulinMajority.Run.up, List.head?_map, Option.mem_def.1 my]; rfl, e₅⟩
    show (a.transcript.past.map _).drop 5 = _
    rw [← List.map_drop, e₃]; rfl
  · obtain ⟨a, ma, κ, mκ, r⟩ := h.shown i
    have := peer_alike like d i
    rw [peer_up, Option.mem_def.1 ma] at this
    generalize hy : z.w.peerRun d i = y at this
    cases this with
    | some u =>
      have pa : a.party = i := by have := List.find?_some ma; simp only [decide_eq_true_eq] at this; exact this.1
      refine ⟨_, rfl, κ.up, ?_, r⟩
      rw [u.2.2.2 fun q => (mem_erase.1 mi).1 (pa.symm.trans q)]; simp only [upPrep, MoulinMajority.Run.up, Option.mem_def.1 mκ]; rfl
  · rw [h.response]
    funext i
    have e (n) : told z.w d n = MoulinMajority.Witness.More.dy w (waveDg D₀ [0] msg) n := (told_alike like d n).trans (told_up w _ n)
    rw [e, reply_up]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl rfl) rfl) rfl
  · obtain rfl := Option.some.inj (hno.symm.trans my)
    simp [Stand.fallen, fol.1]
end MoulinMajority.Adaptive.Witness.Early
