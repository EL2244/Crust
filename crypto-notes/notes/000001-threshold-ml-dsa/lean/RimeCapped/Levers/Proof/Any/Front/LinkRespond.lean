import RimeCapped.Levers.Proof.Any.Front.LinkTake
/-! # Any T of N: Respond, in the middle game and behind the front -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open RimeCapped.Any (Masked)
variable {G : Sharing} {D : Draws G} {key : Key G} {ν : Names G} {t : St G} {f : Front.State D} {c : Core.State G} {h : ℕ} {u : Rec G}
  {S : Signers G} {j : Fin G.ρ.K} {r : Ready G.ρ × Bytes}

namespace Respond
/-- The view that a set flag stands on. -/
theorem aimed_of (s : t.Fine) (mu : u ∈ t.sessions) (p : u.passed = 5) (hS : u.S = some S) (hr : u.ready j = some r) :
    ∃ X J k x, t.aims u.last = some X ∧ X.S = S ∧ t.joined u.vw = some J ∧ J.S = S ∧ u.kept j = some k ∧ X.hit j = some x ∧
      r = (⟨k.I, k.y, x.1, x.2.2⟩, x.2.1) ∧ ∀ l ∈ S.honest, ∃ v ∈ t.sessions, v.i = l ∧ 4 ≤ v.passed ∧ v.last = u.last := by
  obtain ⟨X, hX, ht⟩ := s.2.ready u mu p
  have e := ht j r hr
  obtain ⟨⟨w, mw, pw, lw, sw, jw, -⟩, all⟩ := s.2.aims _ X hX
  have vw : w.vw = u.vw := (s.1.last w mw u mu pw (by omega) lw).1
  have xs : X.S = S := Option.some.inj (sw.symm.trans ((s.1.view w mw u mu (by omega) (by omega) vw).1.trans hS))
  obtain ⟨J, hJ⟩ := Option.isSome_iff_exists.1 (vw ▸ jw)
  obtain ⟨⟨v, mv, pv, vv, sv, -⟩, -⟩ := s.2.joined _ J hJ
  have js : J.S = S := Option.some.inj (sv.symm.trans ((s.1.view v mv u mu pv (by omega) vv).1.trans hS))
  simp only [Rec.target, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at e
  obtain ⟨_, -, k, hk, x, hx, rfl⟩ := e
  exact ⟨X, J, k, x, hX, xs, hJ, js, hk, hx, rfl, xs ▸ all⟩
theorem not_done (s : t.Fine) (mu : u ∈ t.sessions) (p : u.passed = 5) (q : (t.books u.i).MayAnswer (u.first + j % G.ρ.ns)) :
    u.i ∉ t.done (u.last, j) := fun d => by
  obtain ⟨v, mv, iv, pv, lv, -, sl⟩ := s.2.done _ _ _ d
  cases s.2.one_last s.1 mv mu (by omega) (by omega) lv iv
  exact sl q.2
theorem done_sub (s : t.Fine) (mu : u ∈ t.sessions) (p : u.passed = 5) (hS : u.S = some S) (nd : u.i ∉ t.done (u.last, j)) :
    t.done (u.last, j) ⊆ S.honest.erase u.i := fun l hl => by
  obtain ⟨v, mv, rfl, pv, lv, -⟩ := s.2.done _ _ _ hl
  have vw := (s.1.last v mv u mu (by omega) (by omega) lv).1
  exact mem_erase.2 ⟨fun e => nd (e ▸ hl),
    (s.2.well v mv).mem (by omega) ((s.1.view v mv u mu (by omega) (by omega) vw).1.trans hS)⟩
section Team
variable (L : Tied key ν t f c) (s : t.Fine) (mu : u ∈ t.sessions) (p : u.passed = 5) {num : Party G → ℕ}
  (hn : ∀ v ∈ t.sessions, 2 ≤ v.passed → v.vw = u.vw → num v.i = ν.st v.run + j)
include L s mu p hn
/-- The attempt of a member of the team. -/
theorem member {v : Rec G} (mv : v ∈ t.sessions) (pv : 4 ≤ v.passed) (lv : v.last = u.last) :
    ∃ g, Staged t v j g ∧ c.log.attempts (v.i, num v.i) = some (attempt t ν v j g) := by
  rw [hn v mv (by omega) (s.1.last v mv u mu pv (by omega) lv).1]
  exact L.attempts v mv (by omega) j
theorem others_iff (all : ∀ l ∈ S.honest, ∃ v ∈ t.sessions, v.i = l ∧ 4 ≤ v.passed ∧ v.last = u.last) :
    c.log.Others S num u.i (·.stage = .answered) ↔ S.honest.erase u.i ⊆ t.done (u.last, j) := by
  refine forall₂_congr fun l hl => ?_
  obtain ⟨v, mv, rfl, pv, lv⟩ := all l (mem_of_mem_erase hl)
  obtain ⟨g, g1, g2⟩ := member L s mu p hn mv pv lv
  simp only [g2, Option.mem_def, Option.some.injEq, exists_eq_left', attempt]
  constructor
  · rintro rfl
    rcases (by have := (s.2.well v mv).passed; omega : v.passed = 4 ∨ v.passed = 5) with e | e
    · have := g1.2.2.1 e; split_ifs at this
    · have := g1.2.2.2 e
      rw [lv] at this
      split_ifs at this with a b
      · exact b
      · simp at this
  · intro d
    obtain ⟨w, mw, iw, pw, lw, rw', -⟩ := s.2.done _ _ _ d
    cases s.2.one_last s.1 mw mv (by omega) pv (lw.trans lv.symm) iw
    have := g1.2.2.2 pw
    rwa [if_pos rw', lv, if_pos d] at this
theorem sum_eq {X x k} (hS : u.S = some S) (hX : t.aims u.last = some X) (xs : X.S = S) (hx : X.hit j = some x) (hk : u.kept j = some k)
    (nd : u.i ∉ t.done (u.last, j)) (d : S.honest.erase u.i ⊆ t.done (u.last, j)) :
    ∑ l ∈ S.honest, (((c.log.attempts (l, num l)).map (·.val.1)).getD 0 + scale x.2.2 (key.answering l S)) =
      t.owed (u.last, j) + (k.y.1 + scale x.2.2 (key.answering u.i S)) := by
  have Y : ∀ v ∈ t.sessions, v.passed = 5 → v.last = u.last → ((c.log.attempts (v.i, num v.i)).map (·.val.1)).getD 0 = (v.y j).1 :=
    fun v mv pv lv => by obtain ⟨g, -, g2⟩ := member L s mu p hn mv (by omega) lv; rw [g2]; rfl
  rw [L.owed _ X hX j x hx (fun l => ((c.log.attempts (l, num l)).map (·.val.1)).getD 0) Y, xs, ← Subset.antisymm d (done_sub s mu p hS nd),
    ← add_sum_erase _ _ ((s.2.well u mu).mem (by omega) hS), Y u mu p rfl, ((s.2.well u mu).kept (by omega) j k hk).2, add_comm]
end Team
theorem tied (L : Tied key ν t f c) (s : t.Fine) (hu : t.sessions[h]? = some u) (st : u.stage = 5) (p : u.passed = 5) {X x k}
    (hr : u.ready j = some (⟨k.I, k.y, x.1, x.2.2⟩, x.2.1)) (hX : t.aims u.last = some X) (hx : X.hit j = some x) (hk : u.kept j = some k)
    (nd : u.i ∉ t.done (u.last, j)) (out : Masked) :
    Tied key ν (answered t u j ⟨k.I, k.y, x.1, x.2.2⟩ (k.y.1 + scale x.2.2 (key.answering u.i X.S)) out)
      { f with
        given := update f.given (u.last, j) (f.given (u.last, j) + out)
        sessions := f.sessions.set h { shadow t ν u with stage := (shadow t ν u).passed } }
      { c with
        books := update c.books u.i ((c.books u.i).answered (u.first + j % G.ρ.ns) k.I x.2.2)
        log := c.log.put (ν.of u j) (attempt t ν u j .answered) } := by
  have mu := List.mem_of_getElem? hu
  set t' := answered t u j ⟨k.I, k.y, x.1, x.2.2⟩ (k.y.1 + scale x.2.2 (key.answering u.i X.S)) out with ht'
  have e : t'.sessions = t.sessions.set h u := by
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hu
    exact (List.set_getElem_self hl).symm
  have bk (i) : (t'.books i).att = (t.books i).att ∧ (t'.books i).next = (t.books i).next := by
    by_cases q : i = u.i
    · subst q; simp [ht', answered, Books.answered]
    · simp [ht', answered, q]
  have dn (z) (q : z ≠ (u.last, j)) : t'.done z = t.done z := update_of_ne q _ _
  have dn' : t'.done (u.last, j) = insert u.i (t.done (u.last, j)) := update_self ..
  refine L.set s.2.shape hu e (.refl u) rfl rfl (fun _ _ => rfl) rfl (fun q => ⟨.inl ⟨q, rfl⟩, (bk _).1 ▸ L.room u mu q⟩) .inl
    (fun i => (bk i).1.ge) (fun v mv q pv j' => ?_) (fun m q => update_of_ne (q (by omega) j) _ _) rfl (fun _ j' => ?_) (L.early u mu) L.key₁
    L.key₂ L.gid (by rw [L.books]; rfl) (by rw [L.given]; rfl) (fun i => by rw [(bk i).1, (bk i).2]; exact L.next i) L.aimed L.flagged ?_ ?_
    (L.listed.put s.2.shape hu e (fun _ => id) (L.listed u mu)) (L.tags.put s.2.shape hu e (.refl u) id rfl)
  · by_cases z : (v.last, j') = (u.last, j)
    · rw [z, dn', mem_insert]
      refine or_iff_right fun ei => q ?_
      rw [s.2.one_last s.1 mv mu (by omega) (by omega) (congrArg Prod.fst z) ei]
    · rw [dn _ z]
  · by_cases z : j' = j
    · subst z
      refine ⟨.answered, ⟨fun q => by omega, fun q => by omega, fun q => by omega, fun _ => ?_⟩, update_self ..⟩
      rw [hr, dn']; simp
    · obtain ⟨g, g1, g2⟩ := L.attempts u mu (by omega) j'
      refine ⟨g, ⟨g1.1, g1.2.1, g1.2.2.1, ?_⟩, (update_of_ne ((ν.of_inj u).ne z) _ _).trans g2⟩
      rw [dn _ fun q => z (congrArg Prod.snd q)]
      exact g1.2.2.2
  · refine congrArg (f.sessions.set h) ?_
    simp only [shadow, st, p]; rfl
  · intro vw X' hX' j' x' hx' Y hY
    have old := L.owed vw X' hX' j' x' hx' Y hY
    by_cases z : (vw, j') = (u.last, j)
    · cases z
      cases hX.symm.trans hX'
      cases hx.symm.trans hx'
      rw [dn', sum_insert nd, ← old, hY u mu p rfl, ← ((s.2.well u mu).kept (by omega) j k hk).2, add_comm]
      exact update_self ..
    · rw [dn _ z, ← old]; exact update_of_ne z _ _
end Respond

theorem respond_sim (_hn : 1 ≤ G.ρ.ns) (_hK : G.ρ.ns ≤ G.ρ.K) (a : Rho × Mat) (L : Tied key ν t f c) (s : t.Fine) (T : Table D) (h : ℕ)
    (j : Fin G.ρ.K) : Sim a.2 key (answer D a key (.respond h j) (t, T)) (Front.answer D a (.respond h j)) (world T f c) (Moved key) := by
  refine take_sim L s.2 T h 5 _ _ fun u g hu st p _ F Φ hF => ?_
  have mu := List.mem_of_getElem? hu
  have no : F (none, T) ≤ Φ none (world T f c) := hF _ _ _ (.inl ⟨rfl, rfl, rfl⟩)
  obtain ⟨S, -, hS, -⟩ := (s.2.well u mu).listed (by omega)
  simp only [respond, hS, Option.elim_some, after_obind, after_test, show (shadow t ν u).flags j = (u.ready j).isSome from rfl]
  rcases hr : u.ready j with _ | r
  · simpa using no
  obtain ⟨X, J, k, x, hX, rfl, hJ, js, hk, hx, rfl, all⟩ := Respond.aimed_of s mu p hS hr
  obtain ⟨num, aim, val, a1, a2, -, a4⟩ := L.teams _ J hJ j
  obtain ⟨rfl, rfl⟩ := a4 u mu (by omega) rfl X hX x hx k hk
  obtain ⟨g', g1, g2⟩ := L.attempts u mu (by omega) j
  rw [if_pos (by rfl)]
  erw [after_core]
  have mem (g) : c.log.member (ν.of u j) g = if g' = g then some (attempt t ν u j g', ⟨J.S, num, J.x j, J.os, J.keys j, some (k.I, x.1), x.2.2⟩,
      (k.I, x.1), ⟨u.es j, k.I, k.y.2 - (u.y j).2⟩) else none := by
    by_cases q : g' = g <;> simp [Core.Record.member, g2, attempt, Option.filter, q, hJ, a1, hk]
  show _ ≤ mean (lawWith _ (Core.answer D.laws a.2 key (.respond (ν.of u j)) c) _) _
  simp only [Core.answer, mem, mean_lawWith_pure]
  by_cases q : (t.books u.i).MayAnswer (u.first + j % G.ρ.ns)
  swap
  · have q' : ¬ (c.books (ν.of u j).1).MayAnswer (attempt t ν u j g').slot := by rw [L.books]; exact q
    simp only [Option.filter_some, q, decide_false, Bool.false_eq_true, if_false, Option.elim_none, mean_pure']
    split_ifs
    · simp only [Option.filter_some, q', decide_false, Bool.false_eq_true, if_false, Option.elim_none]; exact no
    · exact no
  have nd := Respond.not_done s mu p q
  have gf := g1.2.2.2 p
  rw [hr, if_pos (by rfl), if_neg nd] at gf
  subst gf
  have q' : (c.books u.i).MayAnswer (attempt t ν u j .flagged).slot := by rw [L.books]; exact q
  have fin (out) := hF (some (out, _), T) (some (out, shadow t ν u)) (world T _ _)
    (.inr ⟨out, _, rfl, .inr ⟨_, ν, { f with given := update f.given (u.last, j) (f.given (u.last, j) + out) }, _, rfl, rfl,
      Respond.tied L s hu st p hr hX hx hk nd out⟩⟩)
  simp only [Option.filter_some, q, q', decide_true, if_true, Option.elim_some, js, show (ν.of u j).1 = u.i from rfl,
    Respond.others_iff L s mu p a2 all]
  split_ifs with d
  · simp only [Option.elim_some, mean_bind', after_oget, after_opure, after_omodify, mean_pure', Respond.sum_eq L s mu p a2 hS hX rfl hx hk nd d]
    rw [← L.given]
    exact fin _
  · simp only [Option.elim_some, Option.elim_none, after_oget, after_opure, after_omodify, after_fresh, mean_bind', mean_pure']
    exact mean_mono _ fun out _ => fin out
end RimeCapped.Levers.Any.Middle
