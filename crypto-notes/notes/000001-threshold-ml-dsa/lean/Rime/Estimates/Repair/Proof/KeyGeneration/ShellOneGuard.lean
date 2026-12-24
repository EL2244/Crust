import Rime.Estimates.Repair.Proof.KeyGeneration.ShellInvFacts
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellOneBase
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellPlainCert
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellRunGo
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shell.One
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen.Shell.Pl
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld : Party G} {r w : ℕ}
  {S S' F : Kept T} {t : Right T} {m : ℕ} {i : Party G} {q : Past G} {a : Option (Repair.Run G)}
theorem mine_ext (e : Ext S F) (h : mineOf r S.1 = some m) : mineOf r F.1 = some m := by
  have le : S.1.2.past.length ≤ F.1.2.past.length := by
    by_contra n
    obtain ⟨q', k, -⟩ := e.past F.1.2.past.length _ (List.getElem?_eq_getElem (by omega))
    simp at k
  have : places S.1.2.past <+: places F.1.2.past := by
    obtain ⟨d, x⟩ := Nat.exists_eq_add_of_le le
    unfold places; rw [x, List.range_add, List.filter_append]
    refine ⟨_, congrArg (· ++ _) (List.filter_congr fun n k => ?_)⟩
    obtain ⟨q', k', y, -⟩ := e.past n _ (List.getElem?_eq_getElem (List.mem_range.1 k))
    rw [k', List.getElem?_eq_getElem (List.mem_range.1 k)]; simp [y]
  obtain ⟨l, x⟩ := this
  have h' : (places S.1.2.past)[r]? = some m := h
  show (places F.1.2.past)[r]? = some m
  rw [← x, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h').1, h']
theorem mine_lt (hI : Inv g S) (h : mineOf r S.1 = some m) : r ≠ G.W.qG := by
  have := (List.getElem?_eq_some_iff.1 (show (places S.1.2.past)[r]? = _ from h)).1
  have := places_count hI; have := hI.caps.2; omega
theorem mine_party (h : mineOf r S.1 = some m) (k : S.1.2.past[m]? = some q) : q.i = G.W.h := by
  have := (List.mem_filter.1 (List.mem_of_getElem? (show (places S.1.2.past)[r]? = _ from h))).2
  simpa [k] using this
structure Good (g : (z : Ora T ⊕ Cell G) → Below T z) (r : ℕ) (S F : Kept T) (ms : Party G → ℕ) (gid : Dig) (D : Data G) : Prop where
  (ext : Ext S F) (inv : Inv g F) (fine : Fine r F) (lt : r ≠ G.W.qG) (cert : Cert r F.1 ms gid) (whole : Whole F.1 ms D)
theorem good (f : Fit T C' ld w) (n : ¬ Dead g r S) (k : r ≠ G.W.qG) : ∃ F ms gid D, Good g r S F ms gid D := by
  obtain ⟨F, a, b, c⟩ := Pl.live n; obtain ⟨-, ms, gid, d⟩ := fine_cert c k; obtain ⟨D, -, x⟩ := whole_of f b c.1 d
  exact ⟨F, ms, gid, D, a, b, c, k, d, x⟩
variable {ms : Party G → ℕ} {gid : Dig} {D : Data G}
theorem whole_at (e : Ext S F) (h : Whole F.1 ms D) {j} (hj : Honest j) (k : S.1.2.past[ms j]? = some q) :
    (alive S.1 (ms j) = none → q.steps.length = 4) ∧ (∀ x ∈ q.steps[0]?, x.2.1 = .one D.e₁) ∧
    ∀ x ∈ q.steps[1]?, ∃ σ rs V y z, x = (.two σ rs V D.e₁ y, z) := by
  obtain ⟨q', a, -, -, s₂, e₂, k₁, ps, tr, pc, k', got, b, x, -, st⟩ := h j hj
  obtain ⟨q'', a', -, -, -, -, -, z⟩ := e.past _ q k
  cases a.symm.trans a'
  refine ⟨fun n => by rw [← (z n).1, st]; rfl, fun y hy => ?_, fun y hy => ?_⟩
  · have := e.nth k a hy; rw [st] at this; cases this; rfl
  · have := e.nth k a hy; rw [st] at this; cases this; exact ⟨_, _, _, _, _, rfl⟩
theorem whole_is (e : Ext S F) (o : ¬ Twice F.1) (h : Whole F.1 ms D) {j n} (hj : Honest j) (k : S.1.2.past[n]? = some q)
    (x : q.one = D.e₁ j) : ms j = n := by
  obtain ⟨q', a, -, b, -⟩ := h j hj
  obtain ⟨q'', a', -, -, -, c, -⟩ := e.past _ q k
  exact once o a a' (by rw [b, c, x])
theorem needed (hI : Inv g S) (hC : Corr g C' ld r S t) (k : S.1.2.past[m]? = some q) (hi : q.i = i) (h : Honest i)
    (c : (t.1.run.filter fun R => R.ms i = m).isSome ∨ t.1.mine = some m) :
    r ≠ G.W.qG ∧ Later g r S fun _ ms _ => ms i = m := by
  rcases c with c | c
  · obtain ⟨R, x⟩ := Option.isSome_iff_exists.1 c
    obtain ⟨x, y⟩ := Option.filter_eq_some_iff.1 x
    obtain ⟨_, _, -, s⟩ := hC.run R x
    exact ⟨run_lt hI hC x, fun F ms gid a b c d e => (s.later F ms gid a b c d e i h).trans (by simpa using y)⟩
  · have x := hC.mine.1.symm.trans c
    refine ⟨mine_lt hI x, fun F ms gid a _ _ _ e => ?_⟩
    rw [← hi, mine_party x k]; exact Option.some.inj (e.1.symm.trans (mine_ext a x))
theorem early (f : Fit T C' ld w) (hI : Inv g S) (hC : Corr g C' ld r S t) (e : Ext S S') (G' : Good g r S' F ms gid D)
    (k : S.1.2.past[m]? = some q) (s : q.steps = []) (o : q.one = D.e₁ G.W.h) {p} (hp : S.1.1.description = some p) {j q'} (hj : Honest j)
    (k' : S.1.2.past[ms j]? = some q') :
    (q'.steps = [] ∧ alive S.1 (ms j) = some (.one q'.sigma q'.rs q'.one)) ∨
    (q'.steps.length = 1 ∧ ∃ s₂, At₁ g S p q' D.e₁ s₂ ∧ alive S.1 (ms j) = some (inst₂ g p q' D.e₁ s₂)) := by
  have e' := ext_trans e G'.ext
  obtain ⟨x, y, z⟩ := whole_at e' G'.whole hj k'
  have short : q'.steps.length ≤ 1 := by
    by_contra n
    obtain ⟨σ, rs, V, u, v, d⟩ := z _ (List.getElem?_eq_getElem (by omega))
    obtain ⟨m', q₂, a, -, b, c⟩ := lasting' f hI e' G'.fine.1 k' ((List.getElem?_eq_getElem (by omega)).trans (congrArg some d))
    cases once hC.once a k (by rw [c, o]); cases a.symm.trans k; exact b s
  cases al : alive S.1 (ms j) with
  | none => have := x al; omega
  | some a =>
    rcases (hI.chain hp k').alive al with ⟨b, rfl⟩ | ⟨b, e₁, s₂, c, rfl⟩ | ⟨b, -⟩ | ⟨b, -⟩
    · exact .inl ⟨b, rfl⟩
    · cases y _ c.nth; exact .inr ⟨b, s₂, c, rfl⟩
    all_goals omega
theorem star_move {R : Run G} {u u' : Up T} {b b' : Box' T} {pid V x y d} (h : Star g C' ld r S R u b pid V)
    (e : Ext S S') (v : Moved S S' m i q a [(y, .one R.e₁, .two x, d)]) (s : q.steps = []) (qi : q.i = i) (mi : R.ms i = m)
    (al : a.isSome) (hu : u'.mine = u.mine) (c : b' = { b with kem := update b.kem m (some V) }) (lg : S'.1.1.log = S.1.1.log) :
    Star g C' ld r S' { R with two := update R.two i (some x.1) } u' b' pid V := by
  subst c
  have ne {j} (hj : Honest j) (n : j ≠ i) : R.ms j ≠ m := fun k => by
    have := h.seat j hj; rw [k, v.old] at this; exact n ((congrArg Prod.fst (Option.some.inj this)).symm.trans qi)
  have nt (j) (k) : nth S'.1 (R.ms j) (k + 1) = nth S.1 (R.ms j) (k + 1) := by
    by_cases n : R.ms j = m
    · rw [n, v.nth']; simp [nth, steps, v.old, s]
    · exact v.nth n _
  have rs : rsOf S'.1 = rsOf S.1 := funext v.rs
  have sg : sigmaOf S'.1 = sigmaOf S.1 := funext v.sigma
  refine ⟨h.star, hu ▸ h.mine, later_mono h.later e, fun j a => ?_, h.view, by rw [rs]; exact h.toss, fun j a => ?_,
    fun j y' e' x' d' a n => ?_, fun j a n => ?_, h.seen, by rw [rs, sg]; exact h.made,
    fun a y x z ps tr d ha n => h.two a y x z ps tr d ha (nt a 0 ▸ n), h.two',
    h.self, h.taken, fun a y x z u d ha n => h.three a y x z u d ha (nt a 1 ▸ n), fun n => h.three' (nt ld 1 ▸ n),
    fun a y x V P z gid ha n => by
      have := h.four a y x V P z gid ha (nt a 2 ▸ n); unfold Shared seedOf at this ⊢; rw [rs]; exact this,
    fun a ha n => h.four' a ha (nt a 2 ▸ n), h.kept, h.seeds,
    fun a gid V P x s => (nt a 2).symm ▸ h.sealed a gid V P x s, by simp only [nt _ 0, nt _ 1, nt _ 2]; exact h.first,
    h.closed, h.img, by rw [lg]; exact h.named, later_mono h.began e,
    by by_cases k : G.W.h = i; exacts [by simp [k], by simpa [update_of_ne k] using h.tossed]⟩
  · have := congrArg (·[R.ms j]?) (v.map (fun q => (q.i, q.one)) fun _ _ => rfl)
    simp only [List.getElem?_map] at this; exact this ▸ h.seat j a
  · by_cases n : j = i
    · subst n; exact .inl (by rw [show R.ms j = m from mi, v.alive]; exact al)
    · rw [show alive S'.1 (R.ms j) = _ from v.alive' (ne a n)]; exact h.alive j a
  · by_cases k : j = i
    · subst k; rw [show R.ms j = m from mi, v.nth', s] at n; cases n; simp [mi]
    · rw [show nth S'.1 (R.ms j) 0 = _ from v.nth (ne a k) 0] at n
      simpa [update_of_ne k, update_of_ne (ne a k)] using h.one j y' e' x' d' a n
  · by_cases k : j = i
    · subst k; rw [show R.ms j = m from mi, v.nth', s] at n; cases n
    · rw [show nth S'.1 (R.ms j) 0 = _ from v.nth (ne a k) 0] at n
      simpa [update_of_ne k] using h.one' j a n
end Rime.Estimates.Repair.Still.Keygen.Shell.One
