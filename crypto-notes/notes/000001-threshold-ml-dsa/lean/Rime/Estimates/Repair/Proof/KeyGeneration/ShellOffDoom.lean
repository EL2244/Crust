import Rime.Estimates.Repair.Proof.KeyGeneration.ShellInvFacts
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellPlainCert
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellText
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shell.Off
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen.Shell.Pl
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld : Party G} {r w : ℕ}
  {S F : Kept T} {t : Right T} {p : Description G}
theorem places_ext (e : Ext S F) : ∃ l, places F.1.2.past = places S.1.2.past ++ l ∧ ∀ m ∈ l, S.1.2.past.length ≤ m := by
  have n : S.1.2.past.length ≤ F.1.2.past.length := by
    by_contra k
    obtain ⟨q, a, -⟩ := e.past F.1.2.past.length _ (List.getElem?_eq_getElem (by omega))
    simp at a
  obtain ⟨d, k⟩ := Nat.exists_eq_add_of_le n
  unfold places
  rw [k, List.range_add, List.filter_append]
  refine ⟨_, congrArg (· ++ _) (List.filter_congr fun m a => ?_), fun m a => ?_⟩
  · obtain ⟨q, b, c, -⟩ := e.past m _ (List.getElem?_eq_getElem (List.mem_range.1 a))
    rw [b, List.getElem?_eq_getElem (List.mem_range.1 a), Option.map_some, Option.map_some, c]
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 (List.mem_filter.1 a).1; omega
theorem mine_ext (e : Ext S F) {m} (h : mineOf r S.1 = some m) : mineOf r F.1 = some m := by
  obtain ⟨l, k, -⟩ := places_ext e
  change (places _)[r]? = _ at h ⊢
  rw [k, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
theorem mine_back (e : Ext S F) {m} (h : mineOf r F.1 = some m) (n : m < S.1.2.past.length) : mineOf r S.1 = some m := by
  obtain ⟨l, k, b⟩ := places_ext e
  change (places _)[r]? = _ at h ⊢
  rw [k] at h
  by_cases c : r < (places S.1.2.past).length
  · rwa [List.getElem?_append_left c] at h
  · rw [List.getElem?_append_right (by omega)] at h
    have := b m (List.mem_of_getElem? h); omega
theorem mine_lt (hI : Inv g S) {m} (h : mineOf r S.1 = some m) : r ≠ G.W.qG := by
  have := (List.getElem?_eq_some_iff.1 (show (places S.1.2.past)[r]? = _ from h)).1
  have := places_count hI; have := hI.caps.2; omega
theorem dead_mine (hI : Inv g S) {m} {q : Past G} (h : mineOf r S.1 = some m) (a : S.1.2.past[m]? = some q) (n : q.steps.length < 4)
    (d : alive S.1 m = none) (hh : Honest G.W.h) : Dead g r S := fun F e i f => by
  obtain ⟨-, ms, gid, c⟩ := fine_cert f (mine_lt hI h)
  obtain rfl : m = ms G.W.h := Option.some.inj ((mine_ext e h).symm.trans c.1)
  obtain ⟨-, V, P, b, s⟩ := c.2 _ hh
  obtain ⟨-, p, hp, -⟩ := hI.past _ q a
  obtain ⟨q', a', -, e₁, s₂, e₂, E, e₃, z, e₄, x, w, u⟩ := i.sealed (e.params p hp) s
  obtain ⟨q'', a'', -, -, -, -, -, k⟩ := e.past _ q a
  obtain rfl : q'' = q' := Option.some.inj (a''.symm.trans a')
  have := u.last; rw [(k d).1] at this; omega
theorem off_gid (f : Fit T C' ld w) (hI : Inv g S) (hC : Corr g C' ld r S t) (hp : S.1.1.description = some p) {m} {q : Past G}
    (a : S.1.2.past[m]? = some q) (off : ¬ OnRun t.1 m) {e₁ s₂ e₂ E e₃ z e₄ d} (u : At₃ g S p q e₁ s₂ e₂ E e₃ z)
    (e : Ext S F) (i : Inv g F) (n : Fine r F) (k : r ≠ G.W.qG) {ms gid} (c : Cert r F.1 ms gid)
    (v : Viewed g F.2 (view₃ (plainly g) (v₂ g p e₁ e₂) e₃) 4 fun j => .four (e₄ j))
    (h : Has g F.2 (.group (at' g (.description p)) (view₄ (plainly g) (view₃ (plainly g) (v₂ g p e₁ e₂) e₃) e₄) d)) :
    at' g (.group (at' g (.description p)) (view₄ (plainly g) (view₃ (plainly g) (v₂ g p e₁ e₂) e₃) e₄) d) ≠ gid := fun y => by
  have tw := (fine_cert n k).1
  have hF := e.params p hp
  have hi := (hI.past m q a).1
  have same {j} (hj : Honest j) {m'} {q' : Past G} (a' : S.1.2.past[m']? = some q') (o : q'.one = e₁ j) : m' = ms j := by
    obtain ⟨s, V, P, b, x⟩ := c.2 j hj
    obtain ⟨q₁, a₁, -, e₁', s₂', e₂', E', e₃', z', e₄', x', w', u'⟩ := i.sealed hF x
    obtain rfl : q₁.i = j := by simpa [a₁] using s
    have k := u'.group.1.same n.1 h (congrArg some (u'.gid'.symm.trans y.symm))
    simp only [Point.group.injEq, true_and] at k
    have k4 := u'.viewed.same n.1 v (u'.view.symm.trans k.1)
    have k3 := u'.three.viewed.same n.1 (u.viewed.mono e.log) k4.1
    have k2 := u'.three.two.viewed.same n.1 (u.two.viewed.mono e.log) k3.1
    have k1 := u'.three.two.one.viewed.same n.1 (u.two.one.viewed.mono e.log) k2.1
    obtain ⟨q₂, a₂, -, -, -, o₂, -⟩ := e.past m' q' a'
    refine once tw a₂ a₁ ?_
    rw [o₂, o, ← u'.three.two.one.test.1.1, show e₁' q₁.i = e₁ q₁.i by simpa using congrFun k1.2.2 q₁.i]
  have hm := same hi a u.two.one.test.1.1.symm
  cases hr : t.1.run with
  | some R =>
    obtain ⟨_, _, _, s⟩ := hC.run R hr
    exact off ⟨R, hr, q.i, hi, (s.later F ms gid e i n k c _ hi).symm.trans hm.symm⟩
  | none =>
    have heard := fun j (hj : Honest j) => u.two.heard hI hp e.log n.1 a hj
    obtain ⟨m', q', a', s', _, u', -⟩ := heard _ f.honest
    have o := u'.test.1.1
    rw [s'] at o
    obtain rfl := same f.honest a' o.symm
    have b := mine_back e c.1 (List.getElem?_eq_some_iff.1 a').1
    obtain ⟨j, hj, x, -⟩ := ((hC.plain hr).2 _ (hC.mine.1.trans b)).2 _ e₁ _ (by simpa [nth, steps, a'] using u'.nth)
    obtain ⟨m'', q'', a'', s'', _, u'', -⟩ := heard j hj
    refine x (hC.firsts ▸ List.mem_map.2 ⟨q'', List.mem_of_getElem? a'', ?_⟩)
    rw [← s'', u''.test.1.1]
end Rime.Estimates.Repair.Still.Keygen.Shell.Off
