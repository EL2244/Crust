import RobustTables.Proof.Sound.Orders

/-! # Progress: what the small parts of the coordinator do -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinCores (Chal bits Valid)
namespace Firm
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {Z : X.Cheats} {u u' u'' : Both' Z} {α : Type}

/-! ## Parts of the coordinator -/
theorem runs_raise {e : Event p} {r} (h : Runs C C' Q key g Z (raise e).run u r u') :
    u' = u ∧ ((r = .error e ∧ e.all.Nonempty) ∨ r = .ok () ∧ e.all = ∅) := by
  unfold raise at h
  rcases path_run_ite.1 h with ⟨c, h⟩ | ⟨c, h⟩
  · exact ⟨h.2, .inl ⟨h.1, c⟩⟩
  · exact ⟨h.2, .inr ⟨h.1, not_nonempty_iff_eq_empty.1 c⟩⟩
theorem runs_orders {x : X.Order} {r} : Runs C C' Q key g Z (orders x).run u r u' ↔ ∃ a, Runs C C' Q key g Z (order x) u a u' ∧ r = .ok a := path_run_lift
theorem runs_does {x : X.Office α} {r} : Runs C C' Q key g Z (does x).run u r u' ↔ ∃ a, Runs C C' Q key g Z x u a u' ∧ r = .ok a := path_run_lift
/-- A round in which all honest parties answer. -/
theorem runs_roundWork {S : Finset p.Party} {r : X.Round} {x} (h : Runs C C' Q key g Z (round S r).run u x u') :
    ∃ a, Runs C C' Q key g Z (order (.round S r)) u a u' ∧ ((∀ j ∈ S \ C, a j ≠ none) →
      (∃ e, x = .error e ∧ e.On C S) ∨ ∃ m, x = .ok m ∧ ∀ j ∈ S, a j = some (m j)) := by
  obtain ⟨a, w, h1, h2⟩ := path_run_lift_bind.1 h
  rcases path_run_bind.1 h2 with ⟨e, h3, rfl⟩ | ⟨_, w', h3, h4⟩
  · obtain ⟨rfl, ⟨e', n⟩ | ⟨e', -⟩⟩ := runs_raise h3
    · cases e'
      refine ⟨a, h1, fun ok => .inl ⟨_, rfl, n, fun j hj => ?_⟩⟩
      simp only [Event.all, empty_union, mem_filter] at hj
      exact mem_inter.2 ⟨hj.1, by_contra fun c => ok j (mem_sdiff.2 ⟨hj.1, c⟩) hj.2⟩
    · cases e'
  · obtain ⟨rfl, ⟨e', -⟩ | ⟨-, n⟩⟩ := runs_raise h3
    · cases e'
    · obtain ⟨rfl, rfl⟩ := h4
      refine ⟨a, h1, fun _ => .inr ⟨_, rfl, fun j hj => ?_⟩⟩
      simp only [Event.all, empty_union, filter_eq_empty_iff] at n
      obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 (n hj)
      rw [e]; rfl
/-- Accounts on true statements of the honest parties. -/
theorem runs_verdicts {S : Finset p.Party} {c : p.Party → X.Fore ⊕ X.Aft} {e} (h : Runs C C' Q key g Z (verdicts S c) u e u')
    (ok : ∀ j ∈ S \ C, True' C' key g u.2 j (c j) ∧ Sent' u.2 j (c j)) : Quiet g Z u u' ∧ (∃ r, Good C C' key g Z (.inl (.inr (.account S c))) u r) ∧
      e.all ⊆ S ∩ C ∧ ∀ j ∈ S \ e.all, True' C' key g u.2 j (c j) := by
  obtain ⟨r, h1, rfl⟩ := path_map.1 h
  obtain ⟨q, good, f⟩ := runs_account h1
  refine ⟨q, ⟨r, good⟩, fun j hj => ?_, fun j hj => ?_⟩
  · simp only [Event.all, mem_union, mem_filter] at hj
    have clear (m : j ∈ S) (c : j ∉ C) : r j = some True := (f j m).1 c (ok j (mem_sdiff.2 ⟨m, c⟩)).1 (ok j (mem_sdiff.2 ⟨m, c⟩)).2
    rcases hj with ⟨hj, t, ht, n⟩ | ⟨hj, n⟩
    · exact mem_inter.2 ⟨hj, by_contra fun c => n (by rw [clear hj c] at ht; cases ht; trivial)⟩
    · exact mem_inter.2 ⟨hj, by_contra fun c => by rw [clear hj c] at n; cases n⟩
  · simp only [Event.all, mem_sdiff, mem_union, mem_filter, not_or, not_and] at hj
    obtain ⟨hj, a, b⟩ := hj
    obtain ⟨t, e⟩ := Option.ne_none_iff_exists'.1 (b hj)
    exact (f j hj).2 t e (by_contra fun n => a hj ⟨t, e, n⟩)
theorem runs_accounts {S : Finset p.Party} {c : p.Party → X.Fore ⊕ X.Aft} {x} (h : Runs C C' Q key g Z (accounts S c).run u x u')
    (ok : ∀ j ∈ S \ C, True' C' key g u.2 j (c j) ∧ Sent' u.2 j (c j)) : Quiet g Z u u' ∧ (∃ r, Good C C' key g Z (.inl (.inr (.account S c))) u r) ∧
      ((∃ e, x = .error e ∧ e.On C S) ∨ x = .ok () ∧ ∀ j ∈ S, True' C' key g u.2 j (c j)) := by
  obtain ⟨e, w, h1, h2⟩ := path_run_lift_bind.1 h
  obtain ⟨q, good, sub, f⟩ := runs_verdicts h1 ok
  obtain ⟨rfl, ⟨rfl, n⟩ | ⟨rfl, n⟩⟩ := runs_raise h2
  · exact ⟨q, good, .inl ⟨e, rfl, n, sub⟩⟩
  · exact ⟨q, good, .inr ⟨rfl, fun j hj => f j (by rw [n, sdiff_empty]; exact hj)⟩⟩
theorem runs_met {v : View p} {i : Fin 16} {k : p.Party → X.Keyed} {t : p.Party → Tag} {r} (h : Runs C C' Q key g Z (met v i k t) u r u') :
    u' = u ∧ r = {j ∈ v.list.signers | g.tag v i j (k j) = t j} ∧ ∀ j, Good C C' key g Z (.inl (.inr (.late (.tag v i j (k j))))) u (g.tag v i j (k j)) := by
  obtain ⟨a, w, h1, rfl, rfl⟩ := path_bind.1 h
  obtain ⟨e, f⟩ := path_each_still (P := fun j (y : Tag) => y = g.tag v i j (k j) ∧ Good C C' key g Z (.inl (.inr (.late (.tag v i j (k j))))) u y)
    (fun j y t hy => runs_late (z := .tag v i j (k j)) hy) h1
  refine ⟨e, ?_, fun j => (f j).1 ▸ (f j).2⟩
  rw [show a = fun j => g.tag v i j (k j) from funext fun j => (f j).1]
theorem runs_remake {A : Mat} {a : Name} {j : p.Party} {c : X.Claimed} {r}
    (h : Runs C C' Q key g Z (remake (fun z => order (.early z)) A a j c) u r u') : u' = u ∧ r = g.remade A a j c := by
  obtain ⟨y, w, h1, h2⟩ := path_bind.1 h
  obtain ⟨rfl, rfl, -⟩ := runs_early (z := .noise a j c.η c.shares) h1
  obtain ⟨π, w', h3, rfl, rfl⟩ := path_bind.1 h2
  obtain ⟨e, f⟩ := path_each_still
    (P := fun l (y : Vec 5 Fq × Vec 6 Fq) => y = if l ∈ (members a).erase j then g.early (.pad a s(j, l) (c.keys l)) else 0) (fun l y t hy => by
      rcases path_ite.1 hy with ⟨m, hy⟩ | ⟨m, hy⟩
      · have := runs_early (z := .pad a s(j, l) (c.keys l)) hy
        exact ⟨this.1, by rw [if_pos m]; exact this.2.1⟩
      · exact ⟨hy.2, by rw [if_neg m]; exact hy.1⟩) h3
  exact ⟨e, by rw [show π = _ from funext f]; rfl⟩
theorem runs_digest {k : PK} {m : Bytes} {r} (h : Runs C C' Q key g Z (digest hashed k m) u r u') :
    u' = u ∧ r = take 64 (g.hash (take 64 (g.hash k.encode) ++ m)) := by
  obtain ⟨a, w, h1, h2⟩ := path_bind.1 h
  obtain ⟨rfl, rfl⟩ := runs_hashed h1
  obtain ⟨b, w', h3, rfl, rfl⟩ := path_bind.1 h2
  obtain ⟨rfl, rfl⟩ := runs_hashed h3
  exact ⟨rfl, rfl⟩
theorem runs_challengeOf {mu : Bytes} {w1 r} (h : Runs C C' Q key g Z (challengeOf hashed mu w1) u r u') :
    u' = u ∧ r = (take 48 (g.hash (mu ++ w1Encode w1)), sampleInBall (g.hash (take 48 (g.hash (mu ++ w1Encode w1))))) := by
  obtain ⟨a, w, h1, h2⟩ := path_bind.1 h
  obtain ⟨rfl, rfl⟩ := runs_hashed h1
  obtain ⟨b, w', h3, rfl, rfl⟩ := path_bind.1 h2
  obtain ⟨rfl, rfl⟩ := runs_hashed h3
  exact ⟨rfl, rfl⟩
theorem runs_candidates {l : Listing p} {toss : Toss} {i : ℕ} {r} (k : u.2.2.1.desk.book.key ≠ none)
    (h : Runs C C' Q key g Z (candidates key.pub l toss i) u r u') : Quiet g Z u u' ∧ u'.2.2.2.shifts (toss, l, i) = some r.1 ∧
      r.2 = fun j => (hashAt g.hash key l (position { list := l } i) r.1 j, chalAt g.hash key l (position { list := l } i) r.1 j) := by
  obtain ⟨y, w, h1, h2⟩ := path_bind.1 h
  obtain ⟨q, e⟩ := runs_plus k h1
  obtain ⟨mu, w', h3, h4⟩ := path_bind.1 h2
  obtain ⟨rfl, rfl⟩ := runs_digest h3
  obtain ⟨c, w'', h5, rfl, rfl⟩ := path_bind.1 h4
  obtain ⟨rfl, f⟩ := path_each_still (P := fun j (x : Bytes × Chal) =>
    x = (hashAt g.hash key l (position { list := l } i) y j, chalAt g.hash key l (position { list := l } i) y j)) (fun j x t hx => runs_challengeOf hx) h5
  exact ⟨q, e, funext f⟩
theorem runs_assembled {e : Name → Vec 5 Fq} {v : View p} {i : ℕ} {z : Vec 5 Fq} {σ x y j} (k : u.2.2.1.desk.book.key ≠ none)
    (hx : v.list.positions[i]? = some x) (hy : u.2.2.2.shifts (v.toss, v.list, i) = some y) (hj : firstRank (chalAt g.hash key v.list x y) = some j)
    (h : Runs C C' Q key g Z (assembled key.pub e v i z) u σ u') : Quiet g Z u u' ∧
      σ = p.assemble key.pub x y j (hashAt g.hash key v.list x y j) (chalAt g.hash key v.list x y j) (e x.attempt) z := by
  obtain ⟨⟨y', c⟩, w, h1, rfl, rfl⟩ := path_bind.1 h
  obtain ⟨q, e1, e2⟩ := runs_candidates k h1
  obtain ⟨T, eT, ext⟩ := q.vault
  have ey : y' = y := by
    have := ext _ _ hy
    rw [eT] at e1
    exact Option.some.inj (e1.symm.trans this)
  have ex : position v i = x := by rw [position, List.getD_eq_getElem?_getD, hx]; rfl
  have ex' : position { list := v.list } i = x := ex
  dsimp only at e2
  subst ey e2
  refine ⟨q, ?_⟩
  simp only [ex, ex', hj, Option.getD_some]
/-- The stock verifier under the fixed hash. -/
theorem runs_accepted {k : PK} {m : Bytes} {σ : Sig} {b : Prop} (h : Runs C C' Q key g Z (accepts hashed 55 k m σ) u b u') :
    u' = u ∧ (b ↔ Valid g.hash k m σ) := by
  simp only [accepts, verify, recompute, path_bind, path_pure] at h
  obtain ⟨_, _, ⟨_, _, ⟨mu, _, h1, c, _, h2, rfl, rfl⟩, d, _, h3, rfl, rfl⟩, rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := runs_digest h1
  obtain ⟨rfl, rfl⟩ := runs_hashed h2
  obtain ⟨rfl, rfl⟩ := runs_hashed h3
  refine ⟨rfl, ?_⟩
  simp only [Valid, accepts, verify, recompute, digest, pure_bind]
  exact ⟨fun t => congrArg _ (eq_true t), fun e => of_eq_true (Prog.ret.inj e)⟩
theorem runs_accepts {k : PK} {m : Bytes} {σ : Sig} {b : Bool} (h : Runs C C' Q key g Z (accepts hashed 55 k m σ) u b u') :
    u' = u ∧ (b = true ↔ Valid g.hash k m σ) := runs_accepted h
theorem firstAdmitted_eq (c : Fin 16 → Chal) : firstAdmitted c = (firstRank c).map c := by
  rw [firstAdmitted, firstRank, List.find?_map]; rfl

end Firm
end RobustTables
