import Ogive.Proof.Three.HideFrame
/-! # Three signers on the box of terms: a public call at a point of Commit -/
noncomputable section
namespace Ogive.Three.Proof.Hide
open Classical Finset Function Common Common.Hop Three.Front Terms
variable {Γ : Setting} {G : Tb Γ} {β β' : Books Γ} {e : Extra Γ} {s s' : St Γ} {a : Rho × Mat} {pid : Hash} {b K : ℕ} {i : Γ.Party} {sd : Salt}

/-- Only the handle of a Commit has a point of Commit. -/
theorem point_commit {h : Hd Γ} {v : Vals Γ} (m : h.point v = atH (.commit pid b K i sd)) : h = .cmt pid b K i := by
  cases h <;> simp only [Hd.point, Cell.ora.injEq, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, Point.commit.injEq] at m
  obtain ⟨rfl, rfl, rfl, rfl, -⟩ := m; rfl
/-- The books may hold the same reads in another order. -/
theorem WiredBlocks.reorder (w : WiredBlocks G β e s) (h : ∀ y, y ∈ β'.asked ↔ y ∈ β.asked) (h₁ : β'.pools = β.pools := by rfl)
    (h₂ : β'.opens = β.opens := by rfl) (h₃ : β'.sent = β.sent := by rfl) : WiredBlocks G β' e s := by
  have w' : WiredBlocks G { β with asked := β'.asked } e s :=
    ⟨w.sent, w.opens, w.unlocked, fun y m => w.reads y ((h y).1 m), fun _ _ _ _ _ m => (h _).2 (w.read _ _ _ _ _ m), w.plan⟩
  exact w'.congr h₁ h₂ h₃
/-- The books with one more read. -/
abbrev noteRead (G : Tb Γ) (β : Books Γ) (pid : Hash) (b K : ℕ) (i : Γ.Party) (sd : Salt) : Books Γ :=
  { β with asked := ⟨pid, b, K, i, sd, G.pub (atH (.commit pid b K i sd))⟩ :: β.asked }
theorem WiredBlocks.asked (w : WiredBlocks G β e s) (bl : Blocks β e) (f : ∀ h ∈ s.made, Filed β e h) (k : Asked G s s' (atH (.commit pid b K i sd))) :
    WiredBlocks G (noteRead G β pid b K i sd) e s' where
  sent j p c L x m := ⟨k.later.made _ (w.sent j p c L x m).1, (w.sent j p c L x m).2⟩
  opens j p c o P m m' := ⟨(w.opens j p c o P m m').1.later k.later, fun l => k.later.noted _ ((w.opens j p c o P m m').2 l)⟩
  unlocked p c L j m n := w.unlocked p c L j (k.made ▸ m) (k.shut ▸ n)
  reads y m := (List.mem_cons.1 m).elim (fun c => c ▸ k.has) fun m => (w.reads y m).later k.later
  read p c L j t m := by
    rcases List.mem_cons.1 (k.asked ▸ m) with x | x
    · simp only [Cell.ora.injEq, Sum.inr.injEq, Sum.inl.injEq, Point.commit.injEq] at x
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := x
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (w.read p c L j t x)
  plan p c L x P cm sum m m' m'' := by
    obtain ⟨pad, q, r⟩ := w.plan p c L x P cm sum m m' m''
    refine ⟨pad, q, fun l => ⟨(r l).1, fun u t y h eq => ?_⟩⟩
    by_cases old : atH (.commit p c L Γ.u t) ∈ s.asked
    · exact (r l).2 u t y ⟨old, h.2⟩ eq
    have same := (List.mem_cons.1 (k.asked ▸ h.1)).resolve_right old
    obtain ⟨l', hl'⟩ := honest_place (bl.pools p P m')
    obtain ⟨o, ho, -, hc, -⟩ := m'' l' hl'
    have noted := (w.opens _ _ _ o P ho m').2 l
    refine (k.fresh (same ▸ old) (fun d md pt => ?_) (.inl (o.cm l)) ?_ noted).elim
    · obtain rfl := point_commit (pt.trans same.symm)
      obtain ⟨_, -, sits⟩ := f _ md
      exact sits.1 rfl
    · rw [← same, h.2, hc, ← eq]; rfl
/-- **A public call at a point of Commit** keeps the invariant, on the books with this read. -/
theorem commit_asked (v : Inv G β e s a) (bl : Blocks β e) (pid : Hash) (b K : ℕ) (i : Γ.Party) (sd : Salt) :
    Run G (ask (atH (.commit pid b K i sd))) s fun y s' => y = G.pub (atH (.commit pid b K i sd)) ∧ Asked G s s' (atH (.commit pid b K i sd)) ∧
      Inv G (noteRead G β pid b K i sd) e s' a :=
  (run_ask (z := atH (.commit pid b K i sd)) v.guard bl trivial).mono fun _ _ _ _ ⟨x, g, k⟩ => ⟨x, k, g.more .of_eq,
    fun h m => More.filed (β := β) (e := e) .of_eq (v.filed h (k.made ▸ m)),
    v.blocks.asked bl v.filed k, (v.lists.later k.later).congr⟩
end Ogive.Three.Proof.Hide
