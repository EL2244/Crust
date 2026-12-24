import NilasRoot.Proof.Root
/-! # An accepted signature under a recorded certificate is a forgery against the short-lived scheme -/
noncomputable section
namespace NilasRoot
open Classical Function Common Common.Ladder
variable {Y : Join} {α β : Type}

variable (Y) in
def leafRoute : Route (Y.S.sum Y.Z₁) Y.Z₀.ν Y.all where
  e | .inl (.inl z) => .inl z | .inl (.inr z) => .inr (.inr z) | .inr z => .inr (.inl z)
  m | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id
  inj := by rintro ((a | a) | a) ((b | b) | b) e <;> simp_all
  law := by rintro ((a | a) | a) <;> exact PMF.map_id _
theorem on_leaf (p : (Y.S.sum Y.Z₁).Code α) : (leafRoute Y).on p = onLeaf p :=
  congrArg p.via (funext fun | .inl _ => rfl | .inr _ => rfl)
abbrev leafHost (Y : Join) := (leafRoute Y).host Y.leaf.toChallenger
theorem above_leaf (p : (Y.S.sum Y.Z₀).Code α) (t) : (above p).serve (leafHost Y) t = (·, t) <$> onRoot p :=
  serve_via _ _ _ t (fun | .inl _ => rfl | .inr _ => rfl) p
theorem both_leaf (y) (t : Y.root.σ × Y.leaf.σ) : both y t = nest playRoot (leafHost Y) y t := by
  rcases y with (z | z) | x | x
  iterate 2 rfl
  · rw [nest, playRoot, above_leaf, Functor.map_map]; rfl
  · show _ = _ <$> (leafHost Y (.inl (.inr x)) t.2 >>= _)
    rw [show leafHost Y (.inl (.inr x)) t.2 = onLeaf (Y.leaf.host x t.2) from ((leafRoute Y).lift _).trans (on_leaf _), map_bind]
    rfl
variable (out : β → Output Y) (pick : β → Desk Y × Y.root.σ → Y.leaf.Cert)
theorem answer_leaf (x) (s : Y.game.σ) : nest (toLeaf Y out pick).host (leafHost Y) x ((s.1, s.2.1), s.2.2) =
    (fun r => (r.1, (r.2.1, r.2.2.1), r.2.2.2)) <$> Y.game.answer x s := by
  rcases x with (z | z | z) | x
  iterate 3 rfl
  show _ <$> (_ <$> (desk x s.1).serve playRoot s.2.1).serve (leafHost Y) s.2.2 = _ <$> _ <$> (desk x s.1).serve both s.2
  rw [serve_map, serve_serve, show both (Y := Y) = nest playRoot (leafHost Y) from funext fun y => funext (both_leaf y)]
  simp only [Functor.map_map]
theorem run_good (ok : Y.Ok) (p : Prog (Y.all.Z ⊕ Move Y) (Two Y.all.V Y.game.R) β) (i s T) :
    ∀ r ∈ (lawWith (ans Y.all.ν) (p.serve Y.game.answer (⟨i, []⟩, s)) T).support, Good r.1.2.1 r.2 :=
  serve_keeps _ _ (fun (s : Y.game.σ) T => Good s.1 T) (step_good ok) p (⟨i, []⟩, s) T fun _ h => absurd h List.not_mem_nil
theorem leaves (ok : Y.Ok) (A : Y.game.Adversary β) :
    Y.game.adv (fun o s => accepted (Forged (pick o (s.1, s.2.1))) (out o) s) A ≤ Y.leaf.forge ((toLeaf Y out pick).run A) := by
  rw [adv_game, Leaf.forge, flat Y.leaf.toChallenger (toLeaf Y out pick) (leafRoute Y)]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (win_le_one ..)) ?_
  rw [win_lazy, lazy_comm, ← win_lazy, on_leaf]
  refine win_bind_mono _ _ _ fun b _ => ?_
  rw [show (toLeaf Y out pick).first b.1.1 = _ <$> above Y.root.first from rfl, serve_map, above_leaf, Functor.map_map,
    bind_map_left]
  refine win_bind_mono _ _ _ fun a _ => ?_
  rw [serve_image (fun s : Y.game.σ => ((s.1, s.2.1), s.2.2)) (answer_leaf out pick) _
    (⟨(a.1.1, b.1.1), []⟩, a.1.2, b.1.2), bind_map_left]
  refine win_bind_mono _ _ _ fun r hr => ?_
  have g := run_good ok _ _ _ _ r hr
  obtain ⟨⟨o, s⟩, T⟩ := r
  show win _ (accepted (Forged (pick o (s.1, s.2.1))) (out o) s) T ≤ win _ ((leafRoute Y).on (Y.leaf.check (pick o (s.1, s.2.1)) >>= _)) T
  rw [on_leaf, onLeaf_bind, accepted]
  by_cases c : Forged (pick o (s.1, s.2.1)) (out o) s
  · obtain ⟨p, hp, e, e', un⟩ := c
    obtain ⟨-, rd, d⟩ := g p hp
    rw [rd _ e', Option.elim_some, ok.views, ← e, win_lazy _ (onLeaf _ >>= _), d.lazy, ← lazy_drop _ (onRoot (Y.root.valid (out o).key (out o).m (out o).w s.2.1)), ← win_lazy]
    refine win_bind_mono _ _ _ fun v _ => ?_
    rw [Option.elim_some, onLeaf_bind]
    exact win_bind_mono _ _ _ fun w _ => win_le_pure _ (p := pure _) (fun h => ⟨h.2.1, e ▸ un⟩) _ _
  · refine (win_eq_zero _ (leaves_support (P := Not) ?_ _ _)).trans_le zero_le
    cases Y.read (out o).m with
    | none => exact id
    | some f => exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ h => c h.2.2

/-- An event that the two events cover, on records that the approvers can make. -/
theorem split (ok : Y.Ok) (A : Y.game.Adversary β) (E : β → Output Y → Y.game.σ → Prop)
    (cover : ∀ o s T, Good s.1 T → E o (out o) s → ¬ Certified (out o) s ∨ Forged (pick o (s.1, s.2.1)) (out o) s) :
    Y.game.adv (fun o => accepted (E o) (out o)) A ≤
      Y.root.forge ((toRoot Y out).run A) + Y.leaf.forge ((toLeaf Y out pick).run A) := by
  refine le_trans ?_ (add_le_add (roots out ok A) (leaves out pick ok A))
  have fin (p : Y.all.Code Prop) (T) : win (ans Y.all.ν) p T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (win_le_one ..)
  rw [adv_game, adv_game, adv_game, ← ENNReal.toReal_add (fin _ _) (fin _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin _ _, fin _ _⟩) ?_
  refine win_bind_le_add _ _ _ fun a _ => win_bind_le_add _ _ _ fun b _ => win_bind_le_add _ _ _ fun r hr => ?_
  have g := cover r.1.1 r.1.2 r.2 (run_good ok _ _ _ _ r hr)
  unfold accepted
  cases Y.read (out r.1.1).m with
  | none => exact le_self_add
  | some f =>
    refine win_bind_le_add _ _ _ fun v _ => win_bind_le_add _ _ _ fun w _ => ?_
    simp only [win_pure]
    split_ifs <;> simp_all
theorem composes : Composes := fun _ ok A => split Prod.fst (fun o _ => o.2) ok A _ fun _ _ _ _ h => h
theorem learns : Learns := fun _ ok _ counts A => split id _ ok A _ fun o s T g h => by
  by_contra n
  refine h ⟨not_not.1 fun c => n (.inl c), fun p e => ?_⟩
  have e' : s.1.passes.find? (fun u => u.For o ∧ counts o s.2.1 u.move) = some p := e
  have hp := List.mem_of_find?_eq_some e'
  have hm : p.For o := (of_decide_eq_true (List.find?_some e' :)).1
  exact ⟨(g p hp).1, (g p hp).2.1 _ hm, fun u => n (.inr ⟨p, hp, by simp [show recorded counts o s.1 s.2.1 = some p from e], hm,
    by simpa [show recorded counts o s.1 s.2.1 = some p from e] using u⟩)⟩
end NilasRoot
