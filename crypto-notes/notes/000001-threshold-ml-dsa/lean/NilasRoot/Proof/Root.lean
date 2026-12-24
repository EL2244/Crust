import NilasRoot.Proof.Desk
/-! # An accepted string that no approver passed is a forgery against the root -/
noncomputable section
namespace NilasRoot
open Classical Function Common Common.Ladder
variable {Y : Join} {α β : Type}

theorem win_le_pure {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) {p : Prog Q R Prop} {P : Prop}
    (l : Leaves (· → P) p) (s s' : σ) : win h p s ≤ win h (pure P) s' := by
  rw [win_pure]; split_ifs with c
  · exact win_le_one ..
  · exact (win_eq_zero _ fun r hr n => c (leaves_support l h s r hr n)).le
/-- The run of the adversary in the composed game, from the two first steps. -/
theorem adv_game (E : β → Y.game.σ → Y.all.Code Prop) (A : Y.game.Adversary β) : Y.game.adv E A =
    (win (ans Y.all.ν) (onRoot Y.root.first >>= fun a => onLeaf Y.leaf.first >>= fun b =>
      (A (a.1, b.1)).serve Y.game.answer (⟨(a.1, b.1), []⟩, a.2, b.2) >>= fun r => E r.1 r.2) fun _ => none).toReal := by
  rw [Challenger.adv, pr_lazy]; simp only [bind_assoc, pure_bind]

variable (Y) in
def rootRoute : Route (Y.S.sum Y.Z₀) Y.Z₁.ν Y.all where
  e | .inl (.inl z) => .inl z | .inl (.inr z) => .inr (.inl z) | .inr z => .inr (.inr z)
  m | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id
  inj := by rintro ((a | a) | a) ((b | b) | b) e <;> simp_all
  law := by rintro ((a | a) | a) <;> exact PMF.map_id _
theorem on_root (p : (Y.S.sum Y.Z₀).Code α) : (rootRoute Y).on p = onRoot p :=
  congrArg p.via (funext fun | .inl _ => rfl | .inr _ => rfl)
abbrev rootHost (Y : Join) := (rootRoute Y).host Y.root.logged
theorem above_root (p : (Y.S.sum Y.Z₁).Code α) (t) : (above p).serve (rootHost Y) t = (·, t) <$> onLeaf p :=
  serve_via _ _ _ t (fun | .inl _ => rfl | .inr _ => rfl) p
theorem rootHost_move (x : Y.root.Q) (t) : rootHost Y (.inl (.inr x)) t =
    (fun y => (y.1, y.2, if Y.root.took x y.1 then x :: t.2 else t.2)) <$> onRoot (Y.root.host x t.1) :=
  ((rootRoute Y).lift _).trans ((on_root _).trans (via_map ..))
abbrev rootInner (Y : Join) := nest (playLeaf (Y := Y)) (rootHost Y)
theorem rootInner_call (z t) : rootInner Y (.inl z) t = (·, t) <$> onLeaf (call z) := by
  rw [rootInner, nest, playLeaf, serve_map, above_root]; simp only [Functor.map_map]
theorem rootInner_root (x t) : rootInner Y (.inr (.inl x)) t =
    (fun y => (y.1, t.1, y.2, if Y.root.took x y.1 then x :: t.2.2 else t.2.2)) <$> onRoot (Y.root.host x t.2.1) := by
  show _ <$> (rootHost Y (.inl (.inr x)) t.2 >>= _) = _
  rw [rootHost_move, bind_map_left, map_bind]; rfl
theorem rootInner_leaf (x t) : rootInner Y (.inr (.inr x)) t = (fun y => (y.1, y.2, t.2)) <$> onLeaf (Y.leaf.host x t.1) := by
  rw [rootInner, nest, playLeaf, above_root]; simp only [Functor.map_map]
theorem both_root (y) (t : Y.leaf.σ × Y.root.σ × List Y.root.Q) :
    both y (t.2.1, t.1) = (fun r => (r.1, r.2.2.1, r.2.1)) <$> rootInner Y y t := by
  rcases y with z | x | x
  · rw [rootInner_call, Functor.map_map]; rfl
  · rw [rootInner_root, Functor.map_map]; rfl
  · rw [rootInner_leaf, Functor.map_map]; rfl
variable (out : β → Output Y)
abbrev rootOuter := nest (toRoot Y out).host (rootHost Y)
theorem rootOuter_move (x : Move Y) (k : (Desk Y × Y.leaf.σ) × Y.root.σ × List Y.root.Q) : rootOuter out (.inr x) k =
    (fun r => (r.1.1, (r.1.2, r.2.1), r.2.2)) <$> (desk x k.1.1).serve (rootInner Y) (k.1.2, k.2) := by
  show _ <$> (_ <$> (desk x k.1.1).serve playLeaf k.1.2).serve (rootHost Y) k.2 = _
  rw [serve_map, serve_serve]; simp only [Functor.map_map]
theorem answer_root (x) (k : (Desk Y × Y.leaf.σ) × Y.root.σ × List Y.root.Q) :
    Y.game.answer x (k.1.1, k.2.1, k.1.2) = (fun r => (r.1, r.2.1.1, r.2.2.1, r.2.1.2)) <$> rootOuter out x k := by
  rcases x with (z | z | z) | x
  iterate 3 rfl
  rw [rootOuter_move, Functor.map_map]
  show _ <$> (desk x k.1.1).serve both (k.2.1, k.1.2) = _
  rw [serve_image (fun t : Y.leaf.σ × Y.root.σ × List Y.root.Q => (t.2.1, t.1)) both_root (desk x k.1.1) (k.1.2, k.2),
    Functor.map_map]
/-- The requests taken for a string that is not free are those of the passes. -/
def Noted (k : (Desk Y × Y.leaf.σ) × Y.root.σ × List Y.root.Q) : Prop :=
  ∀ a m, ¬ Y.free m → Y.root.asked a m k.2.2 = Y.root.asked a m (k.1.1.passes.map (·.move))
theorem step_noted (x k) (n : Noted k) : Leaves (fun r => Noted r.2) (rootOuter out x k) := by
  rcases x with (z | z | z) | x
  iterate 3 exact fun _ => n
  rw [rootOuter_move]
  refine leaves_map ?_
  rcases x with x | x | ⟨x, c⟩
  · rw [desk_root, rootInner_root]; split_ifs with h
    · refine leaves_map (leaves_all _ fun _ a m hm => ?_)
      dsimp only; split_ifs
      · exact (List.filter_cons_of_neg (by simpa using fun e => hm (h _ e))).trans (n a m hm)
      · exact n a m hm
    · exact n
  · rw [desk_leaf, rootInner_leaf]; exact leaves_map (leaves_all _ fun _ => n)
  · rw [desk_approve _ _ rootInner_call]
    cases e : Y.root.names x with
    | none => exact n
    | some m =>
      refine leaves_bind (leaves_true _) ?_
      rintro (_ | f) -
      · exact n
      · rw [Option.elim_some, rootInner_root]
        refine leaves_map (leaves_all _ fun _ a m' hm => ?_)
        dsimp only; split_ifs
        · have := n a m' hm
          simp only [Root.asked, List.map_cons, List.filter_cons] at this ⊢
          rw [this]
        · exact n a m' hm
theorem roots (ok : Y.Ok) (A : Y.game.Adversary β) :
    Y.game.adv (fun o => accepted (fun o s => ¬ Certified o s) (out o)) A ≤ Y.root.forge ((toRoot Y out).run A) := by
  rw [adv_game, Root.forge, flat Y.root.logged (toRoot Y out) (rootRoute Y)]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (win_le_one ..)) ?_
  rw [on_root, show onRoot Y.root.logged.first = _ from via_map .., bind_map_left]
  refine win_bind_mono _ _ _ fun a _ => ?_
  rw [show (toRoot Y out).first a.1.1 = _ <$> above Y.leaf.first from rfl, serve_map, above_root, Functor.map_map, bind_map_left]
  refine win_bind_mono _ _ _ fun b _ => ?_
  rw [serve_image (fun k : (Desk Y × Y.leaf.σ) × Y.root.σ × List Y.root.Q => (k.1.1, k.2.1, k.1.2)) (answer_root out) _
    ((⟨(a.1.1, b.1.1), []⟩, b.1.2), a.1.2, []), bind_map_left]
  refine win_bind_mono _ _ _ fun r hr => ?_
  have n : Noted r.1.2 := serve_keeps _ _ (fun k _ => Noted k) (fun x k T n => leaves_support (step_noted out x k n) _ T)
    _ _ _ (fun _ _ _ => rfl) r hr
  show win _ (accepted _ (out r.1.1) _) _ ≤ win _ ((rootRoute Y).on (Y.root.valid _ _ _ _ >>= _)) _
  rw [on_root, onRoot, via_bind, accepted]
  cases e : Y.read (out r.1.1).m with
  | none => exact (win_eq_zero _ fun y hy => leaves_support (P := Not) (p := pure False) id _ _ y hy).trans_le zero_le
  | some f =>
    refine win_bind_mono _ _ _ fun v _ => win_le_pure _ (leaves_bind (leaves_true _) fun w _ => ?_) _ _
    rintro ⟨h, -, u⟩
    have nf : ¬ Y.free (out r.1.1).m := fun c => by simp [ok.reserved _ c] at e
    exact ⟨h, fun i => u (n _ _ nf ▸ i :)⟩
end NilasRoot
