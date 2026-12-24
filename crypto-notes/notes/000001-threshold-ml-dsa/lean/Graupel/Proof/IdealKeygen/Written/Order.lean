import Graupel.Proof.IdealKeygen.Written.Link
open Common.Hop
/-! # Graupel after the ideal key generation: the order of the counts, and the ties to the earlier games -/
noncomputable section
namespace Graupel.IdealKeygen.Written
open Classical Finset Function Common Common.Threshold Graupel.Out
open Graupel.Tamper (Short mm bm)
open Graupel.Tamper.Release (Opens entries)
open Graupel.IdealKeygen.Seeding (Now)
open Graupel.Release (Entry)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} (C : Finset Party)
attribute [local irreducible] Short
theorem bind_le {β : Type} {μ : PMF β} {f f' : β → PMF Prop} (h : ∀ a, f a True ≤ f' a True) : μ.bind f True ≤ μ.bind f' True := by
  rw [PMF.bind_apply, PMF.bind_apply]; exact ENNReal.tsum_le_tsum fun a => mul_le_mul_right (h a) _
theorem rest_le {c c' : Count} (tests : ∀ κ w x r, entries F T N c'.test κ w x r ⊆ entries F T N c.test κ w x r)
    (goals : ∀ l l' f (w : Conf F T N), l' ⊆ l → ∃ P P' : Prop, (P → P') ∧ c.goal F T N l f w = (· ∧ P) <$> (model F T N).valid w.log 4 f ∧
      c'.goal F T N l' f w = (· ∧ P') <$> (model F T N).valid w.log 4 f) (g)
    (p : Prog (Call F T N) (Reply F T N) (Forgery types)) :
    ∀ b u l l', l' ⊆ l → fixed g (rest C c p (b, u, l)) True ≤ fixed g (rest C c' p (b, u, l')) True := by
  induction p with
  | ret a =>
    intro b u l l' sub
    obtain ⟨P, P', up, e, e'⟩ := goals l l' a u.2.2 sub
    have one {x y : Prop} (h : x → y) : PMF.pure x True ≤ PMF.pure y True := by by_cases u : x <;> simp [u, h]
    show fixed g (_ <$> (c.goal F T N l a u.2.2).via ora) True ≤ fixed g (_ <$> (c'.goal F T N l' a u.2.2).via ora) True
    rw [e, e', Hop.via_map, Hop.via_map, mm, mm, fixed_map, fixed_map]
    exact bind_le fun v => one (.imp_right (.imp_right (.imp_right up)))
  | draw q k ih => exact fun b u l l' sub => bind_le fun y => ih y b u l l' sub
  | ask x k ih =>
    rintro b ⟨b', κ, w⟩ l l' sub
    have step {γ : Type} (q : Prog Cell Cell.Ans γ) (r : γ → Reply F T N x) (d : γ → Bool) (u : γ → Bool × Keys × Conf F T N) (n n' : γ → List Entry)
        (a : answer F T N C c x (b, (b', κ, w), l) = (fun y => (r y, d y, u y, n y)) <$> q)
        (a' : answer F T N C c' x (b, (b', κ, w), l') = (fun y => (r y, d y, u y, n' y)) <$> q) (h : ∀ y, n' y ⊆ n y) :
        fixed g (rest C c (.ask x k) (b, (b', κ, w), l)) True ≤ fixed g (rest C c' (.ask x k) (b, (b', κ, w), l')) True := by
      have e (c s) : rest C c (.ask x k) s = answer F T N C c x s >>= fun r => rest C c (k r.1) r.2 := Law.bind_assoc ..
      rw [e, e, a, a', bm, bm, fixed_bind, fixed_bind]
      exact bind_le fun y => ih _ _ _ _ _ (h y)
    have still (r) (a : answer F T N C c x (b, (b', κ, w), l) = pure (r, b, (b', κ, w), l))
        (a' : answer F T N C c' x (b, (b', κ, w), l') = pure (r, b, (b', κ, w), l')) :=
      step (pure ()) (fun _ => r) (fun _ => b) (fun _ => (b', κ, w)) (fun _ => l) (fun _ => l') a a' fun _ => sub
    rcases x with (x | d) | ch
    · by_cases u : b ∧ b' ∨ x.isOracle
      swap; · exact still _ (if_neg u) (if_neg u)
      exact step (hosting F T N ora (primitives F C) x (w, ())) (·.1) (fun _ => b) (fun y => (b', κ, y.2.1)) _ _ (if_pos u) (if_pos u) fun y =>
        List.append_subset.2 ⟨fun _ m => List.mem_append_left _ (tests _ _ _ _ m), fun _ m => List.mem_append_right _ (sub m)⟩
    · cases b
      · exact still () rfl rfl
      cases b'
      · exact step (pure ()) (fun _ => ()) (fun _ => true) (fun _ => (true, d.moved κ, d.config F T N C κ w)) (fun _ => l) (fun _ => l') rfl rfl
          fun _ => sub
      · exact still () rfl rfl
    · cases b
      · exact step (sample (ch.draw κ)) (fun k => some (bodies k)) (fun _ => true) (fun k => (false, k, fillConfig F T N (bodies k) w))
          (fun _ => []) (fun _ => []) rfl rfl fun _ => List.Subset.refl _
      · exact still none rfl rfl
theorem forge_mono {Ω : Type} (coin : Coin Ω) (A : Adversary F T N Ω) {c c' : Count} (h : ∀ g (p : Prog (Call F T N) (Reply F T N) (Forgery types)) b u l,
    fixed g (rest C c p (b, u, l)) True ≤ fixed g (rest C c' p (b, u, l)) True) : forge coin F T N C c A ≤ forge coin F T N C c' A := by
  unfold forge Env.Pr
  rw [law_random, law_random]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Witness.lazy_le_lazy _ _ _ _ fun g => ?_)
  iterate 10 refine bind_le fun _ => ?_
  exact h ..
attribute [local irreducible] Model.valid in
theorem order : Order := fun E F T N C Ω coin A => by
  let P (l : List Entry) (f : Forgery types) (w : Conf F T N) :=
    ∀ y z, (model F T N).New w.log (Graupel.Release.Released F T N l w.log y z) true 4 f
  refine ⟨forge_mono C coin A fun g p b u l => rest_le C (c := .opened) (c' := .answered) (fun _ _ _ _ => List.Subset.refl _)
      (fun l l' f w _ => ⟨Unsigned F T N .opened w.log f, P l' f w, ?_, rfl, rfl⟩) g p b u l l (List.Subset.refl _),
    forge_mono C coin A fun g p b u l => rest_le C (c := .answered) (c' := .released) (fun _ _ _ _ => entries_sub F T N _ _ _ _ _)
      (fun l l' f w sub => ⟨P l f w, P l' f w, ?_, rfl, rfl⟩) g p b u l l (List.Subset.refl _)⟩
  · have up {y z c r} (u : Graupel.Release.Released F T N l' w.log y z c r) : w.log.Released y.1 c r :=
      let ⟨⟨_, run, _, _, a, b, _⟩, _⟩ := u; ⟨c, rfl, run, a, b⟩
    exact fun h y z k l ⟨r, a, enough, all, exact⟩ => h y.1 k l ⟨r, a, enough.trans (card_le_card fun c m =>
      mem_filter.2 ((mem_filter.1 m).imp_right (.imp_left up))), fun c m z => up (all c m z), exact⟩
  · have up {y z c r} (h : Graupel.Release.Released F T N l' w.log y z c r) : Graupel.Release.Released F T N l w.log y z c r :=
      h.imp_right (.imp fun _ => .imp_right fun m => sub m)
    exact fun h y z k m ⟨r, own, enough, all, exact⟩ => h y z k m ⟨r, own, enough.trans (card_le_card fun c n =>
      mem_filter.2 ((mem_filter.1 n).imp_right (.imp_left up))), fun c n v => up (all c n v), exact⟩
theorem forge_uniform (count) (A : IdealKeygen.Adversary F T N) : forge uniform F T N C count (fun y => A y.2) =
    (lazy Cell.dist (plain C count A) (fun _ => none) True).toReal :=
  congrArg (fun p : PMF Prop => (p True).toReal) ((law_random ..).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun _ => PMF.bind_map ..))))
theorem ties : Ties := fun E F T N C A => by
  have e := (forge_uniform C .released A).trans (le_antisymm (plain_le_late C .released nofun A) (late_le_plain C A))
  have e' := (forge_uniform C .opened A).trans (plain_eq_opened C A)
  refine ⟨e, e', ((IdealKeygen.Top.forge_le F T N C A).trans (IdealKeygen.Top.real_le F T N C A)).trans ?_, (Opened.real E F T N C A).trans ?_⟩
  exacts [(sub_le_iff_le_add'.1 (le_abs_self _)).trans_eq (congrArg (· + _) e.symm),
    (sub_le_iff_le_add'.1 (le_abs_self _)).trans_eq (congrArg (· + _) e'.symm)]
theorem still : Still := fun E F T N C count => by
  rintro (((z | _ | _ | _) | _) | _) s o
  · refine ⟨ora z, ⟨rfl, Nat.one_pos, fun _ => trivial⟩, ?_⟩
    obtain ⟨_ | _, ⟨_ | _, _⟩, _⟩ := s <;> rfl
  all_goals cases o
end Graupel.IdealKeygen.Written
