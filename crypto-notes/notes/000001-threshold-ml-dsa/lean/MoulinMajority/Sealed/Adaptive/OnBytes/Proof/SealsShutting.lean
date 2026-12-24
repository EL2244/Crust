import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.SealsHiding
/-! # Tags that are read late or early give the same answers -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Seal
open Classical Function Common Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions (on_le_budget mean_draw)
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup} (g : (z : Cell G ⊕ Ora) → Below G z) {s : Mid G} {l : Label} {v : Dig} {i j : Party G} {S : Finset (Party G)}

abbrev Held (G : Setup) := List ((Label × Dig × Party G) × Mark × Stream)
/-- The list h holds the same streams, with the sums of the expected tags. -/
structure Summed (s : Mid G) (h : Held G) : Prop where
  kept : Kept s
  pads : ∀ k, (s.held.lookup k).map (·.2) = (h.lookup k).map (·.2)
  sums : ∀ l v i z S, h.lookup (l, v, i) = some z → s.formed.lookup (l, v, i) = some S → z.1 = sumOf g l v S i
variable {g} {h : Held G}
theorem fixed_look (c : Cell G) : fixed g (look c) = .pure (g (.inl c)) := rfl
theorem ask_eq (r : Summed g s h) (x : Point G) :
    fixed g (s.vault.ask look (glance false s) x) = fixed g (@Mid.ask G { s with held := h } (now s) true x) := by
  unfold Mid.ask
  refine ask_rel (Low G) (Low G) s (fun _ p q => fixed g p = fixed g q) x (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) ?_
  cases x with
  | cover l y v i =>
    have p := r.pads (l, v, i)
    rw [glance]; dsimp only
    cases e : s.held.lookup (l, v, i) <;> cases e' : h.lookup (l, v, i) <;> rw [e, e'] at p <;> try cases p
    rename_i z z'
    cases f : s.formed.lookup (l, v, i) with
    | none => rfl
    | some S =>
      have u := r.sums _ _ _ _ _ e' f
      show fixed g (if _ then _ else _) = fixed g (if _ then _ else _)
      by_cases c : i ∈ gone s ∨ Whole s l v S
      · refine (congrArg (fixed g) (if_pos (.inr c))).trans ?_
        rw [fixed_bind, fixed_sum, PMF.pure_bind, ← u]
        by_cases a : y = z'.1
        · exact (congrArg (fixed g) ((if_pos a).trans (congrArg _ (Option.some.inj p)))).trans (congrArg (fixed g) (if_pos ⟨rfl, a.symm, c⟩).symm)
        · exact (congrArg (fixed g) (if_neg a)).trans (congrArg (fixed g) (if_neg fun w => a w.2.1.symm).symm)
      · exact (congrArg (fixed g) (if_neg (not_or.2 ⟨nofun, c⟩))).trans (congrArg (fixed g) (if_neg fun w => c w.2.2).symm)
  | markHash v j i y =>
    rw [glance]; dsimp only
    cases s.formed.find? (fun z => z.1.2 = (v, i))
    · rfl
    · exact congrArg (fixed g) (if_congr ⟨fun w => ⟨rfl, w.1, w.2.resolve_left nofun⟩, fun w => ⟨w.2.1, .inr w.2.2⟩⟩ rfl rfl)
  | _ => rfl
theorem close_eq (t : Mid G) (last m) : @Mid.close G t (now t) true i l v S last m = ((others S i).mapM fun j => t.mark l i j v) >>= fun give =>
    ((others S i).mapM fun j => t.mark l j i v) >>= fun due =>
    (if t.Gave l v i then pure t else formedBy t l v S i <$> (if news t l v S i ≠ [] then
      (fun c => [((l, v, i), total due, shifted c (List.replicate 48 0 ++ m))]) <$> look (.cover l v i) else pure [])) >>= fun s =>
    (if last then ((others S i).zip due).mapM fun y => if (v, y.1, i) ∈ s.fresh then look (.markHash v y.1 i) else
      look (.base (.markHash v y.1 i y.2)) else pure []) >>= fun hashes =>
    (s.held.lookup (l, v, i)).elim (look (.base (.cover l (total due) v i))) (pure ·.2) >>= fun pad =>
    pure ((give, hashes, under pad (List.replicate 48 0 ++ m)), s) := by
  unfold Mid.close
  refine congrArg _ (funext fun give => congrArg _ (funext fun due => ?_))
  simp only [true_and, ne_eq, List.map_eq_nil_iff]
  by_cases a : t.Gave l v i <;> by_cases b : news t l v S i = [] <;> cases last <;> simp only [a, news] at b ⊢ <;>
    simp only [b, if_true, if_false, not_true, not_false_eq_true, Bool.false_eq_true, bind_map_left, map_pure, pure_bind, formedBy, news] <;> rfl
theorem close_sim (r : Summed g s h) (ag : s.Agrees l v S) (last m) : ∃ y s' h', Summed g s' h' ∧
    fixed g (softClose s i l v S last m) = .pure (y, s') ∧ 
    fixed g (@Mid.close G { s with held := h } (now { s with held := h }) true i l v S last m) = .pure (y, { s' with held := h' }) := by
  have mk {l a b} : fixed g (Mid.mark { s with held := h } l a b v) = .pure (markOf g l a b v) := fixed_mark g
  obtain ⟨s', h', r', e₁, e₂, fm⟩ : ∃ s' h', Summed g s' h' ∧
      fixed g (if s.Gave l v i then pure s else formedBy s l v S i <$> (if news s l v S i ≠ [] then
        (fun c => [((l, v, i), 0, shifted c (List.replicate 48 0 ++ m))]) <$> look (.cover l v i) else pure [])) = .pure s' ∧
      fixed g (if s.Gave l v i then pure { s with held := h } else formedBy { s with held := h } l v S i <$> (if news s l v S i ≠ [] then
        (fun c => [((l, v, i), sumOf g l v S i, shifted c (List.replicate 48 0 ++ m))]) <$> look (.cover l v i) else pure [])) =
        .pure { s' with held := h' } ∧ s'.formed.lookup (l, v, i) = some S := by
    have old {l' v' i' z S' held} (c : ¬ s.Gave l v i) (e : h.lookup (l', v', i') = some z) (f : (formedBy s l v S i held).formed.lookup (l', v', i') = some S') :
        z.1 = sumOf g l' v' S' i' := by
      rw [formedBy_lookup] at f
      split_ifs at f with a
      · cases a
        have := r.pads (l, v, i); rw [e] at this
        exact (c (r.kept.held _ _ _ (by cases w : s.held.lookup (l, v, i) <;> simp_all))).elim
      · exact r.sums _ _ _ _ _ e f
    split_ifs with c n
    · exact ⟨s, h, r, rfl, rfl, own_set ag c⟩
    · refine ⟨_, (_, sumOf g l v S i, shifted (g (.inl (.cover l v i))) (List.replicate 48 0 ++ m)) :: h,
        ⟨r.kept.formed ag c (by rw [if_neg n]; exact ⟨_, rfl⟩), fun k => ?_, fun l' v' i' z S' e f => ?_⟩, rfl, rfl, by rw [formedBy_lookup, if_pos rfl]⟩
      · simp only [formedBy, List.singleton_append, List.lookup_cons]; split; exacts [rfl, r.pads k]
      · by_cases a : (l', v', i') = (l, v, i)
        · cases a; rw [formedBy_lookup, if_pos rfl] at f; cases f
          simp only [List.lookup_cons, BEq.rfl, Option.some.injEq] at e; rw [← e]
        · rw [List.lookup_cons, beq_false_of_ne a] at e; exact old c e f
    · exact ⟨formedBy s l v S i [], h, ⟨r.kept.formed ag c (by rw [if_pos (of_not_not n)]), r.pads, fun _ _ _ _ _ e f => old c e f⟩, rfl, rfl,
        by rw [formedBy_lookup, if_pos rfl]⟩
  let hash (j : Party G) : Dig := if (v, j, i) ∈ s'.fresh then g (.inl (.markHash v j i)) else g (.inl (.base (.markHash v j i (markOf g l j i v))))
  let pad : Stream := (s'.held.lookup (l, v, i)).elim (g (.inl (.base (.cover l (sumOf g l v S i) v i)))) (·.2)
  refine ⟨((others S i).map fun j => markOf g l i j v, if last then (others S i).map hash else [], under pad (List.replicate 48 0 ++ m)), s', h', r', ?_, ?_⟩
  · rw [softClose_binds, fixed_bind, fixed_mapM g fun _ _ => fixed_mark g, PMF.pure_bind, fixed_bind, e₁, PMF.pure_bind, fixed_bind,
      show fixed g (if last then _ else _) = .pure (if last then (others S i).map hash else []) from ?_, PMF.pure_bind, fixed_bind,
      show fixed g (Option.elim _ _ _) = .pure pad from ?_, PMF.pure_bind]
    · rfl
    · simp only [pad]; cases s'.held.lookup (l, v, i)
      · rw [Option.elim_none, fixed_bind, fixed_sum, PMF.pure_bind]; rfl
      · rfl
    · split_ifs
      swap; · rfl
      refine fixed_mapM g fun j _ => ?_
      simp only [hash]; split_ifs
      · rfl
      · rw [fixed_bind, fixed_mark, PMF.pure_bind]; rfl
  · rw [close_eq, fixed_bind, fixed_mapM g fun _ _ => mk, PMF.pure_bind, fixed_bind, fixed_mapM g fun _ _ => mk, PMF.pure_bind, fixed_bind]
    refine (congrArg (PMF.bind · _) e₂).trans ?_
    rw [PMF.pure_bind, fixed_bind, show fixed g (if last then _ else _) = .pure (if last then (others S i).map hash else []) from ?_, PMF.pure_bind, fixed_bind,
      show fixed g (Option.elim _ _ _) = .pure pad from ?_, PMF.pure_bind]
    · rfl
    · have p := r'.pads (l, v, i)
      simp only [pad]
      cases e : s'.held.lookup (l, v, i) <;> cases e' : h'.lookup (l, v, i) <;> rw [e, e'] at p <;> try cases p
      · rfl
      · exact congrArg PMF.pure (Option.some.inj p).symm
    · split_ifs
      swap; · rfl
      rw [fixed_mapM g (u := fun y => if (v, y.1, i) ∈ s'.fresh then g (.inl (.markHash v y.1 i)) else g (.inl (.base (.markHash v y.1 i y.2))))
        fun y _ => by split_ifs <;> rfl, ← List.map_id (others S i), List.map_map, List.zip_map', List.map_map, List.map_map]
      rfl
theorem countable_below : ∀ z, Countable (Below G z) := fun z => by
  rcases z with c | z
  · cases c with
    | base x | beside _ _ x => cases x with
      | keyed _ u => cases u <;> infer_instance
      | _ => infer_instance
    | _ => infer_instance
  · cases z <;> infer_instance
theorem shutting : Shutting := fun G B => by
  have := countable_below (G := G)
  refine on_le_budget _ (fun _ => false) 0 (fun g _ s t => ∃ h, t = { s with held := h } ∧ Summed g s h) (fun g F F' u => ?_) ?_ ?_ B fun _ => calls_none _
  · exact (mean_draw ..).trans_le (le_of_le_of_eq (avg_le_avg fun K _ => (avg_pure ..).trans_le ((u _ _ _ ⟨[], rfl, kept_init K, fun _ => rfl, nofun⟩).trans_eq
      (avg_pure ..).symm)) (mean_draw g (unif (Keys G)) (fun K => .ret ((), ({ vault := { keys := K } } : Mid G))) F').symm)
  swap
  · rintro g n a s _ ⟨h, rfl, -⟩
    exact le_of_eq (congrArg (fun b => (PMF.pure (a && b) : PMF Bool) true) (decide_eq_decide.2 ⟨fun u _ => u, fun u => u rfl⟩))
  rintro g n x s _ F F' ⟨h, rfl, r⟩ u
  have same {p q : Low G x.Ans} (e : fixed g p = fixed g q) :
      avg (fixed g ((·, s) <$> p)) F ≤ avg (fixed g ((·, { s with held := h }) <$> q)) F' := by
    rw [MoulinMajority.Sessions.mean_map, MoulinMajority.Sessions.mean_map, e]; exact avg_le_avg fun a _ => u _ _ _ ⟨h, rfl, r⟩
  by_cases f : flat x
  · rw [flat_soft f, show mid true true x s = _ from flat_eq f true true true true s s.formed s.fresh s.held,
      show mid true true x { s with held := h } = _ from flat_eq f true true true true s s.formed s.fresh h, MoulinMajority.Sessions.mean_map, MoulinMajority.Sessions.mean_map]
    exact avg_le_avg fun a _ => u _ _ _ ⟨h, rfl, r.1.after .., r.2, r.3⟩
  rcases x with z | x | z | j | ⟨i, x⟩
  any_goals exact (f rfl).elim
  · exact same (ask_eq r x)
  rw [mid_want _ _ _ _ (eq_false_of_ne_true f)]
  by_cases hi : i ∈ gone s
  · rw [if_pos (by exact hi)]
    cases x with
    | pub x => exact same (q := pure _) (congrArg _ (if_pos hi))
    | due | expects => exact same (q := pure _) (congrArg _ (if_pos (.inl hi)))
    | close =>
      refine le_of_eq_of_le (congrArg (fun p => avg (fixed g p) F) (if_pos (.inl hi))) ?_
      exact (avg_pure ..).trans_le ((u _ _ _ ⟨h, rfl, r⟩).trans_eq (avg_pure ..).symm)
    | _ => exact (f rfl).elim
  rw [if_neg (by exact hi)]
  cases x with
  | pub x => exact same ((congrArg _ (if_neg hi)).trans (ask_eq r x))
  | due v S y =>
    refine (same (q := if s.formed.lookup (.view, v, i) ≠ some S ∨ ¬ Whole s .view v (S.erase i) then pure false else
      (fun w => decide (y = w)) <$> sumAt s .view v S i) (congrArg _ (by rw [peek]; simp [hi]))).trans (le_of_eq (congrArg (fun p => avg (fixed g p) F') ?_))
    simp only [Mid.want, true_and]
    refine (apply_ite ..).trans (if_congr Iff.rfl rfl ?_)
    rw [sumAt, Functor.map_map, Functor.map_map]; rfl
  | expects v j y =>
    by_cases c : ¬ (∃ S ∈ s.formed.lookup (.view, v, i), j ∈ S.erase i) ∨ j ∉ gone s ∧ ¬ s.Gave .view v j
    · exact (same (q := pure false) (congrArg _ (if_pos (.inr (c.imp id fun w => ⟨nofun, w⟩))))).trans
        (le_of_eq (congrArg (fun p => avg (fixed g p) F') (if_pos (c.imp (⟨rfl, ·⟩) (⟨rfl, ·⟩))).symm))
    · refine (same (q := (fun w => decide (y = w)) <$> s.mark .view j i v) (congrArg _ (if_neg fun w => c ((w.resolve_left hi).imp id (·.2))))).trans
        (le_of_eq (congrArg (fun p => avg (fixed g p) F') (Eq.trans ?_ (if_neg fun w => c (w.imp (·.2) (·.2))).symm)))
      rw [Functor.map_map]; rfl
  | close l v S last m =>
    show avg (fixed g (if _ then _ else _)) F ≤ avg (fixed g (if _ then _ else _)) F'
    by_cases ag : s.Agrees l v S
    · obtain ⟨y, s', h', r', e₁, e₂⟩ := close_sim (i := i) r ag last m
      refine le_of_le_of_eq ?_ (congrArg (fun p => avg (fixed g p) F') (if_neg fun w => w.2 ag).symm)
      rw [if_neg (not_or.2 ⟨hi, not_not.2 ag⟩), e₁, e₂, avg_pure, avg_pure]
      exact u _ _ _ ⟨h', rfl, r'⟩
    · refine le_of_le_of_eq ?_ (congrArg (fun p => avg (fixed g p) F') (if_pos ⟨rfl, ag⟩).symm)
      rw [if_pos (.inr ag)]
      exact (avg_pure ..).trans_le ((u _ _ _ ⟨h, rfl, r⟩).trans_eq (avg_pure ..).symm)
  | _ => exact (f rfl).elim
end MoulinMajority.Adaptive.Sealed.OnBytes.Seal
