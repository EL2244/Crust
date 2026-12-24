import MoulinMajority.Sealed.OnBytes.Proof.SealsHiding
/-! # Tags that are read late or early give the same answers -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Seal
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
  sums : ∀ l v i z S, h.lookup (l, v, i) = some z → s.formed.lookup (l, v, i) = some S → z.1 = sumOf g s.keys l v S i
variable {g} {h : Held G}
theorem fixed_look (c : Cell G) : fixed g (look c) = .pure (g (.inl c)) := rfl
theorem ask_eq (r : Summed g s h) (x : Point G) : fixed g (peek false s (.point x)) = fixed g (Mid.ask { s with held := h } true x) := by
  cases x with
  | cover l y v i =>
    have p := r.pads (l, v, i)
    rw [peek, Mid.ask]
    cases e : s.held.lookup (l, v, i) <;> cases e' : h.lookup (l, v, i) <;> rw [e, e'] at p <;> try cases p
    rename_i z z'
    dsimp only
    cases f : s.formed.lookup (l, v, i) with
    | none => rfl
    | some S =>
      have u := r.sums _ _ _ _ _ e' f
      show fixed g (if _ then _ else _) = fixed g (if _ then _ else _)
      by_cases c : s.Whole l v S
      · refine (congrArg (fixed g) (if_pos (.inr c))).trans ?_
        rw [fixed_bind, fixed_sum, PMF.pure_bind, ← u]
        by_cases a : y = z'.1
        · exact (congrArg (fixed g) ((if_pos a).trans (congrArg _ (Option.some.inj p)))).trans (congrArg (fixed g) (if_pos ⟨rfl, a.symm, c⟩).symm)
        · exact (congrArg (fixed g) (if_neg a)).trans (congrArg (fixed g) (if_neg fun w => a w.2.1.symm).symm)
      · exact (congrArg (fixed g) (if_neg (by simp [c]))).trans (congrArg (fixed g) (if_neg fun w => c w.2.2).symm)
  | markHash v j i y =>
    have lab {a z} (e : s.formed.find? (fun z => z.1.2 = (v, a)) = some z) : s.formed.lookup (z.1.1, v, a) = some z.2 := by
      have m := List.mem_of_find?_eq_some e
      have k : z.1 = (z.1.1, v, a) := Prod.ext rfl (by simpa using List.find?_some e)
      refine own_set r.kept ?_ (lookup_of_mem (b := z.2) (k ▸ m))
      have := r.kept.agree z m; rwa [show z.1.2.1 = v from congrArg (·.2.1) k] at this
    have none' {a l} (e : s.formed.find? (fun z => z.1.2 = (v, a)) = none) : ¬ s.Gave l v a := fun u => by
      obtain ⟨S, w⟩ := Option.isSome_iff_exists.1 u
      simpa using List.find?_eq_none.1 e _ (lookup_mem w)
    rw [peek, Mid.ask]
    show fixed g (match s.formed.find? (fun z => z.1.2 = (v, i)) with | some z => _ | none => _) =
      fixed g (match s.formed.find? (fun z => z.1.2 = (v, j)) with | some z => if _ ∧ (v, j, i) ∈ s.fresh then _ else _ | none => _)
    cases e : s.formed.find? (fun z => z.1.2 = (v, i)) <;> cases e' : s.formed.find? (fun z => z.1.2 = (v, j))
    · rfl
    · exact congrArg _ (if_neg fun w => by
        obtain ⟨-, l, S, u, -⟩ := r.kept.fresh _ _ _ w.2
        exact none' e (l := l) (by unfold Mid.Gave; rw [u]; rfl)).symm
    · exact congrArg _ (if_neg fun w => none' e' (w.2.resolve_left nofun))
    · rename_i z z'
      have u := (r.kept.same (lab e) (lab e')).1
      dsimp only
      by_cases c : (v, j, i) ∈ s.fresh
      · rw [if_pos ⟨c, .inr (by unfold Mid.Gave; rw [← u, lab e']; rfl)⟩, if_pos ⟨rfl, c⟩, u]; rfl
      · rw [if_neg fun w => c w.1, if_neg fun w => c w.2]
  | _ => rfl
theorem close_eq (t : Mid G) (last m) : t.close true i l v S last m = ((others S i).mapM fun j => t.mark l i j v) >>= fun give =>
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
  by_cases a : t.Gave l v i <;> by_cases b : news t l v S i = [] <;> cases last <;> simp only [a, b, news] at b ⊢ <;>
    simp only [b, if_true, if_false, not_true, not_false_eq_true, Bool.false_eq_true, bind_map_left, map_pure, pure_bind, formedBy, news] <;> rfl
theorem close_sim (r : Summed g s h) (hi : i ∉ G.corrupt) (ag : s.Agrees l v S) (last m) : ∃ y s' h', Summed g s' h' ∧
    fixed g (softClose s i l v S last m) = .pure (y, s') ∧ fixed g (Mid.close { s with held := h } true i l v S last m) = .pure (y, { s' with held := h' }) := by
  have mk {l a b} : fixed g (Mid.mark { s with held := h } l a b v) = .pure (markOf g s.keys l a b v) := fixed_mark g
  obtain ⟨s', h', r', e₁, e₂, ks, fm⟩ : ∃ s' h', Summed g s' h' ∧
      fixed g (if s.Gave l v i then pure s else formedBy s l v S i <$> (if news s l v S i ≠ [] then
        (fun c => [((l, v, i), 0, shifted c (List.replicate 48 0 ++ m))]) <$> look (.cover l v i) else pure [])) = .pure s' ∧
      fixed g (if s.Gave l v i then pure { s with held := h } else formedBy { s with held := h } l v S i <$> (if news s l v S i ≠ [] then
        (fun c => [((l, v, i), sumOf g s.keys l v S i, shifted c (List.replicate 48 0 ++ m))]) <$> look (.cover l v i) else pure [])) =
        .pure { s' with held := h' } ∧ s'.keys = s.keys ∧ s'.formed.lookup (l, v, i) = some S := by
    have old {l' v' i' z S' held} (c : ¬ s.Gave l v i) (e : h.lookup (l', v', i') = some z) (f : (formedBy s l v S i held).formed.lookup (l', v', i') = some S') :
        z.1 = sumOf g s.keys l' v' S' i' := by
      rw [formedBy_lookup] at f
      split_ifs at f with a
      · cases a
        have := r.pads (l, v, i); rw [e] at this
        exact (c (r.kept.held _ _ _ (by cases w : s.held.lookup (l, v, i) <;> simp_all))).elim
      · exact r.sums _ _ _ _ _ e f
    split_ifs with c n
    · exact ⟨s, h, r, rfl, rfl, rfl, own_set r.kept ag c⟩
    · refine ⟨_, (_, sumOf g s.keys l v S i, shifted (g (.inl (.cover l v i))) (List.replicate 48 0 ++ m)) :: h,
        ⟨r.kept.formed hi ag c (by rw [if_neg n]; exact ⟨_, rfl⟩), fun k => ?_, fun l' v' i' z S' e f => ?_⟩, rfl, rfl, rfl, by rw [formedBy_lookup, if_pos rfl]⟩
      · simp only [formedBy, List.singleton_append, List.lookup_cons]; split; exacts [rfl, r.pads k]
      · by_cases a : (l', v', i') = (l, v, i)
        · cases a; rw [formedBy_lookup, if_pos rfl] at f; cases f
          simp only [List.lookup_cons, BEq.rfl, Option.some.injEq] at e; rw [← e]; rfl
        · rw [List.lookup_cons, beq_false_of_ne a] at e; exact old c e f
    · exact ⟨formedBy s l v S i [], h, ⟨r.kept.formed hi ag c (by rw [if_pos (of_not_not n)]), r.pads, fun _ _ _ _ _ e f => old c e f⟩, rfl, rfl, rfl,
        by rw [formedBy_lookup, if_pos rfl]⟩
  let hash (j : Party G) : Dig := if (v, j, i) ∈ s'.fresh then g (.inl (.markHash v j i)) else g (.inl (.base (.markHash v j i (markOf g s.keys l j i v))))
  let pad : Stream := (s'.held.lookup (l, v, i)).elim (g (.inl (.base (.cover l (sumOf g s.keys l v S i) v i)))) (·.2)
  refine ⟨((others S i).map fun j => markOf g s.keys l i j v, if last then (others S i).map hash else [], under pad (List.replicate 48 0 ++ m)), s', h', r', ?_, ?_⟩
  · rw [softClose_binds, fixed_bind, fixed_mapM g fun _ _ => fixed_mark g, PMF.pure_bind, fixed_bind, e₁, PMF.pure_bind, fixed_bind,
      show fixed g (if last then _ else _) = .pure (if last then (others S i).map hash else []) from ?_, PMF.pure_bind, fixed_bind,
      show fixed g (Option.elim _ _ _) = .pure pad from ?_, PMF.pure_bind]
    · rfl
    · simp only [pad]; cases s'.held.lookup (l, v, i)
      · rw [Option.elim_none, fixed_bind, fixed_sum, PMF.pure_bind, ks]; rfl
      · rfl
    · split_ifs
      swap; · rfl
      refine fixed_mapM g fun j _ => ?_
      simp only [hash]; split_ifs
      · rfl
      · rw [fixed_bind, fixed_mark, PMF.pure_bind, ks]; rfl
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
    | base x => cases x with
      | keyed _ u => cases u <;> infer_instance
      | _ => infer_instance
    | _ => infer_instance
  · cases z <;> infer_instance
theorem shutting : Shutting := fun G B M tame => by
  have := countable_below (G := G)
  refine on_le_budget _ bad 0 (fun g n s t => n = 0 ∧ ∃ h, t = { s with held := h } ∧ Summed g s h) (fun g F F' u => ?_) ?_ ?_ B fun _ => tame.narrow
  · exact (mean_draw ..).trans_le (le_of_le_of_eq (avg_le_avg fun K _ => (avg_pure ..).trans_le ((u _ _ _ ⟨rfl, [], rfl, kept_init K, fun _ => rfl, nofun⟩).trans_eq
      (avg_pure ..).symm)) (mean_draw g (unif (Keys G)) (fun K => .ret ((), ({ keys := K } : Mid G))) F').symm)
  swap
  · rintro g n a s _ ⟨-, h, rfl, -⟩
    exact le_of_eq (congrArg (fun b => (PMF.pure (a && b) : PMF Bool) true) (decide_eq_decide.2 ⟨fun u _ => u, fun u => u rfl⟩))
  rintro g n x s _ F F' ⟨e, h, rfl, r⟩ u
  obtain ⟨rfl, b⟩ := Nat.add_eq_zero_iff.1 e
  have same {p q : Low G x.Ans} (e : fixed g p = fixed g q) :
      avg (fixed g ((·, s) <$> p)) F ≤ avg (fixed g ((·, { s with held := h }) <$> q)) F' := by
    rw [Sessions.mean_map, Sessions.mean_map, e]; exact avg_le_avg fun a _ => u _ _ _ ⟨rfl, h, rfl, r⟩
  by_cases f : flat x
  · rw [flat_soft f, show mid true true x s = _ from flat_eq f true true true true s s.formed s.fresh s.held,
      show mid true true x { s with held := h } = _ from flat_eq f true true true true s s.formed s.fresh h, Sessions.mean_map, Sessions.mean_map]
    exact avg_le_avg fun a _ => u _ _ _ ⟨rfl, h, rfl, ⟨r.1.1, r.1.2, r.1.3, r.1.4, r.1.5⟩, r.2, r.3⟩
  rcases x with z | x | z | p | j | ⟨i, x⟩
  any_goals exact (f rfl).elim
  · exact same (ask_eq r x)
  cases x with
  | pub x => exact same (ask_eq r x)
  | due v S y =>
    refine (same (q := if s.formed.lookup (.view, v, i) ≠ some S ∨ ¬ s.Whole .view v (S.erase i) then pure false else
      (fun w => decide (y = w)) <$> sumAt s .view v S i) (congrArg _ (by rw [peek]; simp))).trans (le_of_eq (congrArg (fun p => avg (fixed g p) F') ?_))
    simp only [mid, Mid.want, true_and]
    refine (apply_ite ..).trans (if_congr Iff.rfl rfl ?_)
    rw [sumAt, Functor.map_map, Functor.map_map]; rfl
  | expects v j y =>
    by_cases c : ¬ (∃ S ∈ s.formed.lookup (.view, v, i), j ∈ S.erase i) ∨ j ∉ G.corrupt ∧ ¬ s.Gave .view v j
    · exact (same (q := pure false) (congrArg _ (if_pos (c.imp id fun w => ⟨nofun, w⟩)))).trans
        (le_of_eq (congrArg (fun p => avg (fixed g p) F') (if_pos (c.imp (⟨rfl, ·⟩) (⟨rfl, ·⟩))).symm))
    · refine (same (q := (fun w => decide (y = w)) <$> s.mark .view j i v) (congrArg _ (if_neg fun w => c (w.imp id (·.2))))).trans
        (le_of_eq (congrArg (fun p => avg (fixed g p) F') (Eq.trans ?_ (if_neg fun w => c (w.imp (·.2) (·.2))).symm)))
      rw [Functor.map_map]; rfl
  | close l v S last m =>
    have hi : i ∉ G.corrupt := fun c => by simp [bad, c] at b
    show avg (fixed g (if _ then _ else _)) F ≤ avg (fixed g (if _ then _ else _)) F'
    by_cases ag : s.Agrees l v S
    · obtain ⟨y, s', h', r', e₁, e₂⟩ := close_sim r hi ag last m
      refine le_of_le_of_eq ?_ (congrArg (fun p => avg (fixed g p) F') (if_neg fun w => w.2 ag).symm)
      rw [if_neg (not_or.2 ⟨hi, not_not.2 ag⟩), e₁, e₂, avg_pure, avg_pure]
      exact u _ _ _ ⟨rfl, h', rfl, r'⟩
    · refine le_of_le_of_eq ?_ (congrArg (fun p => avg (fixed g p) F') (if_pos ⟨rfl, ag⟩).symm)
      rw [if_pos (.inr ag)]
      exact (avg_pure ..).trans_le ((u _ _ _ ⟨rfl, h, rfl, r⟩).trans_eq (avg_pure ..).symm)
  | _ => exact (f rfl).elim
end MoulinMajority.Sealed.OnBytes.Seal
