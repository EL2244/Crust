import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.SealsHiding
/-! # Tags that are read late or early give the same answers -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Seal.Wider
set_option linter.unusedSectionVars false
variable [RealKem.Data]
open Classical Function Common Common.Hop MoulinMajority.Linking.Guess MoulinHelped.Sealed.OnBytes.Seal
open Moulin.Proof.Box (Ora)
open scoped ENNReal
open MoulinMajority
open MoulinHelped.Sessions (on_le_budget mean_draw)
variable {G : Setup} (g : (z : Spots G) → Below G z) {s : Mid G} {l : Label} {v : Dig} {i j : Party G} {S : Finset (Party G)} {κ : Ring G}

/-- The list h holds the same streams, with the sums of the expected tags. -/
structure Summed (s : Mid G) (h : Held G) : Prop where
  kept : Kept s
  pads : ∀ k, (s.held.lookup k).map (·.2) = (h.lookup k).map (·.2)
  sums : ∀ l v i z S, h.lookup (l, v, i) = some z → s.formed.lookup (l, v, i) = some S → z.1 = sumOf g s.keys l v S.1 i S.2
variable {g} {h : Held G}
theorem ask_eq (r : Summed g s h) (x : Spot G) : fixed g (spy false s (.point x)) = fixed g (Mid.ask { s with held := h } true x) := by
  cases x with
  | cover l y v n =>
    rw [spy, Mid.ask, show Mid.who { s with held := h } v n = s.who v n from rfl]
    rcases s.who v n with _ | i; · rfl
    have p := r.pads (l, v, i)
    rw [Option.elim_some, spyCover, Option.bind_some, Option.bind_some]
    cases e : s.held.lookup (l, v, i) <;> cases e' : h.lookup (l, v, i) <;> rw [e, e'] at p <;> try cases p
    rename_i z z'
    dsimp only
    cases f : s.formed.lookup (l, v, i) with
    | none => rfl
    | some S =>
      have u := r.sums _ _ _ _ _ e' f
      show fixed g (if _ then _ else _) = fixed g (if _ then _ else _)
      by_cases c : s.Out l v S.1 i S.2
      · refine (congrArg (fixed g) (if_pos (.inr c))).trans ?_
        rw [fixed_bind, fixed_sum, PMF.pure_bind, ← u]
        by_cases a : y = z'.1
        · exact (congrArg (fixed g) ((if_pos a).trans (congrArg _ (Option.some.inj p)))).trans (congrArg (fixed g) (if_pos ⟨rfl, a.symm, c⟩).symm)
        · exact (congrArg (fixed g) (if_neg a)).trans (congrArg (fixed g) (if_neg fun w => a w.2.1.symm).symm)
      · exact (congrArg (fixed g) (if_neg (by simp [c]))).trans (congrArg (fixed g) (if_neg fun w => c w.2.2).symm)
  | markHash v m n y =>
    rw [spy, Mid.ask, show Mid.who { s with held := h } v n = s.who v n from rfl, show Mid.who { s with held := h } v m = s.who v m from rfl]
    rcases s.who v m with _ | j; · rfl
    rcases s.who v n with _ | i; · rfl
    rw [Option.bind_some, Option.bind_some, Option.map_some, Option.elim_some, spyHash]
    dsimp only
    cases e : s.formed.find? (fun z => z.1.2 = (v, i)) with
    | none => rfl
    | some z =>
      obtain ⟨⟨l', v', i'⟩, y'⟩ := z
      have := List.find?_some e
      obtain ⟨rfl, rfl⟩ : v' = v ∧ i' = i := Prod.mk.inj (of_decide_eq_true this)
      exact congrArg _ (if_congr ⟨fun w => ⟨rfl, w.1, w.2.resolve_left nofun⟩, fun w => ⟨w.2.1, .inr w.2.2⟩⟩ rfl rfl)
  | _ => rfl
theorem close_eq (t : Mid G) (last m) : t.close true i κ l v S last m = ((others S i).mapM fun j => t.mark i κ l j true v) >>= fun give =>
    ((others S i).mapM fun j => t.mark i κ l j false v) >>= fun due =>
    (if t.Gave l v i then pure t else formedBy t l v S i κ <$> (if news t l v S i κ ≠ [] then
      (fun c => [((l, v, i), total due, shifted c (List.replicate 48 0 ++ m))]) <$> look (.cover l v i) else pure [])) >>= fun s =>
    (if last then ((others S i).zip due).mapM fun y => if (v, y.1, i) ∈ s.fresh then look (.markHash v y.1 i) else
      look (.base (.markHash v (number κ.new y.1) (number κ.new i) y.2)) else pure []) >>= fun hashes =>
    (s.held.lookup (l, v, i)).elim (look (.base (.cover l (total due) v (number κ.new i)))) (pure ·.2) >>= fun pad =>
    pure ((give, hashes, under pad (List.replicate 48 0 ++ m)), s) := by
  unfold Mid.close
  refine congrArg _ (funext fun give => congrArg _ (funext fun due => ?_))
  simp only [true_and, ne_eq, List.map_eq_nil_iff]
  by_cases a : t.Gave l v i <;> by_cases b : news t l v S i κ = [] <;> cases last <;> simp only [a, b, news] at b ⊢ <;>
    simp only [b, if_true, if_false, not_true, not_false_eq_true, Bool.false_eq_true, bind_map_left, map_pure, pure_bind, formedBy, news] <;> rfl
theorem close_sim (r : Summed g s h) (hi : i ∉ G.corrupt) (ag : s.Agrees l v S i κ) (last m) : ∃ y s' h', Summed g s' h' ∧
    fixed g (softClose s i κ l v S last m) = .pure (y, s') ∧ fixed g (Mid.close { s with held := h } true i κ l v S last m) = .pure (y, { s' with held := h' }) := by
  have mk {l a b} : fixed g (Mid.mark { s with held := h } i κ l a b v) = .pure (markOf g s.keys i κ l a b v) := fixed_mark g
  obtain ⟨s', h', r', e₁, e₂, ks, fm⟩ : ∃ s' h', Summed g s' h' ∧
      fixed g (if s.Gave l v i then pure s else formedBy s l v S i κ <$> (if news s l v S i κ ≠ [] then
        (fun c => [((l, v, i), 0, shifted c (List.replicate 48 0 ++ m))]) <$> look (.cover l v i) else pure [])) = .pure s' ∧
      fixed g (if s.Gave l v i then pure { s with held := h } else formedBy { s with held := h } l v S i κ <$> (if news s l v S i κ ≠ [] then
        (fun c => [((l, v, i), sumOf g s.keys l v S i κ, shifted c (List.replicate 48 0 ++ m))]) <$> look (.cover l v i) else pure [])) =
        .pure { s' with held := h' } ∧ s'.keys = s.keys ∧ s'.formed.lookup (l, v, i) = some (S, κ) := by
    have old {l' v' i' z S' held} (c : ¬ s.Gave l v i) (e : h.lookup (l', v', i') = some z) (f : (formedBy s l v S i κ held).formed.lookup (l', v', i') = some S') :
        z.1 = sumOf g s.keys l' v' S'.1 i' S'.2 := by
      rw [formedBy_lookup] at f
      split_ifs at f with a
      · cases a
        have := r.pads (l, v, i); rw [e] at this
        exact (c (r.kept.held _ _ _ (by cases w : s.held.lookup (l, v, i) <;> simp_all))).elim
      · exact r.sums _ _ _ _ _ e f
    split_ifs with c n
    · exact ⟨s, h, r, rfl, rfl, rfl, own_set ag c⟩
    · refine ⟨_, (_, sumOf g s.keys l v S i κ, shifted (g (.inl (.inl (.cover l v i)))) (List.replicate 48 0 ++ m)) :: h,
        ⟨r.kept.formed hi ag c (by rw [if_neg n]; exact ⟨_, rfl⟩), fun k => ?_, fun l' v' i' z S' e f => ?_⟩, rfl, rfl, rfl, formed_new⟩
      · simp only [formedBy, List.singleton_append, List.lookup_cons]; split; exacts [rfl, r.pads k]
      · by_cases a : (l', v', i') = (l, v, i)
        · cases a; rw [formedBy_lookup, if_pos rfl] at f; cases f
          simp only [List.lookup_cons, BEq.rfl, Option.some.injEq] at e; rw [← e]; rfl
        · rw [List.lookup_cons, beq_false_of_ne a] at e; exact old c e f
    · exact ⟨formedBy s l v S i κ [], h, ⟨r.kept.formed hi ag c (by rw [if_pos (of_not_not n)]), r.pads, fun _ _ _ _ _ e f => old c e f⟩, rfl, rfl, rfl,
        formed_new⟩
  let hash (j : Party G) : Dig := if (v, j, i) ∈ s'.fresh then g (.inl (.inl (.markHash v j i))) else
    g (.inl (.inl (.base (.markHash v (number κ.new j) (number κ.new i) (markOf g s.keys i κ l j false v)))))
  let pad : Stream := (s'.held.lookup (l, v, i)).elim (g (.inl (.inl (.base (.cover l (sumOf g s.keys l v S i κ) v (number κ.new i)))))) (·.2)
  refine ⟨((others S i).map fun j => markOf g s.keys i κ l j true v, if last then (others S i).map hash else [], under pad (List.replicate 48 0 ++ m)), s', h', r', ?_, ?_⟩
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
      rw [fixed_mapM g (u := fun y => if (v, y.1, i) ∈ s'.fresh then g (.inl (.inl (.markHash v y.1 i))) else g (.inl (.inl (.base (.markHash v (number κ.new y.1) (number κ.new i) y.2)))))
        fun y _ => by split_ifs <;> rfl, ← List.map_id (others S i), List.map_map, List.zip_map', List.map_map, List.map_map]
      rfl
theorem countable_below : ∀ z, Countable (Below G z) := fun z => by
  rcases z with (c | c) | z
  · cases c with
    | base x => rcases x with _ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> infer_instance
    | _ => infer_instance
  · cases c with
    | base x => cases x <;> infer_instance
    | _ => infer_instance
  · exact OnBytes.Seal.countable_below (G := G) (.inr z)
theorem shutting : Shutting := fun G B M tame => by
  have := countable_below (G := G)
  refine on_le_budget _ bad 0 (fun g n s t => n = 0 ∧ ∃ h, t = { s with held := h } ∧ Summed g s h) (fun g F F' u => ?_) ?_ ?_ B fun _ => tame.narrow
  · exact (mean_draw ..).trans_le (le_of_le_of_eq (avg_le_avg fun K _ => (avg_pure ..).trans_le ((u _ _ _ ⟨rfl, [], rfl, kept_init K, fun _ => rfl, nofun⟩).trans_eq
      (avg_pure ..).symm)) (mean_draw g (unif (Keys G)) (fun K => .ret ((), ({ keys := K, learnt := RealKem.known G } : Mid G))) F').symm)
  swap
  · rintro g n a s _ ⟨-, h, rfl, -⟩
    exact le_of_eq (congrArg (fun b => (PMF.pure (a && b) : PMF Bool) true) (decide_eq_decide.2 ⟨fun u _ => u, fun u => u rfl⟩))
  rintro g n x s _ F F' ⟨e, h, rfl, r⟩ u
  obtain ⟨rfl, b⟩ := Nat.add_eq_zero_iff.1 e
  have same {p q : Low G x.Ans} (e : fixed g p = fixed g q) :
      avg (fixed g ((·, s) <$> p)) F ≤ avg (fixed g ((·, { s with held := h }) <$> q)) F' := by
    rw [Sessions.mean_map, Sessions.mean_map, e]; exact avg_le_avg fun a _ => u _ _ _ ⟨rfl, h, rfl, r⟩
  by_cases f : flat x
  · rw [flat_soft f, show mid true true true false x s = _ from flat_eq f true true s s.formed s.fresh s.held,
      show mid true true true false x { s with held := h } = _ from flat_eq f true true s s.formed s.fresh h, Sessions.mean_map, Sessions.mean_map]
    exact avg_le_avg fun a _ => u _ _ _ ⟨rfl, h, rfl, ⟨r.1.1, r.1.2, r.1.3, r.1.4, r.1.5⟩, r.2, r.3⟩
  rcases not_flat f with ⟨x, rfl⟩ | ⟨i, κ, ⟨x, rfl⟩ | ⟨l, v, S, last, m, rfl⟩ | ⟨v, S, y, rfl⟩ | ⟨v, j, y, rfl⟩⟩
  · exact same (ask_eq r x)
  · show avg (fixed g (_ <$> _)) F ≤ avg (fixed g (_ <$> _)) F'
    rw [Sessions.mean_map, Sessions.mean_map, ask_eq r]; exact avg_le_avg fun a _ => u _ _ _ ⟨rfl, h, rfl, r⟩
  · have hi : i ∉ G.corrupt := fun c => by simp [bad, c] at b
    show avg (fixed g (if _ then _ else _)) F ≤ avg (fixed g (if _ then _ else _)) F'
    by_cases ag : s.Agrees l v S i κ
    · obtain ⟨y, s', h', r', e₁, e₂⟩ := close_sim r hi ag last m
      refine le_of_le_of_eq ?_ (congrArg (fun p => avg (fixed g p) F') (if_neg fun w => w.2 ag).symm)
      rw [if_neg (not_or.2 ⟨hi, not_not.2 ag⟩), e₁, e₂, avg_pure, avg_pure]
      exact u _ _ _ ⟨rfl, h', rfl, r'⟩
    · refine le_of_le_of_eq ?_ (congrArg (fun p => avg (fixed g p) F') (if_pos ⟨rfl, ag⟩).symm)
      rw [if_pos (.inr ag)]
      exact (avg_pure ..).trans_le ((u _ _ _ ⟨rfl, h, rfl, r⟩).trans_eq (avg_pure ..).symm)
  · refine (same (q := if s.formed.lookup (.view, v, i) ≠ some (S, κ) ∨ ¬ s.Out .view v S i κ then pure false else
      (fun w => decide (y = w)) <$> sumAt s .view v S i κ) (congrArg _ (by rw [spy]; simp))).trans (le_of_eq (congrArg (fun p => avg (fixed g p) F') ?_))
    simp only [mid, Mid.wish, Mid.want, true_and]
    refine (apply_ite ..).trans (if_congr Iff.rfl rfl ?_)
    rw [sumAt, Functor.map_map, Functor.map_map]; rfl
  · by_cases c : ¬ (∃ S ∈ s.formed.lookup (.view, v, i), j ∈ S.1.erase i ∧ S.2 = κ) ∨ j ∉ G.corrupt ∧ ¬ s.Met .view v j i (κ j)
    · exact (same (q := pure false) (congrArg _ (if_pos (c.imp id fun w => ⟨nofun, w⟩)))).trans
        (le_of_eq (congrArg (fun p => avg (fixed g p) F') (if_pos (c.imp (⟨rfl, ·⟩) (⟨rfl, ·⟩))).symm))
    · refine (same (q := (fun w => decide (y = w)) <$> s.mark i κ .view j false v) (congrArg _ (if_neg fun w => c (w.imp id (·.2))))).trans
        (le_of_eq (congrArg (fun p => avg (fixed g p) F') (Eq.trans ?_ (if_neg fun w => c (w.imp (·.2) (·.2))).symm)))
      rw [Functor.map_map]; rfl
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Seal.Wider
