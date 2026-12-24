import MoulinMajority.Sealed.Adaptive.Moves.Proof.SealsHiding
/-! # Tags that are read late or early give the same answers -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Seal
open Classical Function Common Common.Hop MoulinMajority.Linking.Guess MoulinMajority.Adaptive.Sealed.OnBytes.Seal
open MoulinMajority.Adaptive.Sessions (pairOf)
open Moulin.Proof.Box (Ora)
open scoped ENNReal
open MoulinMajority.Sessions (on_le_budget mean_draw)
variable {G : Setup} {W : Gear G} (g : (z : Spots G) → Below G z) {s t : Mid G} {l : Label} {v : Dig} {i j : Party G} {S : Finset (Party G)} {κ : Ring G}

/-- The list h holds the same streams, with the sums of the expected tags. -/
structure Summed (W : Gear G) (s : Mid G) (h : Pads G) : Prop where
  kept : Kept s
  pads : ∀ k, (s.held.lookup k).map (·.2) = (h.lookup k).map (·.2)
  sums : ∀ l v i z S, h.lookup (l, v, i) = some z → s.formed.lookup (l, v, i) = some S → z.1 = sumOf g W s.toChest l v S.1 i S.2
variable {g} {h : Pads G}
theorem gives_fixed {α : Type} {a : α} {p : Low G α} (u : Gives (fun z => some (g z)) a p) : fixed g p = .pure a := by
  induction p with
  | ret b => cases u; rfl
  | draw => exact u.elim
  | ask z k ih => obtain ⟨_, e, w⟩ := u; cases e; exact ih _ w
theorem walks_fixed {α : Type} {p : Low G α} : ∀ a ∈ (fixed g p).support, Walks (fun z => some (g z)) a p := by
  induction p with
  | ret a => exact fun b m => ((PMF.mem_support_pure_iff ..).1 m).symm
  | draw q k ih => exact fun b m => let ⟨c, _, w⟩ := (PMF.mem_support_bind_iff ..).1 m; ⟨c, ih c b w⟩
  | ask z k ih => exact fun b m => ⟨_, rfl, ih _ b m⟩
theorem Summed.after (r : Summed g W s h) (a : After s t) (u : Steady (fun z => some (g z)) s.toChest t.toChest) : Summed g W t h := by
  refine ⟨r.kept.after a, by rw [a.held]; exact r.pads, fun l v i z S e f => ?_⟩
  rw [a.formed] at f
  refine (r.sums _ _ _ _ _ e f).trans (congrArg total (List.map_congr_left fun j m => ?_))
  have := gives_fixed (tag_lasts a.grows u ((r.kept.fine _ (lookup_mem f)).2 j m) ((walks_fixed (p := tagOf W s.toChest i S.2 l j false v) _
    (by rw [fixed_mark]; exact (PMF.mem_support_pure_iff ..).2 rfl)).gives quiet_tag))
  rw [fixed_mark] at this
  exact (PMF.mem_support_pure_iff ..).1 (this ▸ (PMF.mem_support_pure_iff ..).2 rfl)
theorem ask_eq (r : Summed g W s h) (x : Spot G) : fixed g (glance W false s x) = fixed g (@Mid.answer G W { s with held := h } (now s) true true x) := by
  by_cases c : sealed x
  swap; · rw [glance_plain _ _ (eq_false_of_ne_true c), @answer_plain G W (now s) _ _ _ (eq_false_of_ne_true c)]
  cases x with
  | cover l y v n =>
    rw [glance]; simp only [Mid.answer, Chest.ask, Vault.ask]
    rw [show Mid.who { s with held := h } v n = s.who v n from rfl]
    rcases s.who v n with _ | i; · rfl
    have p := r.pads (l, v, i)
    rw [Option.elim_some, glanceCover, Option.bind_some, Option.bind_some]
    cases e : s.held.lookup (l, v, i) <;> cases e' : h.lookup (l, v, i) <;> rw [e, e'] at p <;> try cases p
    rename_i z z'
    cases f : s.formed.lookup (l, v, i) with
    | none => rfl
    | some S =>
      have u := r.sums _ _ _ _ _ e' f
      show fixed g (if _ then _ else _) = fixed g (if _ then _ else _)
      by_cases c : i ∈ gone s ∨ Whole s l v S.1 i S.2
      · refine (congrArg (fixed g) (if_pos (.inr c))).trans ?_
        rw [fixed_bind, fixed_sum, PMF.pure_bind, ← u]
        by_cases a : y = z'.1
        · exact (congrArg (fixed g) ((if_pos a).trans (congrArg _ (Option.some.inj p)))).trans (congrArg (fixed g) (if_pos ⟨trivial, a.symm, c⟩).symm)
        · exact (congrArg (fixed g) (if_neg a)).trans (congrArg (fixed g) (if_neg fun w => a w.2.1.symm).symm)
      · exact (congrArg (fixed g) (if_neg (not_or.2 ⟨nofun, c⟩))).trans (congrArg (fixed g) (if_neg fun w => c w.2.2).symm)
  | markHash v m n y =>
    rw [glance, whose]; simp only [Mid.answer, Chest.ask, Vault.ask]
    rw [show Mid.who { s with held := h } v n = s.who v n from rfl, show Mid.who { s with held := h } v m = s.who v m from rfl]
    rcases s.who v m with _ | j; · rfl
    rcases s.who v n with _ | i; · rfl
    rw [Option.bind_some, Option.bind_some, Option.map_some, Option.elim_some, glanceHash]
    dsimp only
    cases e : s.formed.find? (fun z => z.1.2 = (v, i)) with
    | none => rfl
    | some z =>
      obtain ⟨⟨l', v', i'⟩, y'⟩ := z
      have := List.find?_some e
      obtain ⟨rfl, rfl⟩ : v' = v ∧ i' = i := Prod.mk.inj (of_decide_eq_true this)
      exact congrArg (fixed g) (if_congr ⟨fun w => ⟨trivial, w.1, w.2.resolve_left nofun⟩, fun w => ⟨w.2.1, .inr w.2.2⟩⟩ rfl rfl)
  | _ => cases c
theorem close_sim (r : Summed g W s h) (ag : Fine s l v S i κ) (last m) : ∃ y s' h', Summed g W s' h' ∧
    fixed g (softClose W s i κ l v S last m) = .pure (y, s') ∧
    fixed g (@Mid.close G W { s with held := h } (now { s with held := h }) true i κ l v S last m) = .pure (y, { s' with held := h' }) := by
  obtain ⟨s', h', r', e₁, e₂, ks, fm⟩ : ∃ s' h', Summed g W s' h' ∧
      fixed g (if s.Gave l v i then pure s else formedBy s l v S i κ <$> (if news s l v S i κ ≠ [] then
        (fun c => [((l, v, i), 0, shifted c (List.replicate 48 0 ++ m))]) <$> look (.cover l v i) else pure [])) = .pure s' ∧
      fixed g (if s.Gave l v i then pure { s with held := h } else formedBy { s with held := h } l v S i κ <$> (if true ∧ news s l v S i κ ≠ [] then
        (fun c => [((l, v, i), sumOf g W s.toChest l v S i κ, shifted c (List.replicate 48 0 ++ m))]) <$> look (.cover l v i) else pure [])) =
        .pure { s' with held := h' } ∧ s'.toChest = s.toChest ∧ s'.formed.lookup (l, v, i) = some (S, κ) := by
    have old {l' v' i' z S' held} (c : ¬ s.Gave l v i) (e : h.lookup (l', v', i') = some z) (f : (formedBy s l v S i κ held).formed.lookup (l', v', i') = some S') :
        z.1 = sumOf g W s.toChest l' v' S'.1 i' S'.2 := by
      rw [formedBy_lookup] at f
      split_ifs at f with a
      · cases a
        have := r.pads (l, v, i); rw [e] at this
        exact (c (r.kept.held _ _ _ (by cases w : s.held.lookup (l, v, i) <;> simp_all))).elim
      · exact r.sums _ _ _ _ _ e f
    simp only [true_and]
    split_ifs with c n
    · exact ⟨s, h, r, rfl, rfl, rfl, own_set ag c⟩
    · refine ⟨_, (_, sumOf g W s.toChest l v S i κ, shifted (g (.inl (.inl (.cover l v i)))) (List.replicate 48 0 ++ m)) :: h,
        ⟨r.kept.formed ag c (by rw [if_neg n]; exact ⟨_, rfl⟩), fun k => ?_, fun l' v' i' z S' e f => ?_⟩, rfl, rfl, rfl, formed_new⟩
      · simp only [formedBy, List.singleton_append, List.lookup_cons]; split; exacts [rfl, r.pads k]
      · by_cases a : (l', v', i') = (l, v, i)
        · cases a; rw [formedBy_lookup, if_pos rfl] at f; cases f
          simp only [List.lookup_cons, BEq.rfl, Option.some.injEq] at e; rw [← e]; rfl
        · rw [List.lookup_cons, beq_false_of_ne a] at e; exact old c e f
    · exact ⟨formedBy s l v S i κ [], h, ⟨r.kept.formed ag c (by rw [if_pos (of_not_not n)]), r.pads, fun _ _ _ _ _ e f => old c e f⟩, rfl, rfl, rfl,
        formed_new⟩
  let hash (j : Party G) : Dig := if (v, j, i) ∈ s'.fresh then g (.inl (.inl (.markHash v j i))) else
    g (.inl (.inl (.base (.markHash v (number κ.new j) (number κ.new i) (markOf g W s.toChest i κ l j false v)))))
  let pad : Stream := (s'.held.lookup (l, v, i)).elim (g (.inl (.inl (.base (.cover l (sumOf g W s.toChest l v S i κ) v (number κ.new i)))))) (·.2)
  refine ⟨((others S i).map fun j => markOf g W s.toChest i κ l j true v, if last then (others S i).map hash else [], under pad (List.replicate 48 0 ++ m)),
    s', h', r', ?_, ?_⟩
  · rw [softClose, fixed_bind, fixed_mapM g fun _ _ => fixed_mark g, PMF.pure_bind, fixed_bind, e₁, PMF.pure_bind, softTail, fixed_bind,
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
  · rw [close_eq, fixed_bind, fixed_mapM g fun _ _ => fixed_mark g, PMF.pure_bind, fixed_bind, fixed_mapM g fun _ _ => fixed_mark g, PMF.pure_bind, fixed_bind]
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
      rw [fixed_mapM g (u := fun y => if true ∧ (v, y.1, i) ∈ s'.fresh then g (.inl (.inl (.markHash v y.1 i))) else g (.inl (.inl (.base (.markHash v (number κ.new y.1) (number κ.new i) y.2)))))
        fun y _ => by split_ifs <;> rfl, ← List.map_id (others S i), List.map_map, List.zip_map', List.map_map, List.map_map]
      simp only [true_and]; rfl
theorem countable_below : ∀ z, Countable (Below G z) := fun z => by
  rcases z with (c | c) | z
  · cases c with
    | base x | beside _ _ x => rcases x with _ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> infer_instance
    | _ => infer_instance
  · cases c with
    | base x | beside _ _ x => cases x <;> infer_instance
    | _ => infer_instance
  · exact OnBytes.Seal.countable_below (G := G) (.inr z)
theorem soft_keeps (b : Bool) (x : Svc G) (s : Mid G) (k : Tidy s.toChest) :
    Obeys (fun _ => True) (fun r => Tidy r.2.toChest ∧ (s.clashed → r.2.clashed)) (soft W b x s) := by
  by_cases f : flat x
  · rw [flat_soft f]; exact obeys_weak (flat_obeys f true k) (fun _ _ => trivial) fun _ u => ⟨u.1.tidy, u.1.clashed⟩
  have any {γ} (p : Low G γ) : Obeys (fun _ => True) (fun _ => True) p := .any (only_true p) fun _ => trivial
  rcases not_flat f with ⟨x, rfl⟩ | ⟨i, κ, ⟨x, rfl⟩ | ⟨l, v, S, last, m, rfl⟩ | ⟨v, S, y, rfl⟩ | ⟨v, j, y, rfl⟩⟩
  any_goals exact .map (.any (only_true _) fun _ => ⟨k, id⟩)
  simp only [soft]; split_ifs
  · exact ⟨k, id⟩
  refine (any _).bind fun _ _ => Obeys.bind (L := fun t : Mid G => Tidy t.toChest ∧ (s.clashed → t.clashed)) ?_ fun t e => (any _).bind fun _ _ => (any _).bind fun _ _ => e
  split_ifs
  exacts [⟨k, id⟩, .map (.any (only_true _) fun _ => ⟨k, id⟩), ⟨k, id⟩]
theorem shutting : Shutting := fun G W B => by
  have := countable_below (G := G)
  refine (le_halted (soft_keeps false) B).trans (le_trans ?_ (halted_le _ B))
  refine on_le_budget _ (fun _ => false) 0 (fun g _ s t => ∃ h, t = { s with held := h } ∧ (¬ s.clashed → Summed g W s h)) (fun g F F' u => ?_) ?_ ?_ B fun _ => calls_none _
  · refine avg_le_avg fun a m => u _ _ _ ⟨[], ?_⟩
    refine (walks_fixed a m).obeys (P := fun _ => True) (L := fun a : Unit × Mid G => a.2 = { a.2 with held := [] } ∧ (¬ a.2.clashed → Summed g W a.2 [])) fun K x => ?_
    exact ⟨rfl, fun _ => ⟨kept_start K x, fun _ => rfl, nofun⟩⟩
  swap
  · rintro g n a s _ ⟨h, rfl, -⟩
    exact le_rfl
  rintro g n x s _ F F' ⟨h, rfl, r₀⟩ u₀
  unfold halted frozen
  by_cases live : s.clashed
  · rw [if_pos live, if_pos (by exact live)]
    exact (avg_pure ..).trans_le ((u₀ _ _ _ ⟨h, rfl, r₀⟩).trans_eq (avg_pure ..).symm)
  rw [if_neg live, if_neg (by exact live)]
  have r := r₀ live
  have u (a s t) (w : ∃ h, t = { s with held := h } ∧ Summed g W s h) : F (a, s) ≤ F' (a, t) := u₀ a s t (w.imp fun _ w => ⟨w.1, fun _ => w.2⟩)
  have same {p q : Low G x.Ans} (e : fixed g p = fixed g q) :
      avg (fixed g ((·, s) <$> p)) F ≤ avg (fixed g ((·, { s with held := h }) <$> q)) F' := by
    rw [MoulinMajority.Sessions.mean_map, MoulinMajority.Sessions.mean_map, e]; exact avg_le_avg fun a _ => u _ _ _ ⟨h, rfl, r⟩
  by_cases f : flat x
  · rw [flat_soft f, wary_other (flat_other f), flat_held f true true s h, MoulinMajority.Sessions.mean_map]
    exact avg_le_avg fun a m => u₀ _ _ _ ⟨h, rfl, fun c => r.after ((walks_fixed a m).obeys (flat_obeys f true r.kept.tidy)).1
      (flat_steady f true r.kept.tidy (walks_fixed a m) c)⟩
  rcases not_flat f with ⟨x, rfl⟩ | ⟨i, κ, ⟨x, rfl⟩ | ⟨l, v, S, last, m, rfl⟩ | ⟨v, S, y, rfl⟩ | ⟨v, j, y, rfl⟩⟩
  · exact same (ask_eq r x)
  · rw [wary_other rfl, mid_want _ _ _ _ rfl]
    by_cases hi : i ∈ gone s
    · rw [if_pos (by exact hi)]; exact same (q := pure _) (congrArg _ (if_pos hi))
    · rw [if_neg (by exact hi)]
      refine (same (q := unspot i κ x <$> @Mid.answer G W { s with held := h } (now s) true true (spot i κ x))
        ((congrArg _ (if_neg hi)).trans (by rw [fixed_map, fixed_map, ask_eq r]))).trans (le_of_eq ?_)
      rw [Functor.map_map]; rfl
  · show avg (fixed g (if _ then _ else _)) F ≤ avg (fixed g (if _ then _ else _)) F'
    by_cases c : i ∈ gone s ∨ ¬ Fine s l v S i κ
    · rw [if_pos c, if_pos (by exact c)]
      exact (avg_pure ..).trans_le ((u _ _ _ ⟨h, rfl, r⟩).trans_eq (avg_pure ..).symm)
    · obtain ⟨y, s', h', r', e₁, e₂⟩ := close_sim (i := i) r (of_not_not fun w => c (.inr w)) last m
      rw [if_neg c, if_neg (by exact c), e₁, e₂, avg_pure, avg_pure]
      exact u _ _ _ ⟨h', rfl, r'⟩
  · rw [wary_other rfl, mid_want _ _ _ _ rfl]
    by_cases hi : i ∈ gone s
    · rw [if_pos (by exact hi)]; exact same (q := pure _) (congrArg _ (if_pos (.inl hi)))
    rw [if_neg (by exact hi)]
    refine (same (q := if s.formed.lookup (.view, v, i) ≠ some (S, κ) ∨ ¬ Whole s .view v S i κ then pure false else
      (fun w => decide (y = w)) <$> sumAt W s.toChest .view v S i κ) (congrArg _ (by rw [spy]; simp [hi]))).trans
      (le_of_eq (congrArg (fun p => avg (fixed g p) F') ?_))
    simp only [Mid.want, true_and]
    refine (apply_ite ..).trans (if_congr Iff.rfl rfl ?_)
    rw [sumAt, Functor.map_map, Functor.map_map]; rfl
  · rw [wary_other rfl, mid_want _ _ _ _ rfl]
    by_cases hi : i ∈ gone s
    · rw [if_pos (by exact hi)]; exact same (q := pure _) (congrArg _ (if_pos (.inl hi)))
    rw [if_neg (by exact hi)]
    by_cases c : ¬ (∃ S ∈ s.formed.lookup (.view, v, i), j ∈ S.1.erase i ∧ S.2 = κ) ∨ j ∉ gone s ∧ ¬ s.Met .view v j i (κ j)
    · exact (same (q := pure false) (congrArg _ (if_pos (.inr (c.imp id fun w => ⟨nofun, w⟩))))).trans
        (le_of_eq (congrArg (fun p => avg (fixed g p) F') (if_pos (c.imp (⟨rfl, ·⟩) (⟨rfl, ·⟩))).symm))
    · refine (same (q := (fun w => decide (y = w)) <$> tagOf W s.toChest i κ .view j false v)
        (congrArg _ (if_neg fun w => c ((w.resolve_left hi).imp id (·.2))))).trans
        (le_of_eq (congrArg (fun p => avg (fixed g p) F') (Eq.trans ?_ (if_neg fun w => c (w.imp (·.2) (·.2))).symm)))
      rw [Functor.map_map]; rfl
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Seal
