import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.SealsHosts
/-! # A tag that has not left is read by no call, so a point under it is named by chance alone -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Seal.Wider
set_option linter.unusedSectionVars false
variable [RealKem.Data]
open Classical Function Common Common.Hop MoulinMajority.Linking.Guess MoulinHelped.Sealed.OnBytes.Seal
open Moulin.Proof.Box (Ora)
open scoped ENNReal
open MoulinMajority
open MoulinHelped.Sessions (avg_swap pairOf)
variable {G : Setup} {α β A : Type} {s : Mid G} {l : Label} {v : Dig} {i j : Party G} {S : Finset (Party G)} {κ : Ring G} {out : Bool}

theorem only_mark {P : Spots G → Prop} (h : j ∉ G.corrupt → P (.inl (.inr (.mark (κ j) l (ends i j out).1 (ends i j out).2 (nums (κ j) κ.new (ends i j out).1 (ends i j out).2) v)))) (h' : ∀ z, Plain z → P z) :
    Only P (s.mark i κ l j out v) := by
  by_cases c : j ∈ G.corrupt
  · exact only_mono (mark_bad c).1 h'
  · rw [mark_good c]; exact ⟨h c, fun _ => trivial⟩
theorem sum_guess (hj : j ∉ G.corrupt) : ∀ (q : List (Party G)) (φ : Mark → Bool) T, q.Nodup → j ∈ q → Rare φ →
    T (.inl (.inr (.mark (κ j) l j i (nums (κ j) κ.new j i) v))) = none → lazy (RealKem.belowLaw G) ((fun r => φ (total r)) <$> q.mapM fun k => s.mark i κ l k false v) T true ≤ μ := by
  intro q
  have pl {k} (z : Spots G) (p : Plain z) : z ≠ .inl (.inr (.mark (κ k) l k i (nums (κ k) κ.new k i) v)) := by rintro rfl; exact p
  have ne {a k : Party G} (u : (.inl (.inr (.mark (κ a) l (ends i a false).1 (ends i a false).2 (nums (κ a) κ.new (ends i a false).1 (ends i a false).2) v)) : Spots G) = .inl (.inr (.mark (κ k) l k i (nums (κ k) κ.new k i) v))) : a = k :=
    (Extra.mark.inj (Sum.inr.inj (Sum.inl.inj u))).2.2.1
  induction q with
  | nil => exact fun _ _ _ m => nomatch m
  | cons k q ih =>
    intro φ T nd m rare e
    have eq : ((fun r => φ (total r)) <$> (k :: q).mapM fun k => s.mark i κ l k false v) = s.mark i κ l k false v >>= fun a =>
        (fun r => φ (fun n => a n ^^^ total r n)) <$> q.mapM fun k => s.mark i κ l k false v := by
      rw [List.mapM_cons]; simp only [_root_.map_bind, map_pure, bind_pure_comp, Functor.map_map]; rfl
    rw [eq]
    by_cases c : k = j
    · subst c
      have off : Only (· ≠ .inl (.inr (.mark (κ k) l k i (nums (κ k) κ.new k i) v))) (q.mapM fun k => s.mark i κ l k false v) :=
        only_mapM fun a ma => only_mark (fun _ u => (List.nodup_cons.1 nd).1 (ne u ▸ ma)) pl
      rw [mark_good hj]
      refine (lazy_new (ν := RealKem.belowLaw G) (z := .inl (.inr (.mark (κ k) l k i (nums (κ k) κ.new k i) v))) _ e).trans_le ?_
      show avg (unif Mark) (fun a => lazy (RealKem.belowLaw G) ((fun r => φ fun n => a n ^^^ total r n) <$> q.mapM fun k => s.mark i κ l k false v)
        (put T (.inl (.inr (.mark (κ k) l k i (nums (κ k) κ.new k i) v))) a) true) ≤ _
      simp only [lazy_map, lazy_off off, true_avg]
      refine (avg_swap (unif Mark) _ _).trans_le ((avg_le_avg fun r _ => rare _ (xor_right (total r))).trans_eq (avg_const ..))
    · have mq := (List.mem_cons.1 m).resolve_left (Ne.symm c)
      refine (Obeys.any (P := (· ≠ .inl (.inr (.mark (κ j) l j i (nums (κ j) κ.new j i) v)))) (L := fun _ => True) (only_mark (fun _ u => c (ne u)) pl) fun _ => trivial).le
        (fun a T _ u => ih (fun b => φ fun n => a n ^^^ b n) T (List.nodup_cons.1 nd).2 mq (fun g ig => rare _ ((xor_left a).comp ig))
          (of_not_not fun w => u _ w rfl)) T fun z w u => w (u ▸ e)

/-- The cell is no tag, or its tag has left. -/
def Left (s : Mid G) (z : Spots G) : Prop := ∀ h n l j i v, z = .inl (.inr (.mark h l j i n v)) → s.Met l v j i h
theorem left_plain (z : Spots G) (p : Plain z) : Left s z := fun _ _ _ _ _ _ e => by subst e; exact p.elim
theorem left_mark (h : j ∉ G.corrupt → s.Met l v (ends i j out).1 (ends i j out).2 (κ j)) {t : Mid G} : Only (Left s) (t.mark i κ l j out v) :=
  only_mark (fun u _ _ _ _ _ _ e => by cases e; exact h u) left_plain
theorem left_sum (h : s.Out l v S i κ) {t : Mid G} : Only (Left s) (sumAt t l v S i κ) :=
  Only.map _ (only_mapM fun j m => left_mark fun u => h j (Finset.mem_sdiff.2 ⟨mem_others.1 m, u⟩))
theorem left_look {c : Cell G} : Only (Left s) (look c) := ⟨nofun, fun _ => trivial⟩
theorem left_spy (p : Probe G) : Only (Left s) (spy false s p) := by
  rcases p with x | z | x | ⟨i, κ, v, S, y⟩ | ⟨i, κ, v, j, y⟩
  · cases x with
    | cover l y v n =>
      rw [spy]; cases s.who v n; · exact left_look
      rw [Option.elim_some, spyCover]; split
      · split
        · rename_i c
          refine (left_sum (c.resolve_left nofun)).bind fun _ => ?_
          split; exacts [trivial, left_look]
        · exact left_look
      · exact left_look
    | markHash v m n y =>
      rw [spy]; generalize Option.bind _ _ = o; cases o; · exact left_look
      rw [Option.elim_some, spyHash]; split
      · split
        · rename_i c
          refine (left_mark fun _ => c.2.resolve_left nofun).bind fun _ => ?_
          split <;> exact left_look
        · exact left_look
      · exact left_look
    | _ => exact left_look
  · exact ⟨nofun, fun _ => trivial⟩
  · exact only_mono (plain_more s x).1 left_plain
  · rw [spy]; split
    · trivial
    · rename_i c; exact Only.map _ (left_sum (of_not_not fun u => c (.inr ⟨nofun, u⟩)))
  · rw [spy]; split
    · trivial
    · rename_i c; exact Only.map _ (left_mark fun u => of_not_not fun w => c (.inr ⟨nofun, u, w⟩))
theorem softClose_binds (last m) : softClose s i κ l v S last m = ((others S i).mapM fun j => s.mark i κ l j true v) >>= fun give =>
    (if s.Gave l v i then pure s else formedBy s l v S i κ <$> (if news s l v S i κ ≠ [] then
      (fun c => [((l, v, i), 0, shifted c (List.replicate 48 0 ++ m))]) <$> look (.cover l v i) else pure [])) >>= fun s =>
    (if last then (others S i).mapM fun j => if (v, j, i) ∈ s.fresh then look (.markHash v j i) else
      s.mark i κ l j false v >>= fun y => look (.base (.markHash v (number κ.new j) (number κ.new i) y)) else pure []) >>= fun hashes =>
    (s.held.lookup (l, v, i)).elim (sumAt s l v S i κ >>= fun y => look (.base (.cover l y v (number κ.new i)))) (pure ·.2) >>= fun pad =>
    pure ((give, hashes, under pad (List.replicate 48 0 ++ m)), s) := by
  unfold softClose
  refine congrArg _ (funext fun give => ?_)
  split_ifs <;> first | rfl | (refine congrArg _ (funext fun s => ?_); rfl)
theorem left_close (k : Kept s) (hi : i ∉ G.corrupt) (ag : s.Agrees l v S i κ) (last m) : let s₀ := if s.Gave l v i then s else formedBy s l v S i κ []
    Obeys (Left s₀) (fun r => Kept r.2 ∧ r.2.formed = s₀.formed) (softClose s i κ l v S last m) := by
  intro s₀
  have mine : s₀.formed.lookup (l, v, i) = some (S, κ) := by
    simp only [s₀]; split_ifs with g
    exacts [own_set ag g, formed_new]
  rw [softClose_binds]
  refine (Obeys.any (L := fun _ => True) (only_mapM fun j _ => left_mark fun _ => met_of mine j) fun _ => trivial).bind fun give _ => ?_
  refine Obeys.bind (L := fun t => Kept t ∧ t.formed = s₀.formed) ?_ fun t ⟨kt, e⟩ => ?_
  · simp only [s₀]; split_ifs with g c
    · exact ⟨k, rfl⟩
    · exact .map (.map (.any left_look fun _ => ⟨k.formed hi ag g (by rw [if_neg c]; exact ⟨_, rfl⟩), rfl⟩))
    · exact ⟨k.formed hi ag g (by rw [if_pos (of_not_not c)]), rfl⟩
  have met {l v j i h} : t.Met l v j i h → s₀.Met l v j i h := by unfold Mid.Met; rw [e]; exact id
  rw [← e] at mine
  refine (Obeys.any (L := fun _ => True) ?_ fun _ => trivial).bind fun hashes _ => (Obeys.any (L := fun _ => True) ?_ fun _ => trivial).bind fun _ _ => ⟨kt, e⟩
  · split_ifs
    swap; · trivial
    refine only_mapM fun j mj => ?_
    split_ifs with c
    · exact left_look
    · exact (left_mark fun u => met ((kt.old _ _ _ _ mine j mj u).resolve_right c)).bind fun _ => left_look
  · cases h : t.held.lookup (l, v, i) with
    | some z => trivial
    | none =>
      refine (left_sum fun j mj => met ((kt.old _ _ _ _ mine j (mem_others.2 (Finset.mem_sdiff.1 mj).1) (Finset.mem_sdiff.1 mj).2).resolve_right fun f => ?_)).bind
        fun _ => left_look
      obtain ⟨-, l', S', e', -, u⟩ := kt.fresh _ _ _ f
      rw [(kt.same mine e').1, h] at u; cases u
theorem left_soft (k : Kept s) (x : Svc G) : ∃ s₀ : Mid G, (∀ l v j i h, s.Met l v j i h → s₀.Met l v j i h) ∧
    Obeys (Left s₀) (fun r => Kept r.2 ∧ r.2.formed = s₀.formed) (soft false x s) := by
  have see (p : Probe G) : Obeys (Left s) (fun r : p.Ans × Mid G => Kept r.2 ∧ r.2.formed = s.formed) ((·, s) <$> spy false s p) :=
    .map (.any (left_spy p) fun _ => ⟨k, rfl⟩)
  by_cases f : flat x
  · refine ⟨s, fun _ _ _ _ _ => id, ?_⟩
    rw [flat_soft f, show mid true true true false x s = _ from flat_eq f true true s s.formed s.fresh s.held]
    exact .map (.any (only_mono (flat_only f ..) left_plain) fun _ => ⟨⟨k.1, k.2, k.3, k.4, k.5⟩, rfl⟩)
  rcases not_flat f with ⟨x, rfl⟩ | ⟨i, κ, ⟨x, rfl⟩ | ⟨l, v, S, last, m, rfl⟩ | ⟨v, S, y, rfl⟩ | ⟨v, j, y, rfl⟩⟩
  · exact ⟨s, fun _ _ _ _ _ => id, see (.point x)⟩
  · exact ⟨s, fun _ _ _ _ _ => id, .map (.any (left_spy (.point (spot i κ x))) fun _ => ⟨k, rfl⟩)⟩
  · simp only [soft]; split_ifs with c
    · exact ⟨s, fun _ _ _ _ _ => id, k, rfl⟩
    · refine ⟨_, fun _ _ _ _ _ g => ?_, left_close k (fun u => c (.inl u)) (of_not_not fun u => c (.inr u)) last m⟩
      split_ifs with a; exacts [g, met_up a g]
  · exact ⟨s, fun _ _ _ _ _ => id, see (.due i κ v S y)⟩
  · exact ⟨s, fun _ _ _ _ _ => id, see (.expects i κ v j y)⟩
theorem struck_le (k : Kept s) (p : Probe G) (T) (h : ∀ z, T z ≠ none → Left s z) : lazy (RealKem.belowLaw G) (struck s p) T true ≤ μ := by
  have no : lazy (RealKem.belowLaw G) (pure false : Low G Bool) T true ≤ μ := by simp [lazy_pure]
  have sum {l v S i κ} (y : Mark) (u : ¬ s.Out l v S i κ) : lazy (RealKem.belowLaw G) ((fun w => decide (y = w)) <$> sumAt s l v S i κ) T true ≤ μ := by
    simp only [Mid.Out, not_forall] at u
    obtain ⟨j, m, g⟩ := u
    rw [sumAt, Functor.map_map]
    exact sum_guess (Finset.mem_sdiff.1 m).2 _ _ T (nodup_others ..) (mem_others.2 (Finset.mem_sdiff.1 m).1) (rare_eq y)
      (of_not_not fun w => g (h _ w _ _ _ _ _ _ rfl))
  have one {l v j i κ} (y : Mark) (hj : j ∉ G.corrupt) (g : ¬ s.Met l v j i (κ j)) :
      lazy (RealKem.belowLaw G) ((fun w => decide (y = w)) <$> s.mark i κ l j false v) T true ≤ μ := by
    rw [mark_good hj]
    refine (lazy_new (ν := RealKem.belowLaw G) (z := .inl (.inr (.mark (κ j) l j i (nums (κ j) κ.new j i) v))) _ (of_not_not fun w => g (h _ w _ _ _ _ _ _ rfl))).trans_le
      (le_of_eq_of_le (congrArg _ (funext fun w => ?_)) (guess injective_id y))
    show (PMF.pure (decide (y = w)) : PMF Bool) true = indB (decide (y = w))
    cases decide (y = w) <;> simp [indB]
  rcases p with x | z | x | ⟨i, κ, v, S, y⟩ | ⟨i, κ, v, j, y⟩
  · cases x with
    | cover l y v n =>
      rw [struck]; cases s.who v n; · exact no
      rw [Option.elim_some, struckCover]; split
      · split_ifs with c
        exacts [no, sum y c]
      · exact no
    | markHash v m n y =>
      rw [struck]; generalize Option.bind _ _ = o; cases o; · exact no
      rw [Option.elim_some, struckHash]; split
      · split_ifs with c
        exacts [one y (k.fresh _ _ _ c.1).1 c.2, no]
      · exact no
    | _ => exact no
  · exact no
  · exact no
  · simp only [struck]; split_ifs with c
    exacts [sum y c.2, no]
  · simp only [struck]; split_ifs with c
    exacts [one y c.2.1 c.2.2, no]
theorem hidden : Hide.Hidden (hider G) (1 / 2 ^ 384) := fun P => by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have all (P : Hide.Player (Svc.Ans (G := G)) (Probe.Ans (G := G)) (Option (Probe G))) : ∀ (s : Mid G) T, Kept s → (∀ z, T z ≠ none → Left s z) →
      lazy (RealKem.belowLaw G) (P.serve ((hider G).answer false) s >>= fun r => r.1.elim (pure false) (struck r.2)) T true ≤ μ := by
    induction P with
    | ret o =>
      intro s T k h
      cases o with
      | none => show lazy (RealKem.belowLaw G) (pure false : Low G Bool) T true ≤ μ; simp [lazy_pure]
      | some p => exact struck_le k p T h
    | draw q f ih => exact fun s T k h => (lazy_drawn q _ T).trans_le ((avg_le_avg fun b _ => ih b s T k h).trans_eq (avg_const ..))
    | ask x f ih =>
      intro s T k h
      have : ∃ s₀ : Mid G, (∀ l v j i h, s.Met l v j i h → s₀.Met l v j i h) ∧
          Obeys (Left s₀) (fun r => Kept r.2 ∧ r.2.formed = s₀.formed) ((hider G).answer false x s) := by
        rcases x with x | p | p
        · exact left_soft k x
        all_goals exact ⟨s, fun _ _ _ _ _ => id, .map (.any (left_spy p) fun _ => ⟨k, rfl⟩)⟩
      obtain ⟨s₀, up, ob⟩ := this
      refine (congrArg (fun u => lazy (RealKem.belowLaw G) u T true) (then_assoc ((hider G).answer false x s) _ _)).trans_le
        (ob.le (fun r T ⟨kr, e⟩ u => ih r.1 r.2 T kr fun z w a n l j i v c => ?_) T fun z w a n l j i v c => up _ _ _ _ _ (h z w a n l j i v c))
      have := u z w a n l j i v c
      unfold Mid.Met at this ⊢; rwa [e]
  exact (lazy_drawn _ _ _).trans_le ((avg_le_avg fun K _ => all P _ _ (kept_init K) fun _ u => (u rfl).elim).trans_eq (avg_const ..))

/-! ## At a fixed table -/
theorem quiet_mark : NoDraw (s.mark i κ l j out v) := by
  by_cases c : j ∈ G.corrupt
  · exact (mark_bad c).2
  · rw [mark_good c]; exact fun _ => trivial
section
variable (g : (z : Spots G) → Below G z)
theorem fixed_quiet {p : Low G α} (h : NoDraw p) : ∃ a, fixed g p = .pure a := by
  induction p with
  | ret a => exact ⟨a, rfl⟩
  | draw => exact h.elim
  | ask z k ih => exact ih _ (h _)
def markOf (K : Keys G) (i : Party G) (κ : Ring G) (l : Label) (j : Party G) (out : Bool) (v : Dig) : Mark :=
  (fixed_quiet g (quiet_mark (s := { keys := K, learnt := RealKem.known G }) (l := l) (v := v) (i := i) (j := j) (κ := κ) (out := out))).choose
theorem fixed_mark : fixed g (s.mark i κ l j out v) = .pure (markOf g s.keys i κ l j out v) :=
  (fixed_quiet g (quiet_mark (s := { keys := s.keys }))).choose_spec
theorem fixed_mapM {f : A → Low G α} {u : A → α} {q : List A} (h : ∀ a ∈ q, fixed g (f a) = .pure (u a)) : fixed g (q.mapM f) = .pure (q.map u) := by
  induction q with
  | nil => rfl
  | cons a q ih => rw [List.mapM_cons, fixed_bind, h a (.head _), PMF.pure_bind, fixed_bind, ih fun a m => h a (.tail _ m), PMF.pure_bind]; rfl
def sumOf (K : Keys G) (l : Label) (v : Dig) (S : Finset (Party G)) (i : Party G) (κ : Ring G) : Mark := total ((others S i).map fun j => markOf g K i κ l j false v)
theorem fixed_sum : fixed g (sumAt s l v S i κ) = .pure (sumOf g s.keys l v S i κ) := by
  rw [sumAt, fixed_map, fixed_mapM g fun _ _ => fixed_mark g, PMF.pure_map]; rfl
end
theorem quiet_sum : NoDraw (sumAt s l v S i κ) := by
  refine noDraw_bind ?_ fun _ => trivial
  induction others S i with
  | nil => trivial
  | cons a q ih => rw [List.mapM_cons]; exact noDraw_bind quiet_mark fun _ => noDraw_bind ih fun _ => trivial
theorem hider_ok : (hider G).Ok := by
  refine ⟨fun b (s : Mid G) p => ?_, fun (s : Mid G) p => ?_, fun g (s : Mid G) p e => ?_⟩
  · show NoDraw (spy b s p)
    rcases p with x | z | x | ⟨i, κ, v, S, y⟩ | ⟨i, κ, v, j, y⟩
    · cases x with
      | cover l y v n =>
        rw [spy]; cases s.who v n; · exact fun _ => trivial
        rw [Option.elim_some, spyCover]; split
        · split
          · refine noDraw_bind quiet_sum fun _ => ?_
            split; exacts [trivial, fun _ => trivial]
          · exact fun _ => trivial
        · exact fun _ => trivial
      | markHash v m n y =>
        rw [spy]; generalize Option.bind _ _ = o; cases o; · exact fun _ => trivial
        rw [Option.elim_some, spyHash]; split
        · split
          · refine noDraw_bind quiet_mark fun _ => ?_
            split <;> exact fun _ => trivial
          · exact fun _ => trivial
        · exact fun _ => trivial
      | _ => exact fun _ => trivial
    · exact fun _ => trivial
    · exact (plain_more s x).2
    · rw [spy]; split; exacts [trivial, noDraw_bind quiet_sum fun _ => trivial]
    · rw [spy]; split; exacts [trivial, noDraw_bind quiet_mark fun _ => trivial]
  · show NoDraw (struck s p)
    rcases p with x | z | x | ⟨i, κ, v, S, y⟩ | ⟨i, κ, v, j, y⟩
    · cases x with
      | cover l y v n =>
        rw [struck]; cases s.who v n; · trivial
        rw [Option.elim_some, struckCover]; split
        · split; exacts [trivial, noDraw_bind quiet_sum fun _ => trivial]
        · trivial
      | markHash v m n y =>
        rw [struck]; generalize Option.bind _ _ = o; cases o; · trivial
        rw [Option.elim_some, struckHash]; split
        · split; exacts [noDraw_bind quiet_mark fun _ => trivial, trivial]
        · trivial
      | _ => trivial
    · trivial
    · trivial
    · rw [struck]; split; exacts [noDraw_bind quiet_sum fun _ => trivial, trivial]
    · rw [struck]; split; exacts [noDraw_bind quiet_mark fun _ => trivial, trivial]
  · change fixed g (struck s p) = _ at e
    show fixed g (spy true s p) = fixed g (spy false s p)
    rcases p with x | z | x | ⟨i, κ, v, S, y⟩ | ⟨i, κ, v, j, y⟩
    · cases x with
      | cover l y v n =>
        rw [struck] at e; rw [spy, spy]
        generalize s.who v n = o at e ⊢; rcases o with _ | i; · rfl
        rw [Option.elim_some, struckCover] at e; rw [Option.elim_some, Option.elim_some, spyCover, spyCover]
        split
        · rename_i z S e₁ e₂
          simp only [e₁, e₂] at e
          by_cases c : s.Out l v S.1 i S.2
          · rw [if_pos (.inr c), if_pos (.inr c)]
          · rw [if_neg c, fixed_map, fixed_sum, PMF.pure_map] at e
            rw [if_pos (.inl rfl), if_neg (by simp [c]), fixed_bind, fixed_sum, PMF.pure_bind, if_neg (pure_false e)]
        · rfl
      | markHash v m n y =>
        rw [struck] at e; rw [spy, spy]
        generalize Option.bind (s.who v m) _ = o at e ⊢; rcases o with _ | ⟨j, i⟩; · rfl
        rw [Option.elim_some, struckHash] at e; rw [Option.elim_some, Option.elim_some, spyHash, spyHash]
        split
        · rename_i z e₁
          simp only [e₁] at e
          by_cases f : (v, j, i) ∈ s.fresh
          swap; · rw [if_neg fun u => f u.1, if_neg fun u => f u.1]
          by_cases c : s.Met z.1.1 v j i (z.2.2 j)
          · rw [if_pos ⟨f, .inr c⟩, if_pos ⟨f, .inr c⟩]
          · rw [if_pos ⟨f, c⟩, fixed_map, fixed_mark, PMF.pure_map] at e
            rw [if_pos ⟨f, .inl rfl⟩, if_neg (by simp [c]), fixed_bind, fixed_mark, PMF.pure_bind, if_neg (pure_false e)]
        · rfl
      | _ => rfl
    · rfl
    · rfl
    · rw [struck] at e; rw [spy, spy]
      by_cases f : s.formed.lookup (.view, v, i) = some (S, κ)
      swap; · rw [if_pos (.inl f), if_pos (.inl f)]
      by_cases c : s.Out .view v S i κ
      · rw [if_neg (by simp [f, c]), if_neg (by simp [f, c])]
      · rw [if_pos ⟨f, c⟩] at e; rw [if_neg (by simp [f]), e, if_pos (.inr ⟨nofun, c⟩)]; rfl
    · rw [struck] at e; rw [spy, spy]
      by_cases f : ∃ S ∈ s.formed.lookup (.view, v, i), j ∈ S.1.erase i ∧ S.2 = κ
      swap; · rw [if_pos (.inl f), if_pos (.inl f)]
      by_cases c : j ∉ G.corrupt ∧ ¬ s.Met .view v j i (κ j)
      · rw [if_pos ⟨f, c⟩] at e; rw [if_neg (not_or.2 ⟨not_not.2 f, fun u => u.1 rfl⟩), e, if_pos (.inr ⟨nofun, c⟩)]; rfl
      · rw [if_neg (not_or.2 ⟨not_not.2 f, fun u => u.1 rfl⟩), if_neg (not_or.2 ⟨not_not.2 f, fun u => c u.2⟩)]
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Seal.Wider
