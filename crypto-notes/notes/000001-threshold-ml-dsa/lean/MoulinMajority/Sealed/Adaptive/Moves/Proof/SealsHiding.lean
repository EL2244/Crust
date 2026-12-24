import MoulinMajority.Sealed.Adaptive.Moves.Proof.SealsHosts
/-! # A tag between standing parties that has not left is read by no call, so a point under it is named by chance alone -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Seal
open Classical Function Common Common.Hop MoulinMajority.Linking.Guess MoulinMajority.Adaptive.Sealed.OnBytes.Seal
open MoulinMajority.Adaptive.Sessions (pairOf)
open Moulin.Proof.Box (Ora)
open scoped ENNReal
open MoulinMajority.Sessions (avg_swap)
variable {G : Setup} {α β A : Type} {W : Gear G} {s : Mid G} {c : Chest G} {l : Label} {v : Dig} {i j : Party G} {S : Finset (Party G)} {κ : Ring G} {out : Bool}

theorem sum_guess (t : Tidy c) (hi : i ∉ c.vault.fallen) (hj : j ∉ c.vault.fallen) : ∀ (q : List (Party G)) (φ : Mark → Bool) T, q.Nodup → j ∈ q → OnBytes.Seal.Rare φ →
    T (ownCell (κ j) κ.new l j i v) = none → lazy (belowLaw G) ((fun r => φ (total r)) <$> q.mapM fun k => tagOf W c i κ l k false v) T true ≤ μ := by
  intro q
  have apart {a : Party G} (n : a ≠ j) : Only (· ≠ ownCell (κ j) κ.new l j i v) (tagOf W c i κ l a false v) :=
    tag_reads t (by rintro _ p rfl; exact p) (fun _ _ _ _ _ _ u e => by cases e; exact u.elim hj hi)
      fun _ _ e => n (Extra.mark.inj (Sum.inr.inj (Sum.inl.inj e))).2.2.1
  induction q with
  | nil => exact fun _ _ _ m => nomatch m
  | cons k q ih =>
    intro φ T nd m rare e
    have eq : ((fun r => φ (total r)) <$> (k :: q).mapM fun k => tagOf W c i κ l k false v) = tagOf W c i κ l k false v >>= fun a =>
        (fun r => φ (fun n => a n ^^^ total r n)) <$> q.mapM fun k => tagOf W c i κ l k false v := by
      rw [List.mapM_cons]; simp only [_root_.map_bind, bind_pure_comp, Functor.map_map]; rfl
    rw [eq]
    by_cases a : k = j
    · subst a
      have off : Only (· ≠ ownCell (κ k) κ.new l k i v) (q.mapM fun k => tagOf W c i κ l k false v) :=
        only_mapM fun a ma => apart fun u => (List.nodup_cons.1 nd).1 (u ▸ ma)
      rw [tag_good t hi hj]
      refine (lazy_new (ν := belowLaw G) (z := ownCell (κ k) κ.new l k i v) _ e).trans_le ?_
      show avg (unif Mark) (fun a => lazy (belowLaw G) ((fun r => φ fun n => a n ^^^ total r n) <$> q.mapM fun k => tagOf W c i κ l k false v)
        (put T (ownCell (κ k) κ.new l k i v) a) true) ≤ _
      simp only [lazy_map, lazy_off off, OnBytes.Seal.true_avg]
      refine (avg_swap (unif Mark) _ _).trans_le ((avg_le_avg fun r _ => rare _ (xor_right (total r))).trans_eq (avg_const ..))
    · have mq := (List.mem_cons.1 m).resolve_left (Ne.symm a)
      refine (Obeys.any (P := (· ≠ ownCell (κ j) κ.new l j i v)) (L := fun _ => True) (apart a) fun _ => trivial).le
        (fun a T _ u => ih (fun b => φ fun n => a n ^^^ b n) T (List.nodup_cons.1 nd).2 mq (fun g ig => rare _ ((xor_left a).comp ig))
          (of_not_not fun w => u _ w rfl)) T fun z w u => w (u ▸ e)

/-- The cell is no tag, or its tag has left, or an end has fallen. -/
def Left (s : Mid G) (z : Spots G) : Prop := ∀ o l j i n v, z = tagCell o l j i n v → s.Met l v j i o ∨ j ∈ gone s ∨ i ∈ gone s
theorem left_plain (z : Spots G) (p : Plain z) : Left s z := fun _ _ _ _ _ _ e => by subst e; exact p.elim
theorem left_tag (k : Tidy s.toChest) (h : i ∉ gone s → j ∉ gone s → s.Met l v (ends i j out).1 (ends i j out).2 (κ j)) :
    Only (Left s) (tagOf W s.toChest i κ l j out v) := by
  refine tag_reads k left_plain (fun _ _ _ _ _ _ u _ _ _ _ _ _ e => ?_) fun a b _ _ _ _ _ _ e => ?_
  · cases e; exact .inr (u.imp mem_gone.2 mem_gone.2)
  · cases e; exact .inl (h (fun x => a (mem_gone.1 x)) fun x => b (mem_gone.1 x))
theorem left_sum (k : Tidy s.toChest) (h : i ∈ gone s ∨ Whole s l v S i κ) : Only (Left s) (sumAt W s.toChest l v S i κ) :=
  Only.map _ (only_mapM fun j m => left_tag k fun a b => h.resolve_left a j (Finset.mem_sdiff.2 ⟨mem_others.1 m, b⟩))
theorem left_look {c : Cell G} : Only (Left s) (look c) := ⟨nofun, fun _ => trivial⟩
theorem left_point (k : Tidy s.toChest) (x : Spot G) : Only (Left s) (glance W false s x) := by
  by_cases h : sealed x
  swap
  · rw [glance_plain _ _ (eq_false_of_ne_true h)]
    refine only_mono (one_seen _ (eq_false_of_ne_true h)).only.1 fun z u => u.elim (left_plain z) ?_
    rintro ⟨o, l, a, b, n, v, rfl, w⟩ _ _ _ _ _ _ e
    cases e; exact .inr ((w k).imp mem_gone.2 mem_gone.2)
  cases x with
  | cover l y v n =>
    rw [glance]; cases s.who v n; · exact left_look
    rw [Option.elim_some, glanceCover]; split
    · split
      · rename_i c
        refine (left_sum k (c.resolve_left nofun)).bind fun _ => ?_
        split; exacts [trivial, left_look]
      · exact left_look
    · exact left_look
  | markHash v m n y =>
    rw [glance]; cases whose s v m n; · exact left_look
    rw [Option.elim_some, glanceHash]; split
    · split
      · rename_i c
        refine (left_tag k fun a b => ((c.2.resolve_left nofun).resolve_right (·.elim b a) :)).bind fun _ => ?_
        split <;> exact left_look
      · exact left_look
    · exact left_look
  | _ => cases h
theorem left_spy (k : Tidy s.toChest) (p : Probe G) : Only (Left s) (spy W false s p) := by
  rcases p with x | ⟨i, κ, x⟩ | z | x | ⟨i, κ, v, S, y⟩ | ⟨i, κ, v, j, y⟩
  · exact left_point k x
  · rw [spy]; split; exacts [trivial, Only.map _ (left_point k _)]
  · exact ⟨nofun, fun _ => trivial⟩
  · exact only_mono (one_more _ x).only.1 left_plain
  · rw [spy]; split
    · trivial
    · rename_i c; exact Only.map _ (left_sum k (.inr (of_not_not fun u => c (.inr (.inr ⟨nofun, u⟩)))))
  · rw [spy]; split
    · trivial
    · rename_i c
      exact Only.map _ (left_tag k fun _ b => of_not_not fun u => c (.inr (.inr ⟨nofun, b, u⟩)))
/-- The state t knows of all that had left in s. -/
def Later (s t : Mid G) : Prop := ∀ z, Left s z → Left t z
theorem left_close (k : Kept s) (ag : Fine s l v S i κ) (last m) : let s₀ := if s.Gave l v i then s else formedBy s l v S i κ []
    Obeys (Left s₀) (fun r => Kept r.2 ∧ Later s₀ r.2) (softClose W s i κ l v S last m) := by
  intro s₀
  have mine : s₀.formed.lookup (l, v, i) = some (S, κ) := by
    simp only [s₀]; split_ifs with g
    exacts [own_set ag g, formed_new]
  have ch : s.toChest = s₀.toChest := by simp only [s₀]; split_ifs <;> rfl
  have k₀ : Tidy s₀.toChest := ch ▸ k.tidy
  unfold softClose softTail
  rw [ch]
  refine (Obeys.any (L := fun _ => True) (only_mapM fun j _ => left_tag k₀ fun _ _ => met_of mine j) fun _ => trivial).bind fun give _ => ?_
  refine Obeys.bind (L := fun t => Kept t ∧ t.formed = s₀.formed ∧ t.toChest = s₀.toChest) ?_ fun t ⟨kt, e, e'⟩ => ?_
  · simp only [s₀]; split_ifs with g c
    · exact ⟨k, rfl, rfl⟩
    · exact .map (.map (.any left_look fun _ => ⟨k.formed ag g (by rw [if_neg c]; exact ⟨_, rfl⟩), rfl, rfl⟩))
    · exact ⟨k.formed ag g (by rw [if_pos (of_not_not c)]), rfl, rfl⟩
  have met {l v j i o} : t.Met l v j i o ↔ s₀.Met l v j i o := by unfold Mid.Met; rw [e]
  have gn {j} : j ∈ gone t ↔ j ∈ gone s₀ := by rw [mem_gone, mem_gone, e']
  rw [← e] at mine
  rw [e']
  refine (Obeys.any (L := fun _ => True) ?_ fun _ => trivial).bind fun hashes _ => (Obeys.any (L := fun _ => True) ?_ fun _ => trivial).bind fun _ _ =>
    ⟨kt, fun z u o l j i n v c => (u o l j i n v c).imp met.2 (.imp gn.2 gn.2)⟩
  · split_ifs
    swap; · trivial
    refine only_mapM fun j mj => ?_
    split_ifs with c
    · exact left_look
    · exact (left_tag k₀ fun _ u => met.1 ((kt.old _ _ _ _ mine j mj fun w => u (gn.1 w)).resolve_right c)).bind fun _ => left_look
  · cases h : t.held.lookup (l, v, i) with
    | some z => trivial
    | none =>
      refine (left_sum k₀ (.inr fun j mj => met.1 ((kt.old _ _ _ _ mine j (mem_others.2 (Finset.mem_sdiff.1 mj).1)
        fun w => (Finset.mem_sdiff.1 mj).2 (gn.1 w)).resolve_right fun f => ?_))).bind fun _ => left_look
      obtain ⟨l', S', e', -, u⟩ := kt.fresh _ _ _ f
      rw [(kt.same mine e').1, h] at u; cases u
theorem left_soft (k : Kept s) (x : Svc G) : ∃ s₀ : Mid G, Later s s₀ ∧ Obeys (Left s₀) (fun r => Kept r.2 ∧ Later s₀ r.2) (soft W false x s) := by
  have see (p : Probe G) : Obeys (Left s) (fun r : p.Ans × Mid G => Kept r.2 ∧ Later s r.2) ((·, s) <$> spy W false s p) :=
    .map (.any (left_spy k.tidy p) fun _ => ⟨k, fun _ => id⟩)
  by_cases f : flat x
  · refine ⟨s, fun _ => id, ?_⟩
    rw [flat_soft f]
    exact obeys_weak (flat_obeys f true k.tidy) left_plain fun _ ⟨a, _⟩ =>
      ⟨k.after a, fun z u o l j i n v c => (u o l j i n v c).imp a.met.2 (.imp a.gone a.gone)⟩
  rcases not_flat f with ⟨x, rfl⟩ | ⟨i, κ, ⟨x, rfl⟩ | ⟨l, v, S, last, m, rfl⟩ | ⟨v, S, y, rfl⟩ | ⟨v, j, y, rfl⟩⟩
  · exact ⟨s, fun _ => id, see (.point x)⟩
  · exact ⟨s, fun _ => id, see (.pub i κ x)⟩
  · simp only [soft]; split_ifs with c
    · exact ⟨s, fun _ => id, k, fun _ => id⟩
    · refine ⟨_, fun z u o l j i n v e => ?_, left_close k (of_not_not fun u => c (.inr u)) last m⟩
      split_ifs with g; exacts [u o l j i n v e, (u o l j i n v e).imp_left (met_up g)]
  · exact ⟨s, fun _ => id, see (.due i κ v S y)⟩
  · exact ⟨s, fun _ => id, see (.expects i κ v j y)⟩
theorem struck_le (k : Tidy s.toChest) (p : Probe G) (T) (h : ∀ z, T z ≠ none → Left s z) : lazy (belowLaw G) (struck W s p) T true ≤ μ := by
  have no : lazy (belowLaw G) (pure false : Low G Bool) T true ≤ μ := by simp [lazy_pure]
  have sum {l v S i κ} (y : Mark) (hi : i ∉ gone s) (u : ¬ Whole s l v S i κ) :
      lazy (belowLaw G) ((fun w => decide (y = w)) <$> sumAt W s.toChest l v S i κ) T true ≤ μ := by
    simp only [Mid.Out, not_forall] at u
    obtain ⟨j, m, g⟩ := u
    rw [sumAt, Functor.map_map]
    exact sum_guess k (fun x => hi (mem_gone.2 x)) (fun x => (Finset.mem_sdiff.1 m).2 (mem_gone.2 x)) _ _ T (nodup_others ..)
      (mem_others.2 (Finset.mem_sdiff.1 m).1) (rare_eq y) (of_not_not fun w => (h _ w _ _ _ _ _ _ rfl).elim g (·.elim (Finset.mem_sdiff.1 m).2 hi))
  have one {l v j i κ} (y : Mark) (g : ¬ (s.Met l v j i (κ j) ∨ j ∈ gone s ∨ i ∈ gone s)) :
      lazy (belowLaw G) ((fun w => decide (y = w)) <$> tagOf W s.toChest i κ l j false v) T true ≤ μ := by
    rw [tag_good k (fun x => g (.inr (.inr (mem_gone.2 x)))) fun x => g (.inr (.inl (mem_gone.2 x)))]
    refine (lazy_new (ν := belowLaw G) (z := ownCell (κ j) κ.new l j i v) _ (of_not_not fun w => g (h _ w _ _ _ _ _ _ rfl))).trans_le
      (le_of_eq_of_le (congrArg _ (funext fun w => ?_)) (guess injective_id y))
    show (PMF.pure (decide (y = w)) : PMF Bool) true = indB (decide (y = w))
    cases decide (y = w) <;> simp [indB]
  have point (x : Spot G) : lazy (belowLaw G) (covered W s x) T true ≤ μ := by
    cases x with
    | cover l y v n =>
      rw [covered]; cases s.who v n; · exact no
      rw [Option.elim_some, struckCover]; split
      · split_ifs with c
        exacts [no, sum y (fun u => c (.inl u)) fun u => c (.inr u)]
      · exact no
    | markHash v m n y =>
      rw [covered]; cases whose s v m n; · exact no
      rw [Option.elim_some, struckHash]; split
      · split_ifs with c
        exacts [one y c.2, no]
      · exact no
    | _ => exact no
  rcases p with x | ⟨i, κ, x⟩ | z | x | ⟨i, κ, v, S, y⟩ | ⟨i, κ, v, j, y⟩
  · exact point x
  · exact point _
  · exact no
  · exact no
  · simp only [struck]; split_ifs with c
    exacts [sum y c.1 c.2.2, no]
  · simp only [struck]; split_ifs with c
    exacts [one y (·.elim c.2.2.2 (·.elim c.2.2.1 c.1)), no]
theorem hidden : Hide.Hidden (hider W) (1 / 2 ^ 384) := fun P => by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have all (P : Hide.Player (Svc.Ans (G := G)) (Probe.Ans (G := G)) (Option (Probe G))) : ∀ (s : Mid G) T, Kept s → (∀ z, T z ≠ none → Left s z) →
      lazy (belowLaw G) (P.serve ((hider W).answer false) s >>= fun r => r.1.elim (pure false) (struck W r.2)) T true ≤ μ := by
    induction P with
    | ret o =>
      intro s T k h
      cases o with
      | none => show lazy (belowLaw G) (pure false : Low G Bool) T true ≤ μ; simp [lazy_pure]
      | some p => exact struck_le k.tidy p T h
    | draw q f ih => exact fun s T k h => (lazy_drawn q _ T).trans_le ((avg_le_avg fun b _ => ih b s T k h).trans_eq (avg_const ..))
    | ask x f ih =>
      intro s T k h
      have : ∃ s₀ : Mid G, Later s s₀ ∧ Obeys (Left s₀) (fun r => Kept r.2 ∧ Later s₀ r.2) ((hider W).answer false x s) := by
        rcases x with x | p | p
        · exact left_soft k x
        all_goals exact ⟨s, fun _ => id, .map (.any (left_spy k.tidy p) fun _ => ⟨k, fun _ => id⟩)⟩
      obtain ⟨s₀, up, ob⟩ := this
      exact (congrArg (fun u => lazy (belowLaw G) u T true) (then_assoc ((hider W).answer false x s) _ _)).trans_le
        (ob.le (fun r T ⟨kr, e⟩ u => ih r.1 r.2 T kr fun z w => e z (u z w)) T fun z w => up z (h z w))
  exact (lazy_drawn _ _ _).trans_le ((avg_le_avg fun K _ => (lazy_drawn _ _ _).trans_le ((avg_le_avg fun x _ =>
    all P _ _ (kept_start K x) fun _ u => (u rfl).elim).trans_eq (avg_const ..))).trans_eq (avg_const ..))

/-! ## At a fixed table -/
section
variable (g : (z : Spots G) → Below G z)
theorem fixed_quiet {p : Low G α} (h : NoDraw p) : ∃ a, fixed g p = .pure a := by
  induction p with
  | ret a => exact ⟨a, rfl⟩
  | draw => exact h.elim
  | ask z k ih => exact ih _ (h _)
def markOf (W : Gear G) (c : Chest G) (i : Party G) (κ : Ring G) (l : Label) (j : Party G) (out : Bool) (v : Dig) : Mark :=
  (fixed_quiet g (quiet_tag (W := W) (c := c) (l := l) (v := v) (i := i) (j := j) (κ := κ) (out := out))).choose
theorem fixed_mark : fixed g (tagOf W c i κ l j out v) = .pure (markOf g W c i κ l j out v) := (fixed_quiet g quiet_tag).choose_spec
theorem fixed_mapM {f : A → Low G α} {u : A → α} {q : List A} (h : ∀ a ∈ q, fixed g (f a) = .pure (u a)) : fixed g (q.mapM f) = .pure (q.map u) := by
  induction q with
  | nil => rfl
  | cons a q ih => rw [List.mapM_cons, fixed_bind, h a (.head _), PMF.pure_bind, fixed_bind, ih fun a m => h a (.tail _ m), PMF.pure_bind]; rfl
def sumOf (W : Gear G) (c : Chest G) (l : Label) (v : Dig) (S : Finset (Party G)) (i : Party G) (κ : Ring G) : Mark :=
  total ((others S i).map fun j => markOf g W c i κ l j false v)
theorem fixed_sum : fixed g (sumAt W c l v S i κ) = .pure (sumOf g W c l v S i κ) := by
  rw [sumAt, fixed_map, fixed_mapM g fun _ _ => fixed_mark g, PMF.pure_map]; rfl
end
theorem quiet_sum : NoDraw (sumAt W c l v S i κ) := by
  refine noDraw_bind ?_ fun _ => trivial
  induction others S i with
  | nil => trivial
  | cons a q ih => rw [List.mapM_cons]; exact noDraw_bind quiet_tag fun _ => noDraw_bind ih fun _ => trivial
theorem quiet_point (b : Bool) (x : Spot G) : NoDraw (glance W b s x) := by
  cases x with
  | cover l y v n =>
    rw [glance]; cases s.who v n; · exact fun _ => trivial
    rw [Option.elim_some, glanceCover]; split
    · split
      · refine noDraw_bind quiet_sum fun _ => ?_
        split; exacts [trivial, fun _ => trivial]
      · exact fun _ => trivial
    · exact fun _ => trivial
  | markHash v m n y =>
    rw [glance]; cases whose s v m n; · exact fun _ => trivial
    rw [Option.elim_some, glanceHash]; split
    · split
      · refine noDraw_bind quiet_tag fun _ => ?_
        split <;> exact fun _ => trivial
      · exact fun _ => trivial
    · exact fun _ => trivial
  | _ => exact (one_seen' ..).only.2
theorem quiet_covered (x : Spot G) : NoDraw (covered W s x) := by
  cases x with
  | cover l y v n =>
    rw [covered]; cases s.who v n; · trivial
    rw [Option.elim_some, struckCover]; split
    · split; exacts [trivial, noDraw_bind quiet_sum fun _ => trivial]
    · trivial
  | markHash v m n y =>
    rw [covered]; cases whose s v m n; · trivial
    rw [Option.elim_some, struckHash]; split
    · split; exacts [noDraw_bind quiet_tag fun _ => trivial, trivial]
    · trivial
  | _ => trivial
theorem point_same (g) (x : Spot G) (e : fixed g (covered W s x) = .pure false) : fixed g (glance W true s x) = fixed g (glance W false s x) := by
  cases x with
  | cover l y v n =>
    rw [covered] at e; rw [glance, glance]
    generalize s.who v n = o at e ⊢; rcases o with _ | i; · rfl
    rw [Option.elim_some, struckCover] at e; rw [Option.elim_some, Option.elim_some, glanceCover, glanceCover]
    split
    · rename_i z S e₁ e₂
      simp only [e₁, e₂] at e
      by_cases c : i ∈ gone s ∨ Whole s l v S.1 i S.2
      · rw [if_pos (.inr c), if_pos (.inr c)]
      · rw [if_neg c, fixed_map, fixed_sum, PMF.pure_map] at e
        rw [if_pos (.inl rfl), if_neg (not_or.2 ⟨nofun, c⟩), fixed_bind, fixed_sum, PMF.pure_bind, if_neg (pure_false e)]
    · rfl
  | markHash v m n y =>
    rw [covered] at e; rw [glance, glance]
    generalize whose s v m n = o at e ⊢; rcases o with _ | ⟨j, i⟩; · rfl
    rw [Option.elim_some, struckHash] at e; rw [Option.elim_some, Option.elim_some, glanceHash, glanceHash]
    split
    · rename_i z e₁
      simp only [e₁] at e
      by_cases f : (v, j, i) ∈ s.fresh
      swap; · rw [if_neg fun u => f u.1, if_neg fun u => f u.1]
      by_cases c : s.Met z.1.1 v j i (z.2.2 j) ∨ j ∈ gone s ∨ i ∈ gone s
      · rw [if_pos ⟨f, .inr c⟩, if_pos ⟨f, .inr c⟩]
      · rw [if_pos ⟨f, c⟩, fixed_map, fixed_mark, PMF.pure_map] at e
        rw [if_pos ⟨f, .inl rfl⟩, if_neg (fun u => u.2.elim nofun c), fixed_bind, fixed_mark, PMF.pure_bind, if_neg (pure_false e)]
    · rfl
  | _ => rfl
theorem hider_ok : (hider W).Ok := by
  refine ⟨fun b (s : Mid G) p => ?_, fun (s : Mid G) p => ?_, fun g (s : Mid G) p e => ?_⟩
  · show NoDraw (spy W b s p)
    rcases p with x | ⟨i, κ, x⟩ | z | x | ⟨i, κ, v, S, y⟩ | ⟨i, κ, v, j, y⟩
    · exact quiet_point b x
    · rw [spy]; split; exacts [trivial, noDraw_bind (quiet_point b _) fun _ => trivial]
    · exact fun _ => trivial
    · exact (one_more _ x).only.2
    · rw [spy]; split; exacts [trivial, noDraw_bind quiet_sum fun _ => trivial]
    · rw [spy]; split; exacts [trivial, noDraw_bind quiet_tag fun _ => trivial]
  · show NoDraw (struck W s p)
    rcases p with x | ⟨i, κ, x⟩ | z | x | ⟨i, κ, v, S, y⟩ | ⟨i, κ, v, j, y⟩
    · exact quiet_covered x
    · exact quiet_covered _
    · trivial
    · trivial
    · rw [struck]; split; exacts [noDraw_bind quiet_sum fun _ => trivial, trivial]
    · rw [struck]; split; exacts [noDraw_bind quiet_tag fun _ => trivial, trivial]
  · change fixed g (struck W s p) = _ at e
    show fixed g (spy W true s p) = fixed g (spy W false s p)
    rcases p with x | ⟨i, κ, x⟩ | z | x | ⟨i, κ, v, S, y⟩ | ⟨i, κ, v, j, y⟩
    · exact point_same g x e
    · rw [spy, spy]; split; exacts [rfl, by rw [fixed_map, fixed_map, point_same g _ e]]
    · rfl
    · rfl
    · rw [struck] at e; rw [spy, spy]
      by_cases hi : i ∈ gone s
      · rw [if_pos (.inl hi), if_pos (.inl hi)]
      by_cases f : s.formed.lookup (.view, v, i) = some (S, κ)
      swap; · rw [if_pos (.inr (.inl f)), if_pos (.inr (.inl f))]
      have no {b : Bool} (u : ¬ (¬ b ∧ ¬ Whole s .view v S i κ)) := not_or.2 ⟨hi, not_or.2 ⟨not_not.2 f, u⟩⟩
      by_cases c : Whole s .view v S i κ
      · rw [if_neg (no fun u => u.2 c), if_neg (no fun u => u.2 c)]
      · rw [if_pos ⟨hi, f, c⟩] at e; rw [if_neg (no fun u => u.1 rfl), e, if_pos (.inr (.inr ⟨nofun, c⟩))]; rfl
    · rw [struck] at e; rw [spy, spy]
      by_cases hi : i ∈ gone s
      · rw [if_pos (.inl hi), if_pos (.inl hi)]
      by_cases f : ∃ S ∈ s.formed.lookup (.view, v, i), j ∈ S.1.erase i ∧ S.2 = κ
      swap; · rw [if_pos (.inr (.inl f)), if_pos (.inr (.inl f))]
      have no {b : Bool} (u : ¬ (¬ b ∧ j ∉ gone s ∧ ¬ s.Met .view v j i (κ j))) := not_or.2 ⟨hi, not_or.2 ⟨not_not.2 f, u⟩⟩
      by_cases c : j ∉ gone s ∧ ¬ s.Met .view v j i (κ j)
      · rw [if_pos ⟨hi, f, c⟩] at e; rw [if_neg (no fun u => u.1 rfl), e, if_pos (.inr (.inr ⟨nofun, c⟩))]; rfl
      · rw [if_neg (no fun u => u.1 rfl), if_neg (no fun u => c u.2)]
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Seal
