import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.SealsHosts
/-! # A tag between standing parties that has not left is read by no call, so a point under it is named by chance alone -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Seal
open Classical Function Common Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions (avg_swap)
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup} {α β A Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}

/-- The program reads cells that meet P alone, and its results meet L. -/
def Obeys (P : Z → Prop) (L : α → Prop) : Prog Z V α → Prop
  | .ret a => L a
  | .draw _ k => ∀ b, Obeys P L (k b)
  | .ask z k => P z ∧ ∀ v, Obeys P L (k v)
variable {P : Z → Prop} {L : α → Prop} {L' : β → Prop}
theorem Obeys.bind {p : Prog Z V α} {f : α → Prog Z V β} (h : Obeys P L p) (u : ∀ a, L a → Obeys P L' (f a)) : Obeys P L' (p >>= f) := by
  show Obeys P L' (p.bind f)
  induction p with
  | ret a => exact u a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem Obeys.map {p : Prog Z V α} {f : α → β} (h : Obeys P (fun a => L' (f a)) p) : Obeys P L' (f <$> p) := h.bind fun _ u => u
theorem Obeys.any {p : Prog Z V α} (h : Only P p) (u : ∀ a, L a) : Obeys P L p := by
  induction p with
  | ret a => exact u a
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem only_mono {P' : Z → Prop} {p : Prog Z V α} (h : Only P p) (u : ∀ z, P z → P' z) : Only P' p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨u z h.1, fun v => ih v (h.2 v)⟩
theorem Obeys.le {p : Prog Z V α} (h : Obeys P L p) {W : α → Prog Z V Bool} {c : ℝ≥0∞}
    (u : ∀ a T, L a → (∀ z, T z ≠ none → P z) → lazy ν (W a) T true ≤ c) : ∀ T, (∀ z, T z ≠ none → P z) → lazy ν (p >>= W) T true ≤ c := by
  induction p with
  | ret a => exact fun T i => u a T h i
  | draw q k ih => exact fun T i => (lazy_drawn q _ T).trans_le ((avg_le_avg fun b _ => ih b (h b) T i).trans_eq (avg_const ..))
  | ask z k ih =>
    intro T i
    show lazy ν (.ask z fun v => k v >>= W) T true ≤ c
    rcases e : T z with _ | v
    · rw [lazy_new _ e]
      refine (avg_le_avg fun v _ => ih v (h.2 v) _ fun y w => ?_).trans_eq (avg_const ..)
      by_cases c : y = z
      · exact c ▸ h.1
      · exact i y (by rwa [put_ne _ _ c] at w)
    · rw [lazy_ask_some _ e]; exact ih v (h.2 v) T i
/-- A value at a cell that the program does not read changes nothing. -/
theorem lazy_off {z : Z} {p : Prog Z V α} (h : Only (· ≠ z) p) (v) : ∀ T, lazy ν p (put T z v) = lazy ν p T := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw q k ih => exact fun T => congrArg q.bind (funext fun b => ih b (h b) T)
  | ask y k ih =>
    intro T
    have e := put_ne T v h.1
    rcases u : T y with _ | w
    · rw [lazy_ask_none k u, lazy_ask_none k (e.trans u)]
      refine congrArg _ (funext fun w => ?_)
      rw [← ih w (h.2 w) (update T y (some w))]; unfold put; rw [update_comm h.1.symm]
    · rw [lazy_ask_some k u, lazy_ask_some k (e.trans u)]; exact ih w (h.2 w) T

variable {s : Mid G} {l : Label} {v : Dig} {i j : Party G} {S : Finset (Party G)}
theorem only_mark {P : Cell G ⊕ Ora → Prop} (h : P (.inl (.mark l j i v))) : Only P (s.mark l j i v) := ⟨h, fun _ => trivial⟩
def μ : ℝ≥0∞ := .ofReal (1 / 2 ^ 384)
/-- A test on the sum that passes by chance alone. -/
def Rare (φ : Mark → Bool) : Prop := ∀ g : Mark → Mark, Injective g → avg (unif Mark) (fun u => indB (φ (g u))) ≤ μ
theorem xor_left (a : Mark) : Injective fun b : Mark => fun k => a k ^^^ b k := fun b b' e => funext fun k => by
  have : a k ^^^ b k = a k ^^^ b' k := congrFun e k
  rw [← xor_back (b k) (a k), xor_swap (b k), this, xor_swap (a k), xor_back]
theorem xor_right (b : Mark) : Injective fun a : Mark => fun k => a k ^^^ b k := fun a a' e => funext fun k => by
  have : a k ^^^ b k = a' k ^^^ b k := congrFun e k
  rw [← xor_back (a k) (b k), this, xor_back]
theorem true_avg (p : PMF α) (φ : α → Bool) : p.map φ true = avg p fun a => indB (φ a) := by rw [← avg_true, avg_map]; rfl
theorem sum_guess : ∀ (q : List (Party G)) (φ : Mark → Bool) T, q.Nodup → j ∈ q → Rare φ →
    T (.inl (.mark l j i v)) = none → lazy (belowLaw G) ((fun r => φ (total r)) <$> q.mapM fun k => s.mark l k i v) T true ≤ μ := by
  intro q
  induction q with
  | nil => exact fun _ _ _ m => nomatch m
  | cons k q ih =>
    intro φ T nd m rare e
    have eq : ((fun r => φ (total r)) <$> (k :: q).mapM fun k => s.mark l k i v) = s.mark l k i v >>= fun a =>
        (fun r => φ (fun n => a n ^^^ total r n)) <$> q.mapM fun k => s.mark l k i v := by
      rw [List.mapM_cons]; simp only [_root_.map_bind, bind_pure_comp, Functor.map_map]; rfl
    rw [eq]
    by_cases c : k = j
    · subst c
      have off : Only (· ≠ .inl (.mark l k i v)) (q.mapM fun k => s.mark l k i v) :=
        only_mapM fun a ma => only_mark fun u => (List.nodup_cons.1 nd).1 (by cases u; exact ma)
      refine (lazy_new (ν := belowLaw G) (z := .inl (.mark l k i v)) _ e).trans_le ?_
      show avg (unif Mark) (fun a => lazy (belowLaw G) ((fun r => φ fun n => a n ^^^ total r n) <$> q.mapM fun k => s.mark l k i v) (put T (.inl (.mark l k i v)) a) true) ≤ _
      simp only [lazy_map, lazy_off off, true_avg]
      refine (avg_swap (unif Mark) _ _).trans_le ((avg_le_avg fun r _ => rare _ (xor_right (total r))).trans_eq (avg_const ..))
    · have mq := (List.mem_cons.1 m).resolve_left (Ne.symm c)
      refine (Obeys.any (P := (· ≠ .inl (.mark l j i v))) (L := fun _ => True) (only_mark fun u => c (by cases u; rfl)) fun _ => trivial).le
        (fun a T _ u => ih (fun b => φ fun n => a n ^^^ b n) T (List.nodup_cons.1 nd).2 mq (fun g ig => rare _ ((xor_left a).comp ig))
          (of_not_not fun w => u _ w rfl)) T fun z w u => w (u ▸ e)
theorem rare_eq (y : Mark) : Rare fun w => decide (y = w) := fun _ h => guess h y

/-- The cell is no tag, or its tag has left, or an end has fallen. -/
def Left (s : Mid G) (z : Cell G ⊕ Ora) : Prop := ∀ l j i v, z = .inl (.mark l j i v) → s.Gave l v j ∨ j ∈ gone s ∨ i ∈ gone s
theorem left_mark (h : s.Gave l v j ∨ j ∈ gone s ∨ i ∈ gone s) {t : Mid G} : Only (Left s) (t.mark l j i v) :=
  only_mark fun _ _ _ _ e => by cases e; exact h
theorem left_sum (h : i ∈ gone s ∨ Whole s l v (S.erase i)) {t : Mid G} : Only (Left s) (sumAt t l v S i) :=
  Only.map _ (only_mapM fun j m => left_mark (h.elim (fun u => .inr (.inr u)) fun h =>
    (Classical.em (j ∈ gone s)).elim (fun u => .inr (.inl u)) fun u => .inl (h j (Finset.mem_sdiff.2 ⟨mem_others.1 m, u⟩))))
theorem left_look {c : Cell G} (h : ∀ l j i v, c ≠ .mark l j i v) : Only (Left s) (look c) := ⟨fun _ _ _ _ e => (h _ _ _ _ (Sum.inl.inj e)).elim, fun _ => trivial⟩
theorem whole_erase (h : Whole s l v S) : Whole s l v (S.erase i) := fun j m =>
  h j (Finset.mem_sdiff.2 ⟨Finset.mem_of_mem_erase (Finset.mem_sdiff.1 m).1, (Finset.mem_sdiff.1 m).2⟩)
theorem left_point (x : Point G) : Only (Left s) (s.vault.ask look (glance false s) x) := by
  refine ask_all (Low G) s (fun _ p => Only (Left s) p) x (fun c p => left_look (by rintro _ _ _ _ rfl; exact p))
    (fun l a b v o => left_mark (t := s) (.inr o)) ?_
  cases x with
  | cover l y v i =>
    rw [glance]; split
    · split
      · rename_i c
        refine (left_sum ((c.resolve_left nofun).imp_right whole_erase)).bind fun _ => ?_
        split; exacts [trivial, left_look nofun]
      · exact left_look nofun
    · exact left_look nofun
  | markHash v j i y =>
    rw [glance]; split
    · split
      · rename_i c
        refine (left_mark (c.2.resolve_left nofun)).bind fun _ => ?_
        split <;> exact left_look nofun
      · exact left_look nofun
    · exact left_look nofun
  | _ => exact left_look nofun
theorem left_peek (p : Spot G) : Only (Left s) (peek false s p) := by
  rcases p with x | ⟨i, x⟩ | z | ⟨i, v, S, y⟩ | ⟨i, v, j, y⟩
  · exact left_point x
  · rw [peek]; split; exacts [trivial, left_point x]
  · exact ⟨nofun, fun _ => trivial⟩
  · rw [peek]; split
    · trivial
    · rename_i c; exact Only.map _ (left_sum (.inr (of_not_not fun u => c (.inr (.inr ⟨nofun, u⟩)))))
  · rw [peek]; split
    · trivial
    · rename_i c
      exact Only.map _ (left_mark (by_contra fun u => c (.inr (.inr ⟨nofun, fun w => u (.inr (.inl w)), fun w => u (.inl w)⟩))))
theorem softClose_binds (last m) : softClose s i l v S last m = ((others S i).mapM fun j => s.mark l i j v) >>= fun give =>
    (if s.Gave l v i then pure s else formedBy s l v S i <$> (if news s l v S i ≠ [] then
      (fun c => [((l, v, i), 0, shifted c (List.replicate 48 0 ++ m))]) <$> look (.cover l v i) else pure [])) >>= fun s =>
    (if last then (others S i).mapM fun j => if (v, j, i) ∈ s.fresh then look (.markHash v j i) else
      s.mark l j i v >>= fun y => look (.base (.markHash v j i y)) else pure []) >>= fun hashes =>
    (s.held.lookup (l, v, i)).elim (sumAt s l v S i >>= fun y => look (.base (.cover l y v i))) (pure ·.2) >>= fun pad =>
    pure ((give, hashes, under pad (List.replicate 48 0 ++ m)), s) := by
  unfold softClose
  refine congrArg _ (funext fun give => ?_)
  split_ifs <;> rfl
theorem own_set (ag : s.Agrees l v S) (g : s.Gave l v i) : s.formed.lookup (l, v, i) = some S := by
  obtain ⟨S', e⟩ := Option.isSome_iff_exists.1 g
  exact e.trans (congrArg some (ag _ (lookup_mem e) rfl).2)
/-- The state t knows of all that had left in s. -/
def Later (s t : Mid G) : Prop := ∀ z, Left s z → Left t z
theorem left_close (k : Kept s) (ag : s.Agrees l v S) (last m) : let s₀ := if s.Gave l v i then s else formedBy s l v S i []
    Obeys (Left s₀) (fun r => Kept r.2 ∧ Later s₀ r.2) (softClose s i l v S last m) := by
  intro s₀
  have mine : s₀.formed.lookup (l, v, i) = some S := by
    simp only [s₀]; split_ifs with g
    exacts [own_set ag g, by rw [formedBy_lookup, if_pos rfl]]
  rw [softClose_binds]
  refine (Obeys.any (L := fun _ => True) (only_mapM fun j _ => left_mark (.inl (by unfold Mid.Gave; rw [mine]; rfl))) fun _ => trivial).bind fun give _ => ?_
  refine Obeys.bind (L := fun t => Kept t ∧ t.formed = s₀.formed ∧ gone t = gone s₀) ?_ fun t ⟨kt, e, e'⟩ => ?_
  · simp only [s₀]; split_ifs with g c
    · exact ⟨k, rfl, rfl⟩
    · exact .map (.map (.any (left_look nofun) fun _ => ⟨k.formed ag g (by rw [if_neg c]; exact ⟨_, rfl⟩), rfl, rfl⟩))
    · exact ⟨k.formed ag g (by rw [if_pos (of_not_not c)]), rfl, rfl⟩
  have gave {l v j} : t.Gave l v j ↔ s₀.Gave l v j := by unfold Mid.Gave; rw [e]
  rw [← e] at mine
  refine (Obeys.any (L := fun _ => True) ?_ fun _ => trivial).bind fun hashes _ => (Obeys.any (L := fun _ => True) ?_ fun _ => trivial).bind fun _ _ =>
    ⟨kt, fun z u l j i v c => (u l j i v c).imp gave.2 (e' ▸ id)⟩
  · split_ifs
    swap; · trivial
    refine only_mapM fun j mj => ?_
    split_ifs with c
    · exact left_look nofun
    · exact (left_mark ((Classical.em (j ∈ gone s₀)).elim (fun u => .inr (.inl u)) fun u =>
        .inl (gave.1 ((kt.old _ _ _ _ mine j mj (e' ▸ u)).resolve_right c)))).bind fun _ => left_look nofun
  · cases h : t.held.lookup (l, v, i) with
    | some z => trivial
    | none =>
      refine (left_sum (.inr fun j mj => gave.1 ((kt.old _ _ _ _ mine j (mem_others.2 (Finset.mem_sdiff.1 mj).1)
        (e' ▸ (Finset.mem_sdiff.1 mj).2)).resolve_right fun f => ?_))).bind fun _ => left_look nofun
      obtain ⟨l', S', e', -, u⟩ := kt.fresh _ _ _ f
      rw [(kt.same mine e').1, h] at u; cases u
theorem left_soft (k : Kept s) (x : Svc G) : ∃ s₀ : Mid G, Later s s₀ ∧ Obeys (Left s₀) (fun r => Kept r.2 ∧ Later s₀ r.2) (soft false x s) := by
  have see (p : Spot G) : Obeys (Left s) (fun r : p.Ans × Mid G => Kept r.2 ∧ Later s r.2) ((·, s) <$> peek false s p) :=
    .map (.any (left_peek p) fun _ => ⟨k, fun _ => id⟩)
  by_cases f : flat x
  · refine ⟨s, fun _ => id, ?_⟩
    rw [flat_soft f, show mid true true x s = _ from flat_eq f true true true true s s.formed s.fresh s.held]
    exact .map (.any (only_mono (flat_only f ..) fun z u _ _ _ _ e => by subst e; exact u.elim) fun _ =>
      ⟨k.after .., fun z u l j i v c => (u l j i v c).imp_right (.imp gone_after gone_after)⟩)
  rcases x with z | x | z | j | ⟨i, x⟩
  any_goals exact (f rfl).elim
  · exact ⟨s, fun _ => id, see (.point x)⟩
  cases x with
  | pub x => exact ⟨s, fun _ => id, see (.pub i x)⟩
  | due v S y => exact ⟨s, fun _ => id, see (.due i v S y)⟩
  | expects v j y => exact ⟨s, fun _ => id, see (.expects i v j y)⟩
  | close l v S last m =>
    simp only [soft]; split_ifs with c
    · exact ⟨s, fun _ => id, k, fun _ => id⟩
    · refine ⟨_, fun z u l j i v e => ?_, left_close k (of_not_not fun u => c (.inr u)) last m⟩
      split_ifs; exacts [u l j i v e, (u l j i v e).imp_left fun g => gave_formedBy.2 (.inr g)]
  | _ => exact (f rfl).elim
theorem struck_le (p : Spot G) (T) (h : ∀ z, T z ≠ none → Left s z) : lazy (belowLaw G) (struck s p) T true ≤ μ := by
  have no : lazy (belowLaw G) (pure false : Low G Bool) T true ≤ μ := by simp [lazy_pure]
  have sum {l v S i} (y : Mark) (hi : i ∉ gone s) (u : ¬ Whole s l v (S.erase i)) :
      lazy (belowLaw G) ((fun w => decide (y = w)) <$> sumAt s l v S i) T true ≤ μ := by
    simp only [Mid.Whole, not_forall] at u
    obtain ⟨j, m, g⟩ := u
    rw [sumAt, Functor.map_map]
    exact sum_guess _ _ T (nodup_others ..) (mem_others.2 (Finset.mem_sdiff.1 m).1) (rare_eq y)
      (of_not_not fun w => (h _ w _ _ _ _ rfl).elim g (·.elim (Finset.mem_sdiff.1 m).2 hi))
  have one {l v j i} (y : Mark) (g : ¬ (s.Gave l v j ∨ j ∈ gone s ∨ i ∈ gone s)) :
      lazy (belowLaw G) ((fun w => decide (y = w)) <$> s.mark l j i v) T true ≤ μ := by
    refine (lazy_new (ν := belowLaw G) (z := .inl (.mark l j i v)) _ (of_not_not fun w => g (h _ w _ _ _ _ rfl))).trans_le
      (le_of_eq_of_le (congrArg _ (funext fun w => ?_)) (guess injective_id y))
    show (PMF.pure (decide (y = w)) : PMF Bool) true = indB (decide (y = w))
    cases decide (y = w) <;> simp [indB]
  have point (x : Point G) : lazy (belowLaw G) (covered s x) T true ≤ μ := by
    cases x with
    | cover l y v i =>
      simp only [covered]; split
      · rename_i e
        split_ifs with c
        · exact no
        · refine sum y (fun u => c (.inl u)) fun u => c (.inr fun j m => ?_)
          by_cases a : j = i
          · subst a; unfold Mid.Gave; rw [e]; rfl
          · exact u j (Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨a, (Finset.mem_sdiff.1 m).1⟩, (Finset.mem_sdiff.1 m).2⟩)
      · exact no
    | markHash v j i y =>
      simp only [covered]; split
      · split_ifs with c
        exacts [one y c.2, no]
      · exact no
    | _ => exact no
  rcases p with x | ⟨i, x⟩ | z | ⟨i, v, S, y⟩ | ⟨i, v, j, y⟩
  · exact point x
  · exact point x
  · exact no
  · simp only [struck]; split_ifs with c
    exacts [sum y c.1 c.2.2, no]
  · simp only [struck]; split_ifs with c
    exacts [one y (·.elim c.2.2.2 (·.elim c.2.2.1 c.1)), no]
theorem hidden : Hide.Hidden (hider G) (1 / 2 ^ 384) := fun P => by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have all (P : Hide.Player (Svc.Ans (G := G)) (Spot.Ans (G := G)) (Option (Spot G))) : ∀ (s : Mid G) T, Kept s → (∀ z, T z ≠ none → Left s z) →
      lazy (belowLaw G) (P.serve ((hider G).answer false) s >>= fun r => r.1.elim (pure false) (struck r.2)) T true ≤ μ := by
    induction P with
    | ret o =>
      intro s T k h
      cases o with
      | none => show lazy (belowLaw G) (pure false : Low G Bool) T true ≤ μ; simp [lazy_pure]
      | some p => exact struck_le p T h
    | draw q f ih => exact fun s T k h => (lazy_drawn q _ T).trans_le ((avg_le_avg fun b _ => ih b s T k h).trans_eq (avg_const ..))
    | ask x f ih =>
      intro s T k h
      have : ∃ s₀ : Mid G, Later s s₀ ∧ Obeys (Left s₀) (fun r => Kept r.2 ∧ Later s₀ r.2) ((hider G).answer false x s) := by
        rcases x with x | p | p
        · exact left_soft k x
        all_goals exact ⟨s, fun _ => id, .map (.any (left_peek p) fun _ => ⟨k, fun _ => id⟩)⟩
      obtain ⟨s₀, up, ob⟩ := this
      exact (congrArg (fun u => lazy (belowLaw G) u T true) (then_assoc ((hider G).answer false x s) _ _)).trans_le
        (ob.le (fun r T ⟨kr, e⟩ u => ih r.1 r.2 T kr fun z w => e z (u z w)) T fun z w => up z (h z w))
  exact (lazy_drawn _ _ _).trans_le ((avg_le_avg fun K _ => all P _ _ (kept_init K) fun _ u => (u rfl).elim).trans_eq (avg_const ..))

/-! ## At a fixed table -/
section
variable (g : (z : Cell G ⊕ Ora) → Below G z)
def markOf (l : Label) (j i : Party G) (v : Dig) : Mark := g (.inl (.mark l j i v))
theorem fixed_mark : fixed g (s.mark l j i v) = .pure (markOf g l j i v) := rfl
theorem fixed_mapM {f : A → Low G α} {u : A → α} {q : List A} (h : ∀ a ∈ q, fixed g (f a) = .pure (u a)) : fixed g (q.mapM f) = .pure (q.map u) := by
  induction q with
  | nil => rfl
  | cons a q ih => rw [List.mapM_cons, fixed_bind, h a (.head _), PMF.pure_bind, fixed_bind, ih fun a m => h a (.tail _ m), PMF.pure_bind]; rfl
def sumOf (l : Label) (v : Dig) (S : Finset (Party G)) (i : Party G) : Mark := total ((others S i).map fun j => markOf g l j i v)
theorem fixed_sum : fixed g (sumAt s l v S i) = .pure (sumOf g l v S i) := by
  rw [sumAt, fixed_map, fixed_mapM g fun _ _ => fixed_mark g, PMF.pure_map]; rfl
end
theorem quiet_mark : NoDraw (s.mark l j i v) := fun _ => trivial
theorem quiet_sum : NoDraw (sumAt s l v S i) := by
  refine noDraw_bind ?_ fun _ => trivial
  induction others S i with
  | nil => trivial
  | cons a q ih => rw [List.mapM_cons]; exact noDraw_bind quiet_mark fun _ => noDraw_bind ih fun _ => trivial
theorem pure_false {a : Prop} [Decidable a] (h : (PMF.pure (decide a) : PMF Bool) = .pure false) : ¬ a := fun u => by
  have := congrArg (· true) h; simp [u] at this
theorem quiet_point (b : Bool) (x : Point G) : NoDraw (s.vault.ask look (glance b s) x) := by
  refine ask_all (Low G) s (fun _ p => NoDraw p) x (fun _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) ?_
  cases x with
  | cover l y v i =>
    rw [glance]; split
    · split
      · refine noDraw_bind quiet_sum fun _ => ?_
        split; exacts [trivial, fun _ => trivial]
      · exact fun _ => trivial
    · exact fun _ => trivial
  | markHash v j i y =>
    rw [glance]; split
    · split
      · refine noDraw_bind quiet_mark fun _ => ?_
        split <;> exact fun _ => trivial
      · exact fun _ => trivial
    · exact fun _ => trivial
  | _ => exact fun _ => trivial
theorem quiet_covered (x : Point G) : NoDraw (covered s x) := by
  cases x with
  | cover l y v i =>
    rw [covered]; split
    · split; exacts [trivial, noDraw_bind quiet_sum fun _ => trivial]
    · trivial
  | markHash v j i y =>
    rw [covered]; split
    · split; exacts [noDraw_bind quiet_mark fun _ => trivial, trivial]
    · trivial
  | _ => trivial
theorem point_same (g) (x : Point G) (e : fixed g (covered s x) = .pure false) :
    fixed g (s.vault.ask look (glance true s) x) = fixed g (s.vault.ask look (glance false s) x) := by
  refine ask_rel (Low G) (Low G) s (fun _ p q => fixed g p = fixed g q) x (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) ?_
  cases x with
  | cover l y v i =>
    rw [covered] at e; rw [glance, glance]
    split
    · rename_i z S e₁ e₂
      simp only [e₁, e₂] at e
      by_cases c : i ∈ gone s ∨ Whole s l v S
      · rw [if_pos (.inr c), if_pos (.inr c)]
      · rw [if_neg c, fixed_map, fixed_sum, PMF.pure_map] at e
        rw [if_pos (.inl rfl), if_neg (not_or.2 ⟨nofun, c⟩), fixed_bind, fixed_sum, PMF.pure_bind, if_neg (pure_false e)]
    · rfl
  | markHash v j i y =>
    rw [covered] at e; rw [glance, glance]
    split
    · rename_i z e₁
      simp only [e₁] at e
      by_cases f : (v, j, i) ∈ s.fresh
      swap; · rw [if_neg fun u => f u.1, if_neg fun u => f u.1]
      by_cases c : s.Gave z.1.1 v j ∨ j ∈ gone s ∨ i ∈ gone s
      · rw [if_pos ⟨f, .inr c⟩, if_pos ⟨f, .inr c⟩]
      · rw [if_pos ⟨f, c⟩, fixed_map, fixed_mark, PMF.pure_map] at e
        rw [if_pos ⟨f, .inl rfl⟩, if_neg (fun u => u.2.elim nofun c), fixed_bind, fixed_mark, PMF.pure_bind, if_neg (pure_false e)]
    · rfl
  | _ => rfl
theorem hider_ok : (hider G).Ok := by
  refine ⟨fun b (s : Mid G) p => ?_, fun (s : Mid G) p => ?_, fun g (s : Mid G) p e => ?_⟩
  · show NoDraw (peek b s p)
    rcases p with x | ⟨i, x⟩ | z | ⟨i, v, S, y⟩ | ⟨i, v, j, y⟩
    · exact quiet_point b x
    · rw [peek]; split; exacts [trivial, quiet_point b x]
    · exact fun _ => trivial
    · rw [peek]; split; exacts [trivial, noDraw_bind quiet_sum fun _ => trivial]
    · rw [peek]; split; exacts [trivial, noDraw_bind quiet_mark fun _ => trivial]
  · show NoDraw (struck s p)
    rcases p with x | ⟨i, x⟩ | z | ⟨i, v, S, y⟩ | ⟨i, v, j, y⟩
    · exact quiet_covered x
    · exact quiet_covered x
    · trivial
    · rw [struck]; split; exacts [noDraw_bind quiet_sum fun _ => trivial, trivial]
    · rw [struck]; split; exacts [noDraw_bind quiet_mark fun _ => trivial, trivial]
  · change fixed g (struck s p) = _ at e
    show fixed g (peek true s p) = fixed g (peek false s p)
    rcases p with x | ⟨i, x⟩ | z | ⟨i, v, S, y⟩ | ⟨i, v, j, y⟩
    · exact point_same g x e
    · rw [peek, peek]; split; exacts [rfl, point_same g x e]
    · rfl
    · rw [struck] at e; rw [peek, peek]
      by_cases hi : i ∈ gone s
      · rw [if_pos (.inl hi), if_pos (.inl hi)]
      by_cases f : s.formed.lookup (.view, v, i) = some S
      swap; · rw [if_pos (.inr (.inl f)), if_pos (.inr (.inl f))]
      have no {b : Bool} (u : ¬ (¬ b ∧ ¬ Whole s .view v (S.erase i))) := not_or.2 ⟨hi, not_or.2 ⟨not_not.2 f, u⟩⟩
      by_cases c : Whole s .view v (S.erase i)
      · rw [if_neg (no fun u => u.2 c), if_neg (no fun u => u.2 c)]
      · rw [if_pos ⟨hi, f, c⟩] at e; rw [if_neg (no fun u => u.1 rfl), e, if_pos (.inr (.inr ⟨nofun, c⟩))]; rfl
    · rw [struck] at e; rw [peek, peek]
      by_cases hi : i ∈ gone s
      · rw [if_pos (.inl hi), if_pos (.inl hi)]
      by_cases f : ∃ S ∈ s.formed.lookup (.view, v, i), j ∈ S.erase i
      swap; · rw [if_pos (.inr (.inl f)), if_pos (.inr (.inl f))]
      have no {b : Bool} (u : ¬ (¬ b ∧ j ∉ gone s ∧ ¬ s.Gave .view v j)) := not_or.2 ⟨hi, not_or.2 ⟨not_not.2 f, u⟩⟩
      by_cases c : j ∉ gone s ∧ ¬ s.Gave .view v j
      · rw [if_pos ⟨hi, f, c⟩] at e; rw [if_neg (no fun u => u.1 rfl), e, if_pos (.inr (.inr ⟨nofun, c⟩))]; rfl
      · rw [if_neg (no fun u => u.1 rfl), if_neg (no fun u => c u.2)]
theorem hiding' : Hiding := fun _ => ⟨hider_ok, hidden⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Seal
