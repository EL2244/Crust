import MoulinMajority.Sealed.Adaptive.Keys.Proof.TablesPlantRead
/-! # Keys as names in the box: a new name, and the steps -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Veiled
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Adaptive.OnBytes (PairPoint)
open MoulinMajority.Adaptive.Sealed.Thin (pair_comm opened_pair)
open MoulinMajority.Linking.Name (rest Known)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type} {m : ℕ} {W : Gear G} {c : Ghost G} {late : Bool} {s s' : Chest G} {F : List (Party G)} {a : Shown G} {b : Aux G m}
  {t : Names G m} {T : Tab (Below G)} {T' : Tab (Both G m)} {l : Nums G m} {o : ℝ≥0∞ → ℝ≥0∞ → Prop} {x : Svc G}
attribute [local irreducible] pairOf
set_option exponentiation.threshold 600

/-! ## The order on chances -/
def ord (late : Bool) (n : ℕ) (x y : ℝ≥0∞) : Prop := if late then y ≤ x else x ≤ y + n * .ofReal (1 / 2 ^ 512)
theorem mean_ord (late n) : Mean (ord late n) := by cases late; exacts [mean_le _, mean_ge]
theorem ord_mono {n n' : ℕ} {x y} (h : ord late n x y) (u : n ≤ n') : ord late n' x y := by
  cases late
  exacts [le_trans h (add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 u) _)), h]
theorem ord_same (n x) : ord late n x x := by cases late; exacts [le_self_add, le_rfl]
theorem ord_priced {n} (k : Dig) {F F' : Dig → ℝ≥0∞} (one : ∀ y, F y ≤ 1) (h : ∀ y, (late = false → y ≠ k) → ord late n (F y) (F' y)) :
    ord late (n + 1) (avg (unif Dig) F) (avg (unif Dig) F') := by
  cases late
  swap
  · exact mean_ge _ _ _ _ fun y _ => h y nofun
  have price : avg (unif Dig) (fun y => if y = k then 1 else 0) = .ofReal (1 / 2 ^ 512) := by
    simp only [avg, unif, PMF.uniformOfFintype_apply, mul_ite, mul_one, mul_zero]
    rw [tsum_eq_single k fun b u => if_neg u, if_pos rfl]
    simp only [Fintype.card_fun, Fintype.card_fin]
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num), one_div]
    norm_num
  show _ ≤ _
  rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, ← avg_plus]
  conv_rhs => rw [← price]
  rw [← avg_sum, price]
  refine avg_le_avg fun y _ => ?_
  by_cases e : y = k
  · rw [if_pos e]; exact (one y).trans le_add_self
  · rw [if_neg e, add_zero]; exact h y fun _ => e

/-! ## A new name -/
/-- A point is read ahead on both sides. -/
theorem touch (mean : Mean o) (w : Tabs late s F a b t T T') {p : PairPoint} (free : ∀ e ∈ b.nums, e.1.mine ≠ p) (read : ∀ n, p.1 = .inr n → Read s n p.2)
    {n y} (ne : p ≠ (.inr n, y)) (e : T (.inl (.inr (.table n y))) = none) {K : Low G Bool} {K' : Boths G m Bool}
    (h : ∀ v T T', Tabs late s F a b t T T' → Known (belowLaw G) (Chest.read peek p) v T → Known (bothLaw G m) (raw side p) v T' →
      T (.inl (.inr (.table n y))) = none → o (lazy (belowLaw G) K T true) (lazy (bothLaw G m) K' T' true)) :
    o (lazy (belowLaw G) K T true) (lazy (bothLaw G m) K' T' true) := by
  have one (z : Extra G) (f : Free b.nums (.inl (.inr z))) (r : ∀ n y, (.inl (.inr z) : At G) = .inl (.inr (.table n y)) → Read s n y) (ne : .table n y ≠ z)
      (h : ∀ v T T', Tabs late s F a b t T T' → T (.inl (.inr z)) = some v → T' (.inl (.inl (.inr z))) = some v →
        T (.inl (.inr (.table n y))) = none → o (lazy (belowLaw G) K T true) (lazy (bothLaw G m) K' T' true)) :
      o (lazy (belowLaw G) K T true) (lazy (bothLaw G m) K' T' true) := by
    rw [← Common.extra (peek z) K T, ← Common.extra (side (.inl (.inr z))) K' T']
    exact ask_two (ν := belowLaw G) (ν' := bothLaw G m) mean (z := .inl (.inr z)) (z' := .inl (.inl (.inr z))) (fun v => v) (PMF.map_id _)
      (Option.map_id'.trans (w.same _ f)) (k := fun _ => K) (k' := fun _ => K') (fun v u => h v T T' w u ((w.same _ f).symm.trans u) e)
      fun u v => h v _ _ (w.free f r u v) (put_self ..) (put_self ..) ((put_ne _ _ fun d => ne (Sum.inr.inj (Sum.inl.inj d))).trans e)
  obtain ⟨k | k, y'⟩ := p
  · exact one (.base (.half k y')) ⟨nofun, fun _ u => by cases u <;> nofun, nofun⟩ nofun nofun fun v T T' w u u' => h v T T' w (Known.ask u _) (Known.ask u' _)
  · exact one (.table k y') ⟨nofun, fun _ u => by cases u <;> nofun, fun _ _ d => by cases d; exact free⟩ (fun _ _ d => by cases d; exact read k rfl)
      (fun d => ne (by cases d; rfl)) fun v T T' w u u' => h v T T' w (Known.ask u _) (Known.ask u' _)
theorem slot_left {x e l'} (h : slot l x = some e) : slot (l ++ l') x = some e := by rw [slot, List.find?_append]; rw [slot] at h; rw [h]; rfl
theorem slot_right {x} {e : Named G × Slot G m} (h : slot l x = none) : slot (l ++ [e]) x = if sign e.1 = x then some e else none := by
  rw [slot, List.find?_append]; rw [slot] at h; rw [h]; split <;> simp [*]
/-- The stream at the first point of a new name is that of the box, with the name in its first bytes. -/
theorem Tabs.plant (w : Tabs late s F a b t T T') {z : Named G} {k : Slot G m} {n y u v N} (hz : z ∈ s.named) (mine : z.mine = (.inr n, y))
    (new : k ∉ b.nums.map (·.2)) (up : ¬ Sealed.Opened F k.1.1) (free : ∀ e ∈ b.nums, e.1.mine ≠ (.inr n, y)) (e : T (.inl (.inr (.table n y))) = none)
    (k₁ : Known (belowLaw G) (Chest.read peek z.theirs) v T) (k₂ : Known (bothLaw G m) (raw side z.theirs) v T') (ne : late = false → N ≠ s.vault.keys.1 k.1.1) :
    Tabs late s F a { b with nums := b.nums ++ [(z, k)] } t (Linking.Guess.put T (.inl (.inr (.table n y))) (Veiled.plant u N v))
      (Linking.Guess.put (Linking.Guess.put T' (.inl (.inl (.inr (.table n y)))) u) (.inr (.name k)) N) := by
  have e' := (w.same (.inl (.inr (.table n y))) ⟨nofun, fun _ u => by cases u <;> nofun, fun _ _ d => by cases d; exact free⟩).symm.trans e
  have x₁ := ext_update e (Veiled.plant u N v)
  have x₃ : Common.Ext (Linking.Guess.put T' (.inl (.inl (.inr (.table n y)))) u) _ := ext_update ((put_ne _ _ (by nofun)).trans (w.fresh k new).1) N
  have x₂ := (ext_update e' u).trans x₃
  refine ⟨fun z' f => ?_, fun y' u' => ?_, fun h u' => ?_, fun k' d => ?_, fun n' y' d => ?_, fun e d => ?_, fun x d => (w.right x d).mono x₁, fun e d => ?_, ?_⟩
  · have : z' ≠ .inl (.inr (.table n y)) := fun d => f.2.2 n y d (z, k) (by simp) mine
    rw [put_ne _ _ this, put_ne _ _ (by nofun), put_ne _ _ fun d => this (Sum.inl.inj d)]
    exact w.same z' ⟨f.1, f.2.1, fun n y d e u => f.2.2 n y d e (List.mem_append_left _ u)⟩
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact w.base y' u'
  · have off (k') : Linking.Guess.put (Linking.Guess.put T' (.inl (.inl (.inr (.table n y)))) u) (.inr (.name k)) N (.inr (.own k' u')) = T' (.inr (.own k' u')) := by
      rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]
    rw [put_ne _ _ (by cases u' <;> nofun), w.own]
    simp only [off]
    cases d : slot b.nums (u'.pair, h) with
    | some e => rw [slot_left d]
    | none => rw [slot_right d]; split; exacts [((w.fresh k new).2 u').symm, rfl]
  · have d' : k' ≠ k ∧ k' ∉ b.nums.map (·.2) := by simpa [and_comm] using d
    exact ⟨by rw [put_ne _ _ fun c => d'.1 (by cases c; rfl), put_ne _ _ (by nofun)]; exact (w.fresh k' d'.2).1,
      fun u' => by rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact (w.fresh k' d'.2).2 u'⟩
  · by_cases c : (n', y') = (n, y)
    · cases c; exact .inr ⟨z, hz, .inl mine⟩
    · exact w.unread n' y' (by rwa [put_ne _ _ fun d => c (by cases d; rfl)] at d)
  · rcases List.mem_append.1 d with d | d
    · exact (w.set e d).imp fun _ q => q.mono x₁ x₂
    cases List.mem_singleton.1 d
    refine ⟨N, put_self .., ne, u, v, ?_, k₂.mono x₂, k₁.mono x₁, ?_⟩ <;> rw [mine]
    exacts [(Known.ask (ν := bothLaw G m) (z := .inl (.inl (.inr (.table n y)))) (put_self ..) fun v => v).mono x₃,
      Known.ask (ν := belowLaw G) (z := .inl (.inr (.table n y))) (put_self ..) fun v => v]
  · rcases List.mem_append.1 d with d | d
    · exact w.there e d
    · cases List.mem_singleton.1 d; exact fun d => (up d).elim
  · have := w.lists
    cases late
    exacts [this, List.Forall₂.imp (fun _ _ ⟨d, e, d₁, d₂⟩ => ⟨d, e, slot_left d₁, d₂⟩) this]
theorem enter_new {i j h z} (u : z ∈ (s.enter W i j (some h)).named) :
    z ∈ s.named ∨ (z.i, z.j, z.h) = (i, j, h) ∧ (z.hidden → i ∉ s.vault.fallen ∧ j ∉ s.vault.fallen) := by
  rw [Chest.enter] at u; split at u
  · exact .inl u
  · exact (List.mem_append.1 u).imp id fun u => by cases List.mem_singleton.1 u; exact ⟨rfl, of_decide_eq_true⟩
theorem free_slot {i j : Party G} (ne : i ≠ j) (few : l.countP (·.2.1.1 = pairOf i j) < m) : ∃ k : Slot G m, k.1.1 = pairOf i j ∧ k ∉ l.map (·.2) := by
  by_contra! all
  have : (Finset.univ : Finset (Fin m)) ⊆ ((l.filter (·.2.1.1 = pairOf i j)).map (·.2.2)).toFinset := fun k _ => by
    obtain ⟨e, u, v⟩ := List.mem_map.1 (all (⟨_, pair_lt ne⟩, k) rfl)
    exact List.mem_toFinset.2 (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨u, by rw [v]; simp⟩, by rw [v]⟩)
  have := (Finset.card_le_card this).trans (List.toFinset_card_le _)
  rw [Finset.card_univ, Fintype.card_fin, List.length_map, ← List.countP_eq_length_filter] at this
  omega
/-- A call enters no name that needs a handle, or one such name gets a handle. -/
theorem numbered_cases (ok : Ghost.Ok flows c x) (inv : Inv W c s) (n : Listed s l) (few : ∀ q, l.countP (·.2.1.1 = q) + c.pairs q ≤ m) :
    numbered W s l x = l ∧ Listed (ahead W s x) l ∨ ∃ z k, numbered W s l x = l ++ [(z, k)] ∧ Listed (ahead W s x) (l ++ [(z, k)]) ∧ flows x ∧ flowIn k.1.1 x ∧
      k ∉ l.map (·.2) ∧ z.i ∉ s.vault.fallen ∧ z.j ∉ s.vault.fallen ∧ slot l (sign z) = none := by
  have inv' := inv_ahead ok.1 inv
  rcases x with _ | _ | _ | _ | _ | _ | ⟨i, _ | _ | _ | ⟨j, h, rid, out⟩ | _⟩
  rotate_left 9
  swap
  all_goals try exact .inl ⟨rfl, n⟩
  rw [ahead] at inv' ⊢; rw [numbered]
  by_cases f : i ∈ s.vault.fallen
  · rw [if_pos f, if_pos f]; exact .inl ⟨rfl, n⟩
  rw [if_neg f] at inv' ⊢; rw [if_neg f]
  cases h with
  | none => exact .inl ⟨rfl, n⟩
  | some h =>
  have g : Grows s (s.enter W i j (some h)) := grows_enter ..
  cases e : s.found W i j (some h) with
  | none => obtain ⟨z, u, v⟩ := s.enter_has W i j h; exact (List.find?_eq_none.1 e z u (decide_eq_true v)).elim
  | some z =>
  have hz := List.mem_of_find?_eq_some e
  have tz := List.find?_some e
  replace tz := of_decide_eq_true tz
  have each (z') (u : z' ∈ (s.enter W i j (some h)).named) : z' ∈ s.named ∨ z' = z := (enter_new u).imp id fun v => inv'.once _ u _ hz (v.1.trans tz.symm)
  have mem (e) (u : e ∈ l) : e.1 ∈ (s.enter W i j (some h)).named ∧ e.1.hidden ∧ e.2.1.1 = pairOf e.1.i e.1.j := ⟨g.named (n.mem e u).1, (n.mem e u).2⟩
  cases tz
  rw [Option.elim_some, number]
  split
  · next d =>
    obtain ⟨d₁, d₂⟩ := d.2.2.choose_spec
    have up := ((enter_new hz).resolve_left fun u => by have := n.all z u d.1; rw [d.2.1] at this; cases this).2 d.1
    refine .inr ⟨z, _, rfl, ⟨fun e u => (List.mem_append.1 u).elim (mem e) fun u => by cases List.mem_singleton.1 u; exact ⟨hz, d.1, d₁⟩,
      fun e u e' u' v => ?_, fun e u => (List.mem_append.1 u).elim (fun u => slot_left (n.first e u)) fun u => ?_, fun z' u v => ?_⟩,
      rfl, decide_eq_true d₁.symm, d₂, up.1, up.2, d.2.1⟩
    · rcases List.mem_append.1 u with u | u <;> rcases List.mem_append.1 u' with u' | u'
      · exact n.inj e u e' u' v
      · cases List.mem_singleton.1 u'; exact (d₂ (List.mem_map.2 ⟨e, u, v⟩)).elim
      · cases List.mem_singleton.1 u; exact (d₂ (List.mem_map.2 ⟨e', u', v.symm⟩)).elim
      · rw [List.mem_singleton.1 u, List.mem_singleton.1 u']
    · cases List.mem_singleton.1 u; rw [slot_right d.2.1, if_pos rfl]
    · rcases each z' u with u | rfl
      · obtain ⟨e, w⟩ := Option.isSome_iff_exists.1 (n.all z' u v); rw [slot_left w]; rfl
      · rw [slot_right d.2.1, if_pos rfl]; rfl
  · next d =>
    refine .inl ⟨rfl, mem, n.inj, n.first, fun z' u v => (each z' u).elim (n.all z' · v) fun w => ?_⟩
    subst w
    refine Option.isSome_iff_ne_none.2 fun w => d ⟨v, w, free_slot (inv'.fine _ u).ne ?_⟩
    have a := few (pairOf z'.i z'.j); have b := ok.2.2.1 (pairOf z'.i z'.j)
    simp only [flowIn, decide_true, Bool.toNat_true] at b
    omega
theorem sign_of_input {z z' : Named G} (f : Fine W s z) (f' : Fine W s z') (e : z'.mine.2 = z.mine.2 ∨ z'.theirs.2 = z.mine.2 ∨ z'.mine.2 = z.theirs.2) : sign z' = sign z := by
  rw [f.mine, f.theirs, f'.mine, f'.theirs] at e
  rcases e with e | e | e
  · obtain ⟨a, b, d⟩ : z'.i = z.i ∧ z'.j = z.j ∧ z'.h = z.h := by simpa using input_inj W f'.ne e
    rw [sign, sign, a, b, d]
  · obtain ⟨a, b, d⟩ : z'.j = z.i ∧ z'.i = z.j ∧ z'.h = z.h := by simpa using input_inj W f'.ne.symm e
    rw [sign, sign, a, b, d, pair_comm]
  · obtain ⟨a, b, d⟩ : z'.i = z.j ∧ z'.j = z.i ∧ z'.h = z.h := by simpa using input_inj W f'.ne e
    rw [sign, sign, a, b, d, pair_comm]
/-- The first use of a hidden name fixes its name in the box. -/
theorem planting (inv : Inv W c s') (g : Grows s s') (v : s'.vault = s.vault) (n : Listed s b.nums) {z k} (n' : Listed s' (b.nums ++ [(z, k)]))
    (new : k ∉ b.nums.map (·.2)) (ui : z.i ∉ s.vault.fallen) (uj : z.j ∉ s.vault.fallen) (none : slot b.nums (sign z) = none)
    (w : Tabs late s s.vault.fallen a b t T T') {q} {K : Low G Bool} {K' : Boths G m Bool}
    (h : ∀ T T', Tabs late s' s.vault.fallen a { b with nums := b.nums ++ [(z, k)] } t T T' → ord late q (lazy (belowLaw G) K T true) (lazy (bothLaw G m) K' T' true)) :
    ord late (q + 1) (lazy (belowLaw G) K T true) (lazy (bothLaw G m) K' T' true) := by
  obtain ⟨hz, hid, pk⟩ := n'.mem (z, k) (by simp)
  have f := inv.fine z hz
  have apart (z') (u : z' ∈ s.named) (e : z'.mine.2 = z.mine.2 ∨ z'.theirs.2 = z.mine.2 ∨ z'.mine.2 = z.theirs.2) : False := by
    have f' := inv.fine z' (g.named u)
    have e := sign_of_input f f' e
    have := n.all z' u (by_contra fun d => by
      have d := v ▸ f'.down d
      rcases pair_cases (congrArg Prod.fst e) with p | p <;> obtain ⟨p₁, p₂⟩ := Prod.mk.inj p <;> rw [p₁, p₂] at d
      exacts [d.elim ui uj, d.elim uj ui])
    rw [e, none] at this; cases this
  obtain ⟨i, y, e₁, e₂, e₃, e₄, -⟩ := f.sent hid
  have mine : z.mine = (.inr i, z.mine.2) := Prod.ext e₁ rfl
  have empty : T (.inl (.inr (.table i z.mine.2))) = Option.none := by_contra fun d => by
    rcases w.unread i _ d with u | ⟨z', u, e⟩
    · obtain ⟨_, e', u⟩ := (inv.shown i).1 (g.shown u)
      cases e₂.symm.trans e'; rw [e₃, e₄, v] at u; exact u.elim ui uj
    · exact apart z' u (e.imp (fun e => by rw [e]) fun e => .inl (by rw [e]))
  have free (e) (u : e ∈ b.nums) : e.1.mine ≠ (.inr i, z.mine.2) := fun d => apart _ (n.mem e u).1 (.inl (by rw [d]))
  refine touch (p := z.theirs) (mean_ord _ _) (w.mono g fun _ => id) (fun e u d => apart _ (n.mem e u).1 (.inr (.inr (congrArg Prod.snd d))))
    (fun k e => .inr ⟨z, hz, .inr (Prod.ext e rfl)⟩) (fun d => ?_) empty fun p T T' w k₁ k₂ e => ?_
  · have := input_inj W f.ne.symm ((f.theirs.symm.trans (congrArg Prod.snd d)).trans f.mine)
    exact f.ne (congrArg Prod.fst this).symm
  have e' := (w.same (.inl (.inr (.table i z.mine.2))) ⟨nofun, fun _ u => by cases u <;> nofun, fun _ _ d => by cases d; exact free⟩).symm.trans e
  rw [← fill_true K e, ← fill_true K' e']
  refine (avg_plant p _).symm ▸ mean_ord late _ _ _ _ _ fun u _ => ?_
  rw [← fill_true K' (z := .inr (.name k)) ((put_ne _ _ (by nofun)).trans (w.fresh k new).1)]
  exact ord_priced (s'.vault.keys.1 k.1.1) (fun _ => PMF.coe_le_one _ _) fun N ne =>
    h _ _ (w.plant hz mine new (fun d => (opened_pair (pk ▸ d)).elim ui uj) free e k₁ k₂ ne)

/-! ## The steps -/
theorem Sound.back (g : Grows s s') (h : Sound s'.ring) : Sound s.ring :=
  ⟨(g.made.map _).sublist.nodup h.1, fun y u v => h.2 y (g.made.subset u) (g.tried v)⟩
theorem leaves_lost {Z A : Type} {V : Z → Type} (h : ¬ Sound (ahead W s x).ring) (r : (y : Atom G) → Prog Z V y.Ans) (f : x.Ans × Chest G → A) {P : A → Prop}
    (u : ∀ y, ¬ Sound y.2.ring → P (f y)) : Leaves P (f <$> (code W x s).via r) :=
  leaves_bind (leaves_via (stays G W s x).2 r) fun y g => u y fun v => h (v.back g)
def Rel (W : Gear G) (late : Bool) (c : Ghost G) (s : Chest G × Shown G) (T : Tab (Below G)) (t : (Chest G × Aux G m) × Names G m) (T' : Tab (Both G m)) : Prop :=
  t.1.1 = s.1 ∧ Inv W c s.1 ∧ Sound s.1.ring ∧ Listed s.1 t.1.2.nums ∧ (∀ q, t.1.2.nums.countP (·.2.1.1 = q) + c.pairs q ≤ m) ∧
    Tabs late s.1 s.1.vault.fallen s.2 t.1.2 t.2 T T'
theorem run_ahead : (plain late).run s a = (plain late).run (ahead W s x) a ∧
    boxRun side (askIn late t) (evalIn late) s b = boxRun side (askIn late t) (evalIn late) (ahead W s x) b := by
  unfold ahead; split
  · split
    · exact ⟨rfl, rfl⟩
    · rename_i i j h _ _ _
      obtain ⟨n, t, e⟩ := s.enter_eq W i j h
      rw [e]; exact ⟨funext fun y => by cases y <;> rfl, funext fun y => by cases y <;> rfl⟩
  · exact ⟨rfl, rfl⟩
variable {K : x.Ans × Chest G × Shown G → Low G Bool} {K' : x.Ans × (Chest G × Aux G m) × Names G m → Boths G m Bool}
theorem tail (ok : Ghost.Ok flows c x) (inv : Inv W c s) (sound : Sound (ahead W s x).ring) (n : Listed (ahead W s x) b.nums)
    (few : ∀ q, b.nums.countP (·.2.1.1 = q) + (c.pairs q - (flowIn q x).toNat) ≤ m) (f : s.vault.fallen ⊆ F) (f' : ∀ s', After W s x s' → s'.vault.fallen ⊆ F)
    (h : ∀ r s T t T', Rel W late (Ghost.next flows c x r) s T t T' →
      ord late (Ghost.next flows c x r).cost (lazy (belowLaw G) (K (r, s)) T true) (lazy (bothLaw G m) (K' (r, t)) T' true))
    (lost : ∀ r (s : Chest G × Shown G) T, ¬ Sound s.1.ring → lazy (belowLaw G) (K (r, s)) T true = 0)
    (lost' : ∀ r (t : (Chest G × Aux G m) × Names G m) T', ¬ Sound t.1.1.ring → lazy (bothLaw G m) (K' (r, t)) T' true = 0) :
    ∀ T T', Tabs late (ahead W s x) F a b t T T' → ord late (c.cost - (flows x).toNat)
      (lazy (belowLaw G) ((fun y => (y.1, y.2, a)) <$> (code W x s).via ((plain late).run s a) >>= K) T true)
      (lazy (bothLaw G m) ((fun y => (y.1, (y.2, b), t)) <$> (code W x s).via (boxRun side (askIn late t) (evalIn late) s b) >>= K') T' true) := by
  obtain ⟨-, v, only, ends, -⟩ := keeps G W flows c s x ok inv
  rw [bind_map_left, bind_map_left, (run_ahead (W := W) (x := x) (b := b) (t := t)).1, (run_ahead (W := W) (x := x) (a := a)).2]
  refine tie_via (mean_ord _ _) (tie_atom (mean_ord _ _) (inv_ahead ok.1 inv) sound n (v ▸ f)) only ends fun r T T' u w => ?_
  by_cases d : Sound r.2.ring
  · exact h r.1 (r.2, a) T ((r.2, b), t) T' ⟨rfl, u.1, d, { n with mem := u.2.same ▸ n.mem, all := u.2.same ▸ n.all }, few, w.mono u.2.toGrows (f' _ u.2)⟩
  · rw [lost r.1 (r.2, a) T d, lost' r.1 ((r.2, b), t) T' d]; exact ord_same ..
theorem plant_step (c : Ghost G) (x : Svc G) (s T t T') (K : x.Ans × Chest G × Shown G → Low G Bool) (K' : x.Ans × (Chest G × Aux G m) × Names G m → Boths G m Bool)
    (ok : Ghost.Ok flows c x) (rel : Rel W late c s T t T')
    (h : ∀ r s T t T', Rel W late (Ghost.next flows c x r) s T t T' →
      ord late (Ghost.next flows c x r).cost (lazy (belowLaw G) (K (r, s)) T true) (lazy (bothLaw G m) (K' (r, t)) T' true))
    (lost : ∀ r (s : Chest G × Shown G) T, ¬ Sound s.1.ring → lazy (belowLaw G) (K (r, s)) T true = 0)
    (lost' : ∀ r (t : (Chest G × Aux G m) × Names G m) T', ¬ Sound t.1.1.ring → lazy (bothLaw G m) (K' (r, t)) T' true = 0) :
    ord late c.cost (lazy (belowLaw G) ((plain late).host W x s >>= K) T true)
      (lazy (bothLaw G m) (Law.nest ((boxWay G W m).host W) (below late) x t >>= K') T' true) := by
  obtain ⟨s, a⟩ := s; obtain ⟨⟨s₀, b⟩, t⟩ := t
  obtain ⟨e, inv, sound, n, few, w⟩ := rel
  obtain rfl : s₀ = s := e
  dsimp only at few
  have few' (q) : b.nums.countP (·.2.1.1 = q) + (c.pairs q - (flowIn q x).toNat) ≤ m := (Nat.add_le_add_left (Nat.sub_le ..) _).trans (few q)
  rw [nest_below, Way.host, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
  by_cases fall : ∃ j, x = .fall j ∧ j ∉ s₀.vault.fallen
  · obtain ⟨j, rfl, up⟩ := fall
    obtain ⟨d, b', t', d₁, d₂, d₃, d₄, d₅⟩ := shown_all inv sound (showing s₀ j)
      (fun z u => ⟨(List.mem_filter.1 u).1, (of_decide_eq_true (List.mem_filter.1 u).2).1⟩) a b t n w
    have k₁ : Known (belowLaw G) ((plain late).pre (.fall j) s₀ a) (if late then a ++ d else a) T := by
      cases late
      · exact Known.pure _ _
      · simp only [plain, up, not_false_eq_true, and_self, if_true]; exact d₁.map _
    have k₂ : Known (bothLaw G m) (((boxWay G W m).pre (.fall j) s₀ b).serve (below late) t) (b', t') T' := by
      simp only [boxWay, if_neg up]; exact d₂
    rw [known_then k₁, known_then k₂]
    refine tail (F := s₀.vault.fallen ++ [j]) ok inv sound (d₃ ▸ n) (d₃ ▸ few') (List.subset_append_left ..)
      (fun s' u i v => by simpa using (u.fell j rfl i).1 v) h lost lost' T T' { d₄ with there := fun e u v => ?_ }
    rw [d₃] at u
    by_cases old : Sealed.Opened s₀.vault.fallen e.2.1.1
    · exact d₅ e u (.inl (w.there e u old))
    refine d₅ e u (.inr (List.mem_filter.2 ⟨(n.mem e u).1, decide_eq_true ⟨(n.mem e u).2.1, ?_⟩⟩))
    rw [← (n.mem e u).2.2, Chest.mate, if_neg old]
    simp only [Sealed.Opened, List.mem_append, List.mem_singleton, not_or] at v old
    split_ifs with p₁ p₂
    exacts [rfl, rfl, by tauto]
  have e₁ : (plain late).pre x s₀ a = pure a := by
    cases x with
    | fall j => exact if_neg fun u => fall ⟨j, rfl, u.2⟩
    | _ => rfl
  have e₂ : (boxWay G W m).pre x s₀ b = pure { b with nums := numbered W s₀ b.nums x } := by
    cases x with
    | fall j => exact if_pos (by_contra fun u => fall ⟨j, rfl, u⟩)
    | _ => rfl
  have f' (s') (u : After W s₀ x s') : s'.vault.fallen ⊆ s₀.vault.fallen := fun i v => by
    by_cases d : ∃ j, x = .fall j
    · obtain ⟨j, d⟩ := d
      exact ((u.fell j d i).1 v).elim id fun p => by_contra fun q => fall ⟨j, d, p ▸ q⟩
    · exact u.stand (fun j p => d ⟨j, p⟩) ▸ v
  rw [e₁, e₂, pure_bind]
  show ord _ _ _ (lazy _ ((fun y => (y.1, (y.2, { b with nums := numbered W s₀ b.nums x }), t)) <$>
    (code W x s₀).via (boxRun side (askIn late t) (evalIn late) s₀ { b with nums := numbered W s₀ b.nums x }) >>= K') T' true)
  by_cases sound' : Sound (ahead W s₀ x).ring
  swap
  · rw [lost_zero (K := K) (L := fun y => ¬ Sound y.2.1.ring) (leaves_lost sound' _ _ fun _ => id) (fun y T => lost y.1 y.2 T),
      lost_zero (K := K') (L := fun y => ¬ Sound y.2.1.1.ring) (leaves_lost sound' _ _ fun _ => id) fun y T => lost' y.1 y.2 T]
    exact ord_same ..
  have g := ahead_both (W := W) (s := s₀) x
  rcases numbered_cases ok inv n few with ⟨e, n'⟩ | ⟨z, k, e, n', p₁, p₂, new, ui, uj, none⟩ <;> rw [e]
  · exact ord_mono (tail ok inv sound' n' few' (fun _ => id) f' h lost lost' T T' (w.mono g.1 fun _ => id)) (Nat.sub_le ..)
  refine ord_mono (planting (inv_ahead ok.1 inv) g.1 g.2 n n' new ui uj none w
    (tail (b := { b with nums := b.nums ++ [(z, k)] }) ok inv sound' n' (fun q => ?_) (fun _ => id) f' h lost lost')) ?_
  · have := few q; have := few' q; have := ok.2.2.1 q
    rw [List.countP_append, List.countP_singleton]
    split
    · next d => obtain rfl := of_decide_eq_true d; rw [p₂, Bool.toNat_true] at *; omega
    · omega
  · have := ok.2.2.2; rw [p₁, Bool.toNat_true] at *; omega
theorem plant_all (late) {P r n} {B : Caller (Svc.Ans (G := G))} (good : Good flows (B ()) (start P r m n)) (k x) :
    ord late n (rest (belowLaw G) ((plain late).host W) verdict (B ()) ({ vault := { keys := k }, ring := { seeds := x } }, []) fun _ => none)
      (rest (bothLaw G m) (Law.nest ((boxWay G W m).host W) (below late)) (fun b t => verdict b t.1) (B ())
        (({ vault := { keys := k }, ring := { seeds := x } }, {}), []) fun _ => none) := by
  refine along (good_draw flows) (good_ask flows) (fun c => ord late c.cost) (fun _ => mean_ord _ _) (Rel W late) (fun s => ¬ Sound s.1.ring) (fun t => ¬ Sound t.1.1.ring)
    (fun x s u => leaves_bind (leaves_true _) fun _ _ => leaves_lost (fun v => u (v.back (ahead_both x).1)) _ _ fun _ => id) (fun a s u => by simp [verdict, u])
    (fun x t u => ?_) (fun a s u => by simp [verdict, u]) (fun c a s T t T' u => ?_) plant_step (B ()) _ _ _ _ _ good ⟨rfl, ?_, ⟨.nil, fun _ u => (nomatch u)⟩,
      ⟨fun _ u => (nomatch u), fun _ u => (nomatch u), fun _ u => (nomatch u), fun _ u => (nomatch u)⟩, fun _ => (Nat.zero_add _).le,
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => ⟨rfl, fun _ => rfl⟩, fun _ _ u => (u rfl).elim, fun _ u => (nomatch u), fun _ u => (nomatch u),
        fun _ u => (nomatch u), ?_⟩⟩
  · obtain ⟨⟨s, b⟩, t⟩ := t
    rw [nest_below]; exact leaves_bind (leaves_true _) fun _ _ => leaves_lost (fun v => u (v.back (ahead_both x).1)) _ _ fun _ => id
  · rw [verdict, verdict, u.1]; exact ord_same ..
  · exact ⟨rfl, nofun, nofun, nofun, nofun, nofun, nofun, nofun, fun _ => ⟨nofun, nofun⟩, nofun, nofun⟩
  · cases late; exacts [rfl, .nil]
theorem planted : Planted := fun G W P r m n B good => by
  rw [boxed_eq, boxed_eq]
  exact ⟨mean_le _ _ _ _ _ fun k _ => mean_le _ _ _ _ _ fun x _ => plant_all false good k x,
    mean_ge _ _ _ _ fun k _ => mean_ge _ _ _ _ fun x _ => plant_all true good k x⟩
end MoulinMajority.Adaptive.Sealed.Keys.Veiled
