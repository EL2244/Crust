import MoulinMajority.Sealed.Adaptive.Moves.Proof.TablesSpare
import MoulinMajority.Sealed.Adaptive.Moves.Proof.TablesPlantRead
/-! # A key that a fall shows is unread before, so it was seldom in use in the open -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Veiled
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Adaptive.OnBytes (PairPoint)
open MoulinMajority.Adaptive.Sealed.OnBytes.Thin (pair_comm opened_pair)
open MoulinMajority.Linking.Name (rest Known)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type} {W : Gear G} {c : Ghost G} {s s' : Trunk G} {x : Svc G} {T : Tab (Below G)} {Q Q' : Named G → Prop} {F : List (Party G)}
attribute [local irreducible] pairOf
set_option exponentiation.threshold 600
namespace Clash

/-! ## Reads ahead -/
section
variable {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {P : Z → Prop} {I : Tab V → Prop}
/-- A program that draws nothing is read ahead on both sides. -/
theorem read_ahead (keep : ∀ T z v, P z → I T → I (put T z v)) {p : Prog Z V α} (n : NoDraw p) (o : Only P p) {X Y : Prog Z V Bool} {d} : ∀ T, I T →
    (∀ b T₁, I T₁ → Common.Ext T T₁ → Known ν p b T₁ → lazy ν X T₁ true ≤ lazy ν Y T₁ true + d) → lazy ν X T true ≤ lazy ν Y T true + d := by
  induction p with
  | ret a => exact fun T i h => h a T i (.refl T) (Known.pure a T)
  | draw => exact n.elim
  | ask z k ih =>
    intro T i h
    have one (v T₀) (e : Common.Ext T T₀) (i₀ : I T₀) (u : T₀ z = some v) := ih v (n v) (o.2 v) T₀ i₀ fun b T₁ i₁ e₁ w =>
      h b T₁ i₁ (e.trans e₁) (Known.bind (Known.ask (e₁ _ _ u) id) w)
    cases e : T z with
    | some v => exact one v T (.refl T) i e
    | none => rw [← fill_true X e, ← fill_true Y e, ← avg_plus]; exact avg_le_avg fun v _ => one v _ (ext_update e v) (keep T z v o.1 i) (put_self ..)
theorem tie_same (keep : ∀ T z v, P z → I T → I (put T z v)) {p : Prog Z V α} (h : Only P p) (d : ℝ≥0∞) :
    Tie ν ν (fun x y => x ≤ y + d) (fun T T' => T = T' ∧ I T) p p := by
  rintro K K' u T _ ⟨rfl, w⟩
  exact MoulinMajority.Sealed.both_only keep h (fun r T v => u r T T ⟨rfl, v⟩) T w
theorem known_length {f : α → Prog Z V β} {l : List α} {r T} (h : Known ν (l.mapM f) r T) : r.length = l.length := by
  have : Leaves (fun r => r.length = l.length) (l.mapM f) := by
    clear h
    induction l with
    | nil => exact rfl
    | cons a l ih => rw [List.mapM_cons]; exact leaves_bind (leaves_true _) fun _ _ => leaves_bind ih fun _ e => congrArg (· + 1) e
  exact leaves_of_path this (r, T) (by rw [h T (.refl T)]; exact (PMF.mem_support_pure_iff ..).2 rfl)
end

/-! ## The tables that were read -/
/-- The table of a ciphertext that a fall has shown, or a point of a name in Q. -/
def Met (s : Trunk G) (Q : Named G → Prop) (n : ℕ) (y : Bytes) : Prop := n ∈ s.ring.shown ∨ ∃ z ∈ s.named, Q z ∧ (z.mine = (.inr n, y) ∨ z.theirs = (.inr n, y))
def Safe (s : Trunk G) (Q : Named G → Prop) (z : At G) : Prop := ∀ n y, z = .inl (.inr (.table n y)) → Met s Q n y
def Unread (s : Trunk G) (Q : Named G → Prop) (T : Tab (Below G)) : Prop := ∀ n y, T (.inl (.inr (.table n y))) ≠ none → Met s Q n y
def Down (F : List (Party G)) (z : Named G) : Prop := z.i ∈ F ∨ z.j ∈ F
theorem Unread.put (T : Tab (Below G)) (z v) (a : Safe s Q z) (h : Unread s Q T) : Unread s Q (put T z v) := fun n y u => by
  by_cases e : z = .inl (.inr (.table n y))
  exacts [a n y e, h n y (by rwa [put_ne _ _ (Ne.symm e)] at u)]
theorem Met.mono {n y} (h : Met s Q n y) (g : Grows s s') (q : ∀ z, Q z → Q' z) : Met s' Q' n y := h.imp (g.shown ·) fun ⟨z, m, a, b⟩ => ⟨z, g.named m, q z a, b⟩
theorem Unread.mono (h : Unread s Q T) (g : Grows s s') (q : ∀ z, Q z → Q' z) : Unread s' Q' T := fun n y u => (h n y u).mono g q
theorem safe_read {p : PairPoint} (h : ∀ n, p.1 = .inr n → Met s Q n p.2) : Only (Safe s Q) (Chest.read peek p) := by
  obtain ⟨k | n, y⟩ := p
  exacts [⟨nofun, fun _ => trivial⟩, ⟨fun _ _ e => by cases e; exact h n rfl, fun _ => trivial⟩]
theorem safe_value {z} (m : z ∈ s.named) (q : Q z) : Only (Safe s Q) (Chest.value peek z) :=
  (safe_read fun _ e => .inr ⟨z, m, q, .inl (Prod.ext e rfl)⟩).bind fun _ => (safe_read fun _ e => .inr ⟨z, m, q, .inr (Prod.ext e rfl)⟩).bind fun _ => trivial
theorem safe_owned (o p) (u : Use G) : Only (Safe s Q) (owned peek o p u) := by rcases u with (_ | _ | _) | _ <;> exact ⟨nofun, fun _ => trivial⟩
theorem safe_run {a} (g : Grows s s') (fine : ∀ z ∈ s'.named, Fine s' z) (f : s'.vault.fallen ⊆ F) (y : Atom G) (fit : Fit s' x y) :
    Only (Safe s' (Down F)) ((plain true).run s a y) := by
  cases y with
  | ora | cell => exact ⟨nofun, fun _ => trivial⟩
  | extra y => exact ⟨fun _ _ e => by cases e; exact fit.elim, fun _ => trivial⟩
  | half => exact safe_read fun _ e => .inl (g.shown (point_shown e))
  | value z => exact safe_value fit.1 (((fine z fit.1).down fit.2).imp (f ·) (f ·))
  | use => exact safe_owned ..
  | keyed y u =>
    show Only _ (Option.elim (a.find? _) _ _)
    cases a.find? _
    exacts [by cases u <;> exact ⟨nofun, fun _ => trivial⟩, safe_owned ..]

/-! ## The keys behind hidden names -/
/-- The key behind z was read, and is not in l. -/
def Apart (l : List Dig) (T : Tab (Below G)) (z : Named G) : Prop :=
  ∃ p q, Known (belowLaw G) (Chest.read peek z.mine) p T ∧ Known (belowLaw G) (Chest.read peek z.theirs) q T ∧ joined p q ∉ l
theorem Apart.mono {l z T'} (h : Apart l T z) (e : Common.Ext T T') : Apart l T' z := let ⟨p, q, a, b, n⟩ := h; ⟨p, q, a.mono e, b.mono e, n⟩
theorem Apart.twin {l} {z z' : Named G} (h : Apart l T z') (a : z.mine = z'.theirs) (b : z.theirs = z'.mine) : Apart l T z :=
  let ⟨p, q, k, k', n⟩ := h; ⟨q, p, a ▸ k', b ▸ k, joined_comm p q ▸ n⟩
theorem mass_joined (l : List Dig) (w : Stream) : avg (unif Stream) (fun u => ind (joined u w ∈ l)) ≤ l.length * .ofReal (1 / 2 ^ 512) := by
  rw [avg_plant w]; simp only [joined_plant, avg_const]; exact dig_mem l
/-- The keys behind hidden names between standing parties are read ahead, and seldom lie in l. -/
theorem values_ahead (fit : G.Fit) (inv : Inv c s) (sound : Sound s) (l : List Dig) {S : List (Named G)}
    (up : ∀ z ∈ S, z ∈ s.named ∧ z.hidden ∧ ¬ Down s.vault.fallen z) {X Y : Low G Bool} {d} (L : List (Named G)) (sub : L ⊆ S) :
    ∀ T, Unread s (fun z => Down s.vault.fallen z ∨ z ∈ S ∧ Apart l T z) T →
      (∀ T₁, Common.Ext T T₁ → Unread s (fun z => Down s.vault.fallen z ∨ z ∈ S ∧ Apart l T₁ z) T₁ → (∀ z ∈ L, Apart l T₁ z) →
        lazy (belowLaw G) X T₁ true ≤ lazy (belowLaw G) Y T₁ true + d) →
      lazy (belowLaw G) X T true ≤ lazy (belowLaw G) Y T true + (d + L.length * (l.length * .ofReal (1 / 2 ^ 512))) := by
  induction L with
  | nil => intro T u h; rw [List.length_nil, Nat.cast_zero, zero_mul, add_zero]; exact h T (.refl T) u nofun
  | cons z L ih =>
    intro T u h
    have next (T₁) (e : Common.Ext T T₁) (u₁) (a : Apart l T₁ z) := ih (fun _ m => sub (.tail _ m)) T₁ u₁ fun T₂ e₂ u₂ w =>
      h T₂ (e.trans e₂) u₂ (List.forall_mem_cons.2 ⟨a.mono e₂, w⟩)
    rw [List.length_cons, Nat.cast_succ, add_one_mul, ← add_assoc d]
    by_cases A : Apart l T z
    · exact (next T (.refl T) u A).trans (add_le_add le_rfl le_self_add)
    obtain ⟨hz, hid, st⟩ := up z (sub (.head _))
    have f := inv.fine z hz
    obtain ⟨n, y, e₁, e₂, e₃, e₄, -⟩ := f.sent hid
    have mine : z.mine = (.inr n, z.mine.2) := Prod.ext e₁ rfl
    have empty : T (.inl (.inr (.table n z.mine.2))) = none := by_contra fun o => by
      rcases u n _ o with w | ⟨z', m, q, e⟩
      · obtain ⟨_, e', w⟩ := (inv.shown n).1 w
        cases e₂.symm.trans e'; rw [e₃, e₄] at w; exact st w
      obtain ⟨p, v⟩ := Prod.mk.inj (sign_of_input fit sound.2 f (inv.fine z' m) (e.imp (fun e => by rw [e]) fun e => .inl (by rw [e])))
      rcases pair_cases p with p | p <;> obtain ⟨p₁, p₂⟩ := Prod.mk.inj p
      · obtain rfl := inv.once _ m _ hz (by rw [p₁, p₂, v])
        exact q.elim st fun q => A q.2
      · refine q.elim (fun q => st (by rw [Down, p₁, p₂] at q; exact q.symm)) fun q => A (q.2.twin ?_ ?_)
        exacts [(twin_points inv sound.1 m hz (up _ q.1).2.1 hid (by rw [p₁, p₂, v])).symm, twin_points inv sound.1 hz m hid (up _ q.1).2.1 (by rw [p₁, p₂, v])]
    have ne : z.theirs ≠ (.inr n, z.mine.2) := fun e =>
      f.ne (congrArg Prod.fst (input_inj fit sound.2 (Member.symm f.bound) f.bound ((f.theirs.symm.trans (congrArg Prod.snd e)).trans f.mine))).symm
    refine read_ahead (p := Chest.read peek z.theirs) (P := fun c => ∀ n y, c = .inl (.inr (.table n y)) → z.theirs = (.inr n, y))
      (I := fun T₁ => ∀ n y, T₁ (.inl (.inr (.table n y))) ≠ none → T (.inl (.inr (.table n y))) ≠ none ∨ z.theirs = (.inr n, y))
      (fun T₁ c v a b n y o => ?_) (noDraw_read _) ?_ T (fun _ _ => .inl) fun w T₁ i e k => ?_
    · by_cases e : c = .inl (.inr (.table n y))
      exacts [.inr (a n y e), b n y (by rwa [put_ne _ _ (Ne.symm e)] at o)]
    · generalize z.theirs = p
      obtain ⟨k | n, y⟩ := p
      exacts [⟨nofun, fun _ => trivial⟩, ⟨fun _ _ e => by cases e; rfl, fun _ => trivial⟩]
    have empty' : T₁ (.inl (.inr (.table n z.mine.2))) = none := by_contra fun o => (i _ _ o).elim (· empty) ne
    rw [← fill_true X empty', ← fill_true Y empty', ← add_assoc]
    refine avg_bad (unif Stream) (fun v => joined v w ∈ l) (fun _ => PMF.coe_le_one _ _) (fun v b => ?_) (mass_joined l w)
    have e' := ext_update empty' v
    have a : Apart l (put T₁ (.inl (.inr (.table n z.mine.2))) v) z :=
      ⟨v, w, by rw [mine]; exact Known.ask (ν := belowLaw G) (z := .inl (.inr (.table n z.mine.2))) (put_self ..) fun v => v, k.mono e', b⟩
    refine next _ (e.trans e') (fun n' y' o => ?_) a
    by_cases w : (n', y') = (n, z.mine.2)
    · cases w; exact .inr ⟨z, hz, .inr ⟨sub (.head _), a⟩, .inl mine⟩
    rw [put_ne _ _ fun d => w (by cases d; rfl)] at o
    exact (i _ _ o).elim (fun o => (u _ _ o).mono (.refl s) fun _ q => q.imp id fun q => ⟨q.1, q.2.mono (e.trans e')⟩)
      fun o => .inr ⟨z, hz, .inr ⟨sub (.head _), a⟩, .inr o⟩
theorem known_all {l} (L : List (Named G)) (h : ∀ z ∈ L, Apart l T z) :
    ∃ d, Known (belowLaw G) (L.mapM fun z => (sign z, ·) <$> Chest.value peek z) d T ∧ ∀ y ∈ d, y.2 ∉ l := by
  induction L with
  | nil => exact ⟨[], Known.pure _ _, nofun⟩
  | cons z L ih =>
    obtain ⟨p, q, k, k', a⟩ := h z (.head _); obtain ⟨d, d₁, d₂⟩ := ih fun z m => h z (.tail _ m)
    have b : Known (belowLaw G) (Chest.value peek z) (joined p q) T := k.bind (k'.bind (Known.pure _ _))
    exact ⟨(sign z, joined p q) :: d, by rw [List.mapM_cons]; exact (b.map _).bind (d₁.bind (Known.pure _ _)), List.forall_mem_cons.2 ⟨a, d₂⟩⟩
/-- The fall of j keeps the route of a key that it does not show. -/
theorem routed_same {k : Vault G} {j} {a d : Shown G} {y} (h₁ : ∀ i, ¬ OnBytes.Opened k.fallen (pairOf j i) → k.keys.1 (pairOf j i) ≠ y) (h₂ : ∀ z ∈ d, z.2 ≠ y) :
    routed { k with fallen := k.fallen ++ [j] } (a ++ d) y = routed k a y := by
  have e : Vault.spare { k with fallen := k.fallen ++ [j] } y = Vault.spare k y := by
    rw [Vault.spare, Vault.spare, List.flatMap_append, List.find?_append]
    cases e : (k.fallen.flatMap fun i => (List.finRange G.n).map (pairOf i)).find? (k.keys.1 · = y) with
    | some => rfl
    | none =>
      refine List.find?_eq_none.2 fun p m u => ?_
      obtain ⟨i, -, rfl⟩ : ∃ i ∈ List.finRange G.n, pairOf j i = p := by simpa using m
      refine h₁ i (fun o => List.find?_eq_none.1 e _ (List.mem_flatMap.2 ?_) u) (of_decide_eq_true u)
      exact (opened_pair o).elim (fun o => ⟨j, o, List.mem_map_of_mem (List.mem_finRange i)⟩) fun o => ⟨i, o, pair_comm i j ▸ List.mem_map_of_mem (List.mem_finRange j)⟩
  rw [routed, routed, e, List.find?_append, List.find?_eq_none.2 fun z m u => h₂ z m (of_decide_eq_true u), Option.or_none]
theorem mem_showing {j z} (m : z ∈ showing s j) : (z ∈ s.named ∧ z.hidden ∧ ¬ Down s.vault.fallen z) ∧ Down (s.vault.fallen ++ [j]) z := by
  obtain ⟨a, b⟩ := List.mem_filter.1 m
  obtain ⟨b, d⟩ := of_decide_eq_true b
  unfold Chest.mate at d
  split_ifs at d with c₁ c₂ c₃
  · cases d
  · exact ⟨⟨a, b, fun o => c₁ (pair_opened o)⟩, opened_pair (.inl (by simp [c₂]))⟩
  · exact ⟨⟨a, b, fun o => c₁ (pair_opened o)⟩, opened_pair (.inr (by simp [c₃]))⟩
  · cases d
theorem mass_spare (l : List Dig) (j : Party G) (P : Party G → Prop) :
    avg (unif (Spares G)) (fun κ => ind (∃ i ∈ List.finRange G.n, P i ∧ κ (pairOf j i) ∈ l)) ≤ G.n * (l.length * .ofReal (1 / 2 ^ 512)) := by
  refine (avg_mem _ _ _ fun i _ => (avg_le_avg fun _ _ => ind_mono And.right).trans ?_).trans_eq (by rw [List.length_finRange])
  rw [MoulinMajority.Sessions.avg_unif_set (· (pairOf j i)) (fun κ y => update κ (pairOf j i) y) (fun _ _ => update_self ..) fun _ _ => by simp]
  simp only [update_self, avg_const]; exact dig_mem l

/-! ## The steps -/
def gone (D : Finset (Party G)) : Svc G → Finset (Party G) | .fall j => insert j D | _ => D
def owed (N : ℕ) (D : Finset (Party G)) : ℝ≥0∞ := ((G.n - D.card) * (N * (G.n + N)) : ℕ) * .ofReal (1 / 2 ^ 512)
def Rel (N : ℕ) (c : Ghost G × Finset (Party G)) (s : Trunk G × Shown G) (T : Tab (Below G)) (t : Trunk G × Shown G × Bool) (T' : Tab (Below G)) : Prop :=
  t = (s.1, s.2, false) ∧ T = T' ∧ Inv c.1 s.1 ∧ Sound s.1 ∧ c.2 = s.1.vault.fallen.toFinset ∧ s.1.named.length + c.1.cost ≤ N ∧ Unread s.1 (Down s.1.vault.fallen) T
theorem length_ahead : (ahead W s x).named.length ≤ s.named.length + (flows x).toNat := by
  unfold ahead; split
  · split
    · exact Nat.le_add_right ..
    rename_i i j h _ _ _ _
    cases h with
    | none => exact Nat.le_add_right ..
    | some h =>
      rw [Trunk.entered, Chest.enter]; split
      exacts [Nat.le_add_right .., (List.length_append ..).le]
  · exact Nat.le_add_right ..
theorem step (fit : G.Fit) {N : ℕ} (c : Ghost G × Finset (Party G)) (x : Svc G) (s T t T') (K : x.Ans × Trunk G × Shown G → Low G Bool)
    (K' : x.Ans × Trunk G × Shown G × Bool → Low G Bool) (ok : Ghost.Ok flows c.1 x) (rel : Rel N c s T t T')
    (h : ∀ r s T t T', Rel N (c.1.next flows x r, gone c.2 x) s T t T' → lazy (belowLaw G) (K (r, s)) T true ≤ lazy (belowLaw G) (K' (r, t)) T' true + owed N (gone c.2 x))
    (lost : ∀ r (s : Trunk G × Shown G) T, ¬ Sound s.1 → lazy (belowLaw G) (K (r, s)) T true = 0) :
    lazy (belowLaw G) ((plain true).anew W x s >>= K) T true ≤ lazy (belowLaw G) (flagged.anew W x t >>= K') T' true + owed N c.2 := by
  obtain ⟨s, a⟩ := s; obtain ⟨c, D⟩ := c
  obtain ⟨rfl, rfl, inv, sound, rfl, few, un⟩ := rel
  dsimp only at *
  have tail (κ) (a : Shown G) (T) (un : Unread s (Down (downed s x)) T) :
      lazy (belowLaw G) ((fun y => (y.1, y.2, a)) <$> (code W x (mix s κ)).via ((plain true).run (mix s κ) a) >>= K) T true ≤
        lazy (belowLaw G) ((fun y => (y.1, y.2, a, false)) <$> (code W x (mix s κ)).via ((plain true).run (mix s κ) a) >>= K') T true +
          owed N (gone s.vault.fallen.toFinset x) := by
    obtain ⟨g, v, only, ends, fine⟩ := keeps G W flows c (mix s κ) x ok { inv with fine := fun z m => { inv.fine z m with } }
    have d : downed (mix s κ) x = downed s x := by cases x <;> rfl
    rw [bind_map_left, bind_map_left]
    refine tie_via (mean_le _) (fun y q => tie_same Unread.put (safe_run (F := downed s x) g fine ?_ y q) _) only ends (fun r T T' q w => ?_) T T
      ⟨rfl, Unread.mono (s := mix s κ) un g fun _ => id⟩
    · rw [v]; cases x <;> first | exact fun _ => id | exact List.subset_append_left ..
    by_cases b : Sound r.2
    swap
    · rw [lost r.1 (r.2, a) T b]; exact zero_le
    refine h r.1 (r.2, a) T _ T' ⟨rfl, w.1, q.1, b, Finset.ext fun i => ?_, ?_, w.2.mono q.2.toGrows fun z o => o.imp ((q.2.down _).2 <| d ▸ ·) ((q.2.down _).2 <| d ▸ ·)⟩
    · rw [List.mem_toFinset, q.2.down, d]; cases x <;> simp [gone, downed, or_comm]
    · have := length_ahead (W := W) (s := mix s κ) (x := x); have := ok.2.2.2
      rw [q.2.same]; change _ ≤ s.named.length + _ at *; dsimp only [Ghost.next]; omega
  by_cases fall : ∃ j, x = .fall j ∧ j ∉ s.vault.fallen
  swap
  · have e₁ (κ) : (plain true).pre x (mix s κ) a = pure a := by
      cases x with
      | fall j => exact if_neg fun u => fall ⟨j, rfl, u.2⟩
      | _ => rfl
    have e₂ (κ) : flagged.pre x (mix s κ) (a, false) = pure (a, false) := by
      cases x with
      | fall j => exact if_neg fun u => fall ⟨j, rfl, u⟩
      | _ => rfl
    have e₃ : gone s.vault.fallen.toFinset x = s.vault.fallen.toFinset := by
      cases x with
      | fall j => exact Finset.insert_eq_of_mem (List.mem_toFinset.2 (by_contra fun u => fall ⟨j, rfl, u⟩))
      | _ => rfl
    refine (lazy_drawn ..).trans_le (le_trans ?_ (add_le_add (lazy_drawn ..).ge le_rfl))
    rw [← avg_plus, ← e₃]
    refine avg_le_avg fun κ _ => ?_
    show lazy _ (Way.host W _ x _ >>= K) T true ≤ lazy _ (Way.host W _ x _ >>= K') T true + _
    rw [Way.host, Way.host, e₁, e₂, pure_bind, pure_bind]
    exact tail κ a T (un.mono (.refl s) fun _ o => by cases x <;> first | exact o | exact o.imp (List.mem_append_left _) (List.mem_append_left _))
  obtain ⟨j, rfl, up⟩ := fall
  refine read_ahead Unread.put (p := (s.named.filter (¬ ·.hidden)).mapM (Chest.value peek)) (noDraw_mapM noDraw_value _) (only_mapM fun z m => safe_value
    (List.mem_filter.1 m).1 ((inv.fine z (List.mem_filter.1 m).1).down (of_decide_eq_true (List.mem_filter.1 m).2))) T un fun l T un _ k => ?_
  have n₁ : l.length ≤ N := (known_length k).trans_le ((List.length_filter_le ..).trans (Nat.le_of_add_right_le few))
  have n₂ : (showing s j).length ≤ N := (List.length_filter_le ..).trans (Nat.le_of_add_right_le few)
  refine (values_ahead fit inv sound l (fun z m => (mem_showing m).1) (d := owed N (insert j s.vault.fallen.toFinset) + G.n * (l.length * .ofReal (1 / 2 ^ 512)))
    (showing s j) (fun _ => id) T (un.mono (.refl s) fun _ => .inl) fun T₁ e un all => ?_).trans (add_le_add le_rfl ?_)
  · obtain ⟨d, d₁, d₂⟩ := known_all _ all
    rw [← add_assoc]
    refine (lazy_drawn ..).trans_le (le_trans ?_ (add_le_add (add_le_add (lazy_drawn ..).ge le_rfl) le_rfl))
    refine avg_bad _ _ (fun _ => PMF.coe_le_one _ _) (fun κ b => ?_) (mass_spare l j fun i => ¬ OnBytes.Opened s.vault.fallen (pairOf j i))
    have k₁ : Known (belowLaw G) ((plain true).pre (.fall j) (mix s κ) a) (a ++ d) T₁ := by
      rw [show (plain true).pre (.fall j) (mix s κ) a = _ from if_pos ⟨rfl, up⟩]; exact d₁.map _
    have k₂ : Known (belowLaw G) (flagged.pre (.fall j) (mix s κ) (a, false)) (a ++ d, false) T₁ := by
      rw [show flagged.pre (.fall j) (mix s κ) (a, false) = _ from if_pos up]
      refine (k.mono e).bind (Eq.subst (motive := (Known _ _ · T₁)) (congrArg (a ++ d, ·) (List.any_eq_false.2 fun y m => ?_)) (d₁.map _))
      refine fun o => of_decide_eq_true o (routed_same (k := (mix s κ).vault) (fun i o w => b ⟨i, List.mem_finRange i, o, ?_⟩) fun z u w => d₂ z u (w ▸ m))
      rwa [← (if_neg o).symm.trans w] at m
    show lazy _ (Way.host W _ _ _ >>= K) T₁ true ≤ lazy _ (Way.host W _ _ _ >>= K') T₁ true + _
    rw [Way.host, Way.host, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, known_then k₁, known_then k₂]
    exact tail κ (a ++ d) T₁ (un.mono (.refl s) fun z o => o.elim (·.imp (List.mem_append_left _) (List.mem_append_left _)) fun o => (mem_showing o.1).2)
  · have card : s.vault.fallen.toFinset.card + 1 ≤ G.n := by
      rw [← Finset.card_insert_of_notMem (mt List.mem_toFinset.1 up)]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    rw [owed, owed, Finset.card_insert_of_notMem (mt List.mem_toFinset.1 up), ← mul_assoc (G.n : ℝ≥0∞), ← mul_assoc ((showing s j).length : ℝ≥0∞), ← add_mul, ← add_mul]
    refine mul_le_mul_left ?_ _
    norm_cast
    obtain ⟨q, e⟩ := Nat.exists_eq_add_of_le card
    rw [show G.n - (s.vault.fallen.toFinset.card + 1) = q by omega, show G.n - s.vault.fallen.toFinset.card = q + 1 by omega]
    nlinarith [Nat.mul_le_mul_left G.n n₁, Nat.mul_le_mul n₂ n₁]
end Clash
open Clash in
theorem clashed : Clashed := fun G W P r m n B fit good => by
  rw [worth_anew plain_blind fun _ _ _ _ => rfl, worth_anew flagged_blind fun _ _ _ _ => rfl, starts, starts, ← avg_plus]
  refine avg_le_avg fun k _ => ?_
  rw [← avg_plus]
  refine avg_le_avg fun x _ => along (h := (plain true).anew W) (h' := flagged.anew W) (Good := fun p (c : Ghost G × Finset (Party G)) => Good flows p c.1) (ok := fun c => Ghost.Ok flows c.1)
    (next := fun c x r => (c.1.next flows x r, gone c.2 x)) (fun β q k c => good_draw flows β q k c.1) (fun x k c => good_ask flows x k c.1)
    (fun c x y => x ≤ y + owed n c.2) (fun _ => mean_le _) (Clash.Rel n) (fun s => ¬ Sound s.1) (fun _ => False) (fun x s u κ => ?_) (fun a s u => by simp [verdict, u])
    nofun nofun (fun c a s T t T' u => ?_) (fun c x s T t T' K K' ok rel h lost _ => Clash.step fit c x s T t T' K K' ok rel h lost) (B ()) (start P r m n, ∅) _ _ _ _ good
    ⟨rfl, rfl, ⟨rfl, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, fun _ => ⟨nofun, fun ⟨_, e, _⟩ => nomatch e⟩, nofun, nofun⟩,
      ⟨⟨.nil, nofun⟩, nofun⟩, rfl, (Nat.zero_add _).le, fun _ _ u => (u rfl).elim⟩
  · refine leaves_imp (host_after s.2) fun y a b => u ?_
    have g := (ahead_both (W := W) (s := mix s.1 κ) x).1.trans a.toGrows
    exact ⟨⟨(g.made.map _).sublist.nodup b.1.1, fun y u v => b.1.2 y (g.made.subset u) (g.tried v)⟩, fun p u q v => b.2 p (g.log u) q (g.log v)⟩
  · obtain ⟨rfl, -, -, sound, -⟩ := u
    exact le_add_right (le_of_eq (congrArg (fun b => indB (a && b)) (decide_eq_decide.2 ⟨fun _ => ⟨sound.1, rfl⟩, fun _ => sound⟩)))
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Veiled
