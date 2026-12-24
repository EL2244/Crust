import Ogive.Proof.Three.TidyShapeStep
/-! # The books only grow -/
noncomputable section
namespace Ogive.Three.Proof
open Classical Finset Function Common Three.Front
set_option maxRecDepth 8000
variable {Γ : Setting} {v : Way} {a : Rho × Mat} {x₀ : Option Pair} {β β' : Books Γ} {e e' : Extra Γ}

/-- Each entry of f stands in f'. -/
def Ext {X Y : Type} (f f' : X → Option Y) : Prop := ∀ x y, f x = some y → f' x = some y
section
variable {X Y : Type} {f f' : X → Option Y}
theorem Ext.rfl : Ext f f := fun _ _ h => h
theorem Ext.update [DecidableEq X] {x : X} (h : f x = none) (y : Option Y) : Ext f (update f x y) := fun z w k => by
  rw [update_of_ne (by rintro rfl; rw [h] at k; cases k), k]
theorem Ext.isSome (h : Ext f f') {x : X} (k : (f x).isSome) : (f' x).isSome := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 k; rw [h x y hy]; rfl
theorem update_some [DecidableEq X] {x z : X} {y w : Y} (h : Function.update f x (some y) z = some w) : z = x ∧ w = y ∨ z ≠ x ∧ f z = some w := by
  by_cases k : z = x
  · subst k; rw [update_self] at h; exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  · rw [update_of_ne k] at h; exact .inr ⟨k, h⟩
theorem prefix_update [DecidableEq X] {f : X → List Y} (x : X) (l : List Y) (z : X) : f z <+: Function.update f x (f x ++ l) z := by
  by_cases k : z = x
  · subst k; rw [update_self]; exact List.prefix_append _ _
  · rw [update_of_ne k]
theorem le_update [DecidableEq X] {f : X → ℕ} {x : X} {n : ℕ} (h : f x ≤ n) (z : X) : f z ≤ Function.update f x n z := by
  by_cases k : z = x
  · subst k; rw [update_self]; exact h
  · rw [update_of_ne k]
theorem prefix_get {l l' : List Y} (h : l <+: l') {t : ℕ} {y : Y} (k : l[t]? = some y) : l'[t]? = some y := by
  obtain ⟨m, rfl⟩ := h; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 k).1, k]
theorem get_snoc {l : List Y} {y z : Y} {t : ℕ} (h : (l ++ [y])[t]? = some z) : l[t]? = some z ∨ t = l.length ∧ z = y := by
  by_cases k : t < l.length
  · rw [List.getElem?_append_left k] at h; exact .inl h
  · have := (List.getElem?_eq_some_iff.1 h).1
    obtain rfl : t = l.length := by simp at this; omega
    simp at h; exact .inr ⟨rfl, h.symm⟩
end
section
variable {i : Γ.Party} {pid d : Hash} {P P₀ : Pool Γ} {l : Listed (Ask .three Γ)}
theorem seat_pool (h : β.seat i pid = some P) : ∃ P₀, β.pools pid = some P₀ ∧ P.S = P₀.S ∧ P.toss = P₀.toss ∧ P.J = P₀.J := by
  obtain ⟨P₀, k, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨P₀, k, rfl, rfl, rfl⟩
theorem seat_eq (h : β.seat i pid = some P) (k : β.pools pid = some P₀) : P.S = P₀.S ∧ P.toss = P₀.toss ∧ P.J = P₀.J := by
  obtain ⟨_, k', s⟩ := seat_pool h; rw [k] at k'; cases k'; exact s
theorem seat_place (h : β.seat i pid = some P) (s : ∃ p, P.S p = i) : P.S P.p = i := by
  obtain ⟨P₀, k, rfl⟩ := Option.map_eq_some_iff.1 h
  show P₀.S (if h : ∃ p, P₀.S p = i then h.choose else 0) = i
  rw [dif_pos s]; exact s.choose_spec
theorem seat_of (k : β.pools pid = some P₀) (i) : ∃ P, β.seat i pid = some P := ⟨_, by unfold Books.seat; rw [k]; rfl⟩
theorem seat_ext (h : Ext β.pools β'.pools) (k : β.seat i pid = some P) : β'.seat i pid = some P := by
  obtain ⟨P₀, m, rfl⟩ := Option.map_eq_some_iff.1 k; unfold Books.seat; rw [h _ _ m]; rfl
theorem at_iff : β.at i d = some (l, P) ↔ β.lists (i, d) = some l ∧ β.seat i l.pid = some P := by
  unfold Books.at
  cases h : β.lists (i, d) with
  | none => simp
  | some l' => cases k : β.seat i l'.pid <;> simp [k] <;> rintro rfl <;> simp [k]
/-- The set of a list is that of its pool, and the party has its place there. -/
theorem at_facts (t : TidyLists v β e) (h : β.at i d = some (l, P)) : β.lists (i, d) = some l ∧ l.more.S = P.S ∧ P.S P.p = i ∧ i ≠ Γ.u := by
  obtain ⟨h, k⟩ := at_iff.1 h
  obtain ⟨P₀, m, s, -, S, -⟩ := t.lists i d l h
  have := (seat_eq k m).1
  exact ⟨h, S.trans this.symm, seat_place k (this ▸ s.2), s.1⟩
end
/-- The later books hold all that the earlier ones held. -/
structure Grows (β : Books Γ) (e : Extra Γ) (β' : Books Γ) (e' : Extra Γ) : Prop where
  key : ∀ k, β.key = some k → β'.key = some k
  (pools : Ext β.pools β'.pools) (sent : Ext β.sent β'.sent) (opens : Ext β.opens β'.opens) (lists : Ext β.lists β'.lists) (live : Ext β.live β'.live)
  (gave : Ext β.gave β'.gave) (sealed : Ext β.sealed β'.sealed) (plan : Ext e.plan e'.plan) (coined : Ext e.coined e'.coined) (lbs : Ext e.lbs e'.lbs)
  base : ∀ pid, (β.pools pid).isSome → β'.base pid = β.base pid
  (stages : ∀ x, β.stages x <+: β'.stages x) (closed : ∀ x, β.closed x <+: β'.closed x) (digs : ∀ x, e.digs x <+: e'.digs x)
  (taken : e.taken ⊆ e'.taken) (shown : e.shown ⊆ e'.shown) (placed : e.placed ⊆ e'.placed) (asked : β.asked ⊆ β'.asked)
  (next : ∀ x, e.next x ≤ e'.next x) (kits : ∀ x, e.kits x ≤ e'.kits x) (tosses : β.tosses ≤ β'.tosses)
theorem Grows.refl (β : Books Γ) (e : Extra Γ) : Grows β e β e :=
  ⟨fun _ h => h, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl, fun _ _ => rfl, fun _ => List.prefix_rfl, fun _ => List.prefix_rfl, fun _ => List.prefix_rfl,
    fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ => le_rfl, fun _ => le_rfl, le_rfl⟩
theorem Held.mono (g : Grows β e β' e') {i x} (h : Held β e i x) : Held β' e' i x :=
  let ⟨a, o, w, P, t, h₁, h₂, h₃, h₄, h₅⟩ := h; ⟨a, o, w, P, t, g.taken h₁, g.opens _ _ h₂, g.plan _ _ h₃, g.pools _ _ h₄, h₅⟩
theorem complete_mono (g : Ext β.opens β'.opens) {S pid b K cm sum} (h : β.Complete S pid b K cm sum) : β'.Complete S pid b K cm sum :=
  fun l k => let ⟨o, h₁, h₂⟩ := h l k; ⟨o, g _ _ h₁, h₂⟩
theorem opens_mono (g : Ext β.lists β'.lists) {S d} (h : β.Opens S d) : β'.Opens S d := fun l k => g.isSome (h l k)
section
variable {i : Γ.Party} {pid d₁ : Hash} {b K : ℕ} {P : Pool Γ}
theorem sent_none (t : TidyBlocks β e) (h : e.next (i, pid) ≤ b) : β.sent (i, pid, b) = none := by
  cases k : β.sent (i, pid, b) with
  | none => rfl
  | some y => obtain ⟨_, -, -, h₁, -, -, h₂, -⟩ := t.sent i pid b y.1 y.2 k; omega
theorem plan_none (t : TidyBlocks β e) {x} (s : β.sent (i, pid, b) = some (K, x)) (o : β.opens (i, pid, b) = none) : e.plan (pid, b) = none := by
  cases k : e.plan (pid, b) with
  | none => rfl
  | some y =>
    obtain ⟨-, P, m, cm, sum, c⟩ := t.plan pid b y.1 y.2 k
    obtain ⟨P', m', ⟨hu, p, rfl⟩, -⟩ := t.sent _ pid b K x s
    obtain rfl : P = P' := Option.some.inj (Option.mem_def.1 m ▸ m')
    obtain ⟨_, h, -⟩ := c p hu
    rw [o] at h; cases h
theorem live_none (t : TidyLists v β e) {l} (same : SameList β i d₁ l) (hu : i ≠ Γ.u) (s : ∃ p, l.more.S p = i) : β.live d₁ = none := by
  by_contra k
  obtain ⟨i', l', h, o⟩ := (t.live d₁).1 (Option.isSome_iff_ne_none.2 k)
  obtain rfl := same.2 _ _ h
  obtain ⟨p, rfl⟩ := s
  have := o p hu; rw [same.1] at this; cases this
theorem unsealed_at {sealed} {y : Γ.Party × Hash} (h : y.2 ≠ d₁ ∨ y.1 = Γ.u ∨ ∀ q, P.S q ≠ y.1) : (unsealed β P d₁ sealed).sealed y = β.sealed y :=
  dif_neg fun k => h.elim (· k.1.1) fun h => h.elim k.1.2 fun h => h _ k.2.choose_spec
theorem unsealed_some {sealed q} (h : P.S q ≠ Γ.u) : ((unsealed β P d₁ sealed).sealed (P.S q, d₁)).isSome := by
  show (dite _ _ _ : Option Key).isSome
  rw [dif_pos ⟨⟨rfl, h⟩, q, rfl⟩]; rfl
/-- Before a Release of the party, no seal of its list is open. -/
theorem sealed_none (t : TidyLists v β e) {l} (h : β.at i d₁ = some (l, P)) (g : β.gave (i, d₁) = none) (i') : β.sealed (i', d₁) = none := by
  obtain ⟨h₁, S, p, hu⟩ := at_facts t h
  cases k : β.lists (i', d₁) with
  | none => exact (t.empty _ k).2.2.1
  | some l' =>
    obtain rfl := t.same _ _ _ _ _ h₁ k
    by_contra s
    have := (t.sealed i' d₁ l k (Option.isSome_iff_ne_none.2 s) P.p (by rw [S, p]; exact hu)).1
    rw [S, p, g] at this; cases this
theorem ext_unsealed (t : TidyLists v β e) {l y sealed} (h : β.at i d₁ = some (l, P)) (g : β.gave (i, d₁) = none) :
    Ext β.sealed (unsealed (noteGave β i d₁ y) P d₁ sealed).sealed := fun x k hk => by
  rw [unsealed_at (.inl fun m => by rw [show x = (x.1, d₁) from Prod.ext rfl m, sealed_none t h g] at hk; cases hk)]; exact hk
theorem lbs_none (t : TidyDigests β e) {x} (g : β.gave x = none) : e.lbs x = none := by simpa [g] using t.label x
end
theorem grows (t : Tidy v β e) {x r} (pre : Pre β e x) (h : Next v a x₀ β e x r β' e') (fine : e'.Fine) : Grows β e β' e' := by
  have g := Grows.refl β e
  cases h with
  | dead h => exact (h fine).elim
  | idle => exact g
  | ora => exact { g with asked := List.subset_append_right _ _ }
  | deal => exact { g with key := fun k h => by rw [show β.key = none from pre] at h; cases h }
  | toss pid =>
    exact { g with
      pools := .update pre.2.1 _, tosses := Nat.le_add_right _ _
      base := fun p h => update_of_ne (by rintro rfl; rw [pre.2.1] at h; cases h) _ _ }
  | commitNo => obtain ⟨_, -, -, -, -, h, -⟩ := pre; exact { g with next := le_update (by omega) }
  | commit => obtain ⟨_, -, -, -, -, h, -⟩ := pre; exact { g with next := le_update (by omega), sent := .update (sent_none t.blocks h) _ }
  | «open» => exact { g with opens := .update pre.2.1 _ }
  | complete => obtain ⟨⟨_, s⟩, o, -⟩ := pre; exact { g with opens := .update o _, plan := .update (plan_none t.blocks s o) _ }
  | takeNo => exact { g with asked := List.subset_append_right _ _ }
  | take => exact { g with asked := List.subset_append_right _ _, taken := List.subset_cons_self _ _ }
  | list _ _ _ _ _ _ same => exact { g with lists := .update same.1 _ }
  | opening _ _ _ _ _ _ _ same =>
    obtain ⟨P, -, s, S, -⟩ := pre
    exact { g with lists := .update same.1 _, live := .update (live_none t.lists same s.1 (S ▸ s.2)) _, placed := List.subset_append_right _ _ }
  | coin => exact { g with coined := .update pre.2 _ }
  | scoreDigest _ _ _ _ _ _ _ h =>
    obtain ⟨l, m, -, -, -, k, -⟩ := pre; obtain rfl : l = _ := Option.some.inj (Option.mem_def.1 m ▸ (at_iff.1 h).1)
    exact { g with stages := prefix_update _ _, digs := prefix_update _ _, kits := le_update (by omega) }
  | scoreName _ _ _ _ _ h =>
    obtain ⟨l, m, -, -, -, k, -⟩ := pre; obtain rfl : l = _ := Option.some.inj (Option.mem_def.1 m ▸ (at_iff.1 h).1)
    exact { g with stages := prefix_update _ _, kits := le_update (by omega) }
  | close _ _ _ _ _ _ _ h =>
    obtain ⟨l, m, -, -, -, k, -⟩ := pre; obtain rfl : l = _ := Option.some.inj (Option.mem_def.1 m ▸ (at_iff.1 h).1)
    exact { g with stages := prefix_update _ _, closed := prefix_update _ _, kits := le_update (by omega) }
  | releaseDigest _ _ _ _ _ _ nm =>
    exact { g with gave := .update pre.2.1 _, lbs := .update (lbs_none (t.digests nm) pre.2.1) _ }
  | releaseLast _ _ _ _ _ _ _ nm h =>
    exact { g with gave := .update pre.2.1 _, lbs := .update (lbs_none (t.digests nm) pre.2.1) _, sealed := ext_unsealed t.lists h pre.2.1 }
  | releaseName => exact { g with gave := .update pre.2.1 _ }
  | releaseEvent _ _ _ _ _ _ h => exact { g with gave := .update pre.2.1 _, sealed := ext_unsealed t.lists h pre.2.1 }
  | showsNo => exact { g with shown := List.subset_cons_self _ _ }
  | shows => exact { g with shown := List.subset_cons_self _ _ }
end Ogive.Three.Proof
