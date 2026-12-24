import Moulin.Proof.Engine.BaseEach
import MoulinUnaided.Proof.Whole.Committees.KeyPadCall
open _root_.Common Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts.Pads
open Classical Finset Function
open scoped ENNReal
variable {G : Setup} {T : Kinds} {α β γ : Type} {N : Hosts G} {I₀ Q₀ : Type} {R₀ : Q₀ → Type} {B : Net G T I₀ R₀} [Under B]
variable {H : Bytes → Out} {K : Kem} {f : Prf G T} {sk : Host N → Bytes} {tab : Slot N → Bytes}
variable {z : B.sight.St} {v : Vault N T} {F₀ : Table N T} {D D' : Set (Ora N T)}

variable (H K f sk tab z v F₀) in
def Draws (D : Set (Ora N T)) (p : Lay B N β) (q : M β) : Prop := ∀ F : Table N T, (∀ y ∈ D, F y = none) →
  (∀ y, (F₀ y).isSome → F y = F₀ y) → Couples (ground H K f sk tab false p (z, v, F)) (distM H q) fun o b =>
    o.1 = b ∧ o.2.1 = z ∧ o.2.2.1 = v ∧ ∀ y ∉ D, o.2.2.2 y = F y
theorem Draws.pure (b : β) : Draws H K f sk tab z v F₀ D (Pure.pure b) (Pure.pure b) :=
  fun _ _ _ => couples_pure ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
theorem Draws.mono {p : Lay B N β} {q : M β} (h : Draws H K f sk tab z v F₀ D p q) (hD : D ⊆ D') :
    Draws H K f sk tab z v F₀ D' p q := fun F h₁ h₂ =>
  (h F (fun y hy => h₁ y (hD hy)) h₂).mono fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, fun y hy => h.2.2.2 y fun hy' => hy (hD hy')⟩
theorem Draws.bind {p : Lay B N β} {q : M β} {k : β → Lay B N γ} {k' : β → M γ} (h : Draws H K f sk tab z v F₀ D p q)
    (hk : ∀ b, Draws H K f sk tab z v F₀ D' (k b) (k' b)) (hD : Disjoint D D') :
    Draws H K f sk tab z v F₀ (D ∪ D') (p >>= k) (q >>= k') := fun F h₁ h₂ => by
  rw [ground_bind, lawM_bind]
  refine (h F (fun y hy => h₁ y (.inl hy)) h₂).bind ?_
  rintro ⟨b, _, _, F'⟩ _ ⟨rfl, rfl, rfl, h₃⟩
  have keep (y) (hy : (F₀ y).isSome) : y ∉ D := fun hD => by rw [← h₂ y hy, h₁ y (.inl hD)] at hy; cases hy
  refine (hk b F' (fun y hy => (h₃ y fun hy' => Set.disjoint_left.1 hD hy' hy).trans (h₁ y (.inr hy)))
    fun y hy => (h₃ y (keep y hy)).trans (h₂ y hy)).mono fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, fun y hy => ?_⟩
  exact (h.2.2.2 y fun hy' => hy (.inr hy')).trans (h₃ y fun hy' => hy (.inl hy'))
theorem Draws.map {p : Lay B N β} {q : M β} (k : β → γ) (h : Draws H K f sk tab z v F₀ D p q) :
    Draws H K f sk tab z v F₀ D (k <$> p) (k <$> q) :=
  (h.bind (D' := ∅) (fun b => .pure (k b)) (by simp)).mono (by simp)
theorem Draws.each {n : ℕ} {D : Fin n → Set (Ora N T)} {p : Fin n → Lay B N β} {q : Fin n → M β}
    (h : ∀ i, Draws H K f sk tab z v F₀ (D i) (p i) (q i)) (hD : Pairwise (Disjoint on D)) :
    Draws H K f sk tab z v F₀ (⋃ i, D i) (Common.each n p) (Common.each n q) := by
  induction n with
  | zero => exact .pure _
  | succ n ih =>
    rw [Common.each, Common.each]
    refine (Draws.bind (D' := (⋃ i : Fin n, D i.succ) ∪ ∅) (h 0) (fun a => Draws.bind
      (ih (fun i => h i.succ) fun i j hij => hD (by simpa using hij)) (fun _ => .pure _) (by simp)) ?_).mono ?_
    · rw [Set.union_empty]; exact Set.disjoint_iUnion_right.2 fun i => hD (Fin.succ_ne_zero i).symm
    · rw [Set.union_empty]
      exact Set.union_subset (Set.subset_iUnion _ _) (Set.iUnion_subset fun i => Set.subset_iUnion D i.succ)
theorem Draws.family {ι : Type} [Fintype ι] {D : ι → Set (Ora N T)} {p : ι → Lay B N β} {q : ι → M β}
    (h : ∀ i, Draws H K f sk tab z v F₀ (D i) (p i) (q i)) (hD : Pairwise (Disjoint on D)) :
    Draws H K f sk tab z v F₀ (⋃ i, D i) (Moulin.Engine.family p) (Moulin.Engine.family q) :=
  ((Draws.each (fun _ => h _) fun _ _ hij => hD ((Fintype.equivFin ι).symm.injective.ne hij)).map _).mono
    (Set.iUnion_subset fun _ => Set.subset_iUnion D _)
theorem ground_eval {h : ℕ} {k : Known G T} {x : Input G T} (hk : v.key h = .inr k) (hx : Streamy x) (F : Table N T) :
    ground H K f sk tab false (svc (.eval h x) : Lay B N _) (z, v, F) =
      (distM H (lazily (V := Ora.Reply) (.named k x) F)).map fun r => (r.1, z, v, r.2) := by
  rw [svc, ground_call]
  simp only [server, vault, Vault.value, hk, Sum.elim_inr, serve_map, Functor.map_map, lawM_map]
  have e : (Coin.call (Ora.named k x) : Asking N T _).serve (random K sk) F = (lazily (V := Ora.Reply) (.named k x) F : M _) :=
    bind_pure (lazily (V := Ora.Reply) (.named k x) F : M _)
  rw [e]
  cases x <;> first | exact hx.elim | rfl
theorem Draws.fresh {h : ℕ} {k : Known G T} {x : Input G T} (hk : v.key h = .inr k) (hx : Streamy x) :
    Draws H K f sk tab z v F₀ {.named k x} (svc (.eval h x)) (Coin.unif x.Val) := fun F h₁ _ => by
  rw [ground_eval hk hx, lawM_lazily, h₁ _ rfl, Option.elim, PMF.map_comp, lawM_unif, ← PMF.map_id (PMF.uniformOfFintype _)]
  refine (couples_same _).map ?_
  rintro a _ ⟨rfl, -⟩
  exact ⟨rfl, rfl, rfl, fun y hy => update_of_ne hy _ _⟩
theorem Draws.known {h : ℕ} {k : Known G T} {x : Input G T} (hk : v.key h = .inr k) (hx : Streamy x) {b : x.Val}
    (hb : F₀ (.named k x) = some b) : Draws H K f sk tab z v F₀ ∅ (svc (.eval h x)) (Pure.pure b) := fun F _ h₂ => by
  rw [ground_eval hk hx, lawM_lazily, h₂ _ (by rw [hb]; rfl), hb, Option.elim, PMF.pure_map]
  exact couples_pure ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
def Both (P : Finset (Party G)) (a b : Party G) : Prop := a < b ∧ a ∈ P \ G.C ∧ b ∈ P \ G.C
theorem Draws.pairs {P : Finset (Party G)} {D : Party G → Party G → Set (Ora N T)} {p : Party G → Party G → Lay B N β}
    {q : Party G → Party G → M β} (d : β) (h : ∀ a b, Both P a b → Draws H K f sk tab z v F₀ (D a b) (p a b) (q a b))
    (hD : ∀ a b a' b', Both P a b → Both P a' b' → (a, b) ≠ (a', b') → Disjoint (D a b) (D a' b')) :
    Draws H K f sk tab z v F₀ {y | ∃ a b, Both P a b ∧ y ∈ D a b} (OnHosts.pairs P d p)
      (Moulin.Engine.family fun a => Moulin.Engine.family fun b => if Both P a b then q a b else Pure.pure d) := by
  let E (a b) : Set (Ora N T) := {y | Both P a b ∧ y ∈ D a b}
  have apart (a b a' b') (hne : (a, b) ≠ (a', b')) : Disjoint (E a b) (E a' b') :=
    Set.disjoint_left.2 fun y h₁ h₂ => Set.disjoint_left.1 (hD a b a' b' h₁.1 h₂.1 hne) h₁.2 h₂.2
  refine (Draws.family (D := fun a => ⋃ b, E a b) (fun a => Draws.family (D := E a) (fun b => ?_)
    fun b b' hb => apart a b a b' (by simpa using hb)) fun a a' ha => ?_).mono ?_
  · by_cases hab : Both P a b
    · rw [if_pos hab, if_pos (show a < b ∧ a ∈ P \ G.C ∧ b ∈ P \ G.C from hab)]
      exact (h a b hab).mono fun y hy => ⟨hab, hy⟩
    · rw [if_neg hab, if_neg (show ¬ (a < b ∧ a ∈ P \ G.C ∧ b ∈ P \ G.C) from hab)]
      exact .pure d
  · exact Set.disjoint_iUnion_left.2 fun b => Set.disjoint_iUnion_right.2 fun b' => apart a b a' b' (by simp [ha])
  · exact Set.iUnion_subset fun a => Set.iUnion_subset fun b y hy => ⟨a, b, hy⟩
theorem lawM_family_flat {ι : Type} [Fintype ι] [Fintype β] [Nonempty β] [Fintype (ι → β)] {p : ι → M β} (h : ∀ i, distM H (p i) = Common.unif β) :
    distM H (family p) = Common.unif (ι → β) := by
  ext u
  simp only [lawM_eq] at h ⊢
  rw [lawOf_family]
  simp only [h, PMF.uniformOfFintype_apply, prod_const, card_univ, Fintype.card_eq_nat_card, Nat.card_fun, Nat.cast_pow,
    ENNReal.inv_pow]
theorem lawM_cut [Fintype β] [Nonempty β] (P : Finset (Party G)) (d : β) {q : M β} (hq : distM H q = Common.unif β) :
    distM H (family fun a => family fun b => if Both P a b then q else pure d) =
      (Common.unif (Party G → Party G → β)).map fun π a b => if Both P a b then π a b else d := by
  rw [← lawM_family_flat (H := H) (p := fun _ : Party G => family fun _ : Party G => q) fun _ => lawM_family_flat fun _ => hq]
  simp only [lawM_eq] at hq ⊢
  refine .trans (lawOf_family_congr _ _ fun a => ?_)
    (lawOf_family_map _ (fun a (π : Party G → β) b => if Both P a b then π b else d) _)
  rw [lawOf_map]
  refine .trans (lawOf_family_congr _ _ fun b => ?_) (lawOf_family_map _ (fun b (x : β) => if Both P a b then x else d) _)
  split_ifs
  · exact congrArg _ (id_map q).symm
  · rw [lawOf_map, lawOf_pure]; exact (PMF.map_const _ _).symm
end MoulinUnaided.Whole.Pairwise.OnHosts.Pads
