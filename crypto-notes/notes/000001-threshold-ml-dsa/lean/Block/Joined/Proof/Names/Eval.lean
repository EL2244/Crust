import MoulinUnaided.Proof.Box.Gadget
import MoulinUnaided.Proof.Names.Replay
import Block.Joined.Proof.Names.Trail
/-! # Formulas on values, and programs that replay them -/
open Common Moulin
noncomputable section
namespace Block.Joined.Names
open Classical Finset Function MoulinUnaided.Box Block.Joined.Layout Shared.Games
open MoulinUnaided.Proof.Names (Reading Replays app_nil)
open MoulinUnaided.Layout.Trail (nil takes shows)
variable {Ω α β ι κ : Type} {k : Kind}

theorem lift_atom {S : Type} [AddCommGroup S] [Module Fp S] (f : Atom → S) (u : S) (a : Atom) : Lin.lift f u (atom a) = f a := by
  show Finsupp.linearCombination Fp f (Finsupp.single a 1) + (0 : Fp) • u = f a
  rw [Finsupp.linearCombination_single, one_smul, zero_smul, add_zero]
theorem lift_one {S : Type} [AddCommGroup S] [Module Fp S] (f : Atom → S) (u : S) : Lin.lift f u 1 = u := by
  show Finsupp.linearCombination Fp f 0 + (1 : Fp) • u = u
  rw [map_zero, one_smul, zero_add]
theorem lin_ext {S : Type} [AddCommGroup S] [Module Fp S] {f g : Lin →ₗ[Fp] S} (h : ∀ a, f (atom a) = g (atom a))
    (h1 : f 1 = g 1) : f = g :=
  LinearMap.prod_ext (M := Atom →₀ Fp) (M₂ := Fp) (Finsupp.lhom_ext' fun a => LinearMap.ext_ring (h a)) (LinearMap.ext_ring h1)
def ev (k : Kind) (ν : Name → Fp) (lo : Fin 127 → Place → Fp) : Lin →ₗ[Fp] Fp := Lin.lift (fun
  | .cell x => if x.Uses k then ν x else 0
  | .prod p => if p.Uses k then ν (p.sides k).1 * ν (p.sides k).2 else 0
  | .loose e p => lo e p) 1
abbrev Key := Name ⊕ Fin 127 × Place
def Key.atom : Key → Lin := Sum.elim (fun x => Layout.atom (.cell x)) fun y => Layout.atom (.loose y.1 y.2)
structure States (Ω : Type) where (val : Ω → Name → Fp) (lo : Ω → Fin 127 → Place → Fp)
variable (Z : States Ω) (V : View)
def States.φ (k : Kind) (ω : Ω) : Lin →ₗ[Fp] Fp := ev k (Z.val ω) (Z.lo ω)
def States.reading (k : Kind) : Reading Ω Key Lin := ⟨Z.φ k, Key.atom, 1, fun _ => lift_one _ _⟩
theorem φ_one (ω) : Z.φ k ω 1 = 1 := lift_one _ _
theorem φ_name {x : Name} (h : x.Uses k) (ω) : Z.φ k ω (atom (.cell x)) = Z.val ω x := (lift_atom ..).trans (if_pos h)
theorem φ_prod {p : Layout.Pr} (h : p.Uses k) (ω) :
    Z.φ k ω (prod p) = Z.φ k ω (atom (.cell (p.sides k).1)) * Z.φ k ω (atom (.cell (p.sides k).2)) := by
  rw [φ_name Z h.1, φ_name Z h.2]; exact (lift_atom ..).trans (if_pos h)
theorem φ_sign {s : Sign} (h : s.Uses k) (ω) :
    Z.φ k ω (prod (.sign s)) = Z.φ k ω (atom (.cell (.sign s))) * Z.φ k ω (atom (.cell (.sign s))) :=
  φ_prod Z (p := .sign s) ⟨h, h⟩ ω
theorem φ_blind {β : Blind} (h : β.Uses k) (ω) :
    Z.φ k ω (prod (.blind β)) = Z.φ k ω (cell (.blind β)) * Z.φ k ω (cell (.blind β)) := φ_prod Z (p := .blind β) ⟨h, h⟩ ω
def Aux : Set Ω := {ω | ∀ m, V.Shows (.tie m) → V.tie m = Z.φ V.k ω (V.told (.tie m))}
def Holds (ω : Ω) : Sign ⊕ Lab → Prop
  | .inl s => V.sq s = Z.φ V.k ω (prod (.sign s))
  | .inr x => V.sh x = Z.φ V.k ω (V.told x)
def Tr (T : Set (Sign ⊕ Lab)) : Set Ω := {ω | ∀ y ∈ T, Holds Z V ω y}
def Plays (pre : Set Ω) (c : Program Lin α) (R : Set Key) (T : Set (Sign ⊕ Lab)) (a : α) (t : Trail Lin) : Prop :=
  ∀ pre' ⊆ pre, Replays (Z.reading V.k) pre' c R a (pre' ∩ Tr Z V T) t
variable {Z V} {pre pre' : Set Ω} {R R' : Set Key} {T T' : Set (Sign ⊕ Lab)} {a : α} {b : β} {ω : Ω} {t t' : Trail Lin}
theorem Plays.trail {c : Program Lin α} (h : Plays Z V pre c R T a t) (e : t = t') : Plays Z V pre c R T a t' := e ▸ h
theorem Plays.of {c : Program Lin α} (e : t = t') (h : Plays Z V pre c R T a t) : Plays Z V pre c R T a t' := e ▸ h
theorem all_cons (t : Trail Lin) (l) : Trail.all (t :: l) = t ++ Trail.all l := rfl
theorem all_nil : Trail.all ([] : List (Trail Lin)) = nil := rfl
theorem tr_union : Tr Z V (T ∪ T') = Tr Z V T ∩ Tr Z V T' := Set.ext fun _ => by
  simp only [Tr, Set.mem_ofPred_eq, Set.mem_union, or_imp, forall_and, Set.mem_inter_iff]
theorem tr_empty : Tr Z V ∅ = .univ := Set.eq_univ_of_forall fun _ _ h => h.elim
theorem Plays.anti {c : Program Lin α} (h : Plays Z V pre c R T a t) (hp : pre' ⊆ pre) : Plays Z V pre' c R T a t :=
  fun _ h' => h _ (h'.trans hp)
theorem Plays.mono {c : Program Lin α} (h : Plays Z V pre c R T a t) (hR : R ⊆ R') (hT : T = T') : Plays Z V pre c R' T' a t :=
  fun _ h' => hT ▸ (h _ h').mono hR
theorem Plays.bind {c : Program Lin α} {f : α → Program Lin β} (h : Plays Z V pre c R T a t)
    (h' : Plays Z V (pre ∩ Tr Z V T) (f a) R' T' b t') (hd : Disjoint R R') :
    Plays Z V pre (c >>= f) (R ∪ R') (T ∪ T') b (t ++ t') :=
  fun p hp => by
    rw [tr_union, ← Set.inter_assoc]
    exact (h p hp).bind (h' _ (Set.inter_subset_inter_left _ hp)) hd
theorem plays_pure (a : α) : Plays Z V pre (pure a) ∅ ∅ a nil := fun p _ => by rw [tr_empty, Set.inter_univ]; exact .ret ..
theorem Plays.then {c : Program Lin α} {f : α → Program Lin β} (h : Plays Z V pre c ∅ ∅ a t) (h' : Plays Z V pre (f a) R T b t') :
    Plays Z V pre (c >>= f) R T b (t ++ t') :=
  (h.bind (h'.anti Set.inter_subset_left) (Set.empty_disjoint _)).mono (Set.empty_union _).le (Set.empty_union _)
theorem Plays.bind' {c : Program Lin α} {f : α → Program Lin β} (h : Plays Z V pre c R ∅ a t) (h' : Plays Z V pre (f a) R' T b t')
    (hd : Disjoint R R') : Plays Z V pre (c >>= f) (R ∪ R') T b (t ++ t') :=
  (h.bind (h'.anti Set.inter_subset_left) hd).mono le_rfl (Set.empty_union _)
theorem Plays.last {c : Program Lin α} {f : α → Program Lin β} (h : Plays Z V pre c R T a t)
    (h' : Plays Z V (pre ∩ Tr Z V T) (f a) ∅ ∅ b t') : Plays Z V pre (c >>= f) R T b (t ++ t') :=
  (h.bind h' (Set.disjoint_empty _)).mono (Set.union_empty _).le (Set.union_empty _)
theorem Plays.map {c : Program Lin α} (h : Plays Z V pre c R T a t) (f : α → β) : Plays Z V pre (f <$> c) R T (f a) t :=
  .of (app_nil t) (h.last (plays_pure _))
theorem Plays.done {c : Program Lin α} {g : α → β} (h : Plays Z V pre c R T a t) (e : g a = b) :
    Plays Z V pre (c >>= fun x => pure (g x)) R T b (t ++ nil) := e ▸ h.last (plays_pure _)
theorem Plays.eq {c : Program Lin α} {a'} (h : Plays Z V pre c R T a t) (e : a = a') : Plays Z V pre c R T a' t :=
  e ▸ h
section
variable [Fintype ι]
theorem plays_fresh (x : ι → Key) (hx : Injective x) : Plays Z V pre (fresh ι) (.range x) ∅ (Key.atom ∘ x) (takes (Key.atom ∘ x)) :=
  fun p _ => by
  rw [tr_empty, Set.inter_univ, ← app_nil (takes _)]
  exact .named (R' := ∅) x hx (fun i => ⟨⟨i, rfl⟩, id⟩) (Set.empty_subset _) (.ret ..)
theorem plays_mul {x y : ι → Lin} (p : ι → Lin) (h : ∀ ω ∈ pre, ∀ i, Z.φ V.k ω (p i) = Z.φ V.k ω (x i) * Z.φ V.k ω (y i)) :
    Plays Z V pre (mul x y) ∅ ∅ p (takes p) := fun q hq => by
  rw [tr_empty, Set.inter_univ, ← app_nil (takes _)]
  exact .times p (fun ω hω => h ω (hq hω)) (.ret ..)
theorem plays_tell {x : ι → Lin} (v : ι → Fp) (h : ∀ ω, ω ∈ Tr Z V T ↔ ∀ i, v i = Z.φ V.k ω (x i)) :
    Plays Z V pre (open' x) ∅ T v (shows v) := fun q _ => by
  rw [show Tr Z V T = {ω | ∀ i, v i = Z.φ V.k ω (x i)} from Set.ext h, ← app_nil (shows _)]
  exact .shown v (.ret ..)
theorem plays_labels (y : ι → Lab) : Plays Z V pre (open' (V.told ∘ y)) ∅ (.range (.inr ∘ y)) (V.sh ∘ y) (shows (V.sh ∘ y)) :=
  plays_tell _ fun _ => Set.forall_mem_range
end
theorem plays_need {p : Prop} (h : p) : Plays Z V pre (need p) ∅ ∅ () nil := fun q _ => by
  rw [tr_empty, Set.inter_univ]; exact .need h (.ret ..)
theorem Plays.need {p : Prop} {f : Unit → Program Lin β} (h : p) (h' : Plays Z V pre (f ()) R T b t) :
    Plays Z V pre (MoulinUnaided.Box.need p >>= f) R T b t := (plays_need h).then h'
theorem plays_mulOne {x y : Lin} (p : Lin) (h : ∀ ω ∈ pre, Z.φ V.k ω p = Z.φ V.k ω x * Z.φ V.k ω y) :
    Plays Z V pre (mulOne x y) ∅ ∅ p (takes fun _ : Unit => p) := (plays_mul (fun _ => p) fun ω hω _ => h ω hω).map _
theorem plays_tellOne (y : Lab) : Plays Z V pre (tellOne (V.told y)) ∅ {.inr y} (V.sh y) (shows fun _ : Unit => V.sh y) :=
  ((plays_labels fun _ : Unit => y).map _).mono le_rfl Set.range_const
theorem plays_each : ∀ {n} {c : Fin n → Program Lin α} {R : Fin n → Set Key} {T : Fin n → Set (Sign ⊕ Lab)} {a : Fin n → α}
    {pre : Set Ω} {t : Fin n → Trail Lin}, (∀ i, Plays Z V pre (c i) (R i) (T i) (a i) (t i)) → Pairwise (Disjoint on R) →
    Plays Z V pre (each n c) (⋃ i, R i) (⋃ i, T i) a (.loop n t)
  | 0, _, _, _, a, _, _, _, _ => ((plays_pure _).mono (Set.empty_subset _) (by simp)).eq (funext fun i => i.elim0)
  | n + 1, c, R, T, a, pre, t, h, hd => by
    have := (h 0).bind (f := fun b => each n (fun i => c i.succ) >>= fun v => pure (Fin.cons b v : Fin (n + 1) → α)) (((plays_each (fun i : Fin n => h i.succ) fun i j e => hd fun e' => e (Fin.succ_injective _ e')).anti
      Set.inter_subset_left).last (plays_pure (Fin.cons (a 0) fun i => a i.succ : Fin (n + 1) → α)))
      (Set.disjoint_iUnion_right.2 fun i => hd (Fin.succ_ne_zero i).symm)
    exact ((this.mono (Set.iUnion_fin_add_one_eq_iUnion_succ R).ge (Set.iUnion_fin_add_one_eq_iUnion_succ T).symm).eq
      (Fin.cons_self_tail a)).trail (by rw [app_nil, Trail.loop, Trail.loop, List.ofFn_succ, all_cons])
theorem plays_ties [Fintype ι] [Fintype κ] {v : κ → ι → Lin} (m : κ → ι → Mask) (hp : pre ⊆ Aux Z V)
    (hm : ∀ b i, V.Shows (.tie (m b i))) (hv : ∀ ω ∈ pre, ∀ b i, Z.φ V.k ω (v b i) = Z.φ V.k ω (V.tiedTo (m b i))) :
    Plays Z V pre (ties v) ∅ ∅ (fun b i => V.tie (m b i), fun b i => cell (m b i)) (Trail.ties V m) := fun q hq => by
  rw [tr_empty, Set.inter_univ]
  refine .fixed (k := fun l y => .ret (curry y, curry l)) (uncurry v) (fun x => cell (m x.1 x.2)) (fun x => V.tie (m x.1 x.2))
    (fun ω hω x => (hp (hq hω) _ (hm _ _)).trans ?_) (.ret ..)
  show Z.φ V.k ω (_ - _) = Z.φ V.k ω (v x.1 x.2 - _)
  rw [map_sub, map_sub, hv ω (hq hω)]
theorem tied_eq (hω : ω ∈ Aux Z V) {m : Mask} (hm : V.Shows (.tie m)) :
    Z.φ V.k ω (V.tiedTo m) = V.tie m + Z.φ V.k ω (cell m) := by
  rw [hω m hm, View.told, map_sub, sub_add_cancel]
end Block.Joined.Names
