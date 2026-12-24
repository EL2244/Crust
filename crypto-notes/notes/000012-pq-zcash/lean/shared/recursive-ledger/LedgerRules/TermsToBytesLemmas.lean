import LedgerRules.HashGraphGame
import LedgerRules.PrivacyVocabulary
/-! Terms to bytes (static, classical, from real_ideal and order): two lists of words that no test of equality tells apart, evaluated by a random
    function under a public random key, are told apart by k calls with advantage at most 2 ((2N + |fr| + k)(a + 1)N + N²) / |W|. -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Priv.GapFileSlot
open Classical Finset LedgerRules.Criterion
variable {W G : Type} {a N : Nat} [Inhabited W]
def cst : Term → Bool | .num _ | .adv _ => true | _ => false
/-- how constants and (tag, number of arguments) are written; one to one where they are used -/
structure Enc (W G : Type) where
  c : Term → W
  t : Nat → Nat → G
  Cs : Term → Prop
  Tg : Nat → Nat → Prop
  ci : ∀ x y, Cs x → Cs y → c x = c y → x = y
  ti : ∀ g n g' n', Tg g n → Tg g' n' → t g n = t g' n' → g = g' ∧ n = n'
variable (e : Enc W G) (a) in
def Pu : Bool → Term → Prop
  | true, .nil => True | true, .cons x r => Pu false x ∧ Pu true r | false, .seed _ => True | false, .coin .. => True
  | false, .num k => e.Cs (.num k) | false, .adv k => e.Cs (.adv k) | false, .h g x => e.Tg g x.args.length ∧ x.args.length ≤ a ∧ Pu true x | _, _ => False
variable (e : Enc W G)
def ev (F : Pt W G (a + 1) → W) (key : W) (atm : Term → W) : Term → W × List W
  | .cons x r => (default, (ev F key atm x).1 :: (ev F key atm r).2)
  | .h g x => (F (e.t g x.args.length, Fin.cons key fun j => (ev F key atm x).2.getD j default), [])
  | t => (if cst t then e.c t else atm t, [])
def sub : Term → List Term | .nil => [] | .cons x r => sub x ++ sub r | .h g x => .h g x :: sub x | t => [t]
def sz : Term → Nat | .cons x r => sz x + sz r | .h _ x => sz x + 1 | _ => 0
variable {e}
theorem self_sub : ∀ {x}, Pu a e false x → x ∈ sub x := fun {x} h => by cases x <;> simp [sub, Pu] at h ⊢
theorem sub_pu : ∀ {x b}, Pu a e b x → ∀ t ∈ sub x, Pu a e false t ∧ sub t ⊆ sub x := by
  intro x; induction x with
  | cons x r p q =>
    intro b h t m; cases b; exact h.elim
    rcases List.mem_append.1 m with m | m
    · exact ⟨(p h.1 t m).1, List.Subset.trans (p h.1 t m).2 (List.subset_append_left ..)⟩
    · exact ⟨(q h.2 t m).1, List.Subset.trans (q h.2 t m).2 (List.subset_append_right ..)⟩
  | h g x p =>
    intro b h t m; cases b
    · rcases List.mem_cons.1 m with rfl | m; exact ⟨h, fun _ => id⟩; exact ⟨(p h.2.2 t m).1, List.Subset.trans (p h.2.2 t m).2 (List.subset_cons_self ..)⟩
    · exact h.elim
  | nil => intro b h t m; cases m
  | _ => intro b h t m; cases List.mem_singleton.1 m; cases b; exact ⟨h, fun _ => id⟩; exact h.elim
theorem args_pu {F : Pt W G (a + 1) → W} {key atm} : ∀ {x}, Pu a e true x → (∀ c ∈ x.args, c ∈ sub x ∧ sz c ≤ sz x) ∧ x = .ofList x.args ∧ (ev e F key atm x).2 = x.args.map fun c => (ev e F key atm c).1 := by
  intro x; induction x with
  | nil => exact fun _ => ⟨nofun, rfl, rfl⟩
  | cons x r _ q =>
    intro h; obtain ⟨p1, p2, p3⟩ := q h.2
    refine ⟨fun c m => ?_, congrArg _ p2, congrArg _ p3⟩
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨List.mem_append_left _ (self_sub h.1), Nat.le_add_right ..⟩
    · exact ⟨List.mem_append_right _ (p1 c m).1, Nat.le_trans (p1 c m).2 (Nat.le_add_left ..)⟩
  | _ => exact fun h => h.elim
variable (e) (A : Term → Prop) (ix : Term → Fin N) (z : Fin N)
def argOf : Option Term → W ⊕ Fin N | none => .inl default | some c => if cst c then .inl (e.c c) else .inr (ix c)
def defH (g : Nat) (x : Term) : Df W G (a + 1) N := (e.t g x.args.length, Fin.cons (.inr z) fun j => argOf e ix x.args[j.val]?)
def defOf : Term → Option (Df W G (a + 1) N) | .h g x => some (defH e ix z g x) | _ => none
noncomputable def tm (n : Fin N) : Option Term := if h : ∃ x, A x ∧ ix x = n then some h.choose else none
structure Nodes : Prop where
  pu : ∀ x, A x → cst x = false ∧ Pu a e false x
  dn : ∀ g x, A (.h g x) → ∀ c ∈ x.args, cst c = false → A c
  inj : ∀ x y, A x → A y → ix x = ix y → x = y
  z : ∀ x, A x → ix x ≠ z
noncomputable def valT (ω : Om W G (a + 1) N) (n : Fin N) : W := ((tm A ix n).map fun x => (ev e ω.1 (ω.2 z) (ω.2 ∘ ix) x).1).getD (ω.2 n)
variable {e A ix z} {R : List (Fin N)} (h : Nodes (a := a) e A ix z)
include h
theorem tm_iff {n x} : tm A ix n = some x ↔ A x ∧ ix x = n := by
  unfold tm; split <;> rename_i k
  · exact ⟨fun q => Option.some.inj q ▸ k.choose_spec, fun q => congrArg _ (h.inj _ _ k.choose_spec.1 q.1 (k.choose_spec.2.trans q.2.symm))⟩
  · exact ⟨nofun, fun q => absurd ⟨x, q⟩ k⟩
theorem tm_z : tm A ix z = none := dif_neg fun ⟨x, p, q⟩ => h.z x p q
theorem df_iff {n d} : (tm A ix n).bind (defOf (a := a) e ix z) = some d ↔ ∃ g x, A (.h g x) ∧ ix (.h g x) = n ∧ defH e ix z g x = d := by
  simp only [Option.bind_eq_some_iff, tm_iff h]
  exact ⟨fun ⟨t, p, q⟩ => by cases t <;> cases q; exact ⟨_, _, p.1, p.2, rfl⟩, fun ⟨g, x, p, q, r⟩ => ⟨_, ⟨p, q⟩, congrArg some r⟩⟩
theorem in_args {g x} (p : A (.h g x)) (i : In R (defH (a := a) e ix z g x)) : ∀ c ∈ x.args, cst c = false → ix c ∈ R := fun c m k => by
  obtain ⟨j, l, rfl⟩ := List.getElem_of_mem m
  exact i (Fin.succ ⟨j, Nat.lt_of_lt_of_le l (h.pu _ p).2.2.1⟩) _ (by simp only [defH, Fin.cons_succ, List.getElem?_eq_getElem l, argOf, k]; rfl)
theorem Nodes.dag (cl : ∀ g x, A (.h g x) → (∀ c ∈ x.args, cst c = false → ix c ∈ R) → ix (.h g x) ∈ R) :
    Dag (fun n => (tm A ix n).bind (defOf (a := a) e ix z)) (fun n => ((tm A ix n).map sz).getD 0) R (valT e A ix z) := by
  have tx : ∀ {x}, A x → tm A ix (ix x) = some x := fun p => (tm_iff h).2 ⟨p, rfl⟩
  refine ⟨fun n d j s q k => ?_, fun n d q => ?_, fun n m d p0 q0 => ?_, fun n d q i => ?_, fun ω n => ?_⟩
  · obtain ⟨g, x, p, rfl, rfl⟩ := (df_iff h).1 q; simp only [tx p, Option.map_some, Option.getD_some, sz]
    cases j using Fin.cases with
    | zero => cases k; simp [tm_z h]
    | succ j =>
      simp only [defH, Fin.cons_succ] at k; cases u : x.args[j.val]? <;> rw [u] at k; cases k
      rename_i c; have m := List.mem_of_getElem? u; simp only [argOf] at k; split at k <;> cases k
      simp only [tx (h.dn g x p c m (Bool.eq_false_iff.2 ‹¬_›)), Option.map_some, Option.getD_some]
      exact Nat.lt_succ_of_le ((args_pu (F := default) (key := default) (atm := default) (h.pu _ p).2.2.2).1 c m).2
  · obtain ⟨g, x, p, rfl, rfl⟩ := (df_iff h).1 q; exact ⟨0, z, rfl⟩
  · obtain ⟨g, x, p, rfl, rfl⟩ := (df_iff h).1 p0; obtain ⟨g', y, q, rfl, k⟩ := (df_iff h).1 q0
    have u := (h.pu _ p).2; have v := (h.pu _ q).2; obtain ⟨rfl, l⟩ := e.ti _ _ _ _ v.1 u.1 (congrArg Prod.fst k)
    have U := args_pu (F := default) (key := default) (atm := default) u.2.2; have V := args_pu (F := default) (key := default) (atm := default) v.2.2
    rw [U.2.1, V.2.1, List.ext_getElem l.symm fun j l1 l2 => ?_]
    have := congrFun (congrArg Prod.snd k) (Fin.succ ⟨j, Nat.lt_of_lt_of_le l1 u.2.1⟩)
    have cs : ∀ {c}, Pu a e false c → cst c = true → e.Cs c := fun {c} p k => by cases c <;> first | exact p | cases k
    have m1 := List.getElem_mem l1; have m2 := List.getElem_mem l2
    simp only [defH, Fin.cons_succ, List.getElem?_eq_getElem l1, List.getElem?_eq_getElem l2, argOf] at this
    split at this <;> split at this
    · exact e.ci _ _ (cs (sub_pu u.2.2 _ (U.1 _ m1).1).1 ‹_›) (cs (sub_pu v.2.2 _ (V.1 _ m2).1).1 ‹_›) (Sum.inl.inj this).symm
    · cases this
    · cases this
    · exact h.inj _ _ (h.dn _ _ p _ m1 (Bool.eq_false_iff.2 ‹_›)) (h.dn _ _ q _ m2 (Bool.eq_false_iff.2 ‹_›)) (Sum.inr.inj this).symm
  · obtain ⟨g, x, p, rfl, rfl⟩ := (df_iff h).1 q; exact cl g x p (in_args h p i)
  · cases q : tm A ix n with
    | none => simp [valT, q]
    | some x =>
      obtain ⟨p, rfl⟩ := (tm_iff h).1 q; have u := h.pu _ p
      cases x <;> first | exact u.2.elim | exact absurd u.1 (by decide) | simp only [valT, q, Option.map_some, Option.getD_some, Option.bind_some, defOf]
      · rfl
      · rfl
      · cases u.1
      · cases u.1
      rename_i g x; simp only [ev, pt, defH, (args_pu u.2.2.2).2.2]
      refine congrArg (fun f => ω.1 (_, f)) (funext fun j => ?_)
      cases j using Fin.cases with
      | zero => simp [valT, tm_z h]
      | succ j =>
        simp only [Fin.cons_succ, List.getD_eq_getElem?_getD, List.getElem?_map]; cases k : x.args[j.val]? with
        | none => rfl
        | some c =>
          cases b : cst c
          · simp [argOf, b, valT, tx (h.dn g x p c (List.mem_of_getElem? k) b)]
          · cases c <;> first | cases b; done | rfl
omit h
variable {S : Term → Term → Prop}
theorem cl_flip {b x y} (c : Cl S b x y) : Cl (fun x y => S y x) b y x := by
  induction c with
  | base p => exact .base p | num => exact .num _ | adv => exact .adv _ | nil => exact .nil | cons _ _ p q => exact .cons p q | h g _ p => exact .h g p
theorem biu_flip (u : BiU S) : BiU fun x y => S y x := fun _ _ _ _ p q => (u _ _ _ _ (cl_flip p) (cl_flip q)).symm
theorem cst_self {c} (k : cst c = true) : C2 S c c := by cases c <;> first | cases k; done | exact .num _ | exact .adv _
theorem cl_args {b x y} (c : Cl S b x y) : b = true → List.Forall₂ (C2 S) x.args y.args := by
  induction c with | nil => exact fun _ => .nil | cons p _ _ q => exact fun _ => .cons p (q rfl) | _ => nofun
theorem build : ∀ {x}, Pu a e true x → (∀ c ∈ x.args, ∃ y, C2 S c y) → ∃ y, Cl S true x y := by
  intro x; induction x with
  | nil => exact fun _ _ => ⟨_, .nil⟩
  | cons x r _ q => exact fun p k => let ⟨_, u⟩ := k x (.head _); let ⟨_, v⟩ := q p.2 fun c m => k c (.tail _ m); ⟨_, .cons u v⟩
  | _ => exact fun h => h.elim
theorem back {S0 S1 : List Term} (hS : ∀ x y, S x y → Pu a e false x ∧ sub x ⊆ S0) {b x y} (c : Cl S b x y) : Pu a e b y → sub y ⊆ S1 →
    Pu a e b x ∧ ∀ t ∈ sub x, t ∈ S0 ∨ ∃ u ∈ S1, C2 S t u := by
  induction c with
  | base p => exact fun _ _ => ⟨(hS _ _ p).1, fun t m => .inl ((hS _ _ p).2 m)⟩
  | num k => exact fun p q => ⟨p, fun t m => .inr ⟨t, q m, List.mem_singleton.1 m ▸ .num k⟩⟩
  | adv k => exact fun p q => ⟨p, fun t m => .inr ⟨t, q m, List.mem_singleton.1 m ▸ .adv k⟩⟩
  | nil => exact fun p q => ⟨p, nofun⟩
  | cons _ _ u v =>
    intro p q; have u := u p.1 (List.Subset.trans (List.subset_append_left ..) q); have v := v p.2 (List.Subset.trans (List.subset_append_right ..) q)
    exact ⟨⟨u.1, v.1⟩, fun t m => (List.mem_append.1 m).elim (u.2 t) (v.2 t)⟩
  | h g c u =>
    intro p q; have u := u p.2.2 (List.Subset.trans (List.subset_cons_self ..) q); have l := (cl_args c rfl).length_eq
    exact ⟨⟨l ▸ p.1, l ▸ p.2.1, u.1⟩, fun t m => (List.mem_cons.1 m).elim (fun k => .inr ⟨_, q (.head _), k ▸ .h g c⟩) (u.2 t)⟩
theorem known_h (h : Nodes (a := a) e A ix z) (mem : ∀ x, A x → ix x ∈ R → ∃ y, C2 S x y) {g x} (p : A (.h g x)) (i : ∀ c ∈ x.args, cst c = false → ix c ∈ R) :
    ∃ y, Cl S true x y := build (h.pu _ p).2.2.2 fun c m => by
  cases b : cst c; exact mem c (h.dn g x p c m b) (i c m b); exact ⟨c, cst_self b⟩
theorem agree {A' ix'} (u : BiU S) (h : Nodes (a := a) e A ix z) (h' : Nodes (a := a) e A' ix' z) (mem : ∀ x, A x → ix x ∈ R → ∃ y, C2 S x y)
    (go : ∀ x y, A x → C2 S x y → A' y ∧ ix' y = ix x) {n d} (i : In R d) (q : (tm A ix n).bind (defOf (a := a) e ix z) = some d) :
    (tm A' ix' n).bind (defOf (a := a) e ix' z) = some d := by
  obtain ⟨g, x, p, rfl, rfl⟩ := (df_iff h).1 q; obtain ⟨y, c⟩ := known_h h mem p (in_args h p i); have k := go _ _ p (.h g c); have f := cl_args c rfl
  refine (df_iff h').2 ⟨g, y, k.1, k.2, ?_⟩
  unfold defH; rw [f.length_eq]; congr 2; funext j
  by_cases l : j.val < x.args.length
  · have l' := f.length_eq ▸ l; have r : C2 S x.args[j.val] y.args[j.val] := (List.forall₂_iff_get.1 f).2 j l l'
    rw [List.getElem?_eq_getElem l, List.getElem?_eq_getElem l']; cases b : cst x.args[j.val]
    · have k := go _ _ (h.dn g x p _ (List.getElem_mem l) b) r; simp [argOf, b, (h'.pu _ k.1).1, k.2]
    · rw [(u _ _ _ _ r (cst_self b)).1 rfl]; simp [argOf, b]
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt l), List.getElem?_eq_none (f.length_eq ▸ Nat.le_of_not_lt l)]; rfl
theorem play_pad (B : List W → Pt W G a) (F : Pt W G a → W) (b x : List W) {m} (l : x.length = m) :
    ∀ k, play (fun v => B (v.take (v.length - m))) F (b ++ x) k = play B F b k ++ x
  | 0 => rfl
  | k + 1 => by simp [play, play_pad B F b x l k, l]
def NA (e : Enc W G) (a : Nat) (S : Term → Term → Prop) (S0 S1 : List Term) (x : Term) : Prop := cst x = false ∧ Pu a e false x ∧ (x ∈ S0 ∨ ∃ y ∈ S1, C2 S x y)
section
variable {S0 S1 : List Term} (u : BiU S) (hS : ∀ x y, S x y → Pu a e false x ∧ sub x ⊆ S0) (c0 : ∀ t ∈ S0, Pu a e false t ∧ sub t ⊆ S0) (c1 : ∀ t ∈ S1, Pu a e false t ∧ sub t ⊆ S1)
include u hS c0 c1
theorem na_dn {g x} (p : NA e a S S0 S1 (.h g x)) (c) (m : c ∈ x.args) (k : cst c = false) : NA e a S S0 S1 c := by
  have m := ((args_pu (F := default) (key := default) (atm := default) p.2.1.2.2).1 c m).1
  exact ⟨k, (sub_pu p.2.1.2.2 c m).1, p.2.2.elim (fun q => .inl ((c0 _ q).2 (.tail _ m))) fun ⟨y, q, r⟩ => (back hS r (c1 y q).1 (c1 y q).2).2 c (.tail _ m)⟩
theorem na_go {x y} (p : NA e a (fun x y => S y x) S1 S0 y) (r : C2 S x y) : NA e a S S0 S1 x := by
  refine ⟨Bool.eq_false_iff.2 fun k => ?_, ?_⟩
  · have := p.1; rw [(u _ _ _ _ r (cst_self k)).1 rfl, k] at this; cases this
  · rcases p.2.2 with q | ⟨x', q, r'⟩
    · exact ⟨(back hS r (c1 y q).1 (c1 y q).2).1, .inr ⟨y, q, r⟩⟩
    · rw [(u _ _ _ _ r (cl_flip r')).2 rfl]; exact ⟨(c0 _ q).1, .inl q⟩
end
noncomputable def mate (S : Term → Term → Prop) (y : Term) : Term := if h : ∃ x, C2 S x y then h.choose else y
theorem mate_eq (u : BiU S) {x y} (r : C2 S x y) : mate S y = x := by
  have k : ∃ x, C2 S x y := ⟨x, r⟩; rw [mate, dif_pos k]; exact (u _ _ _ _ k.choose_spec r).2 rfl
theorem na_mem (u : BiU S) {S0 S1 x} (p : NA e a S S0 S1 x) : x ∈ S0 ++ S1.map (mate S) :=
  List.mem_append.2 (p.2.2.imp_right fun ⟨y, q, r⟩ => List.mem_map.2 ⟨y, q, mate_eq u r⟩)
variable [Fintype W] [Fintype G]
/-- S0, S1 are the distinct subterms of the two sides and N = 2(|S0| + |S1|) + 1. Atoms get independent uniform words (places i0, i1 of ω.2, apart from the key's place z), hashes are calls of F under the public key. -/
theorem bytes_of_terms (fr : List (Term × Term)) (u : BiU fun x y => (x, y) ∈ fr) (pu : ∀ p ∈ fr, cst p.1 = false ∧ Pu a e false p.1 ∧ Pu a e false p.2) :
    let S0 := (fr.flatMap fun p => sub p.1).dedup; let S1 := (fr.flatMap fun p => sub p.2).dedup
    ∃ (N : Nat) (z : Fin N) (i0 i1 : Term → Fin N), N = 2 * (S0.length + S1.length) + 1 ∧
      (∀ x ∈ S0, cst x = false → i0 x ≠ z ∧ ∀ y ∈ S0, cst y = false → i0 x = i0 y → x = y) ∧ (∀ x ∈ S1, cst x = false → i1 x ≠ z ∧ ∀ y ∈ S1, cst y = false → i1 x = i1 y → x = y) ∧
      ∀ (B : List W → Pt W G (a + 1)) (k : Nat) (U : List W → Prop),
        #{ω : Om W G (a + 1) N | U (play B ω.1 (ω.2 z :: fr.map fun p => (ev e ω.1 (ω.2 z) (ω.2 ∘ i0) p.1).1).reverse k)} * Fintype.card W ≤
        #{ω : Om W G (a + 1) N | U (play B ω.1 (ω.2 z :: fr.map fun p => (ev e ω.1 (ω.2 z) (ω.2 ∘ i1) p.2).1).reverse k)} * Fintype.card W +
          2 * (((2 * N + fr.length + k) * (a + 1) * N + N * N) * Fintype.card (Om W G (a + 1) N)) := by
  intro S0 S1; generalize hs : (fun x y => (x, y) ∈ fr) = S at u; have u' := biu_flip u
  have h0 : ∀ x y, S x y → Pu a e false x ∧ sub x ⊆ S0 := fun x y m => by subst hs; exact ⟨(pu _ m).2.1, fun t q => List.mem_dedup.2 (List.mem_flatMap.2 ⟨_, m, q⟩)⟩
  have h1 : ∀ y x, S x y → Pu a e false y ∧ sub y ⊆ S1 := fun y x m => by subst hs; exact ⟨(pu _ m).2.2, fun t q => List.mem_dedup.2 (List.mem_flatMap.2 ⟨_, m, q⟩)⟩
  have c0 : ∀ t ∈ S0, Pu a e false t ∧ sub t ⊆ S0 := fun t m => by
    obtain ⟨p, q, r⟩ := List.mem_flatMap.1 (List.mem_dedup.1 m); have := sub_pu (pu p q).2.1 t r; exact ⟨this.1, fun v k => List.mem_dedup.2 (List.mem_flatMap.2 ⟨p, q, this.2 k⟩)⟩
  have c1 : ∀ t ∈ S1, Pu a e false t ∧ sub t ⊆ S1 := fun t m => by
    obtain ⟨p, q, r⟩ := List.mem_flatMap.1 (List.mem_dedup.1 m); have := sub_pu (pu p q).2.2 t r; exact ⟨this.1, fun v k => List.mem_dedup.2 (List.mem_flatMap.2 ⟨p, q, this.2 k⟩)⟩
  generalize hl : S0 ++ S1.map (mate S) = L0
  obtain ⟨M, ml, m0, m1⟩ : ∃ M : List (Bool × Term), M.length = 2 * (S0.length + S1.length) ∧ (∀ x, NA e a S S0 S1 x → (false, x) ∈ M) ∧
      ∀ y, NA e a (fun x y => S y x) S1 S0 y → (true, y) ∈ M :=
    ⟨(S0 ++ S1.map (mate S)).map (false, ·) ++ (S1 ++ S0.map (mate fun x y => S y x)).map (true, ·), by simp; omega,
      fun x p => List.mem_append_left _ (List.mem_map_of_mem (na_mem u p)), fun x p => List.mem_append_right _ (List.mem_map_of_mem (na_mem u' p))⟩
  obtain ⟨pl, pz, pi⟩ : ∃ pl : Bool × Term → Fin (M.length + 1), (∀ p ∈ M, pl p ≠ Fin.last _) ∧ ∀ p ∈ M, ∀ q, pl p = pl q → p = q :=
    ⟨fun p => ⟨M.idxOf p, Nat.lt_succ_of_le List.idxOf_le_length⟩, fun p m k => Nat.ne_of_lt (List.idxOf_lt_length_of_mem m) (congrArg Fin.val k),
      fun p m q k => (List.idxOf_inj m).1 (congrArg Fin.val k)⟩
  have g0 := @na_go W G a _ e S S0 S1 u h0 c0 c1; have g1 := @na_go W G a _ e _ S1 S0 u' h1 c1 c0
  let i1 : Term → Fin (M.length + 1) := fun y => if ∃ x, C2 S x y then pl (false, mate S y) else pl (true, y)
  have k1 : ∀ {x y}, C2 S x y → i1 y = pl (false, x) := fun r => by simp only [i1]; rw [if_pos ⟨_, r⟩, mate_eq u r]
  have k2 : ∀ {y}, (¬∃ x, C2 S x y) → i1 y = pl (true, y) := fun r => if_neg r
  have n0 : Nodes (a := a) e (NA e a S S0 S1) (fun x => pl (false, x)) (Fin.last _) :=
    ⟨fun x p => ⟨p.1, p.2.1⟩, fun g x p => na_dn u h0 c0 c1 p, fun x y p q k => (Prod.mk.inj (pi _ (m0 x p) _ k)).2, fun x p => pz _ (m0 x p)⟩
  have n1 : Nodes (a := a) e (NA e a (fun x y => S y x) S1 S0) i1 (Fin.last _) := by
    refine ⟨fun x p => ⟨p.1, p.2.1⟩, fun g x p => na_dn u' h1 c1 c0 p, fun x y p q k => ?_, fun y p => ?_⟩
    · by_cases a : ∃ v, C2 S v x <;> by_cases b : ∃ v, C2 S v y
      · obtain ⟨_, a⟩ := a; obtain ⟨_, b⟩ := b; rw [k1 a, k1 b] at k; exact (u _ _ _ _ a b).1 (Prod.mk.inj (pi _ (m0 _ (g0 p a)) _ k)).2
      · obtain ⟨_, a⟩ := a; rw [k1 a, k2 b] at k; cases pi _ (m1 _ q) _ k.symm
      · obtain ⟨_, b⟩ := b; rw [k2 a, k1 b] at k; cases pi _ (m1 _ p) _ k
      · rw [k2 a, k2 b] at k; exact (Prod.mk.inj (pi _ (m1 _ p) _ k)).2
    · by_cases a : ∃ v, C2 S v y
      · obtain ⟨_, a⟩ := a; rw [k1 a]; exact pz _ (m0 _ (g0 p a))
      · rw [k2 a]; exact pz _ (m1 _ p)
  have f0 : ∀ p ∈ fr, NA e a S S0 S1 p.1 ∧ C2 S p.1 p.2 := fun p m =>
    ⟨⟨(pu p m).1, (pu p m).2.1, .inl (List.mem_dedup.2 (List.mem_flatMap.2 ⟨p, m, self_sub (pu p m).2.1⟩))⟩, .base (hs ▸ m)⟩
  generalize he : (L0.filter fun x => decide (NA e a S S0 S1 x ∧ ∃ y, C2 S x y)).map (fun x => pl (false, x)) = ex
  have mr : ∀ n, n ∈ ex ++ Fin.last _ :: fr.map (fun p => pl (false, p.1)) ↔ n = Fin.last _ ∨ ∃ x y, NA e a S S0 S1 x ∧ C2 S x y ∧ pl (false, x) = n := fun n => by
    simp only [← he, ← hl, List.mem_append, List.mem_cons, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun k => k.elim (fun ⟨x, ⟨_, p, y, q⟩, r⟩ => .inr ⟨x, y, p, q, r⟩) (Or.imp_right fun ⟨p, m, r⟩ => ⟨_, _, (f0 p m).1, (f0 p m).2, r⟩),
      fun k => k.elim (.inr ∘ .inl) fun ⟨x, y, p, q, r⟩ => .inl ⟨x, ⟨by simpa using na_mem u p, p, y, q⟩, r⟩⟩
  generalize hr : ex ++ Fin.last _ :: fr.map (fun p => pl (false, p.1)) = R at mr
  have e0 : ∀ x, NA e a S S0 S1 x → pl (false, x) ∈ R → ∃ y, C2 S x y := fun x p m =>
    ((mr _).1 m).elim (fun k => absurd k (n0.z x p)) fun ⟨v, y, q, r, k⟩ => ⟨y, n0.inj _ _ q p k ▸ r⟩
  have e1 : ∀ y, NA e a (fun x y => S y x) S1 S0 y → i1 y ∈ R → ∃ x, C2 (fun x y => S y x) y x := fun y p m =>
    ((mr _).1 m).elim (fun k => absurd k (n1.z y p)) fun ⟨v, w, q, r, k⟩ => ⟨v, n1.inj _ _ (g1 q (cl_flip r)) p ((k1 r).trans k) ▸ cl_flip r⟩
  have D0 := n0.dag (R := R) fun g x p i => let ⟨y, c⟩ := known_h n0 e0 p i; (mr _).2 (.inr ⟨_, _, p, .h g c, rfl⟩)
  have D1 := n1.dag (R := R) fun g x p i => let ⟨y, c⟩ := known_h n1 e1 p i; let r : C2 S _ _ := cl_flip (.h g c); (mr _).2 (.inr ⟨_, _, g0 p r, r, (k1 r).symm⟩)
  refine ⟨M.length + 1, Fin.last _, fun x => pl (false, x), i1, by rw [ml], fun x m k => ?_, fun x m k => ?_, fun B k U => ?_⟩
  · exact ⟨n0.z x ⟨k, (c0 x m).1, .inl m⟩, fun y m' k' => n0.inj x y ⟨k, (c0 x m).1, .inl m⟩ ⟨k', (c0 y m').1, .inl m'⟩⟩
  · exact ⟨n1.z x ⟨k, (c1 x m).1, .inl m⟩, fun y m' k' => n1.inj x y ⟨k, (c1 x m).1, .inl m⟩ ⟨k', (c1 y m').1, .inl m'⟩⟩
  have := dag_lr D0 D1 (fun n d i => ⟨agree u n0 n1 e0 (fun x y p r => ⟨g1 p (cl_flip r), k1 r⟩) i,
    agree u' n1 n0 e1 (fun y x p r => ⟨g0 p (cl_flip r), (k1 (cl_flip r)).symm⟩) i⟩) (fun v => B (v.take (v.length - ex.length))) k fun v => U (v.take (v.length - ex.length))
  have lr : R.length ≤ M.length + 1 + fr.length := by
    have := List.length_filter_le (fun x => decide (NA e a S S0 S1 x ∧ ∃ y, C2 S x y)) L0
    have l : L0.length = S0.length + S1.length := by simp [← hl]
    simp only [← hr, ← he, List.length_append, List.length_cons, List.length_map]; omega
  have v0 : ∀ ω : Om W G (a + 1) (M.length + 1), fr.map (fun p => valT e (NA e a S S0 S1) (fun x => pl (false, x)) (Fin.last _) ω (pl (false, p.1))) = fr.map fun p => (ev e ω.1 (ω.2 (Fin.last _)) (ω.2 ∘ fun x => pl (false, x)) p.1).1 := fun ω =>
    List.map_congr_left fun p m => by rw [valT, (tm_iff n0).2 ⟨(f0 p m).1, rfl⟩, Option.map_some, Option.getD_some]
  have v1 : ∀ ω : Om W G (a + 1) (M.length + 1), fr.map (fun p => valT e (NA e a (fun x y => S y x) S1 S0) i1 (Fin.last _) ω (pl (false, p.1))) = fr.map fun p => (ev e ω.1 (ω.2 (Fin.last _)) (ω.2 ∘ i1) p.2).1 := fun ω =>
    List.map_congr_left fun p m => by rw [valT, (tm_iff n1).2 ⟨g1 (f0 p m).1 (cl_flip (f0 p m).2), k1 (f0 p m).2⟩, Option.map_some, Option.getD_some]
  have z0 : ∀ ω : Om W G (a + 1) (M.length + 1), valT e (NA e a S S0 S1) (fun x => pl (false, x)) (Fin.last _) ω (Fin.last _) = ω.2 (Fin.last _) := fun ω => by rw [valT, tm_z n0]; rfl
  have z1 : ∀ ω : Om W G (a + 1) (M.length + 1), valT e (NA e a (fun x y => S y x) S1 S0) i1 (Fin.last _) ω (Fin.last _) = ω.2 (Fin.last _) := fun ω => by rw [valT, tm_z n1]; rfl
  have tk : ∀ (b x : List W), x.length = ex.length → (b ++ x).take ((b ++ x).length - ex.length) = b := fun b x l => by simp [l]
  have pp : ∀ (F : Pt W G (a + 1) → W) (f : Fin (M.length + 1) → W), (fun v : List W => v.take (v.length - ex.length)) (play (fun v => B (v.take (v.length - ex.length))) F (R.map f).reverse k) =
      play B F (f (Fin.last _) :: fr.map fun p => f (pl (false, p.1))).reverse k := fun F f => by
    rw [← hr, List.map_append, List.reverse_append, play_pad B F _ _ (by simp), List.map_cons, List.map_map]; exact tk _ _ (by simp)
  simp only [pp, v0, v1, z0, z1] at this
  refine le_trans (by convert this) (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))) _))) _)
#print axioms bytes_of_terms
end LedgerRules.Priv.GapFileSlot
