import LedgerRules.OrderTransport
/-! The split tag, terms: maps of terms induced by a rule on hash calls. 67 = ka, 68 = fin, 7 = nf. -/
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LedgerRules.SharedClauses.SplitTag
open List LedgerRules.Criterion
open Term (ofList)
def F (H : Nat → Term → Term) : Term → Term
  | .cons a b => .cons (F H a) (F H b)
  | .h t a => H t (F H a)
  | x => x
variable {H H' : Nat → Term → Term} {S S' : Term → Term → Prop}
theorem F_list : ∀ l, F H (ofList l) = ofList (l.map (F H)) | [] => rfl | _ :: l => congrArg (Term.cons _) (F_list l)
theorem F_inv (h : ∀ t y, F H' (H t y) = .h t (F H' y)) (x) : F H' (F H x) = x := by
  induction x with
  | cons a b i j => simp only [F, i, j]
  | h t a i => rw [F, h, i]
  | _ => rfl
theorem cl_F (k : ∀ t y y', Cl S' true y y' → C2 S' (H t y) (H t y')) (m : ∀ x y, S x y → C2 S' (F H x) (F H y)) {l x y} (c : Cl S l x y) : Cl S' l (F H x) (F H y) := by
  induction c with
  | base s => exact m _ _ s
  | num => exact .num _ | adv => exact .adv _ | nil => exact .nil
  | cons _ _ i j => exact .cons i j
  | h g c i => exact k _ _ _ i
def hd (a : Nat) : Term → Bool | .h t _ => t == a | _ => false
/-- a l to ka [a l], b l to a l, ka [a l] to b l; nf [m, 0, j] and fin [m, j] change places -/
def cy (a b t : Nat) (y : Term) : Term := if t = a then .h 67 (.cons (.h a y) .nil) else if t = b then .h a y else match t, y with
  | 67, .cons (.h u z) .nil => if u = a then .h b z else .h t y
  | 7, .cons m (.cons z (.cons j .nil)) => if z = .num 0 then .h 68 (.cons m (.cons j .nil)) else .h t y
  | 68, .cons m (.cons j .nil) => .h 7 (.cons m (.cons (.num 0) (.cons j .nil)))
  | _, _ => .h t y
def up (t : Nat) : Term → Term := .h (if 1000 ≤ t then t + 1 else t)
def dn (t : Nat) : Term → Term := .h (if 1000 < t then t - 1 else t)
def AB (a b : Nat) : Prop := a = 6 ∧ b = 1000 ∨ a = 1000 ∧ b = 6
theorem AB.symm {a b} (h : AB a b) : AB b a := by unfold AB at *; omega
theorem cy_h (a b t y) : ∃ u z, cy a b t y = .h u z ∧ (AB a b → (u = a ↔ t = b)) := by
  unfold cy AB; (repeat' split) <;> exact ⟨_, _, rfl, by omega⟩
section
variable (hh : ∀ t y, ∃ u z, H t y = .h u z)
include hh
theorem shape (x) : (∀ a b, F H x = .cons a b → ∃ c d, x = .cons c d) ∧ (F H x = .nil → x = .nil) ∧ ∀ k, F H x = .num k → x = .num k := by
  cases x with
  | h t y => obtain ⟨_, _, e⟩ := hh t (F H y); simp [F, e]
  | _ => simp [F]
theorem prop {x} (p : Proper x) : Proper (F H x) := by
  have := shape hh x; cases e : F H x <;> try trivial
  · cases this.2.1 e; exact p
  · obtain ⟨_, _, rfl⟩ := this.1 _ _ e; exact p
theorem diag {T : Term → Prop} {l x y} (c : Cl (fun x y => T x ∧ x = y) l x y) : x = y := by induction c <;> simp_all
theorem known_F {K x} (k : ∀ t y y', Cl (fun x y => (x ∈ map (F H) K ∧ Proper x) ∧ x = y) true y y' → C2 (fun x y => (x ∈ map (F H) K ∧ Proper x) ∧ x = y) (H t y) (H t y'))
    (h : Term.known K x = true) : Term.known (K.map (F H)) (F H x) = true := by
  have e : ∀ x l, Term.built K.contains l x = Term.built (fun x => K.contains x && x.rank != 4 && x.rank != 5) l x := fun x => by
    induction x <;> intro l <;> cases l <;> simp_all [Term.built, Term.rank]
  rw [Term.known, e] at h
  refine cl_built (fun a _ s => Criterion.known_mem s.1.1 s.1.2) (cl_F k (fun x _ ⟨s, q⟩ => .base ⟨⟨mem_map_of_mem ?_, prop hh ?_⟩, q ▸ rfl⟩) (built_cl _ _ h))
  · simp at s; exact s.1.1
  · cases x <;> first | trivial | simp [Term.rank] at s
end
variable {a b : Nat} (ab : AB a b)
theorem cyh (t y) : ∃ u z, cy a b t y = .h u z := let ⟨u, z, e, _⟩ := cy_h a b t y; ⟨u, z, e⟩
include ab
theorem hd_F (x) : hd a (F (cy a b) x) = hd b x := by
  cases x with
  | h t y => obtain ⟨_, _, e, k⟩ := cy_h a b t (F (cy a b) y); rw [F, e, hd, hd, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact k ab
  | _ => rfl
theorem cy_inv (t y) : F (cy b a) (cy a b t y) = .h t (F (cy b a) y) := by
  have s := shape (cyh (a := b) (b := a)); have d := hd_F ab.symm
  have n : a ≠ b ∧ a ≠ 67 ∧ a ≠ 68 ∧ a ≠ 7 ∧ b ≠ 67 ∧ b ≠ 68 ∧ b ≠ 7 := by unfold AB at ab; omega
  have z : ∀ t y, t ≠ a → t ≠ b → (∀ z, t = 67 → y ≠ .cons (.h a z) .nil) → (∀ m j, t = 7 → y ≠ .cons m (.cons (.num 0) (.cons j .nil))) → (∀ m j, t = 68 → y ≠ .cons m (.cons j .nil)) →
      F (cy b a) (.h t y) = .h t (F (cy b a) y) := fun t y h1 h2 h3 h4 h5 => by
    rw [F, cy.eq_def, if_neg h2, if_neg h1]; split
    · next e =>
      refine if_neg fun q => ?_
      obtain ⟨c, r, rfl⟩ := (s y).1 _ _ e; injection e with e1 e2; cases (s r).2.1 e2
      have := d c; rw [e1, q] at this; cases c <;> simp [hd] at this; exact h3 _ rfl (by rw [this])
    · next e =>
      refine if_neg fun q => ?_
      obtain ⟨c, r, rfl⟩ := (s y).1 _ _ e; injection e with e1 e; obtain ⟨c, r, rfl⟩ := (s r).1 _ _ e; injection e with e2 e
      obtain ⟨c, r, rfl⟩ := (s r).1 _ _ e; injection e with e3 e; cases (s r).2.1 e; cases (s _).2.2 _ (q ▸ e2); exact h4 _ _ rfl rfl
    · next e =>
      obtain ⟨c, r, rfl⟩ := (s y).1 _ _ e; injection e with e1 e; obtain ⟨c, r, rfl⟩ := (s r).1 _ _ e; injection e with e2 e
      cases (s r).2.1 e; exact absurd rfl (h5 _ _ rfl)
    · rfl
  rw [cy.eq_def]; split
  · subst t; simp [F, cy, n, Ne.symm]
  split
  · subst t; simp [F, cy, n, Ne.symm]
  split
  · split; subst a; simp [F, cy, n, Ne.symm]; exact z _ _ ‹_› ‹_› (by simp_all) (by simp) (by simp)
  · split; subst_vars; simp [F, cy, n, Ne.symm]; exact z _ _ ‹_› ‹_› (by simp) (by simp_all) (by simp)
  · simp [F, cy, n, Ne.symm]
  · next h3 h4 h5 => exact z _ _ ‹_› ‹_› (fun _ => h3 _ _) (fun _ _ => h4 _ _ _) (fun _ _ => h5 _ _)
theorem inv (x) : F (cy b a) (F (cy a b) x) = x := F_inv (cy_inv ab) x
omit ab
theorem cy_cl (c : ∀ x y, S x y → hd a x = false ∧ hd a y = false) (n : ∀ x y, C2 S x y → (x = .num 0 ↔ y = .num 0)) (t y y') (h : Cl S true y y') : C2 S (cy a b t y) (cy a b t y') := by
  have k := Cl.h t h
  unfold cy; split; exact .h _ (.cons (.h _ h) .nil)
  split; exact .h _ h
  by_cases e : t = 67
  · subst e; cases h with | nil => exact k | @cons x x' _ _ u v => cases v with
    | cons => cases x <;> cases x' <;> exact k
    | nil => cases u with
      | base s => have := c _ _ s; cases x <;> cases x' <;> simp_all [hd] <;> exact k
      | h g w => show C2 S (ite ..) (ite ..); split; exact .h _ w; exact k
      | _ => exact k
  by_cases e' : t = 7
  · subst e'; cases h with | nil => exact k | cons u v => cases v with | nil => exact k | cons p v => cases v with | nil => exact k | cons q v => cases v with
    | cons => exact k
    | nil => show C2 S (ite ..) (ite ..); simp only [← n _ _ p]; split; exact .h _ (.cons u (.cons q .nil)); exact k
  by_cases e'' : t = 68
  · subst e''; cases h with | nil => exact k | cons u v => cases v with | nil => exact k | cons p v => cases v with
    | cons => exact k
    | nil => exact .h _ (.cons u (.cons (.num _) (.cons p .nil)))
  split <;> try contradiction
  split <;> first | contradiction | exact k
theorem known_cy {K x} (c : ∀ y ∈ map (F (cy a b)) K, hd a y = false) : Term.known K x = true → Term.known (K.map (F (cy a b))) (F (cy a b) x) = true :=
  known_F cyh (cy_cl (fun x _ ⟨m, e⟩ => e ▸ ⟨c x m.1, c x m.1⟩) fun _ _ h => diag (cyh (a := a) (b := b)) h ▸ .rfl)
theorem mapi {f g : Term → Term} (h : ∀ x, g (f x) = x) (K : List Term) : (K.map f).map g = K := by rw [map_map, map_congr_left (f := _ ∘ _) (g := id) fun x _ => h x, map_id]
theorem known_ab (ab : AB a b) {K : List Term} (c : ∀ y ∈ K, hd b y = false) (x) : Term.known (K.map (F (cy a b))) (F (cy a b) x) = Term.known K x :=
  Bool.eq_iff_iff.2 ⟨fun h => by have := known_cy (a := b) (b := a) (by rwa [mapi (inv ab)]) h; rwa [mapi (inv ab), inv ab] at this,
    known_cy (forall_mem_map.2 fun y m => (hd_F ab y).trans (c y m))⟩
theorem dn_up (x) : F dn (F up x) = x := F_inv (fun t y => by simp only [up, F, dn]; congr 1; (repeat' split) <;> omega) x
theorem known_up (K x) : Term.known (map (F up) K) (F up x) = Term.known K x :=
  Bool.eq_iff_iff.2 ⟨fun h => by have := known_F (H := dn) (fun _ _ => ⟨_, _, rfl⟩) (fun _ _ _ => .h _) h; rwa [mapi dn_up, dn_up] at this, known_F (fun _ _ => ⟨_, _, rfl⟩) fun _ _ _ => .h _⟩
theorem hd_up (x) : hd 1000 (F up x) = false := by
  cases x with
  | h t y => simp only [F, up, hd, beq_eq_false_iff_ne]; split <;> omega
  | _ => rfl
theorem pr_f {R R' : Term → Term → Prop} {g d d'} (h : PR R d d') (m : ∀ x y, R x y → R' (g x) (g y)) : PR R' (dmap g d) (dmap g d') := by
  induction h with | w u => exact .w (m _ _ u) | n => exact .n _ | nil => exact .nil | cons _ _ i j => exact .cons i j | set _ i => exact .set i
/-- frames computed from words that are not headed by a stay alike -/
theorem oeq_F (ab : AB a b) {l0 l1 m0 m1 d d'} (h : OEq l0 l1 d d') (s : ∀ x y, S x y → Z d d' x y ∧ hd a x = false ∧ hd a y = false) (p : PR (C2 S) d d')
    (o0 : ∀ x y, m0 x y = l0 (F (cy a b) x) (F (cy a b) y)) (o1 : ∀ x y, m1 x y = l1 (F (cy a b) x) (F (cy a b) y)) : OEq m0 m1 (dmap (F (cy b a)) d) (dmap (F (cy b a)) d') := by
  obtain ⟨_, u, o⟩ := oeq_iff.1 h
  have z : ∀ {x y}, C2 S x y → C2 (Z d d') x y := .mono fun _ _ k => .base (s _ _ k).1
  have c : ∀ {x y}, C2 (fun x y => C2 S (F (cy a b) x) (F (cy a b) y)) x y → C2 (Z d d') (F (cy a b) x) (F (cy a b) y) := fun k =>
    z (cl_F (cy_cl (fun _ _ k => (s _ _ k).2) fun _ _ k => u _ _ _ _ (z k) (.num 0)) (fun _ _ => id) k)
  have j : ∀ {x y}, F (cy a b) x = F (cy a b) y → x = y := fun {x y} e => by rw [← inv ab x, e, inv ab]
  refine oeq_of (S := fun x y => C2 S (F (cy a b) x) (F (cy a b) y)) (fun _ _ _ _ x y => ?_) (fun _ _ _ _ x y => ?_) (pr_f p fun _ _ k => .base ?_)
  · have := u _ _ _ _ (c x) (c y); exact ⟨fun e => j (this.1 (e ▸ rfl)), fun e => j (this.2 (e ▸ rfl))⟩
  · rw [o0, o1]; exact o _ _ _ _ (c x) (c y)
  · rwa [inv ab.symm, inv ab.symm]
theorem oeq_fr (ab : AB a b) {l0 l1 m0 m1} {I V I' V' : Doc Term} (h : OEq l0 l1 (.cons I V) (.cons I' V')) (c : ∀ x ∈ V.words, hd a x = false) (c' : ∀ x ∈ V'.words, hd a x = false)
    (k : ∀ x ∈ I.words, Der (· ∈ V.words) x) (o0 : ∀ x y, m0 x y = l0 (F (cy a b) x) (F (cy a b) y)) (o1 : ∀ x y, m1 x y = l1 (F (cy a b) x) (F (cy a b) y)) :
    OEq m0 m1 (dmap (F (cy b a)) (.cons I V)) (dmap (F (cy b a)) (.cons I' V')) := by
  refine oeq_F ab h (fun _ _ => id) ?_ o0 o1
  have .cons i v := oeq_pr h
  refine .cons (i.mono fun x m y _ z => ?_) (v.mono fun x m y n z => .base ⟨z, c x m, c' y n⟩)
  obtain ⟨y', q⟩ := Cl.lift (S := fun x y => Z (.cons I V) (.cons I' V') x y ∧ hd a x = false ∧ hd a y = false) (fun x m => let ⟨y, n, z⟩ := v.left x m; ⟨y, .base ⟨z, c x m, c' y n⟩⟩) (k x m)
  rwa [← ((oeq_iff.1 h).2.1 _ _ _ _ (q.mono fun _ _ s => .base s.1) (.base z)).1 rfl]
theorem dmap2 {f g : Term → Term} (h : ∀ x, g (f x) = x) (d) : dmap g (dmap f d) = d := by induction d <;> simp_all [dmap]
theorem dmap_w {f : Term → Term} (d) : (dmap f d).words = d.words.map f := by induction d <;> simp_all [dmap, Doc.words]
end LedgerRules.SharedClauses.SplitTag
