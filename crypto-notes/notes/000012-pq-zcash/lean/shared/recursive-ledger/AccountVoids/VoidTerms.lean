import LedgerRules.OrderTransport
/-! Voids, terms: the hash that reads the word z as 0 at the places of a payment key, and the bijection of terms that it induces. -/
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LedgerRules.VoidMachine
open List LedgerRules.Criterion
open Term (ofList)
section
variable {α β : Type} (mk : Nat → Nat → Nat → Bool) (ts : α → Nat) (k : Nat → α)
/-- the key places of a list: by its length and the class of its head -/
def pl (r : List α) : Nat → Bool := fun i => i != 0 && mk r.length ((r.head?.map ts).getD 0) i
def has (r : List α) (a : Nat) : Bool := r.zipIdx.any fun y => pl mk ts r y.2 && ts y.1 == a
def rep (r : List α) (a b : Nat) : List α := r.zipIdx.map fun y => if pl mk ts r y.2 && ts y.1 == a then k b else y.1
/-- classes: 3 the mark. Keys of class a and none of class b: write k b for them. The two other cases make room, so that the rule is a bijection. -/
def rho (a b : Nat) (l : List α) : List α := let r := l.dropWhile (ts · == 3)
  if has mk ts r a && !has mk ts r b then (if l.head?.any (ts · == 3) then l.tail else rep mk ts k l a b)
  else if has mk ts r b && !has mk ts r a then k 3 :: l else l
variable {mk ts k} {ts' : β → Nat} {k' : Nat → β} {g : α → β} {a b : Nat}
theorem pl_map {r : List α} (h : ∀ x ∈ r, ts' (g x) = ts x) : pl mk ts' (r.map g) = pl mk ts r := by
  cases r with | nil => rfl | cons x r => funext i; simp [pl, h x (.head _)]
theorem has_map {r : List α} (h : ∀ x ∈ r, ts' (g x) = ts x) : has mk ts' (r.map g) a = has mk ts r a := by
  rw [has, has, pl_map h, zipIdx_map, any_map, Bool.eq_iff_iff, any_eq_true, any_eq_true]
  exact exists_congr fun y => and_congr_right fun m => by simp [h y.1 (fst_mem_of_mem_zipIdx m)]
theorem dw_map : ∀ {l : List α}, (∀ x ∈ l, ts' (g x) = ts x) → (l.map g).dropWhile (ts' · == 3) = (l.dropWhile (ts · == 3)).map g
  | [], _ => rfl
  | x :: l, h => by simp only [map_cons, dropWhile_cons, h x (.head _), dw_map fun y m => h y (.tail _ m)]; split <;> rfl
theorem rho_map {l : List α} (h : ∀ x ∈ l, ts' (g x) = ts x) (e : g (k b) = k' b) (e3 : g (k 3) = k' 3) : rho mk ts' k' a b (l.map g) = (rho mk ts k a b l).map g := by
  have h' : ∀ x ∈ l.dropWhile (ts · == 3), ts' (g x) = ts x := fun x m => h x ((dropWhile_sublist _).subset m)
  have hd : (l.map g).head?.any (ts' · == 3) = l.head?.any (ts · == 3) := by cases l with | nil => rfl | cons x l => simp [h x (.head _)]
  simp only [rho, dw_map h, has_map h', hd]
  split
  · split; exact map_tail.symm
    rw [rep, rep, pl_map h, zipIdx_map, map_map, map_map]
    exact map_congr_left fun y m => by simp only [Function.comp, Prod.map, id, h y.1 (fst_mem_of_mem_zipIdx m)]; split <;> simp [e]
  · split <;> simp [e3]
theorem rho_mem {l : List α} {y} (m : y ∈ rho mk ts k a b l) : y ∈ l ∨ y = k b ∨ y = k 3 := by
  simp only [rho] at m; split at m
  · split at m; exact .inl (mem_of_mem_tail m)
    obtain ⟨x, u, rfl⟩ := mem_map.1 m; split; exact .inr (.inl rfl); exact .inl (fst_mem_of_mem_zipIdx u)
  · split at m; exact (mem_cons.1 m).elim (.inr ∘ .inr) .inl; exact .inl m
theorem has_iff {r : List α} : has mk ts r a = true ↔ ∃ i x, r[i]? = some x ∧ pl mk ts r i = true ∧ ts x = a := by
  simp only [has, any_eq_true, Prod.exists, mem_zipIdx_iff_getElem?, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨x, i, h⟩ => ⟨i, x, h⟩, fun ⟨x, i, h⟩ => ⟨i, x, h⟩⟩
theorem rep_get {r : List α} (i) : (rep mk ts k r a b)[i]? = r[i]?.map fun x => if pl mk ts r i && ts x == a then k b else x := by
  simp only [rep, getElem?_map, getElem?_zipIdx]; cases r[i]? <;> simp
theorem rho_inv (ab : a ≠ b) (kb : ts (k b) = b) (k3 : ts (k 3) = 3) (ka : ∀ x, ts x = a → x = k a) (km : ∀ x, ts x = 3 → x = k 3) (l : List α) :
    rho mk ts k b a (rho mk ts k a b l) = l := by
  rw [show rho mk ts k a b l = _ from rfl]; dsimp only [rho]; split
  · next c =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at c
    split
    · next d =>
      cases l with | nil => cases d | cons x l => ?_
      simp only [head?_cons, Option.any_some] at d; simp only [dropWhile_cons, d, if_true] at c
      simp [c.1, c.2, ← km x (by simpa using d)]
    · next d =>
      have e : ∀ {l : List α}, ¬ l.head?.any (ts · == 3) = true → l.dropWhile (ts · == 3) = l := fun {l} d => by cases l with | nil => rfl | cons x l => simpa [dropWhile_cons] using fun h => absurd (by simpa using h) d
      have hd : (rep mk ts k l a b).head? = l.head? := by rw [head?_eq_getElem?, head?_eq_getElem?, rep_get]; simp [pl]
      have p : pl mk ts (rep mk ts k l a b) = pl mk ts l := by funext i; simp only [pl, hd]; simp [rep]
      rw [e d] at c; rw [e (hd ▸ d), hd]
      have h1 : has mk ts (rep mk ts k l a b) b = true := let ⟨i, x, u, v, w⟩ := has_iff.1 c.1; has_iff.2 ⟨i, k b, by simp [rep_get, u, v, w], p ▸ v, kb⟩
      have h2 : has mk ts (rep mk ts k l a b) a = false := Bool.eq_false_iff.2 fun h => by
        obtain ⟨i, x, u, v, w⟩ := has_iff.1 h; rw [p] at v; rw [rep_get] at u; obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.1 u
        by_cases z : ts y = a <;> simp [v, z, kb] at w; exact ab w.symm
      simp only [h1, h2, Bool.not_false, Bool.and_self, if_true, d]
      refine ext_getElem? fun i => ?_
      rw [if_neg nofun, rep_get, rep_get, p]; cases u : l[i]? with | none => rfl | some x => ?_
      cases v : pl mk ts l i; simp
      by_cases z : ts x = a
      · simp [z, kb, ← ka x z]
      · have : ts x ≠ b := fun w => by rw [has_iff.2 ⟨i, x, u, v, w⟩] at c; exact nomatch c.2
        simp [z, this]
  · next c => split
              · next d => simp [dropWhile_cons, k3, d]
              · next d => simp [c, d]
theorem rho_off {l : List α} : rho (fun _ _ _ => false) ts k a b l = l := by simp [rho, has, pl]
end
/-- the map of terms that a rule on argument lists induces -/
def F (ρ : Nat → List Term → List Term) : Term → Term
  | .cons a b => .cons (F ρ a) (F ρ b)
  | .h t a => .h t (if ofList a.args = a then ofList (ρ t (F ρ a).args) else F ρ a)
  | x => x
variable {ρ ρ' : Nat → List Term → List Term}
theorem F_list : ∀ l, F ρ (ofList l) = ofList (l.map (F ρ)) | [] => rfl | _ :: l => congrArg (Term.cons _) (F_list l)
theorem F_h (t l) : F ρ (.h t (ofList l)) = .h t (ofList (ρ t (l.map (F ρ)))) := by simp only [F, args_list, if_true, F_list]
theorem F_lst : ∀ a, ofList (F ρ a).args = F ρ a → ofList a.args = a
  | .cons _ b, h => congrArg (Term.cons _) (F_lst b (Term.cons.inj h).2)
  | .nil, _ => rfl | .h .., h | .seed _, h | .coin .., h | .adv _, h | .num _, h => nomatch h
theorem F_inv (h : ∀ t l, (∀ x ∈ l, F ρ' (F ρ x) = x) → ρ' t ((ρ t (l.map (F ρ))).map (F ρ')) = l) (x) : F ρ' (F ρ x) = x := by
  have el : ∀ {l}, F ρ' (F ρ (ofList l)) = ofList l → ∀ x ∈ l, F ρ' (F ρ x) = x := fun {l} i => by
    rw [F_list, F_list, map_map] at i; exact map_inj_left.1 ((list_inj i).trans (map_id l).symm)
  induction x with
  | cons a b i j => simp only [F, i, j]
  | h t a i =>
    by_cases c : ofList a.args = a
    · rw [← c] at i ⊢; rw [F_h, F_h, h t _ (el i)]
    · simp only [F, c, if_false, if_neg fun e => c (F_lst a e), i]
  | _ => rfl
/-- z: the key of the idle account; c: the head of the request digest -/
def cls {W} [DecidableEq W] (iz : W → Bool) (n : Int → W) (c : Nat) (x : W) : Nat := if iz x then 1 else if x = n 0 then 2 else if x = n (-1) then 3 else if x = n c then 4 else 0
def kon (z : Term) : Nat → Term | 1 => z | 2 => .num 0 | _ => .num (-1)
structure Rule where
  mk' ::
  mk : Nat → Nat → Nat → Nat → Bool
  z : Term
  c : Nat
namespace Rule
variable (r : Rule)
abbrev ts := cls (· == r.z) .num r.c
def ru (a b t : Nat) := rho (r.mk t) r.ts (kon r.z) a b
abbrev f (a b : Nat) := F (r.ru a b)
/-- z is a hash that the rule leaves alone -/
structure Ok : Prop where
  hz : ∃ t a, r.z = .h t a
  fz : ∀ a b, r.f a b r.z = r.z
  t0 : r.mk 0 = fun _ _ _ => false
variable {r} (ok : r.Ok) {a b : Nat}
theorem ts_eq {x y} (z : x = r.z ↔ y = r.z) (n : ∀ k, x = .num k ↔ y = .num k) : r.ts x = r.ts y := by simp only [cls, beq_iff_eq, z, n]
theorem F_num {x k} : F ρ x = .num k ↔ x = .num k := by cases x <;> simp [F]
include ok
theorem f_kon (i) : r.f a b (kon r.z i) = kon r.z i := by unfold kon; split; exact ok.fz ..; rfl; rfl
theorem inv (ab : a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 1) : ∀ x, r.f b a (r.f a b x) = x := F_inv fun t l h => by
  obtain ⟨_, _, e⟩ := ok.hz
  have k : ∀ i, i = 1 ∨ i = 2 ∨ i = 3 → r.ts (kon r.z i) = i ∧ ∀ x, r.ts x = i → x = kon r.z i := by
    rintro _ (rfl | rfl | rfl) <;> refine ⟨by simp [cls, kon, e], fun x => ?_⟩ <;> simp only [cls, kon, beq_iff_eq] <;> (repeat' split) <;> simp_all
  rw [ru, ru, ← rho_map (ts' := r.ts) (forall_mem_map.2 fun x m => ts_eq ⟨fun u => by rw [h x m] at u; rw [u]; exact ok.fz .., fun u => by rw [u]; exact ok.fz ..⟩ fun _ => F_num) (f_kon ok _) (f_kon ok _),
    map_map, map_congr_left (f := _ ∘ _) (g := id) h, map_id]
  exact rho_inv (by omega) (k b (by omega)).1 (k 3 (by omega)).1 (k a (by omega)).2 (k 3 (by omega)).2 l
variable (ab : a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 1)
include ab
theorem inj {x y} (e : r.f a b x = r.f a b y) : x = y := by rw [← inv ok ab x, e, inv ok ab]
theorem ts_f (x) : r.ts (r.f a b x) = r.ts x := ts_eq ⟨fun e => inj ok ab (e.trans (ok.fz ..).symm), fun e => by rw [e]; exact ok.fz ..⟩ fun _ => F_num
omit ok ab in
theorem cl_f {S S'} (m : ∀ x y, S x y → C2 S' (r.f a b x) (r.f a b y)) (t : ∀ x y, C2 S' x y → r.ts x = r.ts y) (kb : C2 S' (kon r.z b) (kon r.z b))
    {l x y} (c : Cl S l x y) : Cl S' l (r.f a b x) (r.f a b y) := by
  have el : ∀ {z : Prs}, Cl S' true (r.f a b (ofList (fs z))) (r.f a b (ofList (sn z))) → ∀ y ∈ z, C2 S' (r.f a b y.1) (r.f a b y.2) := fun {z} => by
    induction z with | nil => exact fun _ => nofun | cons y z i => intro h; cases h with | cons u v => exact forall_mem_cons.2 ⟨u, i v⟩
  induction c with
  | base s => exact m _ _ s
  | num => exact .num _ | adv => exact .adv _ | nil => exact .nil
  | cons _ _ i j => exact .cons i j
  | h g c i =>
    obtain ⟨z, p, rfl, rfl⟩ := c.unlist
    let z' : Prs := z.map fun y => (r.f a b y.1, r.f a b y.2)
    have := (Built.h (S := S') g (rho (r.mk g) (r.ts ·.1) (fun i => (kon r.z i, kon r.z i)) a b z') fun y u => by
      rcases rho_mem u with u | rfl | rfl
      · obtain ⟨x, v, rfl⟩ := mem_map.1 u; exact el i x v
      · exact kb
      · exact .num _).c2
    rw [fs, sn, ← rho_map (ts' := r.ts) (k' := kon r.z) (fun _ _ => rfl) rfl rfl, ← rho_map (ts' := r.ts) (k' := kon r.z) (g := Prod.snd)
      (forall_mem_map.2 fun y u => (t _ _ (el i y u)).symm) rfl rfl] at this
    rw [f, F_h, F_h]; simpa only [z', fs, sn, map_map, Function.comp_def, ru] using this
omit ok ab in
theorem built_f {q q' : Term → Bool} (m : ∀ x, q x = true → q' (r.f a b x) = true) (kb : Term.built q' false (kon r.z b) = true) :
    ∀ x l, Term.built q l x = true → Term.built q' l (r.f a b x) = true := by
  intro x
  induction x with
  | cons x y i j => intro l; cases l <;> simp only [Term.built, F, Bool.and_eq_true]; exact nofun; exact .imp (i _) (j _)
  | h g x i =>
    intro l; cases l; rotate_left; exact nofun
    refine fun h => Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 h).imp (m _) fun h => ?_)
    have := i _ h; obtain ⟨z, _, rfl, _⟩ := (built_cl _ _ h).unlist
    simp only [args_list, if_true, F_list, built_ofList, all_eq_true] at this ⊢
    intro y u; rcases rho_mem u with u | rfl | rfl; exact this y u; exact kb; rfl
  | seed | coin => intro l; cases l; exact m _; exact id
  | _ => intro l; cases l <;> exact id
omit ok ab in
theorem known_f {K x} (kb : Term.known (K.map (r.f a b)) (kon r.z b) = true) : Term.known K x = true → Term.known (K.map (r.f a b)) (r.f a b x) = true :=
  built_f (fun _ h => contains_iff_mem.2 (mem_map_of_mem (contains_iff_mem.1 h))) kb x false
omit ok ab in
theorem pr_f {R R' : Term → Term → Prop} {g d d'} (h : PR R d d') (m : ∀ x y, R x y → R' (g x) (g y)) : PR R' (dmap g d) (dmap g d') := by
  induction h with | w u => exact .w (m _ _ u) | n => exact .n _ | nil => exact .nil | cons _ _ i j => exact .cons i j | set _ i => exact .set i
/-- frames that show z at one place stay alike -/
theorem oeq_f {l0 l1 m0 m1 d d'} (h : OEq l0 l1 d d') (z : Z d d' r.z r.z) (o0 : ∀ x y, m0 x y = l0 (r.f b a x) (r.f b a y)) (o1 : ∀ x y, m1 x y = l1 (r.f b a x) (r.f b a y)) :
    OEq m0 m1 (dmap (r.f a b) d) (dmap (r.f a b) d') := by
  obtain ⟨_, u, o⟩ := oeq_iff.1 h; have ba : b = 1 ∧ a = 2 ∨ b = 2 ∧ a = 1 := by omega
  have c : ∀ {x y}, C2 (fun x y => C2 (Z d d') (r.f b a x) (r.f b a y)) x y → C2 (Z d d') (r.f b a x) (r.f b a y) :=
    cl_f (fun _ _ => id) (fun _ _ c => ts_eq (u _ _ _ _ c (.base z)) fun k => u _ _ _ _ c (.num k)) (by unfold kon; split; exact .base z; exact .num _; exact .num _)
  refine oeq_of (S := fun x y => C2 (Z d d') (r.f b a x) (r.f b a y)) (fun _ _ _ _ x y => ?_) (fun _ _ _ _ x y => ?_) (pr_f (oeq_pr h) fun _ _ s => .base ?_)
  · have := u _ _ _ _ (c x) (c y); exact ⟨fun e => inj ok ba (this.1 (e ▸ rfl)), fun e => inj ok ba (this.2 (e ▸ rfl))⟩
  · rw [o0, o1]; exact o _ _ _ _ (c x) (c y)
  · rw [inv ok ab, inv ok ab]; exact .base s
theorem ord_f {l} (t : StrictTotal l) : StrictTotal fun x y => l (r.f a b x) (r.f a b y) :=
  ⟨fun _ => t.1 _, fun _ _ _ => t.2.1 _ _ _, fun _ _ => (t.2.2 _ _).imp_left (inj ok ab)⟩
end Rule
end LedgerRules.VoidMachine
