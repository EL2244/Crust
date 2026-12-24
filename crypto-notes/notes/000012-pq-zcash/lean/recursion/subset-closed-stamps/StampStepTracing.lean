/-! Path-local tracing through one aggregation step. -/
namespace Trace
variable {X T D : Type}
inductive Inp (X T D : Type) where
  | leaf (x : X) | node (a b : D) | toll (t : T) (a : D)
  deriving DecidableEq
/-- a path: one active leaf, siblings are cuts -/
inductive Path (X T D : Type) where
  | leaf (x : X) | L (p : Path X T D) (h : D) | R (h : D) (p : Path X T D) | toll (t : T) (p : Path X T D)
/-- marked trees -/
inductive MT (X T D : Type) where
  | leaf (x : X) | cut (h : D) | toll (t : T) (q : MT X T D) | node (a b : MT X T D)
  | keep0 (a b : MT X T D) | keep1 (a b : MT X T D)
variable (H : Inp X T D → D) (S : Inp X T D → Prop)
def Path.rt : Path X T D → D
  | .leaf x => H (.leaf x) | .L p h => H (.node p.rt h) | .R h p => H (.node h p.rt)
  | .toll t p => H (.toll t p.rt)
def Path.lf : Path X T D → X
  | .leaf x => x | .L p _ => p.lf | .R _ p => p.lf | .toll _ p => p.lf
def Path.tl : Path X T D → List T
  | .leaf _ => [] | .L p _ => p.tl | .R _ p => p.tl | .toll t p => t :: p.tl
/-- depth: the number of nodes and tolls on the longest branch -/
def Path.dep : Path X T D → Nat
  | .leaf _ => 0 | .L p _ => p.dep + 1 | .R _ p => p.dep + 1 | .toll _ p => p.dep + 1
def MT.dep : MT X T D → Nat
  | .leaf _ => 0 | .cut _ => 0 | .toll _ q => q.dep + 1 | .node a b => max a.dep b.dep + 1
  | .keep0 a b => max a.dep b.dep + 1 | .keep1 a b => max a.dep b.dep + 1
/-- every input hashed for the path lies in S -/
def Path.ok : Path X T D → Prop
  | .leaf x => S (.leaf x) | .L p h => S (.node (p.rt H) h) ∧ p.ok | .R h p => S (.node h (p.rt H)) ∧ p.ok
  | .toll t p => S (.toll t (p.rt H)) ∧ p.ok
def MT.up : MT X T D → D
  | .leaf x => H (.leaf x) | .cut h => h | .toll t q => H (.toll t q.up)
  | .node a b => H (.node a.up b.up) | .keep0 a b => H (.node a.up b.up) | .keep1 a b => H (.node a.up b.up)
def MT.dn : MT X T D → D
  | .leaf x => H (.leaf x) | .cut h => h | .toll t q => H (.toll t q.dn)
  | .node a b => H (.node a.dn b.dn) | .keep0 a _ => a.dn | .keep1 _ b => b.dn
/-- the inputs hashed for up and dn along the surviving part lie in S -/
def MT.ok : MT X T D → Prop
  | .leaf x => S (.leaf x) | .cut _ => True
  | .toll t q => S (.toll t (q.up H)) ∧ S (.toll t (q.dn H)) ∧ q.ok
  | .node a b => S (.node (a.up H) (b.up H)) ∧ S (.node (a.dn H) (b.dn H)) ∧ a.ok ∧ b.ok
  | .keep0 a b => S (.node (a.up H) (b.up H)) ∧ a.ok
  | .keep1 a b => S (.node (a.up H) (b.up H)) ∧ b.ok
def InjOn : Prop := ∀ a b, S a → S b → H a = H b → a = b
def Collision : Prop := ∃ a b, S a ∧ S b ∧ a ≠ b ∧ H a = H b
variable {H S}
theorem inv_leaf (inj : InjOn H S) {x} {P : Path X T D} (s : S (.leaf x)) (o : P.ok H S)
    (e : P.rt H = H (.leaf x)) : P = .leaf x := by
  cases P with
  | leaf y => cases inj _ _ o s e; rfl
  | L p h => cases inj _ _ o.1 s e
  | R h p => cases inj _ _ o.1 s e
  | toll t p => cases inj _ _ o.1 s e
theorem inv_toll (inj : InjOn H S) {t a} {P : Path X T D} (s : S (.toll t a)) (o : P.ok H S)
    (e : P.rt H = H (.toll t a)) : ∃ p, P = .toll t p ∧ p.rt H = a ∧ p.ok H S := by
  cases P with
  | leaf y => cases inj _ _ o s e
  | L p h => cases inj _ _ o.1 s e
  | R h p => cases inj _ _ o.1 s e
  | toll t p => cases inj _ _ o.1 s e; exact ⟨p, rfl, rfl, o.2⟩
theorem inv_node (inj : InjOn H S) {a b} {P : Path X T D} (s : S (.node a b)) (o : P.ok H S)
    (e : P.rt H = H (.node a b)) : (∃ p, P = .L p b ∧ p.rt H = a ∧ p.ok H S) ∨
      (∃ p, P = .R a p ∧ p.rt H = b ∧ p.ok H S) := by
  cases P with
  | leaf y => cases inj _ _ o s e
  | L p h => cases inj _ _ o.1 s e; exact .inl ⟨p, rfl, rfl, o.2⟩
  | R h p => cases inj _ _ o.1 s e; exact .inr ⟨p, rfl, rfl, o.2⟩
  | toll t p => cases inj _ _ o.1 s e
theorem untrim_inj (inj : InjOn H S) : ∀ (Q : MT X T D) (P : Path X T D), Q.ok H S → P.ok H S →
    P.rt H = Q.dn H → ∃ P' : Path X T D, P'.ok H S ∧ P'.rt H = Q.up H ∧ P'.lf = P.lf ∧ P'.tl = P.tl ∧
      P'.dep ≤ P.dep + Q.dep := by
  intro Q
  induction Q with
  | leaf x => intro P _ o e; exact ⟨P, o, e, rfl, rfl, Nat.le_refl _⟩
  | cut h => intro P _ o e; exact ⟨P, o, e, rfl, rfl, Nat.le_refl _⟩
  | toll t q ih =>
    intro P k o e
    obtain ⟨p, rfl, e', o'⟩ := inv_toll inj k.2.1 o e
    obtain ⟨p', a, b, c, d, f⟩ := ih p k.2.2 o' e'
    exact ⟨.toll t p', ⟨b ▸ k.1, a⟩, by simp [Path.rt, MT.up, b], c, by simp [Path.tl, d],
      by simp only [Path.dep, MT.dep]; omega⟩
  | node a b iha ihb =>
    intro P k o e
    rcases inv_node inj k.2.1 o e with ⟨p, rfl, e', o'⟩ | ⟨p, rfl, e', o'⟩
    · obtain ⟨p', u, v, c, d, f⟩ := iha p k.2.2.1 o' e'
      exact ⟨.L p' (b.up H), ⟨v ▸ k.1, u⟩, by simp [Path.rt, MT.up, v], c, d,
        by simp only [Path.dep, MT.dep]; omega⟩
    · obtain ⟨p', u, v, c, d, f⟩ := ihb p k.2.2.2 o' e'
      exact ⟨.R (a.up H) p', ⟨v ▸ k.1, u⟩, by simp [Path.rt, MT.up, v], c, d,
        by simp only [Path.dep, MT.dep]; omega⟩
  | keep0 a b iha _ =>
    intro P k o e
    obtain ⟨p', u, v, c, d, f⟩ := iha P k.2 o e
    exact ⟨.L p' (b.up H), ⟨v ▸ k.1, u⟩, by simp [Path.rt, MT.up, v], c, d,
      by simp only [Path.dep, MT.dep]; omega⟩
  | keep1 a b _ ihb =>
    intro P k o e
    obtain ⟨p', u, v, c, d, f⟩ := ihb P k.2 o e
    exact ⟨.R (a.up H) p', ⟨v ▸ k.1, u⟩, by simp [Path.rt, MT.up, v], c, d,
      by simp only [Path.dep, MT.dep]; omega⟩
/-- lines of one step: In = input roots, Lv = tolls this level may add, ty = statement type -/
inductive Line (H : Inp X T D → D) (S : Inp X T D → Prop) (In : D → Prop) (Lv : T → Prop)
    (ty : X → Bool) (Up : X → X → Prop) : D → Prop
  | use {r} : In r → Line H S In Lv ty Up r
  | join {a b} : Line H S In Lv ty Up a → Line H S In Lv ty Up b → S (.node a b) →
      Line H S In Lv ty Up (H (.node a b))
  | toll {a t} : Line H S In Lv ty Up a → Lv t → S (.toll t a) → Line H S In Lv ty Up (H (.toll t a))
  | trim {Q : MT X T D} : Line H S In Lv ty Up (Q.up H) → Q.ok H S → Line H S In Lv ty Up (Q.dn H)
  | upg {x y} : Line H S In Lv ty Up (H (.leaf x)) → ty x = false → ty y = true → Up x y →
      S (.leaf x) → S (.leaf y) → Line H S In Lv ty Up (H (.leaf y))
def Concl (H : Inp X T D → D) (S : Inp X T D → Prop) (In : D → Prop) (Lv : T → Prop)
    (ty : X → Bool) (Up : X → X → Prop) (y : X) (l : List T) : Prop :=
  ∃ (P' : Path X T D) (pre : List T), P'.ok H S ∧ In (P'.rt H) ∧ l = pre ++ P'.tl ∧ (∀ t ∈ pre, Lv t) ∧
    (P'.lf = y ∨ (ty P'.lf = false ∧ ty y = true ∧ P'.tl = [] ∧ Up P'.lf y))
theorem step_inj {In Lv ty Up} (inj : InjOn H S) {g} (d : Line H S In Lv ty Up g) :
    ∀ P : Path X T D, P.ok H S → P.rt H = g → Concl H S In Lv ty Up P.lf P.tl := by
  induction d with
  | use i => intro P o e; exact ⟨P, [], o, e ▸ i, rfl, by simp, .inl rfl⟩
  | join _ _ s iha ihb =>
    intro P o e
    rcases inv_node inj s o e with ⟨p, rfl, e', o'⟩ | ⟨p, rfl, e', o'⟩
    · exact iha p o' e'
    · exact ihb p o' e'
  | @toll a t _ lv s ih =>
    intro P o e
    obtain ⟨p, rfl, e', o'⟩ := inv_toll inj s o e
    obtain ⟨P', pre, u, v, w, z, c⟩ := ih p o' e'
    refine ⟨P', t :: pre, u, v, by simp [Path.tl, w], ?_, c⟩
    intro t' m
    rcases List.mem_cons.1 m with rfl | m
    · exact lv
    · exact z _ m
  | trim _ k ih =>
    intro P o e
    obtain ⟨p', u, v, c, d, _⟩ := untrim_inj inj _ P k o e
    exact c ▸ d ▸ ih p' u v
  | @upg x y _ tx ty' up sx sy ih =>
    intro P o e
    cases inv_leaf inj sy o e
    obtain ⟨P', pre, u, v, w, z, c⟩ := ih (.leaf x) sx rfl
    have hn : P'.tl = [] := (List.append_eq_nil_iff.1 w.symm).2
    rcases c with c | c
    · have c' : P'.lf = x := c
      exact ⟨P', pre, u, v, w, z, .inr ⟨c' ▸ tx, ty', hn, c' ▸ up⟩⟩
    · have : ty x = true := c.2.1
      simp [tx] at this
theorem coll_or_inj (H : Inp X T D → D) (S : Inp X T D → Prop) : Collision H S ∨ InjOn H S := by
  by_cases h : Collision H S
  · exact .inl h
  · exact .inr fun a b sa sb e => Classical.byContradiction fun ne => h ⟨a, b, sa, sb, ne, e⟩

/-! The witness of one step as data: a list of lines, and the list of the inputs that are hashed. -/
variable (H)
def Path.ins : Path X T D → List (Inp X T D)
  | .leaf x => [.leaf x] | .L p h => .node (p.rt H) h :: p.ins | .R h p => .node h (p.rt H) :: p.ins
  | .toll t p => .toll t (p.rt H) :: p.ins
/-- the inputs hashed for up and dn along the surviving part -/
def MT.ins : MT X T D → List (Inp X T D)
  | .leaf x => [.leaf x] | .cut _ => []
  | .toll t q => .toll t (q.up H) :: .toll t (q.dn H) :: q.ins
  | .node a b => .node (a.up H) (b.up H) :: .node (a.dn H) (b.dn H) :: (a.ins ++ b.ins)
  | .keep0 a b => .node (a.up H) (b.up H) :: a.ins
  | .keep1 a b => .node (a.up H) (b.up H) :: b.ins
inductive Rule (X T D : Type) where
  | use (r : D) | join (a b : D) | toll (t : T) (a : D) | trim (Q : MT X T D) | upg (x y : X)
/-- the digest on the line -/
def Rule.out : Rule X T D → D
  | .use r => r | .join a b => H (.node a b) | .toll t a => H (.toll t a) | .trim Q => Q.dn H
  | .upg _ y => H (.leaf y)
/-- the digests that must stand on earlier lines -/
def Rule.needs : Rule X T D → List D
  | .use _ => [] | .join a b => [a, b] | .toll _ a => [a] | .trim Q => [Q.up H] | .upg x _ => [H (.leaf x)]
def Rule.ins : Rule X T D → List (Inp X T D)
  | .use _ => [] | .join a b => [.node a b] | .toll t a => [.toll t a] | .trim Q => Q.ins H
  | .upg x y => [.leaf x, .leaf y]
def Rule.side (In : D → Prop) (Lv : T → Prop) (ty : X → Bool) (Up : X → X → Prop) : Rule X T D → Prop
  | .use r => In r | .join _ _ => True | .toll t _ => Lv t | .trim _ => True
  | .upg x y => ty x = false ∧ ty y = true ∧ Up x y
/-- a valid list of lines, the last line first -/
def Lines (In : D → Prop) (Lv : T → Prop) (ty : X → Bool) (Up : X → X → Prop) : List (Rule X T D) → Prop
  | [] => True
  | r :: ls => r.side In Lv ty Up ∧ (∀ g ∈ r.needs H, g ∈ ls.map (Rule.out H)) ∧ Lines In Lv ty Up ls
variable {H}
theorem Path.ok_of : ∀ P : Path X T D, (∀ i ∈ P.ins H, S i) → P.ok H S := by
  intro P; induction P <;> simp_all [Path.ok, Path.ins]
theorem MT.ok_of : ∀ Q : MT X T D, (∀ i ∈ Q.ins H, S i) → Q.ok H S := by
  intro Q; induction Q <;> simp_all [MT.ok, MT.ins, or_imp, forall_and]
theorem Lines.line {In Lv ty Up} : ∀ ls : List (Rule X T D), Lines H In Lv ty Up ls →
    (∀ i ∈ ls.flatMap (Rule.ins H), S i) → ∀ g ∈ ls.map (Rule.out H), Line H S In Lv ty Up g
  | [], _, _, _, m => by simp at m
  | r :: ls, ⟨s, n, v⟩, h, g, m => by
    have ih := Lines.line ls v fun i hi => h i (List.mem_append_right _ hi)
    have h0 : ∀ i ∈ r.ins H, S i := fun i hi => h i (List.mem_append_left _ hi)
    rcases List.mem_cons.1 m with rfl | m
    · cases r with
      | use r => exact .use s
      | join a b =>
        exact .join (ih _ (n a (by simp [Rule.needs]))) (ih _ (n b (by simp [Rule.needs])))
          (h0 _ (by simp [Rule.ins]))
      | toll t a => exact .toll (ih _ (n _ (List.mem_singleton_self _))) s (h0 _ (by simp [Rule.ins]))
      | trim Q => exact .trim (ih _ (n _ (List.mem_singleton_self _))) (Q.ok_of h0)
      | upg x y =>
        exact .upg (ih _ (n _ (List.mem_singleton_self _))) s.1 s.2.1 s.2.2
          (h0 _ (by simp [Rule.ins])) (h0 _ (by simp [Rule.ins]))
    · exact ih g m

/-- Lemma 2: two of the inputs hashed for P and Q collide, or the path grows back, and hashes no further input. -/
theorem untrim (Q : MT X T D) (P : Path X T D) (e : P.rt H = Q.dn H) :
    Collision H (· ∈ P.ins H ++ Q.ins H) ∨ ∃ P' : Path X T D, P'.ok H (· ∈ P.ins H ++ Q.ins H) ∧
      P'.rt H = Q.up H ∧ P'.lf = P.lf ∧ P'.tl = P.tl ∧ P'.dep ≤ P.dep + Q.dep :=
  (coll_or_inj H _).imp id fun inj =>
    untrim_inj inj Q P (Q.ok_of fun _ => List.mem_append_right _)
      (P.ok_of fun _ => List.mem_append_left _) e

/-- Lemma 3: two of the inputs hashed for the path and the lines collide, or the path traces to an input root,
along a path that hashes no further input. -/
theorem step {In Lv ty Up} (ls : List (Rule X T D)) (v : Lines H In Lv ty Up ls) (P : Path X T D)
    (e : P.rt H ∈ ls.map (Rule.out H)) :
    Collision H (· ∈ P.ins H ++ ls.flatMap (Rule.ins H)) ∨
      Concl H (· ∈ P.ins H ++ ls.flatMap (Rule.ins H)) In Lv ty Up P.lf P.tl :=
  (coll_or_inj H _).imp id fun inj =>
    step_inj inj (Lines.line ls v (fun _ => List.mem_append_right _) _ e) P
      (P.ok_of fun _ => List.mem_append_left _) rfl
#print axioms untrim
#print axioms step
end Trace
