import Base.ResThm
namespace Frm
open Skel Comp Classical

noncomputable def put {α β : Type} (g : α → β) (a : α) (b : β) : α → β := fun x => if x = a then b else g x

section
variable {α β γ : Type}
theorem put_self (g : α → β) (a : α) (b : β) : put g a b a = b := by simp [put]
theorem put_ne (g : α → β) {a x : α} (b : β) (h : x ≠ a) : put g a b x = g x := by simp [put, h]
theorem put_id (g : α → β) (a : α) : put g a (g a) = g := by funext x; by_cases h : x = a <;> simp [put, h]
theorem put_twice (g : α → β) (a : α) (b c : β) : put (put g a b) a c = put g a c := by
  funext x; by_cases h : x = a <;> simp [put, h]
theorem put_comm (f : α → β) {a a' : α} (h : a ≠ a') (x y : β) : put (put f a x) a' y = put (put f a' y) a x := by
  funext c; unfold put; by_cases c = a <;> by_cases c = a' <;> simp_all
theorem put_map (φ : β → γ) (g : α → β) (i : α) (t : β) : (fun j => φ (put g i t j)) = put (fun j => φ (g j)) i (φ t) := by
  funext j; by_cases h : j = i <;> simp [put, h]
end
/-- Make the call q i for each i of the list in turn. -/
def askAll {ι Q Y : Type} (q : ι → Q) : List ι → Prog Q Y Unit
  | [] => .ret ()
  | i :: l => .ask (q i) fun _ => askAll q l
theorem le2 {a a' b b' : Rat} (h : a = a') (h' : b = b') (k : a' ≤ b') : a ≤ b := h ▸ h' ▸ k
theorem leL {a a' b : Rat} (h : a = a') (k : a' ≤ b) : a ≤ b := h ▸ k

abbrev Src (Pt Pb X A C : Type) := Res (Pt × Nat) (Option (Pb × X)) A C
abbrev SP (Pt Pb X α : Type) := Prog (Pt × Nat) (Option (Pb × X)) α
/-- Public data and values of a record are those of its first read. -/
abbrev Cache (Pb X : Type) := Nat → Option (Pb × X)

structure Req (Pt L X O : Type) where
  lab : L
  W : List Pt
  G : List Nat
  fn : (Nat → X) → O
/-- The corrupt parties, the sets among which a value may open, the maps that may open on given records, and a default value. -/
structure BoxPar (Pt X O : Type) where
  cor : Pt → Bool
  Q : List Pt → Prop
  adm : List Nat → ((Nat → X) → O) → Prop
  x0 : X

inductive BH (Pt L X O : Type) | info (i : Pt) (g : Nat) | opn (i : Pt) (r : Req Pt L X O) | get (i : Pt) (r : Req Pt L X O)
inductive BB (Pb O : Type) | pub (o : Option Pb) | bit (b : Bool) | val (o : Option O)
inductive BN (Pt L X O : Type) | log | allow (i : Pt) (r : Req Pt L X O)
inductive BD (Pt L X O : Type) | log (l : List (Pt × Req Pt L X O × O)) | bit (b : Bool)

variable {Pt Pb L X O : Type}
def Cache.val (c : Cache Pb X) (x0 : X) : Nat → X := fun g => ((c g).map (·.2)).getD x0
noncomputable def Cache.keep (c : Cache Pb X) (g : Nat) (x : Pb × X) : Cache Pb X := if (c g).isSome then c else put c g (some x)
theorem keep_some (c : Cache Pb X) (g : Nat) (x : Pb × X) : (c.keep g x g).isSome := by
  unfold Cache.keep; split
  · assumption
  · simp [put_self]
def CExt (c c' : Cache Pb X) : Prop := ∀ g x, c g = some x → c' g = some x
theorem CExt.refl (c : Cache Pb X) : CExt c c := fun _ _ h => h
theorem CExt.trans {a b c : Cache Pb X} (h : CExt a b) (h' : CExt b c) : CExt a c := fun _ _ e => h' _ _ (h _ _ e)
theorem CExt.some {c c' : Cache Pb X} (h : CExt c c') {g} (s : (c g).isSome) : (c' g).isSome := by
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 s; rw [h _ _ e]; rfl
theorem CExt.val {c c' : Cache Pb X} (h : CExt c c') (x0 : X) {g} (s : (c g).isSome) : c.val x0 g = c'.val x0 g := by
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 s; unfold Cache.val; rw [h _ _ e, e]
/-- The map φ reads only the records G. -/
def Rd (G : List Nat) (φ : (Nat → X) → O) : Prop := ∀ a b, (∀ g ∈ G, a g = b g) → φ a = φ b
/-- Admissible maps read only the records that the request names. -/
def BoxPar.Reads (B : BoxPar Pt X O) : Prop := ∀ G φ, B.adm G φ → ∀ a b, (∀ g ∈ G, a g = b g) → φ a = φ b
noncomputable def read1 (c : Cache Pb X) (i : Pt) (g : Nat) : SP Pt Pb X (Option Pb × Cache Pb X) :=
  .ask (i, g) fun a => match a with
    | some x => .ret ((c.keep g x g).map (·.1), c.keep g x)
    | none => .ret (none, c)
/-- Read the records in turn, and stop at the first that the party does not hold. -/
noncomputable def readAll (i : Pt) : List Nat → Cache Pb X → SP Pt Pb X (Bool × Cache Pb X)
  | [], c => .ret (true, c)
  | g :: l, c => (read1 c i g).bind fun r => if r.1.isSome then readAll i l r.2 else .ret (false, r.2)

structure BSt (Pt Pb L X O : Type) where
  c : Cache Pb X
  log : List (Pt × Req Pt L X O × O)
  allowed : List (Pt × Req Pt L X O)
def BSt.Asked (s : BSt Pt Pb L X O) (i : Pt) (r : Req Pt L X O) : Prop := ∃ v, (i, r, v) ∈ s.log

noncomputable def box (B : BoxPar Pt X O) :
    Proto (BH Pt L X O) (BB Pb O) (BN Pt L X O) (BD Pt L X O) (Pt × Nat) (Option (Pb × X)) where
  τ := BSt Pt Pb L X O
  t0 := ⟨fun _ => none, [], []⟩
  hon s q := match q with
    | .info i g => (read1 s.c i g).map fun x => (.pub x.1, { s with c := x.2 })
    | .opn i r =>
      if B.cor i = false ∧ i ∈ r.W ∧ B.Q r.W ∧ B.adm r.G r.fn then (readAll i r.G s.c).map fun x =>
        (.bit x.1, { s with c := x.2, log := if x.1 then (i, r, r.fn (x.2.val B.x0)) :: s.log else s.log })
      else .ret (.bit false, s)
    | .get i r => .ret (.val (if (i, r) ∈ s.allowed then some (r.fn (s.c.val B.x0)) else none), s)
  net s q := match q with
    | .log => .ret (.log s.log, s)
    | .allow i r =>
      if s.Asked i r ∧ ∀ j ∈ r.W, B.cor j = false → s.Asked j r then .ret (.bit true, { s with allowed := (i, r) :: s.allowed })
      else .ret (.bit false, s)

/-- A random oracle with values uniform on the list uY. -/
noncomputable def oracle {HX HY : Type} (uY : List HY) : Res HX HY HX HY := ⟨Table HX HY, .pure [], lazy uY, lazy uY⟩

section
open Skel.Dist
variable {H' B' N D H₁ B₁ A₁ C₁ H₂ B₂ A₂ C₂ HX HY : Type}
def TExt (τ τ' : Table HX HY) : Prop := ∀ x y, look τ x = some y → look τ' x = some y
theorem TExt.refl (τ : Table HX HY) : TExt τ τ := fun _ _ h => h
theorem TExt.trans {a b c : Table HX HY} (h : TExt a b) (h' : TExt b c) : TExt a c := fun _ _ e => h' _ _ (h _ _ e)
theorem on_l (π : Proto H' B' N D H₁ B₁) (R : Res H₁ B₁ A₁ C₁) (t s n G) : ((π.on R).adv (t, s) (.inl n)).E G =
    ((π.net t n).run R.hon s).E fun r => G (.inl r.1.1, (r.1.2, r.2)) := (E_map _ _ _).trans (E_wrap _ _ _ _ _ _)
theorem on_r (π : Proto H' B' N D H₁ B₁) (R : Res H₁ B₁ A₁ C₁) (t s a G) : ((π.on R).adv (t, s) (.inr a)).E G =
    (R.adv s a).E fun r => G (.inr r.1, (t, r.2)) := E_map _ _ _
theorem padv_l (R : Res H₁ B₁ A₁ C₁) (Z : Res H₂ B₂ A₂ C₂) (s z a G) : ((R.par Z).adv (s, z) (.inl a)).E G =
    (R.adv s a).E fun r => G (.inl r.1, (r.2, z)) := E_map _ _ _
theorem padv_r (R : Res H₁ B₁ A₁ C₁) (Z : Res H₂ B₂ A₂ C₂) (s z a G) : ((R.par Z).adv (s, z) (.inr a)).E G =
    (Z.adv z a).E fun r => G (.inr r.1, (s, r.2)) := E_map _ _ _
theorem on_init (π : Proto H' B' N D H₁ B₁) (R : Res H₁ B₁ A₁ C₁) (G) : (π.on R).init.E G = R.init.E fun s => G (π.t0, s) := E_map _ _ _
theorem par_init (R : Res H₁ B₁ A₁ C₁) (Z : Res H₂ B₂ A₂ C₂) (G) : (R.par Z).init.E G = R.init.E fun s => Z.init.E fun t => G (s, t) :=
  (E_bind _ _ _).trans (E_congr _ fun _ => E_map _ _ _)
theorem ora_init (R : Res H₁ B₁ A₁ C₁) (uY : List HY) (G) : (R.par (oracle (HX := HX) uY)).init.E G = R.init.E fun s => G (s, []) :=
  (E_bind _ _ _).trans (E_congr _ fun _ => (E_map _ _ _).trans (E_pure _ _))
end

class Mod (K M : Type) [Lean.Grind.CommRing K] extends Add M, Zero M where
  smul : K → M → M
  add_comm : ∀ a b : M, a + b = b + a
  add_assoc : ∀ a b c : M, a + b + c = a + (b + c)
  zero_add : ∀ a : M, 0 + a = a
  smul_add : ∀ (r : K) (a b : M), smul r (a + b) = smul r a + smul r b
  add_smul : ∀ (r s : K) (a : M), smul (r + s) a = smul r a + smul s a
  mul_smul : ∀ (r s : K) (a : M), smul (r * s) a = smul r (smul s a)
  one_smul : ∀ a : M, smul 1 a = a
  zero_smul : ∀ a : M, smul 0 a = 0
section
open Lean.Grind
/-- The ring as a module over itself. -/
instance (priority := low) selfMod {K : Type} [CommRing K] : Mod K K where
  toAdd := inferInstance
  toZero := inferInstance
  smul a b := a * b
  add_comm a b := by grind
  add_assoc a b c := by grind
  zero_add a := by grind
  smul_add r a b := by grind
  add_smul r s a := by grind
  mul_smul r s a := by grind
  one_smul a := by grind
  zero_smul a := by grind
instance prodMod {K M N : Type} [CommRing K] [Mod K M] [Mod K N] : Mod K (M × N) where
  add a b := (a.1 + b.1, a.2 + b.2)
  zero := (0, 0)
  smul r a := (Mod.smul r a.1, Mod.smul r a.2)
  add_comm a b := Prod.ext (Mod.add_comm (K := K) _ _) (Mod.add_comm (K := K) _ _)
  add_assoc a b c := Prod.ext (Mod.add_assoc (K := K) _ _ _) (Mod.add_assoc (K := K) _ _ _)
  zero_add a := Prod.ext (Mod.zero_add (K := K) _) (Mod.zero_add (K := K) _)
  smul_add r a b := Prod.ext (Mod.smul_add _ _ _) (Mod.smul_add _ _ _)
  add_smul r s a := Prod.ext (Mod.add_smul _ _ _) (Mod.add_smul _ _ _)
  mul_smul r s a := Prod.ext (Mod.mul_smul _ _ _) (Mod.mul_smul _ _ _)
  one_smul a := Prod.ext (Mod.one_smul _) (Mod.one_smul _)
  zero_smul a := Prod.ext (Mod.zero_smul _) (Mod.zero_smul _)
/-- Functions into a module. This is made an instance only where it is needed, as it slows the search for instances. -/
@[reducible] def funMod {K M J : Type} [CommRing K] [Mod K M] : Mod K (J → M) where
  add a b j := a j + b j
  zero _ := 0
  smul r a j := Mod.smul r (a j)
  add_comm _ _ := funext fun _ => Mod.add_comm (K := K) _ _
  add_assoc _ _ _ := funext fun _ => Mod.add_assoc (K := K) _ _ _
  zero_add _ := funext fun _ => Mod.zero_add (K := K) _
  smul_add _ _ _ := funext fun _ => Mod.smul_add _ _ _
  add_smul _ _ _ := funext fun _ => Mod.add_smul _ _ _
  mul_smul _ _ _ := funext fun _ => Mod.mul_smul _ _ _
  one_smul _ := funext fun _ => Mod.one_smul _
  zero_smul _ := funext fun _ => Mod.zero_smul _
end
/-- The map is linear over K and reads only the records G. -/
structure Lin (K : Type) [Lean.Grind.CommRing K] [Mod K X] [Mod K O] (G : List Nat) (φ : (Nat → X) → O) : Prop where
  lin : ∀ a b (r : K), φ (fun g => a g + Mod.smul r (b g)) = φ a + Mod.smul r (φ b)
  reads : ∀ a b, (∀ g ∈ G, a g = b g) → φ a = φ b

end Frm
