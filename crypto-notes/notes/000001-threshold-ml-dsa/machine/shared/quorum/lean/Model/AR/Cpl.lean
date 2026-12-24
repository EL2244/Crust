import Model.AR.SimR
import Model.AL.Game
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1}

structure Pin where
  s : Kx × Lab × Id × Id → Bool
  b : Id → Bool
def Pin.none : Pin := ⟨fun _ => false, fun _ => false⟩
def Pin.merge (p : Pin) (a c : Om) : Om :=
  (fun x => if p.s (x.1, x.2.1, x.2.2.1, x.2.2.2.1) then a.1 x else c.1 x,
   fun x => if p.s (x.1, x.2.1, x.2.2.1, x.2.2.2.1) then a.2.1 x else c.2.1 x,
   fun x => if p.b x.1 then a.2.2 x else c.2.2 x)
def Reads (i : Id) (kx : Id → Kx) (y : Kx × Lab × Id × Id) : Prop :=
  (y.2.2.1 = i ∨ y.2.2.2 = i) ∧ y.1 = kx (if y.2.2.1 = i then y.2.2.2 else y.2.2.1)
def keysOf (i : Id) (J : Join) (j : Id) : Kx := if J.link j then .inl () else .inr (i, altOf J.known i j)
noncomputable def Pin.need (p : Pin) (R : Par) (t : RunSt) : RunIn → Pin
  | .join i J => ⟨fun y => p.s y || decide (Reads i (keysOf i J) y), p.b⟩
  | .peek i J => ⟨fun y => p.s y || decide (Reads i (keysOf i J) y), p.b⟩
  | .reply i _ => ⟨fun y => p.s y || decide (∃ J, t.join i = some J ∧ Reads i (keysOf i J) y),
      fun j => p.b j || decide (j = i ∧ (R.kind = .batch ∨ 21 ≤ (t.tr i).length))⟩
  | .fin i => ⟨fun y => p.s y || decide (∃ J, t.join i = some J ∧ Reads i (keysOf i J) y), fun j => p.b j || decide (j = i)⟩
abbrev LSt := Option (Par × Om × Pin × RunSt)
noncomputable def engC (c : Dist Om) : Sys EngQ RunOut where
  σ := LSt
  init := .pure none
  step s q := match s, q with
    | none, .init R => if R.Ok then .pure (.quiet, some (R, zeroOm, .none, .init)) else .zero
    | some (R, ω, p, t), .act x => c.map fun c =>
        ((R.step (p.merge ω c) t x).1, some (R, p.merge ω c, p.need R t x, (R.step (p.merge ω c) t x).2))
    | _, _ => .zero
noncomputable def engL : Sys EngQ RunOut := engC (unifT Om)

abbrev IW := World × VSt × Table Bytes Y × List LSt
noncomputable def vst (E : Env) (cap : Caps) (c : Dist Om) : Step (VSt × Table Bytes Y × List LSt) VQ VA :=
  (vaultSys E (engC c) cap.run).step
noncomputable def ist (U : Setup) (cap : Caps) (E : Env) (c : Dist Om) : Step IW Cmd Ans :=
  Prog.wrap (AL.ctrl1 (wide U cap) cap E false) (vst E cap c)

noncomputable def put : Sl → Big → Om → Om
  | .p k l a b, z, ω => (fun x => if (x.1, x.2.1, x.2.2.1, x.2.2.2.1) = (k, l, a, b) then z.2.1 x.2.2.2.2 else ω.1 x, ω.2)
  | .q k l a b, z, ω => (ω.1, fun x => if (x.1, x.2.1, x.2.2.1, x.2.2.2.1) = (k, l, a, b) then z.2.2.1 x.2.2.2.2 else ω.2.1 x, ω.2.2)
  | .b i c, z, ω => (ω.1, ω.2.1, fun x => if (x.1, x.2.1) = (i, c) then z.2.2.2 x.2.2 else ω.2.2 x)
def Has : Sl → Om → Big → Prop
  | .p k l a b, ω, z => ∀ n, ω.1 (k, l, a, b, n) = z.2.1 n
  | .q k l a b, ω, z => ∀ n, ω.2.1 (k, l, a, b, n) = z.2.2.1 n
  | .b i c, ω, z => ∀ n, ω.2.2 (i, c, n) = z.2.2.2 n
abbrev GT (K : Kem1) := Table (GK K) Big
abbrev GP (K : Kem1) (α : Type) := Prog (GK K) Big α
def asks : List (GK K) → GP K (List Big)
  | [] => .ret []
  | k :: l => .ask k fun z => (asks l).map (z :: ·)
abbrev RS (K : Kem1) := List (GK K) × List (GK K) × IW
noncomputable def implG (U : Setup) (cap : Caps) (E : Env) (s : RS K) : SQ K → GP K (SA K × RS K)
  | .gam k => if readable k ∨ k ∈ s.2.1 then .ask k fun z => .ret (.big z, s) else Prog.fail
  | .free k => if k ∈ s.1 ∧ k ∉ s.2.1 then Prog.fail else .ret (.ok, s.1, k :: s.2.1, s.2.2)
  | .learn k v => if k ∈ s.1 then .ask k fun z => if z = v then .ret (.ok, s.1, k :: s.2.1, s.2.2) else Prog.fail else Prog.fail
  | .idl plan q =>
    let pl := fresh s.1 plan
    if ¬ ((pl.map (·.1)).Nodup ∧ (pl.map (·.2)).Nodup ∧ ∀ e ∈ pl, readable e.1 = false ∧ e.1 ∉ s.2.1) then Prog.fail else
    (asks (pl.map (·.1))).bind fun zs => .coin (unifT Om) fun c₀ =>
      .coin (ist U cap E (.pure (((pl.map (·.2)).zip zs).foldr (fun e ω => put e.1 e.2 ω) c₀)) s.2.2 q) fun r =>
        .ret (.ans r.1 ((pl.zip zs).map fun e => (e.1.1, blank e.1.2 e.2)), (pl.map (·.1) ++ s.1, s.2.1, r.2))
noncomputable abbrev lzG : Step (GT K) (GK K) Big := lazy (univ Big)
def Stable (g : GT K → Rat) : Prop :=
  (∀ Γ Γ', (∀ k, look Γ k = look Γ' k) → g Γ = g Γ') ∧ ∀ Γ k, g Γ = (lzG Γ k).E fun r => g r.2

structure Cx where
  cd : Codec
  U : Setup
  cap : Caps
  E : Env
  np : Nat
  nk : Nat
  cm : Nat
  named : Bool
  small : np ≤ 2 ^ 120
structure RW (K : Kem1) where
  x : SB K
  used : List (GK K)
  known : List (GK K)
  w : IW
  Γ : GT K
noncomputable def Cx.st (c : Cx) (K : Kem1) : Step (SB K) (BQ K) (BA K) := kse K c.cd c.nk c.cm
noncomputable def runR (c : Cx) {β : Type} (T' : M K β) (z : RW K) : Dist (β × RW K) :=
  (((T' z.x).via (implG c.U c.cap c.E) (z.used, z.known, z.w)).run lzG z.Γ).map fun r =>
    (r.1.1.1, ⟨r.1.1.2, r.1.2.1, r.1.2.2.1, r.1.2.2.2, r.2⟩)
/-- The left side is any law on results and stores. -/
def TriD (c : Cx) {α β : Type} (D : α → SB K → Prop) (d : Dist (α × SB K)) (T' : M K β) (z : RW K)
    (Q : α → SB K → β → RW K → Prop) : Prop :=
  ∀ (f : α × SB K → Rat) (g : β × RW K → Rat), (∀ r r', Q r.1 r.2 r'.1 r'.2 → f r ≤ g r') → (∀ r, D r.1 r.2 → f r ≤ 0) →
    (∀ r', 0 ≤ g r') → (∀ b (z : RW K), Stable fun Γ => g (b, { z with Γ := Γ })) → d.E f ≤ (runR c T' z).E g
def Tri (c : Cx) {α β : Type} (D : α → SB K → Prop) (T : BP K α) (T' : M K β) (x : SB K) (z : RW K)
    (Q : α → SB K → β → RW K → Prop) : Prop :=
  ∀ (f : α × SB K → Rat) (g : β × RW K → Rat), (∀ r r', Q r.1 r.2 r'.1 r'.2 → f r ≤ g r') → (∀ r, D r.1 r.2 → f r ≤ 0) →
    (∀ r', 0 ≤ g r') → (∀ b (z : RW K), Stable fun Γ => g (b, { z with Γ := Γ })) → (T.run (c.st K) x).E f ≤ (runR c T' z).E g
def Post (c : Cx) {α : Type} (T : BP K α) (x : SB K) (Q : α → SB K → Prop) : Prop := ∀ r, (T.run (c.st K) x).Supp r → Q r.1 r.2
abbrev No {α : Type} : α → SB K → Prop := fun _ _ => False

end E2E.AR
