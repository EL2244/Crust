import Model.TS.SimR
namespace E2E.S2.Sp
open MM Fields Classical Skel Skel.Q E2E.RO
open E2E.TR (GK SB Sh hid isVal kst)
variable {K : Kem1}

/-- The points of g₂: entries of the simulator's own table (inl), and hashes of seeds, run keys and tags (inr). -/
abbrev IX (K : Kem1) := GK K ⊕ GK K
def isW : KCall K → Prop | .rkHash .. => True | .seedHash .. => True | .thash .. => True | _ => False
noncomputable def ownV (s : ISt K) (n : KN K) (c : KCall K) : Option (GK K) := match n with | .val v => own s (.key v c) | _ => none
/-- The hash under a name that the call q reads, if any. -/
noncomputable def wkey (s : ISt K) (q : BQ K) : Option (GK K) :=
  (match q with
    | .ro c => own s c
    | .derive h c => ownV s (s.name h) c
    | .eval h c => if isVal (s.name h) then ownV s (s.name h) c else some (s.name h, c)
    | .check h c _ _ => ownV s (s.name h) c
    | _ => none).filter fun k => isW k.2
def addP (x : SB K) (k : GK K) (b : Big) : SB K := ({ x.1 with priv := (k, b) :: x.1.priv }, x.2)
section
variable [Tb K] (g₂ : IX K → Big) (cd : Codec) (nk cm : Nat)
/-- The store takes a new hash from g₂. -/
noncomputable def pre (x : SB K) (q : BQ K) : SB K :=
  match wkey x.1 q with
  | some k => if look x.1.priv k = none then addP x k (g₂ (.inr k)) else x
  | none => x
noncomputable def law₂ (k : GK K) : Dist Big := if isVal k.1 then TR.lawG k else .pure (g₂ (.inl k))
/-- As TR.implS, with the store behind it. -/
noncomputable def implE (z : Table (GK K) Big × List (GK K)) : TS.SQ K → Prog Cmd Ans (TS.SA K × (Table (GK K) Big × List (GK K)))
  | .gam k => .coin (TR.lz (law₂ g₂) z.1 k) fun r => .ret (.big r.1, r.2, z.2)
  | .free _ => .ret (.ok, z)
  | .learn k v => .ret (.ok, (k, v) :: z.1, z.2)
  | .idl plan c => let pl := TR.fresh z.2 plan
    .coin (iid (unifT Big) pl.length) fun zs => .ask c fun a =>
      .ret (.ans a ((pl.zip zs).map fun e => (e.1.1, TR.blank e.1.2 e.2)), z.1, pl.map (·.1) ++ z.2)
  | .box x q => .coin (kst K cd nk cm (pre g₂ x q) q) fun r => .ret (.res r, z)
/-- The table on which a superposition call is answered: one look-up in the lists of the state, one entry of g and one of g₂. -/
noncomputable def tabE (s : ISt K) (Γ : Table (GK K) Big) (c : Call K) : Big :=
  match own s c with
  | some k => if hid k.2 then (look Γ k).getD (g₂ (.inl k)) else (look s.priv k).getD (g₂ (.inr k))
  | none => s.peek c
end

def Wr (A B : GK K → Option Big) (x y : SB K) : Prop :=
  x = ({ y.1 with priv := x.1.priv }, y.2) ∧ (∀ k : GK K, ¬ isW k.2 → look x.1.priv k = look y.1.priv k) ∧
    ∀ k : GK K, isW k.2 → look x.1.priv k = A k ∧ look y.1.priv k = B k
def OkQ : BQ K → Prop | .check _ c _ _ => ¬ isW c | _ => True
def upQ : TR.SQ K → TS.SQ K | .gam k => .gam k | .free k => .free k | .learn k v => .learn k v | .idl p c => .idl p c
def upA : TR.SA K → TS.SA K | .big b => .big b | .ok => .ok | .ans a r => .ans a r
inductive Bis [Tb K] (cd : Codec) (nk cm : Nat) {α : Type} : (GK K → Option Big) → (GK K → Option Big) →
    Prog (TR.SQ K) (TR.SA K) (α × SB K) → Prog (TS.SQ K) (TS.SA K) (α × SB K) → Prop
  | ret {A B} (a : α) {x y} : Wr A B x y → Bis cd nk cm A B (.ret (a, x)) (.ret (a, y))
  | ask {A B} (q) {k k'} : (∀ a, Bis cd nk cm A B (k a) (k' (upA a))) → Bis cd nk cm A B (.ask q k) (.ask (upQ q) k')
  | coin {A B} {β : Type} (d : Dist β) {k k'} : (∀ b, Bis cd nk cm A B (k b) (k' b)) → Bis cd nk cm A B (.coin d k) (.coin d k')
  | box {A B x y} (q) {k k'} : Wr A B x y → OkQ q → (∀ a A' B' x' y', Wr A' B' x' y' → Bis cd nk cm A' B' (k (a, x')) (k' (.res (a, y')))) →
      Bis cd nk cm A B (.coin (kst K cd nk cm x q) k) (.ask (.box y q) k')
def StmtCode (K : Kem1) : Prop := ∀ [Tb K] (cd : Codec) (U : Setup) (cap : Caps) (E : Env) (np nk cm : Nat) (named : Bool) (σ : Sh K)
  (q : RCmd K) A B x y, Wr A B x y →
    Bis cd nk cm A B (TR.sctrl cd U cap E np nk cm named σ q x) (TS.sctrl cd U cap E np nk cm named σ q y)
def StmtStore (K : Kem1) : Prop := ∀ [Tb K] (cd : Codec) (nk cm : Nat) (q : BQ K),
  (∀ (x : SB K) k, wkey x.1 q = some k → look x.1.priv k = none → ∀ F : BA K × SB K → Rat,
    (kst K cd nk cm x q).E F = (unifT Big).E fun b => (kst K cd nk cm (addP x k b) q).E F) ∧
  ∀ A B (x y : SB K), Wr A B x y → OkQ q → (∀ k, wkey y.1 q = some k → A k ≠ none ∧ A k = B k) → ∀ F F' : BA K × SB K → Rat,
    (∀ r r', (kst K cd nk cm x q).Supp r → (kst K cd nk cm y q).Supp r' → r.1 = r'.1 → Wr A B r.2 r'.2 → F r = F' r') →
    (kst K cd nk cm x q).E F = (kst K cd nk cm y q).E F'

end E2E.S2.Sp
