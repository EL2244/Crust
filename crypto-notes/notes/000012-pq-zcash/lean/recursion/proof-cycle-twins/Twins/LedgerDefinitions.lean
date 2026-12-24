import Twins.TwinDefinitions
/-! # Derivations, ledger ends, parties with secrets. Definitions only. -/
open Classical
noncomputable section
namespace LazyTwins
variable {T : Ty} {C V Rq An St Sec Pub α β : Type}
/-- a finite tree of nodes (id, rank, root, table) -/
inductive DT (T : Ty) | mk (id : T.Id) (rk : ℕ) (root : T.Root) (W : T.W) (kids : List (DT T))
def DT.id : DT T → T.Id | .mk i .. => i
def DT.rk : DT T → ℕ | .mk _ r .. => r
def DT.root : DT T → T.Root | .mk _ _ r .. => r
/-- a node of the graph: the name of its last step, id, rank, root, table -/
structure Row (T : Ty) where (nm : Name T) (id : T.Id) (rk : ℕ) (root : T.Root) (W : T.W)
def Row.Is (r : Row T) (u : Node T) : Prop := r.id = u.id ∧ r.rk = u.rk ∧ r.root = u.root
namespace Sys
variable (S : Sys T)
/-- A derivation as a list, parents first: each slot is filled by a row further down. -/
def Lk (B : T.C → Option T.V) : List (Row T) → Prop
  | [] => True
  | r :: l => let ks := (S.frame r.id r.W).kids
    ((∃ x, S.valid ⟨r.id, r.rk, x⟩ r.W) ∧ (∀ q ∈ S.pairs r.id (S.Lam r.id r.W), ∃ v ∈ B q.1, S.ok q.2 v) ∧
      S.allow r.id (ks.map (·.id)) ∧ (∀ c ∈ ks, c.rk ≤ r.rk) ∧ run B (S.app r.id r.W (ks.map (·.root))) = some r.root) ∧
    (∀ c ∈ ks, ∃ r' ∈ l, r'.Is c) ∧ Lk B l
def Graph (B : T.C → Option T.V) (us : List (Node T)) (l : List (Row T)) : Prop := S.Lk B l ∧ ∀ u ∈ us, ∃ r ∈ l, r.Is u
/-- **The extractor on the graph**: depth first, each last step opened once. -/
def grow (D : L T) : ℕ → List (Row T) → Node T → List (Row T)
  | 0, l, _ => l
  | n + 1, l, u => match run (get D) (S.ver S.reg u), S.tab D u with
    | some o, some W => let x : Name T := (.step (.inl (S.dom u.id u.rk)) (S.len u.id), o.1)
      if x ∈ l.map (·.nm) then l else ⟨x, u.id, u.rk, u.root, W⟩ :: (S.frame u.id W).kids.foldl (grow D n) l
    | _, _ => l
def gr (D : L T) (n : ℕ) (us : List (Node T)) : List (Row T) := us.foldl (S.grow D n) []
/-- A derivation under B: slots are filled by id and rank, tables satisfy, applications hold. -/
inductive Der (B : T.C → Option T.V) : DT T → Prop
  | mk {i rk r W ks x} : S.valid ⟨i, rk, x⟩ W → (∀ q ∈ S.pairs i (S.Lam i W), ∃ v ∈ B q.1, S.ok q.2 v) →
      S.allow i (ks.map DT.id) → (∀ c ∈ ks, c.rk ≤ rk) → run B (S.app i W (ks.map DT.root)) = some r →
      (∀ c ∈ ks, Der B c) → Der B (.mk i rk r W ks)
/-- **The extractor**: the tree of tables read from the log D, to depth n. -/
def dt (D : L T) : ℕ → Node T → Option (DT T)
  | 0, _ => none
  | n + 1, u => (S.tab D u).map fun W => .mk u.id u.rk u.root W ((S.frame u.id W).kids.filterMap (dt D n))
/-- The end of the unfolding theorem that the ledger uses: off the events ev, accepted objects have derivations. -/
def Yields (acc : L T → Node T → Prop) (ev : L T → T.C → T.V → Prop) : Prop := (∀ D c v, S.Clash D c v → ev D c v) ∧
  ∀ D u n, S.Keys D → Free ev D → acc D u → S.size D ≤ n → ∃ t ∈ S.dt D n u, S.Der (get D) t
/-- Q bounds the entries in classes up to the first event of ev that shows -/
def Upto (ev : L T → T.C → T.V → Prop) (P : P T α) (D₀ : L T) (Q : ℕ) : Prop :=
  ∀ r E, Ends P D₀ r E → ∀ D, D <:+ E → Free ev D.tail → S.size D ≤ Q
/-- The unfolding theorem as later theorems use it: acceptance acc, events ev, error κ at Q -/
structure Twin [Fintype T.V] (acc : L T → Node T → Prop) (ev : L T → T.C → T.V → Prop) (Q : ℕ) (κ : ℝ) : Prop where
  yields : S.Yields acc ev
  graph : ∀ D us n, S.Keys D → Free ev D → (∀ u ∈ us, acc D u) → S.size D ≤ n →
    S.Graph (get D) us (S.gr D n us) ∧ (S.gr D n us).length ≤ S.size D
  mono : ∀ D E u, (∀ c v, get D c = some v → get E c = some v) → acc D u → acc E u
  rare : ∀ (α : Type) (P : P T α) D₀, Free ev D₀ → S.Upto ev P D₀ Q → pr P D₀ (fun E => ¬ (Free ev E ∧ S.size E ≤ Q)) ≤ κ
/-- B gives the circuits' constants -/
def Const (B : T.C → Option T.V) : Prop := ∀ p ∈ S.cst, B p.1 = some p.2
/-- the view V is part of the log D, holds the keys and every entry that is not app or free -/
def View (V D : L T) : Prop := S.Keys V ∧ V ⊆ D ∧ ∀ p ∈ D, S.parse p.1 ≠ none → p ∈ V
/-- ledger calls have distinct values and none is 0 -/
def Clean (B : T.C → Option T.V) : Prop := ∀ c v, S.isApp c → B c = some v →
  S.dg v ≠ S.zero ∧ ∀ c' v', S.isApp c' → B c' = some v' → S.dg v = S.dg v' → c = c'
/-- the program logs no entry of a proof, fold, header, pad or record class -/
def Avoids (P : P T α) : Prop := ∀ D r E, Ends P D r E → ∀ p ∈ E, p ∈ D ∨ S.parse p.1 = none
end Sys
/-- the list holds a collision or a preimage of z under the fixed function h -/
def Break {I J : Type} (h : I → J) (z : J) (l : List I) : Prop :=
  ∃ a ∈ l, h a = z ∨ ∃ b ∈ l, a ≠ b ∧ h a = h b
/-- A party that calls the oracle and sends requests to devices. -/
inductive Game (C V Rq An α : Type)
  | ret (a : α) | call (c : C) (k : V → Game C V Rq An α) | dev (r : Rq) (k : An → Game C V Rq An α)
/-- Devices keep a secret state and call the oracle unseen; requests and answers are kept. -/
def Game.play (dv : St → Rq → Prog C V (An × St)) : Game C V Rq An α → St → List (Rq × An) → Prog C V (α × List (Rq × An))
  | .ret a, _, tr => .ret (a, tr)
  | .call c k, s, tr => .call c fun v => (k v).play dv s tr
  | .dev r k, s, tr => (dv s r).bind fun o => (k o.1).play dv o.2 ((r, o.1) :: tr)
/-- at most n cells outside the list are called -/
def Game.Calls : Game C V Rq An α → List C → ℕ → Prop
  | .ret _, _, _ => True
  | .call c k, l, n => if c ∈ l then ∀ v, (k v).Calls l n else 0 < n ∧ ∀ v, (k v).Calls (c :: l) (n - 1)
  | .dev _ k, l, n => ∀ a, (k a).Calls l n
/-- **The forger**: run the party, keep its own calls and requests, output a function of that view. -/
def Game.forger (out : α → List (Rq × An) → Log C V → β) : Game C V Rq An α → List (Rq × An) → Log C V → Game C V Rq An β
  | .ret a, tr, D => .ret (out a tr D)
  | .call c k, tr, D => .call c fun v => (k v).forger out tr ((c, v) :: D)
  | .dev r k, tr, D => .dev r fun a => (k a).forger out ((r, a) :: tr) D
/-- Run the party; halt at the first moment at which its view (requests, own calls) gives an alarm. -/
def Game.watch (al : List (Rq × An) → Log C V → Option β) :
    Game C V Rq An α → List (Rq × An) → Log C V → Game C V Rq An (Option β)
  | .ret _, tr, D => .ret (al tr D)
  | .call c k, tr, D => if (al tr D).isSome then .ret (al tr D) else .call c fun v => (k v).watch al tr ((c, v) :: D)
  | .dev r k, tr, D => if (al tr D).isSome then .ret (al tr D) else .dev r fun a => (k a).watch al ((r, a) :: tr) D
/-- the chance of E (result, final log) -/
def prr [Fintype V] (P : Prog C V α) (D : Log C V) (E : α → Log C V → Prop) : ℝ :=
  ex (fun r L => if ∃ a ∈ r, E a L then 1 else 0) P D
/-- the mean of g (result, log) over a uniform secret and the set-up calls -/
def setup [Fintype V] [Fintype Sec] (su : Sec → Prog C V α) (g : α → Log C V → ℝ) : ℝ :=
  (∑ s, ex (fun r D => r.elim 0 fun o => g o D) (su s) []) / Fintype.card Sec
/-- The game: set-up, then the party A plays against the devices; the chance of E. -/
def game [Fintype V] [Fintype Sec] (su : Sec → Prog C V (Pub × St)) (dv : St → Rq → Prog C V (An × St))
    (A : Pub → Game C V Rq An α) (E : Pub → α × List (Rq × An) → Log C V → Prop) : ℝ :=
  setup su fun o D => prr ((A o.1).play dv o.2 []) D (E o.1)
/-- the named triple (key, message, signature) verifies on logged calls and is fresh for the requests -/
def Forged {VK Ms Sg : Type} (vf : VK → Ms → Sg → Prog C V Unit) (fresh : List (Rq × An) → VK → Ms → Prop)
    (x : Option (VK × Ms × Sg) × List (Rq × An)) (B : C → Option V) : Prop :=
  ∃ f ∈ x.1, fresh x.2 f.1 f.2.1 ∧ run B (vf f.1 f.2.1 f.2.2) = some ()
/-- Full twins only (void if vf is code): no party that calls at most q cells forges with chance above adv. -/
def EUF {VK Ms Sg : Type} [Fintype V] [Fintype Sec] (su : Sec → Prog C V (Pub × St)) (dv : St → Rq → Prog C V (An × St))
    (vf : Pub → VK → Ms → Sg → Prog C V Unit) (fresh : Pub → List (Rq × An) → VK → Ms → Prop) (q : ℕ) (adv : ℝ) : Prop :=
  ∀ F : Pub → Game C V Rq An (Option (VK × Ms × Sg)), (∀ b, (F b).Calls [] q) →
    game su dv F (fun b x E => Forged (vf b) (fresh b) x (get E)) ≤ adv
/-- The signed branch: its id, the applications, the seed and signature in a table that takes the branch, the
test F(s) = tau, the key tau' + F'(s), the verifier (calls, or code in light twins), the planted seed and key. -/
structure Signed (T : Ty) (Sd VK Sg : Type) where
  (σ : T.Id) (app0 : T.Id → T.W → List T.Root → Sys.P T T.Root) (br : T.Id → T.W → Option (Sd × Sg))
  (chk : Sd → Sys.P T Unit) (kf : Sd → Sys.P T VK) (vf : VK → T.Root → Sg → Sys.P T Unit) (s : Sd) (vk : VK)
namespace Signed
variable {Sd VK Sg : Type} (Z : Signed T Sd VK Sg) (S : Sys T)
/-- In S, each node meets its application or lies on the signed branch; the calls on the planted seed are set-up calls -/
structure Plants : Prop where
  key : run (get S.cst) (Z.kf Z.s) = some Z.vk
  app : ∀ i W rs, S.app i W rs = match Z.br i W with
    | none => Z.app0 i W rs
    | some x => (test (i = Z.σ)).bind fun _ => (Z.chk x.1).bind fun _ => (Z.kf x.1).bind fun k =>
        (Z.vf k (S.frame i W).root x.2).bind fun _ => .ret (S.frame i W).root
/-- a derivation in which each node meets its application, or has id σ and a signed root -/
def End (B : T.C → Option T.V) (us : List (Node T)) (l : List (Row T)) (signed : List T.Root) : Prop :=
  S.Graph B us l ∧ ∀ n ∈ l, run B (Z.app0 n.id n.W ((S.frame n.id n.W).kids.map (·.root))) = some n.root ∨
    n.id = Z.σ ∧ n.root ∈ signed
/-- the machine's output: seed, root, signature of the first node on the branch with an unsigned root -/
def first (l : List (Row T)) (signed : List T.Root) : Option (Sd × T.Root × Sg) :=
  l.findSome? fun n => if n.root ∈ signed then none else (Z.br n.id n.W).map fun x => (x.1, n.root, x.2)
/-- the alarm: below the objects that obj reads off the view, a node is on the branch with a root not yet signed -/
def alarm (obj : List (T.Root × Sg) → Sys.L T → List (Node T)) (Q : ℕ) (tr : List (T.Root × Sg)) (D : Sys.L T) :
    Option (Sd × T.Root × Sg) := Z.first (S.gr D Q (obj tr D)) (tr.map (·.1))
/-- the output is a forgery under the planted key; or a second preimage of tau -/
def Forge : Option (Sd × T.Root × Sg) × List (T.Root × Sg) → (T.C → Option T.V) → Prop :=
  Forged (fun _ => Z.vf Z.vk) fun tr _ r => r ∉ tr.map (·.1)
def Second (x : Option (Sd × T.Root × Sg)) (B : T.C → Option T.V) : Prop := ∃ f ∈ x, f.1 ≠ Z.s ∧ run B (Z.chk f.1) = some ()
end Signed
end LazyTwins
