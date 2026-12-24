import Rime.BoundSessions.Proof.KeyGeneration.ShellRel
import Rime.Proof.KeyGeneration.ShellCorr
open Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' Fit named)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shell
export Rime.Keygen.Shell (Plain)
end Rime.BoundSessions.Keygen.Shell
noncomputable section
namespace Rime.BoundSessions.Keygen.Shell
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G} (g : (z : Ora T ⊕ Cell G) → Below T z) (C' : PieceSet G) (ld : Party G) (r : ℕ)
abbrev Right (T : Signer G) := Up T × Box' T
def right (x : Call T) (t : Right T) : Low T (x.Reply × Right T) :=
  (fun y => (y.1.1, y.1.2, y.2)) <$> (Keygen.serve C' ld r x t.1).serve (answer C' ld 0) t.2
def blank (keep : Party G → Prop) (rest : Party G → List Key) : BoundSessions.Run G → BoundSessions.Run G
  | .one _ _ x => .one 0 0 x
  | .two _ _ V e x => .two 0 0 V e x
  | .three _ _ V V' e rho sid k x => .three 0 0 V V' e rho sid (fun j => if keep j then k j else 0) x
  | .four _ _ V V' rho sid e k got x =>
    .four 0 0 V V' rho sid e (fun j => if keep j then k j else 0) (fun j => if keep j then got j else rest j) x
def steps (s : Now T) (m : ℕ) : List (BoundSessions.Run G × Reply G × Message G × Dig) := (s.2.past[m]?.map (·.steps)).getD []
def nth (s : Now T) (m k : ℕ) : Option (BoundSessions.Run G × Reply G × Message G × Dig) := (steps s m)[k]?
def sigmaOf (s : Now T) (m : ℕ) : Dig := (s.2.past[m]?.map (·.sigma)).getD 0
def rsOf (s : Now T) (m : ℕ) : Dig := (s.2.past[m]?.map (·.rs)).getD 0
def alive (s : Now T) (m : ℕ) : Option (BoundSessions.Run G) := s.1.runs[m]?.bind (·.2)
def OnRun (u : Up T) (m : ℕ) : Prop := ∃ R ∈ u.run, ∃ j, Honest j ∧ R.ms j = m
def Later (S : Kept T) (P : Kept T → (Party G → ℕ) → Dig → Prop) : Prop :=
  ∀ F ms gid, Ext S F → Inv g F → Fine r F → r ≠ G.W.qG → Cert r F.1 ms gid → P F ms gid
def restAt (rs : Dig) (a j : Party G) : List Key := (sent a j).map fun C => if C = C' then 0 else at' g (.dealDraw rs (.seed C))
def Shared (rs : Dig) (b : Box' T) (a : Party G) (h : Held G) : Prop := h.i = a ∧
  (∃ k, b.shares a = some (h.E, k) ∧ ∀ j, ¬ Honest j → k j = h.pairKeys j) ∧ (h.rootKey, h.ks) = at' g (.rootKey (at' g (.dealDraw rs .root))) ∧
  ∀ j, Honest j → if G.pairs ∧ j ≠ a then ∃ y ∈ b.sent (min a j) (max a j),
    h.pairKeys j = at' g (.pairKey (at' g (.give (at' g (.pair y.2.1 y.2.2 (number (min a j)) (number (max a j)) y.1))))) else h.pairKeys j = 0
structure Star (S : Kept T) (R : Run G) (u : Up T) (b : Box' T) (pid V₁ : Dig) : Prop where
  star : b.star = some R.ms
  mine : u.mine = some (R.ms G.W.h)
  later : Later g r S fun _ ms _ => ∀ j, Honest j → ms j = R.ms j
  seat : ∀ j, Honest j → S.1.2.past[R.ms j]?.map (fun q => (q.i, q.one)) = some (j, R.e₁ j)
  view : Hop.eval (reads g G.W.h) (view pid 1 fun j => .one (R.e₁ j)).run = some V₁
  toss : ∃ cs, b.toss = some (at' g (.dealDraw (rsOf S.1 (R.ms G.W.h)) .coin), V₁, cs, fun j => (R.e₁ j).coin) ∧
    ∀ j, Honest j → j ≠ G.W.h → cs j = at' g (.dealDraw (rsOf S.1 (R.ms j)) .coin)
  alive : ∀ j, Honest j → (alive S.1 (R.ms j)).isSome ∨ (R.sealed j).isSome
  one : ∀ j y e x d, Honest j → nth S.1 (R.ms j) 0 = some (y, .one e, .two x, d) → e = R.e₁ ∧ R.two j = some x.1 ∧ b.kem (R.ms j) = some V₁
  one' : ∀ j, Honest j → nth S.1 (R.ms j) 0 = none → R.two j = none
  seen : b.seen = R.e₂.map fun e => let x := at' g (.rho V₁ fun j => (e j).coin); (fun j => (e j).coin, x.1, x.2, g (.inl (.a x.1)))
  two : ∀ a y e x parcels tr d, Honest a → nth S.1 (R.ms a) 1 = some (y, .two e, .three x parcels tr, d) →
      R.e₂ = some (fun j => (e j).1) ∧ R.three a = some (x, parcels) ∧
      (∀ j, R.rest a j = if a < j then restAt g C' (rsOf S.1 (R.ms a)) a j else []) ∧
      ∃ V₂, Hop.eval (reads g a) (BoundSessions.view V₁ 2 fun j => .two (e j).1).run = some V₂ ∧ (∀ j, b.sent a j = if Honest j ∧ a < j then
        let y := G.W.kem.enc (e j).1.ek (at' g (.draw (sigmaOf S.1 (R.ms a)) V₂ (.m (number j) (e j).1.ek))); some (y.1, y.2, V₂) else none) ∧
      (a = ld → ∃ E ims, b.piece = some (some E) ∧ (∀ y ∈ b.seen, Hop.eval (reads g a)
        (piece (at' g (.dealDraw (rsOf S.1 (R.ms a)) (.seed C'))) y.2.2.1 C').run = some E) ∧ ∃ y ∈ x.images, b.image = some (V₂, ims, y))
  two' : ∀ a, Honest a → nth S.1 (R.ms a) 1 = none → R.three a = none ∧ (∀ j, b.sent a j = none) ∧ a ∉ b.kidded ∧ (a = ld → b.piece = none ∧ b.image = none)
  self : ∀ j, b.sent j j = none
  taken : ∀ j ∈ b.taken, ∀ a, Honest a → (R.three a).isSome
  three : ∀ a y e z x d, Honest a → nth S.1 (R.ms a) 2 = some (y, .three e z, .four x, d) → R.e₃ = some e ∧ (∀ j, Honest j → (R.three j).isSome) ∧
      (a = ld → R.shown ∧ (b.listed = some fun j => (e j).images) ∧
        ∀ σ rs V V₂ e₁ rho sid k z, y = .three σ rs V V₂ e₁ rho sid k z → b.si = some (at' g (.dealDraw rs (.opening V₂))))
  three' : nth S.1 (R.ms ld) 2 = none → ¬ R.shown ∧ b.si = none
  four : ∀ a y e V P x gid, Honest a → nth S.1 (R.ms a) 3 = some (y, .four e, .certification V P x, gid) → R.e₄ = some e ∧ b.img = some P.img ∧ R.sealed a = some (gid, V, P, x.1) ∧
      (a, gid, x.1.2) ∈ b.closed ∧ (∃ c sid, b.seen = some (c, P.rho, sid, g (.inl (.a P.rho)))) ∧
      ∃ h z, Hop.eval (reads g a) (unbox 0 gid (number a) x.1).run = some z ∧ Hop.eval (reads g a) (load P a (keys z)).run = some h ∧
        Shared g (rsOf S.1 (R.ms a)) b a h
  four' : ∀ a, Honest a → nth S.1 (R.ms a) 3 = none → R.sealed a = none ∧ b.shares a = none ∧ ∀ c ∈ b.closed, c.1 ≠ a
  sealed : ∀ a gid V P x, R.sealed a = some (gid, V, P, x) → ∃ y e z, nth S.1 (R.ms a) 3 = some (y, .four e, .certification V P (x, z), gid)
  first : (∀ e ∈ R.e₂, ∃ a, Honest a ∧ (nth S.1 (R.ms a) 1).isSome) ∧ (∀ e ∈ R.e₃, ∃ a, Honest a ∧ (nth S.1 (R.ms a) 2).isSome) ∧
    (∀ e ∈ R.e₄, ∃ a, Honest a ∧ (nth S.1 (R.ms a) 3).isSome) ∧ ∀ j, ¬ Honest j → R.sealed j = none
  closed : ∀ c ∈ b.closed, ∃ V P x, R.sealed c.1 = some (c.2.1, V, P, x) ∧ x.2 = c.2.2 ∧ Honest c.1
  img : ∀ y ∈ b.img, ∃ a gid V P x, R.sealed a = some (gid, V, P, x) ∧ P.img = y
  named : if R.named then ∃ gid V P, (∀ j, Honest j → ∃ x, R.sealed j = some (gid, V, P, x)) ∧
      b.group = some ⟨gid, P.rho, g (.inl (.a P.rho)), P.img, fun j => (P.ids j).2.2⟩ ∧ b.log = under S.1.1.log gid
    else b.group = none ∧ b.log = [] ∧ b.links = fun _ => T.empty
  began : Later g r S fun F ms _ => ∀ D, Whole F.1 ms D → D.e₁ = R.e₁
  tossed : (R.two G.W.h).isSome
def Signs (S : Kept T) (t : Right T) (n : ℕ) (x : Group G × Held G) : (Group G × Held G) ⊕ Dig × Party G → Prop
  | .inl y => x = y ∧ (∀ l, t.1.links (n, l) = S.1.1.links (n, l)) ∧ Later g r S fun _ _ gid => x.1.gid ≠ gid
  | .inr (gid, i) => t.2.group = some x.1 ∧ x.1.gid = gid ∧ Honest i ∧ x.2.i = i ∧ (∃ R ∈ t.1.run, R.named ∧ Shared g (rsOf S.1 (R.ms i)) t.2 i x.2) ∧
    ∀ l, t.2.links (i, n, l) = S.1.1.links (n, l)
structure Corr (S : Kept T) (t : Right T) : Prop where
  (lost : ¬ t.2.lost) (won : ¬ t.2.won)
  (vk : t.1.vk = S.1.1.vk) (params : t.1.params = S.1.1.description) (away : t.1.away = S.1.1.away) (log : t.1.log = S.1.1.log)
  (fresh : S.1.2.forged = none) (once : ¬ Twice S.1)
  length : t.1.insts.length = S.1.1.runs.length
  insts : ∀ (m : ℕ) i (a : Option (BoundSessions.Run G)), S.1.1.runs[m]? = some (i, a) → t.1.insts[m]? = some (i, a.map (blank
    (fun j => ¬ (OnRun t.1 m ∧ Honest j)) fun j => (t.1.run.map (·.rest j i)).getD []))
  firsts : t.1.firsts = S.1.2.past.map fun q => (q.i, q.one)
  mine : t.1.mine = mineOf r S.1 ∧ t.2.mine = t.1.mine
  pid : t.2.pid = if S.1.2.past = [] then none else S.1.1.description.map fun p => at' g (.description p)
  made : ∀ (m : ℕ) (q : Past G), S.1.2.past[m]? = some q → ∃ x pid, t.2.made m = some (q.i, x) ∧ t.2.pid = some pid ∧ q.sigma = g (.inr (.seed q.i (.run pid x)))
  unmade : ∀ m, S.1.2.past.length ≤ m → t.2.made m = none ∧ t.2.kem m = none ∧ m ∉ t.2.past
  watched : ∀ q ∈ S.1.2.past, q.one.nonce ∈ t.2.watched
  roots : ∀ V ∈ t.2.roots, ∃ z, Foreign g S z ∧ Hop.eval (reads g G.W.h) z.value.run = some V
  kem : ∀ m a, alive S.1 m = some a → t.2.kem m = match a with
    | .one .. => none | .two _ _ V .. => some V | .three _ _ V .. => some V | .four .. => t.2.kem m
  past : ∀ m ∈ t.2.past, ∀ a ∈ alive S.1 m, match a with | .one .. | .two .. => False | _ => True
  macs : ∀ c ∈ t.2.macs, Later g r S fun _ _ gid => c.2 ≠ gid
  pads : ∀ c ∈ t.2.pads, Later g r S fun F ms gid => ∀ V P b, Sealed F.1 (ms c.1) gid V P b → c.2 ≠ b.2
  signers : S.1.1.signers.length = t.1.signers.length ∧
    ∀ n x y, S.1.1.signers[n]? = some x → t.1.signers[n]? = some y → Signs g r S t n x y
  links : ∀ n l, S.1.1.signers.length ≤ n → S.1.1.links (n, l) = T.empty ∧ t.1.links (n, l) = T.empty ∧ ∀ i, t.2.links (i, n, l) = T.empty
  logs : ∀ x ∈ S.1.1.log, ∃ y ∈ S.1.1.signers, y.1.gid = x.1
  run : ∀ R ∈ t.1.run, ∃ pid V₁, t.2.pid = some pid ∧ Star g C' ld r S R t.1 t.2 pid V₁
  plain : t.1.run = none → Plain t.2 ∧ ∀ m ∈ t.1.mine, (nth S.1 m 0 = none → t.2.toss = none ∧ (alive S.1 m).isSome) ∧
    ∀ y e z, nth S.1 m 0 = some (y, .one e, z) → ∃ j, Honest j ∧ (j, e j) ∉ t.1.firsts ∧ (e j).nonce ∈ t.2.watched
  toss : t.1.mine = none → t.2.toss = none ∧ t.1.run = none
def Tie {β : Type} (y : β × Kept T) (y' : β × Right T) : Prop := Dead g r y.2 ∨ y'.2.2.won ∨ (y.1 = y'.1 ∧ Corr g C' ld r y.2 y'.2)
def Steps (p : ∀ {G} {T : Signer G}, Call T → Kept T → Right T → Prop) : Prop :=
  ∀ G (T : Signer G) C' ld w g r x S t, Fit T C' ld w → r ≤ G.W.qG → p x S t → Inv g S → Corr g C' ld r S t →
    ∀ (F : x.Reply × Kept T → ENNReal) (F' : x.Reply × Right T → ENNReal), (∀ y y', Inv g y.2 → Tie g C' ld r y y' → F y ≤ F' y') →
    avg (fixed g (left x S)) F ≤ avg (fixed g (right C' ld r x t)) F'
def Starred (x : Call T) (S : Kept T) (t : Right T) : Prop :=
  ∃ m e a, x = .step m e ∧ OnRun t.1 m ∧ alive S.1 m = some a ∧ ¬ a matches .one ..
def Lasts : Prop := ∀ G (T : Signer G) c C' ld w g r f S t, Fit T C' ld w → r ≤ G.W.qG → Inv g S → Corr g C' ld r S t →
  fixed g ((fun y => decide (Event r y.1 S.1 ∧ Apart mark y.2)) <$> (ending c f S.1).serve (logger watch) S.2) true ≤
  fixed g ((OptionT.run do
      let p ← OptionT.mk (pure t.1.params); let x ← text G.W.h 0 (check p f.recoveryData)
      discard (OptionT.mk (pure (← claim t.1 f.recoveryData x))); pure (f.ctx, f.msg, f.first, f.second)).serve (answer C' ld 0) t.2 >>= fun o =>
    raise ((boxed C' ld 0 T c).last o.1 o.2)) true
end Rime.BoundSessions.Keygen.Shell
