import Rime.Estimates.Repair.Proof.KeyGeneration.ShellRel
open Common Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shell
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G} (g : (z : Ora T ⊕ Cell G) → Below T z) (C' : PieceSet G) (ld : Party G) (r : ℕ)
abbrev Right (T : Signer G) := Up T × Box' T
def right (x : Call T) (t : Right T) : Low T (x.Reply × Right T) :=
  (fun y => (y.1.1, y.1.2, y.2)) <$> (Keygen.serve C' ld r x t.1).serve (answer C' ld 0) t.2
def blank (keep : Party G → Prop) (rest : Party G → List Key) : Repair.Run G → Repair.Run G
  | .one _ _ x => .one 0 0 x
  | .two _ _ V e x => .two 0 0 V e x
  | .three _ _ V V' e rho sid k x => .three 0 0 V V' e rho sid (fun j => if keep j then k j else 0) x
  | .four _ _ V V' rho sid e k got x =>
    .four 0 0 V V' rho sid e (fun j => if keep j then k j else 0) (fun j => if keep j then got j else rest j) x
def steps (s : Now T) (m : ℕ) : List (Repair.Run G × Reply G × Message G × Dig) := (s.2.past[m]?.map (·.steps)).getD []
def nth (s : Now T) (m k : ℕ) : Option (Repair.Run G × Reply G × Message G × Dig) := (steps s m)[k]?
def sigmaOf (s : Now T) (m : ℕ) : Dig := (s.2.past[m]?.map (·.sigma)).getD 0
def rsOf (s : Now T) (m : ℕ) : Dig := (s.2.past[m]?.map (·.rs)).getD 0
def alive (s : Now T) (m : ℕ) : Option (Repair.Run G) := s.1.runs[m]?.bind (·.2)
def OnRun (u : Up T) (m : ℕ) : Prop := ∃ R ∈ u.run, ∃ j, Honest j ∧ R.ms j = m
def Later (S : Kept T) (P : Kept T → (Party G → ℕ) → Dig → Prop) : Prop :=
  ∀ F ms gid, Ext S F → Inv g F → Fine r F → r ≠ G.W.qG → Cert r F.1 ms gid → P F ms gid
def restAt (rs : Dig) (a j : Party G) : List Key := (sent a j).map fun C => if C ∈ cover C' then 0 else at' g (.dealDraw rs (.seed C))
def made3 (sigma rs V₂ sid : Dig) (A : Mat) (e : Party G → SecondEntry G) (a : Party G) :
    Y T (ThirdEntry G × List (Parcel G) × List (Fin 64) × (Party G → Dig)) := do
  let out ← (above a).mapM fun j => do
    let (ct, key) := G.W.kem.enc (e j).ek (← H (.draw sigma V₂ (.m (number j) (e j).ek)))
    let s ← H (.pair key V₂ (number a) (number j) ct); let x := hide (← dealSeeds rs a j) (← H (.pad s))
    pure ((ct, x), ← H (.tag s x), ← H (.give s))
  let ids ← (dealtBy a).mapM fun C => do seedId (← H (.dealDraw rs (.seed C))) sid C
  let E ← (dealtBy a).mapM fun C => do piece (← H (.dealDraw rs (.seed C))) sid C
  let img ← if dealtBy a = [] then pure none else do
    let (di, pad) ← H (.image V₂ a (← H (.dealDraw rs (.opening V₂))))
    pure (some (di, List.zipWith Wide.xor (E.map fun x => Wide.of (Common.image A x.2)) (List.ofFn pad)))
  pure (⟨out.map (·.2.1), ids, img⟩, out.map (·.1), E.map (·.1), fun j => (out[(above a).idxOf j]?.map (·.2.2)).getD 0)
def seedOf (S : Kept T) (R : Run G) (b : Box' T) (a : Party G) (C : PieceSet G) : Key :=
  if a ∈ C.1 then 0 else if C ∈ cover C' then ((dealer C).map fun j => at' g (.dealDraw (rsOf S.1 (R.ms j)) (.seed C))).getD 0
  else seedAt b C
def Shared (S : Kept T) (R : Run G) (b : Box' T) (sid : Dig) (a : Party G) (h : Held G) : Prop := h.i = a ∧ h.ks = 0 ∧
  (∃ k, b.shares a = some (h.E, k) ∧ ∀ j, ¬ Honest j → k j = h.pairKeys j) ∧ (∀ C, h.seed C = seedOf g C' S R b a C) ∧
  h.rootKey = at' g (.partyKey sid {a, a} ((common a a).map h.seed)) ∧ h.pairKeys a = 0 ∧
  ∀ j, Honest j → j ≠ a → h.pairKeys j = at' g (.partyKey sid {a, j} ((common a j).map h.seed))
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
  made : ∀ e ∈ R.e₂, ∃ V₂, Hop.eval (reads g G.W.h) (Repair.view V₁ 2 fun j => .two (e j)).run = some V₂ ∧
    ∀ a, Honest a → let x := at' g (.rho V₁ fun j => (e j).coin)
    ∃ m parcels tr ps, Hop.eval (reads g a) (made3 (sigmaOf S.1 (R.ms a)) (rsOf S.1 (R.ms a)) V₂ x.2 (g (.inl (.a x.1))) e a).run =
      some (m, parcels, tr, ps) ∧ R.three a = some (m, parcels) ∧ R.more a = (tr, fun j => if Honest j then 0 else ps j) ∧
      (∀ j, R.rest a j = if a < j then restAt g C' (rsOf S.1 (R.ms a)) a j else []) ∧
      (∀ j, b.sent a j = if Honest j ∧ a < j then
        let y := G.W.kem.enc (e j).ek (at' g (.draw (sigmaOf S.1 (R.ms a)) V₂ (.m (number j) (e j).ek))); some (y.1, y.2, V₂) else none) ∧
      (a = ld → ∃ E ims, b.piece = some (some E) ∧
        Hop.eval (reads g a) (piece (at' g (.dealDraw (rsOf S.1 (R.ms a)) (.seed C'))) x.2 C').run = some E ∧ ∃ y ∈ m.images, b.image = some (V₂, ims, y))
  two : ∀ a y e x parcels tr d, Honest a → nth S.1 (R.ms a) 1 = some (y, .two e, .three x parcels tr, d) →
      R.e₂ = some (fun j => (e j).1) ∧ R.three a = some (x, parcels) ∧ (R.more a).1 = tr
  two' : R.e₂ = none → (∀ a, R.three a = none) ∧ (∀ a j, b.sent a j = none) ∧ b.piece = none ∧ b.image = none
  self : ∀ j, b.sent j j = none
  taken : ∀ j ∈ b.taken, ∀ a, Honest a → (R.three a).isSome
  three : ∀ a y e z x d, Honest a → nth S.1 (R.ms a) 2 = some (y, .three e z, .four x, d) → R.e₃ = some e ∧ (∀ j, Honest j → (R.three j).isSome) ∧
      (a = ld → R.shown ∧ b.si = x ∧ b.listed = some fun j => (e j).images)
  three' : nth S.1 (R.ms ld) 2 = none → ¬ R.shown ∧ b.si = none
  four : ∀ a y e V P x gid, Honest a → nth S.1 (R.ms a) 3 = some (y, .four e, .certification V P x, gid) → R.e₄ = some e ∧ b.img = some P.img ∧ R.sealed a = some (gid, V, P, x.1) ∧
      (a, gid, x.1.2) ∈ b.closed ∧ (∃ c, b.seen = some (c, P.rho, P.sid, g (.inl (.a P.rho)))) ∧
      ∃ h z, Hop.eval (reads g a) (unbox 0 gid (number a) x.1).run = some z ∧ Hop.eval (reads g a) (load P a (keys z)).run = some h ∧
        Shared g C' S R b P.sid a h
  four' : ∀ a, Honest a → nth S.1 (R.ms a) 3 = none → R.sealed a = none ∧ b.shares a = none ∧ ∀ c ∈ b.closed, c.1 ≠ a
  kept : ∀ a, Honest a → (R.sealed a).isSome → ∀ C, R.kept a C = (if a ∉ C.1 ∧ C ∉ cover C' then seedAt b C else 0) ∧
    (a ∉ C.1 → C ∉ cover C' → ∃ y ∈ b.seeds, y.1 = C)
  seeds : ∀ y ∈ b.seeds, y.1 ∉ cover C' ∧ ∃ a, Honest a ∧ (R.sealed a).isSome ∧ a ∉ y.1.1 ∧ R.kept a y.1 = y.2
  sealed : ∀ a gid V P x, R.sealed a = some (gid, V, P, x) → ∃ y e z, nth S.1 (R.ms a) 3 = some (y, .four e, .certification V P (x, z), gid)
  first : (∀ e ∈ R.e₂, ∃ a, Honest a ∧ (nth S.1 (R.ms a) 1).isSome) ∧ (∀ e ∈ R.e₃, ∃ a, Honest a ∧ (nth S.1 (R.ms a) 2).isSome) ∧
    (∀ e ∈ R.e₄, ∃ a, Honest a ∧ (nth S.1 (R.ms a) 3).isSome) ∧ ∀ j, ¬ Honest j → R.sealed j = none
  closed : ∀ c ∈ b.closed, ∃ V P x, R.sealed c.1 = some (c.2.1, V, P, x) ∧ x.2 = c.2.2 ∧ Honest c.1
  img : ∀ y ∈ b.img, ∃ a gid V P x, R.sealed a = some (gid, V, P, x) ∧ P.img = y
  named : if R.named then ∃ gid V P, (∀ j, Honest j → ∃ x, R.sealed j = some (gid, V, P, x)) ∧
      b.group = some ⟨⟨gid, P.rho, g (.inl (.a P.rho)), P.img, fun _ => none⟩, P.sid⟩ ∧ b.log = under S.1.1.log gid
    else b.group = none ∧ b.log = [] ∧ b.links = fun _ => T.empty
  began : Later g r S fun F ms _ => ∀ D, Whole F.1 ms D → D.e₁ = R.e₁
  tossed : (R.two G.W.h).isSome
structure Plain (b : Box' T) : Prop where
  (star : b.star = none) (seen : b.seen = none) (sent : ∀ a j, b.sent a j = none) (taken : b.taken = []) (seeds : b.seeds = [])
  (piece : b.piece = none) (image : b.image = none) (si : b.si = none) (img : b.img = none) (shares : ∀ i, b.shares i = none)
  (closed : b.closed = []) (group : b.group = none) (log : b.log = []) (links : b.links = fun _ => T.empty)
def Signs (S : Kept T) (t : Right T) (n : ℕ) (x : Group G × Held G) : (Group G × Held G) ⊕ Dig × Party G → Prop
  | .inl y => x = y ∧ (∀ l, t.1.links (n, l) = S.1.1.links (n, l)) ∧ Later g r S fun _ _ gid => x.1.gid ≠ gid
  | .inr (gid, i) => t.2.group = some x.1 ∧ x.1.gid = gid ∧ Honest i ∧ x.2.i = i ∧ (∃ R ∈ t.1.run, R.named ∧ Shared g C' S R t.2 x.1.sid i x.2 ∧ ∀ C, C ∉ cover C' → x.2.seed C = R.kept i C) ∧
    ∀ l, t.2.links (i, n, l) = S.1.1.links (n, l)
structure Corr (S : Kept T) (t : Right T) : Prop where
  (lost : ¬ t.2.lost) (won : ¬ t.2.won)
  (vk : t.1.vk = S.1.1.vk) (params : t.1.params = S.1.1.description) (away : t.1.away = S.1.1.away) (log : t.1.log = S.1.1.log)
  (fresh : S.1.2.forged = none) (once : ¬ Twice S.1)
  length : t.1.insts.length = S.1.1.runs.length
  insts : ∀ (m : ℕ) i (a : Option (Repair.Run G)), S.1.1.runs[m]? = some (i, a) → t.1.insts[m]? = some (i, a.map (blank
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
  past : ∀ m ∈ t.2.past, OnRun t.1 m ∨ ∀ a ∈ alive S.1 m, match a with | .one .. | .two .. => False | _ => True
  macs : ∀ c ∈ t.2.macs, Later g r S fun _ _ gid => c.2 ≠ gid
  pads : ∀ c ∈ t.2.pads, Later g r S fun F ms gid => ∀ V P b, Sealed F.1 (ms c.1) gid V P b → c.2 ≠ b.2
  signers : S.1.1.signers.length = t.1.signers.length ∧
    ∀ n x y, S.1.1.signers[n]? = some x → t.1.signers[n]? = some y → Signs g C' r S t n x y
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
end Rime.Estimates.Repair.Still.Keygen.Shell
