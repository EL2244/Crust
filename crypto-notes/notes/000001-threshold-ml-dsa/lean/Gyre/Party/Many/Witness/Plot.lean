import Gyre.Party.Many.Witness.Carried
/-! # A run that makes a key, moves it and signs under the new name: what it needs of its world, and where it ends -/
noncomputable section
namespace Gyre.Party.Many.Witness
open Common Classical Polynomial
open Gyre.Engine (Setup)
variable (w : Cast) (wide : Bool) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop)
  (assemble : Bytes → Bytes → Vec 5 Fq → Vec 6 (ZMod 16) → Option Bytes)
namespace Cast

/-- Member `j` of the second record, its link seed, and the share that it takes as a newcomer. -/
def you (j : ℕ) : Identity := identity w.κ w.ids (w.a₂ j) []
def link₂ (j : ℕ) : Bytes := w.link (w.slot₂ j)
def taken (old new : Sharing) (Q : Fin 1280 → Fq[X]) (j : ℕ) : Share :=
  ⟨new, (w.c₂ old).name w.O, j, wide, fun t => (Q t).eval (j : Fq), w.link₂ j⟩
/-- A batch of one attempt in the second record, under the new name. -/
def x₃ (old new : Sharing) : Task := (Job.sign new.name 1 1).task (w.c₂ old) wide (some new)
/-- The run of an honest coordinator with the members of the second record, for at most `n` rounds. -/
abbrev run₂ (n : ℕ) (c : Lead) (xs : ℕ → Member) := drive w.O H E Ends w.dec assemble w.you n c xs
/-- Member `j` approves the context and message `ap j`. The processes of the batch stand in a row from the number `base` on. -/
def approvals (base : ℕ) (ap : ℕ → Bytes × Bytes) : List (Move w.p) := w.here₂.map fun j => .approve (base + w.here₂.idxOf j) (ap j).1 (ap j).2
/-- The deliveries of an honest coordinator's run of at most `n` rounds, as moves: in each round, its message to each member of `here` that the round moves on. -/
def sends (me : ℕ → Identity) (here : List ℕ) (base : ℕ) : ℕ → Lead → (ℕ → Member) → List (Move w.p)
  | 0, _, _ => []
  | n + 1, c, xs => (here.filterMap fun i => if (round w.O H E Ends w.dec assemble me c xs).2.2 i = xs i then none else
      (c.outgoing.find? (·.1 = i)).map fun a => .deliver (base + here.idxOf i) a.2) ++
    match round w.O H E Ends w.dec assemble me c xs with
    | (.next, c', xs') => sends me here base n c' xs'
    | _ => []
/-- The moves `l` are those of two honest runs. The members of the first record sign link keys, join a key generation and get the coordinator's messages, in a run that
stores the shares of `old`. The members of the second record sign link keys. The holders join a resharing and get its messages, and each newcomer gets its parcel, which names `new`. -/
def Opening (old new : Sharing) (P : Fin 1280 → Fq[X]) (l : List (Move w.p)) : Prop := ∃ c xs n c' xs', ∃ u : ℕ → Bytes,
  start w.O (w.x₁ wide) w.me (fun i => w.link (w.slot₁ i)) fresh (fun _ => none) w.here₁ = some (c, xs) ∧
  (∀ i ∈ w.here₁, ((w.run H E Ends n c xs).2.2 i).stored.map (·.1) = some (w.share wide old P i)) ∧
  start w.O (w.x₂ wide old) w.me (fun i => w.link (w.slot₁ i)) fresh (fun i => some (w.share wide old P i)) w.here₁ = some (c', xs') ∧
  (∀ j ∈ w.here₂, (j, u j) ∈ (w.run H E Ends 4 c' xs').2.1.parcels ∧ made w.O ((u j).take 64) (cut (u j) 64 64) old.rho old.t = new) ∧
  l = w.here₁.map (fun i => .link (w.a₁ i) w.c₁ none) ++ w.here₁.map (fun i => .join (w.a₁ i) w.c₁ (.keygen 0)) ++
    w.sends H E Ends (fun _ _ _ _ => none) w.me w.here₁ 0 n c xs ++ w.here₂.map (fun i => .link (w.a₂ i) (w.c₂ old) (some w.c₁)) ++
    w.here₁.map (fun i => .join (w.a₁ i) w.c₁ (.reshare old.name (w.c₂ old) 0)) ++ w.sends H E Ends (fun _ _ _ _ => none) w.me w.here₁ w.here₁.length 4 c' xs' ++
    w.here₂.map fun j => .receive (w.a₂ j) w.c₁ old (w.c₂ old) (u j) 0
/-- The facts on the specification that the run in the game rests on. The first record makes the key `k` as the sharing `old` and hands it on as
`new`. A batch of the second record extracts a tape on which one attempt gives the signature `σ` on `M`, from whose parts `assemble` forms the bytes `b`. -/
structure Plot (k : Circuit.KeyDraw) (old new : Sharing) (P Q : Fin 1280 → Fq[X]) (M : Bytes) (σ : Sig) (b : Bytes) : Prop where
  first : w.Seated w.c₁ w.here₁ w.a₁
  second : w.Seated (w.c₂ old) w.here₂ w.a₂
  parents : w.c₁.parent = zeros 64 ∧ (w.c₂ old).parent = w.c₁.name w.O
  apart : w.c₁.purpose w.O ≠ (w.c₂ old).purpose w.O ∧ w.c₁.name w.O ≠ (w.c₂ old).name w.O ∧ new.name ≠ old.name
  outside : ∃ j ∈ w.here₂, (identity w.κ w.ids (w.a₂ j) []).vk ∉ w.c₁.keys
  room : w.here₁.length + w.here₂.length ≤ w.K ∧ 2 * w.here₁.length + w.here₂.length ≤ w.p.procs ∧ w.here₁.length ≤ 128 ∧
    w.here₂.length ≤ (w.c₂ old).T + (w.c₂ old).f
  one : ∀ u B, u.length < 2 ^ 62 → batchOf w.O (w.x₁ wide) u = some B → B.sid = w.sid
  key : old.rho = k.2.2 ∧ old.t = image (E k.2.2) k.key ∧ Ends old.rho ∧ ∀ t, (P t).natDegree ≤ w.c₁.f ∧ (P t).eval 0 = modq k.key.1 t ∧
    (Q t).natDegree ≤ (w.c₂ old).f ∧ (Q t).eval 0 = modq k.key.1 t
  makes : ∃ c xs, ∃ n ≤ 27, start w.O (w.x₁ wide) w.me (fun i => w.link (w.slot₁ i)) fresh (fun _ => none) w.here₁ = some (c, xs) ∧
    ∀ i ∈ w.here₁, ((w.run H E Ends n c xs).2.2 i).stored.map (·.1) = some (w.share wide old P i)
  moves : ∃ c xs, start w.O (w.x₂ wide old) w.me (fun i => w.link (w.slot₁ i)) fresh (fun i => some (w.share wide old P i)) w.here₁ = some (c, xs) ∧
    (w.run H E Ends 4 c xs).1 = .gifts ∧ ∀ j ∈ w.here₂, ∃ u, (j, u) ∈ (w.run H E Ends 4 c xs).2.1.parcels ∧
      128 ≤ u.length ∧ u.length < 2 ^ 62 ∧ made w.O (u.take 64) (cut u 64 64) old.rho old.t = new ∧
      ∃ y, receive w.O w.dec (identity w.κ w.ids (w.a₂ j) (List.ofFn (0 : Seed))) (w.x₂ wide old) j (w.link (w.slot₂ j)) none u = .ok y ∧
        y.1.s1 = fun t => (Q t).eval (j : Fq)
  sound : Sound w.O
  keeps : Keeps w.dec
  lucky : ∀ V : Bytes, V.length = 64 → w.O.challenge V ≠ 0
  committed : Committed w.O (w.x₃ wide old new) w.you w.link₂ fresh w.here₂
  headed : ∀ B : Batch, B.listed = w.here₂ → Headed w.O (w.x₃ wide old new) w.you w.link₂ fresh B
  tape : let x := w.x₃ wide old new; ∃ τ r w1, (∀ u B, u.length < 2 ^ 62 → batchOf w.O x u = some B → B.listed = w.here₂ →
      ∀ i : Fin x.suite.len, clear w.O x w.link₂ fresh B (2944 + i) = τ i) ∧
    (x.suite.prepare (E new.rho) τ).run.2 = some r ∧ signed H E x.suite new k.material.s1 M r = some (σ, w1) ∧
    assemble (PK.of (new.rho, E new.rho) new.t).encode σ.ct σ.z w1 = some b
  premises : ∀ 𝒜 : Adversary w.p, Bounded 𝒜 (2 ^ 128) (2 ^ 40) (2 ^ 100) (2 ^ 100) →
    ∃ enc₀, Premises wide w.p w.κ w.K w.dec enc₀ 𝒜 (2 ^ 128) (2 ^ 40) (2 ^ 100) (2 ^ 100) 6
end Cast

/-- The moves `l` begin with those of `Opening`, after which the key has been made and moved as `Carried` says. The honest members of the second record then join a batch under
the new name with the shares that they took, and get the messages of an honest coordinator up to the lock. Member `j` approves `ap j`. The last moves are the coordinator's messages
in a run that asks for a signature on `M` and ends with the bytes `b`, which `assemble` forms from the parts of `σ`. The verifier accepts `σ`, and the game counts one attempt. -/
structure Signed (l : List (Move w.p)) (s : w.St) (k : Circuit.KeyDraw) (old new : Sharing) (P Q : Fin 1280 → Fq[X]) (ap : ℕ → Bytes × Bytes)
    (M : Bytes) (σ : Sig) (b : Bytes) : Prop where
  moved : ∃ l₀ s₀, l₀ <+: l ∧ Reach w wide H E Ends l₀ s₀ ∧ Carried w wide H E Ends l₀ s₀ k old new P Q ∧ s.disk = s₀.disk ∧ s₀.procs <+: s.procs
  held : ∀ j ∈ w.here₂, (s.held (w.slot₂ j)).map (·.held) = some (w.taken wide old new Q j)
  run : ∃ c xs n n' t w1, start w.O (w.x₃ wide old new) w.you w.link₂ Cast.fresh (fun j => some (w.taken wide old new Q j)) w.here₂ = some (c, xs) ∧
    let r := w.run₂ H E Ends assemble n c xs; let y := r.2.1.sign w.O M [] []
    let e := w.run₂ H E Ends assemble n' y.2 fun j => (r.2.2 j).approve w.O (ap j).1 (ap j).2
    r.1 = .ready ∧ y.1 = true ∧ e.1 = .signature b t ∧ assemble (PK.of (new.rho, E new.rho) new.t).encode σ.ct σ.z w1 = some b ∧
      (∀ j ∈ w.here₂, ⟨w.a₂ j, w.slot₂ j, w.c₂ old, .sign new.name 1 1, e.2.2 j⟩ ∈ s.procs) ∧ ∃ l₀, w.Opening wide H E Ends old new P l₀ ∧
      l = l₀ ++ w.here₂.map (fun i => .join (w.a₂ i) (w.c₂ old) (.sign new.name 1 1)) ++ w.sends H E Ends assemble w.you w.here₂ (2 * w.here₁.length) n c xs ++
        w.approvals (2 * w.here₁.length) ap ++
        w.sends H E Ends assemble w.you w.here₂ (2 * w.here₁.length) n' y.2 fun j => (r.2.2 j).approve w.O (ap j).1 (ap j).2
  approved : ∀ x, x ∈ s.approved ↔ ∃ j ∈ w.here₂, x = (w.a₂ j, (w.c₂ old).name w.O, (new.rho, new.t), formatted (ap j).1 (ap j).2)
  accepted : Env.closed.law (accepts (fun x => pure (H x)) 55 (.of (new.rho, E new.rho) new.t) M σ) = .pure True
  clean : s.gone = [] ∧ s.leaving = []
  born : (s.born (machine w.O H E Ends w.dec).log).length ≤ 1
  tried : ((s.opened (machine w.O H E Ends w.dec).log).map (·.2.2.2)).sum = 1
/-- The approvals have the digest of `M`, which is all that a member keeps of an approval. -/
def Cast.Pass (ap : ℕ → Bytes × Bytes) (M : Bytes) : Prop :=
  ∀ j, (ap j).1.length ≤ 255 ∧ (ap j).2.length < 2 ^ 31 ∧ w.O.digest 20 (formatted (ap j).1 (ap j).2) = w.O.digest 20 M
/-- The honest members of the second record that approved `M` itself. -/
def Cast.votes (ap : ℕ → Bytes × Bytes) (M : Bytes) : ℕ := w.here₂.countP fun j => formatted (ap j).1 (ap j).2 = M
/-- All clauses of a win but the one on the excuse. -/
def Lax (NG N : ℕ) (y : Bytes × Bytes × Sig) (s : w.St) (h : Entry w.p Share) : Prop :=
  s.disk.find? (·.held.sharing.name = y.1) = some h ∧ Env.closed.law (accepts (fun x => pure (H x)) 55
    (.of (h.held.sharing.rho, E h.held.sharing.rho) h.held.sharing.t) y.2.1 y.2.2) = .pure True ∧
  h.fit ∧ ¬ s.Broken logOf h.root ∧ (s.born logOf).length ≤ NG ∧ ((s.opened logOf).map (·.2.2.2)).sum ≤ N
/-- The game with no excuse: `Gyre.Party.Many.game` without that clause. -/
def laxGame (p : Setup) (κ : Fixed) (K : ℕ) (machine : Table → Machine) (wide : Bool) (H : Bytes → Out) (E : Rho → Mat) (NG N : ℕ)
    (𝒜 : Adversary p) : ℝ := Env.closed.Pr do
  let g ← sample (unif Table); let ids ← sample (unif (Fin p.N → Seed)); let links ← sample (unif (Fin K → Seed))
  let M := machine g
  let ((name, m, σ), s) ← (𝒜 (keys κ ids)).serve (answer κ K ids g M links wide) ⟨[], [], [], [], [], []⟩
  let some h := s.disk.find? fun x => (M.sharing x.held).name = name | pure False
  let k := M.sharing h.held
  pure ((← accepts (fun x => pure (H x)) 55 (.of (k.rho, E k.rho) k.t) m σ) ∧
    h.fit ∧ ¬ s.Broken M.log h.root ∧ (s.born M.log).length ≤ NG ∧ ((s.opened M.log).map (·.2.2.2)).sum ≤ N)
end Gyre.Party.Many.Witness
