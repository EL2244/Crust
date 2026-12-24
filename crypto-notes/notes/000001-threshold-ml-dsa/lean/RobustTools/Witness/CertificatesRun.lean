import RobustTools.Proof.Certificates
import RobustTools.Proof.CertificatesClash
/-! # Runs of the game on signed claims, for witnesses

The signature scheme here accepts each signature. Under the logged service it acts as an ideal scheme: a test passes only on a text
that the holder has signed, or under a key that has been shown. -/
noncomputable section
namespace RobustTools.Witness.Signed
open Finset Function Classical Common Judging Polynomial Proof.Signed
open Adaptive.Records (Scheme)

/-- A scheme with one key and one signature, which each test accepts. -/
abbrev blank : Scheme := { PK := Unit, SK := Unit, Sig := Unit, keygen := .pure ((), ()), sign := fun _ _ => .pure (some ()), checks := fun _ _ _ => True }
abbrev Nothing : Empty → Type := fun _ => Unit
variable {N f : ℕ} {J : Judging N f} {logs : Prop} {α : Type} {φ : J.Item → J.Dg}
/-- A fixed function in place of the hash. -/
abbrev plainly (φ : J.Item → J.Dg) : J.Item → Prog Empty Nothing J.Dg := fun x => pure (φ x)
abbrev Host (J : Judging N f) := (x : Empty ⊕ J.Act blank) → J.State → Code blank N Nothing (Two Nothing (fun _ => J.Answer blank) x × J.State)
abbrev service' (N : ℕ) (logs : Prop) := host blank N logs Env.closed

/-- An adversary that makes these acts, ignores the answers and gives the certificate `c`. -/
def asks (xs : List (J.Act blank)) (c : J.Cert blank) : J.Adversary blank Nothing := xs.foldr (fun x k => .ask (.inr x) fun _ => k) (.ret c)
/-- The act leads from one state and book to another. -/
def Leads (logs : Prop) (h : Host J) (x : J.Act blank) (s : J.State) (b : blank.Book N) (s' : J.State) (b' : blank.Book N) : Prop :=
  ∃ a, lawWith (service' N logs) (h (.inr x) s) (b, ()) = .pure ((a, s'), b', ())
/-- The acts lead from one state and book to another. -/
inductive Runs (logs : Prop) (h : Host J) : List (J.Act blank) → J.State → blank.Book N → J.State → blank.Book N → Prop
  | nil {s b} : Runs logs h [] s b s b
  | cons {x xs s b s' b' s'' b''} : Leads logs h x s b s' b' → Runs logs h xs s' b' s'' b'' → Runs logs h (x :: xs) s b s'' b''

theorem Runs.law {h : Host J} {xs s b s' b'} (r : Runs logs h xs s b s' b') (c : J.Cert blank) :
    lawWith (service' N logs) ((asks xs c).serve h s) (b, ()) = .pure ((c, s'), b', ()) := by
  induction r with
  | nil => rfl
  | cons a _ ih => exact (lawWith_seq ..).trans (by rw [a.choose_spec, PMF.pure_bind]; exact ih)

/-- The first book. -/
abbrev book (N : ℕ) : blank.Book N := ⟨fun _ => ((), ()), [], ∅⟩
abbrev state (J : Judging N f) : J.State := ⟨fun _ => none, [], [], fun _ => False⟩
theorem law_start (p : Code blank N Nothing α) {a : α} {u} (h : lawWith (service' N logs) p (book N, ()) = .pure (a, u)) :
    (blank.beside N logs Env.closed).law p = .pure a := ext_mean fun φ => by
  rw [Env.mean_law, mean_pure]
  refine (mean_congr _ fun u hu => ?_).trans (mean_const ..)
  obtain ⟨b, hb, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
  obtain ⟨e, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
  obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
  exact (congrArg (mean · _) h).trans (mean_pure ..)

theorem passes {b : blank.Book N} {l x} (h : l ∈ b.shown ∨ (l, J.code x) ∈ b.signed) : Passes logs b l x () :=
  ⟨trivial, fun k => h.elim k.2.2.1 k.2.2.2⟩
/-- The book after a signature. -/
abbrev signed (b : blank.Book N) (l : Fin N) (x : J.Said) : blank.Book N := { b with signed := (l, J.code x) :: b.signed }
theorem law_signs (l x) (b : blank.Book N) {β : Type} (φ : Option Unit → β) :
    lawWith (service' N logs) (φ <$> signs (J := J) l x) (b, ()) = .pure (φ (some ()), signed b l x, ()) := by
  have : lawWith (service' N logs) (signs (J := J) l x) (b, ()) = .pure (some (), signed b l x, ()) :=
    (lawWith_call (h := service' N logs) (.inr (.sign l (J.code x))) (b, ())).trans <| ext_mean fun ψ =>
      (mean_map ..).trans ((mean_lawWith_map ..).trans ((mean_lawWith_sample ..).trans ((mean_pure ..).trans (mean_pure ..).symm)))
  rw [lawWith_map, this, PMF.pure_map]

variable {st : J.Kid → Option J.World} {seen : List (J.Kid × J.Item × J.Dg)} {vo : List (J.Kid × J.Summary)} {fa : J.Kid → Prop}
  {s : J.State} {b : blank.Book N}
  {k : Fin N → Unit × Unit} {sg : List (Fin N × Bytes)} {sh : Set (Fin N)} {ω : J.World}
theorem secret {j} (h : j ∈ J.corrupt) : Leads logs (parties (plainly φ)) (.secret j) s ⟨k, sg, sh⟩ s ⟨k, sg, insert j sh⟩ := ⟨.secret (), by
  simp only [parties, if_pos h, lawWith_map]
  rw [show lawWith (service' N logs) (service (.show j)) (⟨k, sg, sh⟩, ()) = .pure ((), ⟨k, sg, insert j sh⟩, ()) from
    (lawWith_call (h := service' N logs) (.inr (.show j)) (⟨k, sg, sh⟩, ())).trans (PMF.pure_map _ _), PMF.pure_map]⟩
theorem store {κ st'} (h : st κ = none) (e : update st κ (some ω) = st') :
    Leads logs (parties (plainly φ)) (.store κ ω) ⟨st, seen, vo, fa⟩ b ⟨st', seen, vo, fa⟩ b :=
  ⟨.done, by simp only [parties, if_pos h, e]; rfl⟩
theorem law_digest (x : J.Item) {β : Type} (p : J.Dg → Code blank N Nothing β) : Judging.digest (plainly φ) x >>= p = p (φ x) := rfl
theorem vouch {κ x} (h : J.prover x ∉ J.corrupt) (hω : st κ = some ω) (z : ω.value x (φ (.inl x)) (J.prover x) = 0) :
    Leads logs (parties (plainly φ)) (.vouch κ x) ⟨st, seen, vo, fa⟩ ⟨k, sg, sh⟩ ⟨st, (κ, .inl x, φ (.inl x)) :: seen, (κ, x) :: vo, fa⟩
      ⟨k, (J.prover x, J.code (.summary κ (J.prover x) (φ (.inl x)))) :: sg, sh⟩ :=
  ⟨_, by simp only [parties, law_digest]; rw [if_pos ⟨h, ω, hω, z⟩, law_signs]⟩
theorem value {κ l x} (h : l ∉ J.corrupt) (hω : st κ = some ω)
    (p : Passes (Γ := blank) logs ⟨k, sg, sh⟩ (J.prover x) (.summary κ (J.prover x) (φ (.inl x)) : J.Said) ()) :
    Leads logs (parties (plainly φ)) (.value κ l x ()) ⟨st, seen, vo, fa⟩ ⟨k, sg, sh⟩ 
      ⟨st, (κ, .inl x, φ (.inl x)) :: seen, vo, fun κ' => fa κ' ∨ (κ' = κ ∧ J.prover x ∉ J.corrupt ∧ (κ, x) ∉ vo)⟩
      ⟨k, (l, J.code (.value κ l (φ (.inl x)) (ω.value x (φ (.inl x)) l))) :: sg, sh⟩ :=
  ⟨_, by simp only [parties, hω, Option.elim, law_digest]; rw [lawWith_seq, law_checks, PMF.pure_bind, if_pos ⟨h, p⟩, law_signs]⟩
theorem claim {κ m d} (h : m ∈ J.members d \ J.corrupt) (hω : st κ = some ω) :
    Leads logs (parties (plainly φ)) (.claim κ m d) ⟨st, seen, vo, fa⟩ ⟨k, sg, sh⟩ ⟨st, (κ, .inr d, φ (.inr d)) :: seen, vo, fa⟩
      ⟨k, (m, J.code (.claim κ m (φ (.inr d)) (J.read d (ω.key d m)))) :: sg, sh⟩ :=
  ⟨_, by simp only [parties, hω, Option.elim, law_digest]; rw [if_pos h, law_signs]⟩

/-- The parties with another test `guard` before a point of a key leaves. It reads the two claims and the tests of their signatures. -/
def guarded (φ : J.Item → J.Dg) (guard : J.Parts → J.Claimed blank → J.Claimed blank → Prop → Prop → Prop) : Host J
  | .inr (.point κ l d a b), s => (s.store κ).elim (pure (.refused, s)) fun ω => do
    let g ← Judging.digest (plainly φ) (.inr d)
    let ok ← checks a.m (.claim κ a.m g a.v) a.σ
    let ok' ← checks b.m (.claim κ b.m g b.v) b.σ
    if l ∉ J.corrupt ∧ guard d a b ok ok' then
      (fun σ' => (.point (ω.point d l) σ', { s with
        seen := (κ, .inr d, g) :: s.seen, fallen := fun κ' => s.fallen κ' ∨ (κ' = κ ∧ Disjoint (J.members d) J.corrupt) })) <$>
        signs l (.point κ l g (ω.point d l))
    else pure (.refused, s)
  | x, s => parties (plainly φ) x s
/-- The test of the protocol. -/
def strict (d : J.Parts) (a b : J.Claimed blank) (ok ok' : Prop) : Prop :=
  a.m ∈ J.members d ∧ b.m ∈ J.members d ∧ a.m ≠ b.m ∧ a.v ≠ b.v ∧ ok ∧ ok'
/-- With the test of the protocol these are the parties of the game. -/
theorem guarded_strict : guarded φ strict = parties (plainly φ) := by
  funext x s
  rcases x with y | _ | _ | _ | _ | _ | _ | ⟨κ, l, d, a, b⟩ | _ <;> try rfl
  simp only [guarded, parties, strict, law_digest]
  cases s.store κ with
  | none => rfl
  | some ω => exact congrArg (bind _) (_root_.funext fun _ => congrArg (bind _) (_root_.funext fun _ => @if_congr _ _ _ (_) (_) _ _ _ _ Iff.rfl rfl rfl))
theorem point {guard κ l d} {a a' : J.Claimed blank} (h : l ∉ J.corrupt) (hω : st κ = some ω)
    (p : guard d a a' (Passes (Γ := blank) logs ⟨k, sg, sh⟩ a.m (.claim κ a.m (φ (.inr d)) a.v : J.Said) ())
      (Passes (Γ := blank) logs ⟨k, sg, sh⟩ a'.m (.claim κ a'.m (φ (.inr d)) a'.v : J.Said) ())) :
    Leads logs (guarded φ guard) (.point κ l d a a') ⟨st, seen, vo, fa⟩ ⟨k, sg, sh⟩
      ⟨st, (κ, .inr d, φ (.inr d)) :: seen, vo, fun κ' => fa κ' ∨ (κ' = κ ∧ Disjoint (J.members d) J.corrupt)⟩
      ⟨k, (l, J.code (.point κ l (φ (.inr d)) (ω.point d l))) :: sg, sh⟩ :=
  ⟨_, by
    simp only [guarded, hω, Option.elim, law_digest]
    rw [lawWith_seq, law_checks, PMF.pure_bind, lawWith_seq, law_checks, PMF.pure_bind, if_pos ⟨h, p⟩, law_signs]⟩

/-- The judge of a certificate on an account, with `n` signed values in place of `2f + 1`. -/
def judgeAt (φ : J.Item → J.Dg) (n : ℕ) : J.Cert blank → Code blank N Nothing (Option (Fin N) × List (J.Kid × J.Item × J.Dg))
  | .account κ j sm σ v σs c T g named => do
    let own ← checks j (.summary κ j sm) σ
    let ok ← each N fun l => checks l (.value κ l sm (v l)) (σs l)
    pure (if n ≤ #T ∧ g.natDegree ≤ f ∧ (∀ l ∈ T, (ok l ∨ (l = j ∧ own ∧ v j c = 0)) ∧ g.eval ((J.pts c).x l) = v l c) ∧
      ((named = j ∧ own ∧ g.eval ((J.pts c).x j) ≠ 0) ∨ (ok named ∧ g.eval ((J.pts c).x named) ≠ v named c)) then some named else none, [])
  | x => judge (plainly φ) x
theorem judgeAt_eq : judgeAt φ (2 * f + 1) = judge (plainly φ) := by funext x; cases x <;> rfl
/-- The game with other parties and another judge. -/
def playWith (φ : J.Item → J.Dg) (h : Host J) (n : ℕ) (B : J.Adversary blank Nothing) :
    Code blank N Nothing (Option (Fin N × J.Kid) × J.State × List (J.Kid × J.Item × J.Dg)) := do
  let (x, s) ← B.serve h ⟨fun _ => none, [], [], fun _ => False⟩
  let y ← judgeAt φ n x
  pure (y.1.map (·, x.kid), s, y.2 ++ s.seen)
/-- With the parties and the judge of the protocol this is the game. -/
theorem playWith_eq (B : J.Adversary blank Nothing) : playWith φ (guarded φ strict) (2 * f + 1) B = play (plainly φ) B := by
  rw [playWith, guarded_strict, judgeAt_eq]; rfl

theorem law_play {h : Host J} {n xs s b} (r : Runs logs h xs (state J) (book N) s b) {c o}
    (e : lawWith (service' N logs) (judgeAt φ n c) (b, ()) = .pure (o, b, ())) :
    (blank.beside N logs Env.closed).law (playWith φ h n (asks xs c)) = .pure (o.1.map (·, c.kid), s, o.2 ++ s.seen) :=
  law_start _ (u := (b, ())) <| (lawWith_seq ..).trans <| by
    rw [show lawWith _ ((asks xs c).serve h ⟨fun _ => none, [], [], fun _ => False⟩) _ = _ from r.law c, PMF.pure_bind, lawWith_seq, e, PMF.pure_bind]
    rfl
/-- The party that a run names. -/
abbrev named (y : Option (Fin N × J.Kid) × J.State × List (J.Kid × J.Item × J.Dg)) : Option (Fin N) := y.1.map (·.1)
/-- Under a fixed function each hashed item stands beside its value. -/
theorem hashed (B : J.Adversary blank Nothing) : ∀ y ∈ ((blank.beside N logs Env.closed).law (play (plainly φ) B)).support,
    ∀ z ∈ y.2.2, φ z.2.1 = z.2.2 := fun y hy => by
  obtain ⟨u, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  exact holds_play (Rel := fun x g _ => φ x = g) (fun _ _ _ _ h _ _ => h) (fun h => by rw [mem_lawWith_pure.1 h]) B u r hr
theorem judge_pure (n : ℕ) (c : J.Cert blank) (u : blank.Book N × Env.closed.σ) :
    ∃ o, lawWith (service' N logs) (judgeAt φ n c) u = .pure (o, u) := by
  cases c <;> simp only [judgeAt, judge, law_digest] <;>
    rw [lawWith_seq, law_checks, PMF.pure_bind, lawWith_seq, lawWith_each fun l => law_checks logs l _ _ _, PMF.pure_bind] <;>
    exact ⟨_, rfl⟩
theorem names_account {n κ j sm v c T g} (hT : n ≤ #T) (hg : g.natDegree ≤ f)
    (fit : ∀ l ∈ T, Passes logs b l (.value κ l sm (v l) : J.Said) () ∧ g.eval ((J.pts c).x l) = v l c)
    (own : Passes logs b j (.summary κ j sm : J.Said) ()) (ne : g.eval ((J.pts c).x j) ≠ 0) :
    lawWith (service' N logs) (judgeAt φ n (.account κ j sm () v (fun _ => ()) c T g j)) (b, ()) = .pure ((some j, []), b, ()) := by
  rw [judgeAt, lawWith_seq, law_checks, PMF.pure_bind, lawWith_seq, lawWith_each fun l => law_checks logs l _ _ _, PMF.pure_bind,
    if_pos ⟨hT, hg, fun l hl => ⟨.inl (fit l hl).1, (fit l hl).2⟩, .inl ⟨rfl, own, ne⟩⟩]
  rfl
theorem names_key {n κ d m v y T g} (hT : 2 * f + 1 ≤ #T) (hg : g.natDegree ≤ f)
    (fit : ∀ l ∈ T, Passes logs b l (.point κ l (φ (.inr d)) (y l) : J.Said) () ∧ g.eval ((J.pts _).x l) = y l)
    (own : Passes logs b m (.claim κ m (φ (.inr d)) v : J.Said) ()) (ne : J.read d (g.eval J.slot) ≠ v) :
    lawWith (service' N logs) (judgeAt φ n (.key κ d ⟨m, v, ()⟩ y (fun _ => ()) T g m)) (b, ()) =
      .pure ((some m, [(κ, .inr d, φ (.inr d))]), b, ()) := by
  simp only [judgeAt, judge, law_digest]
  rw [lawWith_seq, law_checks, PMF.pure_bind, lawWith_seq, lawWith_each fun l => law_checks logs l _ _ _, PMF.pure_bind,
    if_pos ⟨hT, hg, fit, .inl ⟨trivial, own, ne⟩⟩]
  rfl

end RobustTools.Witness.Signed
