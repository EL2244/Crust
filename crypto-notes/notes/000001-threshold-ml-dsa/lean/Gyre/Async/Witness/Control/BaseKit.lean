import Gyre.Async.Witness.Model.Test

namespace Gyre.Async

namespace ControlBase

open Gyre.Async.Wit

def small : Circ Z Z ℕ where
  rows := fun s prev => match prev with
    | [] => match s.hd.kind with
      | .keygen => 5
      | .reshare => 1
      | .sign => 2
    | _ => 0
  npre := fun _ _ => 0
  nattempts := fun s η => if s.hd.kind = .sign ∧ 2 ≤ η.eta then 2 else 0
  maxAttempts := fun _ => 2
  attemptSet := 1
  mode := fun _ _ _ => .opn
  reads := fun s η st => match s.hd.kind, st with
    | .sign, .psi r => if r < 2 ∧ 2 ≤ η.eta then [.w r] else []
    | .sign, .lam r => if r < 2 ∧ 2 ≤ η.eta then [.w r, .psi r] else []
    | .reshare, .pub => if s.fromBlank then [.rho] else []
    | _, _ => []
  forms := fun _ _ m vals st => match st with
    | .w r => [one (.a 1 r 0)]
    | .psi r => [⟨LinearMap.proj (Wire.a 1 r 1) +
        ((valsAt vals (.w r)).headD 0 + (m.getD 0 : ℕ)) • LinearMap.proj (Wire.key 0), 0⟩]
    | .lam r => [one (.a 1 r 0)]
    | _ => []
  prods := fun _ _ _ _ => []
  zero := fun _ _ _ _ _ _ => .key 0
  mu := fun _ _ _ _ _ => .key 0
  nu := fun _ _ _ _ => .key 0
  runs := fun s η _ st => match st with
    | .give => decide (s.d' ≤ η.eta)
    | _ => true
  live := fun _ _ _ _ => true
  voids := fun _ _ _ _ => false
  accepts := fun _ _ _ _ => true
  result := fun _ _ _ vals r => (valsAt vals (.lam r)).head?
  attemptWires := fun _ _ r => [.a 1 r 0, .a 1 r 1]
  secret := fun _ _ _ k => match k with
    | 0 => one (.a 1 0 0)
    | 1 => one (.a 1 0 1)
    | _ => one (.a 1 1 0)
  coef := fun s _ k g => if s.hd.kind = .keygen then .a 1 (2 + k) (g - 1) else .a 1 0 (g - 1)
  bits := fun _ _ _ _ _ => ⟨0, 0⟩
  omega := [⟨LinearMap.proj 2, 0⟩]
  tee := fun rho => [⟨(rho.headD 0) • LinearMap.proj 0 + LinearMap.proj 1, 0⟩]
  key := fun rho pb => (rho.headD 0, pb.headD 0)

def par (bad : List ℕ) : Ctx Z Z ℕ :=
  { ctx with
    cor := fun p => decide (p ∈ bad)
    forms := fun _ _ _ _ _ _ _ => ⟨0, 0⟩
    chkForms := fun _ _ _ _ _ _ _ => ⟨0, 0⟩
    mulForms := fun _ _ _ _ _ _ _ => ⟨0, 0⟩
    circ := small }

def role (s : Sd) : Wire → Role
  | .a _ r g => match s.hd.kind with
    | .sign => .attemptNo r
    | .reshare => .coef 0 (g + 1)
    | .keygen => if 2 ≤ r then .coef (r - 2) (g + 1) else .secret
  | .key _ => .secret
  | .pk .. => .unread

variable (bad : List ℕ)

theorem par_coefFresh : ∀ s η vals, s.hd.kind ≠ .sign → (par bad).circ.runs s η vals .give = true →
    ∀ k < s.chunks', ∀ g ∈ List.range' 1 s.d', (par bad).InRows s [η] 1 ((par bad).coefWire s η k g) ∧
      ∀ k' < s.chunks', ∀ g' ∈ List.range' 1 s.d',
        (par bad).coefWire s η k g = (par bad).coefWire s η k' g' → k = k' ∧ g = g' := by
  intro s η vals hs hg k hk g hg'
  have hd : s.d' ≤ η.eta := by simpa only [par, small, decide_eq_true_eq] using hg
  have hg1 := List.mem_range'_1.1 hg'
  cases hkind : s.hd.kind with
  | sign => exact absurd hkind hs
  | keygen =>
    have hk3 : k < 3 := by simpa only [Sid.chunks', hkind, if_true] using hk
    refine ⟨⟨2 + k, g - 1, η, by simp only [Ctx.coefWire, par, small, hkind, if_true], le_rfl, rfl, ?_, by omega⟩, ?_⟩
    · simp only [par, small, Nat.sub_self, List.take_zero, hkind]
      omega
    · intro k' _ g' hg2 he
      have := List.mem_range'_1.1 hg2
      simp only [Ctx.coefWire, par, small, hkind, if_true, Wire.a.injEq, true_and] at he
      omega
  | reshare =>
    have hk0 : k = 0 := by simpa only [Sid.chunks', hkind, reduceCtorEq, if_false, Nat.lt_one_iff] using hk
    refine ⟨⟨0, g - 1, η, by simp only [Ctx.coefWire, par, small, hkind, reduceCtorEq, if_false], le_rfl, rfl, ?_,
      by omega⟩, ?_⟩
    · simp only [par, small, Nat.sub_self, List.take_zero, hkind]
      omega
    · intro k' hk' g' hg2 he
      have := List.mem_range'_1.1 hg2
      have hk0' : k' = 0 := by simpa only [Sid.chunks', hkind, reduceCtorEq, if_false, Nat.lt_one_iff] using hk'
      simp only [Ctx.coefWire, par, small, hkind, reduceCtorEq, if_false, Wire.a.injEq, true_and] at he
      omega

theorem par_oneUse : ∀ s η V, ∃ ρ, (par bad).OneUse s η V ρ := by
  intro s η V
  refine ⟨role s, fun hk r _ w hw => ?_, fun k hk => absurd hk (Nat.not_lt_zero k), fun hs _ k hk =>
    ⟨fun g hg => ?_, fun hg => ?_, fun _ _ _ _ _ _ => rfl⟩, Role.onPacks_of_unread fun _ _ => rfl⟩
  · simp only [par, small, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> simp only [role, hk]
  · have hg1 := List.mem_range'_1.1 hg
    have e2 : g - 1 + 1 = g := by omega
    cases hkind : s.hd.kind with
    | sign => exact absurd hkind hs
    | keygen =>
      have h4 : 2 ≤ 2 + k := by omega
      have e1 : 2 + k - 2 = k := by omega
      simp only [Ctx.coefWire, par, small, hkind, if_true, role, h4, e1, e2]
    | reshare =>
      have hk0 : k = 0 := by simpa only [Sid.chunks', hkind, reduceCtorEq, if_false, Nat.lt_one_iff] using hk
      simp only [Ctx.coefWire, par, small, hkind, reduceCtorEq, if_false, role, hk0, e2]
  · match k with
    | 0 => exact serves_one (w := .a 1 0 0) (by simp [role, hg])
    | 1 => exact serves_one (w := .a 1 0 1) (by simp [role, hg])
    | k + 2 => exact serves_one (w := .a 1 1 0) (by simp [role, hg])

theorem par_good : (par bad).Good where
  binds := good.binds
  complete := by intro s i prev N roots x _; simp [par, Form.ev]
  forms_dealt := fun _ _ _ _ _ _ _ _ _ _ => rfl
  chkComplete := by intro s η pub k j dg x h; simp [par, small] at h
  mulComplete := by intro s ys pub k j x salts h; simp [par, small] at h
  mulFresh := by
    intro s ys vals vals' u u' hu _
    cases u <;> exact absurd hu.1.1 (Nat.not_lt_zero _)
  attemptIn := by
    intro s η r hr w hw
    have hk : s.hd.kind = .sign ∧ 2 ≤ η.eta := by
      by_contra h
      simp only [par, small, h, if_false] at hr
      omega
    have h2 : r < 2 := by simpa only [par, small, hk, and_self, if_true] using hr
    have hrows : r < (par bad).circ.rows s [] := by simp only [par, small, hk.1]; omega
    simp only [par, small, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨r, 0, η, rfl, le_rfl, rfl, hrows, by omega⟩
    · exact ⟨r, 1, η, rfl, le_rfl, rfl, hrows, by omega⟩
  attemptFresh := by
    intro s η r r' hne w hw hw'
    simp only [par, small, List.mem_cons, List.not_mem_nil, or_false] at hw hw'
    rcases hw with rfl | rfl <;> simp_all
  attemptOnly := by
    intro s η m vals st r x y hst hk hw φ hφ
    have h0 : x (.a 1 r 0) = y (.a 1 r 0) := hw _ (by simp [par, small])
    have h1 : x (.a 1 r 1) = y (.a 1 r 1) := hw _ (by simp [par, small])
    cases st <;> simp only [Step.attemptNo, Option.some.injEq, reduceCtorEq] at hst <;> subst hst <;>
      simp only [par, small, List.mem_singleton] at hφ <;> subst hφ <;>
      simp [one, h0, h1, hk 0]
  coefFresh := Ctx.coefFresh_of_wires (par_coefFresh bad)
  oneUse := par_oneUse bad
  reads_lower := by
    intro s η st r hr
    cases hk : s.hd.kind <;> cases st <;> simp_all [par, small, Ctx.steps, Step.rank, Step.needs]
    all_goals
      obtain ⟨⟨h3, -⟩, rfl | rfl⟩ := hr
      · exact ⟨⟨_, h3, Or.inl rfl⟩, by dsimp only; omega, Or.inr rfl⟩
      · exact ⟨⟨_, h3, Or.inr (Or.inl rfl)⟩, by dsimp only; omega, Or.inr rfl⟩
  psi_reads := by
    intro s η r h hr
    have he : 2 ≤ η.eta := by
      by_contra he
      simp only [par, small, h, he, and_false, if_false] at hr
      omega
    have : r < 2 := by simpa only [par, small, h, he, and_true, if_true] using hr
    refine ⟨?_, ?_, ?_⟩ <;> simp only [par, small, h, this, he, and_self, if_true, List.mem_cons, true_or,
      or_true]
  attempts_max := by intro s η; simp only [par, small]; split <;> omega
  attemptSet_size := by simp [par, small]
  pub_reads := by
    intro s η h
    have hk : s.hd.kind = .reshare := by
      simp only [Sid.fromBlank, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    simp [par, small, hk, h]
  coms_reads := by intro s η; cases hk : s.hd.kind <;> simp [par, small, hk]

theorem par_bitsOk : (par bad).BitsOk := by
  intro s η x vals _ _ _ j _
  simp [binaryOpenings, Ctx.newShare, Ctx.newChunk, par, small, Form.ev]

variable {bad}

theorem fails {F : Faults} {ps : List (St → List Ac)} {t : St → Bool} {Q : St → Prop}
    (h : playK (par bad) F ps State.init (fun σ => noLuckIn (par bad) σ && t σ) = true)
    (hq : ∀ σ, t σ = true → ¬ Q σ) : (par bad).Fails F Q :=
  fails_of_run (par_good bad) (fun s η k => by cases hk : s.hd.kind <;> simp only [par, small, hk]) h hq

abbrev one3 : Ctx Z Z ℕ := par [3]

def positionOf (s : Sd) (a : ℕ) : ℕ := s.hd.lives.idxOf (some a) + 1

def approvals (s : Sd) : List (Task ℕ Z) :=
  [.committee s.committee] ++ (if s.hd.kind = .sign then [] else [.committee s.hd.target]) ++
    [.task s.hd.kind s.hd.tag s.out s.committee s.hd.target]

def joinWith (ys : List (Task ℕ Z)) (s : Sd) (as : List ℕ) : List Ac :=
  as.flatMap fun a => ys.map (.approve a) ++ [.read a 0 (.opn s), .loc a (.join s)]

def joins (s : Sd) (as : List ℕ) : List Ac := joinWith (approvals s) s as

def starts (ps : List ℕ) : List Ac := ps.map fun p => .start p 0

def keysFor (s : Sd) (k : ℕ) : List (List Z) :=
  s.positions.map fun l => [((7 * k + l + 1 : ℕ) : Z), ((k + 3 * l : ℕ) : Z)]

def dealAt (s : Sd) (a j k : ℕ) : Ac := .loc a (.deal (.deal s 1 (keysFor s k) ((s.cyc j).take 1)))

def deals (s : Sd) (as : List ℕ) : List Ac := as.map fun a => dealAt s a (positionOf s a) a

def tests (σ : St) (s : Sd) (a : ℕ) (ds : List ℕ) : List Ac :=
  ((ds.filter (· ≠ a)).filterMap fun d => ((σ.procs[a]?).bind (·.firstHd s 1 (positionOf s d))).map fun H =>
    .loc a (.deal (.good s (positionOf s d) H))) ++ [.loc a (.deal (.state s 1))]

def saidBy (σ : St) (s : Sd) (as : List ℕ) : Stmts ℕ Z :=
  as.filterMap fun a => ((σ.procs[a]?).bind (·.lastSaid s 1)).map fun st => (positionOf s a, st)

def goodSays (σ : St) (s : Sd) (j : ℕ) (as : List ℕ) : ℕ × Stmt ℕ Z :=
  (j, ⟨s, 1, j, (s.life j).getD 0, 1, s.positions.map fun i =>
    ((as.find? fun a => positionOf s a = i).bind fun a => (σ.procs[a]?).bind (·.dealtHd s 1)).map fun H =>
      ⟨H, true, false⟩⟩)

def dealSts (σ : St) (s : Sd) (as js : List ℕ) : Stmts ℕ Z := saidBy σ s as ++ js.map fun j => goodSays σ s j as

def sendAs (s : Sd) (q j a : ℕ) (pay : Pay ℕ Z) : Ac :=
  .inject a q (.frame ⟨s, j, (s.life j).getD 0, positionOf s a, a, pay⟩)

def echoes (s : Sd) (k : Dec) (e : Entry ℕ Z) (as : List ℕ) : List Ac :=
  as.flatMap fun a => [.read a 0 e, .loc a (.echo s k)]

def holds (s : Sd) (k : Dec) (as : List ℕ) : List Ac := as.map fun a => .loc a (.hold s k)

def stated (S : St → Sd) (as : List ℕ) : List (St → List Ac) :=
  [fun σ => deals (S σ) as, fun σ => as.flatMap fun a => tests σ (S σ) a as]

def anyB (σ : St) (p : Fact ℕ Z → Bool) : Bool := σ.procs.any fun x => x.mem.any p

theorem anyB_sound {σ : St} {p : Fact ℕ Z → Bool} (h : anyB σ p = true) : ∃ y, σ.Had y ∧ p y = true := by
  obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
  obtain ⟨y, hy, h⟩ := List.any_eq_true.1 h
  exact ⟨y, ⟨x, hx, hy⟩, h⟩

def allB (σ : St) (p : Fact ℕ Z → Bool) : Bool := σ.procs.all fun x => x.mem.all p

theorem allB_sound {σ : St} {p : Fact ℕ Z → Bool} (h : allB σ p = true) {y : Fact ℕ Z} (hy : σ.Had y) : p y = true := by
  obtain ⟨x, hx, hy⟩ := hy
  exact List.all_eq_true.1 (List.all_eq_true.1 h x hx) y hy

def heldAll (σ : St) : List (Entry ℕ Z) :=
  σ.procs.flatMap fun x => x.mem.filterMap fun y => match y with
    | .held e => some e
    | _ => none

def splitB (σ : St) : Bool := (heldAll σ).any fun e => (heldAll σ).any fun e' => decide (e.dec = e'.dec ∧ e ≠ e')

theorem had_of_heldAll {σ : St} {e : Entry ℕ Z} (h : e ∈ heldAll σ) : σ.Had (.held e) := by
  obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
  obtain ⟨y, hy, h⟩ := List.mem_filterMap.1 h
  split at h
  · cases h
    exact ⟨x, hx, hy⟩
  · cases h

theorem not_oneDecision (σ : St) (h : splitB σ = true) : ¬ σ.OneDecision := fun hO => by
  obtain ⟨e, he, h⟩ := List.any_eq_true.1 h
  obtain ⟨e', he', h⟩ := List.any_eq_true.1 h
  obtain ⟨h1, h2⟩ := of_decide_eq_true h
  exact h2 (hO e e' (had_of_heldAll he) (had_of_heldAll he') h1)

end ControlBase

end Gyre.Async
