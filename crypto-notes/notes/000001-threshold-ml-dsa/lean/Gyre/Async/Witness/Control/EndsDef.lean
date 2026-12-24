import Gyre.Async.Witness.Model.Run
import Gyre.Async.Witness.Model.Test

namespace Gyre.Async

namespace Wit

def invTable14 : List ℕ := [0, 1, 51, 34, 76, 81, 17, 29, 38, 45, 91, 46, 59, 70, 65]

theorem inv14_spec : ∀ k : ℕ, k < 15 → 1 ≤ k → (k : ZMod 101) * ((invTable14.getD k 0 : ℕ) : ZMod 101) = 1 := by
  decide +kernel

def nodes14 : Nodes (ZMod 101) where
  N := 14
  inv := fun k => (invTable14.getD k 0 : ℕ)
  inv_spec := fun k h1 h2 => inv14_spec k (Nat.lt_succ_of_le h2) h1

structure Plan where
  live : ℕ → Bool
  voids : ℕ → Bool
  accepts : ℕ → Bool

def plan0 : Plan := ⟨fun _ => true, fun _ => false, fun r => decide (r ≠ 2)⟩

def circE (stop : Bool) (p : Plan) : Circ Z Z ℕ where
  rows := fun s prev => match prev with
    | [] => match s.hd.kind with
      | .keygen => 3
      | .reshare => s.d'
      | .sign => 4
    | _ => 0
  npre := fun _ _ => 0
  nattempts := fun s η => if s.hd.kind = .sign ∧ 2 ≤ η.eta then 4 else 0
  maxAttempts := fun _ => 4
  attemptSet := 2
  mode := fun _ _ _ => .opn
  reads := fun s η st => match s.hd.kind, st with
    | .sign, .psi r => if r < 4 ∧ 2 ≤ η.eta then [.w r] else []
    | .sign, .lam r => if r < 4 ∧ 2 ≤ η.eta then [.w r, .psi r] else []
    | .reshare, .pub => if s.fromBlank then [.rho] else []
    | _, _ => []
  forms := fun _ _ m vals st => match st with
    | .w r => [one (.a 1 r 0)]
    | .psi r => [⟨LinearMap.proj (Wire.a 1 r 1) +
        ((valsAt vals (.w r)).headD 0 + (m.getD 0 : ℕ)) • LinearMap.proj (Wire.key 0), 0⟩]
    | .lam r => [one (.a 1 r 0)]
    | _ => []
  prods := fun _ _ _ _ => []
  zero := fun _ _ _ _ _ _ => .a 2 0 0
  mu := fun _ _ _ _ _ => .a 2 0 0
  nu := fun _ _ _ _ => .a 1 0 0
  runs := fun s η _ st => match st with
    | .give => !stop && match s.hd.kind with
      | .keygen => decide (s.d' = 1 ∧ 2 ≤ η.eta)
      | _ => decide (1 ≤ η.eta)
    | _ => true
  live := fun _ _ _ r => p.live r
  voids := fun _ _ _ r => p.voids r
  accepts := fun _ _ _ r => p.accepts r
  result := fun _ _ _ vals r => (valsAt vals (.psi r)).head?
  attemptWires := fun _ _ r => [.a 1 r 0, .a 1 r 1]
  secret := fun _ _ _ k => one (.a 1 k 0)
  coef := fun s _ k g => if s.hd.kind = .keygen then .a 1 k 1 else .a 1 (g - 1) 0
  bits := fun _ _ _ _ _ => ⟨0, 0⟩
  omega := [⟨LinearMap.proj 2, 0⟩]
  tee := fun rho => [⟨(rho.headD 1) • LinearMap.proj 0 + LinearMap.proj 1, 0⟩]
  key := fun rho pb => (rho.headD 0, pb.headD 0)

def ctxE (stop : Bool) (p : Plan) : Ctx Z Z ℕ :=
  { ctx with
    I := nodes14
    cor := fun q => decide (q = 3 ∨ q = 5 ∨ q = 6)
    forms := fun _ _ _ _ _ _ _ => ⟨0, 0⟩
    chkForms := fun _ _ _ _ _ _ _ => ⟨0, 0⟩
    mulForms := fun _ _ _ _ _ _ _ => ⟨0, 0⟩
    circ := circE stop p }

variable {stop : Bool} {p : Plan}

def roleE (s : Sd) : Wire → Role
  | .a _ r g => match s.hd.kind with
    | .sign => .attemptNo r
    | .reshare => .coef 0 (r + 1)
    | .keygen => if g = 1 then .coef r 1 else .secret
  | .key _ => .secret
  | .pk .. => .unread

theorem goodE_coefFresh : ∀ s η vals, s.hd.kind ≠ .sign → (ctxE stop p).circ.runs s η vals .give = true →
    ∀ k < s.chunks', ∀ g ∈ List.range' 1 s.d', (ctxE stop p).InRows s [η] 1 ((ctxE stop p).coefWire s η k g) ∧
      ∀ k' < s.chunks', ∀ g' ∈ List.range' 1 s.d', (ctxE stop p).coefWire s η k g = (ctxE stop p).coefWire s η k' g' →
        k = k' ∧ g = g' := by
  intro s η vals hs hg k hk g hg'
  have hg1 := List.mem_range'_1.1 hg'
  cases hkind : s.hd.kind with
  | sign => exact absurd hkind hs
  | keygen =>
    have hd : s.d' = 1 ∧ 2 ≤ η.eta := by
      simp [ctxE, circE, hkind] at hg
      exact hg.2
    have hk3 : k < 3 := by simpa only [Sid.chunks', hkind, if_true] using hk
    have hg1' : g = 1 := by omega
    subst hg1'
    refine ⟨⟨k, 1, η, by simp [Ctx.coefWire, ctxE, circE, hkind], le_rfl, rfl, ?_, by omega⟩, ?_⟩
    · simp only [ctxE, circE, Nat.sub_self, List.take_zero, hkind]
      omega
    · intro k' _ g' hg2 he
      have := List.mem_range'_1.1 hg2
      simp only [Ctx.coefWire, ctxE, circE, hkind, if_true, Wire.a.injEq, true_and] at he
      omega
  | reshare =>
    have hd : 1 ≤ η.eta := by
      simp [ctxE, circE, hkind] at hg
      exact hg.2
    have hk0 : k = 0 := by simpa only [Sid.chunks', hkind, reduceCtorEq, if_false, Nat.lt_one_iff] using hk
    refine ⟨⟨g - 1, 0, η, by simp [Ctx.coefWire, ctxE, circE, hkind], le_rfl, rfl, ?_, by omega⟩, ?_⟩
    · simp only [ctxE, circE, Nat.sub_self, List.take_zero, hkind]
      omega
    · intro k' hk' g' hg2 he
      have := List.mem_range'_1.1 hg2
      have hk0' : k' = 0 := by simpa only [Sid.chunks', hkind, reduceCtorEq, if_false, Nat.lt_one_iff] using hk'
      simp only [Ctx.coefWire, ctxE, circE, hkind, reduceCtorEq, if_false, Wire.a.injEq, and_true] at he
      omega

theorem goodE_oneUse : ∀ s η V, ∃ role, (ctxE stop p).OneUse s η V role := by
  intro s η V
  refine ⟨roleE s, fun hk r _ w hw => ?_, fun k hk _ => ?_, fun hs hg k hk => ⟨fun g hg' => ?_, fun hgen => ?_,
    fun _ _ _ _ _ _ => rfl⟩, Role.onPacks_of_unread fun _ _ => rfl⟩
  · simp only [ctxE, circE, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> simp only [roleE, hk]
  · simp [ctxE, circE] at hk
  · have hg1 := List.mem_range'_1.1 hg'
    cases hkind : s.hd.kind with
    | sign => exact absurd hkind hs
    | keygen =>
      have hd : s.d' = 1 := by
        have := hg
        simp [ctxE, circE, hkind] at this
        exact this.2.1
      have e : g = 1 := by omega
      subst e
      simp [Ctx.coefWire, ctxE, circE, hkind, roleE]
    | reshare =>
      have hk0 : k = 0 := by simpa only [Sid.chunks', hkind, reduceCtorEq, if_false, Nat.lt_one_iff] using hk
      have e2 : g - 1 + 1 = g := by omega
      simp [Ctx.coefWire, ctxE, circE, hkind, roleE, hk0, e2]
  · exact serves_one (w := .a 1 k 0) (by simp [roleE, hgen])

theorem goodE : (ctxE stop p).Good where
  binds := fun _ _ _ _ h => h
  complete := by intro s i prev N roots x _; simp [ctxE, Form.ev]
  forms_dealt := fun _ _ _ _ _ _ _ _ _ _ => rfl
  chkComplete := by intro s η pub k j dg x h; simp [ctxE, circE] at h
  mulComplete := by intro s ys pub k j x salts h; simp [ctxE, circE] at h
  mulFresh := by
    intro s ys vals vals' u u' hu
    cases u <;> simp [Ctx.UseIn, Ctx.MulOn, ctxE, circE] at hu
  attemptIn := by
    intro s η r hr w hw
    have hk : s.hd.kind = .sign ∧ 2 ≤ η.eta := by
      by_contra h
      simp only [ctxE, circE, h, if_false] at hr
      omega
    have h3 : r < 4 := by simpa only [ctxE, circE, hk, and_self, if_true] using hr
    have hrows : r < (ctxE stop p).circ.rows s [] := by simp only [ctxE, circE, hk.1]; omega
    simp only [ctxE, circE, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨r, 0, η, rfl, le_rfl, rfl, hrows, by omega⟩
    · exact ⟨r, 1, η, rfl, le_rfl, rfl, hrows, by omega⟩
  coefFresh := Ctx.coefFresh_of_wires goodE_coefFresh
  oneUse := goodE_oneUse
  attemptFresh := by
    intro s η r r' hne w hw hw'
    simp only [ctxE, circE, List.mem_cons, List.not_mem_nil, or_false] at hw hw'
    rcases hw with rfl | rfl <;> simp_all
  attemptOnly := by
    intro s η m vals st r x y hst hk hw φ hφ
    have h0 : x (.a 1 r 0) = y (.a 1 r 0) := hw _ (by simp [ctxE, circE])
    have h1 : x (.a 1 r 1) = y (.a 1 r 1) := hw _ (by simp [ctxE, circE])
    cases st <;> simp only [Step.attemptNo, Option.some.injEq, reduceCtorEq] at hst <;> subst hst <;>
      simp only [ctxE, circE, List.mem_singleton] at hφ <;> subst hφ <;>
      simp [one, h0, h1, hk 0]
  reads_lower := by
    intro s η st r hr
    cases hk : s.hd.kind <;> cases st <;> simp_all [ctxE, circE, Ctx.steps, Step.rank, Step.needs]
    all_goals
      obtain ⟨⟨h3, -⟩, rfl | rfl⟩ := hr
      · exact ⟨⟨_, h3, Or.inl rfl⟩, by dsimp only; omega, Or.inr rfl⟩
      · exact ⟨⟨_, h3, Or.inr (Or.inl rfl)⟩, by dsimp only; omega, Or.inr rfl⟩
  psi_reads := by
    intro s η r h hr
    have he : 2 ≤ η.eta := by
      by_contra he
      simp only [ctxE, circE, h, he, and_false, if_false] at hr
      omega
    have : r < 4 := by simpa only [ctxE, circE, h, he, and_true, if_true] using hr
    refine ⟨?_, ?_, ?_⟩ <;> simp only [ctxE, circE, h, this, he, and_self, if_true, List.mem_cons, true_or,
      or_true]
  attempts_max := by intro s η; simp only [ctxE, circE]; split <;> omega
  attemptSet_size := by simp [ctxE, circE]
  pub_reads := by
    intro s η h
    have hk : s.hd.kind = .reshare := by
      simp only [Sid.fromBlank, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    simp [ctxE, circE, hk, h]
  coms_reads := by intro s η; cases hk : s.hd.kind <;> simp [ctxE, circE, hk]

theorem preFreeE : PreFree (ctxE stop p) := by
  intro s η k
  cases hk : s.hd.kind <;> simp only [ctxE, circE, hk]

theorem bitsOkE : (ctxE stop p).BitsOk := by
  intro s η x vals _ _ _ j _
  simp [binaryOpenings, Ctx.newShare, Ctx.newChunk, ctxE, circE, Form.ev]

def keygenE : Sd := ⟨⟨0, .keygen, committee2, 5, 1, [some 0, some 1, some 2]⟩, []⟩

def keygenFixE : List (St → List Ac) :=
  [fun _ => each fun a => [.start a 0]] ++
  joining (fun _ => keygenE) [.committee committee2, .task .keygen 5 none committee2 committee2] ++ dealing (fun _ => keygenE) ++
  giving (fun _ => keygenE) 3 ++ deciding (fun _ => keygenE) .fix (fun σ => .fix keygenE (acksOf σ keygenE))

def keygenPhasesE : List (St → List Ac) :=
  keygenFixE ++ opening (fun _ => keygenE) .coms ++ showing (fun _ => keygenE) committee2

def blankE (σ : St) : Out ℕ Z := (madeOut σ keygenE).getD ⟨keygenE, ⟨committee2, none, [], []⟩⟩

def reshareE (o : Out ℕ Z) (r : Committee ℕ) : Sd := ⟨⟨0, .reshare, r, 6, 1, [some 0, some 1, some 2]⟩, o.chain⟩

def hsE (σ : St) : Sd := reshareE (blankE σ) committee2

def resharePhasesE : List (St → List Ac) :=
  [fun σ => (each fun a => [.approve a (.task .reshare 6 (some (blankE σ)) committee2 committee2)]) ++
      reading (.opn (hsE σ)) ++ each fun a => [.loc a (.join (hsE σ))]] ++
  dealing hsE ++ giving hsE 3 ++ deciding hsE .fix (fun σ => .fix (hsE σ) (acksOf σ (hsE σ))) ++
  opening hsE .coms ++ opening hsE .rho ++ opening hsE .pub ++ showing hsE committee2

def keyedE (σ : St) : Out ℕ Z := (madeOut σ (hsE σ)).getD ⟨hsE σ, ⟨committee2, none, [], []⟩⟩

def ssE (σ : St) : Sd := ⟨⟨0, .sign, Committee.empty, 7, 1, [some 0, some 1, some 2]⟩, (keyedE σ).chain⟩

def keyE (σ : St) : Z × Z := (keyedE σ).body.key.getD (0, 0)

def signStartE : List (St → List Ac) :=
  [fun σ => (each fun a => [.approve a (.task .sign 7 (some (keyedE σ)) committee2 Committee.empty),
      .approve a (.msg (keyE σ) 5), .approve a (.msg (keyE σ) 6)]) ++
      reading (.opn (ssE σ)) ++ each fun a => [.loc a (.join (ssE σ))]] ++
  dealing ssE ++ deciding ssE (.msg 1) fun σ => .msg (ssE σ) 1 5

def toSignE : List (St → List Ac) := keygenPhasesE ++ resharePhasesE ++ signStartE

end Wit

end Gyre.Async
