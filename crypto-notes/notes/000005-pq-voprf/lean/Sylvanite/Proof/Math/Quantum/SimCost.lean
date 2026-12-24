import Sylvanite.Spec.Final.ThinSim
import Sylvanite.Proof.Math.Quantum.MultiLaw
import Sylvanite.Spec.Final.QuantumWork
import Sylvanite.Proof.Math.Quantum.SimOuter
import Sylvanite.Proof.Math.Quantum.SeekCostInst
import Sylvanite.Proof.Math.Quantum.SimLight
/-! What the thin simulator costs. -/
set_option linter.unusedSectionVars false
namespace Sylvanite
open Quantum
open Sylvanite.Comp hiding pure

theorem Comp.Ends.viaSim {Q Q' σ α : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop}
    {c : Comp Q R α} (h : c.Ends P) (k : ∀ q, σ → Comp Q' R' (R q × σ)) (s) :
    (c.sim k s).Ends (P ·.1) := by
  induction h generalizing s with
  | pure a ha => exact .pure _ ha
  | query q _ _ ih => exact Ends.bind' _ fun _ => ih _ _
  | sample p _ _ ih => exact .sample _ _ fun _ => ih _ _

theorem Comp.Ends.viaSubst {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop}
    {c : Comp Q R α} (h : c.Ends P) (k : ∀ q, Comp Q' R' (R q)) : (c.subst k).Ends P := by
  induction h with
  | pure a ha => exact .pure _ ha
  | query q _ _ ih => exact Ends.bind' _ ih
  | sample p _ _ ih => exact .sample _ _ ih

open Suite.QPrf in
theorem Suite.QPrf.cost_server₂ {S : Suite} {u a b c o : ℕ} {w : Suite.QPrf.IQ S u → ℕ}
    (h0 : ∀ j q, w (.sym j q) = 0) (h1 : ∀ x c, w (.unveil x c) = 0)
    (h2 : ∀ g a, w (.reveal g a) ≤ c) (h3 : ∀ p, w (.out p) ≤ o) (ha : ∀ g, w (.ht g) ≤ a)
    (hb : ∀ s x c, w (.hc s x c) ≤ b) (hb' : ∀ s x, w (.hide s x) ≤ b) (K q s) :
    (Suite.QPrf.server K q s).Cost w
      (match q with | .eval .. => a + b + c * S.P.nMain | .value .. => a + o | _ => 0) := by
  rcases q with ⟨j, t, ct, x⟩ | ⟨j, t, x⟩ | j
  · have rv : ∀ g h μ γ l (s : St S u), (reveals g h μ γ l s).Cost w (c * l.length) := fun g h μ γ l s => by
      induction l generalizing s with
      | nil => exact .pure _ _
      | cons j l ih =>
        unfold reveals
        split_ifs
        · exact (ih _).mono (by simp [mul_add])
        · exact (((Cost.ask _).mono (h0 ..).le).bind fun _ => ih _).mono (by simp [mul_add])
        · exact (((Cost.ask _).mono (h0 ..).le).bind fun _ =>
            ((Cost.ask _).mono (h2 ..)).bind fun _ => ih _).mono (by simp [mul_add, add_comm])
    refine ((Cost.ask _).mono (ha _)).bind' (m := b + c * S.P.nMain) (fun r => ?_) (by simp [add_assoc])
    split
    swap; · exact .pure _ _
    split_ifs
    rotate_left 2
    · exact .pure _ _
    all_goals
      split
      · exact .pure _ _
      refine ((rv ..).bind (m := b) fun s₁ => ((cost_settle' h0 h1 _).bind (m := b)
        fun s₂ => ?_).mono (by simp)).mono (by simp [add_comm])
    · exact .pure _ _
    dsimp only
    split_ifs
    · exact (((Cost.ask _).mono (hb' ..)).map _).bind (m := 0) fun _ => .pure _ _
    · exact ((cost_chunks' h0 _ _).bind (m := b) fun c =>
        (((Cost.ask _).mono (hb ..)).map _).bind (m := 0) fun _ => .pure _ _).mono (by simp)
  · refine ((Cost.ask _).mono (ha _)).bind fun r => ?_
    split
    · exact ((Cost.ask _).mono (h3 _)).map _
    · exact .pure _ _
  · exact (Suite.QPrf.cost_settle' h0 h1 _).map _

namespace Final
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {Leak : Type} {M : Reg Q}

/-- The cost of a query and of each call. -/
structure QSim.Priced (X : QSim R R' M Leak) (w : Op (SimR R') X.reg ⊕ (Q' ⊕ Triple) → ℕ) (a : ℕ)
    (p : Q ⊕ SimQ → ℕ) : Prop where
  wake : ∀ s, (X.wake s).Cost w 0
  query : ∀ q s, (X.query q s).Cost w a
  call : ∀ q s, (X.call q s).Cost w (p q)

namespace Scheme
variable {S : Scheme Q R Leak} {L : S.Last} {X : S.ClientSim} {E : S.Echo X} {p : Q ⊕ SimQ → ℕ}
  {k e t g : ℕ}

theorem priced_boot (hk : p (.inr (.key none)) ≤ k) (u mo) :
    (boot u mo : Front R Leak _).Cost p (bif mo.isSome then 0 else u * k) := by
  cases mo with
  | some => exact .pure ..
  | none =>
    induction u with
    | zero => exact .pure ..
    | succ u ih => exact Cost.bind' ih (fun _ => ((Cost.ask _).mono hk).map _) (by simp [add_mul])

/-- Each public program of a session costs at most `g` under weights `w`: `slimSession`, `slimRequest`, `finish`,
`again` and `verdict`. -/
structure PublicAt (L : S.Last) (E : S.Echo X) (w : Q → ℕ) (g : ℕ) : Prop where
  session : ∀ i t l k s, (S.slimSession X E i t l k s).Cost w g
  request : ∀ i t l k s, (S.slimRequest X E i t l k s).Cost w g
  finish : ∀ st r, (X.finish st r).Cost w g
  again : ∀ pk t r r', (E.again pk t r r').Cost w g
  verdict : ∀ r t n m b, (L.verdict r t n m b).Cost w g

theorem priced_front (hP : PublicAt L E (fun q => p (.inl q)) g)
    (cap : ∀ ck t lens, lens.length ≠ S.nOut → (X.start ck t lens).Ends (·.2 = none))
    (he : ∀ q, (∀ s, q ≠ .key s) → p (.inr q) ≤ e) (ht : ∀ i x n, p (.inr (.permit i x n)) ≤ t)
    (made q s) : (S.front L X E made (.inr q) s).Cost p (e + g + S.nOut * t) := by
  have hs : ∀ {γ} {c : Comp Q R γ}, c.Cost (fun q => p (.inl q)) g → (hashed c : Front R Leak γ).Cost p g :=
    fun h => Cost.subst (fun q => Cost.ask (w := p) (Sum.inl q)) h
  have inn : ∀ q, (∀ s, q ≠ .key s) → (inner q : Front R Leak _).Cost p (e + g + S.nOut * t) :=
    fun q h => (Cost.ask (w := p) _).mono ((he q h).trans (by omega))
  have pm : ∀ i x l, (permits i x l : Front R Leak _).Cost p (l.length * t) := fun i x l => by
    induction l with
    | nil => exact .pure ..
    | cons m l ih => exact Cost.bind' ((Cost.ask _).mono (ht ..)) (fun _ => ih.map _) (by simp [add_mul, add_comm])
  cases q <;> simp only [front]
  case key => exact .pure ..
  case corrupt => split; exacts [(inn _ (by intro _ h; cases h)).map _, .pure ..]
  case respond => cases s.2; exacts [(inn _ (by intro _ h; cases h)).map _, .pure ..]
  case start =>
    refine ((hs (Cost.map ?_ _)).map _).mono (by omega)
    rcases s.1.key _ with _ | k
    exacts [.pure .., hP.request ..]
  case finish =>
    refine ((hs ?_).map _).mono (by omega)
    unfold slimFinish; split
    exacts [(hP.finish ..).map _, .pure ..]
  all_goals rcases s.1.key _ with _ | k <;> try exact .pure ..
  case upkeep.some => exact (inn _ (by intro _ h; cases h)).map _
  case permit.some => exact (inn _ (by intro _ h; cases h)).map _
  case accept.some i t req =>
    dsimp only [Option.elim]
    rcases s.1.replies.lookup _ with _ | r
    exacts [(inn _ (by intro _ h; cases h)).map _, ((hs (hP.again ..)).map _).mono (by omega)]
  case verdict.some => exact ((hs (hP.verdict ..)).map _).mono (by omega)
  case session.some i x lens =>
    have z : (S.slimSession X E i x lens k s.1).Ends fun o => o.1.2.2.2 = true → lens.length = S.nOut := by
      by_cases hx : lens.length = S.nOut
      · exact (Ends.triv _).mono fun _ _ _ => hx
      refine Ends.bind (P := fun o => o.1.2 = none) (Ends.bind' _ ?_) ?_
      · rintro ⟨_, _ | ck⟩
        · exact .pure _ rfl
        refine (cap ck x _ hx).bind ?_
        rintro ⟨_, _⟩ rfl; exact .pure _ rfl
      · rintro ⟨⟨_, _⟩, _⟩ rfl; exact .pure _ (by simp)
    refine (Cost.bind_ends (m := S.nOut * t) (hs (hP.session ..)) (z.viaSubst _) ?_).mono (by omega)
    rintro ⟨⟨l, req, resp, ok⟩, s⟩ ho
    dsimp only; split
    exacts [.pure .., ((pm ..).map _).mono (by simp_all)]

theorem works_extend {X₀ : QSim R R' M Leak} {w a} (h : X₀.Priced w a p)
    (hP : PublicAt L E (fun q => p (.inl q)) g)
    (cap : ∀ ck t lens, lens.length ≠ S.nOut → (X.start ck t lens).Ends (·.2 = none))
    (hk : p (.inr (.key none)) ≤ k) (he : ∀ q, (∀ s, q ≠ .key s) → p (.inr q) ≤ e)
    (ht : ∀ i x n, p (.inr (.permit i x n)) ≤ t) (u) :
    (S.extend L X E u X₀).Works w (·.1.1.isSome) (u * k) a (fun q => p (.inl q))
      (e + g + S.nOut * t) where
  wake _ := ⟨(Cost.sim h.call (priced_boot hk ..) _).bind (m := 0) fun _ => (h.wake _).map _,
    Ends.bind' _ fun _ => Ends.bind' _ fun _ => .pure _ rfl⟩
  query _ _ := ⟨(Cost.sim h.call (priced_boot hk ..) _).bind fun _ => (h.query ..).map _,
    Ends.bind' _ fun _ => Ends.bind' _ fun _ => .pure _ rfl⟩
  call q s := ⟨(Cost.sim h.call ((priced_boot hk ..).bind fun _ => Cost.map (by
      cases q; exacts [(Cost.ask (w := p) _).map _, priced_front hP cap he ht ..]) _) _).map _,
    Ends.bind (Ends.viaSim (P := fun o => o.2.1.isSome) (Ends.bind' _ fun _ => Ends.bind' _ fun _ =>
      .pure _ rfl) _ _) fun _ h => .pure _ h⟩
end Scheme

theorem QSim.Works.onStr {Q₁} {R₁ : Q₁ → Type} [DecidableEq (Q ⊕ Q₁)] [∀ q, Nonempty (R₁ q)]
    {X : QSim (SumR R R₁) R' ((strLocal R R₁).reg M) Leak} {w r b a h c c' h'}
    (x : X.Works w r b a h c) (hc : c ≤ c') (hh : ∀ q, h (.inl q) ≤ h' q) :
    X.onStr.Works w r b a h' c' :=
  ⟨x.wake, fun _ => x.query _, fun
    | .inl q, s => ⟨(x.call _ s).1.mono (Nat.add_le_add_left (hh q) _), (x.call (.inl (.inl q)) s).2⟩
    | .inr q, s => ⟨(x.call _ s).1.mono (Nat.add_le_add_left hc _), (x.call (.inr q) s).2⟩⟩

namespace QPrf.TS
open Suite Suite.QPrf Seeding Bridge Model Scheme
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {u : ℕ}
  {E : (C.suite N).cl.Thin} {M : Reg Bytes} {α : Type}
  {ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q)}
  {Pt : Points (R1 (C.suite N) u) (Grp (C.suite N) u) (C.suite N).P.F} {hT : Tags T}
  {d : (C.suite N).ServerKey} (a y o : ℕ) (v : Bytes → ℕ)

/-- `a` for an operation on the list, `y` for a query, `v` for a string and `o` for an output. -/
noncomputable abbrev wM : MOp (E.Tab ⊕ Option (Tr C N u)) (InR E u) (OutR N u) (M.on (inD T u E M)) (outD T u M) 67 ⊕
    Out C N u → ℕ := (⟨a, a, a, y, a, a⟩ : Price).multi (Sum.elim v fun _ => o)

variable (E ρ) in
/-- What reading by `ρ` costs. -/
structure Reading (z : (C.seeding N).Q → ℕ) (iH cv ca : ℕ) : Prop where
  read : ∀ q, (ρ q).Cost v (z q)
  ht : ∀ k t, z (.inl (.inl (.ht k t))) ≤ iH
  hc : ∀ k t c y x, z (.inl (.inl (.hc k t c y x))) ≤ iH
  verify : ∀ st K π, ((C.suite N).cl.verify st K π).Cost (fun q => z (.inl (.inr (.inl q))) + a) cv
  aux : ∀ st K π, (E.aux st π).Cost (fun q => z (.inl (.inr (.inl q)))) ca ∨
    (C.suite N).cl.verify st K π = pure false

variable (P) in
/-- What each call of the front costs. -/
def wStep (z : (C.seeding N).Q → ℕ) (iH cv ca : ℕ) : FQ C N u M → ℕ
  | .inl (.inl (.act _)) => a
  | .inl (.inl (.query _)) => num(nonceBlocks + 2) * y + 9 * a
  | .inl (.inr (.inr (.inl (.inl (.ht ..))))) => iH
  | .inl (.inr q) => q.elim v z + (a + iH + o)
  | .inr (.inl _) => cv + ca + a
  | .inr (.inr (.eval ..)) => iH + iH + (a + o) * P.nMain
  | .inr (.inr (.value ..)) => iH + o
  | .inr (.inr (.corrupt _)) => 0

variable {a y o v} {z iH cv ca} (r : Reading E ρ a v z iH cv ca)

theorem cost_strs {c : Comp Bytes (RB Bytes Block) α} {n} (h : c.Cost v n) :
    (strs T E (u := u) (M := M) c).Cost (wM a y o v) n := Cost.subst (fun _ => Cost.ask _) h

include r
theorem cost_hashM (K G s q x) : (hashM T E (u := u) (M := M) K G s ρ q x).Cost (wM a y o v) (a + iH + o) := by
  unfold hashM; split
  · exact .pure ..
  · exact ((Cost.ask _).map _).mono (show a ≤ _ by omega)
  · refine (Cost.ask _).bind' (m := iH + o) (fun _ => ?_) (show a + _ ≤ _ by omega)
    split_ifs
    · exact ((cost_strs (r.read _)).mono (r.ht ..)).bind fun _ =>
        (Cost.ask _).bind (m := 0) fun _ => .pure ..
    · exact .pure ..

theorem cost_tryRead (q) : Cost (wM a y o v) (E.tryRead (fun q => strs T E (ρ (.inl (.inr (.inl q)))))
    (peekT T E (u := u) (M := M)) q) (z (.inl (.inr (.inl q))) + a) := by
  unfold ProofSys.Thin.tryRead; cases E.src q
  exacts [((cost_strs (r.read _)).map _).mono (by omega), ((Cost.ask _).map _).mono (show a ≤ _ by omega)]

theorem cost_stepM (K G ctx x s) : (stepM T E (u := u) (M := M) K G ρ Pt hT ctx x s).Cost (wM a y o v)
    (wStep P a y o v z iH cv ca x) := by
  rcases x with ((I | q) | b | (q | q | q) | q) | x | x
  · exact (Cost.ask _).map _
  · exact (Cost.ask _).bind' (fun _ => (Cost.ask _).bind fun _ => (Cost.ask _).bind (m := 0)
      fun _ => .pure ..) (by simp [Price.multi, wStep]; omega)
  · refine Cost.map ((cost_strs (Cost.ask _)).bind fun _ => ?_) _
    split
    · exact (cost_hashM r ..).map _
    · cases (carve T.β E).src b
      exacts [.pure .., ((Cost.ask _).map _).mono (show a ≤ _ by omega)]
  · cases q
    case ht => exact Cost.map (Cost.map (((cost_strs (r.read _)).mono (r.ht ..)).bind (m := 0) fun _ => .pure ..) _) _
    all_goals exact Cost.map (Cost.map ((cost_strs (r.read _)).bind fun _ => cost_hashM r ..) _) _
  · exact Cost.map ((cost_tryRead r q).mono (by simp [wStep]; omega)) _
  · exact Cost.map (Cost.map ((cost_strs (r.read _)).mono (Nat.le_add_right ..)) _) _
  · exact Cost.map (Cost.map ((cost_strs (r.read _)).mono (Nat.le_add_right ..)) _) _
  · refine Cost.map ?_ _
    unfold ProofSys.Thin.tryCheck
    rcases r.aux x.1 (ctx x.1) x.2 with h | h
    · refine (Cost.simE (fun q _ => (cost_tryRead r q).map _) (r.verify ..) _).bind' (m := ca + a) ?_
        (by simp [wStep]; omega)
      rintro (_ | ⟨_ | _, _⟩)
      exacts [.pure .., .pure .., (Cost.subst (fun _ => cost_strs (r.read _)) h).bind fun _ =>
        ((Cost.ask _).map _).map _]
    · rw [h]; exact .pure ..
  · refine Cost.map (Cost.sim (w := fun | .ht _ => iH | .hc .. => iH | .reveal .. => a + o | .out _ => o | _ => 0)
      (fun q s => ?_) ((cost_server₂ (a := iH) (b := iH) (c := a + o) (o := o) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ => le_rfl)
      (fun _ _ => Nat.zero_le _) K x _).mono (by cases x <;> exact le_rfl)) _) _
    cases q
    case ht => exact ((cost_strs (r.read _)).mono (r.ht ..)).map _
    case hc => exact ((cost_strs (r.read _)).mono (r.hc ..)).map _
    case out => exact (Cost.ask _).map _
    case hide => exact (Cost.coin ..).map _
    case reveal =>
      refine (Cost.ask _).bind fun _ => ?_
      split; exacts [(Cost.ask _).bind (m := 0) fun _ => .pure .., .pure ..]
    all_goals exact .pure ..

variable {K₁ : Type} [LinearOrder K₁] (κ : (M.on (inD T u E M)).D ↪ K₁) (n : ℕ)

omit r in
variable (a y o v) in
/-- The same weights on the simulator's operations and calls. -/
def wL : Op (SimR (RB Bytes Block)) (regL T E κ n) ⊕ (Bytes ⊕ Triple) → ℕ
  | .inl (.act _) => a
  | .inl (.query _) => y
  | .inr q => q.elim v fun _ => o

theorem cost_run (s : Thinned u E) (x : α) {c : FProg C N u M α} {m}
    (h : c.Cost (wStep P a y o v z iH cv ca) m) :
    (s.run T E ρ Pt hT d κ n x c).Cost (wL a y o v κ n) m := by
  unfold Thinned.run; cases s.live
  · exact .pure ..
  refine Cost.map (Cost.subst (w := fun | .inl (.act _) => a | .inl (.query _) => y | .inr q => q.elim v fun _ => o)
    ?_ (Cost.subst ?_ (cost_simM _ _ (Cost.simE (cost_stepM r _ _ _) h _) _))) _
  · rintro ((_ | _) | _ | _); exacts [Cost.ask _, Cost.ask _, Cost.ask _, (Cost.ask _).map _]
  · have p : ∀ {γ} [Fintype γ] (K : γ → _) h, (perform (M := regO T E κ n) (R₂ := OutR N u) (RY := OutR N u) K h).Cost
        (fun | .inl (.act _) => a | .inl (.query _) => y | .inr q => q.elim v fun _ => o) a :=
      fun _ _ => Cost.query' (n := 0) (fun _ => .pure ..) le_rfl
    rintro ((_ | _ | _ | _ | _ | _) | _)
    exacts [p .., p .., p .., Cost.ask _, p .., (p ..).map _, Cost.ask _]

omit r in
variable (P a o v z iH cv ca) in
/-- What each call of the simulator costs when a key costs `k`. -/
def pSim (k : ℕ) : TQ C N ⊕ SimQ → ℕ
  | .inl q => q.elim v z + (a + iH + o)
  | .inr (.key _) => k
  | .inr (.accept ..) => iH + (cv + ca + a)
  | .inr (.respond ..) => iH + iH + (a + o) * P.nMain
  | .inr (.permit ..) => iH
  | _ => 0

theorem thinSim_priced {mk : Comp (Q₂ C N) (R₂ C N) (Made C N)} {k}
    (hk : (mk.subst (via₂ ρ)).Cost v k) :
    (thinSimOf T E ρ Pt hT d κ n mk).Priced (wL a y o v κ n) (num(nonceBlocks + 2) * y + 9 * a)
      (pSim P a o v z iH cv ca k) := by
  have l : ∀ {β} {c : Comp _ _ β} {m}, c.Cost v m → (strsL T E κ n c).Cost (wL a y o v κ n) m :=
    fun h => Cost.subst (fun _ => Cost.ask _) h
  refine ⟨fun _ => .pure .., fun q s => (cost_run r κ n s _ (Cost.ask (Sum.inl (.inl (.query q.down))))).map _, ?_⟩
  rintro (q | q) s
  · refine cost_run r κ n s _ ((Cost.ask _).mono ?_)
    rcases q with _ | ((_ | _ | _ | _ | _ | _) | _) | _ <;> first | exact le_rfl | (simp only [wStep, pSim]; omega)
  change (callL T E ρ Pt hT d κ n mk q s).Cost _ _
  cases q with
  | key => exact (l hk).map _
  | corrupt i =>
    refine (cost_run r κ n s _ ?_).map _
    simp only [transC]; cases pos u s.ks i
    · exact .pure ..
    · rw [Option.elim_some, subst_map, callP, subst_ask]; exact (Cost.ask _).map _
  | upkeep => exact cost_run r κ n s _ (.pure ..)
  | accept i t req =>
    refine (cost_run r κ n s _ ?_).map _
    unfold check; cases pos u s.ks i
    · exact .pure ..
    simp only [Option.elim_some]
    split
    swap; · exact .pure ..
    rw [Comp.subst_bind, callT, subst_ask]
    refine (Cost.ask _).bind (m := cv + ca + a) fun _ => ?_
    split
    swap; · exact .pure ..
    rw [Comp.subst_bind, callV, subst_ask]
    refine (Cost.ask _).bind (m := 0) fun _ => ?_
    split <;> exact .pure ..
  | respond =>
    simp only [callL]; cases s.acc
    exacts [.pure .., (cost_run r κ n s _ (Cost.ask (Sum.inr (.inr (.eval ..))))).map _]
  | permit i t len =>
    simp only [callL]
    cases pos u s.ks i; · exact .pure ..
    cases Function.partialInv T.W.tag t; · exact .pure ..
    dsimp only [Option.elim]; split_ifs; exacts [.pure .., ((l (r.read _)).mono (r.ht ..)).map _]
  | _ => exact .pure ..

omit r

theorem thinSimOf_thrifty (mk) : (thinSimOf T E ρ Pt hT d κ n mk).Thrifty num(nonceBlocks + 2) P.nMain := by
  have p := thinSim_priced (Pt := Pt) (hT := hT) (d := d) (mk := mk) (a := 0) (y := 1) (o := 1)
    (v := fun _ => 0) (z := fun _ => 0) (iH := 0) (cv := 0) (ca := 0) (k := 0) (E := E) (ρ := ρ)
    ⟨fun _ => Cost.zero _, fun _ _ => le_rfl, fun _ _ _ _ _ => le_rfl, fun _ _ _ => Cost.zero _,
      fun _ _ _ => .inl (Cost.zero _)⟩ κ n (Cost.zero _)
  have e : wL 0 1 1 (fun _ => 0) κ n = wSpent (RB Bytes Block) :=
    funext (by rintro ((_ | _) | _ | _) <;> rfl)
  rw [e] at p
  refine ⟨p.wake, p.query, fun q s => (p.call q s).mono ?_⟩
  rcases q with (_ | _) | q; iterate 2 exact le_rfl
  cases q <;> simp [pSim, wThrift]

/-- **The simulator on strings** for `k` keys. -/
theorem thin_cheap {b sz cr} (ho : T.Outer b) (z : SizesR E ρ sz 65 cr cr) (l : T.Light ρ sz)
    (hr : cr ≤ 2 ^ 31)
    (hρ : ∀ q, (ρ q).Cost (fun b => if Used b then 0 else 1) 0) (k) :
    (T.thinOuter k (thinSim T E ρ Pt hT d κ n)).Cheap k := by
  obtain ⟨cF, hF, hC⟩ := ho.cores.costs
  have hm : T.sch.nOut ≤ 31 := ho.cores.main.2
  have hm' : P.nMain ≤ 31 := hm
  have free : ∀ {v : Bytes → ℕ} {y o}, (∀ q, (ρ q).Cost v 0) → (thinSim T E ρ Pt hT d κ n).Priced
      (wL 0 y o v κ n) (num(nonceBlocks + 2) * y + 9 * 0) (pSim P 0 o v (fun _ => 0) 0 0 0 0) := fun h =>
    thinSim_priced ⟨h, fun _ _ => le_rfl, fun _ _ _ _ _ => le_rfl, fun _ _ _ => Cost.zero _,
      fun _ _ _ => .inl (Cost.zero _)⟩ κ n
      (Cost.subst (w := fun _ => 0) (cost_via₂ (z := fun _ => 0) h) (Cost.zero _))
  refine ⟨Setting.Outer.thin_spends (k := ⟨0, b, 0⟩) ho ?_ (by norm_num) (by omega) k,
    (·.1.1.isSome), ?_, ?_⟩
  · exact thinSimOf_thrifty κ n _
  · have p := thinSim_priced (Pt := Pt) (hT := hT) (d := d) (a := 1) (y := 1) (o := 1) (v := fun _ => 1)
      (cv := 2 * cr) (k := 2 ^ 42) ⟨z.read, z.ht, z.hc, fun _ _ _ => ((z.verify ..).smul 2).mono_weight
        fun q => by have := z.pos (.inl (.inr (.inl q))); omega, z.aux⟩ κ n l.key
    have e : wL 1 1 1 (fun _ => 1) κ n = fun _ => 1 := funext (by rintro ((_ | _) | _ | _) <;> rfl)
    rw [e] at p
    have t : ∀ {β} {c : Comp (TQ C N) (TR C N) β} {m m'}, c.QBound m →
        c.Cost (Sum.elim (fun _ => 1) sz) m' →
        c.Cost (fun q => pSim P 1 1 (fun _ => 1) sz 65 (2 * cr) cr (2 ^ 42) (.inl q)) (m' + 67 * m) :=
      fun h h' => (h'.add (h.smul 67)).mono_weight (by rintro (_ | q) <;> simp [pSim])
    have hP : PublicCosts T.lst (echo T.W T.Good) _ _ _ := ⟨ho.last.reply, ho.last.again, ho.last.verdict⟩
    have rq : ∀ i x ls c s, (T.sch.slimRequest T.sim (echo T.W T.Good) i x ls c s).Cost
        (fun q => pSim P 1 1 (fun _ => 1) sz 65 (2 * cr) cr (2 ^ 42) (.inl q)) (2 ^ 46 + 2 ^ 44) :=
      fun i x ls c s => by
        refine (t (hC.validate ..) (l.validate ..)).bind' (m := 2 ^ 46 + 2 ^ 43 + 2 ^ 42) ?_ (by omega)
        rintro ⟨_, _ | ck⟩
        · exact .pure ..
        refine (t (hC.start ..) (l.start ..)).bind' (m := 2 ^ 20) ?_ (by omega)
        rintro ⟨_, _ | ⟨req, st⟩⟩
        · exact .pure ..
        exact (t (hP.reply _) (l.reply _)).bind' (m := 0) (fun _ => .pure ..) (by omega)
    refine (works_extend (e := 2 ^ 33) (t := 65) (g := 2 ^ 46 + 2 ^ 45) p ⟨fun i x ls c s => ?_,
      fun _ _ _ _ _ => (rq ..).mono (by omega),
      fun _ _ => (t (hC.finish ..) (l.finish ..)).mono (by omega),
      fun _ _ _ _ => (t (hP.again ..) (l.again ..)).mono (by omega), fun _ _ _ _ _ => .pure ..⟩
      Setting.start_cap le_rfl (fun q h => ?_) (fun _ _ _ => le_rfl) k).onStr (by omega) fun _ => le_rfl
    · refine (rq ..).bind' (m := 2 ^ 44) ?_ (by omega)
      rintro ⟨⟨_, _ | ⟨req, st, resp⟩⟩, s⟩
      · exact .pure ..
      refine (t (hP.again ..) (l.again ..)).bind' (m := 2 ^ 43) ?_ (by omega)
      rintro ⟨_, _ | resp⟩
      · exact .pure ..
      exact (t (hC.finish ..) (l.finish ..)).bind' (m := 0) (fun _ => .pure ..) (by omega)
    · cases q <;> first | exact (h _ rfl).elim | (simp only [pSim]; omega)
  · intro v
    replace hρ := fun q => (hρ q).odd v
    have p := free (y := 0) (o := 0) hρ
    have e : wL 0 0 0 (fun b => if Used b then 0 else v b) κ n =
        Sum.elim (fun _ => 0) (Sum.elim (fun b => if Used b then 0 else v b) fun _ => 0) :=
      funext (by rintro ((_ | _) | _ | _) <;> rfl)
    rw [e] at p
    have f := T.freePublic
    have t : ∀ {β} {c : Comp (TQ C N) (TR C N) β}, c.Cost Quantum.wStr 0 → c.Cost (fun q => pSim P 0 0
        (fun b => if Used b then 0 else v b) (fun _ => 0) 0 0 0 0 (.inl q)) 0 := fun h =>
      h.of_zero (by rintro (_ | _) e; exacts [absurd e one_ne_zero, rfl])
    have w := (works_extend (e := 0) (t := 0) (k := 0) p ⟨fun _ _ _ _ _ => t (f.session ..),
      fun _ _ _ _ _ => t (f.request ..), fun _ _ => t (f.finish ..), fun _ _ _ _ => t (f.again ..),
      fun _ _ _ _ _ => t (f.verdict ..)⟩ Setting.start_cap le_rfl
      (fun q _ => by cases q <;> simp [pSim]) (fun _ _ _ => le_rfl) k).onStr (c' := 0) (h' := fun b => if Used b then 0 else v b) (by simp) fun _ => le_rfl
    rw [mul_zero] at w; exact w

/-- The register holds the adversary's, 67 slots and `n` entries. -/
theorem card_regL {a₁ b₁ a₂ b₂} (h₁ : (inD T u E M).card ≤ 2 ^ a₁)
    (h₁' : ∀ x, Fintype.card (InR E u x) ≤ 2 ^ b₁) (h₂ : (outD T u M).card ≤ 2 ^ a₂)
    (h₂' : ∀ x, Fintype.card (OutR N u x) ≤ 2 ^ b₂) : Fintype.card (regL T E κ n).W ≤
      Fintype.card M.W * 2 ^ (67 * (a₂ + b₂ + 1) + n * (a₁ + b₁ + 1)) := by
  have e₁ := SDb.card_le_pow (M := (M.on (inD T u E M)).held (OutR N u) (outD T u M) 67) (κ := κ)
    (T := n) h₁ fun _ => h₁' _
  have e₂ : Fintype.card (Held (OutR N u) (outD T u M) 67) ≤ 2 ^ (67 * (a₂ + b₂ + 1)) := by
    rw [mul_comm, pow_mul, ← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_eq_fintype_card,
      Fintype.card_option, Fintype.card_sigma, Nat.card_eq_fintype_card, Fintype.card_fin]
    refine Nat.pow_le_pow_left ?_ _
    have : ∑ x : outD T u M, Fintype.card (OutR N u x) ≤ 2 ^ a₂ * 2 ^ b₂ :=
      (Finset.sum_le_card_nsmul _ _ _ fun _ _ => h₂' _).trans (by rw [smul_eq_mul, Finset.card_univ, Fintype.card_coe]; exact Nat.mul_le_mul_right _ h₂)
    refine (Nat.add_le_add_right this 1).trans ?_
    have := Nat.one_le_two_pow (n := a₂ + b₂)
    rw [pow_succ, ← pow_add]; omega
  rw [Fintype.card_congr (eL T E κ n), Fintype.card_prod, Fintype.card_prod, pow_add]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul e₂ e₁)

end QPrf.TS
end Final
end Sylvanite
