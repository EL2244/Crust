import Sylvanite.Spec.Ind.ShippedClaims
import Sylvanite.Proof.Impl.Ind.ShippedModel
import Sylvanite.Proof.Leak.Final.Ind
import Sylvanite.Spec.Lemmas.Code.SchemeNames
import Sylvanite.Proof.Impl.Tokens.Shipped
import Sylvanite.Proof.Impl.Tokens.ClosedFree
import Sylvanite.Proof.Math.Final.Strings.Refs
import Sylvanite.Spec.Lemmas.Eqns.Spec.Final.Model
import Sylvanite.Spec.Lemmas.Eqns.Spec.Encode
/-! The claims of Spec/Ind/ShippedClaims.lean. -/
open Aeneas Aeneas.Std ENNReal sylvanite_core sylvanite_bridge
namespace Sylvanite.Ind.Shipped
open Final Final.Model Final.Scheme Impl Impl.Code Impl.Tok Tok.Engine

def price (p a b d : ℕ) : Wire → ℕ
  | .step _ (.on _ (.Validate _) _) => p
  | .step _ (.on _ (.Load _) _) | .ask (.vouch ..) => a
  | .step _ (.on _ (.Blind ..) _) => b
  | .step _ (.on _ (.Finalize ..) _) => d
  | _ => 0

theorem price_hash (c : ℕ) (q) : price (0 + c) 0 0 0 q ≤ c * ((calls q).map Cli.wLoad).sum := by
  rcases q with ⟨_, _ | _ | ⟨_, x, _⟩ | _ | _ | _⟩ | _ | (_ | _) | _ <;> try exact Nat.zero_le _
  cases x <;> simp [price, calls, Cli.wLoad]

theorem coupled_has {α β} {r : α → β → Prop} {p q a} (h : Coupled r p q) (m : a ∈ p.support) : ∃ b ∈ q.support, r a b := by
  obtain ⟨c, rfl, rfl, hc⟩ := h
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 m
  exact ⟨x.2, (PMF.mem_support_map_iff _ _ _).2 ⟨x, hx, rfl⟩, hc x hx⟩

/-- The settings that `holder::new` accepts. -/
structure Config.Ok (g : Config) : Prop where
  limit : g.limit.val ≤ 1024
  burst : g.burst ≤ g.limit
  period : 0 < g.period.val

section
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {Leak : Type}
  (short : Bytes → Comp Q R (Option Bytes))

noncomputable abbrev via (M : Model Q R) (Leak : Type) (g : Config) (shows : Bool) (sh : scheme.Shape) {α} (A : Adv M α) : Env M Leak α :=
  midPlay g shows sh short A

/-- What the model gives. -/
structure Parts {S : Scheme Q R Leak} (X : S.ClientSim) : Prop where
  cost : ∀ (M : Model Q R) g shows sh (u : M.E ⊕ Q → ℕ) (w : Cli (List Bytes) → ℕ) a b d c (A : Adv M Bool) n,
    (∀ pk, (short pk).Cost (fun q => u (.inr q)) c) → (∀ l, w (.load l) ≤ a) → (∀ k t x, w (.start k t x) ≤ b) →
    (∀ j r, w (.finish j r) ≤ d) → A.Cost (Sum.elim u (price (a + c) a b d)) n →
    (via short M Leak g shows sh A).Cost (Sum.elim u w) n
  halts : ∀ (M : Model Q R) g shows sh u w W (A : Adv M Bool), g.Ok → Calls A (outside g.period.val u w W) 0 →
    Halts (via short M Leak g shows sh A) (g.limit.val * u * (W + 1))
  kept : ∀ (M : Model Q R) (g : Config) shows sh ideal (A : Adv M Bool), g.Ok → 0 < sh.outputs.val → (∀ H, SimLaws X H) →
    Keeps X shows ideal → gap (ideal (overCore (via short M Leak g shows sh A)))
      (ideal (Ideal.play shows X.one (keeper g sh short) g A)) ≤ 0
  hidden : ∀ (M : Model Q R) (g : Config), g.Ok → Private g M X.Dev Leak
  re : ∀ (M : Model Q R) σ (i : PMF σ) st g shows sh (A : Adv M Bool),
    via short (M.re i st) Leak g shows sh A = via short M Leak g shows sh A

/-- Under a fixed hash function, the code follows the model of any scheme that it runs, if it shortens keys as `short`
does and accepted keys have the reference asked for. -/
def Led : Prop := ∀ {T K St Sk E} (I : scheme.Scheme T K St Sk E) (g : Config) sh (S : Scheme Q R Leak) H
  (M : Model Q R) shows, g.Ok → scheme.shape g.code = .ok (some sh) → 
  Runs I g.code S H → Shortens I g.code short H →
  (∀ pk r l ck, (l, some ck) ∈ ((S.validate pk (some r)).eval H).support → S.cref ck = r) →
  (∀ sh r l ck, (l, some ck) ∈ ((S.stored sh r).eval H).support → S.cref ck = r) → M.Fixed H → Follows g shows sh short I S M

/-- Accepted keys have the reference asked for. -/
def Pinning (S : Scheme Q R Leak) (H : ∀ q, R q) : Prop :=
  (∀ pk r l ck, (l, some ck) ∈ ((S.validate pk (some r)).eval H).support → S.cref ck = r) ∧
  ∀ sh r l ck, (l, some ck) ∈ ((S.stored sh r).eval H).support → S.cref ck = r

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem Pinning.of {S S' : Scheme Q R Leak} {H} (ρ : S'.Refines S H) (h : Pinning S H) : Pinning S' H := by
  refine ⟨fun pk r l ck m => ?_, fun sh r l ck m => ?_⟩
  · obtain ⟨⟨l', k⟩, a, -, b⟩ := coupled_has (ρ.validate pk (some r)) m
    cases b with | some b => exact (ρ.cref _ _ b).trans (h.1 _ _ _ _ a)
  · obtain ⟨⟨l', k⟩, a, -, b⟩ := coupled_has (ρ.stored sh r) m
    cases b with | some b => exact (ρ.cref _ _ b).trans (h.2 _ _ _ _ a)

variable {short} {M : Model Q R} {S : Scheme Q R Leak} {X : S.ClientSim} (p : Shipped.Parts short X)
  {Z : Hashed M} {T K St Sk E : Type} {I : Z.Ω → scheme.Scheme T K St Sk E} {code : U8}

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem shaped (made : Impl.Scheme.Known code.val) :
    ∃ sh, scheme.shape code = .ok (some sh) ∧ 0 < sh.outputs.val := by
  obtain ⟨z, hz, sp⟩ := Impl.Scheme.naming.shape code made
  obtain ⟨_, es, s, rfl, o, -⟩ := WP.spec_imp_exists sp
  refine ⟨s, es, o ▸ ?_⟩
  unfold suites.suite at hz
  repeat' split at hz
  all_goals first | (cases Result.ok_injective hz; done) | (cases Result.ok_injective hz; decide +kernel)

include p in
theorem game_eq (l : Led (Leak := Leak) short) {H : Z.Ω → ∀ q, R q} (f : ∀ ω, (M.re Z.init (Z.step ω)).Fixed (H ω))
    {g : Config} (r : ∀ ω, ∃ S', Nonempty (Runs (I ω) g.code S' (H ω)) ∧ Shortens (I ω) g.code short (H ω) ∧
      Nonempty (S'.Refines S (H ω))) (pin : ∀ H, Pinning S H) (o : g.Ok) {sh} (e : scheme.shape g.code = .ok (some sh))
    (shows A) :
    game Z I g shows A = Z.mean fun ω => S.withClients (M := M.re Z.init (Z.step ω)) ⊤ (via short M Leak g shows sh A) true := by
  refine congrArg Z.mean (funext fun ω => ?_)
  obtain ⟨S', ⟨a⟩, b, ⟨ρ⟩⟩ := r ω
  have x := l _ g sh S' _ _ shows o e a b ((pin _).of ρ).1 ((pin _).of ρ).2 (f ω) A
  rw [ρ.withClients (f ω)] at x
  rw [← p.re M _ Z.init (Z.step ω)]
  exact congrFun (congrArg _ x) true

include p in
theorem hides {Γ : Play M Leak} {ideal ok₀ ok work ε slack v} {tries : ℕ → ℝ≥0∞}
    (b : Blinds X Γ ideal ok₀ work ε slack v fun r _ => tries r)
    (G : ∀ (g : Config) sh, g.code = code → g.Ok → scheme.shape code = .ok (some sh) → ∀ shows A,
      game Z I g shows A = Γ.clients ⊤ (via short M Leak g shows sh A))
    (made : Impl.Scheme.Known code.val)
    (c : ∀ g shows sh A n N, ok A n N →
      ok₀ (via short M Leak g shows sh A) { n with hash := n.hash + 2 ^ 30 * n.load } (2 * N)) :
    Hides Z I code X short (ideal · ⊤) ok work ε slack v tries := by
  intro g hc hl hb hp
  have o : g.Ok := ⟨hl, hb, hp⟩
  obtain ⟨sh, e, pos⟩ := shaped made
  refine ⟨sh, e, ?_⟩
  intro shows hv u w W errors more fit bound real
  have obs : ∀ A x, fit A x → gap (real A)
      (ideal shows ⊤ (Ideal.play shows X.one (keeper g sh short) g A)) ≤ bound x := fun A ⟨n, N, T⟩ a => by
    have t := p.kept M g shows sh _ A o pos b.laws (b.keeps shows)
    simp only [real, G g sh hc o e]
    refine (gap_trans _ _ _).trans ((add_le_add ?_ t).trans_eq (add_zero _))
    cases shows
    · simpa [bound] using b.blind ⊤ _ (more n) _ T (c _ _ _ A n N a.1) (le_of_add_le_left a.2.1)
    · exact b.free (hv rfl) _ _ (more n) _ T (c _ _ _ A n N a.1) a.2.1 (p.halts _ _ _ _ _ _ _ _ o (a.2.2 rfl))
  refine ⟨obs, p.hidden M g o, fun A x a => ?_⟩
  have x₀ := obs _ _ (a false)
  have y := obs _ _ (a true)
  rw [(p.hidden M g o).exchange] at x₀
  rw [two_mul]
  exact (gap_trans _ _ _).trans (add_le_add x₀ ((sup_comm ..).trans_le y))

/-! ### Counts -/
include p

theorem Parts.calls {g shows sh} {A : Adv M Bool} {n} (hs : ∀ pk, (short pk).Cost (fun _ => 0) 0)
    (w : Cli Unit → ℕ) (hw : ∀ x : Cli Unit, w x = match x with
      | .load _ => w (.load (.short [] [])) | .start .. => w (.start 0 [] ()) | .finish .. => w (.finish 0 []))
    (h : Calls A (fun q => ((calls q).map w).sum) n) :
    Calls (via short M Leak g shows sh A) (fun q => ([q.shape].map w).sum) n := by
  refine p.cost M _ _ _ (fun _ => 0) _ (w (.load (.short [] []))) (w (.start 0 [] ())) (w (.finish 0 [])) 0 A n hs
    (fun _ => (hw (.load _)).le) (fun _ _ _ => (hw (.start ..)).le) (fun _ _ => (hw (.finish ..)).le) (h.mono_weight ?_)
  rintro (⟨_, _ | _ | ⟨_, c, _⟩ | _ | _ | _⟩ | _ | (_ | _) | _) <;> try rfl
  cases c <;> rfl

theorem Parts.hashes {g shows sh} {A : Adv M Bool} {n m} (hs : ∀ pk, (short pk).QBound (2 ^ 30))
    (h : Model.Hashes A n) (l : Calls A (fun q => ((Shipped.calls q).map Cli.wLoad).sum) m) :
    Model.Hashes (via short M Leak g shows sh A) (n + 2 ^ 30 * m) := by
  refine p.cost M _ _ _ _ _ 0 0 0 (2 ^ 30) A _ hs (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ => le_rfl)
    ((Comp.Cost.add h (l.smul (2 ^ 30))).mono_weight ?_)
  rintro (_ | q)
  · simp
  · exact (price_hash _ q).trans (Nat.le_add_left ..)

end

section
open Final.Strings (RS)
variable {Leak : Type} {M : Model Bytes RS} {S : Scheme Bytes RS Leak} {X : S.ClientSim} {short} (p : Shipped.Parts short X)
include p

theorem Parts.within {g shows sh} {A : Adv M Bool} {n} (hs : ∀ pk, (short pk).QBound (2 ^ 30))
    (h : Within A (fun _ => []) Shipped.calls n) :
    AtClients (via short M Leak g shows sh A) { n with hash := n.hash + 2 ^ 30 * n.load } := by
  have z := fun pk => Comp.Cost.zero (short pk)
  have o : ∀ m, Calls (via short M Leak g shows sh A) (fun _ => 0) m := fun m => (Calls.zero _).mono (Nat.zero_le _)
  exact ⟨p.hashes hs h.hash h.load, o _, o _, o _, o _, o _, o _, o _,
    p.calls z _ (by rintro (_ | _ | _) <;> rfl) h.load, p.calls z _ (by rintro (_ | _ | _) <;> rfl) h.start,
    p.calls z _ (by rintro (_ | _ | _) <;> rfl) h.finish⟩

end

section
open Final.Strings (RS)
variable {P : Params} {C : Consts P} {F : Type} [Field F] [Fintype F] [Algebra (ZMod P.q) F]
  {c : Nizk.ClientCfg P F} {k : Nizk.KeyCfg P} (D : Data C (proofs C.hashes c k)) (id : U8)

/-- What the code and the model give. -/
structure Points : Prop where
  parts : Shipped.Parts D.lazySpec.shorten (D.sim.mapLeak noAttempt)
  led : Led (Leak := Option Bool) D.lazySpec.shorten
  runs : ∀ O (_ : Hashing O), Nonempty (Runs Impl.Scheme.plain id ((apiCalls id false).scheme D.spec) O)
  short : ∀ O (_ : Hashing O), Shortens Impl.Scheme.plain id D.lazySpec.shorten O
  refines : ∀ O h, @ApiRefines O h id D.spec
  pins : ∀ H, Pinning (D.spec.mapLeak noAttempt) H
  cost : ∀ pk, (D.lazySpec.shorten pk).QBound (2 ^ 30)
  known : Impl.Scheme.Known id.val

variable {D id} (t : Points D id) {v : Prop} {x : Numbers} {M : Model Bytes RS}
include t

theorem games {Z : Hashed M} {f : Z.Ω → Bytes → Block} (h : ∀ ω, Hashing (f ω))
    (fx : ∀ ω, (M.re Z.init (Z.step ω)).Fixed (f ω)) {g : Config} (hc : g.code = id) (o : g.Ok) {sh}
    (e : scheme.shape id = .ok (some sh)) (shows A) :
    game Z (fun ω => letI := h ω; Impl.Scheme.plain) g shows A = Z.mean fun ω => (D.spec.mapLeak noAttempt).withClients
        (M := M.re Z.init (Z.step ω)) ⊤ (via D.lazySpec.shorten M _ g shows sh A) true := by
  subst hc
  exact game_eq t.parts t.led fx (fun ω => ⟨_, t.runs _ (h ω), t.short _ (h ω), t.refines _ (h ω) false⟩) t.pins o e _ _

theorem ships {Z : Hashed M} {f : Z.Ω → Bytes → Block} (h : ∀ ω, Hashing (f ω))
    (fx : ∀ ω, (M.re Z.init (Z.step ω)).Fixed (f ω)) {Γ : Play M _} {ideal ok₀ ok work ε slack} {tries : ℕ → ℝ≥0∞}
    (b : Blinds (D.sim.mapLeak noAttempt) Γ ideal ok₀ work ε slack v fun r _ => tries r)
    (G : ∀ A, (Z.mean fun ω => (D.spec.mapLeak noAttempt).withClients (M := M.re Z.init (Z.step ω)) ⊤ A true) =
      Γ.clients ⊤ A)
    (c : ∀ g shows sh A n N, ok A n N →
      ok₀ (via D.lazySpec.shorten M _ g shows sh A) { n with hash := n.hash + 2 ^ 30 * n.load } (2 * N)) :
    Ships D id v Z h (ideal · ⊤) ok work ε slack tries :=
  hides t.parts b (fun _ _ hc o e _ _ => (games t h fx hc o e ..).trans (G _)) t.known c

omit t in
theorem sliced_mean {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Model Q R} (Y : M.Slices)
    {Leak} (S : Scheme Q R Leak) (A : Env M Leak Bool) :
    mean (fun H => S.withClients (M := Y.slice H) ⊤ A true) = S.withClients ⊤ A true := by
  rw [withClients, ← Y.mean_apply]
  exact mean_congr fun H => by rw [withClients, serve_re (M := M)]

theorem shipsRom (b : IndRom Blinds x v (D.sim.mapLeak noAttempt) 0 ((D.spec.mapLeak noAttempt).play D.good Rom)) :
    ShipsRom D id v x := fun h => by
  simp only [IndRom, told_zero] at b
  exact ships t (Z := sliced .rom) h Slices.rom.fixed b (sliced_mean .rom _) fun _ _ _ _ _ _ a => t.parts.within t.cost a

theorem shipsQrom {w Y} (b : IndQrom Blinds x v (D.sim.mapLeak noAttempt) 0 w (D.qplay noAttempt Y)) :
    ShipsQrom D id v x w Y := fun h => by
  simp only [IndQrom, told_zero] at b
  exact ships t (M := Qrom Y) (Z := sliced (Slices.rom.extend ..)) h (Slices.rom.extend ..).fixed b
    (sliced_mean (Slices.rom.extend ..) _) fun _ _ _ _ _ _ a => t.parts.within t.cost a

end

end Sylvanite.Ind.Shipped
