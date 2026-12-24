import Sylvanite.Proof.Math.Quantum.ExpCount
import Sylvanite.Proof.Math.Quantum.SimLight
import Sylvanite.Spec.Final.QClaimsAim
/-! The operations of the searches, with each honest call priced by the strings that it reads. -/
set_option linter.unusedSectionVars false
namespace Sylvanite.Final
open Model Scheme Bridge Suite Suite.QPrf QPrf Seeding
open Quantum hiding hon
open Sylvanite.Comp hiding pure

section Owns
variable {Q : Type} {R : Q → Type} {M : Model Q R} {G G' Leak α σ : Type} {RG : G → Type}
  {RG' : G' → Type} {p₀ : M.E → ℕ} {v : Q → ℕ} {n m : ℕ}

theorem Owns.wrapAt {k : ∀ q, σ → M.Adv G' RG' (RG q × σ)} {w} (hk : ∀ q s, Owns p₀ v (k q s) (w q))
    {A : M.Adv G RG α} (h : Owns p₀ v A n) (h' : Calls A w m) (s) :
    Owns p₀ v (Model.wrap k A s) (n + m) := by
  rw [wrap_eq]
  refine Cost.sim ?_ (Cost.add h h') s
  rintro ((e | q) | q) s
  exacts [Cost.map (Cost.ask ..) _, Cost.map (Cost.ask ..) _, Cost.mono (hk q s) (by simp [wOwn])]

variable {S : Scheme Q R Leak} {L : S.Last} {X : S.ClientSim} {E : S.Echo X}

variable (L E v) in
/-- What the public programs cost at the weights `v`. -/
structure Scheme.Rates (cL cS cF cA cV : ℕ) : Prop where
  validate : ∀ pk r, (S.validate pk r).Cost v cL
  stored : ∀ sh r, (S.stored sh r).Cost v cL
  start : ∀ k t l, (X.start k t l).Cost v cS
  finish : ∀ st r, (X.finish st r).Cost v cF
  reply : ∀ st, (E.reply st).Cost v cF
  again : ∀ pk t r r', (E.again pk t r r').Cost v cA
  verdict : ∀ r t n m b, (L.verdict r t n m b).Cost v cV

variable {cL cS cF cA cV : ℕ} (f : Rates v L E cL cS cF cA cV)
include f

theorem Owns.slimAt {A : M.Adv Srv (Srv.Ans Leak) α} {qH qK qU qE qF qV qS qN}
    (b : SrvBound A qH qK qU qE qF qV qS qN) (h : Owns p₀ v A n) (made) :
    Owns p₀ v (S.slimRest L X E A made) (n + (cA * qE + cV * qV + (cL + cS + cF + cA + cF) * qS + cF * qN)) := by
  have rq : ∀ i t lens k s, (S.slimRequest X E i t lens k s).Cost v (cL + cS + cF) := fun i t lens k s => by
    refine ((f.validate _ _).bind (m := cS + cF) ?_).mono (by omega)
    rintro ⟨l, _ | ck⟩
    · exact .pure ..
    refine (f.start ..).bind ?_
    rintro ⟨l, _ | ⟨req, st⟩⟩
    exacts [.pure .., (f.reply _).bind (m := 0) fun _ => .pure ..]
  refine (Owns.wrapAt (w := wSlim (cL + cS + cF) cA cF cV) (fun q s => ?_) h
    ((((b.eval.smul _).add (b.check.smul _)).add (b.session.smul _)).add (b.finish.smul _)) _).map _
  have p := fun q n => (Owns.call (p₀ := p₀) (v := v) (M := M) (RG := Srv.Ans Leak) q).mono (Nat.zero_le n)
  cases q <;> simp only [slimCall, wSlim, Srv.wEval, Srv.wCheck,
    Srv.wSession, Srv.wFinish, mul_zero, mul_one, add_zero, zero_add]
  case key => exact .pure ..
  case corrupt => split; exacts [(p ..).map _, .pure ..]
  case start i t xs =>
    refine Owns.hon (Cost.map ?_ _)
    cases s.key i
    exacts [.pure .., (rq ..).mono (by omega)]
  case finish =>
    refine Owns.hon ?_
    unfold slimFinish; split
    exacts [(f.finish ..).map _, .pure ..]
  all_goals rcases s.key _ with _ | k <;> try exact .pure ..
  case upkeep.some => exact (p ..).map _
  case value.some => exact (p ..).map _
  case eval.some i t req =>
    dsimp only [Option.elim]
    rcases s.replies.lookup _ with _ | r
    exacts [(p ..).map _, (Owns.hon (f.again ..)).map _]
  case check.some => exact (p _ 0).bind' (fun _ => (Owns.hon (f.verdict ..)).map _) (zero_add _).le
  case session.some =>
    refine (Owns.hon ?_).bind (m := 0) ?_
    · refine ((rq ..).bind (m := cA + cF) ?_).mono (Nat.add_assoc ..).ge
      rintro ⟨⟨l, _ | ⟨req, st, resp⟩⟩, s⟩
      · exact .pure ..
      refine (f.again ..).bind ?_
      rintro ⟨l, _ | resp⟩
      exacts [.pure .., (f.finish ..).bind (m := 0) fun _ => .pure ..]
    rintro ⟨⟨l, req, resp, ok⟩, s⟩
    dsimp only; split
    exacts [.pure .., (Owns.values ..).map _]

theorem Owns.blankAt {A : M.Adv Pw (Pw.Ans Leak) Bytes} {qH qK qU qE qF qV qS qN mL mS mF}
    (b : PwBound A qH qK qU qE qF qV qS qN mL mS mF) (h : Owns p₀ v A n) (s) :
    Owns p₀ v (Model.wrap (blankVictim X) A s) (n + (cL * mL + cS * mS + cF * mF)) := by
  refine Owns.wrapAt (fun q s => ?_) h (((b.load.smul cL).add (b.start.smul cS)).add (b.close.smul cF)) _
  have p := fun q n => (Owns.call (p₀ := p₀) (v := v) (M := M) (RG := Srv.Ans Leak) q).mono (Nat.zero_le n)
  cases q <;> simp only [blankVictim, victim]
  case srv => exact ((p ..).map _).map _
  case enrol => split_ifs; exacts [.pure .., (Cost.coin ..).map _]
  case cli q =>
    refine (Owns.hon ?_).map _
    show Cost _ _ (cL * q.wLoad + cS * q.wStart + cF * q.wFinish)
    rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, _⟩ | ⟨j, r⟩ <;>
      simp only [pwClient, clients, Cli.wLoad, Cli.wStart, Cli.wFinish, mul_zero, mul_one, add_zero,
        zero_add]
    · exact (f.validate ..).bind (m := 0) fun _ => .pure ..
    · split
      exacts [.pure .., (f.stored ..).bind (m := 0) fun _ => .pure ..]
    · split
      exacts [(f.start ..).bind (m := 0) fun _ => .pure .., .pure ..]
    · refine Cost.map ?_ _
      split
      · split
        exacts [.pure .., ((f.finish ..).map _).bind (m := 0) fun _ => .pure ..]
      · exact .pure ..
  case steal => cases s.pw; exacts [.pure .., (p ..).map _]
  all_goals cases s.pw; exacts [.pure .., ((p ..).map _).map _]
end Owns

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {M : Reg Bytes}
  {E : (C.suite N).cl.Thin} {u : ℕ} {α : Type} {d : (C.suite N).ServerKey}
  {ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q)}
  {sz : (C.seeding N).Q → ℕ}

/-- One for a string, `sz` for a typed query. -/
abbrev bySize (sz : (C.seeding N).Q → ℕ) : TQ C N → ℕ := Sum.elim (fun _ => 1) sz

theorem owns_up {G RG} {A : (Qrom M).Adv G RG α} {n} (h : Model.Hashes A n) :
    Owns (M := T.qmodel M) (Qrom M).cost (bySize sz) (upA T.β.lower askStr A) n := by
  refine Cost.subst ?_ h
  rintro ((e | q) | q) <;> exact Cost.ask _

/-- The weights of the fields `ops`. -/
def opsS {E : (C.suite N).cl.Thin} : TQry (RB Bytes Block) M E.T E.D E.Tab (C.suite N).SymQ → ℕ
  | .inl (.inl (.inl (.act _))) => 0 | .inl _ => 1 | _ => 0
def opsM : EX T E u M → ℕ | .inl (.act _) => 0 | .inr (.inr _) => 0 | _ => 1

theorem QPrf.Counts.withOps {x : SProg E Block M Bool}
    {a o o' e s} (h : QPrf.Counts x a o e s)
    (h' : x.Cost opsS o') :
    QPrf.Counts x a o' e s :=
  { h with ops := h'.mono_weight (by rintro ((((_ | _) | _) | _) | _) <;> exact le_rfl) }

theorem QPrf.CountsM.withOps {x : QPrf.EM T E u M Bool}
    {a o o' e s} (h : QPrf.CountsM T x a o e s)
    (h' : x.Cost opsM o') : QPrf.CountsM T x a o' e s :=
  { h with ops := h'.mono_weight (by rintro ((_ | _ | _ | _ | _) | _ | _) <;> exact le_rfl) }

namespace QPrf
/-- The maker reads at most `y` strings for the given key and `u` others. -/
def Maker.Strings (J : Maker C N)
    (ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q)) (u y : ℕ) : Prop :=
  ∀ k, ∃ a b, ((J.first k).subst (via₂ ρ)).QBound a ∧ (J.mk.subst (via₂ ρ)).QBound b ∧ a + u * b ≤ y

variable {J : Maker C N} {y iH cv ca m qH qU qE qV : ℕ} (hJ : J.Strings ρ u y)
include hJ

theorem cost_amongAt {Y RY} {rd : ∀ q : Q₂ C N, Comp Y RY (R₂ C N q)} {w : Y → ℕ} {n}
    {g : Bytes → Comp Y RY Block} (e : ∀ q, rd q = (via₂ ρ q).subst g) (hg : ∀ b, (g b).Cost w 1)
    {F : List (Made C N) → Fin (u + 1) → Comp Y RY Bool} (hF : ∀ ks i, (F ks i).Cost w n) (k) :
    (amongS T d J rd F k).Cost w (y + n) := by
  obtain ⟨a, b, ha, hb, e'⟩ := hJ k
  have c : ∀ {β m} {c : Comp _ (R₂ C N) β}, (c.subst (via₂ ρ)).QBound m → (c.subst rd).Cost w m :=
    fun h => by rw [funext e, ← subst_subst]; exact Cost.subst hg h
  have i : ∀ u, ((iter J.mk u).subst rd).Cost w (u * b) := fun u => by
    induction u with
    | zero => exact .pure ..
    | succ u ih =>
      rw [iter, subst_bind]
      exact ih.bind' (m := b) (fun _ => by
        rw [subst_bind]; exact (c hb).bind (m := 0) fun _ => .pure ..) (by rw [Nat.succ_mul])
  exact ((c ha).bind fun _ => .sample _ _ _ fun _ => (i u).bind fun _ => hF _ _).mono (by omega)

variable (z : SizesR E ρ sz iH cv ca)
include z

theorem exp_ops {A : RestS T M α} (hA : ∀ l, SlimBound (A l) qH qU qE qV)
    (hm : ∀ l, Owns (M := T.qmodel M) (Qrom M).cost (bySize sz) (A l) m) (two n) [NeZero n] (k) :
    (expG (u := u) T E ρ d J A two n k).Cost opsM
      (y + (m + 4 * qH + (iH + (cv + ca) + 7) * qE + 2 * qV + 3)) := by
  have z' : Prices (T := T) (E := E) (u := u + 1) (M := M) ρ
      opsM (fun _ => 1) sz 1 1 0 cv ca :=
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, z.read,
      fun x K π => (z.verify x K π).mono_weight fun q => max_le (z.pos _) le_rfl, z.aux⟩
  refine cost_amongAt hJ (g := fun b => (MProg.call (Sum.inl (Sum.inl b) : Out C N (u + 1) ⊕ _) : EM T E (u + 1) M _))
    (by rintro (_ | _ | _) <;> rfl)
    (fun _ => Cost.ask _) (fun ks i => .sample _ _ _ fun j => Cost.bind (m := 3) (Cost.sim
      (cost_execF z' (o := (Qrom M).cost) (fun _ => le_rfl) (fun _ _ => le_rfl) _ _)
      (stopAt_cost _ ?_ _) _) ?_) k
  · refine (table_wire (cost_advF (h := iH + 4 * 1) (fun _ _ => Nat.add_le_add_right (z.ht ..) _)
      (fun _ => le_rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ => rfl)
      (fun l => (Cost.add (Cost.add (Cost.add (hm l) (Cost.smul 4 (hA l).hash))
        (Cost.smul (iH + (cv + ca) + 7) (hA l).eval)) (Cost.smul 2 (hA l).value)).mono_weight ?_) _ _)
      {}).mono (by simp)
    rintro (((_ | _) | _ | q) | q)
    · exact Nat.zero_le _
    · show 1 ≤ 1 + _ + _ + _; omega
    · show 1 + 4 * 1 ≤ 1 + 4 * 1 + _ + _; omega
    · show sz q + 4 * 1 ≤ sz q + 4 * 1 + _ + _; omega
    · cases q
      case eval => show iH + 4 * 1 + (cv + ca + 1) + 1 * 2 ≤ 0 + _ * 0 + _ * 1 + _ * 0; omega
      case value => show 1 * 2 ≤ 0 + _ * 0 + _ * 0 + 2 * 1; omega
      all_goals exact Nat.zero_le _
  · rintro ⟨_ | x, _⟩
    exacts [.pure _ _, (cost_finalE z' ..).mono (by simp [opsM])]

theorem seek_ops {A : Fin (u + 1) → RestS T M α} (hA : ∀ i l, SlimBound (A i l) qH qU qE qV)
    (hm : ∀ i l, Owns (M := T.qmodel M) (Qrom M).cost (bySize sz) (A i l) m) (W k) :
    (seekG T d E ρ J A W k).Cost opsS
      (y + (m + qH + (3 * iH + (cv + ca) + 1) * qE + 3 * iH * qV)) := by
  refine cost_amongAt hJ (g := fun b => (TProg.call (.inl (.inl (.inr (.inr b)))) : SProg E Block M _))
    (fun q => (subst_subst ..).trans rfl) (fun _ => Cost.ask _) (fun ks i => ?_) k
  split_ifs
  swap; · exact .pure _ _
  refine (Cost.simE (cost_seekStep (a := 1) (b := 1) (s := 0) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) z ks i) (cost_advF (h := 1 * iH)
    (fun _ _ => Nat.mul_le_mul_left _ (z.ht ..)) (fun _ => le_rfl) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ => le_rfl) (fun _ => rfl) (fun l => (Cost.add (Cost.add (Cost.add (hm i l) (hA i l).hash)
      (Cost.smul (3 * iH + (cv + ca) + 1) (hA i l).eval))
      (Cost.smul (3 * iH) (hA i l).value)).mono_weight ?_) _ _) _).map _
  rintro (((_ | _) | _ | q) | q)
  · exact Nat.zero_le _
  · show 1 ≤ 1 + _ + _ + _; omega
  · show 1 * 2 ≤ 1 + 1 + _ + _; omega
  · show 1 * sz q ≤ sz q + 1 + _ + _; omega
  · cases q
    case eval =>
      show 1 * iH + (1 * (cv + ca) + 1) + (2 * (1 * iH) + 0 * _) ≤ 0 + 0 + _ * 1 + _ * 0; omega
    case value => show 3 * (1 * iH) + 0 ≤ 0 + 0 + _ * 0 + _ * 1; omega
    all_goals exact Nat.zero_le _
end QPrf

namespace Setting
variable (T E ρ) in
/-- The strings that verification, the public programs and KeyGen read. -/
def Thrifty : Prop := ∃ sz, SizesR E ρ sz 65 (2 ^ 23) (2 ^ 23) ∧
  Rates (bySize sz) T.lst (echo T.W T.Good) (2 ^ 30) (7 * 2 ^ 43) 1 (2 ^ 31) 0 ∧
  ((mk₂ T).subst (via₂ ρ)).QBound (2 ^ 42)

theorem plain_strings (h : ((mk₂ T).subst (via₂ ρ)).QBound (2 ^ 42)) (u) :
    (Maker.plain T).Strings ρ u (2 ^ 42 * u) := fun _ => ⟨0, _, .pure .., h, by omega⟩

variable {b : ℕ} (ho : T.Outer b) (h : T.Thrifty E ρ) {n : Count} (hu : n.key = u + 1)
include ho h hu

theorem Thrifty.exp_prf {A : (Qrom M).Adv Srv (Srv.Ans ℕ) α} (a : AtServers A n) (two m) [NeZero m] (k) :
    (expG (u := u) T E ρ d (.plain T) (T.restS (upA T.β.lower askStr A)) two m k).Cost opsM n.ops := by
  obtain ⟨sz, z, r, y⟩ := h
  have a' := a.qbound (C := C) (N := N) T.β.lower
  have := Nat.mul_le_mul_right n.session ho.cores.main.2
  refine (exp_ops (plain_strings y u) z (ho.slimBoundS a') (Owns.slimAt r a' (owns_up a.hash))
    two m k).mono ?_
  change P.nMain * _ ≤ _ at this
  rw [Count.ops, hu]; omega

theorem Thrifty.exp_pw {A : (Qrom M).Adv Pw (Pw.Ans ℕ) Bytes} {g p}
    (a : Within A Pw.srvCalls Pw.cliCalls n) (hl : Calls A (Pw.wLoose g p) 0) (two m) [NeZero m] (k) :
    (expG (u := u) T E ρ d (.plain T) (T.restS (pwPlain T.sim g (upA T.β.lower askStr A))) two m k).Cost
      opsM n.ops := by
  obtain ⟨sz, z, r, y⟩ := h
  obtain ⟨cF, hF, hC⟩ := ho.cores.costs
  have n4 := Nat.mul_le_mul_right n.finish hF
  have a' := Outer.pwBound (T := T) a
  have hB := pwPrf_bound hC a' g p
  have := Nat.mul_le_mul_right n.session ho.cores.main.2
  rw [pwPlain_eq (M := T.qmodel M) (p := p) _ (.upA hl)]
  refine (exp_ops (plain_strings y u) z (ho.slimBoundS hB) (Owns.slimAt r hB
    ((Owns.blankAt r a' (owns_up a.hash) _).map _)) two m k).mono ?_
  change P.nMain * _ ≤ _ at this
  rw [Count.ops, hu]; omega

theorem Thrifty.seek_omu {A : (Qrom M).Adv Srv (Srv.Ans ℕ) Forgery} (a : AtServers A n) (W k) :
    (seekS T d E ρ (fun i : Fin (u + 1) =>
      T.restS (T.sch.omu (focusS (u + 1) i (upA T.β.lower askStr A)))) W k).Cost opsS n.ops := by
  obtain ⟨sz, z, r, y⟩ := h
  have hB := fun i => omu_focusS_bound (S := T.sch) (u := u + 1) (n := i)
    (a.qbound (C := C) (N := N) T.β.lower)
  have := Nat.mul_le_mul_right n.session ho.cores.main.2
  have m : n.eval * T.sch.nOut ≤ n.eval * 31 := Nat.mul_le_mul_left _ ho.cores.main.2
  refine (seek_ops (plain_strings y u) z (fun i => ho.slimBoundS (hB i))
    (fun i => Owns.slimAt r (hB i) ((owns_up a.hash).focusS _ _).omu) W k).mono ?_
  change P.nMain * _ ≤ _ at this
  rw [Count.ops, hu]; omega

theorem Thrifty.seek_pw {A : (Qrom M).Adv Pw (Pw.Ans ℕ) Bytes} {g p}
    (a : Within A Pw.srvCalls Pw.cliCalls n) (hl : Calls A (Pw.wLoose g p) 0) (W k) :
    (seekS T d E ρ (fun i : Fin (u + 1) =>
      T.restS (pwPlain T.sim g (focus (u + 1) i (upA T.β.lower askStr A)))) W k).Cost opsS n.ops := by
  obtain ⟨sz, z, r, y⟩ := h
  obtain ⟨cF, hF, hC⟩ := ho.cores.costs
  have n4 := Nat.mul_le_mul_right n.finish hF
  have e : ∀ i, pwPlain T.sim g (focus (u + 1) i (upA T.β.lower askStr A : (T.qmodel M).Adv ..)) =
      pwPrf T.sim g p (focus (u + 1) i (upA T.β.lower askStr A)) := fun _ =>
    pwPlain_eq (M := T.qmodel M) _ (calls_focus rfl
      (fun _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ => le_rfl) (.upA hl))
  have a' := fun i => focus_bound (u := u + 1) (n := i) (Outer.pwBound (T := T) a)
  have := Nat.mul_le_mul_right n.session ho.cores.main.2
  simp only [e]
  refine (seek_ops (plain_strings y u) z (fun i => ho.slimBoundS (pwPrf_bound hC (a' i) g p))
    (fun i => Owns.slimAt r (pwPrf_bound hC (a' i) g p)
      ((Owns.blankAt r (a' i) ((owns_up a.hash).focus _ _) _).map _)) W k).mono ?_
  change P.nMain * _ ≤ _ at this
  rw [Count.ops, hu]; omega
end Setting

section
open Nizk Consts
variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P}
  (h : C.Fits) (f : ProofFits c k) (z : LazySizes C c k)
include z

theorem load_lazy (sh) : (loadShort C (proofs C.hashes c k) sh).Cost
    (lazySize (bridge h (proofBytes h f))) (2 ^ 30) := by
  have p := static_prices h f
  have a1 : P.n * P.n * C.B ≤ 81 * 2 ^ 20 := Nat.mul_le_mul z.n z.B
  refine Asks.cost ?_
  unfold loadShort; split
  · exact .pure ..
  refine .bind (m := 2) (asks_lift (p.hExpA _)) (fun r => ?_) (by omega)
  split
  exacts [.bind (p.kidFrom ..) (fun _ => .pure _ 0) le_rfl, .pure ..]

theorem sizes_lazy {a} (ok : c.Ok) (hn : c.Norms num(level)) (ha : c.k + c.l ≤ a) (pk : c.Picks) :
    SizesR (ok.thin C.hashes hn ha pk) (lazyTyped (bridge h (proofBytes h f)))
      (lazySize (bridge h (proofBytes h f))) 65 (2 ^ 23) (2 ^ 23) :=
  have : (c.μ + 3) * (2 * c.B + 1) ≤ 12 * (2 * 2 ^ 18 + 1) :=
    Nat.mul_le_mul (by have := z.cl.2.1; omega) (by have := z.cB; omega)
  lazy_sizes h f ok hn ha pk h.e (by have := z.cl.2.2; omega)

theorem thrifty_lazy {T : Setting C (proofs C.hashes c k)} (eβ : T.β = bridge h (proofBytes h f)) {a}
    (ok : c.Ok) (hn : c.Norms num(level)) (ha : c.k + c.l ≤ a) (pk : c.Picks) :
    T.Thrifty (ok.thin C.hashes hn ha pk) (lazyTyped T.β) :=
  have l := light_lazy h f z eβ
  ⟨lazySize T.β, eβ ▸ sizes_lazy h f z ok hn ha pk, ⟨l.validate,
    fun sh _ => (Cost.liftR (Cost.map (eβ ▸ load_lazy h f z sh) _)).map _,
    l.start, l.finish, l.reply, l.again, fun _ _ _ _ _ => .pure ..⟩, l.key⟩
end

end Sylvanite.Final
