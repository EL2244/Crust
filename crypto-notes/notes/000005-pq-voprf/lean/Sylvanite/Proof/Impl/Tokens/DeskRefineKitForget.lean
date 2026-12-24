import Sylvanite.Proof.Impl.Tokens.DeskRefineBase
/-! Steps that call no oracle. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Final.Scheme machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind
open Visits (reading heads pileOf)
set_option linter.unusedSectionVars false
variable {Q : Type} {R : Q → Type} {Leak : Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {Λ : Keys.Lists} {Z : Ctx S Λ}

/-- `give`, if the machine answers at once with an action for the caller, away from list and key. -/
theorem give_plain {w : Hall Λ} {h} {cl : Clerk} {ev fault broken now} {a : ℕ → Whole} {σ σ' c c' act a' b}
    (e : Z.one (.step true (3 * h + cl.shelf) ev fault now) (a cl.owner) σ c = pure (([act], a', σ'), c')) (n : inward act = false)
    (hb : ((a cl.owner).seats true (3 * h + cl.shelf)).busy = some b) (n₁ : ∀ p o y, b.pos ≠ .list p o y) (n₂ : ∀ p k, b.pos ≠ .keySwap p k) :
    flat Z.under (give Z.P w h cl ev fault broken now) ((a, σ), c) =
      let cl' := cl.plan act ((a'.seats true (3 * h + cl.shelf)).busy.any (·.drawn)) now.val
      pure ((cl'.emit now, w.set h { cl' with dead := (cl'.emit now).isNone }), (Function.update a cl.owner a', σ'), c') := by
  simp only [give, Ind.flat_bind, under_whole, under_send, e, map_pure, pure_bind, List.head?_cons, drive, n, Bool.false_eq_true, if_false,
    Ind.flat_pure', Function.update_self, hb, Option.map_some, Option.elim_some, Option.bind_some]
  generalize b.pos = p at n₁ n₂
  cases p <;> first | exact (n₁ _ _ _ rfl).elim | exact (n₂ _ _ rfl).elim | rfl

/-- `Knit.move`, when the simulators' notes and the OPRF are not touched. -/
theorem Knit.local {N N' w a σ c s σ' zs c'} (K : Knit Z N (w, (a, σ), c) ((s, σ', zs), c')) {w' : Hall Λ} {s' : Ideal Λ}
    {h cl cf lead u' a' cl' j' m'} (fr : Job → Rec → Bool) (hN : N ≤ N') (hc : w.clerks h = some cl)
    (hu : (w.users cl.owner).cfg = some (cf, lead))
    (ew : w'.users = Function.update w.users cl.owner u' ∧ w'.clerks = Function.update w.clerks h (some cl') ∧ w'.count = w.count ∧
      w'.now = w.now ∧ w'.issued = w.issued ∧ w'.newest = w.newest)
    (es : s'.clients = Function.update s.clients cl.owner (some (cf, m')) ∧
      s'.jobs = Function.update (fun i => (s.jobs i).map fun j => { j with fresh := fr j }) h (some j') ∧
      s'.now = s.now ∧ s'.issued = s.issued ∧ s'.newest = s.newest)
    (cfg : u'.cfg = (w.users cl.owner).cfg ∧ a'.cfg = (a cl.owner).cfg) (own : cl'.owner = cl.owner)
    (seats : ∀ i, i / 3 ≠ h → a'.seats true i = (a cl.owner).seats true i)
    (rc : Records Z (env Z (w, (a, σ), c)) N' cf lead u' a') (mem : m' = u'.mem Z.P a' w.newest w.now.1 (cf, lead))
    (tab : Tab' Z (env Z (w, (a, σ), c)) cf lead u' a' h cl' j' (zs h))
    (apart : ∀ j, j.owner ≠ cl.owner → fr j = j.fresh)
    (spare : ∀ i j, i ≠ h → s.jobs i = some j → j.owner = cl.owner →
      Spares (Z := Z) (env Z (w, (a, σ), c)) (w.users cl.owner) u' (a cl.owner) a' j (fr j))
    (one : Holding j' → Live w.now.1 j' → ∀ i j, i ≠ h → s.jobs i = some j → j.owner = cl.owner → ¬ (Holding j ∧ Live w.now.1 j)) :
    Knit Z N' (w', (Function.update a cl.owner a', σ), c) ((s', σ', zs), c') := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := ew
  obtain ⟨f₁, f₂, f₃, f₄, f₅⟩ := es
  have ev : env Z (w', (Function.update a cl.owner a', σ), c) = env Z (w, (a, σ), c) := by simp only [env, e₄, e₅]
  have g := K.glob
  refine K.move (m' := m') fr hN hc rfl hu ⟨?_, ?_, ?_, e₅ ▸ g.chosen, g.core, ?_, ?_⟩ (ev ▸ .refl _) e₆ (fun i n => ?_) ?_ e₂ own f₂ (fun _ _ => rfl)
    ?_ ?_ ?_ ?_ apart ?_ one
  · simpa only [e₄, f₃] using g.now
  · simpa only [e₅, e₆, f₄, f₅] using g.keys
  · simpa only [e₃] using g.counts
  · simpa only [e₄, e₅] using g.selects
  · simpa only [e₅, e₆] using g.newest
  · simp only [e₁, f₁, Function.update_of_ne n, and_self]
  · simpa only [e₁, Function.update_self] using cfg
  · simpa only [Function.update_self] using seats
  · simpa only [ev, e₁, Function.update_self] using rc
  · simpa only [e₁, f₁, e₄, e₆, Function.update_self, true_and] using mem
  · simpa only [ev, e₁, Function.update_self] using tab
  · simpa only [e₁, Function.update_self] using spare

/-- `Knit` still holds with a larger bound `N'`. -/
theorem Knit.more {N N' x y} (K : Knit Z N x y) (h : N ≤ N') : Knit Z N' x y :=
  { K with client := fun n c l e => let ⟨p, q, r, s⟩ := K.client n c l e; ⟨p, q, r.more (.refl _) h, s⟩ }

theorem Knit.read {N x y} (K : Knit Z N x y) {lead : Fin 3001} {jit} (g : jit ≤ 300) :
    (reading x.1.now.1 lead jit).val = x.1.now.1 + lead + jit ∧ Ind.Reads 300 x.2.1.2.time lead (reading x.1.now.1 lead jit) := by
  have := K.glob.now.2.2.1
  have := lead.isLt
  have e := reading_val (t := x.1.now.1) (a := lead) (j := jit) (by omega)
  exact ⟨e, by rw [Ind.Reads, e, K.glob.now.2.1]; omega⟩

/-- The seats do not enter the records. -/
theorem Records.seats {e N c lead u a} (r : Records Z e N c lead u a) (f) : Records Z e N c lead u { a with seats := f } :=
  ⟨r.dir, r.count, r.key, r.lease, r.version, r.tokens, r.few⟩

/-- A start that both sides admit. -/
theorem one_begin {a : Whole} {σ} {c : Bl S Z.X} {i op field origin now cf} (hc : a.cfg = some cf) (r : Ind.Reads 300 σ.time cf.2 now)
    (s : Starts Z.l now) : Z.one (.begin true i op field origin now) a σ c =
      flat (core Z.X false Z.r) (seated Z.X.one a true i ⟨.idle, .List, none, now, 0, false, []⟩ now σ (Client.start (cfgV (completed cf.1))
        (a.seats true i).mem op.val (bytesV field.val) (bytesV origin.val) now.val)) c := by
  simp only [Ctx.one, simulate, hc]
  rw [if_pos ⟨r, s⟩]

end Sylvanite.Tok.Desk
