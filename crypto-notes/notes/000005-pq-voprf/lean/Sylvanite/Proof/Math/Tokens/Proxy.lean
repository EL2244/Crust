import Sylvanite.Spec.Tokens.Hide
import Sylvanite.Proof.Impl.Tokens.View
import Sylvanite.Proof.Math.Final.ClientTools
import Sylvanite.Proof.Math.Final.TransferRefineGames
import Sylvanite.Proof.Math.Final.Rebase
import Sylvanite.Proof.Math.Final.LawsKey
/-! A scheme with the same clients, a cheap program for the function of a key, and outputs of the right number. -/
open ENNReal
namespace Sylvanite.Tok
open Final Final.Model Final.Scheme Sylvanite.Comp
variable {Q : Type} {R : Q → Type} {Leak α : Type} (S : Scheme Q R Leak) {M : Model Q R}

/-- What the token theorems use of a scheme. `c` bounds the hash calls that compute `fn`. -/
structure Laws (c : ℕ) : Prop where
  fn : ∀ H pk r t x, ∃ o, Gives H (S.fn pk r t x) o
  outs : ∀ H ck t xs l o, May H (S.blind ck t xs) (l, some o) → ∀ resp l' y st',
    May H (S.finalize o.2 resp) ((l', some y), st') → y.length = S.nOut
  once : ∀ H st resp o st', May H (S.finalize st resp) (o, st') → ∀ resp' o' st'',
    May H (S.finalize st' resp') (o', st'') → o'.2 = none
  derive : ∀ H a b, ∃ s ∈ S.seed.support, (S.derive a b).eval H = PMF.pure s
  validate : ∀ H pk r l ck, May H (S.validate pk (some r)) (l, some ck) → S.cref ck = r
  stored : ∀ H sh r l ck, May H (S.stored sh r) (l, some ck) → S.cref ck = r
  wide : ∀ H st resp l ys st', May H (S.finalize st resp) ((l, some ys), st') → ∀ y ∈ ys, y.length = num(digestBytes)
  verify : ∀ sk t x y, (S.verify sk t x y).Det
  cheap : ∃ g : Bytes → Bytes → Bytes → Bytes → Comp Q R (Option Bytes), (∀ pk r t x, (g pk r t x).QBound c) ∧
    ∀ H pk r t x, (g pk r t x).eval H = (S.fn pk r t x).eval H

@[reducible] def proxy (g : Bytes → Bytes → Bytes → Bytes → Comp Q R (Option Bytes)) : Scheme Q R Leak :=
  { S with
    fn := g
    finalize := fun st r => (fun o => ((o.1.1, o.1.2.filter (·.length = S.nOut)), o.2)) <$> S.finalize st r }

theorem coupled_diag {β} {r : β → β → Prop} (p : PMF β) (h : ∀ a ∈ p.support, r a a) : Coupled r p p :=
  ⟨p.map fun a => (a, a), by rw [PMF.map_comp]; exact PMF.map_id _, by rw [PMF.map_comp]; exact PMF.map_id _,
    fun x hx => by obtain ⟨a, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx; exact h a m⟩

theorem both_diag {β} {r : β → β → Prop} {o : Leak × Option β} (h : ∀ b, o.2 = some b → r b b) : Both r o o := by
  obtain ⟨l, _ | b⟩ := o
  exacts [⟨rfl, .none⟩, ⟨rfl, .some (h b rfl)⟩]

variable {S} {c : ℕ} {g : Bytes → Bytes → Bytes → Bytes → Comp Q R (Option Bytes)}

/-- The session gives the right number of outputs, if any. -/
def Sized (H : ∀ q, R q) (st : S.St) : Prop :=
  ∀ resp l y st', May H (S.finalize st resp) ((l, some y), st') → y.length = S.nOut

noncomputable def Laws.refines (h : Laws S c) (hg : ∀ H pk r t x, (g pk r t x).eval H = (S.fn pk r t x).eval H) (H) :
    (proxy S g).Refines S H where
  sk := Eq
  ck := Eq
  st a b := a = b ∧ Sized (S := S) H a
  consts := ⟨rfl, rfl, rfl, rfl, rfl⟩
  derive m _ l := let ⟨s, a, b⟩ := h.derive H m l; ⟨s, a, b, b⟩
  keyGen _ _ := coupled_diag _ fun _ _ => both_diag fun _ _ => ⟨rfl, rfl⟩
  names _ _ e := e ▸ ⟨rfl, rfl⟩
  blindEval _ _ _ _ e := e ▸ rfl
  evaluate _ _ _ _ e := e ▸ rfl
  verify _ _ _ _ _ e := e ▸ rfl
  upkeep _ _ e := e ▸ rfl
  validate _ _ := coupled_diag _ fun _ _ => both_diag fun _ _ => rfl
  shorten _ _ _ _ _ := rfl
  stored _ _ := coupled_diag _ fun _ _ => both_diag fun _ _ => rfl
  cref _ _ e := e ▸ rfl
  blind a _ t xs e := e ▸ coupled_diag _ fun ⟨l, o⟩ m => both_diag fun b e' => by
    cases e'
    exact ⟨rfl, rfl, h.outs H _ _ _ _ _ m⟩
  finalize a _ r := by
    rintro ⟨rfl, s⟩
    have : ((proxy S g).finalize a r).eval H = (S.finalize a r).eval H := by
      refine (eval_map ..).trans ((map_congr_support _ fun ⟨⟨l, y⟩, st⟩ m => ?_).trans (PMF.map_id _))
      cases y with
      | none => rfl
      | some y => simp [s _ _ _ _ m]
    rw [this]
    exact coupled_diag _ fun ⟨o, st⟩ m => ⟨rfl, rfl, fun _ _ _ _ m' => by
      cases h.once H _ _ _ _ m _ _ _ m'⟩
  fn := hg H

theorem Laws.counted (h : Laws S c) (H) : Counted (proxy S g) S.nOut H := by
  intro st resp l ys st' m
  obtain ⟨⟨⟨l', y⟩, s⟩, m', e⟩ := may_map (H := H) m
  obtain ⟨rfl, rfl, n, rfl⟩ : l' = l ∧ y = some ys ∧ ys.length = S.nOut ∧ s = st' := by simpa [and_assoc] using e
  exact ⟨n, h.wide H _ _ _ _ _ m'⟩

theorem Laws.mapLeak {Leak'} (h : Laws S c) (f : Leak → Leak') : Laws (S.mapLeak f) c where
  fn := h.fn
  outs H ck t xs l o m resp l' y st' m' := by
    obtain ⟨⟨a, b⟩, u, e⟩ := may_map m
    obtain ⟨⟨⟨a', b'⟩, s⟩, u', e'⟩ := may_map m'
    cases e; cases e'
    exact h.outs H _ _ _ _ _ u _ _ _ _ u'
  once H st resp o st' m resp' o' st'' m' := by
    obtain ⟨⟨a, b⟩, u, e⟩ := may_map m
    obtain ⟨⟨a', s⟩, u', e'⟩ := may_map m'
    cases e; cases e'
    exact (h.once H _ _ _ _ u _ _ _ u' :)
  derive := h.derive
  validate H pk r l ck m := by
    obtain ⟨⟨a, b⟩, u, e⟩ := may_map m
    cases e; exact h.validate H _ _ _ _ u
  stored H pk r l ck m := by
    obtain ⟨⟨a, b⟩, u, e⟩ := may_map m
    cases e; exact h.stored H _ _ _ _ u
  wide H st resp l ys st' m := by
    obtain ⟨⟨⟨a', b'⟩, s⟩, u, e⟩ := may_map m
    cases e; exact h.wide H _ _ _ _ _ u
  verify sk t x y := (h.verify sk t x y).map _
  cheap := h.cheap

section
variable {S' : Scheme Q R Leak} (hM : M.Pointwise fun _ => True) (ρ : ∀ H, S.Refines S' H)
include hM ρ

theorem withClients_same (lim) (A : Env M Leak α) : S.withClients lim A = S'.withClients lim A :=
  Cl.map_eq hM (fun H => (ρ H).Clis) (fun H _ => (ρ H).clients lim) A (fun H _ => (ρ H).clis_init)
    fun _ _ _ _ _ _ => rfl

theorem privAdv_same (A : M.Adv (Cli Sides) (Cli.Ans Leak) Bool) : S.privAdv A = S'.privAdv A := by
  simp only [Scheme.privAdv, withClients_same hM ρ]

theorem verifAdv_same (lim) (A : Env M Leak α) : S.verifAdv lim A = S'.verifAdv lim A := by
  have := hM.pr_eq (E := (· = false)) (E' := (· = false))
    (c := serve (S.clients lim) A {} >>= fun o => hon (every (o.2.accepted.map (S.agrees o.2.valid))))
    (c' := serve (S'.clients lim) A {} >>= fun o => hon (every (o.2.accepted.map (S'.agrees o.2.valid))))
    fun H _ τ e t => by
      have := (ρ H).verifAdv (M := M.at H e t) (Fixed.at e t) lim A
      simp only [Scheme.verifAdv] at this
      have e₁ : serve (M := M.at H e t) (S.clients lim) A {} = serve (M := M) (S.clients lim) A {} :=
        serve_re (M := M) (PMF.pure t) (M.at H e t).step ..
      have e₂ : serve (M := M.at H e t) (S'.clients lim) A {} = serve (M := M) (S'.clients lim) A {} :=
        serve_re (M := M) (PMF.pure t) (M.at H e t).step ..
      rw [e₁, e₂] at this
      simp only [Pr, Set.ofPred_eq_eq_singleton, PMF.toOuterMeasure_apply_singleton]
      exact this
  simp only [Pr, Set.ofPred_eq_eq_singleton, PMF.toOuterMeasure_apply_singleton] at this
  exact this
end

end Sylvanite.Tok
