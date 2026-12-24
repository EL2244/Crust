import Seed.Witness.EpochRealStart
import Seed.Proof.PhasePoly
/-! # An honest session inside the epoch over the real layers -/
noncomputable section
namespace Seed.Witness.EpochReal
open Classical Finset Common Seed.Keys Seed.Witness.Session Seed.EpochReal Seed.EpochReal.World Seed.KeysSim
open Seed.Epoch.Frame (Only)
open Seed.Session.Real (expand XCall SCall SAdversary KCall)
open Seed.Session.Frame (Safe)
local instance (priority := high) : DecidableEq Zp := fun a b => propDecidable (a = b)
variable {w : Seed.EpochReal.World} {seeds : Bool} {pk : w.Pr → w.VK} {ψ : w.Pr → w.Ss} {d : w.SeedDraws}
  {e : w.KeysDraws} {α : Type}

abbrev Signed (w : Seed.EpochReal.World) := SAdversary w.seed w.Dg w.Y w.Ss (w.S × Zp × w.Root ⊕ w.O) w.Rn w.Sg
/-- A program for the signed session as a part of an adversary. -/
def viaSeed : Signed w α → (α → w.Adversary) → w.Adversary
  | .ret a, c => c a
  | .draw q k, c => .draw q fun b => viaSeed (k b) c
  | .ask x k, c => .ask (.seed (.signed x)) fun r => r.elim (.ret false) fun r => viaSeed (k r) c
theorem viaSeed_runs {q : Signed w α} (hq : Only (fun x => ¬ Barred (.signed x)) q) {xs a xs' n K}
    (h : Runs (sHost (signing pk) (expand d).2 (fr d) seeds (expand d).1.2) q xs (a, xs')) (ys : List w.SeedCall)
    (hy : ys.filterMap XCall.signed? = xs) : ∃ ys', ys'.filterMap XCall.signed? = xs' ∧ ∀ c o,
      Runs (whole seeds pk ψ d e) (c a) ((none, n), ys', K) o →
        Runs (whole seeds pk ψ d e) (viaSeed q c) ((none, n), ys, K) o := by
  induction q generalizing xs ys with
  | ret b => cases Seed.Epoch.Frame.Runs.of_ret h; exact ⟨ys, hy, fun _ _ => id⟩
  | draw => exact hq.elim
  | ask x k ih =>
    subst hy
    obtain ⟨ys', a1, a2⟩ := ih _ (hq.2 _) (Seed.Epoch.Frame.Runs.of_ask h) (.signed x :: ys) rfl
    refine ⟨ys', a1, fun c o b => Runs.ask ?_⟩
    simp only [whole, joined, front, if_neg hq.1]
    exact a2 c o b
theorem only_viaSeed {o : w.Call → Prop} (ho : ∀ x, o (.seed x)) {o'} {q : Signed w α} (hq : Only o' q)
    {c : α → w.Adversary} (hc : ∀ a, Only o (c a)) : Only o (viaSeed q c) := by
  induction q with
  | ret b => exact hc b
  | draw => exact hq
  | ask x k ih => exact ⟨ho _, fun r => by cases r; trivial; exact ih _ (hq.2 _)⟩

abbrev roundK (π : w.Pr) (x : Seed.Session.Inbox w.p (Seed.Session.Real.τ w.seed w.Dg)) :=
  Prog.ask (R := KCall.Reply w.Y) (α := w.Run) (KCall.game (w := w.seed) (.round π x))
variable (proc : Zp → w.Pr) (s : w.S) (s₀ : w.Sg) (c₀ : w.Rn)
/-- The whole committee runs the session, and the join list is read from the joins. -/
def kemSession : Prog (KCall w.seed w.Dg) (KCall.Reply w.Y) w.Run :=
  Dig.session roundK proc (w.p.committee s) 0
    (w.p.committee s \ w.p.committee s = ∅) (w.seed.base.low (2 * w.p.f s + 1) (w.p.committee s))
    fun xJ _ _ _ _ => .ret (s, Seed.Session.Real.joinsIn (τ := Seed.Session.Real.τ w.seed w.Dg) s xJ)
def opening (k : w.Run → w.Adversary) : w.Adversary :=
  viaSeed ((kemSession proc s).serve (Session.relay w.Y w.Ss _ proc s₀ c₀) []) fun o => k o.1
theorem only_kemSession : Only (fun _ => True) (kemSession proc s) := by
  have a : ∀ x L b (k : _ → Prog (KCall w.seed w.Dg) (KCall.Reply w.Y) w.Run), (∀ y, Only (fun _ => True) (k y)) →
      Only (fun _ => True) (Dig.sweep roundK proc x L b k) := fun x L => by
    induction L with
    | nil => exact fun b k h => h b
    | cons j L ih => exact fun b k h => ⟨trivial, fun _ => ih _ k h⟩
  unfold kemSession Dig.session Dig.closing Dig.stage
  repeat' first | trivial | refine a _ _ _ _ fun _ => ?_ | split_ifs
theorem only_signed : Only (fun x => ¬ Barred (.signed x))
    ((kemSession proc s).serve (Session.relay w.Y w.Ss _ proc s₀ c₀) []) :=
  only_serve (fun x t _ => by
    unfold Session.relay
    split
    case h_2 => exact ⟨id, fun _ => by dsimp only; split_ifs; exacts [⟨id, fun _ => trivial⟩, trivial]⟩
    all_goals first | exact ⟨id, fun _ => trivial⟩ | trivial) (only_kemSession proc s) _

/-- The session can run: decoders find, each party has one process, the KEM never fails and signatures verify. -/
structure Able (N B : ℕ) (ε η : ℝ) : Prop where
  seed : w.seed.Ok N B ε η
  finds : AllFind w.seed
  team : Team w.seed proc (w.p.committee s) s
  one : ∀ π, proc (w.seed.point π) = π
  code : Nonempty (Seed.Session.Real.Code w.seed w.Dg)
  kem : ∀ a m, w.kem.decaps (w.kem.keygen a).2 (w.kem.encaps (w.kem.keygen a).1 m).1 =
    (w.kem.encaps (w.kem.keygen a).1 m).2
  sig : ∀ b a m c, (w.sig b).verify ((w.sig b).keygen a).1 m ((w.sig b).sign ((w.sig b).keygen a).2 m c)
  same : w.p.committee s = w.keys.keys.base.committee ∧ w.p.f s = w.f
  mine : w.mine s
variable (d) in
abbrev runAt : w.Run := runOf' (fr d) proc (w.p.committee s) s
variable {proc s} {N B : ℕ} {ε η : ℝ} (h : Able proc s N B ε η)
include h
theorem Able.team' : Team (fr d) proc (w.p.committee s) s := ⟨h.team.proc, h.team.sub, h.team.many⟩
theorem opening_runs : ∃ (σ : w.State) (tl : Tails w.R), σ.2 = {} ∧ (st pk d σ).book = {} ∧
    (st pk d σ).record (runAt d proc s) ≠ none ∧ Phase.Low w.f tl ∧
    (∀ j ∈ w.p.committee s, ∃ y ∈ keeps pk d σ (runAt d proc s) j, tails y = tl j) ∧ ∀ k o,
      Runs (whole seeds pk ψ d e) (k (runAt d proc s)) ((none, false), σ) o →
        Runs (whole seeds pk ψ d e) (opening proc s s₀ c₀ k) ((none, false), [], {}) o := by
  obtain ⟨c⟩ := h.code
  have hw := h.seed
  have hw' : (fr d).Ok N B ε η := ⟨hw.setup, hw.quorum, hw.point, fun r i j => ⟨fun ρ _ _ e c hc => by
    rw [Seed.Session.Frame.dealt, e] at hc
    cases hc
    exact h.kem _ _, h.kem _ _⟩, hw.check, hw.streamed, hw.low, hw.sound, hw.slots, hw.flat⟩
  have ok : ∀ b a m c, (signing pk b).verify ((signing pk b).keygen a).1 m
      ((signing pk b).sign ((signing pk b).keygen a).2 m c) := by
    rintro (_ | _ | _) a m c <;> exact h.sig ..
  let y := expand d
  let I (a : Notes w.seed w.Dg w.Sg × List (SCall w.seed w.Dg (w.S × Zp × w.Root ⊕ w.O) w.Rn w.Sg)) : Prop :=
    Noted proc c₀ (signing pk) y.2 (fr d) y.1.2 (sAfter (signing pk) y.2 (fr d) y.1.2 a.2) a.1
  have sp := fun x (a : Subtype I) => relay_step (real := seeds) (s₀ := s₀) ok h.one (w' := fr d) rfl rfl a.2 x
  let H (x : KCall w.seed w.Dg) (a : Subtype I) : x.Reply w.Y × Subtype I :=
    let o := ends (sHost (signing pk) y.2 (fr d) seeds y.1.2) (Session.relay w.Y w.Ss _ proc s₀ c₀ x a.1.1) a.1.2
    (o.1.1, ⟨(o.1.2, o.2), (sp x a).1⟩)
  let c' : Seed.Session.Real.Code (fr d) w.Dg :=
    ⟨c.free, c.free_out, c.free_inj, c.label, c.read, c.read_label, c.label', c.read', c.read_label'⟩
  obtain ⟨t, tb, m, xJ, L, x1, x2, x3, net, eJ, -, -, hm, rc, run⟩ := Dig.session_runs (α := w.Run) (j := 0) (host := H)
    (view := fun a => sAfter (signing pk) y.2 (fr d) y.1.2 a.1.2) (rule := Safe) (real := seeds) (z' := dr d)
    (rd := roundK) (t0 := ⟨([], []), rfl, rfl, rfl, nofun, nofun, fun _ => rfl, nofun⟩)
    hw' h.finds (fun π x a => by
      obtain ⟨e1, e2⟩ := (sp (.game (.round π x)) a).2 _ rfl trivial
      refine ⟨(H (.game (.round π x)) a).2, e1, fun _ _ e => Runs.ask ?_⟩
      rw [show (H (.game (.round π x)) a).1 = _ from eq_of_heq e2]
      exact e) h.team' c' rfl
  have e3 := law_served (sHost (signing pk) y.2 (fr d) seeds y.1.2) (Session.relay w.Y w.Ss _ proc s₀ c₀) I relay_runs
    (fun x a => (sp x a).1) (kemSession proc s) ⟨([], []), rfl, rfl, rfl, nofun, nofun, fun _ => rfl, nofun⟩
  have e4 : Runs H (kemSession proc s) _ (runAt d proc s, t) := run (fun xJ _ _ _ _ => .ret (s,
    Seed.Session.Real.joinsIn (τ := Seed.Session.Real.τ w.seed w.Dg) s xJ)) _ (congrArg (fun J => PMF.pure ((s, J),
        t)) eJ)
  rw [show lawWith _ (kemSession proc s) _ = _ from e4, PMF.pure_map] at e3
  obtain ⟨ys, a1, a2⟩ := viaSeed_runs (ψ := ψ) (e := e) (n := false) (K := {}) (only_signed proc s s₀ c₀) e3 [] rfl
  have ev : st pk d (ys, {}) = sAfter (signing pk) y.2 (fr d) y.1.2 t.1.2 := by rw [st, a1]; rfl
  refine ⟨(ys, {}), fun x => tails fun v => (columnAt (Dig.pull c' (dr d)) (runAt d proc s) (w.p.committee s) 0 x
      v).1.2,
    rfl, ev ▸ net.book, ev ▸ rc, Phase.low_pi fun q => ?_, fun j hj => ⟨_, ?_, rfl⟩, fun k o b => a2 _ o b⟩
  · simp only [tails, Setup.tail205]
    split_ifs with b
    · let φ : Seed.Session.Pairs w.p →ₗ[Zp] Zp := LinearMap.proj (⟨q.2, b⟩ : Fin (w.p.t (w.row q.1))) ∘ₗ
        LinearMap.snd Zp _ _ ∘ₗ LinearMap.fst Zp _ _ ∘ₗ LinearMap.proj (w.row q.1)
      exact h.same.2 ▸ (poly_columnAt (z := Dig.pull c' (dr d)) hw' h.team'.members.ge h.team.many 0).map φ
    · exact Phase.low_const 0
  · obtain ⟨p1, p2⟩ := h.team.proc j hj
    obtain ⟨b1, b2⟩ := hm j hj
    have e1 : (runAt d proc s).2 j = some ((fr d).keys (proc j)) := if_pos hj
    rw [Option.mem_def, keeps, Seed.Session.Real.kept, ev, e1]
    simp only [Option.bind_some, Seed.Session.Frame.keys, Sum.getLeft?]
    rw [net.mem j hj, if_pos ⟨b1.run, p2⟩]
    refine Eq.trans (congrArg _ (by rw [← p1]; rfl)) ((Seed.Session.Real.carry_dg (z := Dig.pull c' (dr d))).trans ?_)
    rw [Seed.Session.carry, if_pos ⟨b2, b1.whole⟩, b1.column hw']
    exact congrArg (fun x => some fun v => (columnAt _ _ _ 0 x v).1.2) p2
end Seed.Witness.EpochReal
