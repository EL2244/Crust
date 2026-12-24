import Gyre.Async.Witness.Keygen.Plain
import Gyre.Async.Witness.Keygen.RunC
import Gyre.Async.Witness.Keys.Def
/-! # From the calm run to the actions of the game, with party 3 corrupt

This module turns a calm run of the protocol into the sequence of actions of the game, with party 3 corrupt. It also
defines `capped`, which is the key generation setup `kgSetup` with its caps set to given values. -/
open Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async
namespace JoinRun.Kg
open Gyre.Async.Arith Gyre.Async.Game Gyre.Async.Game.Wit Gyre.Async.Basic Classical
open Gyre.Async.Base.Wit
open Gyre.Async.Base
open Gyre.Async.Wit48
variable [Pick] {c : Ctx Fq U ℕ} {σ τ : State ℕ U}

/-- This is the key generation setup `kgSetup` over `K48`, with its caps replaced. It sets `N` to `n`, `NG` to `g` and
`NC` to `k`, takes the picked messages, and keeps every other field of `kgSetup`. -/
def capped (n g k : ℕ) : Game.Setup K48 := { kgSetup with N := n, NG := g, NC := k, enc := Pick.enc }
theorem capped_ok (n g k : ℕ) : (capped n g k).Ok :=
  ⟨kgSetup_ok.1, kgSetup_ok.2.1, kgSetup_ok.2.2.1, kgSetup_ok.2.2.2.1, basesOf48_dim⟩
omit [Pick] in
theorem veil_open (p : Base.Setup K48) {s j b} {pay : Pay ℕ U} (h : ¬ Veiled pay) : p.veilPay s j b pay = pay := by
  cases pay <;> first | rfl | exact (h trivial).elim
theorem keys_ones (s : Sid ℕ U) (b i : ℕ) : keys ones s b i = constKeys s 0 := by
  have : ∀ l x, diag (nth (ones (.key s b i l)) x) = 0 := fun l x => by simp [ones, nth, diag]
  simp only [keys, this, constKeys, List.map_const', List.length_range, Sid.positions, List.length_range']
  rfl
theorem resolve_nice {n g k a} (h0 : Steps c .none .init σ) (hn : Nice a) (h : c.step .none a σ = some τ) :
    (capped n g k).resolve ones 0 σ a = some a := by
  cases a with
  | approve pid y =>
    cases y with
    | committee r =>
      obtain ⟨h1, h2, h3⟩ : r.n = 4 ∧ r.f = 1 ∧ r.t = 3 := by simpa [Nice] using hn
      exact resolve_committee rfl r (by omega) (by omega) (by omega)
    | _ => rfl
  | inject pid q m =>
    rcases m with ⟨s, i, _, l, _, pay⟩ | _ | _ <;> try rfl
    cases pay <;> first | rfl | exact hn.elim
  | loc pid b =>
    simp only [Ctx.step, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, r, hr, -⟩ := h
    cases b with
    | deal a =>
      cases a with
      | deal s b ks N =>
        obtain rfl : ks = constKeys s 0 := hn
        simp only [Setup.resolve, Setup.resolve₂, hx, Option.map_some, keys_ones]
      | _ => rfl
    | arith a => cases a <;> first | rfl | exact hn.elim
    | send s l pay =>
      have op := steps_open h0 x (List.mem_of_getElem? (running_some.1 hx).1)
      obtain ⟨y, -, hr⟩ := Option.bind_eq_some_iff.1 hr
      have hm : Fact.made s l pay ∈ x.mem := by
        have := (ite_some hr).1
        simp only [Bool.and_eq_true, Proc.has, decide_eq_true_eq] at this
        exact this.1.1
      simp only [Setup.resolve, Setup.resolve₂, hx, Option.bind_some]
      generalize hf : List.findSome? _ x.mem = w
      cases w with
      | none => simpa [veil_open _ (op _ hm)] using List.findSome?_eq_none_iff.1 hf _ hm
      | some w =>
        obtain ⟨z, hz, e⟩ := List.exists_of_findSome?_eq_some hf
        split at e
        · obtain ⟨⟨-, -, e1⟩, rfl⟩ := ite_some e
          rw [veil_open _ (op _ hz)] at e1
          rw [e1]
        · cases e
    | _ => rfl
  | _ => rfl
omit [Pick] in
theorem used_mono (h : Steps c .none σ τ) : used σ ⊆ used τ := fun z hz => by
  obtain ⟨x, hx, hz⟩ := List.mem_flatMap.1 hz
  obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 hz
  obtain ⟨x', hx', hy'⟩ := h.had ⟨x, hx, hy⟩
  exact List.mem_flatMap.2 ⟨x', hx', List.mem_filterMap.2 ⟨y, hy', e⟩⟩
omit [Pick] in
theorem dedup_le {α : Type} [DecidableEq α] {l l' : List α} (h : l ⊆ l') : l.dedup.length ≤ l'.dedup.length :=
  (List.Nodup.subperm (List.nodup_dedup _) fun _ hz => List.mem_dedup.2 (h (List.mem_dedup.1 hz))).length_le
omit [Pick] in
theorem capped_of {p : Game.Setup K48} (h : Steps c .none σ τ) (hc : p.Capped τ) : p.Capped σ :=
  ⟨(dedup_le (List.filterMap_subset _ (used_mono h))).trans hc.1,
    (dedup_le (List.filterMap_subset _ (used_mono h))).trans hc.2.1,
    (dedup_le fun _ hz => let ⟨y, hy, hz⟩ := List.mem_flatMap.1 hz; List.mem_flatMap.2 ⟨y, used_mono h hy, hz⟩).trans hc.2.2⟩
theorem acts_of_steps {n g k} (h : Steps c .none .init τ) (hc : (capped n g k).Capped τ) :
    ∃ acts : List (Act ℕ U), acts.foldlM (fun σ a => (capped n g k).move ones 0 (c.step .none) a σ) .init = some τ := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | @tail υ τ h0 h ih =>
    obtain ⟨a, hn, h⟩ := h
    obtain ⟨acts, e⟩ := ih (capped_of (Steps.act h hn) hc)
    refine ⟨acts ++ [a], ?_⟩
    rw [List.foldlM_append, e]
    simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil, Setup.move, resolve_nice h0 hn h, h,
      Option.pure_def, Option.bind_fun_some, Option.filter_eq_some_iff, true_and, decide_eq_true_eq, hc]
omit [Pick] in
theorem base_eq (p : Game.Setup K48) (k : ℕ → Bool) (n g c H κ) :
    Setup.base { p with cor := k, N := n, NG := g, NC := c } H κ = p.base H κ := by
  have said : Setup.said { p with cor := k, N := n, NG := g, NC := c } H κ = p.said H κ := by
    funext s η vals j
    induction j with
    | zero => rfl
    | succ j ih => rw [Setup.said, Setup.said, ih]; rfl
  unfold Setup.base Setup.last Setup.ready Setup.step
  rw [said]
  rfl
theorem circuit_eq (n g k) : (capped n g k).circuit pubAt Pick.H = quiet.circuit pubAt Pick.H := by
  have e : ∀ κ, (capped n g k).base Pick.H κ = quiet.base Pick.H κ := fun κ => base_eq quiet (fun p => decide (p = 3)) n g k _ κ
  unfold Setup.circuit Setup.whole
  simp only [e]
  rfl
theorem game_flat (p : Game.Setup K48) : p.game pubAt Pick.H ones 0 0 =
    p.params pubAt ones 0 0 (p.circuit pubAt Pick.H) fun s b i l κ u => ones (.stream s b i l κ u) := by
  have : ∀ s b i l, diag (ones (.offset s b i l) 0) = 0 := fun _ _ _ _ => by simp [ones, diag]
  simp only [Setup.game, this, add_zero, ite_self]
theorem game_eq (n g k) : (capped n g k).game pubAt Pick.H ones 0 0 = Wit.ctx.withCor fun q => decide (q = 3) := by
  rw [Wit.ctx, game_flat, game_flat, circuit_eq]
  generalize quiet.circuit pubAt Pick.H = circ
  rfl
end JoinRun.Kg
end Gyre.Async
