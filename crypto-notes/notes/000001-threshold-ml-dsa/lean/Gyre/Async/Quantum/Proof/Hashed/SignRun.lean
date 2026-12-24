import Gyre.Async.Quantum.Proof.Hashed.LiftRel
import Gyre.Async.Quantum.Proof.Hashed.SignKey
import Gyre.Async.Quantum.Proof.Hashed.SignStep
import Gyre.Async.Quantum.Proof.Hashed.SignTrees
import Gyre.Async.Witness.Chance.Calm
import Gyre.Async.Witness.Chance.ChanceRun
import Gyre.Async.Witness.Keys.Caps
/-! # A counted run of the model, in the game with hashed digests and under heads that are all different -/
open Gyre.Async.Digests Gyre.Async.Game Gyre.Async.Game.Wit Common
set_option linter.unusedSectionVars false
noncomputable section
attribute [local irreducible] GaloisField
namespace Gyre.Async.Hashed.Sign
open Gyre.Async.Arith Gyre.Async Gyre.Async.JoinRun Gyre.Async.JoinRun.Kg Gyre.Async.Corrupt
open Gyre.Async.Game.Wit Gyre.Async.Wit48 Gyre.Async.Digests.Witness Classical
open Gyre.Async.Base
section
variable {L : Type} [Field L] [Algebra Fq L] (p : Game.Setup L) (u : Public) (τ : Place (V L) → V L) (z S)
  {h : In (V L) → Ans L} (hf : ∀ x, (h x).2 = 0)
theorem params_flat : ({ ({ p with cor := fun _ => true } : Game.Setup L).params u τ 0 0 z S with cor := p.cor } : Ctx Fq (V L) ℕ) =
    p.params u τ 0 0 z S := rfl
include hf
theorem link_zero : ∀ (v : List (V L)) y k, y.2 = 0 → (link h y k v).2 = 0
  | [], _, _, e | [_], _, _, e => e
  | _ :: _ :: v, _, k, _ => link_zero v _ (k + 1) (hf _)
theorem muls_zero : muls h = 0 := funext fun x => by
  simp only [muls]
  split_ifs
  exacts [hf _, link_zero hf _ _ _ (hf _)]
end
variable {h : In U → Ans K48}
section
variable [Pick]
theorem calls_zero (hf : ∀ x, (h x).2 = 0) : calls h ones = ones := funext fun x => by
  cases x <;> simp only [calls] <;> try rfl
  · split_ifs
    exacts [hf _, link_zero hf _ _ _ (hf _)]
  · exact hf _
  · rename_i pf
    cases pf.dg
    exacts [rfl, link_zero hf _ _ _ (hf _)]
theorem game_zero (hf : ∀ x, (h x).2 = 0) (p : Game.Setup K48) : game p pubAt Pick.H h ones 0 = p.game pubAt Pick.H ones 0 0 := by
  rw [game_flat, game, params, calls_zero hf, muls_zero hf, ones_lies.fixed, inField_zero, params_flat]
theorem rel (p : Game.Setup K48) (ht : ∀ D D', p.tag D = p.tag D') {e : List (Leaf ℕ U) → List (Leaf ℕ U)}
    (inj : Function.Injective e) (h : e [] = []) : (flip e).Rel (p.game pubAt Pick.H ones 0 0) (p.game pubAt Pick.H ones 0 0) := by
  rw [game_flat]
  have := Lifts.rel_two p p.tag (fun _ => true) pubAt ones ones 0 0 0 (p.circuit pubAt Pick.H) _
    (fun s b i l κ u => ones (.stream s b i l κ u)) (O := flip e) inj h (fun _ _ _ _ _ _ k => k) (fun _ _ k => k) rfl
    (fun _ => ht _ _) (fun _ _ _ _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ => rfl) fun _ _ _ _ _ _ _ _ => rfl
  rwa [params_flat] at this
/-- The state after the listed actions, if the game accepts each of them. -/
def runs (p : Game.Setup K48) (h : In U → Ans K48) (τ : Place U → U) (l : List (Act ℕ U × Way U)) (σ : State ℕ U) :
    Option (State ℕ U) := l.foldlM (fun σ y => move p τ 0 (step (digs p h h) (game p pubAt Pick.H h τ 0) y.2) y.1 σ) σ
theorem kept_of_runs {p τ M} : ∀ {l σ σ'} (r : List (In U)), runs p h τ l σ = some σ' →
    (l.foldl (fun z y => ((look p pubAt Pick.H τ 0 0 M).kept oracle h (.act y.1 y.2) z).2) (σ, r)).1 = σ'
  | [], _, _, _, e => Option.some.inj e
  | y :: l, σ, σ', r, e => by
    obtain ⟨σ₁, e₁, e₂⟩ := Option.bind_eq_some_iff.1 (show (move p τ 0 _ y.1 σ).bind _ = some σ' from e)
    have : (((look p pubAt Pick.H τ 0 0 M).kept oracle h (.act y.1 y.2) (σ, r)).2).1 = σ₁ := congrArg (·.getD σ) e₁
    rw [List.foldl_cons, ← Prod.eta (((look p pubAt Pick.H τ 0 0 M).kept oracle h (.act y.1 y.2) (σ, r)).2), this]
    exact kept_of_runs _ e₂
end
theorem kept_more {X Y Q S : Type} {R : Q → Type} (D : Link.Look X Y Q R S) (o h) : ∀ (xs : List Q) s (r r' : List X), r ⊆ r' →
    (xs.foldl (fun z x => (D.kept o h x z).2) (s, r)).2 ⊆ (xs.foldl (fun z x => (D.kept o h x z).2) (s, r')).2
  | [], _, _, _, e => e
  | x :: xs, s, r, r', e => kept_more D o h xs _ _ _ (by
      dsimp only
      split_ifs
      exacts [e, fun _ hy => (List.mem_append.1 hy).elim (List.mem_append_left _) fun k => List.mem_append_right _ (e k)])
attribute [local irreducible] Wit.ctx
variable [Pick] {N n g k : ℕ} {τ : State ℕ U} (hs : Kg.Upto ctx .none N .init τ) (cap : (capped n g k).Capped (asCorrupt 3 4 τ))
include hs cap
theorem carry {e W} (inj : Function.Injective e) (nil : e [] = []) : ∃ l : List (Act ℕ U × Way U), l.length ≤ N ∧
    (∀ y ∈ l, y.2 = bare ∨ ∃ pid b, y.1 = .loc pid b) ∧ ∀ h : In U → Ans K48, (∀ x, (h x).2 = 0) →
      Closes (digs (capped n g k) h h) ctx τ e W → runs (capped n g k) h ones l .init = some ((flip e).state (asCorrupt 3 4 τ)) := by
  have R := rel quiet (fun _ _ => rfl) inj nil
  rw [Long.ctx_eq.1] at R
  have R₃ := rel (capped n g k) (fun _ _ => rfl) inj nil
  rw [Kg.game_eq] at R₃
  suffices ∀ m υ σ, Kg.Upto ctx .none m υ σ → υ = .init → Kg.Steps ctx .none σ τ → (capped n g k).Capped (asCorrupt 3 4 σ) →
      ∃ l : List (Act ℕ U × Way U), l.length ≤ m ∧ (∀ y ∈ l, y.2 = bare ∨ ∃ pid b, y.1 = .loc pid b) ∧
        ∀ h : In U → Ans K48, (∀ x, (h x).2 = 0) → Closes (digs (capped n g k) h h) ctx τ e W →
          runs (capped n g k) h ones l .init = some ((flip e).state (asCorrupt 3 4 σ)) from this _ _ _ hs rfl .refl cap
  intro m υ σ h0
  induction h0 with
  | refl => rintro rfl - -; exact ⟨[], Nat.zero_le _, nofun, fun _ _ _ => rfl⟩
  | @tail m υ σ σ' a h0 hn _ h ih =>
    rintro rfl rest cp
    have rest' := (Kg.Steps.act h hn).trans rest
    rcases step_close (W := W) ctx_good Long.ctx_eq.2 ctx_cor (calm σ h0.steps) h0.steps R R₃ hn h rest cp with e1 | ⟨cp', w, hw, e1⟩
    · rw [e1] at cp ⊢
      obtain ⟨l, b, k⟩ := ih rfl rest' cp
      exact ⟨l, b.trans m.le_succ, k⟩
    obtain ⟨l, b, f, e2⟩ := ih rfl rest' cp'
    refine ⟨l ++ [w], by simpa using b, List.forall_mem_append.2 ⟨f, List.forall_mem_singleton.2 hw⟩, fun h hf C => ?_⟩
    have e3 := e2 h hf C
    unfold runs at e3 ⊢
    rw [List.foldlM_append, e3]
    simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil, game_zero hf, Kg.game_eq, e1 _ C]
    rfl
theorem apart (hN : N ≤ 2 ^ 64) : ∃ (h : In U → Ans K48) (l : List (Act ℕ U × Way U)) (e : _), (∀ x, (h x).2 = 0) ∧
    Function.Injective e ∧ e [] = [] ∧ l.length ≤ N ∧ (∀ y ∈ l, y.2 = bare ∨ ∃ pid b, y.1 = .loc pid b) ∧
    runs (capped n g k) h ones l .init = some ((flip e).state (asCorrupt 3 4 τ)) ∧
    (⟨capped n g k, pubAt, Pick.H, h, ones, 0, 0, l⟩ : Scene K48).Ok := by
  have J := Dealing.inv_reach ctx_good hs.steps.reach
  obtain ⟨ds, hd, mem⟩ := dealings ctx_good hs
  obtain ⟨t, new⟩ := fresh_list (treePts (capped n g k) ds) (fun _ => tree_adapt) (w := N * 2 ^ 16)
    (fun _ => (tree_length J fun s i H => (mem s i H).2).trans (Nat.mul_le_mul_right _ hd))
    ((Nat.mul_le_mul_right _ hN).trans (by decide +kernel))
  obtain ⟨e, inj, C⟩ := close J (dealt_once ctx_good hs.steps.reach) (digs (capped n g k) (heads t) (heads t))
  obtain ⟨l, hl, form, run⟩ := carry hs cap (W := wayOf (digs (capped n g k) (heads t) (heads t)) ctx) inj C.nil
  obtain ⟨M, G, h0, -⟩ := local_ (capped n g k) pubAt Pick.H ones 0 0 (capped_ok ..)
  obtain ⟨t', m, same, new'⟩ := Fresh.many (good_heads G) (l.map fun y => .act y.1 y.2) (List.forall_mem_map.2 fun _ _ => Bool.false_ne_true) .init _ _ t
    (by
      rw [List.length_map]
      exact (Nat.add_le_add (Nat.mul_le_mul_right _ hN) (Nat.mul_le_mul_left _ (hl.trans hN))).trans (by decide +kernel))
    (G.mono _ _ _ _ (h0 _) fun _ => False.elim) new
  refine ⟨heads t', l, e, fun _ => rfl, inj, C.nil, hl, form, run _ (fun _ => rfl)
    (C.on J (fun s i H => (mem s i H).1) fun y hy => heads_eq (same y hy)), capped_ok .., Wit48.binds, ones_lies, ?_⟩
  rintro ⟨a, ha, b, hb, ne, eq⟩
  simp only [Scene.D, Scene.at', List.take_length, Link.graph, List.mem_toFinset, List.mem_map] at ha hb
  obtain ⟨⟨y, hy, rfl⟩, y', hy', rfl⟩ := And.intro ha hb
  have sub := kept_more (onHeads (look (capped n g k) pubAt Pick.H ones 0 0 M)) oracle t' (l.map fun y => .act y.1 y.2) .init _ _
    (List.nil_subset (treePts (capped n g k) ds (heads t)))
  simp only [List.foldl_map] at sub new'
  exact ne (new'.2 y (sub hy) y' (sub hy') (Fin.ext eq))
omit hs cap [Pick] in
theorem upto_parties {c : Ctx Fq U ℕ} {υ} (h : Kg.Upto c .none N υ τ) (h0 : ∀ x ∈ υ.procs, x.party < 4) :
    ∀ x ∈ τ.procs, x.party < 4 := by
  induction h with
  | refl => exact h0
  | @tail _ υ σ σ' a _ _ hs h ih =>
    intro x' hx'
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hx'
    cases e : σ.procs[m]? with
    | some x =>
      obtain ⟨x'', e', l⟩ := Basic.step_later h e
      obtain rfl := Option.some.inj (hm.symm.trans e')
      exact l.party ▸ ih h0 x (List.mem_of_getElem? e)
    | none =>
      have len := List.getElem?_eq_none_iff.1 e
      have lt := (List.getElem?_eq_some_iff.1 hm).1
      cases a <;> simp only [Ctx.step, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.ite_none_right_eq_some,
        Option.ite_none_left_eq_some, Option.some.injEq] at h
      case start q _ =>
        obtain ⟨-, rfl⟩ := h
        rcases List.mem_append.1 hx' with k | k
        · exact ih h0 _ k
        · rw [List.mem_singleton.1 k]; exact hs
      all_goals
        casesm* ∃ _, _, _ ∧ _
        subst σ'
        simp only [State.add, List.length_set] at lt
        omega
omit hs cap in
theorem run : ∃ h l e υ s z, let p := capped 100000 100000 (2 ^ 26); let c := p.game pubAt Pick.H ones 0 0
    (∀ x, (h x).2 = 0) ∧ l.length ≤ 100000 ∧ (∀ y ∈ l, y.2 = bare ∨ ∃ pid b, y.1 = .loc pid b) ∧
    runs p h ones l .init = some ((flip e).state υ) ∧ (⟨p, pubAt, Pick.H, h, ones, 0, 0, l⟩ : Scene K48).Ok ∧
    (flip e).Rel c c ∧ c.Good ∧ c.Reachable .none υ ∧ c.NoLuck υ ∧ (∀ x ∈ υ.procs, x.party < 5) ∧
    (∃ ns : List (Sid ℕ U × Step), ns.length ≤ 100000 ∧ ∀ s r run pub, υ.Had (.used s (.lam r) run pub) → (s, .lam r) ∈ ns) ∧
    υ.Had (.held (.msg s 1 0)) ∧ υ.Had (.result s 1 z) ∧ s.src.length = 3 ∧ s.committee.ps.any p.cor ∧
    p.keyAt pubAt s = picked ∧ ∃ y ∈ keysIn p pubAt c υ, y.1 = picked := by
  obtain ⟨τ, h, z, pub, y, hs, luck, hu, hm, hy, hl, hr, hk, ht, -⟩ := calm_counted
  obtain ⟨t, l, e, flat, inj, nil, len, form, go, ok⟩ := apart hs (capped_upto hs) (by norm_num)
  obtain ⟨ns, nl, nm⟩ := starts hs
  generalize 2 ^ 26 = k at go ok ⊢
  generalize hn : 100000 = n at go ok ⊢
  let g := n
  have R := rel (capped n g k) (fun _ _ => rfl) inj nil
  have G : ((capped n g k).game pubAt Pick.H ones 0 0).Good :=
    good_game _ pubAt Pick.H ones 0 0 (capped_ok n g k).dims ones_lies zero_lies ⟨le_rfl, (by decide : 1 ≤ 4)⟩ Wit48.binds
  refine ⟨t, l, e, asCorrupt 3 4 τ, z, y, flat, hn ▸ len, form, go, ok, R, G, ?_⟩
  rw [Kg.game_eq] at G ⊢
  have h1 := steps_asCorrupt (p := 3) (g := 4) ctx_cor (by decide) hs.steps
  have hu := hu.asCorrupt (g := 4)
  have e2 := vals_held G h1.reach hu fun b D => (noLuck_cor _ luck).1 _ b D
  rw [truePt_cor, stepVals_cor, ht] at e2
  refine ⟨h1.reach, noLuck_cor _ luck, fun x hx => ?_, ⟨ns, hn ▸ nl, fun s r run pub u =>
    nm s _ run pub (had_of_asCorrupt u) (by simp)⟩, hm.asCorrupt, hy.asCorrupt, hl, by rw [hr]; rfl, hk, ?_⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    have := upto_parties hs nofun w hw
    unfold idle
    split_ifs
    exacts [Nat.lt_succ_self 4, by omega]
  generalize asCorrupt 3 4 τ = σ at hu e2
  obtain ⟨x, hx, hu⟩ := hu
  refine ⟨_, List.mem_filterMap.2 ⟨(h, .pub, pub), List.mem_flatMap.2 ⟨x, hx, List.mem_filterMap.2 ⟨_, hu, rfl⟩⟩, rfl⟩, ?_⟩
  dsimp only
  rw [stepVals_cor, e2]
  exact Strong.opened_key ..
end Gyre.Async.Hashed.Sign
