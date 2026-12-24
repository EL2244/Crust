import Gyre.Async.Quantum.Proof.Attackers.LazyAct
open Common Common.Coin Quantum
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Quantum.Lazy
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {ι : Type} {X : ι → Type} (p : Game.Setup L)
theorem resolve_cases (σ : State ℕ (V L)) (a : Act ℕ (V L)) :
    (∃ pid s b k N, a = .loc pid (.deal (.deal s b k N))) ∨ (∃ pid s st z, a = .loc pid (.arith (.mulSend s st z))) ∨
    ∀ τ ς, p.resolve τ ς σ a = p.resolve 0 0 σ a := by
  cases a with
  | loc pid b =>
    cases b with
    | deal d => cases d <;> first | exact .inl ⟨_, _, _, _, _, rfl⟩ | exact .inr (.inr fun _ _ => rfl)
    | arith d => cases d <;> first | exact .inr (.inl ⟨_, _, _, _, rfl⟩) | exact .inr (.inr fun _ _ => rfl)
    | _ => exact .inr (.inr fun _ _ => rfl)
  | approve pid y => cases y <;> exact .inr (.inr fun _ _ => rfl)
  | inject pid q m =>
    refine .inr (.inr fun _ _ => ?_)
    cases m with
    | frame f => obtain ⟨s, i, a, l, b, y⟩ := f; cases y <;> rfl
    | _ => rfl
  | _ => exact .inr (.inr fun _ _ => rfl)
theorem resolve_short {σ : State ℕ (V L)} {a a' : Act ℕ (V L)} {ℓ τ ς} (ha : short ℓ a) (h : p.resolve τ ς σ a = some a') :
    short ℓ a' := by
  by_cases e : ∃ pid s, a' = .loc pid (.join s)
  · obtain ⟨pid, s, rfl⟩ := e
    suffices a = .loc pid (.join s) from this ▸ ha
    unfold Setup.resolve at h
    split at h
    · split at h <;> cases h
    · cases h
    · cases h
    unfold Setup.resolve₂ at h
    split at h
    · simp at h
    · simp at h
    · obtain ⟨x, -, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨y, -, h⟩ := List.exists_of_findSome?_eq_some h
      split at h
      · split at h <;> cases h
      · cases h
    · cases h
    unfold resolve at h
    split at h
    · split at h <;> cases h
    · split at h
      · obtain ⟨y, -, h⟩ := Option.map_eq_some_iff.1 h
        cases h
      · cases h
    · cases h
    · cases h
    · cases h
    · exact Option.some.inj h
  · unfold short; split
    · exact absurd ⟨_, _, rfl⟩ e
    · rfl
theorem bind_leaves {Q α β : Type} {R : Q → Type} {q : Coin.Prog Q R α} {n} {T : α → Prop} (h : Cost q n T) {f f' : α → Coin.Prog Q R β}
    (e : ∀ a, T a → f a = f' a) : q >>= f = q >>= f' := by
  induction q generalizing n with
  | ret a => exact e a h
  | coin c k ih => exact congrArg (Prog.coin c) (funext fun b => ih b (h b (by simp)))
  | ask x k ih => exact congrArg (Coin.Prog.ask x) (funext fun r => ih r (h.2 r))
variable {p} {u : Public} {H : Bytes → Common.Out}
theorem play_dead {τ τ' υ π} {m : Rec L} {σ : State ℕ (V L)} {pid x} (hx : σ.running pid = some x) :
    (∀ s b k N, x.joinedAt s = none → p.play u H τ τ' υ π m (.loc pid (.deal (.deal s b k N))) σ = none) ∧
    ∀ a : Calc ℕ (V L), x.joinedAt a.sid = none → p.play u H τ τ' υ π m (.loc pid (.arith a)) σ = none := by
  refine ⟨fun s b k N e => ?_, fun a e => ?_⟩ <;> rw [play_act, hx]
  · exact congrArg (Option.map _) (deal_dead _ _ ((p.own u τ τ' υ π (p.circuit u H)).auth σ) _ _ _ _ _ e)
  · exact congrArg (Option.map _) (calc_dead _ _ ((p.own u τ τ' υ π (p.circuit u H)).auth σ) _ a e)
def Early (a : Act ℕ (V L)) : Prop := ∃ pid s, a = .loc pid (.join s) ∨ ∃ st, a = .loc pid (.arith (.toKings s st)) ∨
  a = .loc pid (.arith (.showPts s st))
theorem move_early {a} (he : Early a) (τ ς step σ) : p.move τ ς step a σ = (step a σ).filter fun σ' => p.Capped σ' := by
  obtain ⟨pid, s, rfl | ⟨st, rfl | rfl⟩⟩ := he <;> rfl
theorem play_join (τ τ' υ π) (m m' : Rec L) (pid s σ) :
    p.play u H τ τ' υ π m (.loc pid (.join s)) σ = p.play u H τ τ' υ π m' (.loc pid (.join s)) σ := by
  rw [play_act, play_act]; rfl
variable {τ τ' : ((i : ι) → X i) → Place (V L) → V L} {υ : ((i : ι) → X i) → MulCall (V L) → V L}
  {ς : ((i : ι) → X i) → SaltName (V L) → ℕ} {π : ((i : ι) → X i) → PadName L → V L}
theorem Flats.open (F : Flats τ τ' υ ς π) : Flats τ τ' υ (fun t => p.open (ς t)) π :=
  ⟨F.τ, F.τ', F.υ, fun x => Rd.ite (fun _ => .const _) fun _ => F.ς x, F.π⟩
theorem positions_le {s : Sd L} (h : Ranged p s) : s.positions.length ≤ 128 := by simpa [Sid.positions] using h.2
variable (P : Parts L) (hp : p.Ok) (F : Flats τ τ' υ ς π)
local notation "𝐦" t:max m:max => Setup.move p (τ t) (ς t) (Setup.play p u H (τ t) (τ' t) (υ t) (π t) m)
include P hp F
theorem move_rd (m : Rec L) (a σ ℓ) (hσ : ∀ x ∈ σ.procs, Held (Ranged p) x) (ha : short ℓ a) :
    Rd (2 ^ 51 + 2 * ℓ) fun t => (𝐦 t m) a σ := by
  refine Rd.comp (Option.filter _) ?_
  have fill {β : Type} {pid x} (hx : σ.running pid = some x) {s} (v : _ → β) (hv : Ranged p s → Rd 128 v) (g : β → Local ℕ (V L))
      (hg : ∀ y, short ℓ (.loc pid (g y)))
      (dead : x.joinedAt s = none → ∀ t y, p.play u H (τ t) (τ' t) (υ t) (π t) m (.loc pid (g y)) σ = none) :
      Rd (2 ^ 51 + 2 * ℓ) fun t => p.play u H (τ t) (τ' t) (υ t) (π t) m (.loc pid (g (v t))) σ := by
    cases e : x.joinedAt s with
    | none => exact .of_all fun t t' => (dead e t _).trans (dead e t' _).symm
    | some y =>
      exact (Rd.app (fun t y => p.play u H (τ t) (τ' t) (υ t) (π t) m (.loc pid (g y)) σ)
        (hv ((hσ x (running_mem hx)).joined _ _ e)) fun _ => play_rd P hp F m _ σ ℓ hσ (hg _)).mono (by omega)
  rcases resolve_cases p σ a with ⟨pid, s, b, k, N, rfl⟩ | ⟨pid, s, st, z, rfl⟩ | h
  · show Rd _ fun t => ((σ.running pid).map fun x => Act.loc pid (.deal (.deal s b (keys (τ t) s b (positionOf x s)) N))).bind _
    cases hx : σ.running pid with
    | none => exact .const _
    | some x =>
      exact fill hx (fun t => keys (τ t) s b (positionOf x s)) (fun h => Rd.map (k := 128) (n := 1) (fun l _ => (F.τ (.key s b (positionOf x s) l)).comp
        fun v => (List.range (s.f + 1)).map fun i => diag (nth v i)) (positions_le h))
        (fun y => .deal (.deal s b y N)) (fun _ => rfl) fun e _ _ => (play_dead hx).1 _ _ _ _ e
  · show Rd _ fun t => ((σ.running pid).map fun x =>
      Act.loc pid (.arith (.mulSend s st (s.positions.map fun k => ς t (s, st, positionOf x s, k))))).bind _
    cases hx : σ.running pid with
    | none => exact .const _
    | some x =>
      exact fill hx (fun t => s.positions.map fun k => ς t (s, st, positionOf x s, k)) (fun h => Rd.map (k := 128) (n := 1) (fun l _ => F.ς _) (positions_le h))
        (fun y => .arith (.mulSend s st y)) (fun _ => rfl) fun e _ _ => (play_dead hx).2 _ e
  · simp only [h]
    exact Rd.bind₀ fun a' e => (play_rd P hp F m a' σ ℓ hσ (resolve_short p ha e)).mono (by omega)
theorem early_rd {a} (he : Early a) (σ ℓ) (hσ : ∀ x ∈ σ.procs, Held (Ranged p) x) (ha : short ℓ a) :
    Rd (2 ^ 51 + 2 * ℓ) fun t (m : Rec L) => (𝐦 t m) a σ := by
  have step (pid) (c : Calc ℕ (V L)) (hc : ∃ s st, c = .toKings s st ∨ c = .showPts s st) :
      Rd (2 ^ 51 + 2 * ℓ) fun t (m : Rec L) => p.play u H (τ t) (τ' t) (υ t) (π t) m (.loc pid (.arith c)) σ := by
    obtain ⟨s, st, hc⟩ := hc
    cases hx : σ.running pid with
    | none => simp only [play_act, hx, Option.bind_none]; exact .const _
    | some x =>
      cases e : x.joinedAt c.sid with
      | none => exact .of_all fun t t' => funext fun m => ((play_dead hx).2 c e).trans ((play_dead hx).2 c e).symm
      | some y =>
        have hh := hσ x (running_mem hx)
        refine ((mine_rd P hp F (u := u) (H := H) x c.sid (hh.joined _ _ e)).mono (by omega)).factor fun t t' k => funext fun m => ?_
        simp only [play_act, hx, Option.bind_some, own_auth P hp F, forAct_arith P hp F, k]
        exact congrArg (Option.map _) ((moved_rd P hp F m _ _ x pid c _ _ hh).2 s st hc t t')
  simp only [move_early he]
  obtain ⟨pid, s, rfl | ⟨st, rfl | rfl⟩⟩ := he
  · simp only [fun t m => play_join (p := p) (u := u) (H := H) (τ t) (τ' t) (υ t) (π t) m Ideal.start pid s σ]
    exact ((play_rd P hp F Ideal.start _ σ ℓ hσ ha).mono (m := 2 ^ 51 + 2 * ℓ) (by omega)).comp fun y (_ : Rec L) => y.filter fun σ' => p.Capped σ'
  · exact (step pid _ ⟨s, st, .inl rfl⟩).comp fun f m => (f m).filter fun σ' => p.Capped σ'
  · exact (step pid _ ⟨s, st, .inr rfl⟩).comp fun f m => (f m).filter fun σ' => p.Capped σ'
end Gyre.Async.Quantum.Lazy
