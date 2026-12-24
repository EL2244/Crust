import Sylvanite.Proof.Math.Final.LazySame
import Sylvanite.Proof.Math.Final.LocalLazy
import Sylvanite.Proof.Math.Final.TransferFamily
import Sylvanite.Proof.Math.Final.TransferVia
import Sylvanite.Proof.Math.Final.WorldIdeal
import Sylvanite.Spec.Final.Claims
/-! The games and the ideal worlds do not depend on how stable programs read their queries. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme
open Sylvanite.Comp hiding pure

namespace Scheme
variable {Q : Type} {R : Q → Type} {Leak : Type} {H H' : ∀ q, R q} {S : Scheme Q R Leak}

namespace Stable
variable (h : S.Stable H H')
include h

theorem simulated {X : S.ClientSim} (hX : X.Stable H H') (b : Bool) :
    (S.simulated X b).Stable H H' :=
  { h with
    blind := fun _ _ _ => (hX.start ..).map _
    finalize := fun (a, st) r => by
      refine (hX.finish st r).bind ?_
      rintro ⟨⟨l, _ | d⟩, st⟩
      · exact .pure _
      · exact (SameLaw.mapM fun _ => (hX.fn ..).map _).bind fun _ => .pure _ }

theorem muted {X : S.ClientSim} (hX : X.Stable H H') : (S.muted X).Stable H H' :=
  simulated (S := S.fresh) { h with derive := fun _ _ => .coin _ }
    (X := { X with fn := fun _ _ _ _ => pure none }) ⟨hX.start, hX.finish, fun _ _ _ _ => .pure _⟩ true

omit h in
theorem onKey {β} (s : S.Servers) (i) (d : β) {c : S.SK → Bytes → Comp Q R β}
    (hc : ∀ a b, SameLaw H H' (c a b)) : SameLaw H H' (S.onKey s i d c) := by
  unfold Scheme.onKey; split
  · exact (hc ..).map _
  · exact .pure _

theorem request (sk pk t xs) : SameLaw H H' (S.request sk pk t xs) := by
  unfold Scheme.request
  repeat' first
    | exact SameLaw.pure _ | exact h.validate .. | exact h.blind ..
    | refine SameLaw.map ?_ _ | refine SameLaw.bind ?_ ?_ | intro _ | split

theorem session (sk pk t xs) : SameLaw H H' (S.session sk pk t xs) := by
  unfold Scheme.session
  repeat' first
    | exact SameLaw.pure _ | exact h.request .. | exact h.blindEval .. | exact h.finalize ..
    | refine SameLaw.map ?_ _ | refine SameLaw.bind ?_ ?_ | intro _ | split

theorem newSeed (src s) : SameLaw H H' (S.newSeed src s) := by
  unfold Scheme.newSeed
  repeat' first
    | exact SameLaw.pure _ | exact SameLaw.coin _ | exact h.derive ..
    | refine SameLaw.map ?_ _ | refine SameLaw.bind ?_ ?_ | intro _ | split

theorem servers (q s) : SameLaw H H' (S.servers q s) := by
  cases q <;> unfold Scheme.servers <;> dsimp only
  all_goals repeat' first
    | exact SameLaw.pure _ | exact h.newSeed .. | exact h.keyGen .. | exact h.upkeep ..
    | exact h.blindEval .. | exact h.evaluate .. | exact h.verify .. | exact h.session ..
    | exact h.request .. | exact h.finalize .. | refine onKey _ _ _ ?_
    | refine SameLaw.map ?_ _ | refine SameLaw.bind ?_ ?_ | intro _ | split

end Stable
end Scheme

section Twin
variable {Q : Type} {R : Q → Type} (O : ∀ q, R q) {α β α' β' : Type}

/-- The results of the two programs under `O` are related. -/
structure Twin (r : α → β → Prop) (c : Comp Q R α) (c' : Comp Q R β) : Prop where
  lift : Lift r 0 (c.eval O) (c'.eval O)

variable {O} {r : α → β → Prop} {r' : α' → β' → Prop} {c : Comp Q R α} {c' : Comp Q R β}

theorem Twin.pure {a b} (h : r a b) : Twin O r (Pure.pure a) (Pure.pure b) := ⟨Lift.pure h⟩
theorem Twin.of_eq {c c' : Comp Q R α} (e : c.eval O = c'.eval O) : Twin O Eq c c' := ⟨Lift.of_eq e⟩
theorem Twin.bind {f : α → Comp Q R α'} {f' : β → Comp Q R β'} (h : Twin O r c c')
    (hf : ∀ a b, r a b → Twin O r' (f a) (f' b)) : Twin O r' (c >>= f) (c' >>= f') := by
  constructor; rw [eval_bind, eval_bind]; exact Lift.bind0 h.lift fun a _ b e => (hf a b e).lift
theorem Twin.map {u : α → α'} {v : β → β'} (h : Twin O r c c')
    (e : ∀ a b, r a b → r' (u a) (v b)) : Twin O r' (u <$> c) (v <$> c') :=
  h.bind fun a b x => .pure (e a b x)

theorem eval_every_map_append {ι : Type} {l : List ι} {c c' : ι → Comp Q R Bool} {cs}
    (h : ∀ i, (c i).eval O = (c' i).eval O) :
    (every (l.map c ++ cs)).eval O = (every (l.map c' ++ cs)).eval O := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.cons_append, every_cons, eval_bind, h, ih]
end Twin

theorem ideal_eq_serve {Q R Leak α} (S : Scheme Q R Leak) (L X) {M : Model Q R}
    (A : M.Adv Srv (Srv.Ans Leak) α) : S.ideal (S.simulator L X) A =
      M.run (Prod.fst <$> serve (S.idealW L X) (expose A) ({}, {}, {})) :=
  congrArg (fun c => M.run (Prod.fst <$> c)) (S.ideal_serve L X A _)

section Lower
variable {Q Q₁ : Type} {R : Q → Type} {R₁ : Q₁ → Type} {Leak α : Type}
  {S : Scheme (Q ⊕ Q₁) (SumR R R₁) Leak} {L : S.Last} {X : S.ClientSim}
  {ι ι' : ∀ q, Comp Q R (SumR R R₁ q)}

theorem muted_lower (ι : ∀ q, Comp Q R (SumR R R₁ q)) (q s) :
    ((S.lower ι).muted (X.lower ι)).servers q s = ((S.muted X).servers q s).subst ι := by
  have e : ((S.lower ι).muted (X.lower ι)).servers q = ((S.muted X).lower ι).servers q :=
    eq_of_heq (congr_arg_heq (fun T : Scheme Q R Leak => T.servers q) (simulated_lower ι S.fresh
      { X with fn := fun _ _ _ _ => pure none } true))
  exact (congrFun e s).trans (lower_servers ι (S.muted X) q s).symm

/-- Equal answers, servers, responses, names and ideal functions. -/
def SameState {γ} (o : γ × (S.lower ι).Played (X.lower ι) × Fn)
    (o' : γ × (S.lower ι').Played (X.lower ι') × Fn) : Prop :=
  o.1 = o'.1 ∧ o.2.1.srv = o'.2.1.srv ∧ o.2.1.resp = o'.2.1.resp ∧ o.2.1.names = o'.2.1.names ∧
    o.2.2 = o'.2.2

section
variable {O : ∀ q, R q} {H H'} (hι : ∀ q, (ι q).eval O = PMF.pure (H q))
  (hι' : ∀ q, (ι' q).eval O = PMF.pure (H' q)) (hS : S.Stable H H') (hX : X.Stable H H')
  (hL : L.Stable H H')
include hι hι' hS hX hL

theorem twin_simH (q s r n f) : Twin O SameState
    ((S.lower ι).simH (L.left ι) (X.lower ι) q (⟨s, r, n⟩, f))
    ((S.lower ι').simH (L.left ι') (X.lower ι') q (⟨s, r, n⟩, f)) := by
  have rl : ∀ q, Twin O (fun o o' => o.1 = o'.1 ∧ o.2.srv = o'.2.srv ∧ o.2.resp = o'.2.resp ∧
      o.2.names = o'.2.names) ((S.lower ι).relay (X.lower ι) q ⟨s, r, n⟩)
      ((S.lower ι').relay (X.lower ι') q ⟨s, r, n⟩) := fun q =>
    (Twin.of_eq ((congrArg _ (muted_lower ι q s)).trans ((((hS.muted hX).servers q s).subst hι hι').trans
      (congrArg _ (muted_lower ι' q s)).symm))).map (by rintro _ _ rfl; exact ⟨rfl, rfl, rfl, rfl⟩)
  refine Twin.map (r := fun o o' => o.1 = o'.1 ∧ o.2.srv = o'.2.srv ∧ o.2.resp = o'.2.resp ∧
    o.2.names = o'.2.names) ?_ fun _ _ e => ⟨e.1, e.2.1, e.2.2.1, e.2.2.2, rfl⟩
  cases q with
  | key src =>
    refine (rl _).bind ?_
    rintro ⟨⟨l, k⟩, _, _, _⟩ ⟨_, _, _, _⟩ ⟨rfl, rfl, rfl, rfl⟩
    refine Twin.map (r := Eq) ?_ (by rintro _ _ rfl; exact ⟨rfl, rfl, rfl, rfl⟩)
    cases k
    · exact .pure rfl
    · exact (Twin.of_eq ((hL.name _).subst hι hι')).map fun _ _ => congrArg some
  | accept i t q =>
    exact (rl _).map (by rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩)
  | session i t q =>
    exact (rl _).map (by rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩)
  | respond => exact .pure ⟨rfl, rfl, rfl, rfl⟩
  | permit i t len =>
    refine Twin.map (r := fun o o' => o.1 = o'.1) ?_ fun _ _ e => ⟨e, rfl, rfl, rfl⟩
    obtain ⟨keys, _, _, _⟩ := s
    simp only [onKey]
    split <;> rename_i a <;> split <;> rename_i b
    · cases a.symm.trans b
      refine Twin.map (r := Eq) ?_ fun _ _ e => e
      exact (Twin.of_eq ((hL.permit ..).subst hι hι')).map (by rintro _ _ rfl; rfl)
    · exact (b _ a).elim
    · exact (a _ b).elim
    · exact .pure rfl
  | verdict i t len m b =>
    refine Twin.map (r := fun o o' => o.1 = o'.1) ?_ fun _ _ e => ⟨e, rfl, rfl, rfl⟩
    obtain ⟨keys, _, _, _⟩ := s
    simp only [onKey]
    split <;> rename_i a <;> split <;> rename_i b
    · cases a.symm.trans b
      refine Twin.map (r := Eq) ?_ fun _ _ e => e
      exact (Twin.of_eq ((hL.verdict ..).subst hι hι')).map (by rintro _ _ rfl; rfl)
    · exact (b _ a).elim
    · exact (a _ b).elim
    · exact .pure rfl
  | corrupt i => exact rl (.corrupt i)
  | upkeep i => exact rl (.upkeep i)
  | start i t l => exact rl (.start i t (blanks l))
  | finish j p => exact rl (.finish j p)

theorem twin_idealH (q s r n f) : Twin O SameState
    ((S.lower ι).idealH (L.left ι) (X.lower ι) q (⟨s, r, n⟩, f))
    ((S.lower ι').idealH (L.left ι') (X.lower ι') q (⟨s, r, n⟩, f)) := by
  have k := twin_simH hι hι' hS hX hL
  cases q with
  | eval i t q =>
    refine (k ..).bind ?_
    rintro ⟨o, ⟨_, _, _⟩, _⟩ ⟨_, ⟨_, _, _⟩, _⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
    dsimp only; split
    · exact .pure ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact (k ..).map fun _ _ e => ⟨congrArg (fun a => (o.1, some a)) e.1, e.2⟩
  | value i t x =>
    refine (k ..).bind ?_
    rintro ⟨o, ⟨_, _, _⟩, _⟩ ⟨_, ⟨_, _, _⟩, _⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
    dsimp only; split
    · exact .pure ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact (Twin.of_eq rfl).map (by rintro _ _ rfl; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
  | check i t x y =>
    refine (k ..).bind ?_
    rintro ⟨o, ⟨_, _, _⟩, _⟩ ⟨_, ⟨_, _, _⟩, _⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
    refine (Twin.of_eq rfl).bind ?_
    rintro a _ rfl
    exact (k ..).map fun _ _ e => ⟨congrArg (·, _) e.1, e.2⟩
  | session i t xs b =>
    refine (k ..).bind ?_
    rintro ⟨o, ⟨_, _, _⟩, _⟩ ⟨_, ⟨_, _, _⟩, _⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
    dsimp only; split
    · exact .pure ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rw [rands_lower, rands_lower]
      exact (Twin.of_eq rfl).map (by rintro _ _ rfl; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
  | key src => exact k (.key src) ..
  | corrupt i => exact k (.corrupt i) ..
  | upkeep i => exact k (.upkeep i) ..
  | start i t xs => exact k (.start ..) ..
  | finish j p => exact k (.finish j p) ..

omit hS hX in
theorem twin_hashH (b q s r n f) : Twin O SameState
    ((S.lower ι).hashH (L.left ι) (X.lower ι) b q (⟨s, r, n⟩, f))
    ((S.lower ι').hashH (L.left ι') (X.lower ι') b q (⟨s, r, n⟩, f)) := by
  refine (Twin.of_eq rfl).bind ?_
  rintro a _ rfl
  simp only [Last.left]
  rcases L.parse (.inl q) with _ | ⟨nm, t, x⟩
  · exact .pure ⟨rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  rw [show (S.lower ι').find s.keys n nm = (S.lower ι).find s.keys n nm from rfl]
  rcases (S.lower ι).find s.keys n nm with _ | ⟨sk, i⟩
  · exact .pure ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ((Twin.of_eq ((hL.point ..).subst hι hι')).map (r' := Eq) (by rintro _ _ rfl; rfl)).bind ?_
  rintro o _ rfl
  split
  · exact (Twin.of_eq rfl).map (by rintro _ _ rfl; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
  · exact .pure ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem twin_idealW (q s s') (h : SameState (s.1, s.2) (s'.1, s'.2)) :
    Twin O (fun o o' => o.1 = o'.1 ∧ SameState (o.2.1, o.2.2) (o'.2.1, o'.2.2))
      ((S.lower ι).idealW (L.left ι) (X.lower ι) q s)
      ((S.lower ι').idealW (L.left ι') (X.lower ι') q s') := by
  obtain ⟨b, ⟨s, r, n⟩, f⟩ := s
  obtain ⟨_, ⟨_, _, _⟩, _⟩ := s'
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  cases q with
  | inl q => exact (twin_hashH hι hι' hL b q s r n f).map fun _ _ e => ⟨e.1, rfl, e.2⟩
  | inr q =>
    refine (twin_idealH hι hι' hS hX hL q s r n f).map fun _ _ e => ⟨e.1, ?_, e.2⟩
    exact (congrArg (S.note b q) e.1 :)
end

variable {F F' : (∀ q, R q) → ∀ q, SumR R R₁ q}
  (hι : ∀ O q, (ι q).eval O = PMF.pure (F O q)) (hι' : ∀ O q, (ι' q).eval O = PMF.pure (F' O q))
  (hS : ∀ O, S.Stable (F O) (F' O)) (hX : ∀ O, X.Stable (F O) (F' O))
include hι hι' hS hX

theorem ideal_lower (hL : ∀ O, L.Stable (F O) (F' O)) {M : Model Q R} {ok} (hM : M.Pointwise ok)
    (A : M.Adv Srv (Srv.Ans Leak) α) :
    (S.lower ι).ideal ((S.lower ι).simulator (L.left ι) (X.lower ι)) A =
      (S.lower ι').ideal ((S.lower ι').simulator (L.left ι') (X.lower ι')) A := by
  refine (ideal_eq_serve _ _ _ A).trans (Eq.trans ?_ (ideal_eq_serve _ _ _ A).symm)
  refine hM.run_eq fun O _ τ e t => ?_
  have := serve_fst_eq (M := M) e t (h := (S.lower ι).idealW (L.left ι) (X.lower ι))
    (h' := (S.lower ι').idealW (L.left ι') (X.lower ι')) _
    (fun q s s' h => (twin_idealW (hι O) (hι' O) (hS O) (hX O) (hL O) q s s' h).lift) (expose A)
    (s := ({}, {}, {})) (s' := ({}, {}, {})) ⟨rfl, rfl, rfl, rfl, rfl⟩
  exact (congrArg _ (congrArg _ (serve_re (M := M) (PMF.pure t) (M.at O e t).step _ _ _).symm)).trans
    (this.trans (congrArg _ (congrArg _ (serve_re (M := M) _ _ _ _ _))))

omit hX
variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  (hd : ∀ H m l, ∃ s ∈ S.seed.support, (S.derive m l).eval H = PMF.pure s)
include hd

theorem play_same (good) :
    (S.lower ι).play good (rom Q R) = (S.lower ι').play good (rom Q R) :=
  (playMean_eq (fun O => ⟨Stable.refines (hι O) (hι O) (by constructor <;> intros <;> rfl) (hd _)⟩)
    good).symm.trans (playMean_eq (fun O => ⟨(hS O).refines (hι O) (hι' O) (hd _)⟩) good)

theorem play_lower {good : Bytes → Bytes → Comp (Q ⊕ Q₁) (SumR R R₁) Bool}
    (hg : ∀ O pk r, SameLaw (F O) (F' O) (good pk r)) :
    (S.lower ι).play (fun pk r => (good pk r).subst ι) (rom Q R) =
      (S.lower ι').play (fun pk r => (good pk r).subst ι') (rom Q R) := by
  rw [play_same hι hι' hS hd]
  simp only [play, Play.mk.injEq, true_and]
  funext A
  refine congrFun (congrArg DFunLike.coe (Pointwise.rom.run_eq fun O _ τ e t => ?_)) false
  refine (at_run_bind_hon O e t _ _).trans (Eq.trans ?_ (at_run_bind_hon O e t _ _).symm)
  congr 1; funext o
  rw [List.append_assoc, List.append_assoc]
  refine eval_every_append (eval_every_map_append fun v => ?_)
  rw [eval_map, eval_map, (hg O ..).subst (hι O) (hι' O)]

include hX in
theorem simulated_same (b lim) (A : Env (rom Q R) Leak Bool) :
    ((S.lower ι).simulated (X.lower ι) b).withClients lim A true =
      ((S.lower ι').simulated (X.lower ι') b).withClients lim A true := by
  rw [simulated_lower, simulated_lower]
  exact congrArg (·.clients lim A) (play_same hι hι' (fun O => (hS O).simulated (hX O) b) hd
    fun _ _ => pure true)

end Lower
end Sylvanite.Final
