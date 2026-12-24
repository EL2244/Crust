import Sylvanite.Proof.Math.Final.Local
import Sylvanite.Spec.Final.Lazy
import Sylvanite.Proof.Math.Sampler.Uniform
import Sylvanite.Proof.Math.Ring.Params
import Sylvanite.Proof.Math.Hash
import Sylvanite.Proof.Math.Pack
import Sylvanite.Proof.Math.Nizk.Defs
import Sylvanite.Proof.Math.PkCert.Key
/-! In every game, queries that the scheme avoids may be answered by the adversary itself. -/
open ENNReal
namespace Sylvanite.Final
open Sylvanite.Comp hiding pure
open Model
variable {Q : Type} {R : Q → Type} {Sp : Q → Prop} [DecidablePred Sp] {Leak G G' σ σ' α β γ : Type}
  {RG : G → Type} {RG' : G' → Type}

namespace Scheme
variable (Sp) in
/-- No program of the scheme asks a query in `Sp`. -/
structure Avoids (S : Scheme Q R Leak) : Prop where
  derive : ∀ m l, Off Sp (S.derive m l)
  keyGen : ∀ s, Off Sp (S.keyGen s)
  blindEval : ∀ k t r, Off Sp (S.blindEval k t r)
  evaluate : ∀ k t x, Off Sp (S.evaluate k t x)
  verify : ∀ k t x y, Off Sp (S.verify k t x y)
  upkeep : ∀ k, Off Sp (S.upkeep k)
  validate : ∀ pk r, Off Sp (S.validate pk r)
  shorten : ∀ pk, Off Sp (S.shorten pk)
  stored : ∀ sh r, Off Sp (S.stored sh r)
  blind : ∀ k t xs, Off Sp (S.blind k t xs)
  finalize : ∀ st r, Off Sp (S.finalize st r)
  fn : ∀ pk r t x, Off Sp (S.fn pk r t x)

variable {S : Scheme Q R Leak}

variable (Sp) in
structure ClientSim.Avoids (X : S.ClientSim) : Prop where
  start : ∀ k t l, Off Sp (X.start k t l)
  finish : ∀ st r, Off Sp (X.finish st r)
  fn : ∀ k d t x, Off Sp (X.fn k d t x)

variable (Sp) in
structure Last.Avoids (L : S.Last) : Prop where
  parse : ∀ q, Sp q → L.parse q = none
  name : ∀ r, Off Sp (L.name r)
  point : ∀ k t x, Off Sp (L.point k t x)
  permit : ∀ r t n, Off Sp (L.permit r t n)
  verdict : ∀ r t n m b, Off Sp (L.verdict r t n m b)

namespace Avoids
variable (h : S.Avoids Sp)
include h

theorem fresh : S.fresh.Avoids Sp := { h with derive := fun _ _ => .coin _ }

theorem simulated {X : S.ClientSim} (hX : X.Avoids Sp) (exact : Bool) :
    (S.simulated X exact).Avoids Sp :=
  { h with
    blind := fun _ _ _ => (hX.start ..).map _
    finalize := fun (a, st) r => by
      refine (hX.finish st r).bind ?_
      rintro ⟨⟨l, _ | d⟩, st⟩
      · exact .pure' _
      · exact (Off.mapM (fun _ => (hX.fn ..).map _) _).bind fun _ => .pure' _ }

theorem muted {X : S.ClientSim} (hX : X.Avoids Sp) : (S.muted X).Avoids Sp :=
  h.fresh.simulated (X := { X with fn := fun _ _ _ _ => Pure.pure none })
    ⟨hX.start, hX.finish, fun _ _ _ _ => .pure' _⟩ true

omit h in
theorem onKey (s : S.Servers) (i) (d : β) {c : S.SK → Bytes → Comp Q R β}
    (hc : ∀ a b, Off Sp (c a b)) : Off Sp (S.onKey s i d c) := by
  unfold Scheme.onKey; split
  · exact (hc ..).map _
  · exact .pure' _

theorem request (sk pk t xs) : Off Sp (S.request sk pk t xs) := by
  unfold Scheme.request
  repeat' first
    | exact Off.pure' _ | exact Off.coin _ | exact h.validate .. | exact h.blind ..
    | refine Off.map ?_ _ | refine Off.bind ?_ ?_ | intro _ | split

theorem session (sk pk t xs) : Off Sp (S.session sk pk t xs) := by
  unfold Scheme.session
  repeat' first
    | exact Off.pure' _ | exact Off.coin _ | exact h.request .. | exact h.blindEval .. | exact h.finalize ..
    | refine Off.map ?_ _ | refine Off.bind ?_ ?_ | intro _ | split

theorem newSeed (src s) : Off Sp (S.newSeed src s) := by
  unfold Scheme.newSeed
  repeat' first
    | exact Off.pure' _ | exact Off.coin _ | exact h.derive ..
    | refine Off.map ?_ _ | refine Off.bind ?_ ?_ | intro _ | split

theorem servers (q s) : Off Sp (S.servers q s) := by
  cases q <;> unfold Scheme.servers <;> dsimp only
  all_goals repeat' first
    | exact Off.pure' _ | exact Off.coin _ | exact h.newSeed .. | exact h.keyGen .. | exact h.upkeep ..
    | exact h.blindEval .. | exact h.evaluate .. | exact h.verify .. | exact h.session ..
    | exact h.request .. | exact h.finalize .. | refine onKey _ _ _ ?_
    | refine Off.map ?_ _ | refine Off.bind ?_ ?_ | intro _ | split

theorem clients (lim q s) : Off Sp (S.clients lim q s) := by
  rcases q with (_ | _) | _ | _ <;> unfold Scheme.clients <;> dsimp only
  all_goals repeat' first
    | exact Off.pure' _ | exact Off.coin _ | exact h.validate .. | exact h.stored .. | exact h.blind .. | exact h.finalize ..
    | refine Off.map ?_ _ | refine Off.bind ?_ ?_ | intro _ | split

theorem victim {M : Model Q R} (q s) : OffA Sp (S.victim (M := M) q s) := by
  have c : ∀ x q s, Off Sp (S.pwClient x q s) := fun x q s => by
    cases q
    exacts [h.clients ⊤ (.load _) _, h.clients ⊤ (.start ..) _, (h.clients ⊤ (.finish ..) _).map _]
  cases q <;> unfold Scheme.victim <;> dsimp only
  all_goals (try cases s.pw) <;> repeat' first
    | exact OffA.pure _ | exact OffA.coin _ | exact OffA.call _ | exact (c ..).hon.alone
    | refine OffA.map ?_ _

theorem simCall {L : S.Last} (hL : L.Avoids Sp) {X : S.ClientSim} (hX : X.Avoids Sp) (q s) :
    Off Sp (S.simCall L X q s) := by
  have r : ∀ q s, Off Sp (S.relay X q s) := fun q s => by
    unfold relay; exact ((h.muted hX).servers q s.srv).map _
  have n : ∀ k, Off Sp (S.nameOf L k) := fun k => by
    cases k
    exacts [.pure' _, (hL.name _).map _]
  cases q <;> unfold Scheme.simCall <;> dsimp only
  all_goals repeat' first
    | exact Off.pure' _ | exact Off.coin _ | exact r .. | exact n _ | exact hL.permit .. | exact hL.verdict ..
    | refine onKey _ _ _ ?_
    | refine Off.map ?_ _ | refine Off.bind ?_ ?_ | intro _

end Avoids

theorem off_limited (b p f) : Off Sp (S.limited (Q' := Q) (R' := R) b p f) := by
  unfold limited
  repeat' first
    | exact Off.pure' _ | exact Off.coin _ 
    | refine Off.map ?_ _ | refine Off.bind ?_ ?_ | intro _ | split

end Scheme

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

theorem run_serve_own {h : ∀ q, σ → Comp Q R (RG q × σ)} (hh : ∀ q s, Off Sp (h q s))
    (A : (rom Q R).Adv G RG α) (s : σ) {f : α × σ → (rom Q R).Prog β} (hf : ∀ a, OffP Sp (f a)) :
    (rom Q R).run (serve h (own Sp A) s >>= f) = (rom Q R).run (serve h A s >>= f) := by
  simp only [serve_eq_drive]
  exact run_drive_own (fun q s => (hh q s).hon) A s hf

theorem run_serve_own' {h : ∀ q, σ → Comp Q R (RG q × σ)} (hh : ∀ q s, Off Sp (h q s))
    (A : (rom Q R).Adv G RG α) (s : σ) (f : α × σ → β) :
    (rom Q R).run (f <$> serve h (own Sp A) s) = (rom Q R).run (f <$> serve h A s) :=
  run_serve_own hh A s (f := fun a => Pure.pure (f a)) fun _ => .pure _

theorem run_wrap_own {h : ∀ q, σ' → Comp Q R (RG' q × σ')} (hh : ∀ q s, Off Sp (h q s))
    {k : ∀ q, σ → (rom Q R).Adv G' RG' (RG q × σ)} (hk : ∀ q s, OffA Sp (k q s))
    (A : (rom Q R).Adv G RG α) (s : σ) (s' : σ') {f : α × σ → (rom Q R).Adv G' RG' β}
    (hf : ∀ a, OffA Sp (f a)) :
    (rom Q R).run (Prod.fst <$> serve h (wrap k (own Sp A) s >>= f) s') =
      (rom Q R).run (Prod.fst <$> serve h (wrap k A s >>= f) s') := by
  simp only [serve_bind, serve_wrap, bind_map_left, map_bind]
  exact run_drive_own (fun q s => ((hk q _).drive (fun q s => (hh q s).hon) _).map _) A _
    fun _ => ((hf _).serve hh _).map _

namespace Scheme.Avoids
variable {S : Scheme Q R Leak} (h : S.Avoids Sp)
include h

theorem real_own (A : (rom Q R).Adv Srv (Srv.Ans Leak) α) : S.real (own Sp A) = S.real A :=
  run_serve_own' h.servers A _ _

theorem omuAdv_own (A : (rom Q R).Adv Srv (Srv.Ans Leak) Forgery) :
    S.omuAdv (own Sp A) = S.omuAdv A :=
  congrFun (congrArg DFunLike.coe (run_wrap_own h.servers (fun q _ => (OffA.call q).map _) A _ _ (by
    rintro ⟨f, b⟩
    dsimp only; split
    · exact .every (List.forall_mem_map.2 fun _ _ => (OffA.call _).map _)
    · exact .pure _))) true

theorem pwAdv_own (g p) (A : (rom Q R).Adv Pw (Pw.Ans Leak) Bytes) :
    S.pwAdv g p (own Sp A) = S.pwAdv g p A :=
  congrFun (congrArg DFunLike.coe (run_wrap_own h.servers h.victim A _ _ fun _ => .pure _)) true

variable {L : S.Last} (hL : L.Avoids Sp)
include hL

theorem ideal_own {X : S.ClientSim} (hX : X.Avoids Sp) (A : (rom Q R).Adv Srv (Srv.Ans Leak) α) :
    S.ideal (S.simulator L X) (own Sp A) = S.ideal (S.simulator L X) A := by
  have c : ∀ b q s, OffP Sp (S.simStep (S.simulator (M := rom Q R) L X) b (.inr q) s) :=
    fun b q s => ((h.simCall hL hX ..).hon.alone.serve (off_limited b) _).map _
  refine Passes.run_own ⟨fun b s hb => ?_, fun b s hb => ?_, fun q s => ?_⟩ A _
    (f := fun a => Pure.pure a.1) fun _ => .pure _
  · simp [idealStep, simStep, simulator, simHash, hL.parse b hb]; rfl
  · refine ((OffA.serve (OffA.map ?_ _) (off_limited _) _).map _).map _
    unfold simHash
    repeat' first
    | exact OffA.pure _ | exact OffA.coin _ | exact OffA.call _ | exact (Off.ask hb).hon.alone | exact (hL.point ..).hon.alone
    | refine OffA.map ?_ _ | refine OffA.bind ?_ ?_ | intro _ | split
  · refine OffP.map ?_ _
    cases q <;> unfold idealCall <;> dsimp only
    all_goals repeat' first
      | exact OffP.pure _ | exact OffP.coin _ | exact c ..
      | refine OffP.map ?_ _ | refine OffP.bind ?_ ?_ | intro _ | split

end Scheme.Avoids

/-! ### Change of oracle -/
section lower
variable {Q' : Type} {R' : Q' → Type} {Sp' : Q' → Prop} [DecidablePred Sp']
  {ι : ∀ q, Comp Q R (R' q)} (hι : ∀ q, (ι q).Cost (wSet Sp) (wSet Sp' q))
include hι
omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

theorem Off.subst {c : Comp Q' R' α} (h : Off Sp' c) : Off Sp (c.subst ι) := Cost.subst hι h

theorem Scheme.Avoids.lower {S : Scheme Q' R' Leak} (h : S.Avoids Sp') : (S.lower ι).Avoids Sp :=
  ⟨fun _ _ => (h.derive ..).subst hι, fun _ => (h.keyGen _).subst hι,
    fun _ _ _ => (h.blindEval ..).subst hι, fun _ _ _ => (h.evaluate ..).subst hι,
    fun _ _ _ _ => (h.verify ..).subst hι, fun _ => (h.upkeep _).subst hι,
    fun _ _ => (h.validate ..).subst hι, fun _ => (h.shorten _).subst hι,
    fun _ _ => (h.stored ..).subst hι, fun _ _ _ => (h.blind ..).subst hι,
    fun _ _ => (h.finalize ..).subst hι, fun _ _ _ _ => (h.fn ..).subst hι⟩

theorem Scheme.ClientSim.Avoids.lower {S : Scheme Q' R' Leak} {X : S.ClientSim} (h : X.Avoids Sp') :
    (X.lower ι).Avoids Sp :=
  ⟨fun _ _ _ => (h.start ..).subst hι, fun _ _ => (h.finish ..).subst hι,
    fun _ _ _ _ => (h.fn ..).subst hι⟩
end lower

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem Scheme.Last.Avoids.left {Q₁ : Type} {R₁ : Q₁ → Type} {Sp' : Q ⊕ Q₁ → Prop}
    [DecidablePred Sp'] {ι : ∀ q, Comp Q R (SumR R R₁ q)}
    (hι : ∀ q, (ι q).Cost (wSet Sp) (wSet Sp' q)) (hs : ∀ q, Sp q → Sp' (.inl q))
    {S : Scheme (Q ⊕ Q₁) (SumR R R₁) Leak} {L : S.Last} (h : L.Avoids Sp') : (L.left ι).Avoids Sp :=
  ⟨fun q hq => h.parse _ (hs q hq), fun _ => (h.name _).subst hι,
    fun _ _ _ => ((h.point ..).subst hι).map _, fun _ _ _ => (h.permit ..).subst hι,
    fun _ _ _ _ _ => (h.verdict ..).subst hι⟩

end Sylvanite.Final
