import NilasRoot.Statement.Thresholds
import NilasRoot.Witness.Forged
import NilasRoot.Witness.Nilas
/-! # The limit of the claim on several thresholds

In a game of threshold 3, an honest party vouches on request for the adversary's key on a list of threshold 2. The root
certifies it, a signature under it is accepted, and neither part of the win holds. At the game's own threshold the
request is refused. -/
noncomputable section
namespace NilasRoot.Mixed
open Classical Function Common ShortLived.Witness
open Nilas (Params Vouch vouchContext)

theorem fixed_via {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q') → R' x) (h : (x : Q) → Prog Q' R' (R x))
    (g' : (x : Q) → R x) (e : ∀ x, fixed g (h x) = .pure (g' x)) (p : Prog Q R α) : fixed g (p.via h) = fixed g' p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask x k ih => exact (fixed_bind g (h x) _).trans (by rw [e, PMF.pure_bind]; exact ih _)
/-- A vouch for a signer set of another size is no reserved string. -/
theorem free_vouch (T : ℕ) (v : Vouch) (h : v.S.length ≠ T) (h1 : v.S.length < 256) (h2 : T < 256) :
    ¬ Nilas.Reserved T vouchContext v.bytes := by
  rintro ⟨-, u, e, b⟩
  simp only [Vouch.bytes, List.append_assoc] at b
  obtain ⟨-, b⟩ := List.append_inj b (by simp)
  obtain ⟨b, -⟩ := List.append_inj b (by simp [Nilas.le])
  have := congrFun (List.ofFn_injective b) 0
  simp [Fin.ext_iff, e] at this
  omega

/-- A toy identity scheme whose signature is the message. The adversary below uses only what the honest party gives it. -/
abbrev echo : SigScheme Bytes fun _ => Out := ⟨Unit, Unit, Bytes, pure ((), ()), fun _ m => pure (some m), fun _ m s => pure (s = m)⟩
variable (P : Params)
abbrev Y := Join.plain sharedH Toy.noOracles (labelled echo.PK P.b) (Toy.twoKeys False) (mixedLeaf P echo 1) (fun _ _ _ => True)
  certContext Fields.bytes
def list : Nilas.Committee Unit := ⟨2, 2, 0, [(), ()]⟩
def vouch (a : Rho × Mat) (d : Dig) : Vouch := ⟨d, [1, 2], ⟨a.1, 0, high 0⟩, ⟨0, 0, []⟩⟩
def cert (a : Rho × Mat) (σ : Bytes) : Vouched echo := ⟨list, [1, 2], a.1, high 0, ⟨0, 0, []⟩, [σ, σ]⟩
def fields (a : Rho × Mat) (d : Dig) : Fields := ⟨d, a.1, high 0, ⟨0, 0, []⟩, by decide⟩
def string (a : Rho × Mat) (d : Dig) : Bytes := formatted certContext (fields a d).bytes
/-- Gets the honest party's vouch for the zero key by the move other, has the root certify it, and signs. -/
def plays : (Y P).game.Adversary (Output (Y P) × Vouched echo) := fun i => let a := i.2.1
  .ask (.inl (.inr (.inr ⟨.list list, nofun⟩))) fun d =>
  .ask (.inr (.leaf ⟨.other 0 vouchContext (vouch a d).bytes, nofun⟩)) fun σ => let c := cert a ((σ : Option Bytes).getD [])
  .ask (.inr (.approve (true, string a d) c)) fun _ =>
  .ask (.inl (.inl (PK.of a 0).encode)) fun tr => .ask (.inl (.inl (take 64 tr ++ Nilas.formatted [] []))) fun mu =>
  .ask (.inl (.inl (take 64 mu ++ w1Encode 0))) fun o =>
  .ret (⟨true, string a d, (), ⟨a.2, 0, [], [], [⟨take 48 o, 0, fun _ => false⟩]⟩⟩, c)
instance (z) : Countable ((Y P).all.V z) := by
  rcases z with z | z | ⟨z, _⟩
  · infer_instance
  · exact z.elim
  · exact Nilas.Witness.instCountableAns z
/-- In a game of threshold 3: accepted and certified for sure, with one signature, no corruption and no Reveal, while the
honest party sits on the list. Neither part of the win holds. -/
theorem uncounted (h : P.T = 3) : (Y P).game.adv (fun o => accepted (fun o' s => Certified o' s ∧ ¬ Forged o.2 o' s ∧
    o'.signed.sigs.length = 1 ∧ s.2.2.2.corrupt = [] ∧ s.2.2.2.log = [] ∧ s.2.2.2.keys = [((), ())]) o.1) (plays P) = 1 := by
  rw [Challenger.adv, Toy.pr_of]
  refine sure _ fun g => ?_
  have r (a d) : (Y P).read (string a d) = some (fields a d) :=
    (plainFormat _ _ _ _ (mixedLeaf P echo 1) _ _ _ bytes_injective fun c : Vouched echo =>
      noDraw_check { P with T := c.L.t } echo (fun _ _ _ => trivial) c).parses (true, []) _ _ rfl
  have ok : (⟨2, 2, 0, [(), ()]⟩ : Nilas.Committee Unit).Ok := by unfold Nilas.Committee.Ok; decide
  have fr (a d) : ¬ Nilas.Reserved 3 vouchContext (vouch a d).bytes := free_vouch _ _ (by simp [vouch]) (by simp [vouch]) (by decide)
  have c : vouchContext.length ≤ 255 := by decide
  have sig (a : Rho × Mat) (d) : fixed g (onLeaf (Y := Y P) ((testSigned P echo a (fields a d)
      ⟨a.2, 0, [], [], [zeroAt (fun x => g (.inl x)) a (Nilas.formatted [] [])]⟩).via place)) = .pure True := by
    let g₁ : (x : (sharedH.sum (labelled Unit P.b)).Z) → (sharedH.sum (labelled Unit P.b)).V x :=
      fun | .inl z => g (.inl z) | .inr z => g (.inr (.inr z))
    let g₂ : (x : Nilas.Point Unit P.b) → x.Ans := fun x => value x (g₁ (spot x))
    rw [onLeaf, fixed_via g _ g₁ (by rintro (_ | _) <;> rfl), fixed_via g₁ _ g₂ (fun x => by cases x <;> rfl)]
    have e : ∀ x, fixed g₂ (Nilas.hashH x : Nilas.Code Unit P.b Out) = .pure (g (.inl x)) := fun _ => rfl
    have k : Fields.key (fields a d) a ⟨a.2, 0, [], [], [zeroAt (fun x => g (.inl x)) a (Nilas.formatted [] [])]⟩ = PK.of a 0 := by
      simp [Fields.key, PK.of, fields]
    rw [testSigned, k, fixed_bind, Nilas.Witness.fixed_all g₂ (fun x hx => by
      rw [List.mem_singleton.1 hx]; exact accepts_zero e a _), PMF.pure_bind, fixed_pure]
    congr 1
    simp [fields]
  dsimp only at r
  simp only [zeroAt, muAt, onLeaf, call] at sig
  have e (a : Rho × Mat) (d) : formatted certContext (Fields.bytes ⟨d, a.1, high 0, ⟨0, 0, []⟩, by decide⟩) = string a d := rfl
  have fb {α β : Type} (p : (Y P).all.Code α) (f : α → (Y P).all.Code β) : fixed g (p.bind f) = (fixed g p).bind fun a => fixed g (f a) := fixed_bind g p f
  simp [-PMF.bind_apply, plays, Challenger.answer, desk, approves, both, onRoot, onLeaf, accepted,
    Certified, Root.asked, Forged, Pass.For, Ladder.bind_def, Ladder.map_def, Ladder.pure_def, call, sample, Prog.bind, Prog.serve, Prog.via, fixed, start,
    each, testVouches, h, ok, place, ownCall, Nilas.G, Nilas.onH, cert, list, Nilas.Committee.key, List.mapM_cons,
    Nilas.host, Nilas.signBy, Nilas.signing, c, fr]
  simp [-PMF.bind_apply, vouch, e, fb, Prog.via, Prog.bind, Prog.serve, fixed, both, onRoot]
  refine (congrArg (PMF.bind _) (funext fun b => ?_)).trans (PMF.bind_const _ (PMF.pure True))
  erw [fixed_pure, PMF.pure_bind, r]
  simp only [Option.elim]
  erw [fb, sig]
  simp [fixed]
/-- Control: at the game's threshold an honest party refuses the same request. -/
theorem refused (P : Params) (I : SigScheme Bytes fun _ => Out) (a) (g : Nilas.State P I) (p k) (v : Vouch)
    (hk : g.keys[p]? = some k) (h : v.S.length = P.T) :
    Nilas.host P I a (.other p vouchContext v.bytes) g = pure (none, g) := by
  simp only [Nilas.host, hk]
  rw [if_neg fun x => x.2.2 ⟨rfl, v, h, rfl⟩]
end NilasRoot.Mixed
