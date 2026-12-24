import Sylvanite.Spec.Ind.Machine
import Sylvanite.Spec.Final.Claims
import Sylvanite.Proof.Math.Protocol.ConcreteSmall
/-!
Visits and marks. The games of Machine.lean look at one class at a time, and `k` classes can show `k` bits of a
lasting mark. So clients hide for whole visits, and an instance bounds the values of the leakage: of one visit,
of all visits linked, and among clients whose users did and saw the same. The numbers bound what outlasts a
stop, not what visits write and read between two stops. These definitions serve Witness/IndMarks.lean; no claim
rests on them.
-/
namespace Sylvanite.Ind
open Final Final.Model
variable {Q : Type} {R : Q → Type} {M : Model Q R} {F : Face} {Λ : Leakage F}

/-- A visit is all that happens on one anonymous connection; `V` names it, with what the host says of
it (the site). `Anon` is all that can arrive on one, and a visit takes any sequence of it. `linked`
takes all inputs, those of user and device included, but the steps of operations in which the other party knows
the client (`known`) and those that show the user's results (`mine`). Clients hide in these classes only. -/
structure Visits (Λ : Leakage F) where
  (V Anon : Type)
  [some : Nonempty V]
  on : V → Anon → F.In
  visit : V → Λ.Mode
  linked : Λ.Mode
  (known mine : F.In → Prop)
  admits : ∀ v a, ¬ known (on v a) ∧ ¬ mine (on v a) ∧ ∀ l, Λ.admits (visit v) (on v a) l
  all : ∀ i l, ¬ known i → ¬ mine i → Λ.admits linked i l
  anon : ∀ m, Λ.anon m ↔ m = linked ∨ ∃ v, m = visit v

/-- What a user knows of its client's history: the public part of a secret; its own calls and those of the device;
and how operations end, out of finitely many ways. `op` names the operation or visit of an input. -/
structure Diary (W : Visits Λ) where
  (U Op End : Type)
  [fin : Finite End]
  told : F.Secret → U
  chose : F.In → Option U
  op : F.In → Op
  ends : F.Out → Option End
  blind : ∀ v a a', chose (W.on v a) = none ∧ op (W.on v a) = op (W.on v a')

variable {W : Visits Λ} (D : Diary W)

abbrev Diary.Pages := List (D.U ⊕ D.Op × D.End)

/-- Keeps each client's diary, newest first. -/
def Diary.kept : ∀ q : Obs Λ, (ℕ → D.Pages) → M.Adv (Obs Λ) (Obs.Ans Λ) (q.Ans × (ℕ → D.Pages))
  | .step n m i, g => (fun o => (o, o.elim g fun o => Function.update g n
      ((D.ends o).toList.map (fun e => .inr (D.op i, e)) ++ (D.chose i).toList.map .inl ++ g n))) <$>
      call (RG := Obs.Ans Λ) (.step n m i)
  | .tell n u, g => (·, Function.update g n (.inl (D.told u) :: g n)) <$> call (RG := Obs.Ans Λ) (.tell n u)
  | q, g => (·, g) <$> call (RG := Obs.Ans Λ) q

open Classical in
/-- `A` names classes `ms x` and clients. It wins if their diaries agree under `part` and are `calm`, and their
leakages to these classes together take more than `k` values. -/
noncomputable def marked {X P : Type} (ms : X → List Λ.Mode) (part : D.Pages → P) (calm : X → D.Pages → Prop)
    (k : ℕ) (A : M.Adv (Obs Λ) (Obs.Ans Λ) (X × List ℕ)) : M.Adv (Obs Λ) (Obs.Ans Λ) Bool := do
  let ((x, ns), g) ← wrap D.kept A fun _ => []
  let ls ← ns.mapM fun n => (ms x).mapM fun m =>
    (fun l => (⟨m, l⟩ : Σ m, Λ.L m)) <$> call (RG := Obs.Ans Λ) (.leak n m)
  pure (decide ((∃ p, ∀ n ∈ ns, part (g n) = p ∧ calm x (g n)) ∧ k < ls.toFinset.card))

/-- A result that the program has for some answers and coins. -/
inductive Can {Q : Type} {R : Q → Type} {α : Type} : Comp Q R α → α → Prop
  | pure (a) : Can (.pure a) a
  | query (q k r a) : Can (k r) a → Can (.query q k) a
  | sample {β : Type} (p : PMF β) (k b a) : Can (k b) a → Can (.sample p k) a

variable {G G' : Type} {RG : G → Type} {RG' : G' → Type} {B : Abstract Λ}

/-- `linked` shows all that a visit shows, and neither a secret told nor a result shown brings anything hidden into
it. One call of the user ends all that is under way. -/
structure Diary.Closed (Y : Simulator M G RG B) (calm : D.Pages → Prop) : Prop where
  visit : ∀ v a a', B.get W.linked a = B.get W.linked a' → B.get (W.visit v) a = B.get (W.visit v) a'
  tell : ∀ u u' a a', D.told u = D.told u' → B.get W.linked a = B.get W.linked a' →
    B.get W.linked (B.tell u a) = B.get W.linked (B.tell u' a')
  mine : ∀ m i a a' s s' o o', W.mine i → B.get W.linked a = B.get W.linked a' →
    Can (Y.step m i (B.get m a) s) o → Can (Y.step m i (B.get m a') s') o' → D.ends o.1.1 = D.ends o'.1.1 →
    B.get W.linked (B.put m o.2.1 a) = B.get W.linked (B.put m o'.2.1 a')
  stop : ∃ i u, ¬ W.known i ∧ D.chose i = some u ∧ ∀ g (e : Option D.End),
    calm (e.toList.map (fun e => .inr (D.op i, e)) ++ .inl u :: g)

/-- Simulation, and the numbers. `setup` reads from secrets and calls how the client was set up and what its user
brings to a visit. `ahead v`: the visit has not begun. `calm`: no operation is under way. `real` and `ideal`
play programs, and `ok` counts the adversary's calls. A `known` step may write anew. A kind may have one member. -/
structure Capacity {ι P : Type} (K : Machine M G RG F) (leak : ∀ m, K.Sh → K.St → Λ.L m) (Y : Simulator M G' RG' B)
    (setup : List D.U → P) (ahead : W.V → D.Pages → Prop) (calm : D.Pages → Prop) (a b c : ℕ)
    (real : M.Adv G RG Bool → ENNReal) (ideal : M.Adv G' RG' Bool → ENNReal)
    (ok : M.Adv (Obs Λ) (Obs.Ans Λ) Bool → ι → Prop) (ε : ι → ENNReal) : Prop where
  closed : D.Closed Y calm
  obs : ∀ A x, ok A x → gap (real (K.play leak A)) (ideal (Y.play A)) ≤ ε x
  /-- One visit tells at most `a` kinds of clients apart, whatever their histories. -/
  visit : ∀ A x, let P := marked D ([W.visit ·]) (fun g => setup (g.filterMap Sum.getLeft?)) ahead a A
    ok P x → real (K.play leak P) ≤ ε x
  /-- From a calm state, all visits, linked and with anything between them that is not `known`, tell at most `b`
  kinds apart. -/
  lasting : ∀ A x,
    let P := marked D (fun _ : Unit => [W.linked]) (fun g => setup (g.filterMap Sum.getLeft?)) (fun _ => calm) b A
    ok P x → real (K.play leak P) ≤ ε x
  /-- So do the visits to come, side by side, while operations are under way. -/
  waiting : ∀ A x,
    let P := marked D (List.map W.visit) (fun g => setup (g.filterMap Sum.getLeft?))
      (fun vs g => ∀ v ∈ vs, ahead v g) b A
    ok P x → real (K.play leak P) ≤ ε x
  /-- Among clients whose users did the same and saw the same ends there are at most `c` kinds. -/
  unseen : ∀ A x, let P := marked D (fun _ : Unit => [W.linked]) id (fun _ => calm) c A
    ok P x → real (K.play leak P) ≤ ε x

end Sylvanite.Ind
