import Sylvanite.Proof.Impl.Tokens.ClientGate
import Sylvanite.Proof.Impl.Tokens.ClientMac
import Sylvanite.Proof.Impl.Tokens.WholeCost
import Sylvanite.Proof.Math.Tokens.MacQrom
import Sylvanite.Proof.Math.Final.Setting
/-!
Lemmas for the MAC terms of the token theorems with the MAC read from the random oracle: bounds on the weight of the
hash queries of the client calls, which is zero under a `Setting`.
-/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Impl.Tok.Gate
open Sylvanite.Tok Sylvanite.Tok.Client Cl Final Final.Model Final.Scheme MacRom

variable {Q : Type} {R : Q → Type} {Leak α : Type} {S : Scheme Q R Leak} {M : Model Q R} (k : Kind) (lim : ℕ∞)
  (b : Bool)

/-- The hash queries of each client call weigh at most `c`. -/
structure Each (S : Scheme Q R Leak) (u : Q → ℕ) (c : ℕ) : Prop where
  validate : ∀ pk r, (S.validate pk r).Cost u c
  stored : ∀ sh r, (S.stored sh r).Cost u c
  blind : ∀ k t xs, (S.blind k t xs).Cost u c
  finalize : ∀ st r, (S.finalize st r).Cost u c

theorem Each.clients {u c} (h : Each S u c) (lim q s) : (S.clients lim q s).Cost u c := by
  rcases q with (_ | _) | _ | _ <;> simp only [Scheme.clients]
  · exact (h.validate ..).bind (m := 0) fun _ => .pure ..
  · split; exacts [.pure .., (h.stored ..).bind (m := 0) fun _ => .pure ..]
  · split; exacts [(h.blind ..).bind (m := 0) fun _ => .pure .., .pure ..]
  · split
    · split; exacts [.pure .., (h.finalize ..).bind (m := 0) fun _ => .pure ..]
    · exact .pure ..

def wSteps : UQ → ℕ | .step .. => 1 | _ => 0

theorem tokenClients_cost {v : (M.E ⊕ Q) ⊕ Cli (List Tok.Bytes) → ℕ} {a} (ha : ∀ q, v (.inr q) ≤ a) (q w) :
    (tokenClients (M := M) (Leak := Leak) k lim b q w).Cost v (a * wSteps q) := by
  have one : ∀ {β} q (f : _ → β), (call (M := M) (RG := Cli.Ans Leak) q >>= fun r => pure (f r)).Cost v a :=
    fun q f => ((Comp.Cost.ask _).mono (ha q)).bind (m := 0) fun _ => .pure ..
  cases q <;> simp only [tokenClients] <;> try exact .pure ..
  split
  swap; · exact .pure ..
  split
  swap; · exact .pure ..
  rw [wSteps, mul_one]
  refine .map ?_ _
  unfold perform
  split
  any_goals exact .pure ..
  · split; exacts [.pure .., (Comp.Cost.coin ..).map _]
  · exact one ..
  · exact one ..
  · split
    · exact .pure ..
    · split; exacts [.pure .., one ..]
  · split; exacts [.pure .., one ..]

/-- One step of the token clients over the OPRF clients. -/
theorem step_cost {u c} (h : Each S u c) (lim' q w s) :
    (serve (S.clients lim') (tokenClients (M := M) k lim b q w) s).Cost (Sum.elim M.cost u) (c * wSteps q) := by
  refine Comp.Cost.sim (w := Sum.elim (Sum.elim M.cost u) fun _ => c) ?_
    (tokenClients_cost k lim b (fun _ => le_rfl) q w) s
  rintro (q | q) s
  exacts [(Comp.Cost.ask _).map _, Comp.Cost.subst (fun _ => Comp.Cost.ask ..) (h.clients ..)]

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)

theorem zero_tg {x : Tok.Bytes} {id j i} (h1 : id < 256) (h2 : j < 256) (h3 : i < 2 ^ 32)
    (h : Hash.wordAt x 0 = tg id j i) : wZero x = 0 := if_neg fun e => by
  have := congrArg BitVec.toNat (h.symm.trans e)
  rw [toNat_tg h1 h2 h3] at this; simp at this

theorem zero_enc (x) : wZero (T.β.enc x) = 0 := by
  have kind : ∀ {b}, 0 < kindOf b → wZero b = 0 := fun h => if_neg fun e => by simp [kindOf, e] at h
  rcases x with ⟨(q | q | q) | q, i⟩
  · have := C.hTag_mem N ⟨q, i⟩
    exact zero_tg T.fits.id (by have := this.1; simp at this; omega) this.2 (C.wordAt_hEnc N T.E.w ⟨q, i⟩)
  · exact kind (lt_of_lt_of_le (by decide) (T.E.kcl ⟨q, i⟩).1)
  · exact kind (lt_of_lt_of_le (by decide) (T.E.kpk ⟨q, i⟩).1)
  · have := Consts.xTag_mem N T.fits ⟨q, i⟩
    exact zero_tg T.fits.id (by have := this.1; simp at this; omega) this.2 (C.wordAt_xEnc N T.E.w ⟨q, i⟩)

/-- Under a `Setting`, every client call of the scheme costs 0 under the weight `wZero`. -/
theorem quiet (Y : Parties C N Leak) : Each (scheme T.W Y T.Good T.β) wZero 0 := by
  have read : ∀ q, (T.β.read q).Cost wZero 0 := fun q => by
    refine Comp.Cost.map ?_ _
    induction (Finset.univ : Finset (T.β.I q)).toList with
    | nil => exact .pure ..
    | cons i l ih => exact Comp.Cost.query' (fun _ => ih.map _) (by simp [zero_enc])
  have low : ∀ {α} {c : Comp (TQ C N) (TR C N) α}, c.Cost (Sum.elim wZero fun _ => 0) 0 →
      (c.subst T.β.lower).Cost wZero 0 := fun h =>
    Comp.Cost.subst (by rintro (b | q); exacts [Comp.Cost.ask _, read q]) h
  have r : ∀ {α} (c : (C.seeding N).M α), (liftR c : Comp (TQ C N) (TR C N) α).Cost (Sum.elim wZero fun _ => 0) 0 :=
    fun c => Comp.Cost.liftR (Comp.Cost.zero c)
  refine ⟨fun _ _ => low ((r _).map _), fun _ _ => low ((r _).map _),
    fun _ _ _ => low ((Comp.Cost.coin _ 0).bind (m := 0) fun _ => (r _).map _), fun st _ => ?_⟩
  cases st; exacts [.pure .., low ((r _).map _)]

end Sylvanite.Impl.Tok.Gate
