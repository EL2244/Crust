import Sylvanite.Spec.Math.Quantum.PrfReal
import Sylvanite.Spec.Math.Quantum.OmuDefs
import Sylvanite.Spec.Lemmas.Math.Quantum.Raise
import Sylvanite.Spec.Math.Quantum.ClientDefs
import Sylvanite.Spec.Math.Final.Setting
import Sylvanite.Spec.Final.RedEarly
import Sylvanite.Spec.Final.RedSlim
/-! An adversary against many servers becomes one that hands over its witnesses. -/
open ENNReal
namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Model Function Bridge
open Sylvanite.Comp hiding pure
variable {P : Params} (C : Consts P) (N : Proofs P C.hashes)

abbrev QR := (C.suite N).pk.Q ⊕ (C.seeding N).XQ
abbrev RR : QR C N → Type := SumR (C.suite N).pk.R (C.seeding N).XR
noncomputable instance : DecidableEq (QR C N) := Classical.decEq _
noncomputable instance (q : QR C N) : Fintype (RR C N q) := by cases q <;> infer_instance
instance (q : QR C N) : Nonempty (RR C N q) := by cases q <;> infer_instance
/-- All hashes but those of the client's proof. -/
abbrev Q₂ := Q (C.suite N) (QR C N)
abbrev R₂ : Q₂ C N → Type := R (C.suite N) (RR C N)
abbrev QV := (C.suite N).cl.Q ⊕ Q₂ C N
abbrev RV : QV C N → Type := SumR (C.suite N).cl.R (R₂ C N)
noncomputable instance (q : QV C N) : Fintype (RV C N q) := by cases q <;> infer_instance

/-- The typed queries, with those of the client's proof on the left. -/
def toV : Emb (RV C N) (C.seeding N).R where
  dec
    | .inl (.inl q) => some ⟨.inr (.inl q), .refl _⟩
    | .inl (.inr (.inl q)) => some ⟨.inl q, .refl _⟩
    | .inl (.inr (.inr q)) => some ⟨.inr (.inr (.inl q)), .refl _⟩
    | .inr q => some ⟨.inr (.inr (.inr q)), .refl _⟩
  inj := by
    rintro ((q | q | q) | q) ((q' | q' | q') | q') _ _ ⟨⟩ ⟨⟩ e <;> cases e <;> rfl

/-- Keeps the typed queries and simulates the strings. -/
noncomputable abbrev lay : Local (TR C N) (C.seeding N).R (TR C N) := Emb.inr.keep

/-- A typed query outside the client's proof. -/
noncomputable def ask₂ : ∀ q : TQ C N, Comp (Q₂ C N) (R₂ C N) (TR C N q)
  | .inr (.inl (.inl q)) => ask (R := R₂ C N) (.inl q)
  | .inr (.inl (.inr (.inr q))) => ask (R := R₂ C N) (.inr (.inl q))
  | .inr (.inr q) => ask (R := R₂ C N) (.inr (.inr q))
  | .inr (.inl (.inr (.inl q))) => pure (Classical.arbitrary ((C.suite N).cl.R q))
  | .inl _ => pure (Classical.arbitrary Block)

/-- A result of KeyGen: leakage, key, secret string, public string. -/
abbrev Made := ℕ × Option (((C.suite N).ServerKey × Bytes) × Bytes)

variable {C N}

section Ring
variable (u : ℕ) (d : (C.suite N).ServerKey) (ks : List (Made C N))

/-- Key number `i`, if it was made. -/
def key? (i : ℕ) : Option (((C.suite N).ServerKey × Bytes) × Bytes) := ks[i]?.bind Prod.snd
def pos (i : ℕ) : Option (Fin u) :=
  if h : i < u ∧ (key? ks i).isSome then some ⟨i, h.1⟩ else none
/-- Distinct ids that extend those of the keys made. -/
def Ids (f : Fin u → (C.suite N).H.Kid) : Prop :=
  Injective f ∧ ∀ j : Fin u, ∀ k, key? ks j = some k → f j = k.1.1.kid
def Distinct : Prop := ∃ f, Ids u ks f
open Classical in
/-- The keys; `d` with an unused id stands in for a key that was not made. -/
noncomputable def sks (j : Fin u) : (C.suite N).ServerKey :=
  (key? ks j).elim { d with kid := if h : Distinct u ks then h.choose j else d.kid } (·.1.1)
def secs (j : Fin u) : Bytes := (key? ks j).elim [] (·.1.2)
/-- The keys that were not made. -/
def failed : List (Fin u) := (List.finRange u).filter fun j => (key? ks j).isNone
end Ring

/-- What the calls of `key` return. -/
def shown (ks : List (Made C N)) : List (List ℕ × Option (Bytes × Bytes)) :=
  ks.map fun k => ([k.1], k.2.map fun k => (k.2, kref C k.1.1.kid))

variable (T : Setting C N)

variable {u : ℕ}
abbrev VQ (C : Consts P) (N : Proofs P C.hashes) (u : ℕ) :=
  (C.suite N).cl.VQ (Q₂ C N) (PQ (C.suite N) u)
abbrev VR (C : Consts P) (N : Proofs P C.hashes) (u : ℕ) (β : Type) : VQ C N u → Type :=
  (C.suite N).cl.VR (R₂ C N) (PQ (C.suite N) u) (PR (C.suite N) u) β

def callP {β} (q : PQ (C.suite N) u) : Comp (VQ C N u) (VR C N u β) (PR _ u q) :=
  ask (R := VR C N u β) (.inr (.inr q))
def callV {β} (st : ClSt (C.suite N).H) (π : (C.suite N).cl.Proof) :
    Comp (VQ C N u) (VR C N u β) β := ask (R := VR C N u β) (.inr (.inl (st, π)))
def callT {β} (kid : (C.suite N).H.Kid) (t : (C.suite N).H.Tag) :
    Comp (VQ C N u) (VR C N u β) (C.suite N).H.RT :=
  ask (R := VR C N u β) (.inl (.inr (.inl (.ht kid t))))

variable (at' : ℕ → Option (Fin u)) (pub : Fin u → (C.suite N).Pub) (sec : Fin u → Bytes)

/-- The adversary's calls. Proofs are verified by a call whose answer `acc` reads as a witness. -/
noncomputable def transC {β} (acc : β → Option (C.suite N).P.ClWit) :
    ∀ q : Srv, Comp (VQ C N u) (VR C N u β) (q.Ans ℕ)
  | .corrupt i => (at' i).elim (pure none) fun j => (fun _ => some (sec j)) <$> callP (.corrupt j)
  | .upkeep i => pure ((at' i).elim ([], none) fun j => ([0], some (T.W.pk ((pub j).pk, (pub j).π))))
  | .eval i t req => (at' i).elim (pure ([], none)) fun j =>
    match partialInv T.W.tag t, partialInv T.W.req (cut req) with
    | some t, some r => do
      let some h := (C.suite N).H.toH (← callT (pub j).kid t) | pure ([0], none)
      let some w := acc (← callV ⟨(pub j).kid, t, h, r.ct⟩ r.π) | pure ([0], none)
      (fun o => ([0], o.map T.W.resp)) <$> callP (.eval j t r.ct w)
    | _, _ => pure ([0], none)
  | .value i t x => (at' i).elim (pure ([], none)) fun j =>
    match partialInv T.W.tag t, partialInv T.W.input x with
    | some t, some x => (fun o => ([0], o.map encD)) <$> callP (.value j t x)
    | _, _ => pure ([0], none)
  | q => pure q.idle

noncomputable def trans {β} (acc : β → Option (C.suite N).P.ClWit) {M : Reg (QV C N)} :
    ∀ x : (Op (RV C N) M ⊕ QV C N) ⊕ Srv, Prog (RV C N) M (VQ C N u) (VR C N u β)
      (SumR (SumR OpR (RV C N)) (Srv.Ans ℕ) x)
  | .inl (.inl o) => ask (Q := Op (RV C N) M ⊕ VQ C N u) (R := SumR OpR (VR C N u β)) (.inl o)
  | .inl (.inr q) =>
      ask (Q := Op (RV C N) M ⊕ VQ C N u) (R := SumR OpR (VR C N u β)) (.inr (.inl q))
  | .inr q => liftR (transC T at' pub sec acc q)

/-- The context of a statement: the first key with its id. -/
noncomputable def ctxOf (st : ClSt (C.suite N).H) : (C.suite N).P.FullKey :=
  (((List.finRange u).find? fun j => (pub j).kid = st.kid).map fun j => (pub j).full).getD
    ⟨⟨0, 0, 0⟩, 0⟩

/-- The register over `QV`. -/
noncomputable abbrev regV (_ : Setting C N) (M : Reg (TQ C N)) : Reg (QV C N) := (toV C N).keep.reg ((lay C N).reg M)

/-- The adversary over `QV`. -/
noncomputable def advV {M : Reg (TQ C N)} {α} (A : (qrom (TR C N) M).Adv Srv (Srv.Ans ℕ) α) :
    (qrom (RV C N) (regV T M)).Adv Srv (Srv.Ans ℕ) α := (toV C N).keep.adv ((lay C N).adv A)

abbrev QExtractor (C : Consts P) (N : Proofs P C.hashes) (u : ℕ) :=
  (C.suite N).cl.QExt (R₂ C N) (PQ (C.suite N) u) (PR (C.suite N) u)

/-- The adversary inside the extractor. -/
noncomputable def extracted (X : QExtractor C N u) {M : Reg (TQ C N)} {α}
    (A : (qrom (TR C N) M).Adv Srv (Srv.Ans ℕ) α) :
    Suite.QPrf.Adv (C.suite N) u (RR C N) (X.reg (regV T M)) (α × X.τ) :=
  (Comp.subst (trans T at' pub sec id) (advV T A)).sim (X.step (ctxOf pub)) X.init

/-- Corrupts the listed keys. -/
def corruptAll {M : Reg (Q₂ C N)} (l : List (Fin u)) : Suite.QPrf.Adv (C.suite N) u (RR C N) M Unit :=
  l.forM fun j => ask (Q := Op (R₂ C N) M ⊕ (Q₂ C N ⊕ PQ (C.suite N) u))
    (R := SumR OpR (SumR (R₂ C N) (PR (C.suite N) u))) (.inr (.inr (.corrupt j)))

/-- The adversary for the keys `ks` with the secret strings `sec`. The stand-ins are corrupt. -/
noncomputable def advB (X : QExtractor C N u) (d : (C.suite N).ServerKey) {M : Reg (TQ C N)} {α}
    (A₁ : List (List ℕ × Option (Bytes × Bytes)) → (qrom (TR C N) M).Adv Srv (Srv.Ans ℕ) α)
    (ks : List (Made C N)) (sec : Fin u → Bytes) :
    Suite.QPrf.Adv (C.suite N) u (RR C N) (X.reg (regV T M)) (α × X.τ) :=
  corruptAll (failed u ks) >>= fun _ =>
    extracted T (pos u ks) (fun j => (sks u d ks j).pub) sec X (A₁ (shown ks))

end Sylvanite.Final.QPrf
