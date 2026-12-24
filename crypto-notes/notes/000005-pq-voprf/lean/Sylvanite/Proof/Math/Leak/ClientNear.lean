import Sylvanite.Proof.Math.Leak.Results
import Sylvanite.Proof.Math.Leak.Hop
import Sylvanite.Proof.Math.Final.Basic
import Sylvanite.Proof.Math.Protocol.Client.Session
/-!
Closeness of two programs in every context, abstractly, so that the classical and the quantum model
share the proof for Blind with its leakage.
-/
open ENNReal
namespace Sylvanite.Leak
open Suite Seeding Seeds Final Privacy
open Sylvanite.Comp hiding pure bind

/-- `rel δ TL TK c c'`: after at most `TL` queries and before at most `TK`, the programs are
within `δ`. -/
structure Near (Q : Type) (R : Q → Type) where
  rel : ∀ {α : Type}, ℝ≥0∞ → ℕ → ℕ → Comp Q R α → Comp Q R α → Prop
  ofRC : ∀ {α ε TL TK} {c c' : Comp Q R α}, RC ε c c' → rel ε TL TK c c'
  trans : ∀ {α ε δ TL TK} {a b c : Comp Q R α}, rel ε TL TK a b → rel δ TL TK b c →
    rel (ε + δ) TL TK a c
  mono : ∀ {α ε δ TL TK TL' TK'} {a b : Comp Q R α}, rel ε TL TK a b → ε ≤ δ → TL' ≤ TL →
    TK' ≤ TK → rel δ TL' TK' a b
  left : ∀ {α β ε TL TK m} {a b : Comp Q R α} {f : α → Comp Q R β}, rel ε TL (m + TK) a b →
    (∀ x, (f x).QBound m) → rel ε TL TK (a >>= f) (b >>= f)
  right : ∀ {α β ε TL TK m} {a : Comp Q R α} {f g : α → Comp Q R β}, a.QBound m →
    (∀ x, rel ε (TL + m) TK (f x) (g x)) → rel ε TL TK (a >>= f) (a >>= g)

section
variable {Q : Type} {R : Q → Type} {α β : Type}

theorem _root_.Sylvanite.Seeds.RC.symm {ε} {a b : Comp Q R α} (h : RC ε a b) : RC ε b a := fun σ g s => (h σ g s).symm

namespace Near
variable {𝒩 : Near Q R} {ε : ℝ≥0∞} {TL TK : ℕ}

theorem of_eq {a b : Comp Q R α} (e : a = b) : 𝒩.rel ε TL TK a b := e ▸ 𝒩.ofRC (RC.refl a)

theorem map {a b : Comp Q R α} (e : 𝒩.rel ε TL TK a b) (f : α → β) :
    𝒩.rel ε TL TK (f <$> a) (f <$> b) :=
  𝒩.left (m := 0) (by simpa using e) fun _ => .pure _ _

theorem wl {a b c : Comp Q R α} (e : RC 0 a b) (e' : 𝒩.rel ε TL TK b c) : 𝒩.rel ε TL TK a c :=
  𝒩.mono (𝒩.trans (𝒩.ofRC e) e') (zero_add _).le le_rfl le_rfl

theorem wr {a b c : Comp Q R α} (e' : 𝒩.rel ε TL TK a b) (e : RC 0 b c) : 𝒩.rel ε TL TK a c :=
  𝒩.mono (𝒩.trans e' (𝒩.ofRC e)) (add_zero _).le le_rfl le_rfl
end Near

/-- `firstL` with independent attempts. -/
def retryL (c : Comp Q R (Words × Option α)) : ℕ → Comp Q R (Shown × Option α)
  | 0 => pure ((0, []), none)
  | n + 1 => c >>= fun
    | (l, some a) => pure ((1, l), some a)
    | (l, none) => (fun r => ((r.1.1 + 1, l ++ r.1.2), r.2)) <$> retryL c n

theorem retryL_qbound {c : Comp Q R (Words × Option α)} {m} (h : c.QBound m) (n) :
    (retryL c n).QBound (n * m) := by
  induction n with
  | zero => exact .pure _ _
  | succ n ih =>
    refine h.bind' (m := n * m) (fun ⟨l, o⟩ => ?_) (by simp [add_mul, add_comm])
    cases o
    · exact ih.map _
    · exact .pure _ _

theorem firstL_retryL {T : Type} (p : PMF T) (c : T → Comp Q R (Words × Option α)) (n : ℕ) :
    RC 0 (coin (piPMF fun _ : Fin n => p) >>= fun ts => firstL c (List.ofFn ts))
      (retryL (coin p >>= c) n) := by
  induction n with
  | zero => simpa [firstL, retryL] using RC.coin_drop _ _
  | succ n ih =>
    refine ((coin_pi_succ p _).trans (δ := 0) ?_).mono (by simp)
    simp only [retryL, bind_assoc', List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, firstL]
    refine RC.right _ fun a => ((RC.coin_comm _ _ _).trans (RC.right _ fun ⟨l, o⟩ => ?_)).mono
      (zero_add _).le
    cases o with
    | some a => exact RC.coin_drop _ _
    | none =>
      have := ih.bind (δ := 0) fun r => RC.refl (pure ((r.1.1 + 1, l ++ r.1.2), r.2))
      simp only [bind_assoc', add_zero] at this
      exact this

/-- Attempts `c` against attempts `d` whose result is completed by a coin. -/
theorem Near.retry {𝒩 : Near Q R} {γ : Type} {c : Comp Q R (Words × Option α)}
    {d : Comp Q R (Words × Option β)} {p : PMF γ} {f : γ → β → α} {δ : ℝ≥0∞} {m T : ℕ}
    (hc : c.QBound m) (hd : d.QBound m)
    (h : 𝒩.rel δ T T c (d >>= fun o => coin p >>= fun s => pure (o.1, o.2.map (f s))))
    (n : ℕ) {TL TK : ℕ} (h₁ : TL + n * m ≤ T) (h₂ : n * m + TK ≤ T) :
    𝒩.rel (n * δ) TL TK (retryL c n)
      (retryL d n >>= fun o => coin p >>= fun s => pure (o.1, o.2.map (f s))) := by
  induction n generalizing TL with
  | zero => exact 𝒩.ofRC ((RC.symm (RC.coin_drop _ _)).mono (zero_le))
  | succ n ih =>
    rw [add_mul, one_mul] at h₁ h₂
    have a := 𝒩.mono h le_rfl (TL' := TL) (TK' := n * m + TK) (by omega) (by omega)
    simp only [retryL, bind_assoc']
    refine 𝒩.mono (𝒩.trans (𝒩.left a fun ⟨l, o⟩ => ?_) (δ := n * δ) ?_)
      (le_of_eq (by push_cast; ring)) le_rfl le_rfl
    · cases o
      · exact (retryL_qbound hc n).map _
      · exact .pure _ _
    simp only [bind_assoc']
    refine 𝒩.right hd fun ⟨l, o⟩ => ?_
    cases o with
    | some r => exact Near.of_eq rfl
    | none =>
      refine Near.wl (RC.coin_drop _ _) ?_
      refine Near.wr (Near.map (ih (TL := TL + m) (by omega) (by omega))
        fun r => ((r.1.1 + 1, l ++ r.1.2), r.2)) (RC.of_eq fun _ _ _ => congrArg (run _ · _) ?_)
      simp only [map_def, bind_assoc', pure_def, pure_bind']

end

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

/-- A program of the client's prover among all queries. -/
noncomputable def inT {α : Type} (c : Comp N.cl.Q N.cl.R α) : Comp (TQ C N) (TR C N) α :=
  liftR ((C.seeding N).lift (liftCl (S := C.suite N) c))

/-- In the model `M`, everything but the oracle of the client's proofs can be simulated, by
`down`, and calls that are close in the sense of `𝒩` give close games. -/
structure Focus (M : Model (TQ C N) (TR C N)) (𝒩 : Near N.cl.Q N.cl.R) where
  τ : Type
  down : ∀ q : TQ C N, τ → Comp N.cl.Q N.cl.R (TR C N q × τ)
  cost : ∀ q t, (down q t).QBound 1
  own : ∀ {α : Type} (c : Comp N.cl.Q N.cl.R α) t, (inT c).sim down t = (·, t) <$> c
  close : ∀ {G σ α : Type} {RG : G → Type} {h h' : ∀ g, σ → Comp (TQ C N) (TR C N) (RG g × σ)}
    {δ : ℝ≥0∞} {w wS : G → ℕ} {B : ℕ}, (∀ g s, (h g s).QBound (w g)) →
    (∀ g s, (h' g s).QBound (w g)) →
    (∀ g s t, 𝒩.rel (wS g * δ) B B ((h g s).sim down t) ((h' g s).sim down t)) →
    ∀ {A : M.Adv G RG α} {qH n m : ℕ}, Model.Hashes A qH → Model.Calls A w n →
      Model.Calls A wS m → qH + n ≤ B → ∀ s,
      Close (m * δ) (M.run (Model.serve h A s)) (M.run (Model.serve h' A s))

/-- One attempt of Blind under a key with a witness is close to a dummy attempt. -/
def AttemptNear (S : Suite) (Good : S.P.PkWit → Prop) (𝒩 : Near S.cl.Q S.cl.R)
    (δ : ℕ → ℝ≥0∞) : Prop :=
  ∀ T (ck : S.ClientKey) tag inputs h x (w : S.P.PkWit), w.Encrypts ck.K → Good w →
    (∀ b, Neg.nsq (S.P.short (h b)) ≤ S.P.Fh2) → (∀ i, x i ≠ 0 ∧ S.P.tagKey w.key h + x i ≠ 0) →
    𝒩.rel (δ T) T T (S.blindAttempt ck tag inputs h x)
      (S.dummyAttempt ck tag h >>= fun o => coin S.Dsel >>= fun sel => .pure
        (o.map fun r => (r.1, S.rebuild ck tag inputs (S.P.tagKey w.key h) x r.1.ct r.2 sel)))

variable (L : N.Shows) (ck : (C.suite N).ClientKey) (tag : C.hashes.Tag)

/-- The attempts of Blind, on fresh tapes. -/
noncomputable def realTries (inputs : (C.suite N).Inputs) (h : Fin P.e → P.F)
    (x : Fin P.nMain → P.F) :
    Comp N.cl.Q N.cl.R (Shown × Option ((C.suite N).Request × (C.suite N).ClientState)) :=
  coin (PMF.uniformOfFintype (BlindTapes C N)) >>= fun ts => firstL (fun t =>
    let xs := (C.suite N).slotX x (C.sel (t (.inl ())))
    Prod.map id (Option.map fun o => (o.1, ⟨ck.kid, tag, inputs, o.1.ct, C.sel (t (.inl ())),
      (C.suite N).blindOf xs (P.slots o.2.w)⟩)) <$> attempt L ck tag h xs t) (List.ofFn ts)

/-- The attempts of the simulator. -/
noncomputable def dummyTries (h : Fin P.e → P.F) :
    Comp N.cl.Q N.cl.R (Shown × Option ((C.suite N).Request × (P.Slot → P.F))) :=
  coin (PMF.uniformOfFintype (BlindTapes C N)) >>= fun ts => firstL (fun t =>
    Prod.map id (Option.map (Prod.map id fun c => P.slots c.w)) <$>
      attempt L ck tag h (fun _ => none) t) (List.ofFn ts)

/-- Under a key with a witness, Blind with all that it shows is close to the simulator's. -/
def SessionNear (Good : P.PkWit → Prop) (𝒩 : Near N.cl.Q N.cl.R) (δ : ℕ → ℝ≥0∞) : Prop :=
  ∀ T (ck : (C.suite N).ClientKey) tag inputs h x (w : P.PkWit), w.Encrypts ck.K → Good w →
    (∀ b, Neg.nsq (P.short (h b)) ≤ P.Fh2) → (∀ i, x i ≠ 0 ∧ P.tagKey w.key h + x i ≠ 0) →
    𝒩.rel (δ T) T T (realTries L ck tag inputs h x)
      (dummyTries L ck tag h >>= fun o => coin (C.suite N).Dsel >>= fun sel => pure (o.1,
        o.2.map fun r => (r.1, (C.suite N).rebuild ck tag inputs (P.tagKey w.key h) x r.1.ct r.2 sel)))

end Sylvanite.Leak
