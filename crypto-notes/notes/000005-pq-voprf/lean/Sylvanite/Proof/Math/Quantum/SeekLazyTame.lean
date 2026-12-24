import Sylvanite.Proof.Math.Quantum.SeekLazyPub
import Sylvanite.Proof.Math.Quantum.PrfPwClaims
import Sylvanite.Spec.QuantumSeek
/-! Adversaries that make the same program under both ways of reading typed queries. -/
set_option linter.unusedSectionVars false
namespace Sylvanite
open Quantum Suite Seeding Bridge Final Model Scheme
open Sylvanite.Comp hiding pure

section Mark
variable {X Y σ α β : Type} {RX : X → Type} {RY : Y → Type}

theorem Comp.simE_bind (h : ∀ x, σ → Comp Y RY (Option (RX x × σ))) (c : Comp X RX α)
    (k : α → Comp X RX β) (s) : (c >>= k).simE h s =
    c.simE h s >>= fun o => o.elim (pure none) fun o => (k o.1).simE h o.2 := by
  induction c generalizing s with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b s)
  | query x k ih =>
    refine Eq.trans ?_ (bind_assoc (h x s) _ _).symm
    refine congrArg (h x s >>= ·) (funext ?_)
    rintro (_ | o)
    exacts [rfl, ih _ _]

theorem Comp.simE_subst {Z : Type} {RZ : Z → Type} (g : ∀ z, Comp X RX (RZ z))
    (h : ∀ x, σ → Comp Y RY (Option (RX x × σ))) (c : Comp Z RZ α) (s) :
    (c.subst g).simE h s = c.simE (fun z s => (g z).simE h s) s := by
  induction c generalizing s with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b s)
  | query x k ih => rw [subst_query, Comp.simE_bind]; simp only [ih]; rfl

theorem Comp.simE_ask (h : ∀ x, σ → Comp Y RY (Option (RX x × σ))) (x s) :
    (ask x).simE h s = h x s := by
  refine Eq.trans (congrArg (h x s >>= ·) (funext ?_)) (bind_pure _)
  rintro (_ | o) <;> rfl

/-- Answers from `f` where it can, and otherwise calls with the mark `b`. -/
def marked₂ (f : ∀ x, Option (RX x)) (b : X → Bool) (x : X) :
    Comp (X × Bool) (fun x => RX x.1) (RX x) :=
  (f x).elim (ask (R := fun x : X × Bool => RX x.1) (x, b x)) .pure

variable {c : Comp X RX α} {f f' : ∀ x, Option (RX x)} {b : X → Bool}
  (h : c.subst (marked₂ f fun _ => false) = c.subst (marked₂ f' b))
include h

theorem sim_of_mark {κ κ' : ∀ x, σ → Comp Y RY (RX x × σ)}
    (e : ∀ x r s, f x = some r → κ x s = .pure (r, s))
    (e' : ∀ x r s, f' x = some r → κ' x s = .pure (r, s)) (hb : ∀ x, b x = false → κ x = κ' x) (s) :
    c.sim κ s = c.sim κ' s := by
  let K : ∀ x : X × Bool, σ → Comp Y RY (RX x.1 × σ) := fun x => bif x.2 then κ' x.1 else κ x.1
  have := congrArg (sim K · s) h
  simp only [sim_subst] at this
  convert this using 1 <;> congr 1 <;> funext x s <;> unfold marked₂
  · cases a : f x
    exacts [(sim_ask ..).symm, e _ _ _ a]
  · cases a : f' x
    · refine Eq.trans ?_ (sim_ask K (x, b x) s).symm
      cases a : b x
      exacts [congrFun (hb x a).symm s, rfl]
    · exact e' _ _ _ a

theorem simE_of_mark {κ κ' : ∀ x, σ → Comp Y RY (Option (RX x × σ))}
    (e : ∀ x r s, f x = some r → κ x s = .pure (some (r, s)))
    (e' : ∀ x r s, f' x = some r → κ' x s = .pure (some (r, s)))
    (hb : ∀ x, b x = false → κ x = κ' x) (s) : c.simE κ s = c.simE κ' s := by
  let K : ∀ x : X × Bool, σ → Comp Y RY (Option (RX x.1 × σ)) :=
    fun x => bif x.2 then κ' x.1 else κ x.1
  have := congrArg (simE K · s) h
  simp only [Comp.simE_subst] at this
  convert this using 1 <;> congr 1 <;> funext x s <;> unfold marked₂
  · cases a : f x
    exacts [(Comp.simE_ask ..).symm, e _ _ _ a]
  · cases a : f' x
    · refine Eq.trans ?_ (Comp.simE_ask K (x, b x) s).symm
      cases a : b x
      exacts [congrFun (hb x a).symm s, rfl]
    · exact e' _ _ _ a
end Mark

namespace Final
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {E G G' Y σ α β : Type}
  {RE : E → Type} {RG : G → Type} {RG' : G' → Type} {RY : Y → Type}
  (shut : N.cl.Q → Prop) (H H' : ∀ q, TR C N q) (ok : G → Prop)

variable (C N) in
abbrev Ad (RE : E → Type) (RG : G → Type) := Comp ((E ⊕ TQ C N) ⊕ G) (SumR (SumR RE (TR C N)) RG)

/-- The queries that handlers answer from the functions. -/
def Shut : TQ C N → Prop
  | .inr (.inl (.inr (.inl q))) => shut q
  | .inr (.inl (.inr (.inr _))) => True
  | _ => False

/-- The calls on which handlers agree. -/
def Common : (E ⊕ TQ C N) ⊕ G → Prop
  | .inl (.inl _) => True
  | .inl (.inr q) => H q = H' q
  | .inr g => ok g

/-- Handlers `κ`, `κ'` with values in `V x`, in which `ret` returns an answer at once. -/
structure Concur {V : (E ⊕ TQ C N) ⊕ G → Type 1} (ret : ∀ x, SumR (SumR RE (TR C N)) RG x → V x)
    (κ κ' : ∀ x, V x) : Prop where
  same : ∀ x, Common H H' ok x → κ x = κ' x
  shut₁ : ∀ q, Shut shut q → κ (.inl (.inr q)) = ret _ (H q)
  shut₂ : ∀ q, Shut shut q → κ' (.inl (.inr q)) = ret _ (H' q)

/-- All such handlers make the same program of `A`. -/
structure Tame (A : Ad C N RE RG α) : Prop where
  same : ∀ {Y : Type} {RY : Y → Type} (κ κ' : ∀ x, Comp Y RY (SumR (SumR RE (TR C N)) RG x)),
    Concur shut H H' ok (fun _ => Comp.pure) κ κ' → SameP κ κ' A

variable {shut H H' ok} {ok' : G' → Prop}

theorem Concur.hand {κ κ' : ∀ x, Comp Y RY (SumR (SumR RE (TR C N)) RG x)}
    (h : Concur shut H H' ok (fun _ => Comp.pure) κ κ') :
    Hand shut H H' (fun q => κ (.inl (.inr q))) fun q => κ' (.inl (.inr q)) :=
  ⟨⟨fun q => h.same (.inl (.inr q)), fun _ => h.shut₁ _ trivial, fun _ => h.shut₂ _ trivial⟩,
    fun q => h.shut₁ (.inr (.inl (.inr (.inl q)))), fun q => h.shut₂ (.inr (.inl (.inr (.inl q))))⟩

open Classical in
noncomputable def shutAt (shut : N.cl.Q → Prop) (H : ∀ q, TR C N q) :
    ∀ x : (E ⊕ TQ C N) ⊕ G, Option (SumR (SumR RE (TR C N)) RG x)
  | .inl (.inr q) => if Shut shut q then some (H q) else none
  | _ => none

theorem shutAt_some {x r} (e : shutAt (RE := RE) (RG := RG) shut H x = some r) :
    ∃ q, Shut shut q ∧ (⟨x, r⟩ : Σ x, SumR (SumR RE (TR C N)) RG x) = ⟨.inl (.inr q), H q⟩ := by
  rcases x with (_ | q) | _ <;> simp only [shutAt] at e <;> try cases e
  split_ifs at e with a; cases e; exact ⟨q, a, rfl⟩

namespace Tame
variable {A : Ad C N RE RG α}

open Classical in
theorem marks (h : Tame shut H H' ok A) : A.subst (marked₂ (shutAt shut H) fun _ => false) =
    A.subst (marked₂ (shutAt shut H') fun x => decide ¬ Common H H' ok x) := by
  refine h.same _ _ ⟨fun x e => ?_, fun q e => ?_, fun q e => ?_⟩
  · rw [marked₂, marked₂, decide_eq_false (not_not.2 e)]
    rcases x with (_ | q) | _
    · rfl
    · simp only [shutAt]; rw [show H q = H' q from e]
    · rfl
  all_goals simp only [marked₂, shutAt, if_pos e]; rfl

theorem sim (h : Tame shut H H' ok A) {κ κ' : ∀ x, σ → Comp Y RY (SumR (SumR RE (TR C N)) RG x × σ)}
    (a : Concur shut H H' ok (fun _ r s => Comp.pure (r, s)) κ κ') (s) : A.sim κ s = A.sim κ' s := by
  refine sim_of_mark h.marks (fun x r s e => ?_) (fun x r s e => ?_)
    (fun x e => a.same x (by simpa using e)) s <;> obtain ⟨q, z, ⟨⟩⟩ := shutAt_some e
  exacts [congrFun (a.shut₁ q z) s, congrFun (a.shut₂ q z) s]

theorem simE (h : Tame shut H H' ok A)
    {κ κ' : ∀ x, σ → Comp Y RY (Option (SumR (SumR RE (TR C N)) RG x × σ))}
    (a : Concur shut H H' ok (fun _ r s => Comp.pure (some (r, s))) κ κ') (s) :
    A.simE κ s = A.simE κ' s := by
  refine simE_of_mark h.marks (fun x r s e => ?_) (fun x r s e => ?_)
    (fun x e => a.same x (by simpa using e)) s <;> obtain ⟨q, z, ⟨⟩⟩ := shutAt_some e
  exacts [congrFun (a.shut₁ q z) s, congrFun (a.shut₂ q z) s]

theorem pure (a : α) : Tame shut H H' ok (Pure.pure a : Ad C N RE RG α) := ⟨fun _ _ _ => rfl⟩
theorem coin (p : PMF α) : Tame shut H H' ok (Comp.coin p : Ad C N RE RG α) := ⟨fun _ _ _ => rfl⟩
theorem ask {x} (e : Common H H' ok x) : Tame shut H H' ok (Comp.ask x : Ad C N RE RG _) :=
  ⟨fun _ _ a => .ask (a.same x e)⟩
theorem bind (h : Tame shut H H' ok A) {f : α → Ad C N RE RG β} (hf : ∀ a, Tame shut H H' ok (f a)) :
    Tame shut H H' ok (A >>= f) := ⟨fun _ _ a => (h.same _ _ a).bind fun b => (hf b).same _ _ a⟩
theorem map (h : Tame shut H H' ok A) (f : α → β) : Tame shut H H' ok (f <$> A) :=
  ⟨fun _ _ a => (h.same _ _ a).map f⟩

theorem elim {γ} (o : Option γ) {a : Ad C N RE RG α} {f : γ → Ad C N RE RG α}
    (h : Tame shut H H' ok a) (hf : ∀ x, Tame shut H H' ok (f x)) : Tame shut H H' ok (o.elim a f) := by
  cases o; exacts [h, hf _]

theorem mapM {γ} {f : γ → Ad C N RE RG α} (h : ∀ x, Tame shut H H' ok (f x)) (l : List γ) :
    Tame shut H H' ok (l.mapM f) := by
  induction l with
  | nil => exact pure _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => pure _

/-- A translation that passes on operations and hash calls. -/
theorem simBy (h : Tame shut H H' ok A)
    {k : ∀ x, σ → Ad C N RE RG' (SumR (SumR RE (TR C N)) RG x × σ)}
    (e : ∀ x s, k (.inl x) s = (·, s) <$> Comp.ask (R := SumR (SumR RE (TR C N)) RG') (.inl x))
    (hk : ∀ g s, ok g → Tame shut H H' ok' (k (.inr g) s)) (s) : Tame shut H H' ok' (A.sim k s) := by
  refine ⟨fun κ κ' a => ?_⟩
  rw [SameP, subst_sim, subst_sim]
  refine h.sim ⟨?_, fun q z => ?_, fun q z => ?_⟩ s
  · rintro (x | g) z <;> funext s
    · rw [e, subst_map, subst_map, subst_ask, subst_ask, a.same (.inl x) (by cases x <;> exact z)]
    · exact (hk g s z).same _ _ a
  · funext s; rw [e, subst_map, subst_ask, a.shut₁ q z]; rfl
  · funext s; rw [e, subst_map, subst_ask, a.shut₂ q z]; rfl

theorem substBy (h : Tame shut H H' ok A) {k : ∀ x, Ad C N RE RG' (SumR (SumR RE (TR C N)) RG x)}
    (e : ∀ x, k (.inl x) = Comp.ask (R := SumR (SumR RE (TR C N)) RG') (.inl x)) (hk : ∀ g, ok g → Tame shut H H' ok' (k (.inr g))) :
    Tame shut H H' ok' (A.subst k) := ⟨fun _ _ a => .subst <| h.same _ _ ⟨by
  rintro (x | g) z
  · rw [e, subst_ask, subst_ask, a.same (.inl x) (by cases x <;> exact z)]
  · exact (hk g z).same _ _ a, fun q z => by rw [e, subst_ask, a.shut₁ q z],
    fun q z => by rw [e, subst_ask, a.shut₂ q z]⟩⟩
end Tame

section Model
variable {M : Model (TQ C N) (TR C N)}

/-- For adversaries of a model, with all calls allowed. -/
abbrev TameA (shut : N.cl.Q → Prop) (H H' : ∀ q, TR C N q) (A : M.Adv G RG α) : Prop :=
  Tame (RE := M.RE) shut H H' (fun _ => True) A

theorem Tame.call (g : G) : TameA shut H H' (call g : M.Adv G RG _) := .ask trivial

theorem Tame.hon {c : Comp (TQ C N) (TR C N) α}
    (h : ∀ {Y : Type} {RY : Y → Type} {ι ι' : ∀ q, Comp Y RY (TR C N q)}, Hand shut H H' ι ι' →
      SameP ι ι' c) : TameA shut H H' (alone (hon c) : M.Adv G RG α) := ⟨fun _ _ a =>
  .subst (.subst (by simpa only [subst_ask] using h a.hand))⟩

theorem Tame.wrap {A : M.Adv G RG α} (h : TameA shut H H' A)
    {k : ∀ q, σ → M.Adv G' RG' (RG q × σ)} (hk : ∀ g s, TameA shut H H' (k g s)) (s) :
    TameA shut H H' (wrap k A s) :=
  h.simBy (fun _ _ => congrArg (_ <$> ·) (subst_ask ..)) (fun g s _ => hk g s) s

variable {W : (C.suite N).Codec} {okCl okPk} (z : ProgAlike W okCl okPk shut H H')
  (Good : P.PkWit → Prop)

theorem Tame.srv (q : Srv) : TameA shut H H' (srv q : M.Adv Srv (Srv.Ans ℕ) _) := .call _

theorem Tame.values (i t xs) : TameA shut H H' (values i t xs : M.Adv Srv (Srv.Ans ℕ) _) := by
  induction xs with
  | nil => exact .pure _
  | cons x xs ih => exact (Tame.srv _).bind fun _ => ih.map _

theorem Tame.every {l : List (M.Adv G RG Bool)} (h : ∀ c ∈ l, TameA shut H H' c) :
    TameA shut H H' (every l) := by
  induction l with
  | nil => exact .pure _
  | cons c l ih =>
    exact (h c (by simp)).bind fun _ => (ih fun c e => h c (by simp [e])).bind fun _ => .pure _

theorem Tame.omu {S : Scheme (TQ C N) (TR C N) ℕ} {A : M.Adv Srv (Srv.Ans ℕ) Forgery}
    (h : TameA shut H H' A) : TameA shut H H' (S.omu A) := by
  refine (h.wrap (fun _ _ => (Tame.call _).map _) _).bind fun o => ?_
  dsimp only
  split
  · refine Tame.every fun c e => ?_
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 e
    exact (Tame.call _).map _
  · exact .pure _

section Focus
variable {c : ∀ q : Srv, M.Adv G RG (q.Ans ℕ)} (hc : ∀ q, TameA shut H H' (c q))

theorem Tame.on {a : M.Adv G RG α} (h : TameA shut H H' a) (s : Focus) (i d) :
    TameA shut H H' (s.on i a d) := by
  unfold Focus.on; split
  exacts [h.map _, .pure _]

include hc
theorem Tame.focusSrv (u made secs q s) : TameA shut H H' (focusSrv c u made secs q s) := by
  cases q <;> first | exact .pure _ | exact (hc _).on .. | exact (hc _).map _

theorem Tame.opening (u n) {k : _ → _ → M.Adv G RG α} (hk : ∀ a b, TameA shut H H' (k a b)) :
    TameA shut H H' (opening c u n k) := by
  refine Tame.bind ?_ fun _ => (Tame.mapM (fun j => hc (.corrupt j)) _).bind fun _ => hk _ _
  induction u with
  | zero => exact .pure _
  | succ u ih => exact ih.bind fun _ => (hc _).map _
end Focus

theorem Tame.focusS {A : M.Adv Srv (Srv.Ans ℕ) α} (h : TameA shut H H' A) (u n) :
    TameA shut H H' (focusS u n A) :=
  .opening Tame.srv u n fun _ _ => (h.wrap (Tame.focusSrv Tame.srv _ _ _) _).map _

theorem Tame.focus {A : M.Adv Pw (Pw.Ans ℕ) Bytes} (h : TameA shut H H' A) (u n) :
    TameA shut H H' (focus u n A) := by
  refine .opening (c := fun q => pwCall (.srv q)) (fun q => .call (Pw.srv q)) u n fun _ _ => (h.wrap (fun q s => ?_) _).map _
  cases q <;> first
    | exact .focusSrv (c := fun q => pwCall (.srv q)) (fun q => .call (Pw.srv q)) .. | exact (Tame.call _).on .. | exact (Tame.call _).map _

include z

theorem ProgAlike.slimRequest {ι ι' : ∀ q, Comp Y RY (TR C N q)} (h : Hand shut H H' ι ι') (i t l k s) :
    SameP ι ι' ((typed W (attempts W) Good).slimRequest (clientSim W Good) (echo W Good) i t l k s) := by
  refine (z.validate h.toHandK Good ..).bind fun ⟨_, o⟩ => ?_
  rcases o with _ | ck
  · exact .pure _
  refine (z.start h Good ..).bind fun ⟨_, o⟩ => ?_
  rcases o with _ | ⟨_, _⟩
  · exact .pure _
  · exact (z.reply h.toHandK Good _).bind fun _ => .pure _

theorem ProgAlike.slimSession {ι ι' : ∀ q, Comp Y RY (TR C N q)} (h : Hand shut H H' ι ι') (i t l k s) :
    SameP ι ι' ((typed W (attempts W) Good).slimSession (clientSim W Good) (echo W Good) i t l k s) := by
  refine (z.slimRequest Good h ..).bind fun ⟨⟨_, o⟩, _⟩ => ?_
  rcases o with _ | ⟨_, _, _⟩
  · exact .pure _
  refine (z.again h Good ..).bind fun ⟨_, o⟩ => ?_
  rcases o with _ | _
  · exact .pure _
  · exact (z.finish h.toHandK Good ..).bind fun _ => .pure _

theorem ProgAlike.slimStart {ι ι' : ∀ q, Comp Y RY (TR C N q)} (h : Hand shut H H' ι ι') (i t l s) :
    SameP ι ι' ((typed W (attempts W) Good).slimStart (clientSim W Good) (echo W Good) i t l s) := by
  refine SameP.map ?_ _
  cases s.key i
  exacts [.pure _, z.slimRequest Good h ..]

theorem ProgAlike.slimFinish {ι ι' : ∀ q, Comp Y RY (TR C N q)} (h : Hand shut H H' ι ι') (j r s) :
    SameP ι ι' ((typed W (attempts W) Good).slimFinish (clientSim W Good) j r s) := by
  unfold Scheme.slimFinish; split
  exacts [(z.finish h.toHandK Good ..).map _, .pure _]

theorem Tame.slimRest {A : M.Adv Srv (Srv.Ans ℕ) α} (h : TameA shut H H' A) (made) :
    TameA shut H H' ((typed W (attempts W) Good).slimRest (lastT W Good) (clientSim W Good)
      (echo W Good) A made) := by
  refine (h.wrap (fun q s => ?_) _).map _
  cases q with
  | key => exact .pure _
  | corrupt => simp only [slimCall]; split; exacts [(Tame.srv _).map _, .pure _]
  | upkeep => exact .elim _ (.pure _) fun _ => (Tame.srv _).map _
  | eval =>
    exact .elim _ (.pure _) fun _ => .elim _ ((Tame.srv _).map _) fun _ =>
      (Tame.hon fun h => z.again h Good ..).map _
  | value => exact .elim _ (.pure _) fun _ => (Tame.srv _).map _
  | check =>
    exact .elim _ (.pure _) fun _ => (Tame.srv _).bind fun _ => (Tame.hon fun _ => .pure _).map _
  | session =>
    refine .elim _ (.pure _) fun _ => (Tame.hon fun h => z.slimSession Good h ..).bind fun _ => ?_
    dsimp only
    split
    exacts [.pure _, (Tame.values ..).map _]
  | start => exact .hon fun h => z.slimStart Good h ..
  | finish => exact .hon fun h => z.slimFinish Good h ..

theorem ProgAlike.pwClient {ι ι' : ∀ q, Comp Y RY (TR C N q)} (h : Hand shut H H' ι ι') (x q s) :
    SameP ι ι' ((clientSim W Good).mute.pwClient x q s) := by
  rcases q with (_ | _) | _ | _
  · exact (z.validate h.toHandK Good ..).bind fun _ => .pure _
  · simp only [Scheme.pwClient, Scheme.clients]; split
    exacts [.pure _, (z.stored h.toHandK Good ..).bind fun _ => .pure _]
  · simp only [Scheme.pwClient, Scheme.clients]; split
    exacts [(z.start h Good ..).bind fun _ => .pure _, .pure _]
  · refine SameP.map ?_ _
    simp only [Scheme.clients]; split
    · split
      exacts [.pure _, ((z.finish h.toHandK Good ..).map _).bind fun _ => .pure _]
    · exact .pure _

theorem Tame.victim {A : M.Adv Pw (Pw.Ans ℕ) Bytes} (h : TameA shut H H' A) (s) :
    TameA shut H H' (Model.wrap (blankVictim (clientSim W Good)) A s) := by
  refine h.wrap (fun q s => ?_) _
  cases q with
  | cli => exact (Tame.hon fun h => z.pwClient Good h ..).map _
  | srv => exact ((Tame.call _).map _).map _
  | enrol => simp only [blankVictim, Scheme.victim]; split; exacts [.pure _, (Tame.coin _).map _]
  | steal => exact .elim _ (.pure _) fun _ => (Tame.call _).map _
  | _ => exact .elim _ (.pure _) fun _ => ((Tame.call _).map _).map _

theorem Tame.pwPlain {A : M.Adv Pw (Pw.Ans ℕ) Bytes} (h : TameA shut H H' A) (g) :
    TameA shut H H' (pwPlain (clientSim W Good) g A) := (h.victim z Good _).map _

/-- An adversary on strings. -/
theorem Tame.upA {M : Model Bytes (RB Bytes Block)} (ι) (A : M.Adv G RG α) :
    TameA shut H H' (upA ι askStr A) := by
  refine ⟨fun _ _ a => .subst <| congrArg (Comp.subst · A) <| funext ?_⟩
  rintro ((e | b) | g)
  · exact SameP.subst (.ask (SameP.ask (a.same (.inl (.inl e)) trivial)))
  · exact (Tame.hon (fun h => .ask (h.same _ (z.str b)))).same _ _ a
  · exact (Tame.call _).same _ _ a
end Model

namespace QPrf
open Suite.QPrf
variable (T : Setting C N) {u : ℕ} {M : Reg Bytes} {okCl okPk}
  (z : ProgAlike T.W okCl okPk shut H H')

/-- Proofs that are verified are `ok`. -/
def okV (okCl : N.cl.Proof → Prop) :
    (ClSt (C.suite N).H × (C.suite N).cl.Proof) ⊕ PQ (C.suite N) u → Prop
  | .inl v => okCl v.2
  | .inr _ => True

include z

theorem tame_transC (at' pub sec q) : Tame shut H H' (okV okCl)
    ((transC T at' pub sec id q).subst (toF (u := u) (M := M))) := by
  have p : ∀ y, Tame shut H H' (okV okCl) ((callP y).subst (toF (u := u) (M := M))) := fun y => by
    rw [callP, subst_ask]; exact .ask trivial
  have t : ∀ k t, Tame shut H H' (okV okCl) ((callT k t).subst (toF (u := u) (M := M))) := fun k t => by
    rw [callT, subst_ask]; exact .ask (z.near.hash _ nofun)
  cases q with
  | corrupt i =>
    simp only [transC]; cases at' i
    · exact .pure _
    · simp only [Option.elim_some, subst_map]; exact (p _).map _
  | eval i t' r =>
    simp only [transC]; cases at' i
    · exact .pure _
    simp only [Option.elim_some]
    split
    swap; · exact .pure _
    rename_i e
    rw [Comp.subst_bind]
    refine (t ..).bind fun a => ?_
    split
    swap; · exact .pure _
    rw [Comp.subst_bind, callV, subst_ask]
    refine Tame.bind (.ask (by exact z.req _ _ (partialInv_eq e))) fun o => ?_
    rcases o with _ | w
    · exact .pure _
    · dsimp only [id]; rw [subst_map]; exact (p _).map _
  | value i t' x =>
    simp only [transC]; cases at' i
    · exact .pure _
    simp only [Option.elim_some]
    split
    · rw [subst_map]; exact (p _).map _
    · exact .pure _
  | _ => exact .pure _

/-- **The front of a tame adversary.** `Tame.sim` and `Tame.simE` apply it to handlers with state. -/
theorem tame_advF (d) {A : RestS T M α} (h : ∀ m, TameA shut H H' (A m)) (ks) (sec : Fin u → Bytes) :
    Tame shut H H' (okV okCl) (advF T d A ks sec) := by
  refine Tame.bind ?_ fun _ => (h _).substBy (fun _ => rfl) fun g _ => tame_transC T z _ _ _ g
  induction failed u ks with
  | nil => exact .pure _
  | cons j l ih => exact Tame.bind (A := fcall (.inr (.inr (.corrupt j)))) (.ask (by exact trivial)) fun _ => ih

/-- The keys phase, when all hashes but the client proof's are answered from the functions. -/
theorem iter_mk₂ {rd rd' : ∀ q : (C.seeding N).Q, Comp Y RY ((C.seeding N).R q)}
    (e : ∀ q, wCl q = 0 → rd q = .pure (H (.inr q))) (e' : ∀ q, wCl q = 0 → rd' q = .pure (H' (.inr q)))
    (n) : SameP (via₂ rd) (via₂ rd') (iter (mk₂ T) n) := by
  induction n with
  | zero => exact .pure _
  | succ n ih =>
    refine ih.bind fun _ => SameP.bind (.subst (z.make ⟨?_, fun q => ?_, fun q => ?_⟩ _)) fun _ => .pure _
    · rintro (b | (q | q | q) | q) a <;> try rfl
      all_goals
        refine (subst_ask ..).trans ((e _ rfl).trans (Eq.trans ?_ ((subst_ask ..).trans (e' _ rfl)).symm))
        exact congrArg _ a
    · exact (subst_ask ..).trans (e _ rfl)
    · exact (subst_ask ..).trans (e' _ rfl)

end QPrf
end Final
end Sylvanite
