import Sylvanite.Proof.Math.Quantum.KdfCore
import Sylvanite.Proof.Math.Final.Core
import Sylvanite.Proof.Math.Final.Basic
import Sylvanite.Proof.Math.Oracle.Tape
/-! Derived seeds are as good as fresh ones in the quantum random-oracle model. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Scheme
open Sylvanite.Comp hiding pure
open Privacy Quantum Model
variable {Q Q' A D Leak α : Type} {R' : Q' → Type} [DecidableEq Q] [Fintype A] [Nonempty A]
  [Fintype D] [Nonempty D] {M : Reg Q} {u : ℕ} (S : Scheme Q' R' Leak)
  (ι : ∀ q, Comp Q (fun _ => A) (R' q))

/-- The servers with other masters and labels. -/
def setML (s : S.Servers) (m : Log ℕ fun _ => Bytes) (l : List (ℕ × Bytes)) : S.Servers :=
  { s with masters := m, labels := l }

/-- KeyGen on a given seed. -/
def keyRest (seed : Bytes) (s : S.Servers) : Comp Q' R' ((Srv.key none).Ans Leak × S.Servers) := do
  let (l, k) ← S.keyGen seed
  pure (([l], k.map fun k => (k.2, S.ref k.1)), { s with keys := s.keys ++ [k] })

abbrev withDerive (der : Bytes → Bytes → Comp Q' R' Bytes) : Scheme Q' R' Leak :=
  { S with derive := der }

theorem map_pure' {X : Type} {RX : X → Type} {β γ} (f : β → γ) (a : β) :
    f <$> (Comp.pure a : Comp X RX β) = .pure (f a) := rfl

theorem request_derive (der) : (S.withDerive der).request = S.request := by
  funext sk pk t xs; unfold request; congr 1; funext ⟨_, o⟩; cases o <;> rfl

theorem session_derive (der) : (S.withDerive der).session = S.session := by
  funext sk pk t xs; unfold session; rw [request_derive]; congr 1; funext ⟨_, o⟩
  rcases o with _ | ⟨_, _⟩
  · rfl
  · rfl

theorem servers_setML (der) (g : Srv) (hg : ∀ p, g ≠ .key (some p)) (s : S.Servers) (m l) :
    (S.withDerive der).servers g (S.setML s m l) =
      (fun o => (o.1, S.setML o.2 m l)) <$> S.servers g s := by
  cases g with
  | key src =>
    cases src with
    | some p => exact absurd rfl (hg p)
    | none => simp [servers, newSeed, setML, map_pure']
  | finish j r =>
    simp only [servers, setML]
    rcases s.sessions[j]? with _ | _ | _ <;> simp [map_pure']
  | _ =>
    simp only [servers, onKey, setML]
    rcases s.keys[_]? with _ | _ | _ <;> simp [map_pure', request_derive, session_derive]

abbrev AX (M : Reg Q) (A Q' : Type) := (Op (fun _ : Q => A) M ⊕ Q') ⊕ Srv
abbrev AR (R' : Q' → Type) (Leak : Type) : AX M A Q' → Type := SumR (SumR OpR R') (Srv.Ans Leak)

/-- The game on the oracle `Q`. -/
noncomputable def onQ : ∀ x : AX M A Q', S.Servers →
    Prog (fun _ => A) M Q (fun _ => A) (AR R' Leak x × S.Servers)
  | .inl (.inl o), s => (·, s) <$> ask (Q := Op _ M ⊕ Q) (R := SumR OpR fun _ => A) (.inl o)
  | .inl (.inr q), s => (·, s) <$> liftR (ι q)
  | .inr g, s => liftR ((S.servers g s).subst ι)

theorem real_eq (B : ((qrom (fun _ => A) M).via ι).Adv Srv (Srv.Ans Leak) α) :
    S.real B = law (toGame (Prod.fst <$> Comp.sim (S.onQ ι) B {})) := by
  rw [← qrom_run_eq_law]
  have e : ∀ {β} (c : Comp Q (fun _ => A) β) t, (liftR c : Prog _ M Q _ β).run (qrom _ M).step t =
      c.run (fun q => (qrom _ M).step (.inr q)) t := fun c t => run_hon (M := qrom _ M) c t
  have h : exec (M := (qrom _ M).via ι) (fun q s => hon (S.servers q s)) =
      compose (S.onQ ι) (qrom (fun _ => A) M).step := by
    funext x s
    rcases x with (o | q) | g
    · simp only [compose, onQ]; erw [run_map, run_ask, PMF.map_comp]; rfl
    · simp only [compose, onQ]; erw [run_map, e, PMF.map_comp]; rfl
    · simp only [compose, onQ]; erw [e, run_subst]
      exact congrArg (PMF.map _) (run_hon (M := (qrom _ M).via ι) (S.servers g s.1) s.2)
  rw [real, serve_eq_drive, run_def]
  erw [run_def]
  refine congrArg _ (funext fun t => ?_)
  erw [run_map, run_map, run_drive, run_sim, h]
  rfl

variable (out : A → Bytes)

/-- The game with the derivations as calls; masters are numbered by first use. -/
noncomputable def viaK (u : ℕ) : ∀ x : AX M A Q', S.Servers × List (ℕ × Bytes) × List ℕ →
    Comp (KX A M u Bytes) KR (AR R' Leak x × S.Servers × List (ℕ × Bytes) × List ℕ)
  | .inr (.key (some p)), s =>
    if p ∈ s.2.1 then .pure (([], none), { s.1 with keys := s.1.keys ++ [none] }, s.2) else do
    let r ← if h : s.2.2.idxOf p.1 < u then
      ask (Q := KX A M u Bytes) (R := KR) (.inr (⟨_, h⟩, p.2)) else coin (PMF.uniformOfFintype A)
    (fun o => (o.1, o.2, p :: s.2.1, if p.1 ∈ s.2.2 then s.2.2 else s.2.2 ++ [p.1])) <$>
      liftL (liftR ((S.keyRest (out r) s.1).subst ι) : Prog _ M Q _ _)
  | x, s => (fun o => (o.1, o.2, s.2)) <$> liftL (S.onQ ι x s.1)

theorem sim_liftL (dv) {β} (c : Prog (fun _ => A) M Q (fun _ => A) β) (U) :
    (liftL c : Comp (KX A M u Bytes) KR β).sim (kdfP dv) U = (·, U) <$> c := by
  induction c with
  | pure a => rfl
  | query q k ih => exact congrArg _ (funext ih)
  | sample p k ih => exact congrArg _ (funext ih)

/-- The first `n` masters are those of `f`. -/
def mixM (u : ℕ) (f : Fin u → D) (n : ℕ) (ms : Fin u → D) : Fin u → D := fun a => if a.val < n then f a else ms a

variable {ι out} {enc : D → Bytes} (hm : S.master = (PMF.uniformOfFintype D).map enc)
  {der : Bytes → Bytes → Comp Q' R' Bytes} {dv : D → Bytes → Comp Q (fun _ => A) A}
  (hd : ∀ m l (τ : Type) (h : Q → τ → PMF (A × τ)) t,
    ((der (enc m) l).subst ι).run h t = (out <$> dv m l).run h t)
include hm hd

theorem eager {τ : Type} (h : ∀ x : Op (fun _ : Q => A) M ⊕ Q, τ → PMF (SumR OpR (fun _ => A) x × τ))
    (B : Comp (AX M A Q') (AR R' Leak) α) {n : ℕ} (hB : B.Cost (Sum.elim (fun _ => 0) Srv.wKey) n)
    (s : S.Servers) (m lab) (js : List ℕ) (U : List (Fin u × Bytes)) (f : Fin u → D) (t : τ)
    (hn : js.length + n ≤ u) (h1 : ∀ j ∉ js, m.get j = none)
    (h2 : ∀ (a : Fin u) j, j ∈ js → js.idxOf j = a → m.get j = some (enc (f a)))
    (hU : ∀ y ∈ U, ∃ j ∈ js, js.idxOf j = y.1 ∧ (j, y.2) ∈ lab) :
    ((B.sim ((S.withDerive der).onQ ι) (S.setML s m lab)).run h t).map (·.1.1) =
      (PMF.uniformOfFintype (Fin u → D)).bind fun ms =>
        (((B.sim (S.viaK ι out u) (s, lab, js)).sim
          (kdfP fun y => dv (mixM u f js.length ms y.1) y.2) U).run h t).map (·.1.1.1) := by
  induction B generalizing n s m lab js U f t with
  | pure a => simp [PMF.pure_map]
  | sample p k ih =>
    simp only [sim_sample, run_sample, PMF.map_bind]
    rw [PMF.bind_comm]
    exact congrArg _ (funext fun b => ih b (hB.of_sample b) s m lab js U f t hn h1 h2 hU)
  | query x k ih =>
    obtain ⟨n', rfl, hk⟩ := cost_of_query hB
    by_cases hx : ∀ p, x ≠ .inr (.key (some p))
    · have e1 : (S.withDerive der).onQ ι x (S.setML s m lab) =
          (fun o => (o.1, S.setML o.2 m lab)) <$> S.onQ ι x s := by
        rcases x with (o | q) | g
        · rfl
        · simp only [onQ, Functor.map_map]
        · simp only [onQ, S.servers_setML der g fun p e => hx p (e ▸ rfl), subst_map, liftR]
      have e2 : S.viaK ι out u x (s, lab, js) =
          (fun o => (o.1, o.2, lab, js)) <$> liftL (S.onQ ι x s) := by
        rcases x with x | g
        · rfl
        cases g with
        | key src => cases src; exacts [rfl, absurd rfl (hx _)]
        | _ => rfl
      simp only [sim_query, sim_bind, e1, e2, sim_map, sim_liftL, run_bind, run_map, PMF.map_bind,
        PMF.bind_map, Function.comp_def]
      rw [PMF.bind_comm]
      exact congrArg _ (funext fun o => ih _ (hk _) _ m lab js U f _ (by omega) h1 h2 hU)
    push Not at hx
    obtain ⟨⟨j, l⟩, rfl⟩ := hx
    have hn' : js.length + 1 + n' ≤ u := by simpa [Srv.wKey, add_assoc] using hn
    by_cases hp : (j, l) ∈ lab
    · simp only [sim_query, onQ, servers, newSeed, viaK, setML, if_pos hp]
      exact ih _ (hk _) { s with keys := s.keys ++ [none] } m lab js U f t (by omega) h1 h2 hU
    have ha : js.idxOf j < u := lt_of_le_of_lt List.idxOf_le_length (by omega)
    have hy : (⟨js.idxOf j, ha⟩, l) ∉ U := fun hy => by
      obtain ⟨j', a, b, c⟩ := hU _ hy
      by_cases hj : j ∈ js
      · exact hp ((List.idxOf_inj a).1 b ▸ c)
      · have := List.idxOf_lt_length_of_mem a
        rw [b] at this; simp [List.idxOf_eq_length hj] at this
    have eR : ∀ {β} (c : Comp Q (fun _ => A) β) t, (liftR c : Prog _ M Q _ β).run h t =
        c.run (fun q => h (.inr q)) t := fun c t => by rw [liftR, run_subst]; simp only [run_ask]
    -- both sides once the master `d` is known
    have key : ∀ (d : D) m' (js' : List ℕ) (f' : Fin u → D), js'.length ≤ js.length + 1 →
        (∀ i ∉ js', m'.get i = none) →
        (∀ (a : Fin u) i, i ∈ js' → js'.idxOf i = a → m'.get i = some (enc (f' a))) →
        (∀ i ∈ js, i ∈ js' ∧ js'.idxOf i = js.idxOf i) → j ∈ js' → js'.idxOf j = js.idxOf j →
        (((der (enc d) l).subst ι).run (fun q => h (.inr q)) t).bind (fun o =>
          (((S.keyRest o.1 s).subst ι).run (fun q => h (.inr q)) o.2).bind fun o =>
          (((k o.1.1).sim ((S.withDerive der).onQ ι) (S.setML o.1.2 m' ((j, l) :: lab))).run h
            o.2).map (·.1.1)) =
        (PMF.uniformOfFintype (Fin u → D)).bind fun ms =>
          ((dv d l).run (fun q => h (.inr q)) t).bind fun o =>
          (((S.keyRest (out o.1) s).subst ι).run (fun q => h (.inr q)) o.2).bind fun o =>
          ((((k o.1.1).sim (S.viaK ι out u) (o.1.2, (j, l) :: lab, js')).sim
            (kdfP fun y => dv (mixM u f' js'.length ms y.1) y.2) ((⟨_, ha⟩, l) :: U)).run h
              o.2).map (·.1.1.1) := by
      intro d m' js' f' a1 a2 a3 a4 a5 a6
      rw [hd, run_map, PMF.bind_map, PMF.bind_comm]
      congr 1; funext o
      rw [Function.comp, PMF.bind_comm]
      congr 1; funext o'
      refine ih _ (hk _) _ m' _ js' _ f' _ (by omega) a2 a3 fun y hy => ?_
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨j, a5, a6, by simp⟩
      · obtain ⟨i, b1, b2, b3⟩ := hU y hy
        exact ⟨i, (a4 i b1).1, (a4 i b1).2.trans b2, by simp [b3]⟩
    have L : ((((Comp.query (.inr (.key (some (j, l)))) k : Comp (AX M A Q') (AR R' Leak) α).sim
        ((S.withDerive der).onQ ι) (S.setML s m lab)).run h t).map (·.1.1)) =
        (ro (fun _ => S.master) j m).bind fun r =>
        (((der r.1 l).subst ι).run (fun q => h (.inr q)) t).bind (fun o =>
          (((S.keyRest o.1 s).subst ι).run (fun q => h (.inr q)) o.2).bind fun o =>
          (((k o.1.1).sim ((S.withDerive der).onQ ι) (S.setML o.1.2 r.2 ((j, l) :: lab))).run h
            o.2).map (·.1.1)) := by
      simp only [sim_query, onQ, servers, newSeed, setML, if_neg hp, run_bind, eR, keyRest,
        subst_bind, subst_coin, run_coin, PMF.map_bind, PMF.bind_bind, PMF.bind_map, bind_assoc',
        Function.comp_def, pure_def, subst_pure, run_pure, PMF.pure_bind]
    rw [L]
    simp only [sim_query, viaK, if_neg hp, dif_pos ha, sim_bind, sim_ask, kdfP, if_neg hy, sim_map,
      sim_liftL, run_bind, run_map, eR, PMF.map_bind, PMF.bind_map, PMF.bind_bind, Function.comp_def]
    by_cases hj : j ∈ js
    · rw [ro_of_some _ (h2 ⟨_, ha⟩ j hj rfl), PMF.pure_bind,
        key _ m js f (by omega) h1 h2 (fun _ h => ⟨h, rfl⟩) hj rfl]
      simp only [if_pos hj, mixM, if_pos (List.idxOf_lt_length_of_mem hj)]
    · have hl : js.idxOf j = js.length := List.idxOf_eq_length hj
      rw [ro_of_none _ (h1 j hj), hm, PMF.bind_map, PMF.bind_map,
        ← uniform_update (M := fun _ : Fin u => D) ⟨_, ha⟩]
      congr 1; funext d
      rw [Function.comp, Function.comp, key d _ (js ++ [j]) (Function.update f ⟨_, ha⟩ d) (by simp)
        (fun i hi => by
          simp only [List.mem_append, List.mem_singleton, not_or] at hi
          rw [Log.get_cons_ne hi.2, h1 i hi.1])
        (fun a i hi e => by
          by_cases hi' : i ∈ js
          · rw [List.idxOf_append_of_mem hi'] at e
            have := List.idxOf_lt_length_of_mem hi'
            rw [Log.get_cons_ne fun e' : i = j => hj (e' ▸ hi'), h2 a i hi' e,
              Function.update_of_ne fun e' => by simp [Fin.ext_iff] at e'; omega]
          · obtain rfl : i = j := by simpa [hi'] using hi
            obtain rfl : a = ⟨_, ha⟩ := Fin.ext (by simp [← e, List.idxOf_append_of_notMem hi', hl])
            simp)
        (fun i hi => ⟨by simp [hi], List.idxOf_append_of_mem hi⟩) (by simp)
        (by simp [List.idxOf_append_of_notMem hj, hl])]
      congr 1; funext ms
      have : mixM u f js.length (Function.update ms ⟨_, ha⟩ d) =
          mixM u (Function.update f ⟨_, ha⟩ d) (js ++ [j]).length ms := by
        funext a
        by_cases e : a = ⟨_, ha⟩
        · subst e; simp [mixM, hl]
        · have : a.val ≠ js.length := fun e' => e (Fin.ext (e'.trans hl.symm))
          simp only [mixM, Function.update_of_ne e, List.length_append, List.length_singleton]
          congr 1; simp; omega
      simp only [if_neg hj, this]
      congr 2
      simp [mixM, hl]

theorem eager_law (B : Comp (AX M A Q') (AR R' Leak) α)
    (hB : B.Cost (Sum.elim (fun _ => 0) Srv.wKey) u) :
    law (toGame (Prod.fst <$> B.sim ((S.withDerive der).onQ ι) {})) =
      (PMF.uniformOfFintype (Fin u → D)).bind fun ms => law (toGame (Prod.fst <$>
        (Prod.fst <$> B.sim (S.viaK ι out u) ({}, [], [])).sim (kdfP fun y => dv (ms y.1) y.2) [])) := by
  simp only [← qrom_run_eq_law]
  refine Eq.trans ?_ (PMF.bind_comm _ _ _)
  refine congrArg _ (funext fun t => ?_)
  have := S.eager (u := u) hm hd (qrom _ M).step B hB {} [] [] [] [] (fun _ => Classical.arbitrary _) t
    (by simp) (by simp) (by simp) (by simp)
  erw [run_map, PMF.map_comp]
  refine this.trans (congrArg _ (funext fun ms => ?_))
  erw [run_map, sim_map, run_map, PMF.map_comp, PMF.map_comp]
  rfl

omit hm hd
variable (ι) (pt : D → Bytes → Q)

open Classical in
/-- Counts the queries at a master's inputs. -/
noncomputable abbrev wAt (q : Q) : ℕ := if atMaster pt q then 1 else 0

/-- The program asks nothing at a master's inputs. -/
def Off {β} (c : Comp Q' R' β) : Prop := (c.subst ι).Cost (wAt pt) 0

variable {ι pt} in
theorem Off.bind {β γ} {c : Comp Q' R' β} {k : β → Comp Q' R' γ} (h : Off ι pt c)
    (hk : ∀ a, Off ι pt (k a)) : Off ι pt (c >>= k) := by
  rw [Off, subst_bind]; exact Cost.bind h hk
variable {ι pt} in
theorem Off.map {β γ} {c : Comp Q' R' β} (h : Off ι pt c) (f : β → γ) : Off ι pt (f <$> c) :=
  h.bind fun _ => .pure _ _

/-- Only `derive` and the adversary's queries reach a master's inputs. -/
structure OffMaster : Prop where
  hash : ∀ q, (ι q).Cost (wAt pt) 1
  keyGen : ∀ s, Off ι pt (S.keyGen s)
  upkeep : ∀ k, Off ι pt (S.upkeep k)
  blindEval : ∀ k t r, Off ι pt (S.blindEval k t r)
  evaluate : ∀ k t x, Off ι pt (S.evaluate k t x)
  verify : ∀ k t x y, Off ι pt (S.verify k t x y)
  validate : ∀ pk r, Off ι pt (S.validate pk r)
  blind : ∀ k t xs, Off ι pt (S.blind k t xs)
  finalize : ∀ st r, Off ι pt (S.finalize st r)

variable {S ι pt} (hQ : S.OffMaster ι pt)
include hQ

theorem OffMaster.servers (g : Srv) (hg : ∀ p, g ≠ .key (some p)) (s) : Off ι pt (S.servers g s) := by
  have on : ∀ {β} i (d : β) c, (∀ k pk, Off ι pt (c k pk)) → Off ι pt (S.onKey s i d c) := by
    intro β i d c h; unfold onKey; split
    exacts [(h _ _).map _, .pure _ _]
  have req : ∀ k pk t xs, Off ι pt (S.request k pk t xs) := fun k pk t xs =>
    (hQ.validate _ _).bind fun ⟨_, o⟩ => by cases o; exacts [.pure _ _, (hQ.blind ..).map _]
  cases g with
  | key src =>
    cases src with
    | some p => exact absurd rfl (hg p)
    | none =>
      exact Off.bind (Off.map (c := coin S.seed) (Cost.coin _ 0) _) fun ⟨o, _⟩ => by
        cases o; exacts [.pure _ _, (hQ.keyGen _).bind fun _ => .pure _ _]
  | corrupt => unfold Scheme.servers; refine on _ _ _ fun _ _ => ?_; exact .pure _ _
  | upkeep => unfold Scheme.servers; refine on _ _ _ fun _ _ => ?_; exact (hQ.upkeep _).map _
  | eval => unfold Scheme.servers; refine on _ _ _ fun _ _ => ?_; exact (hQ.blindEval ..).map _
  | value => unfold Scheme.servers; refine on _ _ _ fun _ _ => ?_; exact (hQ.evaluate ..).map _
  | check => unfold Scheme.servers; refine on _ _ _ fun _ _ => ?_; exact (hQ.verify ..).map _
  | session =>
    unfold Scheme.servers
    refine on _ _ _ fun _ _ => ?_
    refine Off.map ((req ..).bind fun ⟨_, o⟩ => ?_) _
    rcases o with _ | ⟨_, _⟩
    · exact .pure _ _
    · exact (hQ.blindEval ..).bind fun ⟨_, o⟩ => by
        cases o; exacts [.pure _ _, (hQ.finalize ..).bind fun _ => .pure _ _]
  | start => unfold Scheme.servers; exact (on _ _ _ fun _ _ => req ..).bind fun _ => .pure _ _
  | finish =>
    simp only [Scheme.servers]; split
    exacts [(hQ.finalize ..).map _, .pure _ _]

theorem OffMaster.viaK {w : KX A M u Bytes → ℕ} {a b : ℕ} {v : Op (fun _ : Q => A) M → ℕ}
    (h1 : ∀ o, w (.inl (.inl o)) ≤ v o) (h2 : ∀ q, w (.inl (.inr q)) ≤ a * wAt pt q)
    (h3 : ∀ y, w (.inr y) ≤ b) (x : AX M A Q') (s) : (S.viaK ι out u x s).Cost w
      (Sum.elim (Sum.elim v fun _ => a) (fun g => b * g.wKey) x) := by
  have up : ∀ {β} {c : Comp Q (fun _ => A) β} {n}, c.Cost (wAt pt) n →
      (liftL (liftR c : Prog _ M Q _ β) : Comp (KX A M u Bytes) KR β).Cost w (a * n) := fun h =>
    Cost.subst (w := fun x => w (.inl x)) (fun _ => Cost.ask _)
      (Cost.subst (fun q => (Cost.ask (w := fun x => w (.inl x)) (.inr q)).mono (h2 q)) (h.smul a))
  have srv : ∀ g, (∀ p, g ≠ .key (some p)) → ∀ n,
      ((fun o => (o.1, o.2, s.2)) <$> (liftL (S.onQ (M := M) ι (.inr g) s.1) :
        Comp (KX A M u Bytes) KR _)).Cost w n := fun g hg n =>
    ((up (hQ.servers g hg _)).map _).mono (by simp)
  rcases x with (o | q) | g
  · exact (((Cost.ask (w := w) (.inl (.inl o))).mono (h1 o)).map _).map _
  · refine Cost.map ?_ _
    simp only [onQ, liftL, subst_map]
    exact ((up (hQ.hash q)).map _).mono (by simp)
  cases g with
  | key src =>
    cases src with
    | none => exact srv _ (by simp) _
    | some p =>
      have rest : ∀ r, Off ι pt (S.keyRest r s.1) := fun r => (hQ.keyGen r).bind fun _ => .pure _ _
      simp only [Scheme.viaK]
      split
      · exact .pure _ _
      split
      · exact ((Cost.ask _).mono (h3 _)).bind' (fun _ => (up (rest _)).map _) (le_of_eq (mul_one b).symm)
      · exact (Cost.coin _ b).bind' (fun _ => (up (rest _)).map _) (le_of_eq (mul_one b).symm)
  | _ => exact srv _ (by simp) _

/-- **Derived seeds.** `pt m l` is the one input that `derive` hashes. -/
theorem kdfCore_qrom (hpt : ∀ m l m' l', pt m l = pt m' l' → m = m' ∧ l = l')
    (hm : S.master = (PMF.uniformOfFintype D).map enc)
    (hs : S.seed = (PMF.uniformOfFintype A).map out)
    (hd : ∀ m l, (S.derive (enc m) l).subst ι = out <$> ask (pt m l)) :
    S.KdfCore ((qrom (fun _ => A) M).via ι) fun T u => kdfErr D T u u := by
  intro α B T u hT hu
  rw [real_eq, real_eq]
  have e1 := S.eager_law (M := M) hm (der := S.derive) (dv := fun m l => ask (pt m l))
    (fun m l τ h t => by rw [hd]) B hu
  have e2 := S.eager_law (M := M) hm (ι := ι) (out := out) (der := fun _ _ => coin S.seed)
    (dv := fun _ _ => coin (PMF.uniformOfFintype A))
    (fun m l τ h t => by simp [hs, PMF.map_comp, Function.comp_def]) B hu
  rw [PMF.bind_const] at e2
  refine e1 ▸ e2 ▸ kdf_close hpt (Cost.map (Cost.sim (fun x s => ?_) hT _) _)
    (Cost.map (Cost.sim (fun x s => ?_) hu _) _)
  · refine (hQ.viaK (a := 1) (b := 0) (v := (qrom _ M).cost) (fun o => ?_) (fun q => ?_)
      (fun _ => le_rfl) x s).mono ?_
    · cases o <;> exact le_rfl
    · exact (one_mul _).ge
    · rcases x with (_ | _) | _ <;> first | exact le_rfl | exact (zero_mul _).le
  · refine (hQ.viaK (a := 0) (b := 1) (v := fun _ => 0) (fun _ => le_rfl) (fun _ => Nat.zero_le _)
      (fun _ => le_rfl) x s).mono ?_
    rcases x with (_ | _) | _ <;> first | exact le_rfl | exact (zero_mul _).le | exact (one_mul _).le

omit hQ in
/-- A program of honest parties runs alike in both models. -/
theorem run_hon_qrom {R : Q → Type} [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
    (ι : ∀ q, Comp Q R (R' q)) (c : Comp Q' R' α) :
    ((qrom R M).via ι).run (hon c) = ((rom Q R).via ι).run (hon c) := by
  have a : ∀ N : Model Q R, (N.via ι).run (hon c) = N.run (hon (c.subst ι)) := fun N => by
    simp only [run_def]
    exact congrArg _ (funext fun t => by rw [run_hon, run_subst]; exact congrArg (PMF.map _) (run_hon (M := N.via ι) c t))
  rw [a, a]
  refine (qrom_run _).trans ?_
  erw [den, sim_step_liftR]
  simp only [run_def, run_hon, Functor.map_map, id_map']
  exact (PMF.pure_bind _ _).symm

omit hQ in
theorem freshCore_qrom {R : Q → Type} [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
    {ι : ∀ q, Comp Q R (R' q)} {ε : ℝ≥0∞} (h : S.FreshCore ((rom Q R).via ι) ε) :
    S.FreshCore ((qrom R M).via ι) ε := by
  rwa [FreshCore, run_hon_qrom]

end Sylvanite.Final.Scheme
