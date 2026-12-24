import Sylvanite.Proof.Math.Uc.Ghost
import Sylvanite.Proof.Math.Uc.RareInv
import Sylvanite.Proof.Math.Uc.Fixed
/-! The bookkeeper on the ghost under a fixed hash function, one operation at a time. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc
open Model Sylvanite.Comp Privacy
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A]
  [Fintype O] [Nonempty O]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {U : Aux P} {bytes : O → Bytes}
  {free : Q → Prop} {lim : ℕ∞} {n m : ℕ} {α β γ : Type} {H : Q → A}

/-- Two laws with a common marginal. -/
theorem lift_marginal {p : PMF α} {p' : PMF β} {f : α → γ} {g : β → γ} (h : p.map f = p'.map g) :
    Lift (fun a b => f a = g b) 0 p p' := by
  have := (Lift.of_map_eq (ε := 0) h).trans (Lift.of_map_eq (ε := 0) (rfl : p'.map g = _)).symm
  exact this.mono (fun a b ⟨c, x, y⟩ => x.trans y.symm) (by simp)

theorem of_pure {Q A α : Type} {H : Q → A} {a o : α} (h : May H (.pure a : Comp Q (fun _ => A) α) o) :
    o = a := by simpa [May] using h

abbrev GTrace (Q F : Type) := List (RQ Q (Name Q F))

/-- A named program on the one oracle, with its trace. -/
noncomputable def rtr (c : RProg Q (Name Q F) A β) (u : GTrace Q F) : Comp Q (fun _ => A) (β × GTrace Q F) :=
  (c.sim (fun x u => (·, x :: u) <$> Comp.ask x) u).subst RQ.semA

@[simp] theorem rtr_pure (a : β) (u : GTrace Q F) : rtr (A := A) (.pure a) u = .pure (a, u) := rfl
@[simp] theorem rtr_bind (c : RProg Q (Name Q F) A α) (f : α → RProg Q (Name Q F) A β) (u) :
    rtr (c >>= f) u = rtr c u >>= fun o => rtr (f o.1) o.2 := by simp [rtr]
@[simp] theorem rtr_map (c : RProg Q (Name Q F) A α) (f : α → β) (u) :
    rtr (f <$> c) u = (fun o => (f o.1, o.2)) <$> rtr c u := by simp [rtr]
theorem rtr_coin (p : PMF α) (u : GTrace Q F) : rtr (A := A) (coin p) u = (·, u) <$> coin p := rfl
/-- The trace grows by plain queries outside `p`. -/
def Grows' (p : Q → Prop) (u u' : GTrace Q F) : Prop :=
  (∀ x ∈ u, x ∈ u') ∧ ∀ x ∈ u', x ∈ u ∨ ∃ q, x = .plain q ∧ ¬ p q

theorem Grows'.refl (p : Q → Prop) (u : GTrace Q F) : Grows' p u u := ⟨fun _ h => h, fun _ h => .inl h⟩
theorem Grows'.trans {p : Q → Prop} {u u' u'' : GTrace Q F} (h : Grows' p u u') (h' : Grows' p u' u'') :
    Grows' p u u'' :=
  ⟨fun x e => h'.1 x (h.1 x e), fun x e => (h'.2 x e).elim (h.2 x) .inr⟩

theorem eval_rtr_plain (c : Comp Q (fun _ => A) β) (u : GTrace Q F) :
    ((rtr (gplain c) u).eval H).map Prod.fst = c.eval H := by
  induction c generalizing u with
  | pure a => simp [gplain, PMF.pure_map]
  | query q k ih => exact ih _ _
  | sample p k ih =>
    exact (PMF.map_bind ..).trans (congrArg _ (funext fun b => ih b u))

theorem may_rtr_plain {p : Q → Prop} {c : Comp Q (fun _ => A) β} (hc : Avoids c p) {u : GTrace Q F} {o}
    (h : May H (rtr (gplain c) u) o) : May H c o.1 ∧ Grows' p u o.2 := by
  refine ⟨by rw [May, ← eval_rtr_plain c u]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨o, h, rfl⟩, ?_⟩
  induction c generalizing u with
  | pure a => obtain rfl : o = (a, u) := may_pure.1 h
              exact .refl ..
  | query q k ih =>
    refine Grows'.trans ⟨fun x e => .tail _ e, fun x e => ?_⟩
      (ih _ (hc.query.2 _) (u := .plain q :: u) h)
    exact (List.mem_cons.1 e).symm.imp_right fun e => ⟨q, e, hc.query.1⟩
  | sample p k ih =>
    obtain ⟨b, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    exact ih b (Cost.of_sample hc b) h

/-- The ghost and the trace. -/
abbrev GLow (C : S.ClientSim) (F : Type) := Ghost C F × GTrace Q F

variable (U bytes) in
/-- A program of the bookkeeper on the one oracle. -/
noncomputable def glow (c : BProg Q A O F Leak β) (k : GLow C F) : Comp Q (fun _ => A) (β × GLow C F) :=
  c.sim (fun x k => (fun o => (o.1.1, o.1.2, o.2)) <$> rtr (ghostStep U bytes x k.1) k.2) k

@[simp] theorem glow_pure (a : β) (k) : glow U bytes (.pure a) k = .pure (a, k) := rfl
@[simp] theorem glow_bind (c : BProg Q A O F Leak α) (f : α → BProg Q A O F Leak β) (k) :
    glow U bytes (c >>= f) k = glow U bytes c k >>= fun o => glow U bytes (f o.1) o.2 := sim_bind ..
@[simp] theorem glow_map (c : BProg Q A O F Leak α) (f : α → β) (k) :
    glow U bytes (f <$> c) k = (fun o => (f o.1, o.2)) <$> glow U bytes c k := sim_map ..
theorem glow_op (q : Op Q F) (k) : glow U bytes (op q) k =
    (fun o => (o.1.1, o.1.2, o.2)) <$> rtr (ghost U bytes q k.1) k.2 := sim_ask ..
theorem glow_pub (c : Comp Q (fun _ => A) β) (k) : glow U bytes (pub c) k =
    (fun o => (o.1, k.1, o.2)) <$> rtr (gplain c) k.2 := by
  induction c generalizing k with
  | pure a => rfl
  | query q f ih => exact congrArg (Comp.query q) (funext fun a => ih a _)
  | sample p f ih => exact congrArg (Comp.sample p) (funext fun a => ih a _)

theorem may_pub {p : Q → Prop} {c : Comp Q (fun _ => A) β} (hc : Avoids c p) {k o}
    (h : May H (glow U bytes (pub c) k) o) : May H c o.1 ∧ o.2.1 = k.1 ∧ Grows' p k.2 o.2.2 := by
  rw [glow_pub] at h
  obtain ⟨o, h', rfl⟩ := may_map.1 h
  exact ⟨(may_rtr_plain hc h').1, rfl, (may_rtr_plain hc h').2⟩

theorem may_pub_ask {q : Q} {k o} (h : May H (glow U bytes (pub (Comp.ask q)) k) o) :
    o = (H q, k.1, .plain q :: k.2) := of_pure (H := H) h

theorem may_last {q k' k o} (h : May H (glow U bytes (op (.last q k')) k) o) :
    o = (H q, k.1, .named q k' :: k.2) := of_pure (H := H) h

variable (P H) in
/-- The reference of the key and the correct symbol under `H`. -/
def Sym (sv : S.Servers) (p : Triple) (o : Option (Bytes × F)) : Prop := May H (symbolAt P sv p) o

theorem avoids_symbolAt (hA : Apart U) (sv p) : Avoids (symbolAt P sv p) (P.read · ≠ none) := by
  unfold symbolAt; split
  exacts [((hA.symbol ..).mono fun _ => .inl).map _, .pure _]

theorem Sym.unique (hL : Laws U bytes H) {sv p o o'} (h : Sym P H sv p o) (h' : Sym P H sv p o') :
    o = o' := by
  unfold Sym symbolAt at h h'
  split at h
  · rename_i k e
    simp only [e] at h'
    obtain ⟨a, x, rfl⟩ := may_map.1 h
    obtain ⟨a', x', rfl⟩ := may_map.1 h'
    obtain ⟨c, hc, -⟩ := hL.symbol (P.key k.1) (S.ref k.1) p.2.1 p.2.2
    rw [Gives.eq hc x, Gives.eq hc x']
  · rename_i e
    simp only [e] at h'
    rw [may_pure.1 h, may_pure.1 h']

theorem may_test (hA : Apart U) {p r v k o} (h : May H (glow U bytes (op (.test p r v)) k) o) :
    ∃ c, Sym P H k.1.servers p c ∧ o.1 = decide (c.map Prod.snd = some v) ∧
      o.2.1 = { k.1 with tested := (p, fun _ => v) :: k.1.tested } ∧ Grows' (P.read · ≠ none) k.2 o.2.2 := by
  rw [glow_op, ghost, rtr_map, Functor.map_map] at h
  obtain ⟨o, h', rfl⟩ := may_map.1 h
  have := may_rtr_plain (avoids_symbolAt hA ..) h'
  exact ⟨_, this.1, rfl, rfl, this.2⟩

theorem may_out (hA : Apart U) {p δ nm k o} (h : May H (glow U bytes (op (.out p δ nm)) k) o) :
    ∃ c u, Sym P H k.1.servers p c ∧ o.2.1 = k.1 ∧ Grows' (P.read · ≠ none) k.2 u ∧
      o.1 = (P.split (H (P.last (c.elim [] Prod.fst, p.2.1, p.2.2, δ * c.elim 0 Prod.snd)))).1 ∧
      o.2.2 = .named (P.last (c.elim [] Prod.fst, p.2.1, p.2.2, δ * c.elim 0 Prod.snd)) nm :: u := by
  rw [glow_op, ghost, rtr_bind] at h
  obtain ⟨o, h', rfl⟩ := may_map.1 h
  obtain ⟨⟨c, u⟩, h1, h2⟩ := may_bind.1 h'
  have := may_rtr_plain (avoids_symbolAt hA ..) h1
  obtain rfl := of_pure (H := H) h2
  exact ⟨c, u, this.1, rfl, this.2, rfl, rfl⟩

theorem eval_srv (q : Srv) (k) :
    ((glow U bytes (op (.srv q)) k).eval H).map (fun o => (o.1, o.2.1.servers)) =
      (S.servers q k.1.servers).eval H := by
  rw [glow_op, ghost, rtr_map, Functor.map_map, eval_map, PMF.map_comp, ← eval_rtr_plain (F := F) (S.servers q k.1.servers) k.2]
  rfl

theorem may_srv {p : Q → Prop} {q : Srv} {k : GLow C F} (hc : Avoids (S.servers q k.1.servers) p) {o}
    (h : May H (glow U bytes (op (.srv q)) k) o) :
    May H (S.servers q k.1.servers) (o.1, o.2.1.servers) ∧
      o.2.1 = { k.1 with servers := o.2.1.servers } ∧ Grows' p k.2 o.2.2 := by
  rw [glow_op, ghost, rtr_map, Functor.map_map] at h
  obtain ⟨o, h', rfl⟩ := may_map.1 h
  have := may_rtr_plain hc h'
  exact ⟨this.1, rfl, this.2⟩

theorem gavoids_load (hA : Apart U) (l s) : Avoids (S.clients ⊤ (.load l) s) (P.read · ≠ none) := by
  cases l with
  | full pk r => exact (hA.validate ..).bind fun _ => .pure _
  | short sh r =>
    unfold Scheme.clients; dsimp only; split
    exacts [.pure _, (hA.stored ..).bind fun _ => .pure _]

theorem gmay_load (hA : Apart U) {l} {k : GLow C F} {o}
    (h : May H (glow U bytes (op (.cli (.load l))) k) o) :
    May H (S.clients ⊤ (.load l) k.1.clients) (o.1, o.2.1.clients) ∧
      o.2.1 = { k.1 with clients := o.2.1.clients } ∧ Grows' (P.read · ≠ none) k.2 o.2.2 := by
  rw [glow_op, ghost, rtr_map, Functor.map_map] at h
  obtain ⟨o, h', rfl⟩ := may_map.1 h
  have := may_rtr_plain (gavoids_load hA ..) h'
  exact ⟨this.1, rfl, this.2⟩

theorem avoids_onKey {p : Q → Prop} {s : S.Servers} {i} {d : β} {c}
    (h : ∀ k pk, Avoids (c k pk) p) : Avoids (S.onKey s i d c) p := by
  unfold Scheme.onKey; split
  exacts [(h _ _).map _, .pure _]

theorem gavoids_key (hA : Apart U) (src s) : Avoids (S.servers (.key src) s) (P.read · ≠ none) := by
  refine Avoids.bind ?_ fun o => ?_
  · rcases src with _ | ⟨j, l⟩
    · exact (Avoids.coin _).map _
    · unfold Scheme.newSeed; dsimp only; split
      exacts [.pure _, (Avoids.coin _).bind fun _ => (hA.derive ..).bind fun _ => .pure _]
  · rcases o with ⟨_ | seed, s⟩
    exacts [.pure _, (hA.keyGen _).bind fun _ => .pure _]

/-- A last query under an honest reference was asked without a name. -/
def Late (P : Shape S C O F) (b : Books F) (u : GTrace Q F) : Prop :=
  ∃ q a, .plain q ∈ u ∧ P.read q = some a ∧ some a.1 ∈ b.f.keys

variable (P H) in
/-- An output was filed at a point where the function has no value. -/
def Void (b : Books F) (sv : S.Servers) : Prop :=
  ∃ p ∈ b.ones ++ b.devs.map Prod.fst, (sv.keys[p.1]?.join).isSome ∧ Sym P H sv p none

variable (U bytes lim n m H) in
/-- One call of the environment. -/
noncomputable def gunder (q : ((Rom Q A).E ⊕ Q) ⊕ Call free) (s : Books F × GLow C F) :
    PMF (SumR (SumR (Rom Q A).RE fun _ => A) (Call.Ans (fun _ => A) Leak) q × Books F × GLow C F) :=
  ((glow U bytes (bookStep P bytes lim n m q s.1) s.2).eval H).map fun o => (o.1.1, o.1.2, o.2)

theorem mem_gunder {q : ((Rom Q A).E ⊕ Q) ⊕ Call free} {s o}
    (h : o ∈ (gunder U bytes lim n m H q s).support) :
    May H (glow U bytes (bookStep P bytes lim n m q s.1) s.2) ((o.1, o.2.1), o.2.2) := by
  obtain ⟨o, h', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact h'

theorem eval_g2 (Z : Env (Rom Q A) free Leak α) :
    ((traced (g2 U bytes lim n m Z)).subst RQ.semA).eval H =
      (Z.run (gunder U bytes lim n m H) ({}, {}, [])).map fun o => ((o.2.1, o.2.2.1), o.2.2.2) := by
  have : (traced (g2 U bytes lim n m Z)).subst RQ.semA = (fun o => ((o.1, o.2.1), o.2.2)) <$>
      glow U bytes (books P bytes lim n m Z) ({}, []) := by
    rw [g2, traced, sim_sim, subst_map, subst_sim, glow]
    congr 2; funext x k; rw [subst_map]; rfl
  rw [this, books, glow_map, Functor.map_map, eval_map, glow, sim_sim, eval_map, eval_sim, PMF.map_comp]
  congr 2; funext q s; rw [eval_map]; rfl

/-- Nothing happens after the end. -/
theorem gunder_over {q : ((Rom Q A).E ⊕ Q) ⊕ Call free} {s o} (hs : s.1.over)
    (h : o ∈ (gunder U bytes lim n m H q s).support) : o.2 = s := by
  have := mem_gunder h
  rcases q with (e | q) | q
  · exact e.elim
  all_goals
    rw [bookStep, if_pos hs] at this
    have := may_pure.1 this
    simp only [Prod.mk.injEq] at this
    exact Prod.ext this.1.2 this.2

end Sylvanite.Final.Uc
