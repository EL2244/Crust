import GyreHelped.Links.Proof.Follow.HandoffMasks
import GyreHelped.Engine.Proof.OneKey
/-! # A holder of setting B stores its key -/
noncomputable section
namespace GyreHelped.Links.Hand
open Classical Finset Function Common Common.Channels Polynomial GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {X : Ctx p L κ} {w w' : St p L κ} {s t s' t' : State p L}

theorem first_some (ok : p.Ok) : ∃ j ∈ p.first, j ∉ p.Ch := by
  have hM := OneKey.h_lt_M ok
  have hC : #p.Ch ≤ p.h := ok.2.2.2.2.1
  obtain ⟨j, hj⟩ := card_pos.1 ((OneKey.card_firstOut p.Ch (n := 1) (by omega)).symm ▸ Nat.one_pos)
  exact ⟨j, hj, (mem_filter.1 hj).2.1⟩
theorem head_J (ok : p.Ok) : ∃ j, (p.J 1).toList.head? = some j ∧ j ∉ p.Ch := by
  have hM := OneKey.h_lt_M ok
  have hC : #p.Ch ≤ p.h := ok.2.2.2.2.1
  have h1 : #(firstOut p.Ch (p.h - #p.Ch)) = p.h - #p.Ch := OneKey.card_firstOut _ (by omega)
  have h2 : #p.C' ≤ p.h := (Finset.card_union_le _ _).trans (by omega)
  have h3 : #(p.J 1) = 1 := OneKey.card_firstOut _ (by omega)
  obtain ⟨j, hj⟩ := card_eq_one.1 h3
  exact ⟨j, by simp [hj], OneKey.J_honest (n := 1) (by simp [hj])⟩
theorem keyProc_face (h : Shadow s t) (a r) : t.keyProc a r = (s.keyProc a r).map Proc.face := by
  rw [State.keyProc, h.keys, List.find?_map]; rfl
theorem keyProc_ideal (h : Rel X w s t) (a r) : w.I.keyProc a r = (s.keyProc a r).map (·.face.core) := by
  rw [Engine.State.keyProc, h.keys, List.find?_map]; rfl
theorem find_none {β : Type} {l : List (Fin p.N × Run p × β)} {i r} :
    (l.find? fun y => y.1 = i ∧ y.2.1 = r).isNone ↔ (i, r) ∉ l.map fun e => (e.1, e.2.1) := by
  simp only [Option.isNone_iff_eq_none, List.find?_eq_none, decide_eq_true_eq, List.mem_map, Prod.mk.injEq, not_exists, not_and]
theorem shares_congr {u v : ℕ → Fq} (h : ∀ k < heldCount p.N X.sl.d, u k = v k) : shares (p := p) X.sl u = shares X.sl v := by
  refine Prod.ext (funext fun k => h _ (k.2.trans_le (Nat.le_add_right _ _))) (funext fun i => funext fun k => ?_)
  refine congrArg X.sl.elt (funext fun c => h _ ?_)
  have a : (i.val * 256 + k.val + 1) * X.sl.d ≤ p.N * 256 * X.sl.d := Nat.mul_le_mul_right _ (by have := i.2; have := k.2; omega)
  have := c.2
  rw [heldCount]; rw [Nat.add_mul, one_mul] at a; omega
/-- The ideal game's key of a holder that has just stored. -/
theorem stored_key {I : Engine.State p L} {i r V pk} {y m : Fin p.M → List Fq} {st named : Fin p.M → ℕ → Fq}
    (hB : p.settingA = false) (hi : i ∉ p.Cs) (hn : (I.accepted.find? fun y => y.1 = i ∧ y.2.1 = r).isNone)
    (good : ∀ a, a ∉ p.Ch → ∃ x o, I.keyProc (.inl a) r = some x ∧ x.keyAt X.E X.sl X.ω V = .echo (.pass o) ∧ pk = (o.rho, o.t) ∧
      y a = (x.toHolders X.sl X.ω o).headD [] ∧ m a = (x.toHolders X.sl X.ω o).getD (i.val + 1) [] ∧
      st a = X.ω.streams r (.inr ()) 0 (.inl a) (.inr i))
    (bad : ∀ a ∈ p.Ch, named a = st a) :
    holderKey X.E X.sl X.ω { I with accepted := I.accepted ++ [(i, r, ⟨V, fun a => ((y a).getD · 0), m, named⟩)] } i r =
      some (shares X.sl (Deal.holderShare (fun a => ((y a).getD · 0)) fun a =>
        Deal.maskTaken (Deal.maskSeeds p.N p.T a.val) (fun _ => st a) i (m a)), pk) := by
  obtain ⟨j, hj, gj⟩ := head_J X.ok
  have kp (a) : Engine.State.keyProc { I with accepted := I.accepted ++ [(i, r, ⟨V, fun a => ((y a).getD · 0), m, named⟩)] } a r =
    I.keyProc a r := rfl
  obtain ⟨x, o, e1, e2, rfl, -⟩ := good j gj
  simp only [holderKey, hB, Bool.false_eq_true, if_false, List.find?_append, Option.isNone_iff_eq_none.1 hn, Option.none_or,
    List.find?_cons, and_self, decide_true, Option.bind_some, hj, kp, e1, e2, Option.map_some]
  refine congrArg (fun z => some (z, o.rho, o.t)) (shares_congr (X := X) fun k hk => ?_)
  refine sum_congr rfl fun a _ => congrArg _ ?_
  by_cases ha : a ∈ p.Ch
  · simp only [if_pos ha, bad a ha]
  obtain ⟨x', o', a1, a2, -, a3, a4, a5⟩ := good a ha
  obtain ⟨-, b1, b2⟩ := keyProc_mem a1
  have ms : x'.maskStreams X.ω i = st a := by
    rw [a5]; simp only [Proc.maskStreams, Proc.stream, b1, b2, Role.Bad, ha, hi, reduceCtorEq, and_false, if_false]
  simp only [if_neg ha, a1, a2, Option.bind_some, Option.map_some, Option.getD_some, a3, a4, Proc.toHolders, b1, List.headD_cons,
    List.getD_cons_succ]
  congr 1
  · rw [List.getD_eq_getElem _ _ (by simpa using hk)]; simp
  · rw [List.getD_eq_getElem _ _ (by simp)]; simp [Deal.maskTaken, ms]
theorem ideal_receive {i r rc} {I : Engine.State p L} (h : i ∉ p.Cs ∧ p.settingA = false ∧
    ((I.keyProc (.inr i) r).map (·.dealNamed ≠ [])) = some true ∧ (I.accepted.find? fun y => y.1 = i ∧ y.2.1 = r).isNone ∧
    ∀ a, a ∉ p.Ch → (a, .toHolder r rc.view i) ∈ I.said) :
    (X.ideal (.receive i r rc) I).2 = { I with accepted := I.accepted ++ [(i, r, rc)] } := by
  rw [ideal_eq _ (by simp)]
  simp only [answer, Engine.answerWith, eval_pure, if_pos h]

theorem moves_receive (O : Ops X) (F : Facts X) (i r kid pk y m τ) : Moves X (.receive i r kid pk y m τ) := fun w s t h => by
  have acc : (t.accepted.map fun e => (e.1, e.2.1)) = s.accepted.map fun e => (e.1, e.2.1) := by
    simpa [Function.comp_def] using congrArg (List.map fun e => (e.1, e.2.1)) h.shadow.accepted
  simp only [answerWith]
  refine Ctx.Sim.ite (by
    rw [find_none, find_none, acc, keyProc_face h.shadow]; cases s.keyProc (.inr i) r <;> simp [Proc.face]) (fun c => ?_)
    fun _ => .pure fun _ => ⟨rfl, h⟩
  obtain ⟨hB, c2, c3⟩ := c
  obtain ⟨x, hx, dealt⟩ := Option.map_eq_some_iff.1 c2
  have mem := List.mem_of_find?_eq_some hx
  have own := List.find?_some hx
  simp only [decide_eq_true_eq] at own dealt
  refine (O.tested w r _ _ τ h.wire fun _ => rfl).bind fun u _ w1 ⟨e, said, hw1, k1⟩ => ?_
  subst e
  have h1 := calm_none F h hw1 k1
  refine Ctx.Sim.ite .rfl (fun ok => ?_) fun _ => .pure fun _ => ⟨rfl, h1⟩
  have vouch (a) (g : a ∉ p.Ch) : ∃ V x o, LastEcho X w a r V kid x o ∧ pk = (o.rho, o.t) ∧ y a = (x.toHolders X.sl X.ω o).headD [] ∧
      m a = (x.toHolders X.sl X.ω o).getD (i.val + 1) [] ∧ (a, .toHolder r V i) ∈ w.I.said := by
    obtain ⟨j, -, e, -, i', V, x, o, e', v⟩ := h.made _ _ _ _ (said ok a g (by simp))
    cases F.partyInl _ _ e
    cases F.partyInr _ _ e'
    exact ⟨V, x, o, v⟩
  obtain ⟨j, hj, gj⟩ := first_some X.ok
  obtain ⟨V, xj, oj, ⟨l1, l2, l3, ⟨dg, n1, n2, n3⟩, -, l6⟩, -⟩ := vouch j gj
  have one (a) (g : a ∉ p.Ch) : ∃ x o, w.I.keyProc (.inl a) r = some x ∧ x.keyAt X.E X.sl X.ω V = .echo (.pass o) ∧ pk = (o.rho, o.t) ∧
      y a = (x.toHolders X.sl X.ω o).headD [] ∧ m a = (x.toHolders X.sl X.ω o).getD (i.val + 1) [] ∧
      (a, .toHolder r V i) ∈ w.I.said := by
    obtain ⟨V', x, o, ⟨a1, a2, a3, ⟨dg', b1, b2, b3⟩, -⟩, rest⟩ := vouch a g
    have e := h.wire.inj _ b1 _ n1 (b2.trans n2.symm)
    injection e with _ e
    subst e
    have e := b3.symm.trans n3
    injection e with e
    injection e with _ e
    cases F.sameKey _ h.reached h.coins r a j x xj V' V a1 l1 a2 l2 e (.inl ⟨_, a3⟩) (.inl ⟨_, l3⟩)
    exact ⟨x, o, a1, a3, rest⟩
  have hi : i ∉ p.Cs := by
    obtain ⟨n, hn⟩ := List.getElem?_of_mem (show x.face.core ∈ w.I.keys by rw [h.keys]; exact List.mem_map_of_mem mem)
    have := ((F.basic _ h.reached).1.keys n _ hn).1
    rwa [show x.face.core.party = .inr i from own.1] at this
  have up : w1.Up r (.inr i) := by have := (h1.key x mem).linked; rwa [own.1, own.2] at this
  refine (O.streams w1 r none 0 (.inr i) false (.inr ()) hw1 up (.inr hB) (.inl ⟨rfl, rfl⟩)).bind
    fun st _ w2 ⟨e, true', hw2, k2⟩ => ?_
  subst e
  have h2 := calm_none F h1 hw2 k2
  have eI : w2.I = w.I := k2.I.trans k1.I
  have kd : w2.c.kids r = some (kid, V) := k2.le.kids _ _ (k1.le.kids _ _ (l6 hj))
  refine (O.told w2 _ _ hw2 (by trivial) (by trivial)).bind fun _ _ w3 ⟨_, _, e3, hw3⟩ => .pure fun _ => ⟨rfl, ?_⟩
  have none' : (w2.I.accepted.find? fun y => y.1 = i ∧ y.2.1 = r).isNone := by rw [find_none, h2.accepted, ← find_none]; exact c3
  let rc : Received p := ⟨V, fun a => ((y a).getD · 0), m, fun a => mask st (.inl a)⟩
  have hd : (X.heard w2.c (.receive i r y m fun a => mask st (.inl a)) w2.I).2 = (X.ideal (.receive i r rc) w2.I).2 := by
    simp only [Ctx.heard, hear, kd, Option.elim]
    exact congrArg Prod.snd (heard_done _ _)
  have sp := F.step _ (.receive i r rc) h2.reached
  have co := F.coins _ (.receive i r rc) h2.reached h2.coins
  rw [hd] at e3
  rw [ideal_receive ⟨hi, hB, by rw [keyProc_ideal h2, hx]; simpa [Proc.face] using dealt, none', fun a g => by
    obtain ⟨_, _, _, _, _, _, _, sd⟩ := one a g; rw [eI]; exact sd⟩] at e3 sp co
  subst e3
  refine frame F h2 ⟨hw3, .refl _, sp.1, sp.2, co, rfl, rfl, rfl, rfl, by simp [St.at], by simp,
    { h.shadow with accepted := by rw [List.map_append, List.map_append, h.shadow.accepted]; rfl }, h2.spent, h2.nonces, h2.issued, h.caps.2.2,
    .inl ⟨rfl, rfl⟩, .inr ⟨i, r, _, rc, rfl, rfl, find_none.1 c3, ?_, ⟨V, kd⟩, x, hx, of_eq_true dealt⟩⟩
  refine stored_key hB hi none' (fun a g => ?_) fun a ha => if_pos ha
  obtain ⟨x, o, a1, a2, a3, a4, a5, -⟩ := one a g
  exact ⟨x, o, eI ▸ a1, a2, a3, a4, a5, true' (.inl a) g (.inl rfl)⟩
end GyreHelped.Links.Hand
