import Faest.QProof.IcmForgeBase
/-! The wrappers and the final tests, as programs that call the cipher. -/
namespace Faest.QI.Forge
open Prog hiding pure bind
open Ctx Ideal.Forge
variable {C : Ctx} {d : Nat} {α β : Type}

def Uses (C : Ctx) (G : C.Ciph → QProg C.WSig C.P.M d α) (p qs : Nat) : Prop :=
  ∃ B : C.QAdv C.WSig d α, (∀ E, B.given E = G E) ∧ B.Asks WQ.isSign qs ∧ B.Calls p (p * p + C.work 0 qs)

variable {G : C.Ciph → QProg C.WSig C.P.M d α} {p qs : Nat}

theorem Uses.map (h : Uses C G p qs) (f : α → β) : Uses C (fun E => (G E).bind fun a => .pure (f a)) p qs :=
  let ⟨B, e, a, c⟩ := h
  ⟨B.bind fun a => .pure (f a), fun E => by rw [QI.given_bind, e]; rfl, QProg.AtMost.map a f,
    QProg.AtMost.map c.1 f, QProg.AtMost.map c.2 f⟩

theorem Uses.unif {n} {G : C.Ciph → Fin (n + 1) → QProg C.WSig C.P.M d α} (h : ∀ i, Uses C (G · i) p qs) :
    Uses C (fun E => .unif n (G E)) p qs :=
  ⟨.unif n fun i => (h i).choose, fun E => congrArg (QProg.unif n) (funext fun i => (h i).choose_spec.1 E),
    fun i => (h i).choose_spec.2.1, fun i => (h i).choose_spec.2.2.1, fun i => (h i).choose_spec.2.2.2⟩

theorem Uses.memo (h : Uses C G p qs) {rho : Prog C.WSig C.Key} (hr : rho.AtMost (S := C.WSig) WQ.isSign 0) :
    Uses C (fun E => (C.withE E).memo rho (G E)) p qs := by
  obtain ⟨B, e, a, c⟩ := h
  refine Uses.map (G := fun E => (G E).simulate ((C.withE E).memoOracles rho) (fun _ _ => none) [])
    ⟨B.simulate (extQ fun q s => up (C.memoOracles rho q s)) (fun _ _ => none) [], fun E => ?_, ?_, ?_⟩ (·.1)
  · rw [given_extQ, e]
    congr 1; funext q s; rw [given_up]; cases q <;> rfl
  · have := asks_extQ (T := C.WSig) (P' := WQ.isSign) (a := 1) (h := fun q s => up (C.memoOracles rho q s))
      (fun q s => asks_up ?_) a (fun _ _ => none) []
    · rwa [Nat.one_mul] at this
    · cases q with
      | ro q => exact (atMost_ask (S := C.WSig) (p := WQ.isSign) (.ro q)).map fun a => (a, s)
      | sign msg =>
        refine AtMost.bind0 hr fun ρ => ?_
        split
        · trivial
        · exact (atMost_ask (S := C.WSig) (p := WQ.isSign) (.sign msg)).map fun σ => (σ, ((msg, ρ), σ) :: s)
  · have := calls_extQ (T := C.WSig) (a := 0) (h := fun q s => up (C.memoOracles rho q s))
      (fun q s => by rw [ite_self]; exact calls_up _) a c (fun _ _ => none) []
    rwa [Nat.zero_mul] at this

def punctC (C : Ctx) (sel : C.Key → Bool) : C.QAdv C.WSig d α → C.QAdv C.WSig d (Option α)
  | .pure a => .pure (some a)
  | .unif n k => .unif n fun i => punctC C sel (k i)
  | .query (.ask (.ro q)) k => if C.hitsKey sel q then .pure none else .query (.ask (.ro q)) fun r => punctC C sel (k r)
  | .query (.ask (.sign m)) k => .query (.ask (.sign m)) fun r => punctC C sel (k r)
  | .query (.call c) k => .query (.call c) fun r => punctC C sel (k r)
  | .query (.super u) k => .query (.super u) fun r => punctC C sel (k r)
  | .gate U h k => .gate U h (punctC C sel k)
  | .measure b k => .measure b fun r => punctC C sel (k r)
  | .qquery x put h k => .measure (fun w => C.hitsKey sel (x w)) fun hit =>
      if hit then .pure none else .qquery x put h (punctC C sel k)

def pickC (C : Ctx) (sel : C.Key → Bool) : C.QAdv C.WSig d α → Nat → C.QAdv C.WSig d Bool
  | .pure _, _ => .pure false
  | .unif n k, i => .unif n fun j => pickC C sel (k j) i
  | .query (.ask (.ro q)) k, i =>
    if q.tag = .H3 then
      (if i = 0 then .pure (C.hitsKey sel q) else .query (.ask (.ro q)) fun r => pickC C sel (k r) (i - 1))
    else .query (.ask (.ro q)) fun r => pickC C sel (k r) i
  | .query (.ask (.sign m)) k, i => .query (.ask (.sign m)) fun r => pickC C sel (k r) i
  | .query (.call c) k, i => .query (.call c) fun r => pickC C sel (k r) i
  | .query (.super u) k, i => .query (.super u) fun r => pickC C sel (k r) i
  | .gate U h k, i => .gate U h (pickC C sel k i)
  | .measure b k, i => .measure b fun r => pickC C sel (k r) i
  | .qquery x put h k, i =>
    if (List.finRange d).any fun w => (x w).tag = .H3 then
      (if i = 0 then .measure (fun w => C.hitsKey sel (x w)) .pure else .qquery x put h (pickC C sel k (i - 1)))
    else .qquery x put h (pickC C sel k i)

theorem given_punctC (E : C.Ciph) (sel) (B : C.QAdv C.WSig d α) :
    (punctC C sel B).given E = (C.withE E).punct sel (B.given E) := by
  induction B with
  | pure a => rfl
  | unif j k ih => exact congrArg (QProg.unif j) (funext ih)
  | query q k ih =>
    rcases q with (q | m) | c | u
    · show QProg.given E (if C.hitsKey sel q then _ else _) = if C.hitsKey sel q then _ else _
      split
      · rfl
      · exact congrArg (QProg.query (S := C.WSig) (.ro q)) (funext ih)
    · exact congrArg (QProg.query (S := C.WSig) (.sign m)) (funext ih)
    · exact ih _
    · exact congrArg (QProg.gate _ _) (ih ())
  | gate U h k ih => exact congrArg (QProg.gate _ _) ih
  | measure b k ih => exact congrArg (QProg.measure b) (funext ih)
  | qquery x put h k ih =>
    refine congrArg (QProg.measure _) (funext fun r => ?_)
    cases r
    · exact congrArg (QProg.qquery x put h) ih
    · rfl

theorem given_pickC (E : C.Ciph) (sel) (B : C.QAdv C.WSig d α) (i) :
    (pickC C sel B i).given E = (C.withE E).pick sel (B.given E) i := by
  induction B generalizing i with
  | pure a => rfl
  | unif j k ih => exact congrArg (QProg.unif j) (funext fun l => ih l i)
  | query q k ih =>
    rcases q with (q | m) | c | u
    · show QProg.given E (if q.tag = .H3 then (if i = 0 then _ else _) else _) =
        if q.tag = .H3 then (if i = 0 then _ else _) else _
      split
      · split
        · rfl
        · exact congrArg (QProg.query (S := C.WSig) (.ro q)) (funext fun r => ih r _)
      · exact congrArg (QProg.query (S := C.WSig) (.ro q)) (funext fun r => ih r _)
    · exact congrArg (QProg.query (S := C.WSig) (.sign m)) (funext fun r => ih r _)
    · exact ih _ _
    · exact congrArg (QProg.gate _ _) (ih () _)
  | gate U h k ih => exact congrArg (QProg.gate _ _) (ih _)
  | measure b k ih => exact congrArg (QProg.measure b) (funext fun r => ih r _)
  | qquery x put h k ih =>
    show QProg.given E (if (List.finRange d).any (fun w => (x w).tag = .H3) then (if i = 0 then _ else _) else _) =
      if (List.finRange d).any (fun w => (x w).tag = .H3) then (if i = 0 then _ else _) else _
    split
    · split
      · rfl
      · exact congrArg (QProg.qquery x put h) (ih _)
    · exact congrArg (QProg.qquery x put h) (ih _)

variable {P : (C.WSig.qcipher C.P.lam 128 d).Q → Bool} {P' : Query → Bool}

theorem atMost_punctC (sel) {B : C.QAdv C.WSig d α} : ∀ {n}, B.AtMost P P' n → (punctC C sel B).AtMost P P' n := by
  induction B with
  | pure a => intro _ _; trivial
  | unif j k ih => exact fun h i => ih i (h i)
  | query q k ih =>
    intro n h
    rw [QProg.atMost_query] at h
    have := QProg.atMost_query (k := fun r => punctC C sel (k r)).2 ⟨h.1, fun r => ih r (h.2 r)⟩
    rcases q with (q | m) | c | u
    · unfold punctC; split
      · trivial
      · exact this
    all_goals exact this
  | gate U hU k ih => exact fun h => ih h
  | measure b k ih => exact fun h r => ih r (h r)
  | qquery x put hk k ih =>
    intro n h r
    rw [QProg.atMost_qquery] at h
    cases r
    · exact QProg.atMost_qquery.2 ⟨h.1, ih h.2⟩
    · trivial

theorem atMost_pickC (sel) {B : C.QAdv C.WSig d α} : ∀ {n} i, B.AtMost P P' n → (pickC C sel B i).AtMost P P' n := by
  induction B with
  | pure a => intro _ _ _; trivial
  | unif j k ih => exact fun i h l => ih l i (h l)
  | query q k ih =>
    intro n i h
    rw [QProg.atMost_query] at h
    have := fun i => QProg.atMost_query (k := fun r => pickC C sel (k r) i).2 ⟨h.1, fun r => ih r i (h.2 r)⟩
    rcases q with (q | m) | c | u
    · unfold pickC; split
      · split
        · trivial
        · exact this _
      · exact this _
    all_goals exact this _
  | gate U hU k ih => exact fun i h => ih i h
  | measure b k ih => exact fun i h r => ih r i (h r)
  | qquery x put hk k ih =>
    intro n i h
    rw [QProg.atMost_qquery] at h
    unfold pickC; split
    · split
      · exact fun _ => trivial
      · exact QProg.atMost_qquery.2 ⟨h.1, ih _ h.2⟩
    · exact QProg.atMost_qquery.2 ⟨h.1, ih _ h.2⟩

theorem Uses.punct (h : Uses C G p qs) (sel : C.Key → Bool) : Uses C (fun E => (C.withE E).punct sel (G E)) p qs :=
  let ⟨B, e, a, c⟩ := h
  ⟨punctC C sel B, fun E => by rw [given_punctC, e], atMost_punctC sel a, atMost_punctC sel c.1, atMost_punctC sel c.2⟩

theorem Uses.pick (h : Uses C G p qs) (sel : C.Key → Bool) (i) : Uses C (fun E => (C.withE E).pick sel (G E) i) p qs :=
  let ⟨B, e, a, c⟩ := h
  ⟨pickC C sel B i, fun E => by rw [given_pickC, e], atMost_pickC sel i a, atMost_pickC sel i c.1, atMost_pickC sel i c.2⟩

/-! ### The final tests -/

def verifyBitsO (C : Ctx) (pk : PK C.P) (msg s : Bits) : C.Adv C.O Bool :=
  match Signature.parse C.P s with
  | none => .pure false
  | some σ => verifyO C pk msg σ

def chalsO (C : Ctx) (pk : PK C.P) (msg : Bits) (σ : Signature C.P) : C.Adv C.O (C.Mu × C.Ch1 × C.Ch2) :=
  (up (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam))).bind fun mu => (up (C.hash .H4 (C.zH4 σ.ivpre mu) 128)).bind fun iv =>
    (up (C.uhash iv)).bind fun uh =>
      (reconstructO C iv uh (σ.ch3.setWidth _) σ.coms σ.nodes.toList σ.c σ.cmult).bind fun rc =>
        up ((C.hash .H21 (C.z1 mu rc.com σ.c σ.cmult σ.ivpre) _).bind fun ch1 =>
          (C.hash .H22 (C.z2 ch1 σ.ut (C.dTilde ch1 rc (C.delta (σ.ch3.setWidth _)) σ.ut) σ.d) _).bind fun ch2 =>
            .pure (mu, ch1, ch2))

theorem given_verifyBitsO (E : C.Ciph) (pk msg s) :
    (verifyBitsO C pk msg s).given E = (C.withE E).verifyBits pk msg s := by
  unfold verifyBitsO verifyBits
  rw [show Signature.parse (C.withE E).P s = Signature.parse C.P s from rfl]
  cases Signature.parse C.P s
  · rfl
  · exact given_verifyO E ..

theorem given_chalsO (E : C.Ciph) (pk msg σ) : (chalsO C pk msg σ).given E = (C.withE E).chals pk msg σ := by
  simp only [chalsO, chals, bind_eq, pure_eq, Ideal.given_bind, given_up]
  congr 1; funext mu; congr 1; funext iv; congr 1; funext uh
  rw [reconstructO_maps E, bind_assoc']
  rfl

theorem calls_verifyBitsO (hP : ParamsOK C.P) (pk msg s) : (verifyBitsO C pk msg s).Calls C.W := by
  unfold verifyBitsO; split
  · trivial
  · exact calls_verifyO hP _ _ _

theorem calls_chalsO (hP : ParamsOK C.P) (pk msg σ) : (chalsO C pk msg σ).Calls C.W :=
  AtMost.bind0 (calls_up _) fun _ => AtMost.bind0 (calls_up _) fun _ => AtMost.bind0 (calls_up _) fun _ =>
    (calls_reconstructO hP ..).bind (m := 0) fun _ => calls_up _

variable {A : C.QIForger} {q qs : Nat} (h : A.Bounded q qs)
include h
theorem uses_run (pk : PK C.P) : Uses C (fun E => (A.given E).run pk) q qs := ⟨A.run pk, fun _ => rfl, (h pk).2.1, (h pk).2.2⟩
theorem fam_rand : FamOK C (fun E => (C.withE E).famRand (A.given E)) q qs := fun _ pk =>
  (uses_run h pk).memo (atMost_bits _ _)
theorem fam_fixed : FamOK C (fun E => (C.withE E).famFixed (A.given E)) q qs := fun _ pk =>
  (uses_run h pk).memo (rho := .pure 0) trivial
theorem fam_punct : FamOK C (fun E => (C.withE E).famPunct (A.given E)) q qs := fun sel pk =>
  (((uses_run h pk).memo (rho := .pure 0) trivial).punct sel).map fun r => r.getD ([], [])
theorem fam_find : FamOK C (fun E => (C.withE E).famFind (A.given E)) q qs := fun sel pk =>
  (((uses_run h pk).memo (rho := .pure 0) trivial).punct sel).map fun r => r.isNone
theorem fam_pick (n : Nat) : FamOK C (fun E => (C.withE E).famPick (A.given E) n) q qs := fun sel pk =>
  Uses.unif (n := n - 1) fun i => ((uses_run h pk).memo (atMost_bits _ _)).pick sel i
omit h
theorem fin_euf (hP : ParamsOK C.P) : FinOK C Ctx.finEuf := fun pk r v =>
  ⟨(verifyBitsO C pk r.1 r.2).bind fun ok => (chalsO C pk r.1 (Signature.read C.P r.2)).bind fun c =>
      .pure (ok && v.all fun x => x.1 != c.1 && x.2.1 != c.2.1 && x.2.2.1 != c.2.2),
    fun E => by simp only [Ideal.given_bind, given_verifyBitsO, given_chalsO]; rfl,
    ((calls_verifyBitsO hP _ _ _).bind fun _ => (calls_chalsO hP _ _ _).map _).mono (by omega)⟩
theorem fin_suf (hP : ParamsOK C.P) : FinOK C Ctx.finSuf := fun pk r v =>
  ⟨(verifyBitsO C pk r.1 r.2).bind fun ok => (up (C.hash .H20 (C.z0 pk r.1) (2 * C.P.lam))).bind fun mu =>
      .pure (ok && v.all fun x => !(x.1 == mu && x.2.2.2 == some r.2)),
    fun E => by simp only [Ideal.given_bind, given_verifyBitsO, given_up]; rfl,
    ((calls_verifyBitsO hP _ _ _).bind (m := 0) fun _ => (calls_up _).map _).mono (by omega)⟩
theorem fin_bit : FinOK C Ctx.finBit := fun _ a _ => ⟨.pure a, fun _ => rfl, trivial⟩

end Faest.QI.Forge
