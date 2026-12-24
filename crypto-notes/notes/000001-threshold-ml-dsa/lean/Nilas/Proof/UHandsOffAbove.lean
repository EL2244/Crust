import Nilas.Proof.UHandsOn
/-! # Step D, moves off run `u`: the two hosts of signers on the calls of the left host

The left host calls a signer only for a target, whose number is above `u`, and otherwise only `H`. On such calls the signers of
game `u + 1` and those that draw their real shares late take the same steps, from states that agree above `u`. -/
noncomputable section
namespace Nilas.U.Hands
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ}

/-- A call of `H`, or a move of a signer above `u`. -/
def AboveMove (u : ℕ) : Many.Move (Pad P.b) (Mat × Pad P.b) → Prop
  | .hash _ => True
  | .signer ℓ _ => u < ℓ
  | .new => False
/-- The program calls `H` and the signers above `u` alone. -/
def Above (u : ℕ) {α : Type} : Low P I α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Above u (k b)
  | .ask (.inl m) k => AboveMove u m ∧ ∀ r, Above u (k r)
  | .ask (.inr _) k => ∀ r, Above u (k r)
theorem Above.pure {u : ℕ} {α : Type} (a : α) : Above u (pure a : Low P I α) := trivial
theorem Above.bind {u : ℕ} {α β : Type} {p : Low P I α} {f : α → Low P I β} (hp : Above u p) (hf : ∀ a, Above u (f a)) :
    Above u (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih =>
    rcases x with m | z
    · exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
    · exact fun r => ih r (hp r)
theorem Above.map {u : ℕ} {α β : Type} {p : Low P I α} (f : α → β) (hp : Above u p) : Above u (f <$> p) :=
  hp.bind fun _ => trivial
theorem Above.sample {u : ℕ} {α : Type} (q : PMF α) : Above u (Common.sample q : Low P I α) := fun _ => trivial
theorem Above.side {u : ℕ} (z : Local P I) : Above u (Nilas.U.side P I z) := fun _ => trivial
theorem Above.many {u : ℕ} {m : Many.Move (Pad P.b) (Mat × Pad P.b)} (h : AboveMove u m) : Above u (Nilas.U.many P I m) :=
  ⟨h, fun _ => trivial⟩
theorem Above.point {u : ℕ} (x : Point I.PK P.b) : Above u (Nilas.U.point P I x) := by
  cases x <;> first | exact Above.many (m := .hash _) trivial | exact Above.side _
theorem Above.boxed {u : ℕ} {α : Type} (J : Set (Handle P U)) (p : Steps.Boxed P I U α) (b : Box P U) :
    Above u (Nilas.U.boxed P I U J p b) := by
  induction p generalizing b with
  | ret a => trivial
  | draw q k ih => exact fun x => ih x b
  | ask y k ih =>
    rcases y with c | x
    · show Above u ((Veiled.lateHost J c b).via (fun z => Nilas.U.side P I (.inr z)) >>= fun r => Nilas.U.boxed P I U J (k r.1) r.2)
      refine Above.bind ?_ fun r => ih r.1 r.2
      induction Veiled.lateHost J c b with
      | ret a => trivial
      | draw q k' ih' => exact fun x => ih' x
      | ask z k' ih' => exact fun r => ih' r
    · show Above u (((·, b) <$> Nilas.U.point P I x) >>= fun r => Nilas.U.boxed P I U J (k r.1) r.2)
      exact Above.bind (Above.map _ (Above.point x)) fun r => ih r.1 r.2

theorem Above.mapM {u : ℕ} {α β : Type} {f : α → Low P I β} (hf : ∀ a, Above u (f a)) :
    ∀ l : List α, Above u (l.mapM f)
  | [] => trivial
  | a :: l => by
    rw [List.mapM_cons]
    exact Above.bind (hf a) fun _ => Above.bind (Above.mapM hf l) fun _ => trivial
theorem Above.padOf {u : ℕ} (b : Box P U) (x : Label) (d : Dig) : Above u (Nilas.U.padOf P I b x d) := by
  unfold Nilas.U.padOf; split
  · trivial
  · exact Above.side _
theorem Above.othersShare {u : ℕ} (b : Box P U) (h S ds g place) : Above u (Nilas.U.othersShare P I b h S ds g place) :=
  Above.bind (Above.mapM (fun x => by split <;> first | trivial | exact Above.map _ (Above.padOf b _ _)) _) fun _ => trivial
theorem Above.othersNonce {u : ℕ} (b : Box P U) (h S ds g place) : Above u (Nilas.U.othersNonce P I b h S ds g place) :=
  Above.bind (Above.mapM (fun x => by split <;> first | trivial | exact Above.map _ (Above.padOf b _ _)) _) fun _ => trivial
theorem Above.showAs {u : ℕ} (b : Box P U) (ℓ k x d pad) : Above u (Nilas.U.showAs P I b ℓ k x d pad) :=
  fun _ => trivial
theorem Above.plain {u : ℕ} (J : Set (Handle P U)) (x : Move P I) (d : Desk P I U) : Above u (Nilas.U.plain P I J x d) :=
  Above.map _ (Above.boxed J _ _)
/-- **The left host calls the signers above `u` alone**: its targets start at `u + 1`. -/
theorem above_host (u : ℕ) (J : Set (Handle P U)) (pick : ℕ) (x : Move P I) (d : Desk P I U) :
    Above u (host P I J pick (u + 1) x d) := by
  cases x with
  | point x => exact Above.map _ (Above.boxed _ _ _)
  | offer p L i => exact Above.map _ (Above.plain _ _ _)
  | «open» ℓ S ds salt sum terms =>
    simp only [host]
    split
    · rename_i r _
      split_ifs with c
      · unfold openTarget
        refine Above.bind (Above.boxed _ _ _) fun y => ?_
        split
        · exact Above.bind (Above.map _ (Above.boxed _ _ _)) fun b => Above.bind (Above.othersShare _ _ _ _ _ _) fun _ =>
            Above.bind (Above.many (show u < ℓ by omega)) fun _ => Above.bind (Above.showAs _ _ _ _ _ _) fun _ => trivial
        · trivial
      · exact Above.plain _ _ _
    · exact Above.plain _ _ _
  | commit ℓ => exact Above.plain _ _ _
  | finish ℓ ops => exact Above.map _ (Above.plain _ _ _)
  | reveal ℓ n salt ds sum ctx M =>
    simp only [host]
    split
    · rename_i r _
      refine Above.map _ ?_
      split_ifs with c
      · unfold revealTarget
        refine Above.bind (Above.boxed _ _ _) fun y => ?_
        split
        · exact Above.bind (Above.map _ (Above.boxed _ _ _)) fun b => Above.bind (Above.othersNonce _ _ _ _ _ _) fun _ =>
            Above.bind (Above.many (show u < ℓ by omega)) fun _ => Above.bind (Above.showAs _ _ _ _ _ _) fun _ => trivial
        · trivial
      · exact Above.plain _ _ _
    · exact Above.plain _ _ _
  | answer ℓ n ops =>
    simp only [host]
    refine Above.bind (Above.plain _ _ _) fun y => ?_
    split_ifs with c
    · exact Above.bind (Above.many (show u < ℓ by omega)) fun _ => trivial
    · trivial
  | corrupt p => exact Above.map _ (Above.plain _ _ _)
  | other p ctx M => exact Above.plain _ _ _

/-! ## The two hosts of signers -/
/-- The signers' states agree above `u`, where no signer is real. -/
structure Agree (u : ℕ) (tL tR : Signers P) : Prop where
  (a : tL.1 = tR.1) (table : tL.2.table = tR.2.table) (slots : ∀ ℓ, u < ℓ → tL.2.slots ℓ = tR.2.slots ℓ)
  (notReal : ∀ ℓ st, u < ℓ → tR.2.slots ℓ ≠ some (.real st)) (next : tL.2.next = tR.2.next)
  (shifts : tL.2.shifts = tR.2.shifts)
/-- The right state after the left one moved: the table and the signers above `u` are the left's. -/
def glue (u : ℕ) (tR t' : Signers P) : Signers P :=
  (tR.1, { tR.2 with table := t'.2.table, slots := fun ℓ => if u < ℓ then t'.2.slots ℓ else tR.2.slots ℓ })
theorem glue_self {u : ℕ} {tL tR : Signers P} (h : Agree u tL tR) : glue u tR tL = tR := by
  obtain ⟨a, ⟨T, sl, sh, nx⟩⟩ := tR
  obtain ⟨a', ⟨T', sl', sh', nx'⟩⟩ := tL
  obtain ⟨ea, et, es, -, -, -⟩ := h
  simp only at ea et es
  subst et
  simp only [glue, Prod.mk.injEq, Many.Desk.mk.injEq, true_and, and_true]
  funext ℓ
  split_ifs with c
  · exact es ℓ c
  · rfl
theorem glue_glue (u : ℕ) (tR t' t'' : Signers P) : glue u (glue u tR t') t'' = glue u tR t'' := by
  simp only [glue, Prod.mk.injEq, Many.Desk.mk.injEq, true_and, and_true]
  funext ℓ; split_ifs <;> rfl
variable {W : Widths} {γ : (z : All P I) → All.Ans P I z} {α : Type}
theorem runAt_askL (mh : (x : Many.Move (Pad P.b) (Mat × Pad P.b)) → Signers P → Prg (x.Reply × Signers P)) (m)
    (k : Two Many.Move.Reply (Local.Ans P I) (.inl m) → Low P I α) (t : Signers P) :
    runAt mh γ (.ask (.inl m) k) t = (fixed (fun y => γ (.inr y)) (mh m t)).bind fun r => runAt mh γ (k r.1) r.2 := by
  show fixed γ (Hop.second (mh m t) >>= fun r => (k r.1).serve (Hop.under (Local.Ans P I) mh) r.2) = _
  rw [fixed_bind, fixed_second]
  rfl
/-- One move of a signer above `u`, or a call of `H`. -/
theorem move_agree (s s' u : ℕ) {m : Many.Move (Pad P.b) (Mat × Pad P.b)} (hm : AboveMove u m) {tL tR : Signers P}
    (h : Agree u tL tR) (g : Bytes → Out) :
    fixed g (manyHostL P U W s' m tR) = (fixed g (manyHost P U W s m tL)).map (fun y => (y.1, glue u tR y.2)) ∧
      ∀ y ∈ (fixed g (manyHost P U W s m tL)).support, Agree u y.2 (glue u tR y.2) := by
  have keep (q : Prg m.Reply) (eR : manyHostL P U W s' m tR = (·, tR) <$> q) (eL : manyHost P U W s m tL = (·, tL) <$> q) :
      fixed g (manyHostL P U W s' m tR) = (fixed g (manyHost P U W s m tL)).map (fun y => (y.1, glue u tR y.2)) ∧
        ∀ y ∈ (fixed g (manyHost P U W s m tL)).support, Agree u y.2 (glue u tR y.2) := by
    rw [eR, eL, fixed_map, fixed_map, PMF.map_comp]
    have e : ((fun y => (y.1, glue u tR y.2)) ∘ fun x : m.Reply => (x, tL)) = fun x => (x, tR) := by
      funext x; simp only [Function.comp, glue_self h]
    refine ⟨by rw [e], fun y hy => ?_⟩
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    rw [glue_self h]; exact h
  cases m with
  | hash y =>
    refine keep (ShortLived.look tR.2.table y) (manyHostL_hash ..) ?_
    rw [manyHost_hash, h.table]
  | new => exact hm.elim
  | signer ℓ m' =>
    have hu : u < ℓ := hm
    have hs := h.slots ℓ hu
    rcases e : tR.2.slots ℓ with _ | (st | ⟨p, t, ss⟩)
    · have e' : tL.2.slots ℓ = none := hs.trans e
      refine keep (Many.refuse (signer P) (ShortLived.look tR.2.table) m') ?_ ?_
      · simp only [manyHostL, Many.simHostL, e, Functor.map_map]
      · simp only [manyHost, Many.simHost, e', Functor.map_map, h.table]
    · exact (h.notReal ℓ st hm e).elim
    · have e' : tL.2.slots ℓ = some (.sim p t ss) := hs.trans e
      have hL : manyHost P U W s (.signer ℓ m') tL = (fun r => (r.1, tL.1, (⟨r.2.table,
          update tL.2.slots ℓ (some (.sim p r.2.t r.2.sessions)), tL.2.shifts, tL.2.next⟩ : Many.Desk (signer P)))) <$>
            ShortLived.simStep (signer P) tL.1 p m' ⟨tL.2.table, t, ss⟩ := by
        simp only [manyHost, Many.simHost, e', Functor.map_map]
      have hR : manyHostL P U W s' (.signer ℓ m') tR = (fun r => (r.1, tR.1, (⟨r.2.table,
          update tR.2.slots ℓ (some (.sim p r.2.t r.2.sessions)), tR.2.shifts, tR.2.next⟩ : Many.Desk (signer P)))) <$>
            ShortLived.simStep (signer P) tL.1 p m' ⟨tL.2.table, t, ss⟩ := by
        simp only [manyHostL, Many.simHostL, e, Functor.map_map, h.a, h.table]
      rw [hL, hR, fixed_map, fixed_map, PMF.map_comp]
      have sl (X : Option (Many.Slot (signer P))) : (fun ℓ' => if u < ℓ' then update tL.2.slots ℓ X ℓ' else tR.2.slots ℓ') =
          update tR.2.slots ℓ X := by
        funext ℓ'
        by_cases c : ℓ' = ℓ
        · subst c; simp [hu]
        · by_cases c' : u < ℓ'
          · simp only [if_pos c', update_of_ne c]; exact h.slots ℓ' c'
          · simp only [if_neg c', update_of_ne c]
      refine ⟨congrArg (PMF.map · _) (funext fun r => ?_), fun y hy => ?_⟩
      · simp only [Function.comp, glue]
        rw [sl]
      · obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
        refine ⟨h.a, rfl, fun ℓ' c => by simp [glue, c], fun ℓ' st c k => ?_, h.next, h.shifts⟩
        simp only [glue, if_pos c] at k
        by_cases c' : ℓ' = ℓ
        · subst c'; simp at k
        · rw [update_of_ne c', h.slots ℓ' c] at k; exact h.notReal ℓ' st c k

theorem bind_congr_on {β δ : Type} {p : PMF β} {f f' : β → PMF δ} (h : ∀ a ∈ p.support, f a = f' a) : p.bind f = p.bind f' := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]
/-- **The two hosts of signers on a program that calls the signers above `u` alone.** -/
theorem runAt_agree (s s' u : ℕ) {p : Low P I α} (hp : Above u p) : ∀ tL tR, Agree u tL tR →
    runAt (manyHostL P U W s') γ p tR = (runAt (manyHost P U W s) γ p tL).map (fun y => (y.1, glue u tR y.2)) ∧
      ∀ y ∈ (runAt (manyHost P U W s) γ p tL).support, Agree u y.2 (glue u tR y.2) := by
  induction p with
  | ret a =>
    intro tL tR h
    refine ⟨?_, fun y hy => ?_⟩
    · show PMF.pure (a, tR) = (PMF.pure (a, tL)).map _
      rw [PMF.pure_map, glue_self h]
    · rw [show runAt (manyHost P U W s) γ (.ret a) tL = PMF.pure (a, tL) from rfl, PMF.mem_support_pure_iff] at hy
      subst hy; rw [glue_self h]; exact h
  | draw q k ih =>
    intro tL tR h
    refine ⟨?_, fun y hy => ?_⟩
    · show q.bind (fun x => runAt (manyHostL P U W s') γ (k x) tR) = (q.bind fun x => runAt (manyHost P U W s) γ (k x) tL).map _
      rw [PMF.map_bind]
      exact congrArg q.bind (funext fun x => (ih x (hp x) tL tR h).1)
    · obtain ⟨x, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 hy
      exact (ih x (hp x) tL tR h).2 y hx
  | ask y k ih =>
    intro tL tR h
    rcases y with m | z
    · obtain ⟨e, ag⟩ := move_agree s s' u hp.1 h (fun y => γ (.inr y))
      rw [runAt_askL, runAt_askL, e, PMF.bind_map]
      refine ⟨?_, fun y hy => ?_⟩
      · rw [PMF.map_bind]
        refine bind_congr_on fun r hr => ?_
        simp only [Function.comp]
        rw [(ih r.1 (hp.2 r.1) r.2 (glue u tR r.2) (ag r hr)).1]
        exact congrArg (PMF.map · _) (funext fun y => by simp only [glue_glue])
      · obtain ⟨r, hr, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
        have := (ih r.1 (hp.2 r.1) r.2 (glue u tR r.2) (ag r hr)).2 y hy
        rwa [glue_glue] at this
    · exact ih _ (hp _) tL tR h
end Nilas.U.Hands
