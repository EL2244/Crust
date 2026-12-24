import Sylvanite.Proof.Defs.WireHonest
import Sylvanite.Proof.Math.Protocol.Bytes.Popriv1
import Sylvanite.Proof.Math.Protocol.Bytes.WirePrf
/-! An honest run fails only if KeyGen or Blind gives up or direct evaluation is undefined. -/
open PMF ENNReal Function
namespace Sylvanite.Seeding
open Suite Bridge Privacy Seeds
open _root_.Sylvanite.Comp hiding pure bind
variable {S : Suite} {Z : Seeding S} {W : S.Codec} {α : Type}

theorem mem_eval_firstSome {Q T : Type} {R : Q → Type} {H : ∀ q, R q} {c : T → Comp Q R (Option α)}
    {ts a} (h : some a ∈ ((firstSome c ts).eval H).support) :
    ∃ t, some a ∈ ((c t).eval H).support := by
  induction ts with
  | nil => simp [firstSome] at h
  | cons t ts ih =>
    simp only [firstSome, eval_bind, mem_support_bind_iff] at h
    obtain ⟨_ | b, hb, h⟩ := h
    · exact ih h
    · simp at h; exact ⟨t, h ▸ hb⟩

/-- The key prover with its coins given yields what the prover yields. -/
def YieldsPk (Z : Seeding S) : Prop :=
  ∀ H st A w m r, ((Z.provePk st A w m r).eval H).support ⊆ ((S.pk.prove st A w m).eval H).support

theorem facts_keyGen (hZ : Z.YieldsPk) {H : ∀ q, Z.R q} {seed a sk}
    (h : some (a, sk) ∈ ((Z.keyGen seed).eval H).support) : KeyFacts (induced H) sk := by
  simp only [keyGen, eval_bind, eval_lift, mem_support_bind_iff] at h
  obtain ⟨ts, -, h⟩ := h
  replace h := mem_eval_firstSome h
  obtain ⟨a', h⟩ := h
  generalize ts a' = t at h
  simp only [eval_map, mem_support_map_iff, Option.map_eq_some_iff] at h
  obtain ⟨_, h, sk', rfl, e⟩ := h
  obtain ⟨-, rfl⟩ := Prod.mk.inj e
  simp only [keyAttempt, eval_bind, eval_hash, PMF.pure_bind] at h
  split at h
  · rename_i A hA
    split_ifs at h with hc
    · split at h
      · simp only [eval_bind, eval_liftPk, mem_support_bind_iff] at h
        obtain ⟨_ | π, hπ, h⟩ := h
        · simp at h
        · simp at h
          subst h
          exact ⟨hA, hc.1, hc.2, rfl, ⟨_, hZ _ _ _ _ _ _ hπ⟩, rfl⟩
      · simp at h
    · simp at h
  · simp at h

theorem eval_checkKey (hpk : S.pk.Complete S.HonPk) {H : ∀ q, S.R q} {sk} (h : KeyFacts H sk) :
    (S.checkKey sk.pk sk.π).eval H = PMF.pure (some ⟨sk.kid, sk.full⟩) := by
  obtain ⟨hA, hc, -, hm, ⟨mask, hπ⟩, hk⟩ := h
  have := hpk _ _ _ _ _ _ ⟨hm ▸ encrypts_pub _ _, hc⟩ hπ
  simp [checkKey, checkKeyWith, hA, this, hk, ServerKey.full]

/-- The encodings can be read back. -/
structure _root_.Sylvanite.Suite.Codec.Inj (W : S.Codec) : Prop extends W.Ok where
  pk : Injective W.pk
  req : Injective W.req
  resp : Injective W.resp

theorem _root_.Sylvanite.Suite.Codec.Inj.inputs (h : W.Inj) : Injective W.inputs := fun _ _ e =>
  funext fun i => h.input (congrFun (List.ofFn_injective e) i)

/-- What follows Blind in an honest session. -/
noncomputable def afterBlind (sk : S.ServerKey) (t : S.H.Tag) (xs : S.Inputs) :
    Option (S.Request × S.ClientState) → S.M Bool
  | none => pure false
  | some (req, st) => do
    let some out ← S.evaluate sk t req >>= fun r => r.elim (pure none) (S.finalize st) | pure false
    let y ← forFin fun i => S.direct sk t (xs i)
    pure (decide (∀ i, y i = some (out i)))

theorem wRun_eq (hW : W.Inj) (sk t xs) : Z.wRun W sk (W.tag t) (W.inputs xs) =
    Z.lift (S.checkKey sk.pk sk.π) >>= fun o => o.elim (pure false) fun ck =>
      coin (uniformOfFintype Z.Sd) >>= fun rnd => Z.blindN ck t xs rnd >>= fun r =>
        Z.lift (afterBlind sk t xs r.2) := by
  simp only [wRun, wValidate, partialInv_left hW.pk _]
  congr 1; funext o
  rcases o with _ | ck
  · rfl
  simp only [Option.elim_some, wBlind, partialInv_left hW.tag _, partialInv_left hW.inputs _,
    bind_map_left]
  congr 1; funext rnd; congr 1; funext ⟨n, r⟩
  rcases r with _ | ⟨req, st⟩
  · rfl
  simp only [Option.map_some, wEvaluate, partialInv_left hW.tag _, partialInv_left hW.req _,
    afterBlind, lift, subst_bind, bind_assoc, bind_map_left]
  congr 1; funext o
  rcases o with _ | resp
  · rfl
  simp only [Option.map_some, wFinalize, partialInv_left hW.resp _, Option.elim_some, lift]
  congr 1; funext o
  rcases o with _ | out
  · rfl
  simp only [subst_bind, subst_forFin, wPrf, partialInv_left hW.tag _, Codec.inputs]
  congr 1
  congr 1; funext i
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, partialInv_left hW.input]
  rfl

/-- The verdict from direct evaluation alone. -/
noncomputable def verdict (sk : S.ServerKey) (t : S.H.Tag) (xs : S.Inputs)
    (r : ℕ × Option (S.Request × S.ClientState)) : S.M Bool :=
  (fun v => r.2.isSome && v.isSome) <$> directAll sk t xs

/-- Blind under the server's own key, and the verdict. -/
noncomputable def blindOnly (Z : Seeding S) (sk : S.ServerKey) (t : S.H.Tag) (xs : S.Inputs) :
    Z.M Bool :=
  coin (uniformOfFintype Z.Sd) >>= Z.blindN ⟨sk.kid, sk.full⟩ t xs >>= fun r =>
    Z.lift (verdict sk t xs r)

open Classical in
/-- The run up to the session: the outcome, or the key, tag and inputs. -/
noncomputable def upTo (W : S.Codec) (A : Z.Sd → S.ServerKey → Z.M (Bytes × List Bytes)) :
    Z.M (Bool ⊕ S.ServerKey × S.H.Tag × S.Inputs) := do
  let seed ← coin (uniformOfFintype Z.Sd)
  let some (_, sk) ← Z.keyGen seed | pure (.inl false)
  let c ← A seed sk
  pure (if h : Admissible W c.1 c.2 then .inr (sk, h.1.choose, h.2.choose) else .inl true)

theorem facts_upTo (hZ : Z.YieldsPk) {A} {H : ∀ q, Z.R q} {sk t xs}
    (h : .inr (sk, t, xs) ∈ ((upTo W A).eval H).support) : KeyFacts (induced H) sk := by
  simp only [upTo, eval_bind, mem_support_bind_iff] at h
  obtain ⟨seed, -, _ | ⟨a, sk'⟩, hk, h⟩ := h
  · simp at h
  simp only [eval_bind, mem_support_bind_iff] at h
  obtain ⟨c, -, h⟩ := h
  split_ifs at h <;> simp at h
  exact h.1 ▸ facts_keyGen hZ hk

theorem honest_eq (hW : W.Inj) (hY : Z.Yields) (hZ : Z.YieldsPk) (hN : S.P.NoWrap) {wMax βMax : ℕ}
    (hB : S.Bounded wMax βMax) (hcl : S.cl.Complete fun _ _ _ => True)
    (hpk : S.pk.Complete S.HonPk) (A) :
    OutEq (unif Z.R)
      (upTo W A >>= Sum.elim pure fun a => Z.wRun W a.1 (W.tag a.2.1) (W.inputs a.2.2))
      (upTo W A >>= Sum.elim pure fun a => Z.blindOnly a.1 a.2.1 a.2.2) := by
  classical
  let X := Bool ⊕ S.ServerKey × S.H.Tag × S.Inputs
  let B := ℕ × Option (S.Request × S.ClientState)
  let v : X → Z.M (X × Option S.ClientKey) := fun a => (a, ·) <$>
    a.elim (fun _ => pure none) fun a => Z.lift (S.checkKey a.1.pk a.1.π)
  let v' : X → Z.M (X × Option S.ClientKey) := fun a =>
    pure (a, a.elim (fun _ => none) fun a => some ⟨a.1.kid, a.1.full⟩)
  let k : X × Option S.ClientKey → Z.M Bool := fun
    | (.inl b, _) => pure b
    | (.inr a, o) => o.elim (pure false) fun ck => coin (uniformOfFintype Z.Sd) >>= fun rnd =>
        Z.blindN ck a.2.1 a.2.2 rnd >>= fun r => Z.lift (afterBlind a.1 a.2.1 a.2.2 r.2)
  let u : X → Z.M (X × B) := fun a => (a, ·) <$> a.elim (fun _ => pure (0, none)) fun a =>
    coin (uniformOfFintype Z.Sd) >>= Z.blindN ⟨a.1.kid, a.1.full⟩ a.2.1 a.2.2
  let d : X × B → Z.M Bool := fun
    | (.inl b, _) => pure b
    | (.inr a, r) => Z.lift (afterBlind a.1 a.2.1 a.2.2 r.2)
  let d' : X × B → Z.M Bool := fun
    | (.inl b, _) => pure b
    | (.inr a, r) => Z.lift (verdict a.1 a.2.1 a.2.2 r)
  have e1 : (upTo W A >>= Sum.elim pure fun a => Z.wRun W a.1 (W.tag a.2.1) (W.inputs a.2.2))
      = upTo W A >>= v >>= k := by
    rw [bind_assoc]; congr 1; funext a
    rcases a with b | a
    · rfl
    · simp only [Sum.elim_inr, wRun_eq hW, v, bind_map_left, k]
  have e2 : upTo W A >>= v' >>= k = upTo W A >>= u >>= d := by
    rw [bind_assoc, bind_assoc]; congr 1; funext a
    rcases a with b | a
    · rfl
    · simp only [Sum.elim_inr, v', u, bind_map_left, k, d, bind_assoc]
      rfl
  have e3 : upTo W A >>= u >>= d' =
      upTo W A >>= Sum.elim pure fun a => Z.blindOnly a.1 a.2.1 a.2.2 := by
    rw [bind_assoc]; congr 1; funext a
    rcases a with b | a
    · rfl
    · simp only [Sum.elim_inr, u, bind_map_left, d', blindOnly]
      rfl
  rw [e1, ← e3]
  refine .trans (b := upTo W A >>= v' >>= k)
    (.bind (.replace _ fun H a ha b hb b' hb' => ?_) fun _ => .refl _) ?_
  swap; rw [e2]; refine .replace _ fun H a ha b hb b' hb' => ?_; swap
  · rcases a with a | ⟨sk, t, xs⟩
    · simp [v, v'] at hb hb'; rw [hb, hb']
    · simp only [v, Sum.elim_inr, eval_map, eval_lift, eval_checkKey hpk (facts_upTo hZ ha)] at hb
      simp [v'] at hb hb'; rw [hb, hb']
  · simp only [eval_bind, mem_support_bind_iff, u, eval_map, mem_support_map_iff] at ha
    obtain ⟨a | ⟨sk, t, xs⟩, ha, ⟨n, r⟩, hr, rfl⟩ := ha
    · simp [d, d'] at hb hb'; rw [hb, hb']
    have kf := facts_upTo hZ ha
    simp only [d, d', eval_lift, verdict, eval_map, mem_support_map_iff] at hb hb'
    obtain ⟨w, hw, rfl⟩ := hb'
    rcases r with _ | ⟨req, st⟩
    · simpa [afterBlind] using hb
    simp only [Sum.elim_inr, eval_bind, mem_support_bind_iff] at hr
    obtain ⟨rnd, -, hr⟩ := hr
    obtain ⟨z, h1, h2⟩ := finalize_evaluate hN hB hcl kf.K2 kf.mat (facts_blindN hY hr)
    obtain rfl : w = z := by simpa [h2] using hw
    rw [afterBlind, eval_bind, h1, PMF.pure_bind] at hb
    rcases w with _ | out
    · simpa using hb
    simp only [eval_bind, mem_support_bind_iff] at hb
    obtain ⟨y, hy, hb⟩ := hb
    have : (if ∀ i, (y i).isSome then some fun i => (y i).getD (Classical.arbitrary _) else none)
        = some out := by
      rw [← mem_support_pure_iff, ← h2, directAll, eval_map, mem_support_map_iff]
      exact ⟨y, hy, rfl⟩
    split_ifs at this with hs
    obtain rfl := Option.some.inj this
    have : ∀ i, y i = some ((y i).getD (Classical.arbitrary _)) := fun i => by
      obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 (hs i); simp [e]
    simpa [decide_eq_true this] using hb

end Sylvanite.Seeding
