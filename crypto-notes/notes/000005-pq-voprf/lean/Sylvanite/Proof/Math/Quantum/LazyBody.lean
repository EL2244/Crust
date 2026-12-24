import Sylvanite.Proof.Math.Quantum.ThinStr
import Sylvanite.Proof.Math.Quantum.PrfMake
import Sylvanite.Proof.Math.Final.LazySame
import Sylvanite.Spec.Final.QClaims
import Sylvanite.Proof.Math.Final.Guess
import Sylvanite.Proof.Math.Final.TransferVia
/-! Two ways of reading typed queries give the named forger the same value. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final
open Quantum Suite Seeding Bridge Model Scheme
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}
  {β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R} {E : (C.suite N).cl.Thin}
  {M : Reg Bytes} {DT : Finset E.T} (hD : (carve β E).Dom M DT) (O : Bytes → Block)
  (G : (C.suite N).SymQ → (C.suite N).P.F) (k : (C.suite N).Pub)

variable (E) in
/-- A typed query when the typed function is `F`. -/
noncomputable def atF (F : ∀ q, (C.seeding N).R q) :
    ∀ q : (C.seeding N).Q, Comp E.T (fun _ => E.D) ((C.seeding N).R q)
  | .inl (.inr (.inl q)) => E.at (fun q => F (.inl (.inr (.inl q)))) q
  | q => .pure (F q)

variable {ρ ρ' : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q)}
  {F F' : ∀ q, (C.seeding N).R q}

omit hD G k in
theorem readS_atF (hρ : ∀ q, (liftR (ρ q)).subst (atR (RX := fun _ : E.T => E.D) O) = .pure (F q))
    (q) : (readS β E ρ (.inr q)).subst (atR O) = atF E F q := by
  rcases q with (q | q | q) | q
  exacts [hρ _, E.read_at _ (fun q => hρ (.inl (.inr (.inl q)))) q, hρ _, hρ _]

variable (E F F') in
/-- A typed program reads the same inner values and returns the same under `F` and `F'`. -/
def SameT {α} (c : (C.seeding N).M α) : Prop := ∀ (M : Reg E.T) L f (ψ : Vec (Bas (fun _ => E.D) M)),
  wp ((c.subst (atF E F)).sim cread L) f ψ = wp ((c.subst (atF E F')).sim cread L) f ψ

namespace SameT
variable {α γ : Type}
theorem pure (a : α) : SameT E F F' (Pure.pure a) := fun _ _ _ _ => rfl
theorem bind {c : (C.seeding N).M α} {g : α → (C.seeding N).M γ} (h : SameT E F F' c)
    (hg : ∀ a, SameT E F F' (g a)) : SameT E F F' (c >>= g) := fun M L f ψ => by
  simp only [subst_bind, wp_sim_bind]
  rw [h]; congr 1; funext o φ; exact hg _ _ _ _ _
theorem map {c : (C.seeding N).M α} (h : SameT E F F' c) (g : α → γ) : SameT E F F' (g <$> c) :=
  h.bind fun _ => .pure _
theorem of_eq {c : (C.seeding N).M α} (h : c.subst (atF E F) = c.subst (atF E F')) :
    SameT E F F' c := fun _ _ _ _ => by rw [h]

theorem quiet {c : (C.seeding N).M α} (hc : c.Cost QPrf.wCl 0) (h : SameLaw F F' c) :
    SameT E F F' c := fun M L f ψ => by
  have : ∀ F, wp ((c.subst (atF E F)).sim cread L) f ψ = Ex (c.eval F) fun a => f (a, L) ψ := fun F => by
    clear h
    generalize e : 0 = n at hc
    induction hc with
    | pure a n => exact (ex_pure a fun a => f (a, L) ψ).symm
    | sample p c n _ ih => exact (ex_congr _ fun b _ => ih b e).trans (ex_bind ..).symm
    | query q c n _ ih =>
      rcases q with (q | q | q) | q
      case inl.inr.inl => exact absurd (show 0 = 1 + n from e) (by omega)
      all_goals exact ih _ (e.trans (Nat.zero_add n))
  rw [this, this, h]
end SameT

/-- What the two functions must share. -/
structure ReadAlike (E : (C.suite N).cl.Thin) (W : (C.suite N).Codec) (okCl okPk)
    (F F' : ∀ q, (C.seeding N).R q) : Prop where
  near : (C.seeding N).Near okCl okPk F F'
  req : ∀ b r, cut b = W.req r → okCl r.π
  key : ∀ s a sk, some (a, sk) ∈ (((C.seeding N).keyGen s).eval F').support → okPk sk.π
  verify : ∀ st K π, okCl π →
    ((C.suite N).cl.verify st K π).subst (E.at fun q => F (.inl (.inr (.inl q)))) =
      ((C.suite N).cl.verify st K π).subst (E.at fun q => F' (.inl (.inr (.inl q))))
  aux : ∀ st π, okCl π →
    (E.aux st π).subst (fun q => (.pure (F (.inl (.inr (.inl q)))) : Comp E.T (fun _ => E.D) _)) =
      (E.aux st π).subst fun q => .pure (F' (.inl (.inr (.inl q))))

variable {W : (C.suite N).Codec} {okCl okPk} (z : ReadAlike E W okCl okPk F F')
include z

omit hD G k in
theorem ReadAlike.hash (q : (C.suite N).HQ) (e : ∀ pk π, q ≠ .kid pk π := by nofun) :
    SameT E F F' ((C.seeding N).lift (hash q)) := by
  refine .of_eq ?_
  cases q <;> first | exact absurd rfl (e _ _) | exact congrArg Comp.pure (z.near.hash _ e)

omit hD G k in
theorem ReadAlike.cl (st K) {π} (h : okCl π) :
    SameT E F F' ((C.seeding N).lift (liftCl ((C.suite N).cl.verify st K π))) := by
  refine .of_eq ?_
  have : ∀ F, (fun q => (ask (R := (C.suite N).R) (.inr (.inl q))).subst fun q =>
      ((C.seeding N).base q).subst (atF E F)) = E.at fun q => F (.inl (.inr (.inl q))) := fun F => funext fun q => by
    rw [subst_ask]; exact subst_ask ..
  simp only [Seeding.lift, liftCl, subst_subst]
  exact (congrArg (subst · _) (this F)).trans ((z.verify st K π h).trans
    (congrArg (subst · _) (this F')).symm)

omit hD G k in
theorem ReadAlike.recheck (ck t) {r : (C.suite N).Request} (h : okCl r.π) :
    SameT E F F' ((C.seeding N).lift (recheck ck t r)) := by
  simp only [Final.recheck, Seeding.lift, subst_bind]
  refine (z.hash _).bind fun x => ?_
  split
  exacts [z.cl _ _ h, .pure _]

omit hD G k in
theorem ReadAlike.evaluate (sk t) {r : (C.suite N).Request} (h : okCl r.π) :
    SameT E F F' ((C.seeding N).lift ((C.suite N).evaluate sk t r)) := by
  simp only [Suite.evaluate, Seeding.lift, subst_bind]
  refine (z.hash _).bind fun x => ?_
  split
  swap; · exact .pure _
  simp only [subst_bind]
  refine (z.cl _ _ h).bind fun b => ?_
  split
  swap; · exact .pure _
  simp only [respond, subst_map]
  refine .map ?_ _
  split
  · exact .pure _
  · simp only [subst_bind]; exact (z.hash _).bind fun _ => .pure _

omit hD G k in
theorem ReadAlike.prf (kid sk t x) : SameT E F F' ((C.seeding N).lift ((C.suite N).prf kid sk t x)) := by
  simp only [Suite.prf, Seeding.lift, subst_bind]
  refine (z.hash _).bind fun x => ?_
  split
  swap; · exact .pure _
  simp only [subst_bind]
  refine (z.hash _).bind fun b => ?_
  split
  · exact .pure _
  · simp only [subst_map]; exact (z.hash _).map _

omit hD G k in
theorem ReadAlike.expandKey (pk) {π} (h : okPk π) :
    SameT E F F' ((C.seeding N).lift (expandKey pk π)) := by
  simp only [Final.expandKey, Seeding.lift, subst_bind]
  refine (z.hash _).bind fun _ => SameT.bind (.quiet ?_ (Near.lift (z.near.kid pk h))) fun _ => .pure _
  rw [Suite.hash, subst_ask]
  exact .bind (m := 0) (Cost.ask _) fun _ => .bind (m := 0) (Cost.ask _) fun _ => Cost.ask _

omit hD G k in
theorem ReadAlike.keyGen {α} (s) {g : _ → (C.seeding N).M α} (h₀ : ∀ o, (g o).Cost QPrf.wCl 0)
    (h₁ : ∀ l, SameLaw F F' (g (l, none)))
    (h₂ : ∀ l i sk, okPk sk.π → SameLaw F F' (g (l, some (i, sk)))) :
    SameT E F F' ((attempts W).keyGen s >>= g) := by
  refine .quiet (.bind (m := 0) ((QPrf.keyGen_noCl s).map _) h₀) (((z.near.keyGen s).map _).bind' ?_)
  rintro ⟨l, _ | ⟨i, sk⟩⟩ h
  · exact h₁ l
  obtain ⟨o, ho, e⟩ := (PMF.mem_support_map_iff _ _ _).1 (eval_map F' _ _ ▸ h)
  cases e
  exact h₂ _ _ _ (z.key _ _ _ ho)

variable (hρ : ∀ q, (liftR (ρ q)).subst (atR (RX := fun _ : E.T => E.D) O) = .pure (F q))
  (hρ' : ∀ q, (liftR (ρ' q)).subst (atR (RX := fun _ : E.T => E.D) O) = .pure (F' q))

omit z in
variable (ρ ρ') in
/-- A forger's program has the same effect under both ways of reading. -/
def SameA {α} (c : (qromT β M).Adv (C.suite N).OQ (C.suite N).OR α) : Prop := ∀ s f ψ,
  wp (Comp.sim (kStr β E hD O G k ρ) c s) f ψ = wp (Comp.sim (kStr β E hD O G k ρ') c s) f ψ

section
omit z
variable {hD O G k} {α γ : Type}
theorem SameA.pure (a : α) : SameA hD O G k ρ ρ' (Pure.pure a) := fun _ _ _ => rfl
theorem SameA.bind {c : (qromT β M).Adv (C.suite N).OQ (C.suite N).OR α} {g : α → (qromT β M).Adv _ _ γ}
    (h : SameA hD O G k ρ ρ' c) (hg : ∀ a, SameA hD O G k ρ ρ' (g a)) :
    SameA hD O G k ρ ρ' (c >>= g) := fun s f ψ => by
  refine (wp_sim_bind ..).trans (Eq.trans ?_ (wp_sim_bind ..).symm)
  rw [h]; congr 1; funext o φ; exact hg _ _ _ _
theorem SameA.map {c : (qromT β M).Adv (C.suite N).OQ (C.suite N).OR α}
    (h : SameA hD O G k ρ ρ' c) (g : α → γ) : SameA hD O G k ρ ρ' (g <$> c) := h.bind fun _ => .pure _
theorem SameA.sample {δ} (p : PMF δ) {c : δ → (qromT β M).Adv (C.suite N).OQ (C.suite N).OR α}
    (h : ∀ b, SameA hD O G k ρ ρ' (c b)) : SameA hD O G k ρ ρ' (.sample p c) :=
  fun s f ψ => ex_congr _ fun b _ => h b s f ψ
theorem SameA.ask (x) (h : ∀ s f ψ, wp (kStr β E hD O G k ρ x s) f ψ = wp (kStr β E hD O G k ρ' x s) f ψ) :
    SameA hD O G k ρ ρ' (Comp.ask x) := fun s f ψ => by
  erw [sim_ask, sim_ask]; exact h ..
theorem SameA.op (o) : SameA hD O G k ρ ρ' (Comp.ask (.inl (.inl o))) := .ask _ fun _ _ _ => rfl
theorem SameA.str (b) : SameA hD O G k ρ ρ' (Comp.ask (.inl (.inr (.inl b)))) := .ask _ fun _ _ _ => rfl

include hρ in
theorem wp_typed (c : (C.seeding N).M α) (s L f ψ) :
    wp (Comp.sim (kStr β E hD O G k ρ) (alone (M := qromT β M) (hon (liftR c))) (s, L, ())) f ψ =
      wp ((c.subst (atF E F)).sim cread L) (fun o => f (o.1, s, o.2, ())) ψ := by
  induction c generalizing L ψ with
  | pure a => rfl
  | sample p c ih => exact ex_congr _ fun b _ => ih b L ψ
  | query q c ih =>
    refine (wp_sim_query ..).trans ((kStr_read s L (.inr q) ..).trans ?_)
    rw [readS_atF O hρ, subst_query, wp_sim_bind]
    congr 1; funext o φ; exact ih _ _ _

include hρ hρ' in
theorem SameT.adv {c : (C.seeding N).M α} (h : SameT E F F' c) :
    SameA hD O G k ρ ρ' (alone (hon (liftR c))) := fun ⟨_, _, ()⟩ _ _ =>
  (wp_typed hρ ..).trans ((h ..).trans (wp_typed hρ' ..).symm)
end

omit hD O G k in
theorem ReadAlike.hq (q) (h : wKid (.inl q) = 0) : F (.inl (.inl q)) = F' (.inl (.inl q)) :=
  z.near.hash q (by rintro _ _ rfl; cases h)

variable {hD O G k}
include hρ hρ'

theorem ReadAlike.check (t x d) : SameA hD O G k ρ ρ' (call (.check t x d)) := .ask _ fun ⟨s, L, ()⟩ f ψ => by
  refine (kStr_check hρ ..).trans (Eq.trans ?_ (kStr_check hρ' ..).symm)
  rw [gAt_congr (H := fun q => F' (.inl q)) (H' := fun q => F (.inl q)) G z.hq]

theorem ReadAlike.eval (t) {r : (C.suite N).Request} (h : okCl r.π) :
    SameA hD O G k ρ ρ' (call (.eval t r)) := .ask _ fun ⟨s, L, ()⟩ f ψ => by
  refine (kStr_eval hρ ..).trans (Eq.trans ?_ (kStr_eval hρ' ..).symm)
  rw [z.hq _ rfl]
  refine congrArg (Option.elim _ _) (funext fun x => ?_)
  erw [E.wp_check _ fun q => hρ (.inl (.inr (.inl q))), E.wp_check _ fun q => hρ' (.inl (.inr (.inl q))),
    z.verify _ _ _ h, z.aux _ _ h]
  simp only [gAt_congr (H := fun q => F' (.inl q)) (H' := fun q => F (.inl q)) G z.hq]

theorem ReadAlike.cached (ck pk q c) : SameA hD O G k ρ ρ' (cached W ck pk q c) := by
  rcases q with ⟨info, req⟩ | ⟨info, x, y⟩ | _
  · simp only [Final.cached]
    split
    swap; · exact .pure _
    rename_i t r _ e
    have h := z.req _ _ (partialInv_eq e)
    split
    exacts [((z.recheck _ _ h).adv hρ hρ').map _, (z.eval hρ hρ' _ h).map _]
  · simp only [Final.cached]
    split
    exacts [(z.check hρ hρ' _ _ _).map _, .pure _]
  · exact .pure _

theorem ReadAlike.servers (Good) {q : Srv} (hq : wOther q = 0) (s) :
    SameA hD O G k ρ ρ' (alone (hon ((typed W (attempts W) Good).fresh.servers q s))) ∧
    ∀ src s, SameA hD O G k ρ ρ' (alone (hon ((typed W (attempts W) Good).fresh.newSeed src s))) := by
  have bind : ∀ {α γ} {c : Comp (TQ C N) (TR C N) α} {g : α → Comp (TQ C N) (TR C N) γ},
      SameA hD O G k ρ ρ' (alone (hon c)) → (∀ a, SameA hD O G k ρ ρ' (alone (hon (g a)))) →
      SameA hD O G k ρ ρ' (alone (hon (c >>= g))) := fun h hg => by
    rw [hon_bind, alone_bind]; exact h.bind hg
  have map : ∀ {α γ} {c : Comp (TQ C N) (TR C N) α} (g : α → γ),
      SameA hD O G k ρ ρ' (alone (hon c)) → SameA hD O G k ρ ρ' (alone (hon (g <$> c))) :=
    fun g h => bind h fun _ => .pure _
  have coin : ∀ {α} (p : PMF α), SameA hD O G k ρ ρ' (alone (hon (Comp.coin p))) :=
    fun p => .sample p fun _ => .pure _
  have key : ∀ {γ} s i (d : γ) c, (∀ a b, SameA hD O G k ρ ρ' (alone (hon (c a b)))) →
      SameA hD O G k ρ ρ' (alone (hon ((typed W (attempts W) Good).fresh.onKey s i d c))) :=
    fun s i d c h => by
      unfold onKey; split
      exacts [map _ (h _ _), .pure _]
  have seed : ∀ src s, SameA hD O G k ρ ρ'
      (alone (hon ((typed W (attempts W) Good).fresh.newSeed src s))) := by
    rintro (_ | ⟨j, l⟩) s
    · exact map _ (coin _)
    simp only [newSeed]; split
    exacts [.pure _, bind (coin _) fun _ => bind (coin _) fun _ => .pure _]
  have prf : ∀ kid sk t x, SameT E F F' ((C.seeding N).wPrf W kid sk t x) := fun _ _ _ _ => by
    unfold wPrf; split
    exacts [z.prf _ _ _ _, .pure _]
  refine ⟨?_, seed⟩
  cases q with
  | key src =>
    refine bind (seed _ _) ?_
    rintro ⟨_ | sd, s'⟩
    · exact .pure _
    refine bind ?_ fun _ => .pure _
    simp only [Scheme.fresh, typed]; split
    · exact .pure _
    refine SameT.adv hρ hρ' ?_
    apply z.keyGen
    · rintro ⟨l, _ | ⟨i, sk⟩⟩
      exacts [.pure _ _, .bind (m := 0) (Cost.ask _) fun _ => .pure _ _]
    · exact fun _ => .pure _
    · exact fun _ _ sk h =>
        (z.near.x (.kid2 sk.π) (by rintro _ ⟨⟩; exact h)).bind fun _ => .pure _
  | corrupt i => rw [Scheme.servers]; apply key; exact fun _ _ => .pure _
  | upkeep i => rw [Scheme.servers]; apply key; exact fun _ _ => .pure _
  | eval i t r =>
    rw [Scheme.servers]; apply key
    refine fun sk _ => map _ (SameT.adv hρ hρ' (.map ?_ _))
    unfold wEvaluate; split
    swap; · exact .pure _
    rename_i e
    exact (z.evaluate _ _ (z.req _ _ (partialInv_eq e))).map _
  | check i t x y =>
    rw [Scheme.servers]; apply key
    exact fun sk _ => map _ (SameT.adv hρ hρ' ((prf _ _ _ _).map _))
  | _ => cases hq

theorem ReadAlike.others (Good i m ck pk) {q : Srv} (hq : wOther q = 0) (s c) : SameA hD O G k ρ ρ'
    (wrap (Final.cached W ck pk) ((typed W (attempts W) Good).fresh.others i m q s) c) := by
  have own : ∀ s c, SameA hD O G k ρ ρ'
      (wrap (Final.cached W ck pk) ((typed W (attempts W) Good).fresh.ownCall q s) c) := fun s c => by
    rw [ownCall, wrap_map, wrap_alone]; exact (((z.servers hρ hρ' Good hq _).1).map _).map _
  have cl : ∀ {γ} (x : One) (g : _ → γ), SameA hD O G k ρ ρ'
      (wrap (Final.cached W ck pk) (g <$> call x) c) := fun x g => by
    rw [wrap_map, wrap_call]; exact (z.cached hρ hρ' _ _ _ _).map _
  cases q <;> simp only [Scheme.others]
  case key =>
    split
    · exact own _ _
    rw [wrap_map, wrap_alone]; exact (((z.servers hρ hρ' Good hq s.1).2 _ _).map _).map _
  case corrupt => exact own _ _
  case eval => split; exacts [cl _ _, own _ _]
  case check => split; exacts [cl _ _, own _ _]
  case upkeep => split; exacts [cl _ _, own _ _]
  all_goals cases hq

theorem ReadAlike.forger (Good t u) [NeZero u] {A : (Qrom M).Adv Srv (Srv.Ans ℕ) Forgery}
    (hA : Calls A wOther 0) (pk) {π} (hπ : okPk π) : SameA hD O G k ρ ρ'
      (cache W t ((typed W (attempts W) Good).fresh.guess u (upA β.lower askStr A)) pk π) := by
  refine ((z.expandKey pk hπ).adv hρ hρ').bind fun ck => .map (.sample _ fun i => ?_) _
  change SameA hD O G k ρ ρ' (wrap _ (_ <$> _) _)
  rw [wrap_map]
  refine .map ?_ _
  generalize (([0], some (W.pk (pk, π), kref C ck.kid)) : List ℕ × Option (Bytes × Bytes)) = m
  generalize (({}, false) : (typed W (attempts W) Good).fresh.Servers × Bool) = s
  generalize ([] : Cache) = c
  generalize e : 0 = n at hA
  induction hA generalizing s c with
  | pure a n => exact .pure _
  | sample p g n _ ih => exact .sample p fun b => ih b s c e
  | query x g n _ ih =>
    have e0 : 0 = n := by omega
    rw [upA, subst_query, wrap_bind, wrap_bind]
    refine .bind ?_ fun o => ih _ _ _ e0
    rcases x with (o | b) | q
    · rw [wrap_alone, wrap_map, wrap_alone]; exact ((SameA.op o).map _).map _
    · rw [wrap_alone, wrap_map, wrap_alone]; exact ((SameA.str b).map _).map _
    · rw [wrap_call]; exact z.others hρ hρ' _ _ _ _ _ (show wOther q = 0 by simp at e; omega) _ _

theorem ReadAlike.val {B} (h : SameA hD O G k ρ ρ' B) :
    (carve β E).val hD O G (playR β E ρ k B) = (carve β E).val hD O G (playR β E ρ' k B) := by
  erw [val_playS _ _ _ _ _ _ hρ, val_playS _ _ _ _ _ _ hρ']
  simp only [finalAt_congr (H := fun q => F' (.inl q)) (H' := fun q => F (.inl q)) G z.hq]
  exact h ..

end Sylvanite.Final
