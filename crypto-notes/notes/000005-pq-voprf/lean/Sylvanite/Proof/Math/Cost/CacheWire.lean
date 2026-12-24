import Sylvanite.Spec.Cost.LayerCache
import Sylvanite.Proof.Math.Cost.LayerRun
import Sylvanite.Proof.Math.Cost.Goals
import Sylvanite.Proof.Math.Final.OmuByte
import Sylvanite.Proof.Math.Final.TransferVia
/-! The cache against the game on byte strings, under a fixed hash function. -/
open ENNReal
namespace Sylvanite.Cost
open Function Final Final.Model Scheme Suite Seeding Privacy Bridge
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) (H : Bytes → Block)

theorem enc_readDigest {b : Bytes} (h : b.length = num(digestBytes)) : encD (readDigest b) = b := by
  have := Hash.bytes_wordAt num(digestWords) b h.ge
  rw [readDigest, if_pos h, encD]
  exact this.trans (List.take_of_length_le h.le)

theorem inv_encD (b : Bytes) :
    partialInv encD b = if b.length = num(digestBytes) then some (readDigest b) else none := by
  split
  · rename_i h
    conv_lhs => rw [← enc_readDigest h]
    exact partialInv_left encD_injective _
  · rename_i h
    exact partialInv_none.2 fun ⟨d, e⟩ => h (e ▸ length_encD d)

theorem getD_inv_encD (b : Bytes) : (partialInv encD b).getD default = readDigest b := by
  rw [inv_encD]; split
  · rfl
  · rename_i h; rw [readDigest, if_neg h]; rfl

/-- The server's verdict on a request. -/
noncomputable def acceptsOf {S : Suite} (W : S.Codec) (F : ∀ q, S.R q) (k : S.ClientKey) (info req : Bytes) :
    PMF Bool :=
  match partialInv W.tag info, partialInv W.req req with
  | some t, some r => (recheck k t r).eval F
  | _, _ => PMF.pure false

noncomputable abbrev accepts := acceptsOf T.W (induced (T.β.typedFn H))

/-- What the layer does under `H`. -/
noncomputable def cachedW (k : (C.suite N).ClientKey) (pk : Bytes) : ∀ q : One, Cache →
    Comp (WOQ (C.suite N)) WOR (q.srv.Ans ℕ × Cache)
  | .eval info req, c => if req.length < 8 * P.ctWords ∨ 2 ^ 20 ≤ req.length then pure (([0], none), c) else
    match c.lookup (info, req.take (8 * P.ctWords)) with
    | some y => (fun b => (([0], if b then some y else none), c)) <$> coin (accepts T H k info req)
    | none => (fun o : Option Bytes => (([0], o.map (·.take (2 ^ 24))),
        (o.map fun y => ((info, req.take (8 * P.ctWords)), y.take (2 ^ 24))).toList ++ c)) <$>
        Comp.ask (R := WOR) (.eval info req)
  | .check info input out, c => if out.length = num(digestBytes) then
      (fun b : Bool => (([0], b), c)) <$> Comp.ask (R := WOR) (.check info input (readDigest out))
    else pure (([0], false), c)
  | .upkeep, c => pure (([0], some pk), c)

abbrev outW (f : Bytes × List (Bytes × Bytes)) : WForgery (C.suite N) :=
  (f.1, f.2.map fun io => (io.1, readDigest io.2))

/-- The server of the game on byte strings under `H`. -/
noncomputable abbrev wSrv (sk : (C.suite N).ServerKey) (q : WOQ (C.suite N)) (n : Bytes → ℕ) :=
  ((C.seeding N).wServer T.W sk q n).eval (T.β.typedFn H)

structure CacheHyp : Prop where
  lens : T.Lens
  first : CtFirst T.W
  ct : 0 < P.ctWords
  resp : ∀ r, (T.W.resp r).length ≤ 2 ^ 24

variable {T}

theorem eval_read {α} (c : (C.seeding N).M α) :
    (c.subst T.β.read).eval (R := RB Bytes Block) H = c.eval (T.β.typedFn H) :=
  eval_subst_of _ _ _ (fun q => eval_of_val (T.β.val_read H q)) c

theorem cached_step (h : CacheHyp T) (sk k pk) (q : One) (s : RState C N) (s' : Cache × (Bytes → ℕ))
    (e : s = (s'.1, s'.2 ∘ T.W.tag)) :
    Lift (fun o o' => o.1 = o'.1 ∧ o.2 = (o'.2.1, o'.2.2 ∘ T.W.tag)) 0
      ((rightH T.W sk k pk q s).eval (T.ext H)) (compose (cachedW T H k pk) (wSrv T H sk) q s') := by
  obtain ⟨c, n⟩ := s'
  subst e
  suffices e : (rightH T.W sk k pk q (c, n ∘ T.W.tag)).eval (T.ext H) =
      (compose (cachedW T H k pk) (wSrv T H sk) q (c, n)).map
        fun o => (o.1, o.2.1, o.2.2 ∘ T.W.tag) by
    rw [e]; exact Lift.map_left (Lift.refl _ fun _ _ => ⟨rfl, rfl⟩)
  have none_eval : ∀ info req, (partialInv T.W.tag info = none ∨ partialInv T.W.req req = none) →
      wSrv T H sk (.eval info req) n = PMF.pure (none, n) ∧ accepts T H k info req = PMF.pure false := by
    intro info req x
    simp only [wSrv, wServer, wEvaluate, acceptsOf]
    rcases x with x | x <;> rw [x]
    · exact ⟨rfl, rfl⟩
    · cases partialInv T.W.tag info <;> exact ⟨rfl, rfl⟩
  rcases q with ⟨info, req⟩ | ⟨info, x, y⟩ | _
  · have len : ∀ r, 8 * P.ctWords ≤ (T.W.req r).length := fun r => by
      have := congrArg List.length (h.first r)
      rw [Params.Ct.length_enc, List.length_take] at this
      exact (min_eq_left_iff.1 this)
    simp only [rightH, rightEval, compose, cachedW]
    split_ifs with hl
    · have : partialInv T.W.req (Final.cut req) = none := partialInv_none.2 fun ⟨r, e⟩ => by
        have := len r; have := h.ct
        rw [e, Final.cut] at *; split_ifs at * <;> simp at * <;> omega
      rw [this]
      cases partialInv T.W.tag info <;> simp [PMF.pure_map] <;> rfl
    have hc : Final.cut req = req := if_pos (by omega)
    rw [hc]
    by_cases x : partialInv T.W.tag info = none ∨ partialInv T.W.req req = none
    · obtain ⟨e1, e2⟩ := none_eval info req x
      refine Eq.trans (b := PMF.pure (([0], none), c, n ∘ T.W.tag)) ?_ ?_
      · rcases x with x | x <;> rw [x]
        · rfl
        · cases partialInv T.W.tag info <;> rfl
      · cases List.lookup (info, req.take (8 * P.ctWords)) c <;> simp [e1, e2, PMF.pure_map] <;> rfl
    push Not at x
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 x.1
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 x.2
    simp only [ht, hr, acceptsOf]
    cases List.lookup (info, req.take (8 * P.ctWords)) c with
    | some y =>
      simp only [run_map, run_coin, PMF.map_comp]; exact eval_up ..
    | none =>
      obtain rfl := partialInv_some ht
      refine (eval_up ..).trans ?_
      simp only [eval_map, run_map, run_ask, PMF.map_comp, wSrv, wServer, wEvaluate, ht, hr,
        eval_zlift, Suite.omuOracle, bind_pure_comp]
      refine (PMF.map_comp ..).trans ?_
      congr 1; funext o
      cases o <;> simp [-Nat.reducePow, List.take_of_length_le (h.resp _), update_comp_eq_of_injective n T.W_ok.tag] <;> rfl
  · simp only [rightH, rightCheck, compose, cachedW, inv_encD]
    split_ifs with hl
    · simp only [run_map, run_ask, wSrv, wServer, wPrf, eval_map, PMF.map_comp]
      cases partialInv T.W.tag info
      · simp [PMF.pure_map]; try rfl
      cases partialInv T.W.input x
      · simp [PMF.pure_map]; try rfl
      refine (eval_up ..).trans ?_
      simp only [eval_map, eval_zlift, Suite.omuOracle, bind_pure_comp, PMF.map_comp]
      exact PMF.map_comp ..
    · cases partialInv T.W.tag info <;> cases partialInv T.W.input x <;> simp [PMF.pure_map] <;> rfl
  · simp [rightH, compose, cachedW, PMF.pure_map]

open Classical in
/-- The end of the game on byte strings. -/
noncomputable def judgeW (sk : (C.suite N).ServerKey) (o : WForgery (C.suite N) × (Bytes → ℕ)) :
    Comp Bytes (RB Bytes Block) Bool :=
  if WOneMore T.W o.2 o.1 then (allC (o.1.2.map fun io => (fun r => decide (r = some io.2)) <$>
    (C.seeding N).wPrf T.W sk.kid sk.coins.k o.1.1 io.1)).subst T.β.read
  else pure false

theorem judge_eq (sk) (t₀) (f : Bytes × List (Bytes × Bytes)) (n) :
    (judgeR sk (parsed T.W t₀ f) (n ∘ T.W.tag)).eval (T.ext H) = (judgeW (T := T) sk (outW f, n)).eval H := by
  rw [judgeW, wFinal_parse T.β T.W_ok sk t₀, judgeR]
  have : parsed T.W t₀ f = parseFg T.W t₀ (outW f) := by simp only [parsed, getD_inv_encD]
  rw [this]
  split_ifs
  · rw [eval_read, eval_right]; rfl
  · rfl

theorem eval_down_hon {α} (c : Comp (TQ C N) (TR C N) α) :
    (eraseP (down T.β.lower (hon (M := timed.via T.β.lower) c))).eval H = c.eval (T.ext H) := by
  rw [down_hon, eraseP_hon]; exact T.eval_subst_lower H c

theorem eval_down_bind {α γ} (c : (timed.via T.β.lower).Prog α) (f : α → (timed.via T.β.lower).Prog γ) :
    (eraseP (down T.β.lower (c >>= f))).eval H = ((eraseP (down T.β.lower c)).eval H).bind
      fun a => (eraseP (down T.β.lower (f a))).eval H :=
  (congrArg (Comp.eval H) ((congrArg eraseP (subst_bind ..)).trans (subst_bind ..))).trans (eval_bind ..)

theorem eval_down_serve {G σ α} {RG : G → Type} (h : ∀ q, σ → Comp (TQ C N) (TR C N) (RG q × σ))
    (A : timed.Adv G RG α) (s : σ) :
    (eraseP (down T.β.lower (Model.serve h (upA T.β.lower askStr A) s))).eval H =
      (fix H A).run (fun q s => (h q s).eval (T.ext H)) s := by
  induction A generalizing s with
  | pure a => rfl
  | query q k ih =>
    rcases q with (n | b) | q
    · exact ih _ s
    · exact ih _ s
    · change (eraseP (down T.β.lower (hon (h q s) >>= fun o : RG q × σ =>
        Model.serve h (upA T.β.lower askStr (k o.1)) o.2))).eval H = _
      rw [eval_down_bind, eval_down_hon]
      exact congrArg _ (funext fun o => ih o.1 o.2)
  | sample p k ih => exact congrArg p.bind (funext fun b => ih b s)

theorem eval_wire {α} (sk) (B : timed.Adv (WOQ (C.suite N)) WOR α) (n) :
    ((erase B).sim (onStrings T.β ((C.seeding N).wServer T.W sk)) n).eval (R := RB Bytes Block) H =
      (fix H B).run (wSrv T H sk) n := by
  induction B generalizing n with
  | pure a => rfl
  | query q k ih =>
    rcases q with (m | b) | q
    · exact ih _ n
    · exact ih _ n
    · change ((((C.seeding N).wServer T.W sk q n).subst T.β.read >>= fun o =>
        (erase (k o.1)).sim _ o.2).eval (R := RB Bytes Block) H) = _
      rw [eval_bind, eval_read]
      exact congrArg _ (funext fun o => ih o.1 o.2)
  | sample p k ih => exact congrArg p.bind (funext fun b => ih b n)

variable (T) in
/-- The scheme of the one-key game, on strings. -/
noncomputable abbrev freshS := (scheme T.W (attempts T.W) T.Good T.β).fresh

theorem one_up (A : OneAdv timed ℕ) : (freshS T).omuAdv (one A) =
    (freshT T.W T.Good).omuAdv (M := timed.via T.β.lower) (one fun k => upA T.β.lower askStr (A k)) := by
  have e : downA T.β.lower (one (M := timed.via T.β.lower) fun k => upA T.β.lower askStr (A k)) = one A := by
    simp only [one, downA_bind, downA_call, downA_map, downA_wrap, downA_upA (askStr_lower T.β)]
  rw [← e]
  exact omuAdv_down T.β.lower (freshT T.W T.Good) _

/-- `B` acts as the cache on the key `sk`. -/
def Caches (A : OneAdv timed ℕ) (B : Adv (C.suite N)) (sk : (C.suite N).ServerKey) : Prop :=
  Sim (fun _ _ => True) Eq 0
    ((fun o => outW o.1) <$> (fix H (A ([0], some (T.W.pk (sk.pk, sk.π), kref C sk.kid)))).sim
      (cachedW T H ⟨sk.kid, sk.full⟩ (T.W.pk (sk.pk, sk.π))) [])
    (fix H (B (T.W.pk (sk.pk, sk.π))))

theorem play_lift (h : CacheHyp T) {A B sk} (hB : Caches (T := T) H A B sk) (t₀) : Lift Eq 0
    (((fix H (A ([0], some (T.W.pk (sk.pk, sk.π), kref C sk.kid)))).run (fun q s =>
      (rightH T.W sk ⟨sk.kid, sk.full⟩ (T.W.pk (sk.pk, sk.π)) q s).eval (T.ext H)) ([], fun _ => 0)).bind
      fun o => (judgeR sk (parsed T.W t₀ o.1) o.2.2).eval (T.ext H))
    (((fix H (B (T.W.pk (sk.pk, sk.π)))).run (wSrv T H sk) fun _ => 0).bind
      fun o => (judgeW (T := T) sk o).eval H) := by
  have l1 := run_lift_zero (fun s s' => s = (s'.1, s'.2 ∘ T.W.tag))
    (cached_step H h sk ⟨sk.kid, sk.full⟩ (T.W.pk (sk.pk, sk.π)))
    (fix H (A ([0], some (T.W.pk (sk.pk, sk.π), kref C sk.kid)))) (s := ([], fun _ => 0))
    (t := ([], fun _ => 0)) rfl
  have l2 := hB _ (wSrv T H sk) (fun _ => True) (fun _ _ _ _ _ => ⟨trivial, trivial⟩)
    (fun _ => 0) trivial
  rw [run_map, run_sim, PMF.map_comp] at l2
  have l3 := (l1.trans (Lift.of_map_eq (ε := 0) rfl)).trans l2
  refine (l3.bind (δ := 0) ?_).mono (fun _ _ e => e) (by simp)
  rintro ⟨f, s⟩ - ⟨g, n⟩ - ⟨_, ⟨⟨f', c, m⟩, ⟨h1, h2⟩, rfl⟩, h3, h4, -⟩
  dsimp only [Function.comp] at h1 h2 h3 h4
  subst h1 h2 h3 h4
  exact Lift.of_eq (judge_eq H sk t₀ f m)

theorem eval_wireGame (B : Adv (C.suite N)) :
    (wireOmuGame T.W T.β (eraseW B)).eval H = (PMF.uniformOfFintype Digest).bind fun seed =>
      (((C.seeding N).keyGen seed).eval (T.β.typedFn H)).bind fun k => k.elim (PMF.pure false) fun k =>
        ((fix H (B (T.W.pk (k.2.pk, k.2.π)))).run (wSrv T H k.2) fun _ => 0).bind
          fun o => (judgeW (T := T) k.2 o).eval H := by
  refine congrArg (PMF.bind _) (funext fun seed => ?_)
  change Comp.eval H (((C.seeding N).keyGen seed).subst T.β.read >>= _) = _
  rw [eval_bind, eval_read]; congr 1; funext k
  rcases k with _ | ⟨a, sk⟩
  · rfl
  · exact (eval_bind ..).trans (congrArg (PMF.bind · _) (eval_wire H sk _ _))

theorem eval_typedGame (t₀) (A : OneAdv timed ℕ) :
    (eraseP (down T.β.lower (typedOmu (cache (M := timed.via T.β.lower) T.W t₀
      fun k => upA T.β.lower askStr (A k))))).eval H =
    (PMF.uniformOfFintype Digest).bind fun seed =>
      (((C.seeding N).keyGen seed).eval (T.β.typedFn H)).bind fun k => k.elim (PMF.pure false) fun k =>
        ((liftR ((C.seeding N).lift (expandKey k.2.pk k.2.π))).eval (T.ext H)).bind fun ck =>
        ((fix H (A ([0], some (T.W.pk (k.2.pk, k.2.π), kref C ck.kid)))).run (fun q s =>
          (rightH T.W k.2 ck (T.W.pk (k.2.pk, k.2.π)) q s).eval (T.ext H)) ([], fun _ => 0)).bind
          fun o => (judgeR k.2 (parsed T.W t₀ o.1) o.2.2).eval (T.ext H) := by
  rw [typed_game]
  refine congrArg (PMF.bind _) (funext fun seed => (eval_down_bind H (hon (liftR ((C.seeding N).keyGen seed))) _).trans ?_)
  refine congr (congrArg _ ((eval_down_hon ..).trans (eval_right ..))) (funext ?_)
  rintro (_ | ⟨a, sk⟩)
  · rfl
  refine (eval_down_bind ..).trans (congr (congrArg _ (eval_down_hon ..)) (funext fun ck => ?_))
  exact (eval_down_bind ..).trans (congr (congrArg _ (eval_down_serve ..))
    (funext fun o => eval_down_hon ..))

/-- Under `CacheHyp`, the advantage of `A` in the one-key game is at most the advantage in the game on byte strings of
any forger `B` that acts as the cache on generated keys. -/
theorem one_le_wire (h : CacheHyp T) (A : OneAdv timed ℕ) (B : Adv (C.suite N))
    (hB : ∀ H seed a sk, some (a, sk) ∈ (((C.seeding N).keyGen seed).eval (T.β.typedFn H)).support →
      Caches (T := T) H A B sk) :
    (freshS T).omuAdv (one A) ≤ wireOmuAdv T.W T.β (eraseW B) := by
  obtain ⟨t₀⟩ := T.W_ok.someTag
  rw [one_up]
  refine (one_le_typed (M := timed.via T.β.lower) T.W_ok h.first (T.pointwise_via (Pointwise.extend _ _ _ Pointwise.rom)) t₀ _).trans ?_
  rw [← run_down, timed_run, ← pr_true_eq, wireOmuAdv, ← Pr_map _ Prod.fst (· = true)]
  refine ro_le_of_eval _ fun H _ => ?_
  rw [eval_typedGame, eval_wireGame]
  refine (Lift.pr_le (Φ := Eq) (ε := 0) (Lift.bind_same _ fun seed _ => Lift.bind_same _ ?_)
    (fun _ _ e x => e ▸ x)).trans_eq (add_zero _)
  rintro (_ | ⟨a, sk⟩) hk
  · exact Lift.pure rfl
  simp only [Option.elim]
  rw [expandKey_eval (H := T.ext H) hk, PMF.pure_bind]
  exact play_lift H h (hB H seed a sk hk) t₀

end Sylvanite.Cost
