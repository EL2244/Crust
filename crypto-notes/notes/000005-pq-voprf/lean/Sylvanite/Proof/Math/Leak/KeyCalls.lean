import Sylvanite.Proof.Math.Leak.KeyDefs
/-! The leakage of the calls on one key is computed from public values. -/
open ENNReal
namespace Sylvanite.Leak
open Function Final Model Suite Seeding Scheme Words
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {M : Model (TQ C N) (TR C N)}
  {L : N.Shows} {W : (C.suite N).Codec} {Good : P.PkWit → Prop}

noncomputable abbrev freshL (L : N.Shows) (W : (C.suite N).Codec) (Good : P.PkWit → Prop) :=
  (typed W (parties L W) Good).fresh

section
variable {Q Leak : Type} {R : Q → Type} (S : Scheme Q R Leak) {M : Model Q R}

noncomputable def leftG (q : One) (s : (Unit × Book) × S.Servers) :
    Comp Q R (q.srv.Ans Leak × (Unit × Book) × S.Servers) :=
  (fun o => (o.1, ((), S.note s.1.2 q.srv o.1), o.2)) <$> S.servers q.srv s.2

theorem serve_oneG {α} (A : M.Adv One (fun q => q.srv.Ans Leak) α) (b s) :
    serve S.servers (wrap S.noted
      (wrap (fun q (u : Unit) => (·, u) <$> call (RG := Srv.Ans Leak) q.srv) A ()) b) s =
      (fun o => (((o.1, ()), o.2.1.2), o.2.2)) <$> serve (leftG S) A (((), b), s) := by
  rw [wrap_wrap, serve_map, serve_wrap_of _ _ (leftG S), Functor.map_map]
  intro q s
  simp [Scheme.noted, leftG]

open Classical in
noncomputable def judgeG (o : (Bytes × List (Bytes × Bytes)) × (Unit × Book) × S.Servers) :
    Comp Q R Bool :=
  if S.OneMore o.2.1.2 (0, o.1) then
    every (o.1.2.map fun io => Prod.snd <$> Prod.fst <$> S.servers (.check 0 o.1.1 io.1 io.2) o.2.2)
  else pure false

theorem one_gameG (A : OneAdv M Leak) : Prod.fst <$> serve S.servers (S.omu (one A)) {} =
      hon (S.servers (.key none) {}) >>= fun k =>
        serve (leftG S) (A k.1) (((), { keys := 1 }), k.2) >>= fun o => hon (judgeG S o) := by
  simp only [Scheme.omu, Scheme.one, wrap_bind, wrap_call, wrap_map, Scheme.noted, serve_bind,
    serve_call, bind_map_left, bind_assoc, map_bind]
  congr 1; funext k
  erw [serve_oneG, bind_map_left]
  congr 1; funext o
  unfold judgeG
  dsimp only
  split_ifs
  · rw [serve_every (c' := fun io : Bytes × Bytes => Prod.snd <$> Prod.fst <$>
      S.servers (.check 0 o.1.1 io.1 io.2) o.2.2), Functor.map_map]
    · exact id_map _
    · intro io
      rw [serve_map, serve_call, check_state]
      simp
  · rfl
end

variable (L W Good) in
noncomputable def leftL : ∀ q : One, LState W Good →
    Comp (TQ C N) (TR C N) (q.srv.Ans Shown × LState W Good) := leftG (freshL L W Good)

variable (L W Good) in
noncomputable def judgeS : (Bytes × List (Bytes × Bytes)) × LState W Good →
    Comp (TQ C N) (TR C N) Bool := judgeG (freshL L W Good)

/-- An honest program of the typed suite. -/
noncomputable abbrev upC {α} (c : (C.suite N).M α) : Comp (TQ C N) (TR C N) α :=
  liftR ((C.seeding N).lift c)

/-- The function that `H` induces on the queries of the typed suite. -/
noncomputable abbrev ind (H : ∀ q, TR C N q) : ∀ q, (C.suite N).R q := induced fun q => H (.inr q)

theorem eval_upC {α} (H : ∀ q, TR C N q) (c : (C.suite N).M α) : (upC c).eval H = c.eval (ind H) := by
  rw [eval_right, eval_zlift]

/-- `calls` over the oracles `h`. -/
noncomputable def viaH {σ} (h : ∀ q : One, σ → Comp (TQ C N) (TR C N) (q.srv.Ans ℕ × σ))
    (g : Shown) (ld : Words) (kid : Digest) : ∀ q : One, Unit × σ →
    Comp (TQ C N) (TR C N) (q.srv.Ans Shown × Unit × σ)
  | .eval t r, s => (fun o => (([(0, [])], o.1.2), s.1, o.2)) <$> h (.eval t r) s.2
  | .check t x y, s => h (.check t x y) s.2 >>= fun o =>
      (fun l => (([l], o.1.2), s.1, o.2)) <$> upC (checkShown W kid t x y o.1.2)
  | .upkeep, s => (fun o => (([(g.1, ld ++ g.2 ++ loadEk P)], o.1.2), s.1, o.2)) <$> h .upkeep s.2

theorem serve_calls {σ α} (h : ∀ q : One, σ → Comp (TQ C N) (TR C N) (q.srv.Ans ℕ × σ)) (g ld kid)
    (A : M.Adv One (fun q => q.srv.Ans Shown) α) (s : σ) :
    serve h (Prod.fst <$> wrap (calls W g ld kid) A ()) s =
      (fun o => (o.1, o.2.2)) <$> serve (viaH (W := W) h g ld kid) A ((), s) := by
  rw [serve_map, serve_wrap_of _ _ (viaH (W := W) h g ld kid), Functor.map_map]
  rintro (_ | _ | _) s <;> simp [calls, viaH]

theorem eval_verify (H) (k : (C.suite N).ServerKey) (info x y) :
    ∃ o, ((C.seeding N).wPrf W k.kid k.coins.k info x).eval H = PMF.pure o ∧
      ∃ l, (checkShown W k.kid info x y (decide (o.map encD = some y))).eval (induced H) = PMF.pure l ∧
        (verify W k info x y).eval H = PMF.pure (l, decide (o.map encD = some y)) := by
  classical
  obtain ⟨o, ho⟩ := (det_wPrf W k.kid k.coins.k info x).eval_pure (H := H)
  refine ⟨o, ho, ?_⟩
  have hv := (det_wPrf W _ _ _ _).val_of_eval ho
  have no : ∀ {b}, ¬ o.map encD = some y → (PMF.pure (b, false) : PMF (Shown × Bool)) =
      PMF.pure (b, decide (o.map encD = some y)) := fun h => by rw [decide_eq_false h]
  unfold verify checkShown
  rcases ht : partialInv W.tag info with _ | t
  · simp only [wPrf, ht] at hv; cases hv; exact ⟨_, rfl, rfl⟩
  rcases hi : partialInv W.input x with _ | i
  · simp only [wPrf, ht, hi] at hv; cases hv; exact ⟨_, rfl, rfl⟩
  rcases hd : partialInv encD y with _ | d
  · refine ⟨_, rfl, no fun e => ?_⟩
    obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.1 e
    simp [partialInv] at hd
  refine ⟨_, (eval_map ..).trans (PMF.pure_map ..), eval_of_val ?_⟩
  simp only [val_bind, val_lift, val_hash, Option.bind_some]
  split
  · rename_i h e
    erw [val_bind, hv, e]
    simp [bit]; rfl
  · rename_i hn
    simp only [wPrf, ht, hi, val_lift, prf, val_bind, val_hash, Option.bind_some] at hv
    split at hv
    · rename_i h e; exact absurd e (hn h)
    · cases hv
      erw [Option.eq_none_iff_forall_ne_some.2 hn]
      exact congrArg some (Prod.ext (Prod.ext rfl (List.append_nil _).symm) rfl)

/-- What the game does once KeyGen has shown `g` and returned `sk`. -/
noncomputable def tail (W : (C.suite N).Codec) (t₀ : (C.suite N).H.Tag) (A : OneAdv M Shown)
    (sk : (C.suite N).ServerKey) (g : Shown) : M.Prog Bool :=
  hon (upC (loadShown sk.pk)) >>= fun ld =>
    serve (rightH W sk ⟨sk.kid, sk.full⟩ (W.pk (sk.pk, sk.π))) (Prod.fst <$> wrap (calls W g ld sk.kid)
      (A ([(g.1, g.2 ++ ld)], some (W.pk (sk.pk, sk.π), kref C sk.kid))) ()) ([], fun _ => 0) >>=
      fun o => hon (judgeR sk (parsed W t₀ o.1) o.2.2)

section
variable {H : ∀ q, TR C N q} {seed : Digest} {g : Shown} {ld : Words} {a : Fin P.keyTries}
  {sk : (C.suite N).ServerKey} {d : Digest}
  (hg : (keyGen L seed).eval (fun q => H (.inr q)) = PMF.pure (g, some (a, sk)))
  (hl : (loadShown sk.pk).eval (ind H) = PMF.pure ld)

/-- Equal states that hold the key. -/
def SameKey (sk : (C.suite N).ServerKey) (e : Bytes) (l : LState W Good) (r : Unit × LState W Good) :
    Prop := l = r.2 ∧ l.2.keys = [some ((sk, e), W.pk (sk.pk, sk.π))]

section
variable {e pk : Bytes} {s : (freshT W Good).Servers} (hk : s.keys = [some ((sk, e), pk)])
  (u : Unit) (b : Book)
include hk

theorem leftL_eval (info req) : leftL L W Good (.eval info req) ((u, b), s) = (fun o => (([(0, [])], o),
    ((), if o.isSome then b.answer (0, info, req.take (8 * P.ctWords)) else b), s)) <$>
    liftR ((C.seeding N).wEvaluate W sk info (Final.cut req)) := by
  obtain ⟨_, _, _, _⟩ := s
  obtain rfl := hk
  show _ <$> _ <$> _ <$> liftR (_ <$> _) = _
  simp only [liftR, subst_map, Functor.map_map]
  exact (Functor.map_map ..).trans (Functor.map_map ..)

theorem leftL_check (info x y) : leftL L W Good (.check info x y) ((u, b), s) =
    (fun o => (([o.1], o.2), ((), { b with tested := (0, info, x) :: b.tested }), s)) <$>
    liftR (verify W sk info x y) := by
  obtain ⟨_, _, _, _⟩ := s
  obtain rfl := hk
  exact (Functor.map_map ..).trans (Functor.map_map ..)

theorem leftL_upkeep : leftL L W Good .upkeep ((u, b), s) =
    (fun o => (([o], some (W.pk (sk.pk, sk.π))), ((), b), s)) <$> liftR (upkeep L sk e) := by
  obtain ⟨_, _, _, _⟩ := s
  obtain rfl := hk
  exact (Functor.map_map ..).trans ((Functor.map_map ..).trans (Functor.map_map ..))
end

include hg hl in
theorem same_step (q l r) (h : SameKey (W := W) (Good := Good) sk (C.encSk seed a d sk.kid) l r) :
    Lift (fun o o' => o.1 = o'.1 ∧ SameKey sk (C.encSk seed a d sk.kid) o.2 o'.2) 0
      ((leftL L W Good q l).eval H) ((viaH (W := W) leftH g ld sk.kid q r).eval H) := by
  obtain ⟨u, ⟨u', b⟩, s⟩ := r
  obtain ⟨rfl, h⟩ := h
  rcases q with ⟨t, r⟩ | ⟨t, x, y⟩ | _
  · refine (congr (congrArg _ ((congrArg _ (leftL_eval h ..)).trans (eval_map ..)))
      ((eval_map ..).trans ((congrArg (PMF.map _) ((congrArg _ (leftH_eval h ..)).trans
        (eval_map ..))).trans (PMF.map_comp ..)))).mpr ?_
    exact Lift.map_iff (Lift.refl _ fun o _ => ⟨rfl, rfl, h⟩)
  · obtain ⟨o, h1, l, h2, h3⟩ := eval_verify (W := W) (fun q => H (.inr q)) sk t x y
    refine (congr (congrArg _ ((congrArg _ (leftL_check h ..)).trans ((eval_map ..).trans
      ((congrArg (PMF.map _) ((eval_right ..).trans h3)).trans (PMF.pure_map ..)))))
      ((eval_bind ..).trans ((congrArg (PMF.bind · _) ((congrArg _ (leftH_check h ..)).trans
        ((eval_map ..).trans ((congrArg (PMF.map _) ((eval_right ..).trans h1)).trans
        (PMF.pure_map ..))))).trans ((PMF.pure_bind ..).trans ((eval_map ..).trans
        ((congrArg (PMF.map _) ((eval_upC ..).trans h2)).trans (PMF.pure_map ..))))))).mpr ?_
    exact Lift.pure ⟨rfl, rfl, h⟩
  · have e : (upkeep L sk (C.encSk seed a d sk.kid)).eval (fun q => H (.inr q)) =
        PMF.pure (g.1, ld ++ g.2 ++ loadEk P) := by
      have e : ((C.encSk seed a d sk.kid).drop 2).take num(digestBytes) = encD seed := by
        simp [Consts.encSk, Consts.header, length_encD]
      rw [upkeep, eval_bind, eval_zlift, e, partialInv_left encD_injective]
      erw [hl, PMF.pure_bind, eval_bind, hg, PMF.pure_bind]; rfl
    refine (congr (congrArg _ ((congrArg _ (leftL_upkeep h ..)).trans ((eval_map ..).trans
      ((congrArg (PMF.map _) ((eval_right ..).trans e)).trans (PMF.pure_map ..)))))
      ((eval_map ..).trans ((congrArg (PMF.map _) (congrArg _ (leftH_upkeep h ..))).trans
        (PMF.pure_map ..)))).mpr ?_
    exact Lift.pure ⟨rfl, rfl, h⟩

theorem same_judge {e pk} (f) (l : LState W Good) (h : l.2.keys = [some ((sk, e), pk)]) :
    (judgeS L W Good (f, l)).eval H = (judgeL (f, l)).eval H := by
  classical
  obtain ⟨b, ks, s1, s2, s3⟩ := l
  obtain rfl : ks = _ := h
  unfold judgeS judgeG judgeL
  refine (apply_ite (Comp.eval H) ..).trans (Eq.trans ?_ (apply_ite (Comp.eval H) ..).symm)
  congr 1
  refine eval_every_congr fun io _ => ?_
  obtain ⟨o, h1, l, -, h3⟩ := eval_verify (W := W) (fun q => H (.inr q)) sk f.1 io.1 io.2
  show Comp.eval H (_ <$> _ <$> _ <$> _ <$> liftR (verify W sk _ _ _)) =
    Comp.eval H (_ <$> _ <$> _ <$> _ <$> liftR (_ <$> _))
  simp only [eval_map, eval_right, h1, h3, PMF.pure_map]
end

theorem det_loadShown (pk : PubKey C.hashes) : (loadShown (N := N) pk).Det := (Det.ask _).map _

theorem key_evalL {H : ∀ q, TR C N q} {seed g k}
    (hg : (keyGen L seed).eval (fun q => H (.inr q)) = PMF.pure (g, k)) :
    ((freshL L W Good).keyGen (encD seed)).eval H = k.elim (PMF.pure (g, none)) fun k =>
      ((loadShown k.2.pk).eval (ind H)).map fun ld => ((g.1, g.2 ++ ld), some
        ((k.2, C.encSk seed k.1 (H (.inr (.inr (.kid2 k.2.π)))) k.2.kid), W.pk (k.2.pk, k.2.π))) := by
  show Comp.eval H (match partialInv encD (encD seed) with | none => _ | some s => _) = _
  rw [partialInv_left encD_injective]
  refine (eval_right ..).trans ((eval_bind ..).trans ?_)
  erw [eval_bind, hg, PMF.pure_bind]
  rcases k with _ | ⟨a, k⟩
  · exact PMF.pure_bind ..
  · erw [eval_map, eval_zlift, PMF.bind_map]; rfl

/-- The game on given tapes, with the leakage handed over. -/
noncomputable def gameL (L : N.Shows) (W : (C.suite N).Codec) (t₀ : (C.suite N).H.Tag)
    (A : OneAdv M Shown) (ts : Fin P.keyTries → (C.seeding N).KT) : M.Prog Bool :=
  hon (liftR (keyGenOn L ts)) >>= fun g => g.2.elim (pure false) fun k => tail W t₀ A k.2 g.1

theorem one_le_gameL (hW : W.Ok) (hc : CtFirst W) (hd : ∀ s, (keyGen L s).Det) {ok}
    (hM : M.Pointwise ok) (t₀) (A : OneAdv M Shown) :
    (freshL L W Good).omuAdv (one A) ≤ M.run (coin (PMF.uniformOfFintype Digest) >>= fun s =>
      hon (liftR ((C.seeding N).keyTapes s)) >>= gameL L W t₀ A) true := by
  have e : ∀ s : Digest, hon (liftR ((C.seeding N).keyTapes s)) >>= gameL L W t₀ A =
      hon (liftR (keyGen L s)) >>= fun g => g.2.elim (pure false) fun k => tail W t₀ A k.2 g.1 :=
    fun s => by
      symm; unfold keyGen liftR Model.hon
      erw [subst_bind, subst_bind, bind_assoc]; rfl
  rw [Scheme.omuAdv, Scheme.real, one_gameG, funext e, ← pr_true_eq, ← pr_true_eq]
  refine (hM.pr_le (ε := 0) fun H _ τ e t => ?_).trans_eq (add_zero _)
  refine Lift.pr_le (Φ := fun a b => a = true → b = true) ?_ fun _ _ h => h
  refine (congr (congrArg _ (at_run_hon_bind H e t _ _))
    (run_coin_bind (M := M.at H e t) _ _)).mpr ?_
  simp only [Scheme.servers, Scheme.newSeed, eval_bind, eval_map, eval_coin, PMF.bind_map,
    PMF.bind_bind]
  refine (congrArg (Lift _ _ · _) (PMF.bind_map ..)).mpr (Lift.bind_same _ fun seed _ => ?_)
  obtain ⟨⟨g, k⟩, hg⟩ := (hd seed).eval_pure (H := fun q => H (.inr q))
  refine (congrArg _ ((at_run_hon_bind H e t _ _).trans
    ((congrArg (PMF.bind · _) ((eval_right ..).trans hg)).trans (PMF.pure_bind ..)))).mpr ?_
  simp only [Function.comp_def, eval_bind, key_evalL hg]
  rcases k with _ | ⟨a, sk⟩
  · simp only [Option.elim]
    erw [PMF.pure_bind, eval_pure, PMF.pure_bind]
    refine play_never e t (A ([g], none)) (h := leftL L W Good) (j := judgeS L W Good)
      (fun l => l.2.keys = [none]) ?_ ?_ rfl _
    · rintro q ⟨l, _, _, _, _⟩ rfl o ho
      cases q <;> obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho <;> rfl
    · rintro ⟨f, l, _, _, _, _⟩ rfl
      exact judge_none (o := (f, l, _)) rfl
  · obtain ⟨ld, hl⟩ := (det_loadShown (N := N) sk.pk).eval_pure (H := ind H)
    simp only [Option.elim]
    erw [hl, PMF.pure_map, PMF.pure_bind, eval_pure, PMF.pure_bind]
    refine (congrArg _ ((at_run_hon_bind H e t _ _).trans
      ((congrArg (PMF.bind · _) ((eval_upC ..).trans hl)).trans (PMF.pure_bind ..)))).mpr ?_
    erw [serve_calls, bind_map_left]
    refine play_lift e t (A ([(g.1, g.2 ++ ld)], some (W.pk (sk.pk, sk.π), kref C sk.kid)))
      (h := leftL L W Good) (j := judgeS L W Good)
      (h' := viaH (W := W) (rightH W sk ⟨sk.kid, sk.full⟩ (W.pk (sk.pk, sk.π))) g ld sk.kid)
      (j' := fun o => judgeR sk (parsed W t₀ o.1) o.2.2.2)
      (fun l r => Agree H sk (C.encSk seed a (H (.inr (.inr (.kid2 sk.π)))) sk.kid)
        (W.pk (sk.pk, sk.π)) l r.2) (fun q l r h => ?_)
      (fun f l r h m => judge_agree hW t₀ h ((congrArg (true ∈ PMF.support ·) (same_judge f l h.keys)).mp m))
      ⟨rfl, rfl, fun _ => rfl, by simp, by simp⟩
    refine ((same_step hg hl q l ((), l) ⟨rfl, h.keys⟩).trans (Ψ := fun o o' => o.1 = o'.1 ∧
      Agree H sk (C.encSk seed a (H (.inr (.inr (.kid2 sk.π)))) sk.kid) (W.pk (sk.pk, sk.π))
        o.2.2 o'.2.2) (δ := 0) ?_).mono ?_ (by simp)
    · have s := agree_step hW hc q l h
      rcases q with _ | _ | _ <;> simp only [viaH, eval_map, eval_bind]
      · exact Lift.map_iff (s.mono (fun _ _ h => ⟨by rw [h.1], h.2⟩) le_rfl)
      · refine (s.bind (δ := 0) fun o _ o' _ h => ?_).mono (fun _ _ h => h) (by simp)
        rw [h.1]
        exact Lift.map_iff (Lift.refl _ fun _ _ => ⟨rfl, h.2⟩)
      · exact Lift.map_iff (s.mono (fun _ _ h => ⟨by rw [h.1], h.2⟩) le_rfl)
    · rintro o o'' ⟨o', ⟨h1, h2, -⟩, h3, h4⟩
      exact ⟨h1.trans h3, h2 ▸ h4⟩

end Sylvanite.Leak
