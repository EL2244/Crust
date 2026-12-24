import Sylvanite.Proof.Math.Final.OmuCache
import Sylvanite.Proof.Math.Final.Average
/-! The one-key game on byte strings reduces to the typed game, in every model that is an average over fixed
functions. -/
open ENNReal
namespace Sylvanite.Final
open Function Model Suite Seeding
open Sylvanite.Comp hiding pure

section
variable {Q G σ ι : Type} {R : Q → Type} {RG : G → Type} {M : Model Q R}

theorem allC_eq (l : List (Comp Q R Bool)) : allC l = every l := by
  induction l with
  | nil => rfl
  | cons c l ih => simp only [allC, every, ih]

theorem mem_every {H : ∀ q, R q} {l : List ι} {c : ι → Comp Q R Bool}
    (h : May H (every (l.map c)) true) : ∀ i ∈ l, May H (c i) true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [May, List.map_cons, every_cons, eval_bind, PMF.mem_support_bind_iff, eval_pure,
      PMF.mem_support_pure_iff] at h
    obtain ⟨b, hb, r, hr, e⟩ := h
    obtain ⟨rfl, rfl⟩ := Bool.and_eq_true_iff.1 e.symm
    exact List.forall_mem_cons.2 ⟨hb, ih hr⟩

theorem serve_every {h : ∀ q, σ → Comp Q R (RG q × σ)} {s : σ} {c : ι → M.Adv G RG Bool}
    {c' : ι → Comp Q R Bool} (e : ∀ i, serve h (c i) s = (·, s) <$> hon (c' i)) (l : List ι) :
    serve h (every (l.map c)) s = (·, s) <$> hon (every (l.map c')) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [every_cons, e, ih]; rfl

theorem check_state {Leak} (S : Scheme Q R Leak) (i t x y s) : S.servers (.check i t x y) s =
    (·, s) <$> Prod.fst <$> S.servers (.check i t x y) s := by
  simp only [Scheme.servers, Scheme.onKey]
  split
  · simp
  · rfl

variable {H : ∀ q, R q} {τ σ' α : Type} (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ)
  {h : ∀ q, σ → Comp Q R (RG q × σ)} {h' : ∀ q, σ' → Comp Q R (RG q × σ')} (B : M.Adv G RG α)
  {j : α × σ → Comp Q R Bool} {j' : α × σ' → Comp Q R Bool}

theorem serve_at (s : σ) : serve (M := M.at H e t) h B s = serve (M := M) h B s := by
  unfold serve; congr 1; funext q s; cases q <;> rfl

theorem play_never (I : σ → Prop) (hI : ∀ q s, I s → ∀ o ∈ ((h q s).eval H).support, I o.2)
    (hj : ∀ o, I o.2 → ¬ May H (j o) true) {s} (hs : I s) (p : PMF Bool) :
    Lift (fun a b => a = true → b = true) 0
      ((M.at H e t).run ((serve h B s >>= fun o => hon (j o) : M.Prog Bool))) p := by
  rw [at_run_bind_hon]
  refine Lift.of_forall fun x hx _ _ ex => ?_
  subst ex
  obtain ⟨o, ho, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 hx
  exact absurd m (hj o (serve_inv e t I hI B hs o (serve_at e t B s ▸ ho)))

theorem play_lift (Φ : σ → σ' → Prop) (step : ∀ q s s', Φ s s' →
      Lift (fun o o' => o.1 = o'.1 ∧ Φ o.2 o'.2) 0 ((h q s).eval H) ((h' q s').eval H))
    (hj : ∀ a s s', Φ s s' → May H (j (a, s)) true → Gives H (j' (a, s')) true) {s s'}
    (hs : Φ s s') : Lift (fun a b => a = true → b = true) 0
      ((M.at H e t).run ((serve h B s >>= fun o => hon (j o) : M.Prog Bool)))
      ((M.at H e t).run ((serve h' B s' >>= fun o => hon (j' o) : M.Prog Bool))) := by
  rw [at_run_bind_hon, at_run_bind_hon]
  rw [← serve_at e t B s, ← serve_at e t B s']
  refine ((serve_lift e t Φ step B hs).bind (δ := 0) ?_).mono (fun _ _ h => h) (by simp)
  rintro ⟨f, l⟩ - ⟨_, r⟩ - ⟨rfl, h⟩
  refine Lift.of_forall fun x hx y hy ex => ?_
  subst ex
  rw [hj _ _ _ h hx] at hy
  exact (PMF.mem_support_pure_iff _ _).1 hy
end

theorem prf_det {S : Suite} (kid k t x) : (S.prf kid k t x).Det := by
  refine .query _ _ fun r => ?_
  show Det (match S.H.toH r with | some h => _ | _ => _)
  split
  · refine .query _ _ fun r => ?_
    show Det (if _ then _ else _)
    split
    · exact .pure _
    · exact .query _ _ fun _ => .pure _
  · exact .pure _

theorem parseFg_spec {S : Suite} (W : S.Codec) (t₀) (fg : WForgery S) {t} (ht : W.tag t = fg.1)
    (hx : ∀ io ∈ fg.2, io.1 ∈ Set.range W.input) : fg = (W.tag (parseFg W t₀ fg).1,
      (parseFg W t₀ fg).2.map fun io => (W.input io.1, io.2)) := by
  have ex : ∃ g : S.Forgery, fg = (W.tag g.1, g.2.map fun io => (W.input io.1, io.2)) := by
    refine ⟨(t, fg.2.pmap (fun io (p : io.1 ∈ Set.range W.input) => (p.choose, io.2)) hx),
      Prod.ext ht.symm ?_⟩
    apply List.ext_getElem (by simp)
    intro k h1 h2
    simp only [List.getElem_map, List.getElem_pmap]
    exact Prod.ext (Exists.choose_spec (hx _ (List.getElem_mem h1))).symm rfl
  rw [parseFg, dif_pos ex]
  exact ex.choose_spec

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {M : Model (TQ C N) (TR C N)}
  {W : (C.suite N).Codec} {Good : P.PkWit → Prop}

open Classical in
noncomputable def judgeL (o : (Bytes × List (Bytes × Bytes)) × LState W Good) :
    Comp (TQ C N) (TR C N) Bool :=
  if (freshT W Good).OneMore o.2.1.2 (0, o.1) then
    every (o.1.2.map fun io => Prod.snd <$> Prod.fst <$>
      (freshT W Good).servers (.check 0 o.1.1 io.1 io.2) o.2.2)
  else pure false

open Classical in
noncomputable def judgeR (sk : (C.suite N).ServerKey) (fg : (C.suite N).Forgery)
    (n : (C.suite N).H.Tag → ℕ) : Comp (TQ C N) (TR C N) Bool :=
  if (C.suite N).OneMore n fg then
    liftR ((C.seeding N).lift (allC (fg.2.map fun io =>
      (fun o => decide (o = some io.2)) <$> (C.suite N).direct sk fg.1 io.1)))
  else pure false

theorem one_game (A : Scheme.OneAdv M ℕ) :
    Prod.fst <$> serve (freshT W Good).servers ((freshT W Good).omu (Scheme.one A)) {} =
      hon ((freshT W Good).servers (.key none) {}) >>= fun k =>
        serve leftH (A k.1) (((), { keys := 1 }), k.2) >>= fun o => hon (judgeL o) := by
  simp only [Scheme.omu, Scheme.one, wrap_bind, wrap_call, wrap_map, Scheme.noted, serve_bind,
    serve_call, bind_map_left, bind_assoc, map_bind]
  congr 1; funext k
  erw [serve_one, bind_map_left]
  congr 1; funext o
  unfold judgeL
  dsimp only
  split_ifs
  · rw [serve_every (c' := fun io : Bytes × Bytes => Prod.snd <$> Prod.fst <$>
      (freshT W Good).servers (.check 0 o.1.1 io.1 io.2) o.2.2), Functor.map_map]
    · exact id_map _
    · intro io
      rw [serve_map, serve_call, check_state]
      simp
  · rfl

/-- The typed forgery that `cache` returns. -/
noncomputable abbrev parsed (W : (C.suite N).Codec) (t₀ : (C.suite N).H.Tag)
    (f : Bytes × List (Bytes × Bytes)) : (C.suite N).Forgery :=
  parseFg W t₀ (f.1, f.2.map fun io => (io.1, (partialInv encD io.2).getD default))

theorem typed_game (t₀) (A : Scheme.OneAdv M ℕ) : typedOmu (cache W t₀ A) =
    coin (PMF.uniformOfFintype Digest) >>= fun seed => hon (liftR ((C.seeding N).keyGen seed)) >>=
      fun k => k.elim (pure false) fun k =>
        hon (liftR ((C.seeding N).lift (expandKey k.2.pk k.2.π))) >>= fun ck =>
          serve (rightH W k.2 ck (W.pk (k.2.pk, k.2.π))) (A ([0], some (W.pk (k.2.pk, k.2.π), kref C ck.kid)))
            ([], fun _ => 0) >>= fun o => hon (judgeR k.2 (parsed W t₀ o.1) o.2.2) := by
  unfold typedOmu
  congr 1; funext seed; congr 1; funext k
  rcases k with _ | ⟨a, sk⟩
  · rfl
  simp only [cache, serve_bind, serve_alone, serve_map, serve_cached, bind_map_left, bind_assoc,
    Option.elim]
  congr 1; funext ck; congr 1; funext o
  unfold judgeR
  split_ifs <;> rfl

theorem key_eval (H : ∀ q, TR C N q) : ((freshT W Good).servers (.key none) {}).eval H =
    (PMF.uniformOfFintype Digest).bind fun seed =>
      (((C.seeding N).keyGen seed).eval fun q => H (.inr q)).map fun k => k.elim
        (([0], none), { keys := [none] }) fun k => (([0], some (W.pk (k.2.pk, k.2.π), kref C k.2.kid)),
          { keys := [some ((k.2, C.encSk seed k.1 (H (.inr (.inr (.kid2 k.2.π)))) k.2.kid),
            W.pk (k.2.pk, k.2.π))] }) := by
  simp only [Scheme.servers, Scheme.newSeed, eval_bind, eval_map, eval_coin, PMF.bind_map]
  refine (PMF.bind_map ..).trans ?_
  congr 1; funext seed
  have e : ((freshT W Good).keyGen (encD seed)).eval H =
      (((C.seeding N).keyGen seed).eval fun q => H (.inr q)).map fun k => (0, k.map fun k =>
        ((k.2, C.encSk seed k.1 (H (.inr (.inr (.kid2 k.2.π)))) k.2.kid), W.pk (k.2.pk, k.2.π))) := by
    show Comp.eval H (match partialInv encD (encD seed) with | none => _ | some s => _) = _
    rw [partialInv_left encD_injective]
    refine (eval_right ..).trans ((eval_bind ..).trans ?_)
    refine (congrArg (PMF.bind · _) (eval_map ..)).trans ((PMF.bind_map ..).trans ?_)
    congr 1; funext k
    rcases k with _ | ⟨a, k⟩ <;> rfl
  refine (eval_bind ..).trans ?_
  rw [e]
  refine (PMF.bind_map ..).trans ?_
  congr 1; funext k
  rcases k with _ | ⟨a, k⟩ <;> rfl

theorem judge_none {H : ∀ q, TR C N q} {o : _ × LState W Good} (h : o.2.2.keys = [none]) :
    ¬ May H (judgeL o) true := by
  unfold judgeL
  split_ifs with c
  · intro m
    obtain ⟨f, l, _, _, _, _⟩ := o
    obtain rfl := h
    obtain ⟨io, hio⟩ := List.exists_mem_of_length_pos (l := f.2) (c.2.1 ▸ Nat.succ_pos _)
    simpa [May, Scheme.servers, Scheme.onKey] using mem_every m io hio
  · simp [May]

theorem judge_agree (hW : W.Ok) (t₀) {H : ∀ q, TR C N q} {sk e pk f} {l : LState W Good} {r}
    (h : Agree H sk e pk l r) (m : May H (judgeL (f, l)) true) :
    Gives H (judgeR sk (parsed W t₀ f) r.2) true := by
  unfold judgeL at m
  split_ifs at m with c
  swap; · simp [May] at m
  obtain ⟨l, _, s1, s2, s3⟩ := l
  obtain rfl := h.keys
  have val : ∀ io ∈ f.2, ∃ t x d, W.tag t = f.1 ∧ W.input x = io.1 ∧ encD d = io.2 ∧
      ((C.suite N).direct sk t x).eval (induced fun q => H (.inr q)) = PMF.pure (some d) := by
    intro io hio
    have m := mem_every m io hio
    have e : Comp.eval H (Prod.snd <$> Prod.fst <$> (freshT W Good).servers (.check 0 f.1 io.1 io.2)
        ⟨[some ((sk, e), pk)], s1, s2, s3⟩) = (((C.seeding N).wPrf W sk.kid sk.coins.k f.1 io.1).eval
        fun q => H (.inr q)).map fun o => decide (o.map encD = some io.2) := by
      show Comp.eval H (_ <$> _ <$> _ <$> _ <$> liftR (_ <$> _)) = _
      simp only [eval_map, eval_right, PMF.map_comp]; rfl
    erw [May, e, PMF.mem_support_map_iff] at m
    obtain ⟨o, ho, eo⟩ := m
    obtain ⟨d, rfl, ed⟩ := Option.map_eq_some_iff.1 (of_decide_eq_true eo)
    unfold wPrf at ho
    split at ho
    · rename_i t x ht hx
      rw [eval_zlift] at ho
      obtain ⟨a, ha⟩ := (prf_det (S := C.suite N) sk.kid sk.coins.k t x).eval_pure
        (H := induced fun q => H (.inr q))
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 (ha ▸ ho)
      exact ⟨t, x, d, partialInv_some ht, partialInv_some hx, ed, ha⟩
    · exact nomatch (PMF.mem_support_pure_iff _ _).1 ho
  obtain ⟨io₀, h₀⟩ := List.exists_mem_of_length_pos (l := f.2) (c.2.1 ▸ Nat.succ_pos _)
  obtain ⟨t, -, -, ht, -⟩ := val io₀ h₀
  have hg := parseFg_spec W t₀ (f.1, f.2.map fun io => (io.1, (partialInv encD io.2).getD default))
    ht fun io hio => by
      obtain ⟨io', h', rfl⟩ := List.mem_map.1 hio
      obtain ⟨_, x, _, -, e, -⟩ := val io' h'
      exact ⟨x, e⟩
  change _ = (W.tag (parsed W t₀ f).1, (parsed W t₀ f).2.map fun io => (W.input io.1, io.2)) at hg
  generalize parsed W t₀ f = g at hg
  obtain ⟨g1, g2⟩ := Prod.mk.inj hg
  have hm : f.2.map Prod.fst = (g.2.map Prod.fst).map W.input := by
    have := congrArg (List.map Prod.fst) g2
    erw [List.map_map, List.map_map] at this
    rw [List.map_map]; exact this
  have one : (C.suite N).OneMore r.2 g := by
    refine ⟨?_, List.Nodup.of_map W.input (hm ▸ c.2.2.1)⟩
    have l1 : g.2.length = f.2.length := by simpa using (congrArg List.length hm).symm
    rw [l1, ← h.cnt, ← g1]; exact c.2.1
  rw [judgeR, if_pos one, Gives, eval_right, eval_zlift, allC_eq]
  refine (eval_every (v := fun _ => true) fun io hio => ?_).trans
    (congrArg _ (List.all_eq_true.2 fun _ _ => rfl))
  obtain ⟨io', h', e'⟩ := List.mem_map.1 ((congrArg ((W.input io.1, io.2) ∈ ·) g2).mpr (List.mem_map_of_mem
    (f := fun io => (W.input io.1, io.2)) hio))
  obtain ⟨t, x, d, e1, e2, e3, ev⟩ := val io' h'
  obtain ⟨e4, e5⟩ := Prod.mk.inj e'
  obtain rfl := hW.tag (e1.trans g1)
  obtain rfl := hW.input (e2.trans e4)
  have e6 : d = io.2 := by
    rw [← e3] at e5
    exact (congrArg (Option.getD · default) (partialInv_left encD_injective d)).symm.trans e5
  rw [Gives, eval_map, ev]
  exact (PMF.pure_map ..).trans (congrArg _ (@decide_eq_true _ (_) (congrArg some e6)))

theorem left_keys (q) (l : LState W Good) (H) (h : l.2.keys = [none]) :
    ∀ o ∈ ((leftH q l).eval H).support, o.2.2.keys = [none] := by
  obtain ⟨l, _, _, _, _⟩ := l
  obtain rfl := h
  intro o ho
  cases q <;> obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho <;> rfl

theorem expandKey_eval {H : ∀ q, TR C N q} {seed a sk}
    (hk : some (a, sk) ∈ (((C.seeding N).keyGen seed).eval fun q => H (.inr q)).support) :
    (liftR ((C.seeding N).lift (expandKey sk.pk sk.π))).eval H = PMF.pure ⟨sk.kid, sk.full⟩ := by
  obtain ⟨hA, hkid⟩ := keyGen_public _ hk
  rw [eval_right, eval_zlift]
  exact congrArg PMF.pure (congr (congrArg ClientKey.mk hkid.symm)
    (congrArg (Params.FullKey.mk _) (congrArg (Option.getD · 0) hA)))

/-- **The cache.** In every model that is an average over fixed functions, the one-key forger on
byte strings wins no more often than the typed forger `cache W t₀ A`. -/
theorem one_le_typed (hW : W.Ok) (hc : CtFirst W) {ok} (hM : M.Pointwise ok) (t₀)
    (A : Scheme.OneAdv M ℕ) :
    (freshT W Good).omuAdv (Scheme.one A) ≤ M.run (typedOmu (cache W t₀ A)) true := by
  rw [Scheme.omuAdv, Scheme.real, one_game, typed_game, ← pr_true_eq, ← pr_true_eq]
  refine (hM.pr_le (ε := 0) fun H _ τ e t => ?_).trans_eq (add_zero _)
  refine Lift.pr_le (Φ := fun a b => a = true → b = true) ?_ fun _ _ h => h
  refine (congr (congrArg _ (at_run_hon_bind H e t _ _))
    (run_coin_bind (M := M.at H e t) _ _)).mpr ?_
  rw [key_eval, PMF.bind_bind]
  refine Lift.bind_same _ fun seed _ => ?_
  refine (congr (congrArg _ (PMF.bind_map ..)) ((at_run_hon_bind H e t _ _).trans
    (congrArg (PMF.bind · _) (eval_right ..)))).mpr (Lift.bind_same _ ?_)
  rintro (_ | ⟨a, sk⟩) hk
  · exact play_never e t (A ([0], none)) (h := leftH) (j := judgeL) (fun l => l.2.keys = [none])
      (fun q s => left_keys q s H) (fun _ => judge_none) rfl _
  · refine (congrArg _ ((at_run_hon_bind H e t _ _).trans
      ((congrArg (PMF.bind · _) (expandKey_eval hk)).trans (PMF.pure_bind ..)))).mpr ?_
    exact play_lift e t (A ([0], some (W.pk (sk.pk, sk.π), kref C sk.kid))) (h := leftH)
      (h' := rightH W sk ⟨sk.kid, sk.full⟩ (W.pk (sk.pk, sk.π))) (j := judgeL)
      (j' := fun o => judgeR sk (parsed W t₀ o.1) o.2.2) (Agree H sk _ _)
      (fun q l r h => agree_step hW hc q l h) (fun _ _ _ => judge_agree hW t₀)
      ⟨rfl, rfl, fun _ => rfl, by simp, by simp⟩

end Sylvanite.Final
