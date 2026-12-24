import Sylvanite.Proof.Math.Cost.LowerServe
/-! The reduction on strings against the typed one. -/
open PMF Function ENNReal
namespace Sylvanite.Cost
open Suite Seeding Bridge _root_.Sylvanite.Comp Privacy
variable {S : Suite} {Z : Seeding S} {α : Type} {W : S.Codec} (β : Bridge Bytes Block Z.Q Z.R)
  {Y : Parts S} (G : S.SymQ → S.P.F)

theorem runF_draw (n : ℕ) (H : Fun2) :
    (draw n : U S _).run (semF G) H = (Sampler.words n).dist.map (·, H) := by
  induction n with
  | zero => simp [draw, Sampler.words, Sampler.dist, PMF.pure_map]
  | succ n ih =>
    simp only [draw, op, run_bind, run_map, Sampler.words, Sampler.dist, Sampler.dist_bind]
    erw [run_ask]
    simp only [semF, PMF.bind_map, PMF.map_bind, Function.comp_def, ih, PMF.map_comp, PMF.pure_map]
    rfl

theorem runF_draws (ns : List ℕ) (H : Fun2) :
    (draws ns : U S _).run (semF G) H = (wordsLaw ns).map (·, H) := by
  induction ns with
  | nil => simp [draws, wordsLaw, PMF.pure_map]
  | cons n ns ih =>
    simp only [draws, wordsLaw, run_bind, run_map, runF_draw, PMF.bind_map, PMF.map_bind,
      Function.comp_def, ih, PMF.map_comp]

theorem runF_puts (q : Z.Q) (w : β.W q) (is : List (β.I q)) (H : Fun2) :
    ∃ O, (is.forM fun i => (op (.put (β.enc ⟨q, i⟩) (w i)) : U S _)).run (semF G) H =
      PMF.pure ((), O, H.2) ∧ (∀ i ∈ is, O (β.enc ⟨q, i⟩) = w i) ∧
      ∀ b, (∀ i ∈ is, β.enc ⟨q, i⟩ ≠ b) → O b = H.1 b := by
  induction is generalizing H with
  | nil => exact ⟨H.1, rfl, by simp, fun _ _ => rfl⟩
  | cons i is ih =>
    obtain ⟨O, h1, h2, h3⟩ := ih (update H.1 (β.enc ⟨q, i⟩) (w i), H.2)
    refine ⟨O, ?_, fun j hj => ?_, fun b hb => ?_⟩
    · rw [List.forM, run_bind, op]; erw [run_ask]; rw [semF, PMF.pure_bind]; exact h1
    · by_cases k : j ∈ is
      · exact h2 j k
      · obtain rfl : j = i := by simpa [k] using hj
        rw [h3 _ fun i' hi' e => k (by cases β.enc_inj e; exact hi')]; simp
    · rw [h3 b fun i' hi' => hb i' (by simp [hi'])]
      exact update_of_ne (hb i (by simp)).symm _ _

/-- The entries as entries of the table of all typed queries. -/
def inZ (Z : Seeding S) (E : Log S.Q S.R) : Log Z.Q Z.R := E.map fun e => ⟨.inl e.1, e.2⟩

theorem patchFn_enc (E : Log Z.Q Z.R) (O : Bytes → Block) (q i) :
    β.patchFn E O (β.enc ⟨q, i⟩) = (β.split q).symm
      (E.overlay (β.typedFn O) q, (β.split q fun j => O (β.enc ⟨q, j⟩)).2) i := by
  simp only [patchFn, dec_enc]

theorem fn_ext {O O' : Bytes → Block} (h : ∀ q i, O (β.enc ⟨q, i⟩) = O' (β.enc ⟨q, i⟩))
    (h' : ∀ b, β.dec b = none → O b = O' b) : O = O' := funext fun b => by
  cases e : β.dec b with
  | none => exact h' b e
  | some x => obtain rfl := β.dec_eq_some e; exact h _ _

theorem patchFn_nil (O : Bytes → Block) : β.patchFn [] O = O :=
  fn_ext β (fun q i => by simp [patchFn_enc, typedFn]) fun b h => by simp only [patchFn, h]

theorem runF_setQ (e : Σ q, S.R q) (E : Log Z.Q Z.R) (O P) :
    (setQ β e : U S _).run (semF G) (β.patchFn E O, P) =
      PMF.pure ((), β.patchFn (⟨.inl e.1, e.2⟩ :: E) O, P) := by
  simp only [setQ, run_bind, runF_onPub, eval_readAll, PMF.pure_map, PMF.pure_bind]
  obtain ⟨O', h1, h2, h3⟩ := runF_puts β G (.inl e.1) ((β.split (.inl e.1)).symm (e.2, (β.split _
    fun j => β.patchFn E O (β.enc ⟨.inl e.1, j⟩)).2)) Finset.univ.toList (β.patchFn E O, P)
  refine h1.trans (congrArg (fun f => PMF.pure ((), f, P)) (fn_ext β (fun q i => ?_) fun b h => ?_))
  · by_cases k : q = .inl e.1
    · subst k
      rw [h2 i (by simp)]; simp [patchFn_enc, Log.overlay]
    · rw [h3 _ fun j _ x => k (congrArg Sigma.fst (β.enc_inj x)).symm]
      simp only [patchFn_enc, Log.overlay, Log.get_cons_ne k]
  · rw [h3 b (by rintro j - rfl; simp [dec_enc] at h)]; simp only [patchFn, h]

theorem runF_setAll (E : Log S.Q S.R) (O P) :
    (E.reverse.forM (setQ β) : U S _).run (semF G) (O, P) =
      PMF.pure ((), β.patchFn (inZ Z E) O, P) := by
  induction E with
  | nil => rw [inZ, List.map_nil, patchFn_nil]; rfl
  | cons e E ih =>
    have app : ∀ (l : List (Σ q, S.R q)) (f : _ → U S Unit),
        (l ++ [e]).forM f = l.forM f >>= fun _ => f e := fun l f => by
      induction l with
      | nil => exact bind_pure' _
      | cons a l ih => simp only [List.cons_append, List.forM, ih, bind_assoc]
    rw [List.reverse_cons, app, run_bind, ih, PMF.pure_bind, runF_setQ]; rfl

variable (Y) in
noncomputable def afterB (A : ByteOmuAdv Z Bytes Block) (M : S.P.MatA) (mat : S.P.PubMat) :
    CB Z Bool :=
  coin (wordsLaw Y.sizes) >>= fun ws => liftR (Z.lift (Y.publish M mat ws)) >>= fun
    | none => .pure false
    | some (pk, π, E) => (gameS β Y G A M pk π).subst (β.patchC (inZ Z E))

theorem outF_after (hW : W.Ok) (t₀) (A : Adv S) (M mat) (H : Fun2) :
    Upper.outF G (after W β Y A M mat) H =
      ((afterB β Y G (Z.parseOmu W t₀ (eraseW A)) M mat).subst β.lower).eval H.1 := by
  simp only [Upper.outF, after, afterB, run_bind, runF_draws, runF_lower, msAt_hon, PMF.bind_map,
    PMF.map_bind, Function.comp_def, subst_bind, subst_coin, eval_bind, eval_coin, eval_liftR]
  congr 1; funext ws; congr 1; funext o
  rcases o with _ | ⟨pk, π, E⟩
  · exact PMF.pure_map _ _
  · obtain ⟨O, P⟩ := H
    rw [eval_patchC, ← runF_serve β G hW t₀ A M pk π (_, P)]
    simp only [run_bind, runF_setAll, PMF.pure_bind, Upper.outF]

theorem plain_lower (c : S.OwnM α) : (lower β c).Plain :=
  Cost.subst (w := fun _ => 0) (by rintro (q | q); exacts [plain_onPub _, Cost.ask _]) (Cost.zero c)

theorem plain_draw (n) : Upper.Plain (draw n : U S _) := by
  induction n with
  | zero => exact .pure _ _
  | succ n ih => exact .bind0 (Cost.ask _) fun _ => ih.map _

theorem plain_forM {ι} (l : List ι) {f : ι → U S Unit} (h : ∀ i, (f i).Plain) :
    Upper.Plain (l.forM f) := by
  induction l with
  | nil => exact .pure _ _
  | cons i l ih => exact .bind0 (h i) fun _ => ih

theorem plain_check (kid i b o) : (check W β kid i b o).Plain := by
  unfold check; split
  exacts [plain_lower _ _, .pure _ _]

theorem plain_after (A : Adv S) (M mat) : (after W β Y A M mat).Plain := by
  refine .bind0 ?_ fun ws => .bind0 (plain_lower _ _) fun o => ?_
  · induction Y.sizes with
    | nil => exact .pure _ _
    | cons n ns ih => exact .bind0 (plain_draw n) fun _ => ih.map _
  split
  · refine .bind0 (plain_forM _ fun e => .bind0 (plain_onPub _) fun _ =>
      plain_forM _ fun _ => Cost.ask _) fun _ => .bind0 (plain_lower _ _) fun kid =>
      .bind0 (Cost.sim (w := fun _ => 0) ?_ (Cost.zero _) _) fun o => ?_
    · rintro ((n | b) | ⟨i, b⟩ | ⟨i, b, o⟩) s <;> simp only [handler]
      · exact (Cost.ask _).map _
      · exact (Cost.ask _).map _
      · split
        exacts [(plain_lower _ _).map _, .pure _ _]
      · exact (plain_check ..).map _
    · dsimp only
      split_ifs
      · generalize o.1.2 = l
        induction l with
        | nil => exact .pure _ _
        | cons c l ih => exact .bind0 (plain_check ..) fun _ => .bind0 ih fun _ => .pure _ _
      · exact .pure _ _
  · exact .pure _ _

theorem out_onPub (c : Comp Bytes (RB Bytes Block) α) (t : Tabs) :
    outU (onPub c : U S α) G t = out (unif _) c t.pub := by
  rw [outU, Upper.out, run_onPub, PMF.map_comp]; rfl

theorem splitZ_inZ (E : Log S.Q S.R) (T : Log Z.Q Z.R) :
    splitZ (inZ Z E ++ T) = (E.foldr Logs.add (splitZ T).1, (splitZ T).2) := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    have h1 := congrArg Prod.fst ih
    have h2 := congrArg Prod.snd ih
    dsimp only at h1 h2
    rw [List.foldr_cons, ← h1, ← h2]
    rcases e with ⟨q | q | q, r⟩ <;> rfl

def NoKid (L : S.Logs) : Prop := ∀ pk π, L.1.get (.kid pk π) = none

theorem NoKid.add {L : S.Logs} (h : NoKid L) {e : Σ q, S.R q} (he : IsKey e.1) :
    NoKid (Logs.add e L) := fun pk π => by
  rcases e with ⟨q | q | q, r⟩
  · exact (Log.get_cons_ne (fun x => he.ne_kid pk π (congrArg _ x.symm)) _ _).trans (h pk π)
  · exact h pk π
  · exact h pk π

theorem NoKid.run {p : S.M α} (hp : KeyOnly p) {L : S.Logs} (h : NoKid L) :
    ∀ o ∈ (p.run S.rom L).support, NoKid o.2 := by
  induction p generalizing L with
  | pure a => intro o ho; rw [run_pure, support_pure] at ho; exact ho ▸ h
  | query q k ih =>
    intro o ho
    rw [run_query, mem_support_bind_iff] at ho
    obtain ⟨x, hx, ho⟩ := ho
    refine ih _ (hp.of_query.2 _) ?_ o ho
    rcases q with q | q
    · rw [rom_h, mem_support_map_iff] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact fun pk π => (ro_get_ne _ hy fun x =>
        hp.of_query.1.ne_kid pk π (congrArg _ x.symm)).trans (h pk π)
    · obtain ⟨y, -, rfl⟩ := (mem_support_map_iff _ _ _).1 hx
      exact h
  | sample p k ih =>
    intro o ho
    rw [run_sample, mem_support_bind_iff] at ho
    obtain ⟨x, -, ho⟩ := ho
    exact ih _ (Cost.of_sample hp _) h o ho

theorem noKid_of_leftover {T₀} {L : S.Logs} (h : S.Leftover T₀ L) : NoKid L := fun pk π => by
  by_contra n
  obtain ⟨r, e⟩ := Option.ne_none_iff_exists'.1 n
  obtain ⟨s, e⟩ := h.1 _ (Log.mem_of_get e)
  cases e

/-- What this file needs of `publish`. -/
structure PubShape (Y : Parts S) : Prop where
  only : ∀ M mat ws, KeyOnly (Y.publish M mat ws)
  keys : ∀ M mat ws L pk π E L', (some (pk, π, E), L') ∈ ((Y.publish M mat ws).run S.rom L).support →
    ∀ e ∈ E, IsKey e.1

theorem PubHyp.shape {X Zl res δ} (h : PubHyp Y X Zl res δ) : PubShape Y := ⟨h.only, h.keys⟩

theorem close_bind {β} {p : PMF α} {f g : α → PMF β} {ε} (h : ∀ a ∈ p.support, Close ε (f a) (g a)) :
    Close ε (p.bind f) (p.bind g) := fun E => by
  simp only [pr_bind_ex]
  exact ⟨ex_le_add _ fun a ha => (h a ha E).1, ex_le_add _ fun a ha => (h a ha E).2⟩

theorem run_lift_bind {β} {p : S.M α} (hp : KeyOnly p) (T : Log Z.Q Z.R) (f : α × Z.Logs → PMF β) :
    (((Z.lift p).run (ro (unif Z.R)) T).bind fun o => f (o.1, splitZ o.2)) =
      (p.run S.rom (splitZ T).1).bind fun o => f (o.1, o.2, (splitZ T).2) := by
  have := congrArg (PMF.bind · f) ((run_splitZ (Z.lift p) T).trans (hp.run_lift _))
  simpa only [PMF.bind_map, Function.comp_def] using this

variable {β}
theorem afterB_close (hF : Fits β Y) (hP : PubShape Y) (t₀) {A : Adv S} {qH qE qV}
    (hA : (eraseW A).Bounded qH qE qV) (M mat) (t : β.Tab) {L : S.Logs} (hL : NoKid L) :
    Close (2 * Z.kidErr (qH + 3))
      (outZ (Prod.fst <$> (afterB β Y G (Z.parseOmu W t₀ (eraseW A)) M mat).sim β.raise t) (L, []))
      (published Y M mat (serveT Y.X (typedFrom W β t₀ A t) M G) L) := by
  obtain ⟨T, hT⟩ := splitZ_surj (Z := Z) (L, [])
  let Ar : Z.OmuAdv := fun pk π =>
    Prod.fst <$> (Z.parseOmu W t₀ (eraseW A) pk π).sim (raiseStr β toOmu) t
  let f : Option (PubKey S.H × S.pk.Proof × Log S.Q S.R) × Z.Logs → PMF Bool := fun
    | (none, _) => PMF.pure false
    | (some (pk, π, E), s) =>
      outZ ((gameK Y.X G Ar M pk π).subst Z.lowerK) (E.foldr Logs.add s.1, s.2)
  have e : outZ (Prod.fst <$> (afterB β Y G (Z.parseOmu W t₀ (eraseW A)) M mat).sim β.raise t)
      (L, []) = (wordsLaw Y.sizes).bind fun ws =>
        ((Y.publish M mat ws).run S.rom L).bind fun o => f (o.1, o.2, []) := by
    rw [← hT, ← out_splitZ]
    simp only [afterB, coin_bind, sim_sample, sim_bind, raise_liftR, bind_map_left, map_def,
      sample_bind, bind_assoc', out_sample, out_bind, pure_bind']
    congr 1; funext ws
    have := run_lift_bind (hP.only M mat ws) T f
    rw [hT] at this
    rw [← this]
    congr 1; funext o
    obtain ⟨_ | ⟨pk, π, E⟩, T'⟩ := o
    · simp [f]
    · simp only [f]
      rw [← splitZ_inZ, ← out_splitZ, ← out_patch, ← gameS_raise G hF, subst_map]
      exact (out_bind _ _ (fun o : Bool × β.Tab => Comp.pure o.1) _).symm.trans (out_congr_eval _
        (fun H => by rw [← map_def, eval_map, eval_map, raise_patchC]) _)
  rw [e, published]
  refine close_bind fun ws _ => close_bind fun o ho => ?_
  obtain ⟨_ | ⟨pk, π, E⟩, L'⟩ := o
  · exact (Close.of_eq rfl).mono zero_le
  · refine gameK_close Y.X G ((cost_raiseStr β toOmu (by rintro (q | q) <;> exact Cost.ask _)
      (fun _ => rfl) (fun _ => rfl) (parseOmu_bounded hA t₀ pk π).1 _).map _) M ?_
    have h1 : NoKid L' := hL.run (hP.only M mat ws) _ ho
    have h2 := hP.keys _ _ _ _ _ _ _ _ ho
    clear ho
    induction E with
    | nil => exact h1
    | cons e E ih => exact NoKid.add (ih fun e he => h2 e (by simp [he])) (h2 e (by simp))

theorem lowerIdeal (hF : Fits β Y) (hW : W.Ok) (hP : PubShape Y) (t₀) {A : Adv S} {qH qE qV}
    (hA : (eraseW A).Bounded qH qE qV) : LowerIdeal W β Y t₀ A (2 * Z.kidErr (qH + 3)) := by
  intro L hL
  refine ⟨(β.lift L).map fun x => ((splitZ x.1).1, x.2), fun T hT => ?_, fun M mat G sv pr => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := (mem_support_map_iff _ _ _).1 hT
    exact (lift_shared hF hL hx).2
  rw [outU, Upper.out_congr G (plain_after β A M mat) (plain_onPub _) (fun H =>
    (outF_after β G hW t₀ A M mat H).trans (by
      rw [Upper.outF, runF_onPub, PMF.map_comp]; exact (PMF.map_id _).symm))]
  rw [← outU, out_onPub, β.law_from, PMF.bind_map]
  refine close_bind fun x hx => ?_
  have h := lift_shared hF hL hx
  rw [out_splitZ, show splitZ x.1 = ((splitZ x.1).1, []) from Prod.ext rfl h.1]
  exact afterB_close G hF hP t₀ hA M mat x.2 (noKid_of_leftover h.2)

theorem lowerReal (hF : Fits β Y) (hW : W.Ok) (hP : PubShape Y) (t₀) {A : Adv S} {qH qE qV}
    (hA : (eraseW A).Bounded qH qE qV) : LowerReal W β Y t₀ A (2 * Z.kidErr (qH + 3)) := by
  intro p hp M mat G
  let c := afterB β Y G (Z.parseOmu W t₀ (eraseW A)) M mat
  have e1 : outU (onPub (strs β p) >>= fun b => if b then after W β Y A M mat else Pure.pure false)
      G {} = out (unif _) ((liftR (Z.lift p) >>= fun b => if b then c else .pure false :
        CB Z Bool).subst β.lower) [] := by
    rw [outU, Upper.out_bind_congr G _ (k' := fun b => onPub
      ((if b then c else .pure false : CB Z Bool).subst β.lower)) _ (fun _ => plain_onPub _)]
    · rw [subst_bind, liftR_lower, ← out_onPub G _ {}, onPub, onPub, subst_bind]; rfl
    · intro b H
      rw [Upper.outF, Upper.outF, runF_onPub, PMF.map_comp]
      cases b
      · simp [PMF.pure_map]
      · exact (outF_after β G hW t₀ A M mat H).trans (PMF.map_id _).symm
    · intro b; cases b
      exacts [.pure _ _, plain_after β A M mat]
  have e2 : out (unif _) ((liftR (Z.lift p) >>= fun b => if b then c else .pure false :
        CB Z Bool).subst β.lower) [] = (p.run S.rom S.noLogs).bind fun o =>
      if o.1 then outZ (Prod.fst <$> c.sim β.raise ([], [])) (o.2, []) else PMF.pure false := by
    refine Eq.trans ?_ (run_lift_bind hp [] fun o =>
      if o.1 then outZ (Prod.fst <$> c.sim β.raise ([], [])) o.2 else PMF.pure false)
    rw [out, β.law]
    simp only [sim_bind, raise_liftR, bind_map_left, run_bind, PMF.map_bind]
    congr 1; funext o
    obtain ⟨_ | _, T⟩ := o
    · simp [PMF.pure_map]
    · simp only [if_true, ← out_splitZ, out, run_map, PMF.map_comp]; rfl
  rw [e1, e2, outS, ← pr_true_eq, ← pr_true_eq, ← pr_true_eq, pr_bind_ex, pr_bind_ex, Pr_map,
    pr_eq_ex (p.run _ _), ← ex_mul_const, ← ex_add]
  refine ex_mono _ fun o ho => ?_
  obtain ⟨_ | _, T⟩ := o
  · simp
  · simpa using (afterB_close G hF hP t₀ hA M mat ([], [])
      (NoKid.run hp (fun _ _ => rfl) _ ho) (· = true)).2

end Sylvanite.Cost
