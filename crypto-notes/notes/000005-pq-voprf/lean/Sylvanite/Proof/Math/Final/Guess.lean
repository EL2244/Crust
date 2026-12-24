import Sylvanite.Proof.Math.Final.Judge
import Sylvanite.Proof.Math.Final.IdealOmu
import Sylvanite.Spec.Final.RedGuess
/-! One-more unforgeability with many keys from the one-key game. -/
open ENNReal
namespace Sylvanite.Final.Scheme
open Model
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {α τ : Type} (S : Scheme Q R Leak)

/-- What `key` announces. -/
def Minted.pub {S : Scheme Q R Leak} (k : S.Minted) : List Leak × Option (Bytes × Bytes) :=
  ([k.1], k.2.map fun k => (k.2, S.ref k.1))

/-- The servers of the one-key game. -/
def Minted.alone {S : Scheme Q R Leak} (k : S.Minted) : S.Servers := { keys := [k.2] }

/-- Forwards a call to the challenge key and enters it in the book. -/
noncomputable def fwd (k : S.Minted) (q : Srv) (s : (S.Servers × Bool) × Book) :
    Comp Q R (q.Ans Leak × (S.Servers × Bool) × Book) :=
  (fun o => (o.1, s.1, S.note s.2 q o.1)) <$> S.servers q k.alone

noncomputable def mine (q : Srv) (s : (S.Servers × Bool) × Book) :
    Comp Q R (q.Ans Leak × (S.Servers × Bool) × Book) :=
  (fun o => (o.1, (o.2, s.1.2), s.2)) <$> S.servers q s.1.1

/-- The reduction and its challenger as one honest party. -/
noncomputable def joint (i : ℕ) (k : S.Minted) : ∀ q : Srv, (S.Servers × Bool) × Book →
    Comp Q R (q.Ans Leak × (S.Servers × Bool) × Book)
  | .key src, s => if s.1.1.keys.length ≠ i then S.mine (.key src) s else
      (fun o => (if o.1.isSome then k.pub else ([], none),
        ({ o.2 with keys := o.2.keys ++ [none] }, o.1.isSome), s.2)) <$> S.newSeed src s.1.1
  | .eval j t r, s => if j = i ∧ s.1.2 then S.fwd k (.eval 0 t r) s else S.mine (.eval j t r) s
  | .check j t x y, s =>
      if j = i ∧ s.1.2 then S.fwd k (.check 0 t x y) s else S.mine (.check j t x y) s
  | .upkeep j, s => if j = i ∧ s.1.2 then S.fwd k (.upkeep 0) s else S.mine (.upkeep j) s
  | q, s => S.mine q s

/-- The one-key game around a program. -/
noncomputable abbrev around (k : S.Minted) (c : OneProg M Leak α) (b : Book) :
    M.Prog (((α × Unit) × Book) × S.Servers) :=
  serve S.servers (wrap S.noted
    (wrap (fun q (u : Unit) => (·, u) <$> call (RG := Srv.Ans Leak) q.srv) c ()) b) k.alone

theorem onKey_eq {β} (s : S.Servers) (i) (d : β) (c) :
    S.onKey s i d c = (fun o => (o.1, s)) <$> S.onKey s i d c := by
  unfold onKey; split
  · simp
  · rfl

theorem around_alone {β} (k : S.Minted) (f : α → β) (c : Comp Q R α) (b : Book) :
    S.around (M := M) k (f <$> alone (hon c)) b =
      (fun a => (((f a, ()), b), k.alone)) <$> hon c := by
  simp only [around, wrap_map, wrap_alone, serve_map, serve_alone, Functor.map_map]

theorem servers_one (q : One) (s : S.Servers) :
    S.servers q.srv s = (fun o => (o.1, s)) <$> S.servers q.srv s := by
  cases q <;> simp only [One.srv, servers] <;> exact S.onKey_eq ..

theorem around_call {β} (k : S.Minted) (q : One) (f : q.srv.Ans Leak → β) (b : Book) :
    S.around (M := M) k (f <$> call q) b =
      (fun o => (((f o.1, ()), S.note b q.srv o.1), k.alone)) <$> hon (S.servers q.srv k.alone) := by
  simp only [around, wrap_map, wrap_call, noted, serve_map, serve_call, Functor.map_map]
  rw [servers_one]
  simp only [hon_map, Functor.map_map]

theorem around_step (i k q) (s : S.Servers × Bool) (b : Book) :
    S.around (M := M) k (S.others i k.pub q s) b =
      (fun o => ((((o.1, o.2.1), ()), o.2.2), k.alone)) <$> hon (S.joint i k q (s, b)) := by
  cases q <;> simp only [others, joint] <;> (try split_ifs) <;>
    simp only [ownCall, mine, fwd, hon_map, Functor.map_map] <;>
    first | exact around_alone .. | exact around_call ..

theorem around_wrap (i k) (A : M.Adv Srv (Srv.Ans Leak) α) (s : S.Servers × Bool) (b : Book) :
    S.around k (wrap (S.others i k.pub) A s) b =
      (fun o => ((((o.1, o.2.1), ()), o.2.2), k.alone)) <$> serve (S.joint i k) A (s, b) := by
  induction A generalizing s b with
  | pure a => rfl
  | query q c ih =>
    cases q with
    | inl q => exact congrArg (Comp.query q) (funext fun r => ih r s b)
    | inr q =>
      have h := S.around_step (M := M) i k q s b
      change S.around k (wrap _ (call (RG := Srv.Ans Leak) q >>= c) s) b =
        _ <$> serve _ (call (RG := Srv.Ans Leak) q >>= c) _
      simp only [around, wrap_bind, serve_bind, wrap_call, serve_call, map_bind] at h ih ⊢
      rw [h, bind_map_left]
      exact congrArg _ (funext fun o => ih _ _ _)
  | sample p c ih => exact congrArg (Comp.sample p) (funext fun r => ih r s b)

/-- The calls that the reduction does not support. -/
def wOther (q : Srv) : ℕ := q.wValue + q.wSession + q.wFinish

/-- `h` with a fixed answer to the calls that are not supported. -/
noncomputable def only {σ} (h : ∀ q : Srv, σ → Comp Q R (q.Ans Leak × σ)) (q : Srv) (s : σ) :
    Comp Q R (q.Ans Leak × σ) :=
  if wOther q = 0 then h q s else (fun o => (o.1, s)) <$> S.servers q {}

theorem serve_only {σ} (h : ∀ q : Srv, σ → Comp Q R (q.Ans Leak × σ))
    {A : M.Adv Srv (Srv.Ans Leak) α} (hA : Calls A wOther 0) (s : σ) :
    serve h A s = serve (S.only h) A s :=
  serve_congr_calls (fun q e => by funext s; simp [only, e]) hA s

structure Sync (i : ℕ) (k : S.Minted) (x : Book × S.Servers) (y : (S.Servers × Bool) × Book) :
    Prop where
  st : y.1.1 = { x.2 with keys := x.2.keys.set i none }
  key : x.2.keys[i]?.join = if y.1.2 then k.2 else none
  live : y.1.2 → i < x.2.keys.length
  len : x.1.keys = x.2.keys.length
  seen : ∀ t d, (i, t, d) ∈ x.1.seen ↔ (0, t, d) ∈ y.2.seen
  cnt : ∀ t, x.1.cnt i t = y.2.cnt 0 t
  clean : y.2.corrupt = [] ∧ y.2.given = []

theorem onKey_join {β} (s s' : S.Servers) {i j} (h : s.keys[i]?.join = s'.keys[j]?.join) (d : β)
    (c) : S.onKey s i d c = (fun o => (o.1, s)) <$> S.onKey s' j d c := by
  unfold onKey
  rcases h₁ : s.keys[i]? with _ | _ | a <;> rcases h₂ : s'.keys[j]? with _ | _ | b <;>
    simp_all <;> rfl

variable {S}

theorem Sync.other {i k x y} (h : S.Sync i k x y) {j} (hj : ¬ (j = i ∧ y.1.2)) :
    x.2.keys[j]?.join = y.1.1.keys[j]?.join := by
  rw [h.st]
  by_cases e : j = i
  · subst e
    have := h.key
    rw [if_neg (by simpa using hj)] at this
    rw [this, List.getElem?_set_self']; cases x.2.keys[j]? <;> rfl
  · rw [List.getElem?_set_ne (Ne.symm e)]

theorem Sync.chal {i k x y} (h : S.Sync i k x y) (hl : y.1.2 = true) :
    x.2.keys[i]?.join = k.alone.keys[0]?.join := by rw [h.key, if_pos hl]; rfl

theorem answer_seen (b : Book) (r p : Triple) : p ∈ (b.answer r).seen ↔ p = r ∨ p ∈ b.seen := by
  unfold Book.answer; split_ifs with h
  · exact ⟨.inr, fun e => e.elim (· ▸ h) id⟩
  · simp

theorem step_sync {H : ∀ q, R q} {i k} (q : Srv) (hq : wOther q = 0) {x y} (h : S.Sync i k x y) :
    Lift (fun o o' => i ∈ o.2.1.corrupt ∨ (o.1 = o'.1 ∧ S.Sync i k o.2 o'.2)) 0
      ((S.withBook (S.preset (Function.update (fun _ => none) i (some k))) q x).eval H)
      ((S.joint i k q y).eval H) := by
  obtain ⟨b, s⟩ := x
  obtain ⟨⟨s', live⟩, b'⟩ := y
  have st : s' = _ := h.st
  cases q with
  | key src =>
    have hl : s'.keys.length = s.keys.length := by rw [st]; simp
    have ns : S.newSeed src s' = (fun o => (o.1, { o.2 with keys := s'.keys })) <$>
        S.newSeed src s := by
      rcases src with _ | ⟨j, l⟩ <;> simp only [newSeed, st]
      · simp
      · split_ifs
        · rfl
        · simp; rfl
    simp only [withBook, preset, joint, mine, servers, hl, ns]
    split_ifs with e
    · simp only [Function.update_of_ne e, eval_map, eval_bind, PMF.map_bind, PMF.bind_map]
      refine Lift.bind_same _ ?_
      rintro ⟨_ | seed, s₁⟩ h₁ <;> have hk : s₁.keys = s.keys := (newSeed_keys h₁).1
      all_goals
        have sy : ∀ z, S.Sync i k ({ b with keys := b.keys + 1 }, { s₁ with keys := s₁.keys ++ [z] })
            (({ s₁ with keys := s'.keys ++ [z] }, live), b') := fun z => by
          refine ⟨?_, ?_, fun a => ?_, ?_, h.seen, h.cnt, h.clean⟩
          · simp only [st, hk]
            rcases Nat.lt_or_gt_of_ne e with c | c
            · rw [List.set_eq_of_length_le c.le, List.set_eq_of_length_le (by simpa using c)]
            · rw [List.set_append_left _ _ c]
          · rw [← h.key, hk]
            rcases Nat.lt_or_gt_of_ne e with c | c
            · rw [List.getElem?_eq_none c.le, List.getElem?_eq_none (by simpa using c)]
            · rw [List.getElem?_append_left c]
          · have := h.live a; simp [hk] at this ⊢; omega
          · have := h.len; simp [hk] at this ⊢; omega
      · simp only [Function.comp_def, pure_def, eval_pure, PMF.pure_map]
        exact Lift.pure (.inr ⟨rfl, sy _⟩)
      · simp only [Function.comp_def, pure_def, eval_pure, PMF.pure_map, Option.elim, eval_bind,
          PMF.map_bind]
        exact Lift.bind_same _ fun z _ => Lift.pure (.inr ⟨rfl, sy _⟩)
    · rw [not_not] at e
      simp only [e, Function.update_self, eval_map, eval_bind, PMF.map_bind, PMF.map_comp]
      refine Lift.bind_same _ ?_
      rintro ⟨o, s₁⟩ h₁
      have hk : s₁.keys = s.keys := (newSeed_keys h₁).1
      have sy : S.Sync i k ({ b with keys := b.keys + 1 },
          { s₁ with keys := s₁.keys ++ [if o.isSome then k.2 else none] })
          (({ s₁ with keys := s'.keys ++ [none] }, o.isSome), b') := by
        refine ⟨?_, ?_, fun a => ?_, ?_, h.seen, h.cnt, h.clean⟩
        · simp [st, hk, ← e, List.set_eq_of_length_le]
        · simp [hk, ← e]
        · simp [hk, ← e]
        · have := h.len; simp [hk] at this ⊢; omega
      cases o <;> simp only [pure_def, eval_pure, PMF.pure_map, Option.elim, pure_bind'] <;>
        exact Lift.pure (.inr ⟨rfl, sy⟩)
  | corrupt j =>
    simp only [withBook, preset, joint, mine, servers]
    by_cases e : j = i ∧ live
    · refine Lift.of_forall fun a ha _ _ => .inl ?_
      rw [eval_map] at ha
      obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
      have := h.live e.2; have := h.len
      simp only [note]; rw [if_pos (by dsimp only at *; omega)]; simp [e.1]
    · rw [onKey_join S s s' (h.other e), onKey_eq S s']
      simp only [eval_map, PMF.map_comp]
      refine Lift.of_map _ _ _ fun c _ => .inr ⟨rfl, ?_⟩
      simp only [Function.comp_def, note]
      split_ifs <;> exact ⟨h.st, h.key, h.live, h.len, h.seen, h.cnt, h.clean⟩
  | upkeep j =>
    simp only [withBook, preset, joint, mine, fwd, servers]
    split_ifs with e
    · rw [e.1, onKey_join S s _ (h.chal e.2)]
      simp only [eval_map, PMF.map_comp]
      exact Lift.of_map _ _ _ fun c _ => .inr ⟨rfl, h⟩
    · rw [onKey_join S s s' (h.other e), onKey_eq S s']
      simp only [eval_map, PMF.map_comp]
      exact Lift.of_map _ _ _ fun c _ => .inr ⟨rfl, h⟩
  | check j t x y =>
    simp only [withBook, preset, joint, mine, fwd, servers]
    split_ifs with e
    · rw [e.1, onKey_join S s _ (h.chal e.2)]
      simp only [eval_map, PMF.map_comp]
      exact Lift.of_map _ _ _ fun c _ =>
        .inr ⟨rfl, h.st, h.key, h.live, h.len, h.seen, h.cnt, h.clean⟩
    · rw [onKey_join S s s' (h.other e), onKey_eq S s']
      simp only [eval_map, PMF.map_comp]
      exact Lift.of_map _ _ _ fun c _ =>
        .inr ⟨rfl, h.st, h.key, h.live, h.len, h.seen, h.cnt, h.clean⟩
  | eval j t r =>
    simp only [withBook, preset, joint, mine, fwd, servers]
    split_ifs with e
    · rw [e.1, onKey_join S s _ (h.chal e.2)]
      simp only [eval_map, PMF.map_comp]
      refine Lift.of_map _ _ _ fun c _ => .inr ⟨rfl, ?_⟩
      simp only [Function.comp_def, note]
      split_ifs
      · have hs := h.seen t (S.reqId r)
        dsimp only at hs
        refine ⟨h.st, h.key, h.live, ?_, fun t' d => ?_, fun t' => ?_, ?_⟩
        · unfold Book.answer; split_ifs <;> exact h.len
        · simp only [answer_seen, Prod.mk.injEq, true_and]; exact or_congr_right (h.seen t' d)
        · have := h.cnt t'
          simp only [Book.answer, hs]; split_ifs <;> simp_all
        · unfold Book.answer; split_ifs <;> exact h.clean
      · exact h
    · by_cases c : j = i
      · have hn := h.key
        rw [if_neg (by simpa [c] using e)] at hn
        have hn' := h.other e
        rw [c, onKey_join S s {} (j := 0) hn, onKey_join S s' {} (j := 0) (by rw [← c, ← hn', c]; exact hn)]
        simp only [onKey, eval_map]
        simp [PMF.pure_map, note]
        exact Lift.pure (.inr ⟨rfl, h⟩)
      · rw [onKey_join S s s' (h.other e), onKey_eq S s']
        simp only [eval_map, PMF.map_comp]
        refine Lift.of_map _ _ _ fun a _ => .inr ⟨rfl, ?_⟩
        simp only [Function.comp_def, note]
        split_ifs
        · refine ⟨h.st, h.key, h.live, ?_, fun t' d => ?_, fun t' => ?_, h.clean⟩
          · unfold Book.answer; split_ifs <;> exact h.len
          · simp only [answer_seen, Prod.mk.injEq, Ne.symm c, false_and, false_or]; exact h.seen t' d
          · have := h.cnt t'
            have c' : i ≠ j := Ne.symm c
            simp only [Book.answer]; split_ifs <;> simp_all
        · exact h
  | _ => simp [wOther, Srv.wValue, Srv.wSession, Srv.wFinish] at hq

theorem note_corrupt {i} {b : Book} (h : i ∈ b.corrupt) (q r) : i ∈ (S.note b q r).corrupt := by
  cases q <;> simp only [note] <;> (try split_ifs) <;> first | exact h | skip
  · exact List.mem_cons_of_mem _ h
  · unfold Book.answer; split_ifs <;> exact h

variable {H : ∀ q, R q} (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t₀ : τ)

theorem run_sync {A : M.Adv Srv (Srv.Ans Leak) α} (hA : Calls A wOther 0) (i k) :
    Lift (fun o o' => i ∈ o.2.1.corrupt ∨ (o.1 = o'.1 ∧ S.Sync i k o.2 o'.2)) 0
      ((M.at H e t₀).run (serve (S.withBook (S.preset (Function.update (fun _ => none) i (some k)))) A
        ({}, {})))
      ((M.at H e t₀).run (serve (S.joint i k) A (({}, false), { keys := 1 }))) := by
  rw [S.serve_only (M := M.at H e t₀) _ hA, S.serve_only (M := M.at H e t₀) (S.joint i k) hA]
  refine (serve_until_bad e t₀ (S.Sync i k) (i ∈ ·.1.corrupt) (fun _ => False) ?_ (by simp) ?_ A
    ⟨rfl, rfl, by simp, rfl, by simp, by simp, rfl, rfl⟩).mono (by tauto) le_rfl
  · intro q s hs o ho
    unfold only withBook at ho
    split_ifs at ho <;> rw [eval_map] at ho <;>
      obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exacts [note_corrupt hs _ _, hs]
  · intro q s s' h _ _
    unfold only
    split_ifs with hq
    · exact (step_sync q hq h).mono (by tauto) le_rfl
    · rw [eval_map, eval_map]
      exact Lift.of_map _ _ _ fun _ _ => .inr (.inr ⟨rfl, h⟩)

theorem judge_sync {i k} {f : Forgery} {x y} (hf : f.1 = i)
    (h : i ∈ x.1.corrupt ∨ S.Sync i k x y) :
    (S.omuJudge f x.1 x.2).eval H true ≤ (S.omuJudge (0, f.2) y.2 k.alone).eval H true := by
  unfold omuJudge
  by_cases w : S.OneMore x.1 f
  swap; · simp [w]
  have h := h.resolve_left (hf ▸ w.1)
  rw [if_pos w, if_pos ⟨by simp [h.clean.1], by rw [w.2.1, hf, h.cnt], w.2.2.1,
    by simp [h.clean.2]⟩, hf]
  by_cases l : y.1.2 = true
  · rw [h.chal l]
  · rw [h.key, if_neg l, passes_none]
    · exact zero_le
    · intro c; have := w.2.1; simp [c] at this

theorem servers_key : S.servers (.key none) {} = (fun k => (k.pub, k.alone)) <$> S.make := by
  simp only [servers, newSeed, make, map_bind, bind_map_left]; rfl

theorem omu_at (A : M.Adv Srv (Srv.Ans Leak) Forgery) :
    (M.at H e t₀).run (Prod.fst <$> serve (M := M) S.servers (S.omu A) {}) true =
      Ex ((M.at H e t₀).run (serve (M := M) S.servers (wrap S.noted A {}) {}))
        fun o => (S.omuJudge o.1.1 o.1.2 o.2).eval H true := by
  rw [real_omu, at_run_bind_hon, ← pr_true_eq, pr_bind_ex]
  simp only [pr_true_eq]

theorem one_guess (u) [NeZero u] (A : M.Adv Srv (Srv.Ans Leak) Forgery) :
    serve (M := M) S.servers (wrap S.noted (one (S.guess u A)) {}) {} =
      hon S.make >>= fun k => coin (PMF.uniformOfFintype (Fin u)) >>= fun i =>
        (fun o => (((0, o.1.2), o.2.2), k.alone)) <$>
          serve (S.joint i k) A (({}, false), { keys := 1 }) := by
  simp only [one, wrap_bind, wrap_call, noted, serve_bind, serve_map, serve_call, servers_key,
    hon_map, bind_map_left, guess, wrap_coin, serve_coin, wrap_map, map_bind]
  congr 1; funext k; congr 1; funext i
  have := S.around_wrap (M := M) i k A ({}, false) { keys := 1 }
  unfold around at this
  simp only [note]
  rw [this]
  simp only [Functor.map_map]

private theorem ex_sum {γ ι : Type} (μ : PMF γ) (s : Finset ι) (f : ι → γ → ℝ≥0∞) :
    (Ex μ fun c => ∑ i ∈ s, f i c) = ∑ i ∈ s, Ex μ (f i) := by
  simp only [Ex, Finset.mul_sum]
  exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable

private theorem ex_fin (u) [NeZero u] (f : Fin u → ℝ≥0∞) :
    Ex (PMF.uniformOfFintype (Fin u)) f * u = ∑ i, f i := by
  have : (u : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne u)
  simp only [Ex, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fin, ← Finset.mul_sum]
  rw [mul_right_comm, ENNReal.inv_mul_cancel this (by simp), one_mul]

/-- **Many keys from one**, with fresh seeds. -/
theorem omu_guess {ok} (hM : M.Pointwise ok) (hS : S.Fresh) {u} [NeZero u]
    {A : M.Adv Srv (Srv.Ans Leak) Forgery} (hu : Calls A Srv.wKey u) (hA : Calls A wOther 0) :
    S.omuAdv A ≤ u * S.omuAdv (one (S.guess u A)) := by
  classical
  rw [← add_zero (_ * _)]
  refine hM.true_le fun H _ τ e t => ?_
  rw [add_zero, omu_at, omu_at]
  let P := (M.at H e t).run (serve (M := M) S.servers (wrap S.noted A {}) {})
  let J := fun o : (Forgery × Book) × S.Servers => (S.omuJudge o.1.1 o.1.2 o.2).eval H true
  have h1 : Ex P J ≤ ∑ i : Fin u, Ex P fun o => if o.1.1.1 = i then J o else 0 := by
    rw [← ex_sum]
    refine ex_mono _ fun o ho => ?_
    have hl := serve_measure e t (h := S.servers) (w := Srv.wKey) (·.keys.length)
      (fun q s o ho => (early_length (ks := fun _ => none) (by rwa [early_none])).le)
      (Calls.wrap (k := S.noted) (fun q b => (Calls.call _ q).map _) hu {}) {} o (by rwa [at_serve])
    by_cases c : o.1.1.1 < u
    · exact le_trans (by simp) (Finset.single_le_sum (f := fun i : Fin u =>
        if o.1.1.1 = i then J o else 0) (fun _ _ => zero_le) (Finset.mem_univ ⟨_, c⟩))
    · refine le_trans (le_of_eq ?_) zero_le
      simp only [J, omuJudge]
      split_ifs with w
      · rw [List.getElem?_eq_none (by simp at hl; omega)]
        exact S.passes_none _ fun c => by have := w.2.1; simp [c] at this
      · simp
  refine h1.trans ?_
  rw [one_guess, at_run_hon_bind, ex_bind, mul_comm, ← ex_mul_const]
  simp only [run_coin_bind (M := M.at H e t), ex_bind, ex_fin]
  rw [ex_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have := serve_early_one (H := H) e t hS (ks := fun _ => none) (i := i) rfl (wrap S.noted A {}) {}
  simp only [at_serve, early_none] at this
  simp only [P]
  rw [this, ex_bind]
  refine ex_mono _ fun k _ => ?_
  rw [serve_withBook, run_map' (M := M.at H e t), run_map' (M := M.at H e t), ex_map, ex_map]
  have l := run_sync (S := S) (H := H) e t hA i k
  simp only [at_serve] at l
  refine (l _ _ (fun o => ?_) fun o o' h => ?_).trans_eq (add_zero _)
  · split_ifs; exacts [PMF.coe_le_one .., zero_le]
  · split_ifs with c
    · rcases h with h | ⟨h, h'⟩
      · refine le_trans (le_of_eq ?_) zero_le
        simp only [J, omuJudge]; rw [if_neg fun w => w.1 (c ▸ h)]; simp
      · rw [← h]; exact judge_sync c (.inr h')
    · exact zero_le

/-- **Many keys from one.** -/
theorem omu_le_one {ok} (hM : M.Pointwise ok) {ε} (hK : S.KdfCore M ε) {qH u} [NeZero u]
    {A : M.Adv Srv (Srv.Ans Leak) Forgery} (hH : Hashes A qH) (hu : Calls A Srv.wKey u)
    (hA : Calls A wOther 0) :
    S.omuAdv A ≤ ε qH u + u * S.fresh.omuAdv (one (S.fresh.guess u A)) := by
  have h := (hK (S.omu A) qH u (S.omu_hashes hH) (S.omu_calls (fun _ _ _ _ => rfl) hu) (· = true)).1
  rw [pr_true_eq, pr_true_eq, add_comm] at h
  exact h.trans (add_le_add le_rfl (omu_guess hM S.fresh_fresh hu hA))

/-! ### The queries of `guess` -/

def One.wEval : One → ℕ | .eval .. => 1 | _ => 0
def One.wCheck : One → ℕ | .check .. => 1 | _ => 0
theorem guess_calls {u} [NeZero u] {A : M.Adv Srv (Srv.Ans Leak) Forgery} {w : One → ℕ}
    {v : Srv → ℕ} {n} (h : Calls A v n) (he : ∀ j t r, w (.eval t r) ≤ v (.eval j t r))
    (hc : ∀ j t x y, w (.check t x y) ≤ v (.check j t x y)) (hu : ∀ j, w .upkeep ≤ v (.upkeep j))
    (k) : Calls (S.guess u A k) w n := by
  refine ((Calls.coin _ w 0).bind fun i => (Calls.wrap (fun q s => ?_) h _).map _).mono (by simp)
  cases q <;> simp only [others] <;> (try split_ifs) <;> first
    | exact ((Calls.alone _ _).map _).mono zero_le
    | exact ((Calls.call _ _).map _).mono (by apply_assumption)

theorem guess_eval {u} [NeZero u] {A : M.Adv Srv (Srv.Ans Leak) Forgery} {n}
    (h : Calls A Srv.wEval n) (k) : Calls (S.guess u A k) One.wEval n :=
  guess_calls h (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) (fun _ => le_rfl) k
theorem guess_check {u} [NeZero u] {A : M.Adv Srv (Srv.Ans Leak) Forgery} {n}
    (h : Calls A Srv.wCheck n) (k) : Calls (S.guess u A k) One.wCheck n :=
  guess_calls h (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) (fun _ => le_rfl) k
/-- The hash queries of a call of the servers. -/
def wAll (cKey cLoad cBlind cEval cFin cVal : ℕ) (q : Srv) : ℕ :=
  (cKey + 1) * q.wKey + cKey * q.wUpkeep + cEval * q.wEval + cVal * q.wValue + cVal * q.wCheck +
    (cLoad + cBlind + cEval + cFin) * q.wSession + cFin * q.wFinish

section
variable {X : S.ClientSim} {cKey cLoad cBlind cEval cFin cVal : ℕ}
  (hC : S.Costs X cKey cLoad cBlind cEval cFin cVal)
include hC

theorem cost_newSeed (src s) : (S.newSeed src s).QBound 1 := by
  rcases src with _ | ⟨j, l⟩ <;> simp only [newSeed]
  · exact (Cost.coin _ _).map _
  · split_ifs
    · exact .pure ..
    · exact (Cost.coin _ 0).bind' (fun _ => (hC.derive _ _).bind (m := 0) fun _ => .pure ..) le_rfl

omit hC in
theorem onKey_cost {β} {s : S.Servers} {i} {d : β} {c n} (h : ∀ sk pk, (c sk pk).QBound n) :
    (S.onKey s i d c).QBound n := by
  unfold onKey; split
  · exact (h _ _).map _
  · exact .pure ..

theorem cost_request (sk pk t xs) : (S.request sk pk t xs).QBound (cLoad + cBlind) := by
  refine (hC.validate _ _).bind ?_
  rintro ⟨l, _ | ck⟩
  · exact .pure ..
  · exact (hC.blind ..).map _

theorem servers_cost (q s) :
    (S.servers q s).QBound (wAll cKey cLoad cBlind cEval cFin cVal q) := by
  cases q <;> simp only [servers, wAll, Srv.wKey, Srv.wUpkeep, Srv.wEval, Srv.wValue, Srv.wCheck,
    Srv.wSession, Srv.wFinish, mul_zero, mul_one, add_zero, zero_add]
  · refine (cost_newSeed hC _ _).bind' (m := cKey) ?_ (by omega)
    rintro ⟨_ | seed, s⟩
    · exact .pure ..
    · exact (hC.keyGen _).bind (m := 0) fun _ => .pure ..
  · exact onKey_cost fun _ _ => .pure ..
  · exact onKey_cost fun _ _ => (hC.upkeep _).map _
  · exact onKey_cost fun _ _ => (hC.blindEval ..).map _
  · exact onKey_cost fun _ _ => (hC.evaluate ..).map _
  · exact onKey_cost fun _ _ => (hC.verify ..).map _
  · refine onKey_cost fun _ _ => Cost.map ((cost_request hC ..).bind' (m := cEval + cFin) ?_
      (by omega)) _
    rintro ⟨l, _ | ⟨req, st⟩⟩
    · exact .pure ..
    · refine (hC.blindEval ..).bind ?_
      rintro ⟨l, _ | r⟩
      · exact .pure ..
      · exact (hC.finalize ..).bind (m := 0) fun _ => .pure ..
  · exact (onKey_cost fun _ _ => cost_request hC ..).bind' (m := 0) (fun _ => .pure ..) (by omega)
  · split
    · exact (hC.finalize ..).map _
    · exact .pure ..

theorem guess_hashes {u} [NeZero u] {A : M.Adv Srv (Srv.Ans Leak) Forgery} {qH qU qE qV}
    (hH : Hashes A qH) (hu : Calls A Srv.wKey u) (hU : Calls A Srv.wUpkeep qU)
    (hE : Calls A Srv.wEval qE) (hV : Calls A Srv.wCheck qV) (hA : Calls A wOther 0) (k) :
    Hashes (S.guess u A k) (qH + ((cKey + 1) * u + cKey * qU + cEval * qE + cVal * qV)) := by
  have hw : Calls A (wAll cKey cLoad cBlind cEval cFin cVal)
      ((cKey + 1) * u + cKey * qU + cEval * qE + cVal * qV) :=
    (((((hu.smul (cKey + 1)).add (hU.smul cKey)).add (hE.smul cEval)).add (hV.smul cVal)).add
      (hA.smul (cVal + (cLoad + cBlind + cEval + cFin)))).mono_weight fun q => by
        cases q <;> simp [wAll, wOther, Srv.wKey, Srv.wUpkeep, Srv.wEval, Srv.wValue, Srv.wCheck,
          Srv.wSession, Srv.wFinish]; omega
  refine ((Hashes.coin _ 0).bind fun i => (Hashes.wrap (fun q s => ?_) hH hw _).map _).mono
    (by simp)
  cases q <;> simp only [others] <;> (try split_ifs) <;> first
    | exact (Hashes.hon (servers_cost hC _ _)).map _
    | exact ((Hashes.call _).map _).mono zero_le
    | exact ((Hashes.hon (cost_newSeed hC _ _)).map _).mono (by simp [wAll, Srv.wKey]; omega)

omit hC in
theorem Costs.fresh (hC : S.Costs X cKey cLoad cBlind cEval cFin cVal) :
    S.fresh.Costs { X with } cKey cLoad cBlind cEval cFin cVal :=
  { hC with derive := fun _ _ => Cost.coin .. }
end

end Sylvanite.Final.Scheme
