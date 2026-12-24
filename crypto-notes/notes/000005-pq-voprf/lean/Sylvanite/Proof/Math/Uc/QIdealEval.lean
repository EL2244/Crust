import Sylvanite.Proof.Math.Uc.QIdealFinish
/-! The delivery of a request, in both worlds. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc.Wrap
open Model
open Sylvanite.Comp hiding pure
variable {Q O Leak : Type} {R : Q → Type} [Fintype O] [Nonempty O] {S : Scheme Q R Leak} {K : Kit S O}
  {M : Model Q R} {Q' : Type} {R' : Q' → Type} [DecidableEq Q'] [∀ q, Fintype (R' q)]
  [∀ q, Nonempty (R' q)] {X : Final.Simulator M (rom Q' R') Leak} {lim : ℕ∞} {α β γ : Type}
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {v : Bool} {T : Triple → O}

variable {ex ex' : ℕ → Bytes → ℕ} {hs : List Triple} {f₀ F : Fn} {b : Book}

theorem step_paid {q x} {L : Log Q' R'} (h : S.Paid b x.2) :
    ∀ o ∈ (exP K T (S.simStepO X b q x) L).support, S.Paid b o.1.2.2 := by
  simp only [Scheme.simStepO, exP_map, wrap_eq, exP_sim, PMF.map_comp, PMF.mem_support_map_iff]
  rintro _ ⟨o, ho, rfl⟩
  refine run_inv _ (fun s : Final.Fn × Log Q' R' => S.Paid b s.1) ?_ _ _ h o ho
  rintro (q | p) s h a ha <;> obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
  · simp only [wrapH, exP_map, PMF.mem_support_map_iff] at ho
    obtain ⟨c, -, rfl⟩ := ho; exact h
  · simp only [wrapH, Scheme.limitedO] at ho
    split_ifs at ho with _ lt <;> simp [PMF.pure_map] at ho <;> subst ho
    · exact h
    · intro i t
      have := h i t
      by_cases e : (p.1, p.2.1) = (i, t)
      · cases e; simp only [List.countP_cons, decide_true, if_true]; omega
      · simpa only [List.countP_cons, e, decide_false, Bool.false_eq_true, if_false, add_zero] using this
    · exact h

theorem cntU_add (us hs : List Triple) (i t) :
    cntU us hs i t + us.countP (fun p => (p.1, p.2.1) = (i, t) ∧ p ∈ hs) =
      us.countP fun p => (p.1, p.2.1) = (i, t) := by
  induction us with
  | nil => rfl
  | cons p u ih =>
    simp only [cntU, List.countP_cons] at ih ⊢
    by_cases a : (p.1, p.2.1) = (i, t) <;> by_cases c : p ∈ hs <;> simp [a, c] at ih ⊢ <;> omega

theorem Inv₀.not_doom {o : Outer S} {f f' : Final.Fn} (h : Inv₀ o b f) (e : f.used <:+ f'.used)
    (p : S.Paid b f') : ¬ Doom S (exS o.core) o.low.2 b f' := by
  rintro ⟨i, hi, t, d⟩
  have h1 := (h.spent i hi t).trans e.sublist.countP_le
  have h2 := p i t
  rw [← cntU_add _ o.low.2, mul_comm] at h2
  unfold exS at d
  omega

theorem Rel.answer {f} {g : Purse O} {u} (h : Rel S T ex hs f₀ b f g F u) (r : Triple) {F' : Fn}
    (hF : F' = { f₀ with tickets := F'.tickets })
    (ht : ∀ i t, F'.tickets i t + ex' i t + S.nOut * b.cnt i t =
      F.tickets i t + ex i t + S.nOut * (b.answer r).cnt i t) :
    Rel S T ex' hs f₀ (b.answer r) f { g with book := g.book.answer r } F' u := by
  have tk : ∀ i ∉ b.corrupt, ∀ t, F'.tickets i t + cntU f.used hs i t + ex' i t =
      S.nOut * (b.answer r).cnt i t := fun i hi t => by
    have := h.tick i hi t; have := ht i t; omega
  revert tk
  unfold Book.answer
  rw [h.seen]
  split_ifs <;> intro tk
  · exact { h with fn := hF, tick := tk }
  · exact { h with seen := rfl, cnt := by rw [h.cnt], fn := hF, tick := tk }

variable (M) in
/-- The core after a fresh response. -/
noncomputable def afterResp (c : Core S) (i : ℕ) (t req a : Bytes) :
    M.Adv Low (Low.Ans Leak) (Bytes × Core S) :=
  match c.find i t req with
  | some (j, e) => alone (hon (S.finalize e.st₀ a)) >>= fun y => y.1.2.elim (pure false) (tests e) >>= fun ok =>
      pure (a, { c.put j { e with reply := some a } with failed := c.failed || !ok })
  | none => pure (a, c)

theorem core_respond {c : Core S} (h : c.replayed = none) (i t req) : core (M := M) K (.respond i t req) c =
    low (.respond i t req) >>= afterResp M c i t req := by
  simp only [core, h]
  congr 1; funext a
  unfold afterResp
  rcases c.find i t req with _ | ⟨j, e⟩ <;> rfl

/-- The extra count once the response is entered. -/
def exNext (c : Core S) (i : ℕ) (t req : Bytes) (i' : ℕ) (t' : Bytes) : ℕ :=
  exS c i' t' + if (c.find i t req).isSome ∧ (i', t') = (i, t) then S.nOut else 0

theorem find_mem {c : Core S} {i t req e} (h : c.find i t req = some e) :
    e ∈ c.sessions ∧ e.2.i = i ∧ e.2.tag = t := by
  have := List.find?_some h
  simp only [decide_eq_true_eq, Prod.mk.injEq] at this
  exact ⟨List.mem_of_find?_eq_some h, this.1, this.2.1⟩

theorem mild_after {c : Core S} (h : ∀ e ∈ c.sessions, ∀ x ∈ e.2.xs, (e.2.i, e.2.tag, x) ∈ hs) (i t req a) :
    Mild hs (afterResp M c i t req a) := by
  unfold afterResp
  split
  · rename_i j e he
    refine (Mild.alone _).bind fun y => Mild.bind ?_ fun _ => .pure _
    rcases y.1.2 with _ | ys
    exacts [.pure _, Mild.tests (h _ (find_mem he).1) _]
  · exact .pure _

theorem leaves_after {c : Core S} (hn : (c.sessions.map Prod.fst).Nodup) {i t req}
    (hr : (c.find i t req).bind (·.2.reply) = none) (a) :
    (afterResp M c i t req a).Leaves fun o => exS o.2 = exNext c i t req := by
  unfold afterResp
  split
  · rename_i j e he
    refine .bind _ fun _ => .bind _ fun _ => .pure ?_
    obtain ⟨m, rfl, rfl⟩ := find_mem he
    have lk : c.sessions.lookup j = some e := by
      generalize c.sessions = l at hn m
      induction l with
      | nil => cases m
      | cons z l ih =>
        rw [List.map_cons, List.nodup_cons] at hn
        rcases List.mem_cons.1 m with rfl | m'
        · simp
        · have : j ≠ z.1 := fun x => hn.1 (List.mem_map.2 ⟨_, m', x⟩)
          obtain ⟨z₁, z₂⟩ := z
          rw [List.lookup_cons, show (j == z₁) = false by simpa using this]; exact ih hn.2 m'
    refine ((exS_put (w' := { e with reply := some a }) hn lk rfl rfl rfl).2 rfl
      (by simpa [he] using hr)).trans ?_
    funext i' t'; simp [exNext, he]
  · rename_i he
    exact .pure (by funext i' t'; simp [exNext, he])

theorem leaves_evS {c : M.Adv Low (Low.Ans Leak) β} {p} (h : c.Leaves p) (l) (s : PSt X) :
    ∀ o ∈ (evS K X T (wrap lowReal c l) s).support, p o.1.1 := by
  induction h generalizing l s with
  | pure a => simpa using a
  | query _ ih =>
    simp only [wrap_query, evS_bind, PMF.mem_support_bind_iff]
    rintro o ⟨a, -, ho⟩
    exact ih _ _ _ o ho
  | sample _ ih =>
    intro o ho
    obtain ⟨a, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    exact ih a _ _ o ho

theorem grant_eq {o : Outer S} {fn} (hi : Inv₀ o b fn) {i t req r} (hr : o.f.keys[i]?.join = some r)
    (hf : (o.core.find i t req).bind (·.2.reply) = none) (tk') :
    ∃ tk'', Fn.grant S.reqId { o.f with tickets := tk' } S.nOut i t req = { o.f with tickets := tk'' } ∧
        ∀ i' t', tk'' i' t' + exNext o.core i t req i' t' + S.nOut * b.cnt i' t' =
          tk' i' t' + exS o.core i' t' + S.nOut * (b.answer (i, t, S.reqId req)).cnt i' t' := by
  have st := hi.started i t req r hr
  unfold Fn.grant Book.answer exNext
  rcases c : o.core.find i t req with _ | w
  · have sn := hi.seen i t req c
    have st' : o.f.started S.reqId r t (S.reqId req) = false := by simpa [c] using st
    by_cases z : (i, t, S.reqId req) ∈ b.seen
    · exact ⟨tk', if_pos (Bool.or_eq_true_iff.2 (.inl (sn.2 z))), by simp [z]⟩
    · have : o.f.served S.reqId i t (S.reqId req) = false := by simpa [z] using sn
      refine ⟨_, if_neg (by
        change ¬ (o.f.served S.reqId i t _ || o.f.keys[i]?.join.any fun r => o.f.started S.reqId r t _) = true
        simp [this, hr, st']), fun i' t' => ?_⟩
      simp only [z, if_false]
      split_ifs <;> simp_all [Nat.mul_add]
      all_goals omega
  · have z := hi.unseen i t req w c (by simpa [c] using hf)
    refine ⟨tk', if_pos (Bool.or_eq_true_iff.2 (.inr (by
      change (o.f.keys[i]?.join.any fun r => o.f.started S.reqId r t _) = true
      rw [hr]; exact st.1 (by simp [c])))), fun i' t' => ?_⟩
    simp only [z, if_false]
    split_ifs <;> simp_all [Nat.mul_add]
    all_goals omega

theorem after_good {o : Outer S} {s : PSt X} (hi : Inv₀ o s.1.1 s.1.2.2) {i t req}
    (hf : (o.core.find i t req).bind (·.2.reply) = none) (l : List Leak) (a : Bytes) (s' : PSt X) {a' n F u}
    (d : DM S (exNext o.core i t req) o.low.2 s' ∨
      (a = a' ∧ RM S T (exNext o.core i t req) o.low.2 o.f s' n F u)) :
    Lift (Good T o s) 0
      ((evS K X T (wrap lowReal (afterResp M { o.core with replayed := none } i t req a) (a, o.low.2)) s').map
        fun y => (((l, some y.1.1.1), { o with
          f.answers := ((i, t, req), y.1.1.1) :: o.f.answers, core := y.1.1.2, low := y.1.2 }), y.2))
      ((exU K T ((afterResp M { o.core with replayed := none } i t req a').sim (lowH K X) n) F u).map
        fun x => (((l, some x.1.1.1.1), (x.1.1.1.2, x.1.1.2),
          { x.1.2 with answers := ((i, t, req), x.1.1.1.1) :: x.1.2.answers }), x.2)) := by
  have mi := mild_after (M := M) (c := { o.core with replayed := none }) hi.points i t req a
  have lv := leaves_evS (K := K) (T := T) (X := X)
    (leaves_after (M := M) (c := { o.core with replayed := none }) hi.nodup hf a) (a, o.low.2)
  rcases d with d | ⟨rfl, r₃⟩
  · refine Lift.map_left (Lift.of_forall fun y hy _ _ => .inr (.inr (.inl ?_)))
    have := mi.keeps (K := K) (X := X) (T := T) (a, o.low.2) (exNext o.core i t req) o.low.2
      s' d y hy
    change DM S (exS y.1.1.2) y.1.2.2 y.2
    rw [lv _ y hy, mi.low _ _ y hy]; exact this
  · refine Lift.map_iff ((mi.lift (a, o.low.2) r₃).mono_support ?_)
    rintro y hy ⟨⟨⟨_, n₄⟩, F₄⟩, u₄⟩ - ⟨lo, d | ⟨rfl, r₄⟩⟩
    · refine .inr (.inr (.inl ?_))
      change DM S (exS y.1.1.2) y.1.2.2 y.2
      rw [lv _ y hy, lo]; exact d
    · refine .inr (.inr (.inr ⟨rfl, rfl, ?_⟩))
      obtain ⟨tk₄, rfl⟩ := r₄.fn
      change RM S T (exS y.1.1.2) y.1.2.2 _ y.2 _ _ _
      rw [lv _ y hy, lo]; exact r₄.set rfl rfl

theorem alike_eval (i t req) : Answered K X lim v T (.eval i t req) := by
  intro o s n F u hb hi h
  obtain ⟨tk, rfl⟩ := h.fn
  simp only [outer, functionality]
  split_ifs with e
  · exact .pure (.inr (.inr (.inr ⟨rfl, rfl, h⟩)))
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 e
  obtain ⟨k, hk⟩ : ∃ k, o.core.keys[i]?.join = some k := by
    rw [← hi.keys, List.getElem?_map] at hr
    rcases c : o.core.keys[i]? with _ | _ | k <;> simp [c] at hr ⊢
  rw [evS_bind, evW_bind, evS_run, evW_core rfl, PMF.bind_map, PMF.bind_map]
  rcases hf : (o.core.find i t req).bind (·.2.reply) with _ | a
  · simp only [core, hf, wrap_map, sim_map, evS_map, exU_map, PMF.bind_map, Function.comp_def]
    erw [wrap_low, sim_low, evS_map, evS_srv]
    simp only [Scheme.idealCallO, lowIdeal, exP_bind, PMF.bind_map, PMF.map_bind, PMF.bind_bind, Function.comp_def]
    refine zero_add (0 : ℝ≥0∞) ▸ (RM.step h (.inr (.accept i t req))).bind ?_
    rintro ⟨⟨⟨l, ok⟩, x⟩, L⟩ ha ⟨⟨⟨_, n'⟩, F'⟩, u'⟩ - (d | ⟨rfl, r'⟩)
    · exact (hi.not_doom (step_used _ ha) (step_paid hi.paid _ ha) d).elim
    have r' := r' False
    obtain ⟨tk', rfl⟩ := r'.fn
    cases ok
    · simp only [Bool.not_false, if_true, exP_pure, PMF.pure_bind, Option.isSome_none, evS_pure', evW_pure']
      exact .pure (.inr (.inr (.inr ⟨rfl, rfl, r'⟩)))
    simp only [Bool.not_true, Bool.false_eq_true, if_false, exP_map, PMF.bind_map, Function.comp_def,
      Option.isSome_some, evS_map, Option.getD_some, Scheme.note, if_true, evW_bind]
    erw [evW_core rfl]
    rw [core_respond rfl]
    simp only [sim_bind, exU_bind, PMF.map_bind, PMF.bind_bind, evW_pure', PMF.bind_map,
      Function.comp_def]
    erw [sim_low]
    obtain ⟨tk'', g, gt⟩ := grant_eq hi hr hf tk'
    rw [g]
    have r₂ : RM S T (exNext o.core i t req) o.low.2 o.f ((s.1.1.answer (i, t, S.reqId req), x), L, False)
        (n'.book X (n'.2.book.answer (i, t, S.reqId req))) { o.f with tickets := tk'' } u' :=
      ⟨r'.1, r'.2.answer _ rfl gt⟩
    refine zero_add (0 : ℝ≥0∞) ▸ (RM.step r₂ (.inr (.respond i t req))).bind ?_
    rintro ⟨⟨a, x'⟩, L'⟩ - ⟨⟨⟨_, n''⟩, F''⟩, u''⟩ - d
    erw [evS_run, core_respond rfl, wrap_bind, evS_bind, wrap_low]
    simp only [lowReal, evS_pure', PMF.pure_bind, PMF.map_comp]
    exact after_good hi hf l a _ (d.imp_right fun d => ⟨d.1, d.2 _⟩)
  · simp only [core, hf, hk, wrap_map, sim_map, evS_map, exU_map, PMF.bind_map, Function.comp_def]
    refine zero_add (0 : ℝ≥0∞) ▸ ((Mild.alone _).lift o.low h).bind ?_
    rintro ⟨⟨⟨l, a'⟩, _⟩, s'⟩ - ⟨⟨⟨_, n'⟩, F'⟩, u'⟩ - ⟨rfl, d⟩
    cases a' with
    | none =>
      rcases d with d | ⟨rfl, r'⟩
      · exact Lift.of_forall fun y hy _ _ => .inr (.inr (.inl (by cases (PMF.mem_support_pure_iff _ _).1 hy; exact d)))
      · exact .pure (.inr (.inr (.inr ⟨rfl, rfl, r'⟩)))
    | some a' =>
      rcases d with d | ⟨rfl, r'⟩
      · exact Lift.of_forall fun y hy _ _ => .inr (.inr (.inl (by cases (PMF.mem_support_pure_iff _ _).1 hy; exact d)))
      obtain ⟨tk', rfl⟩ := r'.fn
      have g : Fn.grant S.reqId { o.f with tickets := tk' } S.nOut i t req = { o.f with tickets := tk' } :=
        if_pos (Bool.or_eq_true_iff.2 (.inr (by
          change (o.f.keys[i]?.join.any fun r => o.f.started S.reqId r t _) = true
          rw [hr]; exact (hi.started i t req r hr).1 (by
            cases c : o.core.find i t req <;> simp [c] at hf ⊢))))
      simp only [g]
      exact .pure (.inr (.inr (.inr ⟨rfl, rfl, r'.set rfl rfl⟩)))

end Sylvanite.Final.Uc.Wrap
