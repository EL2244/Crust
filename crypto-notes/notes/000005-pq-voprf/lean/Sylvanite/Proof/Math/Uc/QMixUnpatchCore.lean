import Sylvanite.Proof.Math.Uc.QMixUnpatchIop
/-! A programmed input is asked outside only after a collision or a hit; the books of the wrapper. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc.Unp
open Quantum Nizk Function
open Sylvanite.Comp hiding pure
variable {Q Q' G σ α β : Type} {R : Q → Type} {R' : Q' → Type} {RG : G → Type}

theorem ends_and {c : Comp Q R α} {P P'} (h : c.Ends P) (h' : c.Ends P') : c.Ends fun a => P a ∧ P' a := by
  induction h with
  | pure a ha => cases h' with | pure _ hb => exact .pure _ ⟨ha, hb⟩
  | query q k _ ih => cases h' with | query _ _ hb => exact .query _ _ fun r => ih r (hb r)
  | sample p k _ ih => cases h' with | sample _ _ hb => exact .sample _ _ fun r => ih r (hb r)

theorem ends_map {c : Comp Q R α} {P} {P' : β → Prop} {f : α → β} (h : c.Ends P)
    (e : ∀ a, P a → P' (f a)) : (f <$> c).Ends P' := h.bind fun a ha => .pure _ (e a ha)

theorem ends_sim {c : Comp Q R α} {P} (h : c.Ends P) (k : ∀ q, σ → Comp Q' R' (R q × σ)) (s) :
    (c.sim k s).Ends (P ·.1) := by
  induction h generalizing s with
  | pure a ha => exact .pure _ ha
  | query q f _ ih => exact Ends.bind' _ fun o => ih _ _
  | sample p f _ ih => exact .sample _ _ fun b => ih b s

theorem ends_subst {c : Comp Q R α} {P} (h : c.Ends P) (g : ∀ q, Comp Q' R' (R q)) :
    (c.subst g).Ends P := by
  induction h with
  | pure a ha => exact .pure _ ha
  | query q f _ ih => exact Ends.bind' _ ih
  | sample p f _ ih => exact .sample _ _ ih

theorem ends_support {c : Comp Q R α} {P} (h : c.Ends P) (k : ∀ q, σ → PMF (R q × σ)) (s) :
    ∀ o ∈ (c.run k s).support, P o.1 := by
  induction h generalizing s with
  | pure a ha => simpa using ha
  | query q f _ ih =>
    simp only [run_query, PMF.mem_support_bind_iff]; rintro o ⟨a, -, ho⟩; exact ih _ _ o ho
  | sample p f _ ih =>
    simp only [run_sample, PMF.mem_support_bind_iff]; rintro o ⟨a, -, ho⟩; exact ih _ _ o ho

variable {St Msg Leaf X D : Type}

/-- Two hash calls collide, or one returns a value in `V`. -/
def Bad (V : List D) (l : List (Ent St Msg Leaf D)) : Prop :=
  (∃ q q' d, q ≠ q' ∧ .inl (q, d) ∈ l ∧ .inl (q', d) ∈ l) ∨ ∃ q d, .inl (q, d) ∈ l ∧ d ∈ V

theorem Bad.mono {V} {l l' : List (Ent St Msg Leaf D)} (h : Bad V l) (s : l ⊆ l') : Bad V l' :=
  h.imp (fun ⟨q, q', d, n, a, b⟩ => ⟨q, q', d, n, s a, s b⟩) fun ⟨q, d, a, b⟩ => ⟨q, d, s a, b⟩

theorem bad_of_meet {ok : St → Prop} {V} {l : List (Ent St Msg Leaf D)} {e : Σ q : (Nizk.Q St Msg Leaf D), (Ans St Msg Leaf D X) q} {r : Ans St Msg Leaf D X e.1} {x}
    (hf : From (¬ ok ·) V l e) (hx : vw e.1 r = some x) (hn : Needs ok l x) : Bad V l := by
  obtain ⟨(_ | _ | ⟨_ | _, a, m⟩ | _ | _) | (⟨_ | _ | _, h⟩ | _), r'⟩ := e <;> try exact hf.elim
  · cases hx
    obtain ⟨st, h₀, rt, n, i, j⟩ := hf
    obtain ⟨st', h₀', rt', y, i', j'⟩ := hn
    by_cases e : h₀ = h₀'
    · subst e
      exact .inl ⟨_, _, _, fun e => n (by cases e; exact y), i, i'⟩
    · exact .inl ⟨_, _, _, fun e' => e (by cases e'; rfl), j, j'⟩
  · cases hx
    obtain ⟨a, m, j⟩ := hn
    exact .inr ⟨_, _, j, hf⟩

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q}
  (v v₀ : ∀ q, R q → Option (Ent St Msg Leaf D)) (emb : (Σ q : (Nizk.Q St Msg Leaf D), (Ans St Msg Leaf D X) q) → Σ q, R q)
  (ok : St → Prop) (V : List D)

abbrev seen (L : Log Q R) := L.filterMap fun e => v e.1 e.2

/-- All entries are those of statements outside `ok`. -/
def Born (l : List (Ent St Msg Leaf D)) (E : Log Q R) : Prop :=
  ∀ e ∈ E, ∃ e', e = emb e' ∧ From (¬ ok ·) V l e'

def Inv (I : σ → Prop) (t : (Log Q R × σ) × Log Q R × Prop) : Prop :=
  I t.1.2 ∧ Born emb ok V (seen v₀ t.2.1) t.1.1 ∧ (t.2.2 → Bad V (seen v t.2.1))

def postOp (post : ∀ g, RG g → Prop) : ∀ x : Op R M ⊕ G, SumR OpR RG x → Prop
  | .inl _, _ => True
  | .inr g, r => post g r

variable {v v₀ emb ok V}
theorem Born.mono {l l'} {E : Log Q R} (h : Born emb ok V l E) (s : l ⊆ l') : Born emb ok V l' E :=
  fun e he => let ⟨e', a, b⟩ := h e he; ⟨e', a, b.mono s⟩

theorem inv_step {I : σ → Prop} {b : G → Bool} {h : ∀ g, σ → Comp Q R ((RG g × σ) × Log Q R)}
    {pre : G → Prop} {post : ∀ g, RG g → Prop}
    (hv : ∀ q r e, v₀ q r = some e → v q r = some e)
    (hemb : ∀ e r, ∃ r' : Ans St Msg Leaf D X e.1, v (emb e).1 r = vw e.1 r')
    (hout : ∀ g s, b g → I s → pre g → Tame v ok (h g s))
    (hin : ∀ g s P l, ¬ b g → I s → pre g → Born emb ok V l P →
      Tr v₀ (onPatch P (h g s)) [] fun o l => Born emb ok V l o.2)
    (hst : ∀ g s, I s → pre g → (h g s).Ends fun o => post g o.1.1 ∧ I o.1.2 ∧ (b g → o.2 = []))
    (x : Op R M ⊕ G) (t) (ht : Inv v v₀ emb ok V I t) (hx : x.elim (fun _ => True) pre) :
    (watched b h x t).Ends fun o =>
      postOp post x o.1 ∧ Inv v v₀ emb ok V I o.2 := by
  obtain ⟨⟨P, s⟩, l, F⟩ := t
  obtain ⟨h1, h2, h3⟩ := ht
  have sub : ∀ (w : ∀ q, R q → Option (Ent St Msg Leaf D)) (n : Log Q R),
      seen w l ⊆ seen w (n ++ l) ∧ seen w n ⊆ seen w (n ++ l) := fun w n => by simp [seen]
  have s01 : ∀ L : Log Q R, seen v₀ L ⊆ seen v L := fun L x hx => by
    obtain ⟨e, he, h⟩ := List.mem_filterMap.1 hx
    exact List.mem_filterMap.2 ⟨e, he, hv _ _ _ h⟩
  rcases x with (J | q) | g
  · exact ends_map (ends_map (Ends.triv _) (P' := fun o => o.2 = (P, s)) fun _ _ => rfl)
      fun ⟨_, _⟩ e => by cases e; exact ⟨trivial, h1, h2, h3⟩
  · exact ends_map (ends_map (Ends.triv _) (P' := fun o => o.2 = (P, s)) fun _ _ => rfl)
      fun ⟨_, _⟩ e => by cases e; exact ⟨trivial, h1, h2, h3⟩
  cases hb : b g
  · simp only [watched, hb, Bool.false_eq_true, if_false, false_and, or_false]
    refine ends_map (ends_subst (ends_and (ends_sim (ends_subst (hst g s h1 hx) _) note [])
      (Tr.ends (L := []) (hin g s P _ (by simp [hb]) h1 hx h2))) _) ?_
    rintro o ⟨⟨a, b, -⟩, c⟩
    refine ⟨a, b, fun e he => ?_, fun f => (h3 f).mono (sub ..).1⟩
    rcases List.mem_append.1 he with he | he
    exacts [c.mono (sub ..).2 e he, h2.mono (sub ..).1 e he]
  · simp only [watched, hb, if_true, true_and]
    refine ends_map (ends_subst (ends_and (ends_sim (hst g s h1 hx) note [])
      (Tr.ends (L := []) (hout g s hb h1 hx [] (by simp [Chained])))) _) ?_
    rintro o ⟨⟨a, b, e⟩, c, -⟩
    refine ⟨a, b, by rw [e hb]; exact h2.mono (sub ..).1, ?_⟩
    rintro (f | ⟨⟨q, r⟩, he, hp⟩)
    · exact (h3 f).mono (sub ..).1
    obtain ⟨y, hy, rfl⟩ := Log.get_ne_none.1 hp
    obtain ⟨e', rfl, fr⟩ := h2 y hy
    obtain ⟨r', er⟩ := hemb e' r
    obtain ⟨x, ex⟩ : ∃ x, vw e'.1 r' = some x := by rcases e' with ⟨_ | _, _⟩ <;> exact ⟨_, rfl⟩
    exact bad_of_meet (fr.mono (List.Subset.trans (s01 _) (sub ..).1)) ex
      ((c x (List.mem_filterMap.2 ⟨_, he, er.trans ex⟩)).mono (sub ..).2)

theorem flag_le {b : G → Bool} {h : ∀ g, σ → Comp Q R ((RG g × σ) × Log Q R)}
    {c : Comp (Op R M ⊕ G) (SumR OpR RG) α} {s} {B : Log Q R → Prop}
    (e : (c.sim (watched b h) (s, [], False)).Ends fun o => o.2.2.2 → B o.2.2.1) :
    Pr ((qrom R M).run (c.sim (watched b h) (s, [], False))) (fun o => o.2.2.2) ≤
      Pr ((qrom R M).run ((c.sim (patched b h) s).sim record [])) fun o => B o.2 := by
  erw [← watched_record (h := h) b c s [] False]
  erw [Model.run_map']
  rw [Privacy.Pr_map]
  refine Privacy.Pr_mono _ fun o ho => ?_
  obtain ⟨s, -, ho⟩ := (PMF.mem_support_bind_iff ..).1 ho
  obtain ⟨o', ho', rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
  exact ends_support e _ _ _ ho'

theorem Tame.ite {c d : Comp Q R α} {p : Prop} [Decidable p] (h : Tame v ok c) (h' : Tame v ok d) :
    Tame v ok (if p then c else d) := by split_ifs <;> assumption

/-- The search bound. -/
theorem bad_le [Fintype D] [Nonempty D] {κ : ℝ≥0∞}
    (same : ∀ q r r' x x' d d', v q r = some (.inl (x, d)) → v q r' = some (.inl (x', d')) → x = x')
    (hκ : ∀ q d, Pr (unif R q) (fun r => ∃ x, v q r = some (.inl (x, d))) ≤ κ)
    {c : Prog R M Q R α} {T : ℕ} (hT : c.Cost (weight 1 fun _ => 1) T) :
    Pr ((qrom R M).run (c.sim record [])) (fun o => Bad V (seen v o.2)) ≤
      8 * (T : ℝ≥0∞) ^ 2 * ((T + V.length : ℕ) * κ) := by
  classical
  let f : ∀ q, R q → Option D := fun q r => (v q r).bind fun e => e.getLeft?.map Prod.snd
  have hf : ∀ q r d, f q r = some d ↔ ∃ x, v q r = some (.inl (x, d)) := fun q r d => by
    rcases e : v q r with _ | ⟨x, d'⟩ | _ <;> simp [f, e]
  have hκ' : ∀ q d, Pr (unif R q) (f q · = some d) ≤ κ := fun q d => by simpa only [hf] using hκ q d
  let bad : ∀ q, R q → Prop := fun q r => ∃ d ∈ V, f q r = some d
  refine (congrArg (Pr · _) (qrom_run _)).trans_le ?_
  refine search_record (Good := fun p => ¬ (Coll f p ∨ Hit bad p)) (rel := fun _ => True)
    (fun _ h => (h trivial).elim) (t := 0) (fun q _ => ?_) (by simpa using hT) (by simp)
    (by simp [Coll, Hit]) ?_
  · refine cap_of_mono (fun p u hc => Or.imp (Coll.mono hc) fun ⟨q, r, a, b⟩ =>
      ⟨q, r, update_some hc a, b⟩) fun p hs _ hb => ?_
    rw [not_or] at hb
    refine (Privacy.Pr_mono _ (F := fun u => (∃ q' r d, p q' = some r ∧ f q' r = some d ∧ f q u = some d) ∨
      ∃ d ∈ V.toFinset, f q u = some d) fun u _ hu => hu.imp (Coll.new hb.1) ?_).trans
      ((Privacy.Pr_or ..).trans ?_)
    · rw [Nat.cast_add, add_mul]
      exact add_le_add (pr_repeat (fun _ _ _ => trivial) (hκ' q) (by simpa using hs))
        ((pr_exists_finset _ _ _ fun d _ => hκ' q d).trans (by gcongr; exact V.toFinset_card_le))
    · rintro ⟨q', r, a, b⟩
      by_cases e : q' = q
      · subst e; simp only [update_self, Option.some.injEq] at a; simpa [a] using b
      · exact absurd ⟨q', r, update_of_ne e (some u) p ▸ a, b⟩ hb.2
  · rintro o (⟨x, x', d, n, a, b⟩ | ⟨x, d, a, b⟩) p hp <;> rw [not_not]
    · obtain ⟨e, he, h⟩ := List.mem_filterMap.1 a
      obtain ⟨e', he', h'⟩ := List.mem_filterMap.1 b
      refine .inl ⟨_, _, _, _, d, fun q => n ?_, hp e he, hp e' he', (hf ..).2 ⟨_, h⟩, (hf ..).2 ⟨_, h'⟩⟩
      obtain ⟨q₁, r₁⟩ := e; obtain ⟨q₂, r₂⟩ := e'
      dsimp only at q; subst q
      exact same _ _ _ _ _ _ _ h h'
    · obtain ⟨e, he, h⟩ := List.mem_filterMap.1 a
      exact .inr ⟨_, _, hp e he, d, b, (hf ..).2 ⟨_, h⟩⟩

/-! ### The books -/
section Books
variable {Leak : Type} {S : Scheme Q R Leak} (refs : List Bytes)

/-- Sessions inside run under unlisted references; outside, no key is made and loads are pinned
to listed references. -/
def jobPre : Job Q S.CK S.St → Prop
  | .start ck .. => S.cref ck ∉ refs
  | .out (.key _) => False
  | .out (.cli (.load (.full _ r))) => ∃ r' ∈ refs, r = some r'
  | .out (.cli (.load (.short _ r))) => r ∈ refs
  | _ => True

def jobPost : ∀ g : Job Q S.CK S.St, g.Ans R Leak → Prop
  | .stored _ r, o => ∀ ck, o.2 = some ck → S.cref ck = r
  | _, _ => True

variable {M : Reg Q}
abbrev preX (x : Op R M ⊕ Job Q S.CK S.St) : Prop := x.elim (fun _ => True) (jobPre refs)
abbrev postX : ∀ x : Op R M ⊕ Job Q S.CK S.St, SumR OpR (Job.Ans R Leak) x → Prop :=
  postOp jobPost

theorem runs_step (made : List (Scheme.Given Leak)) (lim) (y) (t : ShBooks S)
    (ht : ∀ ck, some (.inr ck) ∈ t.held → S.cref ck ∉ Inside.refs made) :
    Runs (preX (Inside.refs made)) postX (shStep (M := M) made lim y t)
      fun o => ∀ ck, some (.inr ck) ∈ o.2.held → S.cref ck ∉ Inside.refs made := by
  have jb : ∀ g : Job Q S.CK S.St, jobPre (Inside.refs made) g →
      Runs (preX (M := M) (Inside.refs made)) postX (job g) (jobPost g) :=
    fun g hg => .query _ _ _ hg fun _ hr => .pure _ _ hr
  have live : ∀ i q d, jobPre (S := S) (Inside.refs made) (.out q) →
      Runs (preX (Inside.refs made)) postX (shLive (M := M) t i q d)
      fun o => ∀ ck, some (.inr ck) ∈ o.2.held → S.cref ck ∉ Inside.refs made := fun i q d hq => by
    unfold shLive; split
    exacts [(jb _ hq).map fun _ _ => ht, .pure _ _ ht]
  have pass : ∀ l, jobPre (S := S) (Inside.refs made) (.out (.cli (.load l))) →
      Runs (preX (Inside.refs made)) postX (shPass (M := M) l t)
      fun o => ∀ ck, some (.inr ck) ∈ o.2.held → S.cref ck ∉ Inside.refs made := fun l hl =>
    (jb _ hl).map fun r _ ck h => ht ck (by cases r.2 <;> simpa using h)
  rcases y with (o | q) | ⟨_, h⟩ | _ | _ | _ | _ | _ | _ | (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, tg, xs⟩ | ⟨j, r⟩
  · exact Runs.map (P := fun _ => True) (.query _ _ _ trivial fun _ _ => .pure _ _ trivial) fun _ _ => ht
  · exact (jb (.hash q) trivial).map fun _ _ => ht
  · exact h.elim
  · exact .pure _ _ ht
  iterate 5 (simp only [shStep, shAnswer]; apply live; trivial)
  · refine (jb (.validate pk r) trivial).bind fun o _ => ?_
    unfold shSort
    split
    · exact .pure _ _ fun ck h => ht ck (by simpa using h)
    split_ifs with h1 h2
    · exact pass (.full pk _) ⟨_, h1, rfl⟩
    · exact .pure _ _ fun ck h => ht ck (by simpa using h)
    · refine .pure _ _ fun ck h => ?_
      rcases List.mem_append.1 h with h | h
      exacts [ht ck h, by simp at h; exact h ▸ h1]
  · simp only [shStep, shAnswer]
    split_ifs with h1 h2
    · exact pass _ h1
    · refine (jb (.stored sh r) trivial).map fun o ho ck h => ?_
      rcases List.mem_append.1 h with h | h
      · exact ht ck h
      · rw [ho ck (by cases e : o.2 <;> simp_all)]; exact h1
    · exact .pure _ _ fun ck h => ht ck (by simpa using h)
  · simp only [shStep, shAnswer]
    split
    · exact .pure _ _ ht
    · exact (jb (.out (.cli (.start ..))) trivial).map fun _ _ => ht
    · rename_i ck e
      refine (jb (.start ck tg xs) (ht ck ?_)).map fun _ _ => ht
      exact List.mem_of_getElem? (Option.join_eq_some_iff.1 e)
  · simp only [shStep, shAnswer]
    split
    · exact .pure _ _ ht
    split_ifs
    · exact .pure _ _ ht
    refine Runs.map (P := fun o => o.2.held = t.held) ?_ fun o e => e ▸ ht
    split
    · exact (jb (.out (.cli (.finish ..))) trivial).map fun _ _ => rfl
    · exact (jb (.finish ..) trivial).map fun _ _ => rfl
end Books

end Sylvanite.Final.Uc.Unp
