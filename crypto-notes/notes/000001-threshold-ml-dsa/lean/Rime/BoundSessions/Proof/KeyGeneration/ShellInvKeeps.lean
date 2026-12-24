import Rime.BoundSessions.Proof.KeyGeneration.ShellInvFacts
open Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Fit alone)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shell
export Rime.Keygen.Shell (bind_test ite_ite mapM_ite mapM_some mem_goods)
end Rime.BoundSessions.Keygen.Shell
noncomputable section
set_option linter.unusedSimpArgs false
namespace Rime.BoundSessions.Keygen.Shell
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β : Type} {g : (z : Ora T ⊕ Cell G) → Below T z} {S S' F : Kept T} {p : Description G}
def True' (g : (z : Ora T ⊕ Cell G) → Below T z) (L : Seen (Below T)) : Prop := ∀ a ∈ L, a.2 = g a.1
theorem True'.add {L} (h : True' g L) (l) : True' g (logOf g l ++ L) := fun a m => (List.mem_append.1 m).elim
  (fun m => by obtain ⟨z, -, rfl⟩ := List.mem_map.1 m; rfl) (h a)
theorem logged_support {P : α → Prop} {q : Low T α} (h : Leaves P q) {l} (t : True' g l) :
    ∀ y ∈ (fixed g (q.serve (logger watch) l)).support, P y.1 ∧ l ⊆ y.2 ∧ True' g y.2 := by
  induction q generalizing l with
  | ret a => intro y hy; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy; exact ⟨h, fun _ x => x, t⟩
  | draw q k ih => intro y hy; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy; exact ih b (h b) t y hb
  | ask z k ih =>
    intro y hy
    have := ih (g z) (h _) (l := if watch z then ⟨z, g z⟩ :: l else l) (by
      split_ifs; exact fun a m => (List.mem_cons.1 m).elim (fun e => e ▸ rfl) (t a); exact t) y hy
    refine ⟨this.1, fun a m => this.2.1 ?_, this.2.2⟩
    split_ifs; exact List.mem_cons_of_mem _ m; exact m
theorem Ext.refl (S : Kept T) : Ext S S := ⟨fun _ x => x, fun _ x => x, fun _ x => x, id, fun _ q e => ⟨q, e, rfl, rfl, rfl, rfl, List.prefix_rfl, fun n => ⟨rfl, n⟩⟩⟩
theorem Ext.trans (h : Ext S S') (h' : Ext S' F) : Ext S F where
  log := List.Subset.trans h.log h'.log
  params p hp := h'.params p (h.params p hp)
  away := List.Subset.trans h.away h'.away
  forged a := h'.forged (h.forged a)
  past m q hq := by
    obtain ⟨q', a, b, c, d, e, f, k⟩ := h.past m q hq
    obtain ⟨q'', a', b', c', d', e', f', k'⟩ := h'.past m q' a
    exact ⟨q'', a', b'.trans b, c'.trans c, d'.trans d, e'.trans e, f.trans f', fun n => ⟨((k' (k n).2).1).trans (k n).1, (k' (k n).2).2⟩⟩
theorem Ext.same (l : S.2 ⊆ S'.2) (hp : ∀ p ∈ S.1.1.description, S'.1.1.description = some p) (a : S.1.1.away ⊆ S'.1.1.away)
    (f : S.1.2.forged.isSome → S'.1.2.forged.isSome) (e : S'.1.2.past = S.1.2.past) (e' : S'.1.1.runs = S.1.1.runs) : Ext S S' :=
  ⟨l, hp, a, f, fun _ q x => ⟨q, e ▸ x, rfl, rfl, rfl, rfl, List.prefix_rfl, fun n => ⟨rfl, e' ▸ n⟩⟩⟩
theorem Noted.mono {i} {q : Y T α} (h : Noted g S i q) (l : S.2 ⊆ S'.2) : Noted g S' i q := fun z a b => l (h z a b)
theorem Chain.mono {i a l now} (h : Chain g S p i a l now) (s : S.2 ⊆ S'.2) : Chain g S' p i a l now := by
  induction l generalizing a with
  | nil => exact h
  | cons x l ih => obtain ⟨a, b, c, d, e, f⟩ := h; exact ⟨a, b.mono s, c, d, e, ih f⟩
theorem Chain.kill {i a l now} (h : Chain g S p i a l now) : Chain g S p i a l none := by
  induction l generalizing a with
  | nil => exact .inl rfl
  | cons x l ih => obtain ⟨a, b, c, d, e, f⟩ := h; exact ⟨a, b, c, d, e, ih f⟩
theorem Chain.snoc {i a l b} {x : BoundSessions.Run G × Reply G × Message G × Dig} (h : Chain g S p i a l (some x.1)) (n : Noted g S i (plan p i x.1 x.2.1))
    (d : (Hop.eval (reads g i) (plan p i x.1 x.2.1).run).map (·.2) = some x.2.2.2)
    (e : Hop.eval (reads g i) (x.1.step p 0 i x.2.1).run = some (x.2.2.1, b)) : Chain g S p i a (l ++ [x]) b := by
  induction l generalizing a with
  | nil => exact ⟨(h.resolve_left nofun).symm, n, d, b, e, .inr rfl⟩
  | cons y l ih => obtain ⟨a, b, c, d, e, f⟩ := h; exact ⟨a, b, c, d, e, ih f⟩
theorem Origin.mono {i y} (h : Origin g S i y) (e : Ext S S') (v : S'.1.1.vk = S.1.1.vk) : Origin g S' i y := by
  rcases h with ⟨q, hq, rfl, σ, rs, x, e', m, s, d, t, p, hp, k⟩ | ⟨m, q, hm, rfl, gid, V, P, b, t, k⟩ | ⟨w, f, n, k⟩
  · obtain ⟨m', hm⟩ := List.getElem?_of_mem hq
    obtain ⟨q', a, b, -, -, -, c, -⟩ := e.past m' q hm
    exact .inl ⟨q', List.mem_of_getElem? a, b, σ, rs, x, e', m, s, d, c.subset t, p, e.params p hp, k⟩
  · obtain ⟨q', a, b, -⟩ := e.past m q hm
    exact .inr (.inl ⟨m, q', a, b, gid, V, P, _, e.sealed t, k⟩)
  · exact .inr (.inr ⟨w, fun z hz => ⟨(f z hz).1.mono e.log, fun p a => e.away ((f z hz).2 p a)⟩, v ▸ n.mono e.log, v ▸ k⟩)
def Born (g : (z : Ora T ⊕ Cell G) → Below T z) (S : Kept T) (q : Past G) (now : Option (BoundSessions.Run G)) : Prop :=
  Honest q.i ∧ ∃ p ∈ S.1.1.description, Logged g S (.inl (.h (.description p))) ∧
    (∃ r, q.sigma = g (.inr (.seed q.i (.run (at' g (.description p)) r)))) ∧ q.rs = at' g (.draw q.sigma (at' g (.description p)) .role) ∧
    q.one.nonce = at' g (.draw q.sigma (at' g (.description p)) .nonce) ∧
    q.one.coin = at' g (.coin (at' g (.description p)) q.i (at' g (.dealDraw q.rs .coin))) ∧
    Logged g S (.inl (.h (.coin (at' g (.description p)) q.i (at' g (.dealDraw q.rs .coin))))) ∧
    q.one.deals = ((above q.i).map fun j => at' g (.dealDigest (at' g (.description p)) q.i j ((sent q.i j).map fun C => at' g (.dealDraw q.rs (.seed C))))) ∧
    Chain g S p q.i (some (.one q.sigma q.rs q.one)) q.steps now
theorem Born.mono {q now} (h : Born g S q now) (e : Ext S S') : Born g S' q now := by
  obtain ⟨a, p, hp, b, c, d, f, k, l, m, n⟩ := h
  exact ⟨a, p, e.params p hp, e.log b, c, d, f, k, e.log l, m, n.mono e.log⟩
theorem Inv.frame (h : Inv g S) (e : Ext S S') (t : True' g S'.2) (z : S'.1.1.seed = S.1.1.seed) (v : S'.1.1.vk = S.1.1.vk)
    (hp : ∀ p ∈ S'.1.1.description, p ∉ S'.1.1.away ∧ ∀ i, Honest i → S.1.1.vk i = some (p.keys i)) (a : S'.1.2.past = S.1.2.past)
    (b : S'.1.1.runs = S.1.1.runs) (s : S.1.2.signed ⊆ S'.1.2.signed) (s' : ∀ y ∈ S'.1.2.signed, y ∈ S.1.2.signed ∨ Origin g S' y.1 y.2) :
    Inv g S' :=
  ⟨t, z.trans h.seed, v ▸ h.vk, v ▸ hp, a ▸ b ▸ h.seats, b ▸ h.caps, fun m q x => b ▸ Born.mono (h.past m q (a ▸ x)) e,
    fun y x => (s' y x).elim (fun x => (h.signed y x).mono e v) id, fun q x _ _ _ _ _ _ _ _ k j c d => s (h.heard q (a ▸ x) _ _ _ _ _ _ _ _ k j c d)⟩
theorem Inv.quiet (h : Inv g S) {s : State T} {f L} (l : S.2 ⊆ L) (t : True' g L) (hf : S.1.2.forged.isSome → f.isSome)
    (e : (s.seed, s.vk, s.description, s.away, s.runs) = (S.1.1.seed, S.1.1.vk, S.1.1.description, S.1.1.away, S.1.1.runs)) :
    Inv g ((s, { S.1.2 with forged := f }), L) ∧ Ext S ((s, { S.1.2 with forged := f }), L) := by
  simp only [Prod.mk.injEq] at e
  obtain ⟨a, b, c, d, e⟩ := e
  have x : Ext S ((s, { S.1.2 with forged := f }), L) := .same l (fun p hp => c.trans hp) (by rw [d]) hf rfl e
  exact ⟨h.frame x t a b (by rw [c, d]; exact h.params) rfl e (fun _ x => x) fun _ => .inl, x⟩
theorem job_text {vk} {i : Party G} (hi : Honest i) (v : vk = some (G.W.identity.gen (g (.inr (.seed i .host)))).1) (j : Job G.W.identity β) :
    (jobOf g vk i (some j)).1 = Hop.eval (reads g i) (j.text (T := T)).run := by
  subst v
  cases j with
  | done b => rfl
  | sign c m rnd k => rw [eval_job]; simp only [jobOf, if_pos hi, Option.mem_def, Option.some.injEq, exists_eq_left', Bool.decide_eq_true]; rfl
theorem job_signed {C' ld w} (f : Fit T C' ld w) {vk} {i : Party G} (hi : Honest i) (v : vk = some (G.W.identity.gen (g (.inr (.seed i .host)))).1)
    {j : Option (Job G.W.identity β)} {y} (m : y ∈ (jobOf g vk i j).2) :
    ∃ c d rnd k s, j = some (.sign c d rnd k) ∧ y = (i, context c, d.bytes) ∧ (jobOf g vk i j).1 = some (k s) := by
  subst v
  rcases j with _ | _ | ⟨c, d, rnd, k⟩ <;> try cases m
  simp only [jobOf, if_pos hi] at m ⊢
  cases e : G.W.identity.sign (G.W.identity.gen (g (.inr (.seed i .host)))).2 (context c) d.bytes rnd with
  | none => rw [e] at m; cases m
  | some s => rw [e] at m; exact ⟨c, d, rnd, k, s, rfl, by simpa using m, by simp [Option.filter, f.sound _ _ _ _ _ e]⟩
theorem heard_now (h : Inv g S) (hp : S.1.1.description = some p) {m : ℕ} {i σ rs V₁ e₁ mine e}
    (hm : S.1.1.runs[m]? = some (i, some (.two σ rs V₁ e₁ mine))) (n : spotted g S.1 (.step m (.two e)) = none)
    (t : Test₂ (plainly g) p i V₁ e₁ mine e) {j} (hj : Honest j) (k : j ≠ i) :
    (j, context "round", (flightOf (plainly g) V₁ j (e j).1).bytes) ∈ S.1.2.signed := by
  simp only [spotted, brought, hm, eval_optionBind, eval_H, eval_expand, eval_test, eval_need, eval_all, eval_discard, eval_optionPure, eval_optionFail,
    eval_optionMap, eval_optionMapM, eval_ite, mapM_some, mapM_ite, bind_test, ite_ite, Option.bind_some, Option.map_some, eval_view,
    eval_payload, eval_keyId, eval_hostSign] at n
  exact spot_none n (List.mem_map_of_mem (mem_goods ⟨j, hj⟩)) ((h.params p hp).2 j hj) (t.2.1 j k)
theorem inv_step {C' ld w} (f : Fit T C' ld w) (h : Inv g S) (hp : S.1.1.description = some p) {m : ℕ} {i a} (hm : S.1.1.runs[m]? = some (i, some a))
    {r : Reply G} (n : spotted g S.1 (.step m r) = none) {L} (l : S.2 ⊆ L) (t : True' g L)
    (l' : logOf g (asked g ((plan (T := T) p i a r).run.via (priv i))) ⊆ L) :
    let s := (stepped g S.1 m i a r (Hop.eval (reads g i) (plan p i a r).run)).2; Inv g (s, L) ∧ Ext S (s, L) := by
  obtain ⟨q, hq, rfl⟩ := h.record hm
  have born : Born g S q (some a) := by have := h.past m q hq; rwa [hm] at this
  have hi := born.1
  have v : S.1.1.vk q.i = _ := (h.vk _).trans (if_pos hi)
  have lt := (List.getElem?_eq_some_iff.1 hm).1
  generalize hj : Hop.eval (reads g q.i) (plan (T := T) p q.i a r).run = j
  have st : (jobOf g (S.1.1.vk q.i) q.i (j.map (·.1))).1 = Hop.eval (reads g q.i) (a.step (T := T) p 0 q.i r).run := by
    rw [step_plan, eval_optionBind, hj]; cases j; rfl; exact job_text hi v _
  intro s
  have ot (k) (e : k ≠ m) : s.1.runs[k]? = S.1.1.runs[k]? ∧ s.2.past[k]? = S.1.2.past[k]? := by
    refine ⟨List.getElem?_set_ne e.symm, ?_⟩
    simp only [s, stepped]; cases (jobOf g (S.1.1.vk q.i) q.i (j.map (·.1))).1 <;> simp [List.getElem?_modify_ne, e.symm]
  have at₁ : s.1.runs[m]? = some (q.i, (jobOf g (S.1.1.vk q.i) q.i (j.map (·.1))).1.bind (·.2)) := List.getElem?_set_self lt
  have at₂ : s.2.past[m]? = some { q with steps := q.steps ++ ((jobOf g (S.1.1.vk q.i) q.i (j.map (·.1))).1.toList.map
      fun x => (a, r, x.1, (j.map (·.2)).getD 0)) } := by
    simp only [s, stepped]; cases (jobOf g (S.1.1.vk q.i) q.i (j.map (·.1))).1 <;> simp [List.getElem?_modify_eq, hq]
  have x : Ext S (s, L) := ⟨l, fun _ x => x, fun _ x => x, id, fun k q' e => by
    by_cases c : k = m
    · subst c; cases hq.symm.trans e
      exact ⟨_, at₂, rfl, rfl, rfl, rfl, List.prefix_append .., fun z => by rw [hm] at z; cases z⟩
    · exact ⟨q', (ot k c).2.trans e, rfl, rfl, rfl, rfl, List.prefix_rfl, fun z => ⟨rfl, by dsimp only; rw [(ot k c).1]; exact z⟩⟩⟩
  have se : s.1.runs.map (·.1) = S.1.1.runs.map (·.1) := List.ext_getElem? fun k => by
    by_cases c : k = m
    · simp only [List.getElem?_map, c, at₁, hm, Option.map_some]
    · simp only [List.getElem?_map, (ot k c).1]
  have sub : S.1.2.signed ⊆ s.2.signed := List.subset_append_right ..
  refine ⟨⟨t, h.seed, h.vk, h.params, ?_, ?_, fun k q' e => ?_, fun y hy => ?_, fun q' e σ rs V e₁ u e₂ y d k j' c c' => ?_⟩, x⟩
  · rw [se, ← h.seats]; refine List.ext_getElem? fun k => ?_
    by_cases c : k = m
    · simp only [List.getElem?_map, c, at₂, hq, Option.map_some]
    · simp only [List.getElem?_map, (ot k c).2]
  · have := congrArg (List.countP (· = G.W.h)) se
    simp only [List.countP_map] at this
    exact ⟨by simpa [s, stepped] using h.caps.1, this.trans_le h.caps.2⟩
  · by_cases c : k = m
    · subst c; cases at₂.symm.trans e
      obtain ⟨a1, p', hp', b1, b2, b3, b4, b5, b6, b7, b8⟩ := born.mono x
      obtain rfl : p = p' := Option.some.inj (hp.symm.trans hp')
      refine ⟨a1, p, hp, b1, b2, b3, b4, b5, b6, b7, ?_⟩
      dsimp only; rw [at₁]
      cases o : (jobOf g (S.1.1.vk q.i) q.i (j.map (·.1))).1 with
      | none => simpa using b8.kill
      | some y =>
        refine b8.snoc (x := (a, r, y.1, _)) (fun z u w => l' (mem_logOf g u w)) ?_ (st.symm.trans o)
        rw [hj]; cases j; cases o; rfl
    · dsimp only; rw [(ot k c).1]; exact Born.mono (h.past k q' ((ot k c).2.symm.trans e)) x
  · rcases List.mem_append.1 hy with hy | hy
    swap; · exact (h.signed y hy).mono x rfl
    obtain ⟨c, d, rnd, k, sg, e, rfl, o⟩ := job_signed f hi v hy
    rw [o] at at₂
    obtain ⟨⟨j₁, gid⟩, rfl, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    cases a <;> cases r <;> try (simp only [plan, eval_optionMap] at hj; obtain ⟨_, -, hj⟩ := Option.map_eq_some_iff.1 hj; cases hj; done)
    · rw [plan_one] at hj; split_ifs at hj; cases hj
      exact .inl ⟨_, List.mem_of_getElem? at₂, rfl, _, _, _, _, _, sg, _, List.mem_append_right _ (List.mem_singleton.2 rfl), p, hp, by
        rw [eval_view]; rfl⟩
    · rw [plan_four] at hj
      obtain ⟨y, -, hj⟩ := Option.bind_eq_some_iff.1 hj
      obtain ⟨_, -, hj⟩ := Option.bind_eq_some_iff.1 hj
      obtain ⟨_, -, hj⟩ := Option.bind_eq_some_iff.1 hj
      split_ifs at hj
      cases hj
      exact .inr (.inl ⟨m, _, at₂, rfl, _, _, _, _, ⟨_, at₂, _, _, sg, List.mem_append_right _ (List.mem_singleton.2 rfl)⟩, rfl⟩)
  · obtain ⟨k', e⟩ := List.getElem?_of_mem e
    by_cases z : k' = m
    · subst z; cases at₂.symm.trans e
      rcases List.mem_append.1 k with k | k
      · exact sub (h.heard q (List.mem_of_getElem? hq) _ _ _ _ _ _ _ _ k j' c c')
      obtain ⟨y', o, k⟩ := List.mem_map.1 k
      cases k
      rw [Option.mem_toList, st, step_two] at o
      split_ifs at o with t₂
      exact sub (heard_now h hp hm n t₂ c c')
    · exact sub (h.heard q' (List.mem_of_getElem? ((ot k' z).2.symm.trans e)) _ _ _ _ _ _ _ _ k j' c c')
theorem inv_start (h : Inv g S) (hp : S.1.1.description = some p) {i} (s : Starts S.1 i) (r : Key) :
    let L := logOf g (asked g ((startRest (T := T) (at' g (.description p)) i r).run.via (priv i))) ++ ⟨.inl (.h (.description p)), at' g (.description p)⟩ :: S.2
    Inv g ((started g S.1 p i r).2, L) ∧ Ext S ((started g S.1 p i r).2, L) := by
  intro L
  have len := h.length
  have old {γ : Type} {l : List γ} {k : ℕ} {x y : γ} (e : l[k]? = some x) : (l ++ [y])[k]? = some x := by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]
  have ins (k) (e : k < S.1.2.past.length) : (started g S.1 p i r).2.1.runs[k]? = S.1.1.runs[k]? := List.getElem?_append_left (len ▸ e)
  have x : Ext S ((started g S.1 p i r).2, L) := ⟨fun _ m => List.mem_append_right _ (List.mem_cons_of_mem _ m), fun _ x => x, fun _ x => x, id,
    fun k q e => ⟨q, old e, rfl, rfl, rfl, rfl, List.prefix_rfl, fun z => ⟨rfl, by
      dsimp only; rw [ins k (List.getElem?_eq_some_iff.1 e).1]; exact z⟩⟩⟩
  refine ⟨⟨True'.add (fun a m => (List.mem_cons.1 m).elim (fun e => e ▸ rfl) (h.log a)) _, h.seed, h.vk, h.params, ?_, ?_, fun k q e => ?_,
    fun y hy => (h.signed y hy).mono x rfl, fun q e σ rs V e₁ u e₂ y d k => ?_⟩, x⟩
  · simp only [started, List.map_append, h.seats]; rfl
  · simp only [started, List.length_append, List.countP_append, List.length_singleton, List.countP_singleton]
    refine ⟨s.2.1, ?_⟩
    by_cases c : i = G.W.h
    · have := s.2.2 c; subst c; simpa using this
    · simpa [c] using h.caps.2
  · by_cases c : k < S.1.2.past.length
    · dsimp only; rw [ins k c]
      exact Born.mono (h.past k q ((List.getElem?_append_left c).symm.trans e)) x
    · have := (List.getElem?_eq_some_iff.1 e).1
      simp only [started, List.length_append, List.length_singleton] at this
      obtain rfl : k = S.1.2.past.length := by omega
      simp only [started, List.getElem?_concat_length] at e; cases e
      refine ⟨s.1, p, hp, List.mem_append_right _ List.mem_cons_self, ⟨r, rfl⟩, rfl, rfl, rfl, has_of (i := i) (List.subset_append_left ..) ?_ rfl, rfl,
        Or.inr (by
          simp only [started, len, List.getElem?_concat_length]; rfl)⟩
      have := Ran.of (o := reads g i) (p := startRest (T := T) (at' g (.description p)) i r) (by
 simp only [startRest, eval_optionBind, eval_H, eval_expand, eval_test, eval_need, eval_all, eval_discard, eval_optionPure, eval_optionFail,
    eval_optionMap, eval_optionMapM, eval_ite, mapM_some, mapM_ite, bind_test, ite_ite, Option.bind_some, Option.map_some, eval_view,
    eval_payload, eval_keyId, eval_hostSign]; rfl)
      exact (Ran.hash this).2.hash.2.hash.2.hash.2.hash.1
  · rcases List.mem_append.1 e with e | e
    · exact h.heard q e _ _ _ _ _ _ _ _ k
    · cases List.mem_singleton.1 e; cases k
theorem inv_away {C' ld w} (f : Fit T C' ld w) (h : Inv g S) {i} {x : Away G} (c : Honest i ∧ ∀ p ∈ S.1.1.description, x.root ≠ some (.inl p)) {L}
    (l : S.2 ⊆ L) (t : True' g L) (l' : logOf g (asked g ((planAway (T := T) (S.1.1.vk i) x).run.via (priv i))) ⊆ L) :
    let s := (Hop.eval g (hands (.away i x) S.1)).2; Inv g (s, L) ∧ Ext S (s, L) := by
  rw [(hands_away g c).2.1]
  intro s
  have e : Ext S (s, L) := .same l (fun _ x => x) (List.subset_append_right ..) id rfl rfl
  refine ⟨h.frame e t rfl rfl (fun p hp => ⟨fun m => ?_, (h.params p hp).2⟩) rfl rfl (List.subset_append_right ..) fun y m => ?_, e⟩
  · rcases List.mem_append.1 m with m | m
    · rcases k : x.root with _ | _ | _ <;> simp [k] at m
      exact c.2 p hp (m ▸ k)
    · exact (h.params p hp).1 m
  · refine (List.mem_append.1 m).symm.imp id fun m => ?_
    obtain ⟨c', d, rnd, k, sg, a, rfl, -⟩ := job_signed f c.1 ((h.vk i).trans (if_pos c.1)) m
    have n : Noted g (s, L) i (planAway (S.1.1.vk i) x) := fun z u w => l' (mem_logOf g u w)
    refine .inr (.inr ⟨x, fun z hz => ⟨?_, fun p k => List.mem_append_left _ (by rw [Option.mem_def.1 hz, k]; simp)⟩, n, c', d, rnd, k, a, rfl⟩)
    have r := Ran.of (o := reads g i) (p := planAway (T := T) (S.1.1.vk i) x) (by rw [a]; rfl)
    have k : Ran (reads g i) (asked (reads g i) (planAway (T := T) (S.1.1.vk i) x).run) (z.value (T := T)) := by
      rcases x with _ | ⟨_ | _ | _⟩ | _ | _ | _ <;> cases hz
      · exact (Ran.map r).bind.1
      · exact (Ran.bind r).1
      · exact (Ran.bind r).1.bind.1
      · exact (Ran.bind r).1
      · exact (Ran.bind r).1
    intro y u w
    cases z <;> cases List.mem_singleton.1 u <;> exact n.has (k.2 (List.mem_singleton.2 rfl)) rfl
theorem inv_left {C' ld w} (f : Fit T C' ld w) (x : Call T) (h : Inv g S) : ∀ y ∈ (fixed g (left x S)).support, Inv g y.2 ∧ Ext S y.2 := by
  intro y hy
  have sure {a : x.Reply × Kept T} (e : fixed g (left x S) = .pure a) : y = a := by rw [e] at hy; exact (PMF.mem_support_pure_iff _ _).1 hy
  by_cases o : x.isOra
  · cases x <;> try cases o
    rw [sure (a := (g (.inl _), S)) rfl]; exact ⟨h, .refl S⟩
  cases fo : S.1.2.forged with
  | some _ => rw [sure (left_stop g o (by rw [fo]; rfl))]; exact ⟨h, .refl S⟩
  | none =>
  have l : S.2 ⊆ looked g S x := List.subset_append_right ..
  have t : True' g (looked g S x) := True'.add h.log _
  cases n : spotted g S.1 x with
  | some z => rw [sure (left_spot g o fo n)]; exact h.quiet l t (fun _ => rfl) rfl
  | none =>
  have calm (k : Leaves (fun r => r.2.2 = S.1.2 ∧ (r.2.1.seed, r.2.1.vk, r.2.1.description, r.2.1.away, r.2.1.runs) =
      (S.1.1.seed, S.1.1.vk, S.1.1.description, S.1.1.away, S.1.1.runs)) (hands x S.1)) : Inv g y.2 ∧ Ext S y.2 := by
    rw [left_hands g o fo n, fixed_map] at hy
    obtain ⟨⟨⟨_, s, _⟩, L⟩, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    obtain ⟨⟨rfl, a⟩, b, c⟩ := logged_support k t _ hz
    exact h.quiet (List.Subset.trans l b) c id a
  have more {W} (u : W ⊆ asked g (hands x S.1)) : logOf g W ⊆ logOf g (asked g (hands x S.1)) ++ looked g S x := fun a m =>
    List.mem_append_left _ (List.map_subset _ (List.filter_subset _ u) m)
  cases x with
  | ora z => exact (o rfl).elim
  | name p =>
    rw [sure ((left_hands g o fo n).trans (fixed_hands g (by rw [hands_name]; trivial) _)), hands_name]
    dsimp only [eval_pure]
    split_ifs with c
    · have e : Ext S (({ S.1.1 with description := p }, S.1.2), logOf g (asked g (pure ((), { S.1.1 with description := p }, S.1.2) : Low T _)) ++ looked g S (.name p)) :=
        .same l (fun _ k => by rw [c.1] at k; cases k) (fun _ x => x) id rfl rfl
      exact ⟨h.frame e t rfl rfl (fun _ k => by cases k; exact ⟨c.2.1, c.2.2.2⟩) rfl rfl (fun _ x => x) fun _ => .inl, e⟩
    · exact h.quiet l t id rfl
  | start i =>
    by_cases c : S.1.1.description = none ∨ ¬ Starts S.1 i
    · exact calm (by rw [hands_full c]; exact ⟨rfl, rfl⟩)
    · obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 (not_or.1 c).1
      rw [left_start g fo h.seed hp (not_not.1 (not_or.1 c).2)] at hy
      obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
      exact inv_start h hp (not_not.1 (not_or.1 c).2) r
  | step m r =>
    by_cases c : ∃ p i a, S.1.1.description = some p ∧ S.1.1.runs[m]? = some (i, some a)
    · obtain ⟨p, i, a, hp, hm⟩ := c
      obtain ⟨u, v, z⟩ := hands_step g hp hm r
      rw [sure ((left_hands g o fo n).trans (fixed_hands g u _)), v]
      exact inv_step f h hp hm n (List.Subset.trans l (List.subset_append_right ..)) (t.add _) (more z)
    · exact calm (by rw [hands_idle c]; exact ⟨rfl, rfl⟩)
  | recover i r =>
    by_cases c : S.1.1.description = none ∨ ¬ Honest i
    · exact calm (by rw [hands_none c]; exact ⟨rfl, rfl⟩)
    · obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 (not_or.1 c).1
      exact calm (by rw [hands_recover hp (not_not.1 (not_or.1 c).2)]; exact leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => ⟨rfl, rfl⟩)
  | request k l' x =>
    refine calm ?_
    rw [hands_request, answer₁, BoundSessions.answer]
    cases S.1.1.signers[k]?; swap
    · dsimp only; rw [Hop.via_map, Functor.map_map]; exact leaves_map _ fun _ => ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  | away i x =>
    by_cases c : Honest i ∧ ∀ p ∈ S.1.1.description, x.root ≠ some (.inl p)
    · obtain ⟨u, -, z⟩ := hands_away g c
      rw [sure ((left_hands g o fo n).trans (fixed_hands g u _))]
      exact inv_away f h c (List.Subset.trans l (List.subset_append_right ..)) (t.add _) (more z)
    · exact calm (by rw [hands_home c]; exact ⟨rfl, rfl⟩)
theorem inv_opening : ∀ y ∈ (fixed g ((opening T).serve (logger watch) [])).support, Inv g (y.1.2, y.2) := by
  intro y hy
  have n : NoDraw (opening T) := noDraw_map _ (noDraw_each fun i => by split_ifs; exact noDraw_call _; trivial)
  rw [fixed_eval g (noDraw_logged n _), eval_logger] at hy
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
  rw [opening, eval_map, eval_each]
  refine ⟨True'.add (L := []) (fun _ m => (nomatch m)) _, rfl, fun i => ?_, fun _ m => (nomatch m), rfl, ⟨Nat.zero_le _, Nat.zero_le _⟩, fun _ _ m => (nomatch m),
    fun _ m => (nomatch m), fun _ m => (nomatch m)⟩
  by_cases c : Honest i <;> simp only [begin, c, dif_pos, if_true, if_false, dif_neg, not_false_eq_true]; rfl
theorem keeps : Keeps := fun _ _ _ _ _ _ f =>
  ⟨inv_opening, fun x _ h => inv_left f x h, Ext.refl, fun _ _ _ => Ext.trans, fun _ _ _ _ h a c => whole_of f h a c⟩
end Rime.BoundSessions.Keygen.Shell
