import Refine.SeedEngine.Proof.After.SafeTake
/-! # A run after the message: send finds what it reads, and keeps the invariant -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.SafeRun
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan} {m m' : Mem} {x : Online} {aes : Cipher} {k : keys.Keys}

theorem bang_set {l : List (List ℕ)} {i j : ℕ} {a : List ℕ} : (l.set i a)[j]! = if j = i ∧ i < l.length then a else l[j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  split <;> split <;> simp_all
theorem bang_sub {l : List (List ℕ)} {i w : ℕ} (h : w ∈ l[i]!) : i < l.length ∧ l[i]! ∈ l := by
  by_cases c : i < l.length
  · exact ⟨c, bang c ▸ List.getElem_mem c⟩
  · rw [getElem!_neg l i c] at h; cases h
theorem form_at (C : Core x) (A : At x x.done x.done) : At { x with toParty := x.form } x.done x.done := by
  have hl : ∀ w ∈ x.waiting[x.done]!, w < x.plan.nodes.val.length ∧ Local (node x.plan w).op := fun w h => A.waits.1 _ (bang_sub h).2 w h
  obtain ⟨g, h1, -, h3⟩ := form_pass (me := x.me) C.1.plain.1 _ hl x.mem [] A.mems.bits
  refine ⟨A.mems.grows g, ⟨fun l hm w hw => ?_, fun w a b => ?_⟩, A.due, A.names, A.coins⟩
  · rcases List.mem_or_eq_of_mem_set hm with c | rfl
    · exact A.waits.1 l c w hw
    · exact hl w ((h1 w hw).resolve_left (by simp))
  · rcases A.waits.2 w a b with c | ⟨c1, c2⟩
    · exact .inl (g.points w c)
    · by_cases e : max (node x.plan w).ready.val x.done = x.done
      · rw [e] at c2
        refine (h3 w c2).symm.imp_right fun c => ⟨c1, ?_⟩
        simp only [Party.form, e, bang_set, (bang_sub c2).1, and_self, if_true]
        exact c
      · exact .inr ⟨c1, by simpa only [Party.form, bang_set, e, false_and, if_false] using c2⟩
theorem At.close (A : At x x.done x.done) (p : x.Prepares) (em : x.waiting[x.done]! = []) (co : x.Complete) :
    Mems x.plan x.mem x.done (x.done + 1) x.done ∧ Waits x.plan x.mem x.waiting x.done (x.done + 1) := by
  refine ⟨⟨fun w a b => ?_, A.mems.masks, A.mems.publics, A.mems.bits, A.mems.stars⟩, A.waits.1, fun w a b => (A.waits.2 w a b).imp_right
    fun c => ⟨?_, c.2⟩⟩
  · by_cases c : (node x.plan w).op = .Given ∧ (node x.plan w).ready.val = x.done
    · exact (co w (List.mem_filter.2 ⟨List.mem_range.2 a.1, by simp [c.1]⟩) c.2).1 p
    · refine A.mems.wires w a (b.imp_left fun b => ⟨b.1, ?_⟩)
      have := b.2; have : _ ≠ _ := fun t => c ⟨b.1, t⟩; omega
  · by_contra n
    rw [show max (node x.plan w).ready.val x.done = x.done by omega, em] at c
    cases c.2

/-! ## New claims -/
theorem lex_total {u v : ℕ × ℕ} (h : u ≠ v) (n : ¬ Lex u v) : Lex v u := by
  have : u.1 ≠ v.1 ∨ u.2 ≠ v.2 := by by_contra c; exact h (Prod.ext (by omega) (by omega))
  unfold Lex at *; omega
theorem Due.enter {l d In} (h : Due P l d In) (a : Pending) (ha : IsRing P (key a)) (new : ¬ In (key a))
    (lv : a.level = min (d - (a.folds P).weighed.val) (a.folds P).blocks.val.length) :
    Due P (l.filter (·.Before a) ++ a :: l.filter (¬ ·.Before a)) d fun z => In z ∨ z = key a := by
  have after (v) (hv : v ∈ l.filter (¬ ·.Before a)) : Lex (key a) (key v) :=
    lex_total (fun e => new (e ▸ (h.has (List.mem_of_mem_filter hv)).2)) (of_decide_eq_true (List.mem_filter.1 hv).2)
  have before (u) (hu : u ∈ l.filter (·.Before a)) : Lex (key u) (key a) := of_decide_eq_true (List.mem_filter.1 hu).2
  have mem (b) : b ∈ l.filter (·.Before a) ++ a :: l.filter (¬ ·.Before a) ↔ b ∈ l ∨ b = a := by
    simp only [List.mem_append, List.mem_cons, List.mem_filter, decide_eq_true_eq]; tauto
  have so := List.pairwise_map.1 h.sorted
  refine ⟨List.pairwise_map.2 (List.pairwise_append.2 ⟨so.filter _, List.pairwise_cons.2 ⟨after, so.filter _⟩, fun u hu v hv => ?_⟩),
    fun z => ?_, fun b hb => ((mem b).1 hb).elim (h.level b) fun e => e ▸ lv⟩
  · rcases List.mem_cons.1 hv with rfl | hv
    · exact before u hu
    · have := before u hu; have := after v hv; unfold Lex at *; omega
  · have := h.keys z
    simp only [List.mem_map, mem, or_and_right, exists_or, exists_eq_left] at this ⊢
    rw [this]
    exact ⟨fun c => c.elim (fun c => ⟨c.1, .inl c.2⟩) fun c => ⟨c ▸ ha, .inr c.symm⟩,
      fun c => c.2.elim (fun e => .inl ⟨c.1, e⟩) fun e => .inr e.symm⟩
/-- The claims before ring i of check c are formed. -/
def Upto (x : Online) (c i : ℕ) (y : Online) : Prop := ∃ co l, y = { x with coins := co, pending := l } ∧ (1 ≤ x.done → co.isSome) ∧
  Due x.plan l x.done fun z => Open x.plan x.done x.done z ∨ (foldsAt x.plan z.1 z.2).weighed.val = x.done ∧ Lex z (c, i)
section
variable (C : Core x) (M : Mems x.plan x.mem x.done (x.done + 1) x.done) (A : Waits x.plan x.mem x.waiting x.done (x.done + 1))
include C M A
theorem weigh_fine {c i y} (z : IsRing x.plan (c, i)) (U : Upto x c i y) : Fine (y.weigh c i) (Upto x c (i + 1)) := by
  obtain ⟨co, l, rfl, hc, D⟩ := U
  have skip (n : (foldsAt x.plan c i).weighed.val ≠ x.done) : Upto x c (i + 1) { x with coins := co, pending := l } :=
    ⟨co, l, rfl, hc, D.congr fun u _ => or_congr_right (and_congr_right fun e => by
      have : u.1 ≠ c ∨ u.2 ≠ i := by by_contra q; exact n (by rwa [show u.1 = c by omega, show u.2 = i by omega] at e)
      unfold Lex; omega)⟩
  unfold Online.weigh
  cases co with
  | none => exact .pure (skip fun e => by have := (z.inTime C.2.1).weighed.1; simpa using hc (by dsimp only at this; omega))
  | some t =>
    dsimp only
    split
    swap
    · exact .pure (skip ‹_›)
    rename_i e
    have rt := rows_there M A C.1 C.2.1 z (by dsimp only; exact e)
    dsimp only at rt
    refine .need ⟨rt, D.short C.1 C.2.1⟩ ((Fine.any _).bind fun b _ => .pure ?_)
    refine ⟨some (t.1, b.2), _, rfl, fun _ => rfl, ?_⟩
    refine (D.enter ⟨c, i, 0, b.1⟩ z ?_ (by simp [Pending.folds, e])).congr fun u _ => ?_
    · simp [key, Open, Lex, e]
    · rw [or_assoc]
      refine or_congr_right ⟨fun q => q.elim (fun q => ⟨q.1, by have := q.2; unfold Lex at *; omega⟩) fun q => by simp [q, key, Lex, e], fun q => ?_⟩
      by_cases n : u = (c, i)
      · exact .inr n
      · have : u.1 ≠ c ∨ u.2 ≠ i := by by_contra q; exact n (Prod.ext (by omega) (by omega))
        exact .inl ⟨q.1, by have := q.2; unfold Lex at *; omega⟩
omit C M A in
theorem range_cut {n : ℕ} {u v : List ℕ} {b : ℕ} (e : List.range n = u ++ b :: v) : b = u.length ∧ b < n := by
  have h : u.length < (List.range n).length := by simp [e]
  have := List.getElem_range h
  simp only [e, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at this
  exact ⟨this, this ▸ by simpa using h⟩
theorem weighs_fine (D : Due x.plan x.pending x.done (Open x.plan x.done x.done)) (co : 1 ≤ x.done → x.coins.isSome) :
    Fine ((List.range x.plan.checks.val.length).foldlM (init := x) fun y c =>
      (List.range (checkOf x.plan c).folds.val.length).foldlM (init := y) fun z i => z.weigh c i) fun y =>
      ∃ co l, y = { x with coins := co, pending := l } ∧ (1 ≤ x.done → co.isSome) ∧ Due x.plan l x.done (Open x.plan (x.done + 1) x.done) := by
  refine (Fine.foldlM _ _ (fun u => Upto x u.length 0) _ ⟨_, _, rfl, co, D.congr fun z _ => by simp [Lex]⟩ ?_).mono ?_
  · intro u c v e y U
    obtain ⟨rfl, hc⟩ := range_cut e
    refine (Fine.foldlM _ _ (fun w => Upto x u.length w.length) _ U ?_).mono ?_
    · intro w i _ e y U
      obtain ⟨rfl, hi⟩ := range_cut e
      simpa using weigh_fine C M A ⟨hc, hi⟩ U
    · rintro _ ⟨co, l, rfl, h, D⟩
      refine ⟨co, l, rfl, h, D.congr fun z hz => or_congr_right (and_congr_right fun _ => ?_)⟩
      have := hz.2
      simp only [Lex, List.length_range, List.length_append, List.length_singleton]
      constructor
      · omega
      · rintro (q | q)
        · by_cases e : z.1 = u.length
          · exact .inr ⟨e, e ▸ this⟩
          · omega
        · omega
  · rintro _ ⟨co, l, rfl, h, D⟩
    refine ⟨co, l, rfl, h, D.congr fun z hz => ?_⟩
    have := (hz.inTime C.2.1).weighed.2
    have := hz.1
    simp only [Open, Lex, List.length_range]
    omega
theorem handIn_fine {co l} (D : Due x.plan l x.done (Open x.plan (x.done + 1) x.done)) :
    Fine (l.foldlM (Online.handIn { x with coins := co, pending := l }) x.mem) fun m => ∃ h, m = { x.mem with handed := h } := by
  refine Fine.foldlM _ _ (fun _ m => ∃ h, m = { x.mem with handed := h }) x.mem ⟨x.mem.handed, rfl⟩ ?_
  rintro u c v e _ ⟨h, rfl⟩
  have mem : c ∈ l := by simp [e]
  obtain ⟨z, w, -⟩ := D.has mem
  have lv := D.level c mem
  have pl : Placed x.plan (c.folds x.plan) := z.placed C.1
  have w : (c.folds x.plan).weighed.val < x.done + 1 := w
  have cnt := pl.count
  have last (h : ℕ → Vec) : Fine ((c.folds x.plan).last.elim (pure { x.mem with handed := h }) fun a =>
      if (step x.plan a.2.val).round.val = x.done + 1 then do
        need (c.level = (c.folds x.plan).blocks.val.length)
        pure { x.mem with handed := update h a.2.val (Check.left x.plan { x.mem with handed := h } c.claim) }
      else pure { x.mem with handed := h } : Halts Mem) fun m => ∃ h, m = { x.mem with handed := h } := by
    cases e : (c.folds x.plan).last with
    | none => exact .pure ⟨_, rfl⟩
    | some a =>
      have := (pl.last a e).2.2
      dsimp only [Option.elim]
      split
      · exact .need (by omega) (.pure ⟨_, rfl⟩)
      · exact .pure ⟨_, rfl⟩
  unfold Online.handIn
  refine .need (Nat.le_of_lt_succ w) ?_
  dsimp only
  split
  · exact .need ⟨by omega, groups_there (m := x.mem) M A C.2.1 z (Nat.le_of_lt_succ w) _⟩ (last _)
  · exact last _
end

/-- y is x with other memory, sums that wait, coins, claims and bytes. -/
def Along (x y : Online) : Prop := y.plan = x.plan ∧ y.me = x.me ∧ y.done = x.done
theorem Along.core {y : Online} (h : Along x y) (C : Core x) : Core y := by
  unfold Core Party.Prepares; rw [h.1, h.2.1, h.2.2]; exact C
theorem ready_fine (G : Good x) : Fine x.ready fun a => Along x a.2 ∧ (a.1 = .ok () → At a.2 (x.done + 1) x.done) := by
  obtain ⟨C, G⟩ := G
  unfold Online.ready
  split
  · exact .pure ⟨⟨rfl, rfl, rfl⟩, by simp⟩
  rename_i s
  rw [not_not.1 s] at G
  have A : At { x with toParty := x.form } (Online.mk x.form x.names x.pending).done (Online.mk x.form x.names x.pending).done := form_at C G
  have al : Along x { x with toParty := x.form } := ⟨rfl, rfl, rfl⟩
  generalize ({ x with toParty := x.form } : Online) = y at *
  have C' := al.core C
  dsimp only
  split
  · exact .pure ⟨al, by simp⟩
  rename_i n
  obtain ⟨M, wa⟩ := A.close C'.2.2.1 (not_not.1 fun c => n (.inl c)) (not_not.1 fun c => n (.inr c))
  refine Fine.bind (Q := fun z => Along x z ∧ At z (y.done + 1) y.done) ?_ fun z h =>
    .pure ⟨h.1, fun _ => al.2.2 ▸ ⟨h.2.mems, h.2.waits, h.2.due, h.2.names, h.2.coins⟩⟩
  unfold Online.prepare
  refine (weighs_fine C' M wa A.due A.coins).bind ?_
  rintro _ ⟨co, l, rfl, hc, D⟩
  refine (handIn_fine C' M wa D).bind ?_
  rintro _ ⟨h, rfl⟩
  exact .pure ⟨al, M.grows (grows_rest _ h), wa, D, A.names, hc⟩

/-! ## The message -/
theorem no_star (F : FlowRun P) (u) {s : Step} (h : s ∈ P.steps.val ∨ s.form = none) : keptStar u s = [] := by
  unfold keptStar
  split
  · rename_i e
    obtain ⟨f, hf, e⟩ := Option.bind_eq_some_iff.1 e
    rcases h with h | h
    · rw [(F.forms s h f hf).1] at e; cases e
    · rw [h] at hf; cases hf
  · rfl
theorem no_star' (F : FlowRun P) (u) (p : ℕ) : keptStar u (step P p) = [] := by
  refine no_star F u ?_
  by_cases c : p < P.steps.val.length
  · exact .inl (step_mem c)
  · exact .inr (by rw [step, getElem!_neg P.steps.val p c]; rfl)
theorem places_fine (C : Core x) (A : At x (x.done + 1) x.done) (hd : x.done < rounds x.plan) :
    Fine (x.toParty.round k) fun b => ∃ h l, b.2 = { x.toParty with mem := { x.mem with handed := h }, lists := l } := by
  obtain ⟨R, F, -⟩ := id C
  have mem {p : ℕ} := R.plain.1.mem_places (r := x.done + 1) (by omega) hd (p := p)
  unfold Party.round
  refine .need ⟨fun p hp _ f hf w hw => ?_, by simp [A.mems.stars]⟩ ?_
  · obtain ⟨hp, ro⟩ := mem.1 hp
    have ⟨_, _, _, _, _, _, _, _, _, _, pa, _, _, _, _, S, _⟩ := R.plain.1.steps p hp
    refine there A.mems A.waits ((F.forms _ (step_mem hp) f hf).2 w hw) (Nat.le_of_lt_succ ?_)
    rw [Nat.succ_eq_add_one, ← ro]
    rcases List.mem_append.1 hw with hw | hw
    · exact (S f hf).2.2 w hw
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
      exact (pa.2 a ha).2.2.2.2.2
  dsimp only
  split
  · exact .pure ⟨_, _, rfl⟩
  refine (Fine.any _).bind fun _ _ => ?_
  split
  swap
  · exact .dry
  have : x.mem.stars ++ (x.mine.map (step x.plan)).flatMap (keptStar x.mem.points) ++ packedStars x.plan x.mem (x.done + 1) = x.mem.stars := by
    simp [packedStars, List.flatMap_map, no_star' F]
  rw [this]
  exact .pure ⟨_, _, rfl⟩
theorem lives_next {w d : ℕ} (h : Lives P w (d + 1)) : Lives P w d := fun c a b e => (Nat.lt_succ_self d).trans (h c a b e)
theorem tail_fine (C : Core x) (A : At x (x.done + 1) x.done) :
    Fine (x.tail aes k) fun b => Along x b.2 ∧ At b.2 (x.done + 1) (x.done + 1) := by
  obtain ⟨R, F, -⟩ := id C
  unfold Online.tail
  cases e : verdictIn x.plan (x.done + 1) with
  | none =>
    refine .pure ⟨⟨rfl, rfl, rfl⟩, ⟨A.mems.wires, fun w a b => A.mems.masks w a (lives_next b), A.mems.publics, A.mems.bits, A.mems.stars⟩,
      A.waits, A.due.congr fun z hz => and_congr_right fun _ => ?_, A.names, A.coins⟩
    have := verdict_none e hz.1
    dsimp only at *
    omega
  | some c =>
    obtain ⟨hc, ev, one⟩ := verdict_some F e
    have T := F.checks.2.2 _ (check_mem hc)
    have g := grows_drawn (P := x.plan) (m := x.mem) aes k x.names[(checkOf x.plan c).«name».val]!
      (Among x.plan .RunBlind (checkOf x.plan c).«name».val (checkOf x.plan c).regions.1.val (checkOf x.plan c).regions.2.val)
    have M := A.mems.grows g
    dsimp only [Option.elim]
    unfold Online.judge
    refine .need ⟨?_, ?_, fun a ha => ?_⟩ ((Fine.any _).bind fun _ _ => (Fine.any _).bind fun _ _ => .pure ⟨⟨rfl, rfl, rfl⟩, ?_⟩)
    · obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ T.1
      obtain ⟨G, -, -, -, g2, -, g4⟩ := (T.2 f hf).blinds _ List.mem_cons_self
      exact g4 ▸ A.names _ (g2.trans_le (R.checks _ (check_mem hc)).2.2.1)
    · refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ?_ List.pairwise_lt_range fun i => ?_
      · refine List.pairwise_map.2 (((List.pairwise_map.1 A.due.sorted).filter _).imp_of_mem fun a b q => ?_)
        have := (List.mem_filter.1 a).2
        have := (List.mem_filter.1 b).2
        simp only [Lex, key, decide_eq_true_eq] at *
        omega
      · have := A.due.keys (c, i)
        simp only [List.mem_map, key, Prod.mk.injEq, List.mem_filter, decide_eq_true_eq, List.mem_range, List.length_map, and_assoc] at this ⊢
        rw [this]
        refine ⟨fun q => q.1.2, fun q => ⟨⟨hc, q⟩, ?_⟩⟩
        have := (IsRing.inTime (z := (c, i)) ⟨hc, q⟩ F).weighed.2
        simp only [Open] at *
        omega
    · replace ha : a ∈ x.pending ∧ a.check = c := by simpa using ha
      obtain ⟨ha, rfl⟩ := ha
      have z := (A.due.has ha).1
      have I : InTime x.plan (checkOf x.plan a.check) (a.folds x.plan) := z.inTime F
      have pl : Placed x.plan (a.folds x.plan) := z.placed R
      have := I.weighed.2
      refine ⟨by rw [A.due.level a ha]; omega, fun b hb => ?_, fun w hw => ?_⟩
      · obtain ⟨u, hu, t⟩ := open_there M R.plain.1 (pl.last b hb).1 (pl.last b hb).2.1 (by have := (I.last b hb).2.2.2; omega)
        rwa [Check.shownAt, show _ = some u from hu]
      · obtain ⟨G, i, e, h⟩ := I.blinds w hw
        exact (drawn_at aes k _ e h).there
    · have keep {w} (h : Lives x.plan w (x.done + 1)) : ¬ ((checkOf x.plan c).wires.1.val ≤ w ∧ w < (checkOf x.plan c).wires.2.val) :=
        fun q => by have := h _ (check_mem hc) q.1 q.2; omega
      refine ⟨⟨fun w a b => ?_, fun w a b t => ?_, M.publics, ⟨fun w r t => ?_, M.bits.publics⟩, M.stars⟩,
        A.waits.more fun w a t => ?_, ⟨?_, fun z => ?_, fun a ha => A.due.level a (List.mem_of_mem_filter ha)⟩, A.names, A.coins⟩
      · dsimp only
        rw [if_neg (keep (a.2.2 _))]; exact M.wires w a b
      · dsimp only
        rw [if_neg (keep b)]; exact M.masks w a (lives_next b) t
      · dsimp only at t ⊢
        split at t
        · exact absurd rfl t
        · rw [if_neg ‹_›]; exact M.bits.points w r t
      · dsimp only
        rw [if_neg (keep (a.2.2 _))]; exact g.points w t
      · exact List.pairwise_map.2 ((List.pairwise_map.1 A.due.sorted).filter _)
      · have := A.due.keys z
        have q : z ∈ (x.pending.filter (·.check ≠ c)).map key ↔ z ∈ x.pending.map key ∧ z.1 ≠ c := by
          simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
          exact ⟨fun ⟨a, h, e⟩ => ⟨⟨a, h.1, e⟩, e ▸ h.2⟩, fun ⟨⟨a, h, e⟩, n⟩ => ⟨a, ⟨h, by rwa [← e] at n⟩, e⟩⟩
        rw [q, this, and_assoc]
        refine and_congr_right fun hz => ?_
        have := one z.1 hz.1
        have : z.1 = c → (checkOf x.plan z.1).verdict.val = x.done + 1 := fun e => e ▸ ev
        simp only [Open]
        omega

theorem send_fine (G : Good x) : Fine (x.send aes k) fun a => Good a.2 := by
  have C := G.1
  unfold Online.send Online.message
  refine .map (Fine.mono (Q := fun a => Core a.2 ∧ ∀ u, a.1 = .ok u → Good a.2) ?_ fun a t => good_ends t.1 t.2)
  split
  · exact .pure ⟨C, by simp⟩
  rename_i n
  have hd : x.done < rounds x.plan := lt_of_le_of_ne C.2.2.2 fun e => n (.inr e)
  rw [if_neg fun s => by have := G.2; rw [s] at this; exact this]
  refine (ready_fine G).bind ?_
  rintro ⟨_ | u, y⟩ ⟨al, A⟩
  · exact .pure ⟨al.core C, by simp⟩
  have C' := al.core C
  replace A := A rfl
  obtain ⟨e1, -, e3⟩ := id al
  dsimp only at A e1 e3 ⊢
  rw [← e3] at A
  rw [← e1, ← e3] at hd
  unfold Online.round
  refine (places_fine C' A hd).bind ?_
  rintro ⟨_ | out, _⟩ ⟨h, l, rfl⟩
  · exact .pure ⟨C', by simp⟩
  refine (tail_fine (x := { y with mem := { y.mem with handed := h }, lists := l }) C'
    ⟨A.mems.grows (grows_rest _ h), A.waits, A.due, A.names, A.coins⟩).bind fun b ⟨a, B⟩ => .pure ?_
  obtain ⟨s, e⟩ : ∃ s, (b.2.toParty.seal k (out ++ b.1)).2 = { b.2.toParty with sum := s } := by
    unfold Party.seal; dsimp only; split <;> exact ⟨_, rfl⟩
  dsimp only
  rw [e]
  refine ⟨a.core C', fun _ _ => ⟨a.core C', ?_⟩⟩
  obtain ⟨f1, -, f3⟩ := a
  dsimp only at f1 f3 B ⊢
  rw [← f3] at B
  exact ⟨by rw [f1, f3]; exact hd, B.mems, B.waits, B.due, B.names, B.coins⟩

end Refine.SeedEngine.Batch.Proof.SafeRun
