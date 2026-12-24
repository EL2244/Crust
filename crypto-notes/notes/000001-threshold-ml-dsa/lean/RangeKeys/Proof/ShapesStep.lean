import RangeKeys.Proof.ShapesBase
/-! # One step of a party, at its own shape and at the largest -/
noncomputable section
namespace RangeKeys.Shapes
open Common Common.Hop ShortLived RangeKeys.Lists Classical Finset Function
variable {G : Setting} {Y : Pool G} {sh : Fin G.U → Shape G} {κ : Fin G.U} {x : Party G → Lot G → Dig} {a : Rho × Mat}
  {t : Book (small Y sh κ)} {b : Book (list Y κ).on} {s : RangeKeys.State (small Y sh κ)} {c : RangeKeys.State (list Y κ).on}
  {n n' : Notes G} {l : Party G}

/-- The two tables agree on the lots of the session, and `x` holds the digests of honest dealers. -/
structure Match (a : Rho × Mat) (κ : Fin G.U) (t : Book (small Y sh κ)) (b : Book (list Y κ).on) (x : Party G → Lot G → Dig) : Prop where
  H : t.H = b.H
  cm : ∀ i u op, t.cm (κ, i, u) op = b.cm (κ, i, (sh κ).lift u) op
  co : ∀ i u, t.co (κ, i, u) = let y := b.co (κ, i, (sh κ).lift u); ⟨y.x, y.op, y.coef⟩
  ext : ∀ i, x i = if i ∈ (list Y κ).bad then 0 else fun u => (b.seal a.2 (κ, i, u)).1
namespace Match
variable (M : Match a κ t b x)
include M
theorem share (i u j) : (t.co (κ, i, u)).share j = (b.co (κ, i, (sh κ).lift u)).share j := by rw [M.co]; rfl
theorem sealed (i u) : t.seal a.2 (κ, i, u) = b.seal a.2 (κ, i, (sh κ).lift u) := by
  simp only [Book.seal, M.co, M.cm, content, (sh κ).lift_kind]
theorem part (π : Plan (small Y sh κ)) (u) (h : ∀ v ∈ u, v < π.size) (j i) : t.part κ π u j i = b.part κ (widePlan x π) u j i := by
  simp only [Book.part, M.share]; rw [wide_place (x := x) π u h i]
theorem pads (π : Plan (small Y sh κ)) (u) (h : ∀ v ∈ u, v < π.size) (ops) :
    eval (t.val a.2) (pads κ π u ops) = eval (b.val a.2) (pads κ (widePlan x π) u ops) := by
  simp only [RangeKeys.pads, eval_bind, eval_each, eval_call, eval_pure, Book.val, wide_place π u h]
  simp only [widePlan, wide_cm, ← M.cm]; rfl
theorem hashes {α : Type} (p : Prog Bytes (fun _ => Out) α) :
    eval (t.val a.2) (p.via needHash) = eval (b.val a.2) (p.via needHash) := by
  rw [eval_via, eval_via]; congr 1; funext y; exact congrFun M.H y
theorem digest (pk m) : eval (t.val a.2) (digest needHash pk m) = eval (b.val a.2) (digest needHash pk m) := by
  simp only [Common.digest, eval_bind, eval_pure, needHash, eval_call, Book.val, M.H]
theorem challenge (mu w) : eval (t.val a.2) (challengeOf needHash mu w) = eval (b.val a.2) (challengeOf needHash mu w) := by
  simp only [challengeOf, eval_bind, eval_pure, needHash, eval_call, Book.val, M.H]
end Match

structure Tidy (p : Process (small Y sh κ)) (D : Party G → Prop) : Prop where
  got : ∀ i ∉ (list Y κ).bad, p.got i ≠ none → D i
  deal : ∀ d, p.deal = some d → ∀ i ∈ d.counted, i ∉ (list Y κ).bad → D i
  req : ∀ v, p.req v ≠ none → ∃ π, p.plan = some π ∧ v < π.size
  known : ∀ u, p.known u ≠ none → u < (sh κ).L
structure Beside (x : Party G → Lot G → Dig) (s : RangeKeys.State (small Y sh κ)) (c : RangeKeys.State (list Y κ).on) (n : Notes G) :
    Prop where
  dealt : c.dealt κ = s.dealt κ
  proc : ∀ l, c.proc κ l = wideProc x (s.proc κ l)
  tidy : ∀ l, Tidy (s.proc κ l) (s.dealt κ)
  dig : ∀ i, i ∈ (list Y κ).bad ∨ s.dealt κ i → n.1 κ i = x i
  size : ∀ l, n.2 κ l = (s.proc κ l).plan.elim 0 Plan.size
theorem Beside.put (A : Beside x s c n) {p} {p'} (e : p' = wideProc x p) (h : Tidy p (s.dealt κ)) (e1 : n'.1 κ = n.1 κ)
    (e2 : n'.2 κ = update (n.2 κ) l (p.plan.elim 0 Plan.size)) : Beside x (s.put κ l p) (c.put κ l p') n' := by
  refine ⟨A.dealt, fun j => ?_, fun j => ?_, fun i hi => e1 ▸ A.dig i hi, fun j => ?_⟩ <;> simp only [put_proc, true_and]
  · split; exacts [e, A.proc j]
  · split; exacts [h, A.tidy j]
  · rw [e2]; split
    · subst j; exact update_self ..
    · rw [update_of_ne ‹_›]; exact A.size j
theorem Beside.keep (A : Beside x s c n) {p} {p'} (e : p' = wideProc x p) (h : Tidy p (s.dealt κ)) (q : p.plan = (s.proc κ l).plan) :
    Beside x (s.put κ l p) (c.put κ l p') n := A.put e h rfl (by rw [q, ← A.size, update_eq_self])
theorem Beside.deal (A : Beside x s c n) {d : Deal (small Y sh κ)} (h : ∀ i ∈ d.counted, i ∉ (list Y κ).bad → s.dealt κ i) :
    wideDeal (n.1 κ) d = wideDeal x d := wideDeal_congr fun i hi => A.dig i (or_iff_not_imp_left.2 (h i hi))
/-- The two steps give the same reply, keep the relation and vouch for the same strings. -/
def Goes (x : Party G → Lot G → Dig) (s : RangeKeys.State (small Y sh κ)) (c : RangeKeys.State (list Y κ).on) (n : Notes G) (l : Party G)
    (y : Ask (small Y sh κ)) (r : Option y.Value × RangeKeys.State (small Y sh κ))
    (r' : Option (wideAsk n l y).Value × RangeKeys.State (list Y κ).on) : Prop :=
  r.1 = r'.1.map (narrow n l y) ∧ Beside x r.2 r'.2 (r'.1.elim n (noteAsk n l y)) ∧
    ∃ new, r.2.vouched = new ++ s.vouched ∧ r'.2.vouched = new ++ c.vouched
theorem Beside.refuse (A : Beside x s c n) (y) : Goes x s c n l y (none, s) (none, c) := ⟨rfl, A, [], rfl, rfl⟩
theorem Beside.size_of (A : Beside x s c n) {π v r} (h : s.HoldsRequest κ l π v r) : v < π.size := by
  obtain ⟨π', e, k⟩ := (A.tidy l).req v (h.2.1 ▸ Option.some_ne_none _)
  obtain rfl := Option.some.inj (e.symm.trans h.1); exact k
theorem respond_eq (M : Match a κ t b x) (A : Beside x s c n) {π : Plan (small Y sh κ)} {v} (hv : v < π.size) (ch) :
    (eval (t.val a.2) (respond s κ l π v ch)).1 = (eval (b.val a.2) (respond c κ l (widePlan x π) v ch)).1 ∧
      (eval (t.val a.2) (respond s κ l π v ch)).2 = s ∧ (eval (b.val a.2) (respond c κ l (widePlan x π) v ch)).2 = c := by
  have le : v ≤ (sh κ).L := hv.le.trans (min_le_left ..)
  simp only [respond, A.proc l, load_eq (A.tidy l).known le]
  split
  · refine ⟨?_, rfl, rfl⟩
    simp only [eval_map, eval_call, Book.val, M.part π (some v) (by simpa using hv), M.part π none (by simp)]; rfl
  · exact ⟨rfl, rfl, rfl⟩

theorem step (M : Match a κ t b x) (A : Beside x s c n) (hl : l ∉ (list Y κ).bad) (y : Ask (small Y sh κ)) :
    Goes x s c n l y (stepAt t a s κ l y) (stepAt b a c κ l (wideAsk n l y)) := by
  have T := A.tidy l
  cases y with
  | deal =>
    simp only [stepAt, act, wideAsk, A.dealt]; split
    · exact A.refuse _
    · simp only [eval_bind, eval_each, eval_call, eval_pure, Book.val]
      refine ⟨congrArg some (Prod.ext (funext fun u => M.sealed ..) (funext fun u => funext fun j => ?_)),
        ⟨by simp only [update_self], A.proc, fun j => ?_, fun i hi => ?_, A.size⟩, [], rfl, rfl⟩
      · simp only [narrow, comp, M.share]
      · have up (i) (h : s.dealt κ i) : update s.dealt κ (update (s.dealt κ) l True) κ i := by
          rw [update_self]; by_cases e : i = l; exacts [e ▸ by simp, by rwa [update_of_ne e]]
        have k := A.tidy j
        exact ⟨fun i h1 h2 => up i (k.got i h1 h2), fun d h0 i h1 h2 => up i (k.deal d h0 i h1 h2), k.req, k.known⟩
      · simp only [Option.elim, noteAsk, update_self] at hi ⊢
        by_cases e : i = l
        · subst e; rw [update_self, M.ext, if_neg hl]
        · rw [update_of_ne e] at hi ⊢; exact A.dig i hi
  | take i =>
    simp only [stepAt, act, wideAsk, A.dealt, A.proc l, wideProc, Option.map_eq_none_iff]; split
    · rename_i q
      simp only [eval_bind, eval_each, eval_call, eval_pure, Book.val]
      refine ⟨rfl, A.keep ?_ ⟨fun j h1 h2 => ?_, T.deal, T.req, T.known⟩ rfl, [], rfl, rfl⟩
      · simp only [wideProc, Process.mk.injEq, and_true]
        funext j; by_cases e : j = i
        · subst e; simp only [update_self, Option.map_some, Option.some.injEq]
          funext u; rw [M.ext, if_neg q.1]
          by_cases z : ∃ v, (sh κ).lift v = u
          · obtain ⟨v, rfl⟩ := z; rw [(sh κ).lift_inj.extend_apply, M.sealed]
          · rw [extend_apply' _ _ _ z]
        · simp only [update_of_ne e]
      · by_cases e : j = i
        · exact e ▸ q.2.1
        · exact T.got j h1 (by simpa only [update_of_ne e] using h2)
    · exact A.refuse _
  | give i cm =>
    simp only [stepAt, act, wideAsk, A.proc l, wideProc, Option.map_eq_none_iff, eval_pure]; split
    · rename_i q
      refine ⟨rfl, A.keep ?_ ⟨fun j h1 h2 => ?_, T.deal, T.req, T.known⟩ rfl, [], rfl, rfl⟩
      · simp only [wideProc, Process.mk.injEq, and_true]
        funext j; by_cases e : j = i
        · subst e; simp only [update_self, Option.map_some, M.ext j, if_pos q.1]
        · simp only [update_of_ne e]
      · have e : j ≠ i := fun e => h1 (e ▸ q.1)
        exact T.got j h1 (by simpa only [update_of_ne e] using h2)
    · exact A.refuse _
  | echoDeal d =>
    have test : (∀ i ∈ d.counted, (c.proc κ l).got i = some ((wideDeal (n.1 κ) d).cm i)) ↔
        ∀ i ∈ d.counted, (s.proc κ l).got i = some (d.cm i) := forall₂_congr fun i hi => by
      rw [A.proc l]; simp only [wideProc, wideDeal, if_pos hi]
      cases e : (s.proc κ l).got i with
      | none => simp
      | some u =>
        rw [A.dig i (or_iff_not_imp_left.2 fun z => T.got i z (e ▸ Option.some_ne_none _))]
        simp only [Option.map_some, Option.some.injEq]
        exact ⟨(sh κ).extend_inj, fun z => z ▸ rfl⟩
    have none_iff : (c.proc κ l).deal = none ↔ (s.proc κ l).deal = none := by rw [A.proc l]; exact Option.map_eq_none_iff
    simp only [stepAt, act, wideAsk, eval_pure]
    by_cases q : (s.proc κ l).deal = none ∧ d.Ok ∧ ∀ i ∈ d.counted, (s.proc κ l).got i = some (d.cm i)
    · rw [if_pos q, if_pos ⟨none_iff.2 q.1, (wide_ok d).2 q.2.1, test.2 q.2.2⟩]
      have D (i) (hi : i ∈ d.counted) (h : i ∉ (list Y κ).bad) := T.got i h (q.2.2 i hi ▸ Option.some_ne_none _)
      refine ⟨rfl, A.keep ?_ ⟨T.got, fun d' e => Option.some.inj e ▸ D, T.req, T.known⟩ rfl, [], rfl, rfl⟩
      rw [A.proc l, A.deal D]; rfl
    · rw [if_neg q, if_neg fun z => q ⟨none_iff.1 z.1, (wide_ok d).1 z.2.1, test.1 z.2.2⟩]; exact A.refuse _
  | spares =>
    simp only [stepAt, act, wideAsk, A.proc l, wideProc]
    cases (s.proc κ l).deal with
    | none => exact A.refuse _
    | some d =>
      simp only [Option.map_some, holdsDeal_iff A.proc]; split
      · simp only [eval_bind, eval_each, eval_pure, eval_ite, eval_call, Book.val]
        refine ⟨congrArg some (funext fun i => funext fun u => ?_), A, [], rfl, rfl⟩
        simp only [narrow, comp, wide_spare, M.co i u]; rfl
      · exact A.refuse _
  | echoPlan π =>
    have none_iff : (c.proc κ l).plan = none ↔ (s.proc κ l).plan = none := by rw [A.proc l]; exact Option.map_eq_none_iff
    have held : c.HoldsDeal κ l (wideDeal (n.1 κ) π.deal) → s.HoldsDeal κ l π.deal := fun z => by
      have k := z.1
      rw [A.proc l] at k
      obtain ⟨d, e, e'⟩ := Option.map_eq_some_iff.1 k
      obtain rfl := wideDeal_inj e'
      exact (holdsDeal_iff A.proc ..).1 (e' ▸ z)
    simp only [stepAt, act, wideAsk, eval_pure]
    by_cases q : (s.proc κ l).plan = none ∧ s.HoldsDeal κ l π.deal ∧ π.Ok
    · have e := A.deal (T.deal _ q.2.1.1)
      rw [if_pos q, if_pos ⟨none_iff.2 q.1, by show c.HoldsDeal κ l (wideDeal _ _); rw [e]; exact (holdsDeal_iff A.proc ..).2 q.2.1, q.2.2⟩]
      refine ⟨rfl, A.put ?_ ⟨T.got, T.deal, fun v h => ?_, T.known⟩ rfl (update_self ..), [], rfl, rfl⟩
      · rw [A.proc l, widePlan, e]; rfl
      · obtain ⟨_, z, -⟩ := T.req v h; cases q.1.symm.trans z
    · rw [if_neg q, if_neg fun z => q ⟨none_iff.1 z.1, held z.2.1, z.2.2⟩]; exact A.refuse _
  | openKey =>
    simp only [stepAt, act, wideAsk, A.proc l, wideProc]
    cases (s.proc κ l).plan with
    | none => exact A.refuse _
    | some π =>
      simp only [Option.map_some, holdsPlan_iff A.proc]; split
      · refine ⟨?_, A, [], rfl, rfl⟩
        simp only [eval_map, eval_call, Book.val, Option.map_none, M.part π none (by simp)]; rfl
      · exact A.refuse _
  | vouch ops terms =>
    simp only [stepAt, act, wideAsk, A.proc l, wideProc]
    cases e : (s.proc κ l).plan with
    | none => exact A.refuse _
    | some π =>
      simp only [Option.map_some, holdsPlan_iff A.proc]; split
      · simp only [eval_bind, eval_pure, M.pads π none (by simp)]
        cases eval (b.val a.2) (pads κ (widePlan x π) none ops) with
        | none => exact A.refuse _
        | some pad =>
          have k := A.keep (l := l) (p := { s.proc κ l with t := some (π.sum - pad.1) }) rfl ⟨T.got, T.deal, T.req, T.known⟩ rfl
          simp only [wideProc, e, Option.map_some] at k
          exact ⟨rfl, ⟨k.dealt, k.proc, k.tidy, k.dig, k.size⟩, [_], rfl, rfl⟩
      · exact A.refuse _
  | request v msg sum =>
    simp only [stepAt, act, wideAsk, A.proc l, wideProc, A.size l]
    cases e : (s.proc κ l).plan with
    | none => exact A.refuse _
    | some π =>
      cases e' : (s.proc κ l).t with
      | none => exact A.refuse _
      | some k =>
        simp only [Option.map_some, Option.elim_some, Option.map_eq_none_iff]
        by_cases q : v < π.size
        · simp only [q, if_true, q.trans_le (size_le (x := x) π), true_and]; split
          · simp only [eval_bind, eval_pure, M.digest]
            refine ⟨rfl, A.keep ?_ ⟨T.got, T.deal, fun u h => ?_, T.known⟩ e.symm, [], rfl, rfl⟩
            · simp only [wideProc, Process.mk.injEq, and_true, true_and, Option.map_some]
              funext u; by_cases z : u = v
              · subst z; simp only [update_self]; rfl
              · simp only [update_of_ne z]
            · by_cases z : u = v
              · exact ⟨π, rfl, z ▸ q⟩
              · exact e ▸ T.req u (by simpa only [update_of_ne z] using h)
          · exact A.refuse _
        · have : ¬ G.L < (widePlan x π).size := not_lt.2 (min_le_left ..)
          simp only [q, if_false, this, false_and]; exact A.refuse _
  | «open» v =>
    simp only [stepAt, act, wideAsk, A.proc l, wideProc]
    cases (s.proc κ l).plan with
    | none => exact A.refuse _
    | some π =>
      cases (s.proc κ l).req v with
      | none => exact A.refuse _
      | some r =>
        simp only [Option.map_some, holdsRequest_iff A.proc]; split
        · refine ⟨?_, A, [], rfl, rfl⟩
          simp only [eval_map, eval_call, Book.val, Option.map_some, M.part π (some v) (by simpa using A.size_of ‹_›)]; rfl
        · exact A.refuse _
  | answer v ops =>
    simp only [stepAt, act, wideAsk, A.proc l, wideProc]
    cases e : (s.proc κ l).plan with
    | none => exact A.refuse _
    | some π =>
      cases e' : (s.proc κ l).req v with
      | none => exact A.refuse _
      | some r =>
        simp only [Option.map_some, holdsRequest_iff A.proc]; split
        · have hv := A.size_of ‹_›
          have fin {s' c'} (B : Beside x s' c' n) (e1 : s'.vouched = s.vouched) (e2 : c'.vouched = c.vouched) (ch) :
              Goes x s c n l (.answer v ops) (eval (t.val a.2) (respond s' κ l π v ch))
                (eval (b.val a.2) (respond c' κ l (widePlan x π) v ch)) := by
            obtain ⟨r1, r2, r3⟩ := respond_eq (l := l) M B hv ch
            have key (p : Option (Vec 5 Fq) × RangeKeys.State (small Y sh κ)) (p' : Option (Vec 5 Fq) × RangeKeys.State (list Y κ).on)
                (r1 : p.1 = p'.1) (r2 : p.2 = s') (r3 : p'.2 = c') : Goes x s c n l (.answer v ops) p p' := by
              obtain ⟨o, _⟩ := p; obtain ⟨o', _⟩ := p'
              obtain rfl : o = o' := r1
              obtain rfl := r2; obtain rfl := r3
              cases o <;> exact ⟨rfl, B, [], e1, e2⟩
            exact key _ _ r1 r2 r3
          cases (s.proc κ l).known v with
          | some ch => exact fin A rfl rfl ch
          | none =>
            simp only [Option.elim_none, eval_bind, M.pads π (some v) (by simpa using hv)]
            cases eval (b.val a.2) (pads κ (widePlan x π) (some v) ops) with
            | none => exact A.refuse _
            | some pad =>
              simp only [Option.elim_some, eval_bind, M.challenge, wideReq]
              generalize (eval (b.val a.2) (challengeOf needHash r.mu (steered G.R a.2 (dec (r.sum - pad.2))))).2 = ch
              have T' : Tidy { s.proc κ l with known := update (s.proc κ l).known v (some ch) } (s.dealt κ) :=
                ⟨T.got, T.deal, T.req, fun u h => by
                  by_cases z : u = v
                  · exact z ▸ hv.trans_le (min_le_left ..)
                  · exact T.known u (by simpa only [update_of_ne z] using h)⟩
              have ld := load_eq (x := x) T'.known (Nat.zero_le _)
              have B := A.keep (l := l) rfl T' rfl
              simp only [wideProc, e, Option.map_some] at ld B
              simp only [ld]; split
              · exact fin B rfl rfl ch
              · exact A.refuse _
        · exact A.refuse _
end RangeKeys.Shapes
