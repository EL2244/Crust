import MoulinMajority.Sealed.Adaptive.Moves.Witness.Rounds
/-! # Runs that void the trust or the budget -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
open Classical Finset Common Common.Threshold
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α β : Type} {T : Site} {K : MoulinMajority.Kem} {o : Tables G} {i : Party G} {h x : Party G → Dig} {t : Task G} {y : List Bytes} {name : Bytes} {z : Both T K G}

/-! ## A start on an unstored part -/
theorem untrusted : Untrusted := fun G hG T K o S h x key name w ev ap home hn hw i mi => by
  have out : i ∉ (handed G key).parties := fun u => old_new u mi
  have st := step_open (h := h) (p := 1) (s := (opening T K S h x).state i) (v := 0) (κ := ⟨fun _ => none, G.members 1⟩) hG ev ap (.two key name w home hn hw) (mem_union_right _ mi) rfl rfl rfl rfl
    (fun _ _ u => (out u).elim) fun _ => ⟨rfl, rfl⟩
  rw [if_pos (show i ∈ (handed G key).receivers from mi), if_neg out] at st
  let c : Bid := .open 1 (encode (handedParts G (hashAt T K o x 0) name (hashAt T K o x 1) w)) 0 0 (some key)
  obtain ⟨u, s', e, a₁, a₂, a₃⟩ : ∃ u s', stepAt T K o i ((opening T K S h x).state i) (.inr c) = (u, s') ∧ u.word matches .nonce _ ∧ u.mark = none ∧ u.trusts = some (name, key) :=
    ⟨_, _, st, rfl, rfl, rfl⟩
  let w' : Board T K G := ⟨(opening T K S h x).log.add (.step i 0 (.inr c) u []), update (opening T K S h x).state i s', (opening T K S h x).shared⟩
  have r : ran o (tell T K i c) (opening T K S h x) = (u, w') := by rw [tell, ran_ask, answer_step, if_pos ⟨nofun, nofun⟩, e]; rfl
  have no (t r) : ¬ Ran (asRead w').log t r := fun ⟨_, _, _, _, _, _, m, e⟩ => by cases List.mem_singleton.1 m; rw [a₂] at e; cases e
  have up : fallen w' = ∅ := eq_empty_of_forall_notMem fun j m => by cases List.mem_singleton.1 (mem_fallen.1 m)
  refine ⟨u, w', mem_of_ran o r, a₁, ⟨fun ρ => by rw [read_fallen, up]; simp, fun t r v => (no t r v).elim⟩, ⟨?_, ?_⟩, fun v => ?_⟩
  · exact (Set.ncard_le_ncard (t := ∅) fun r u => u.elim fun _ v => (no _ r v).elim).trans (by simp)
  · exact (Set.ncard_le_ncard (t := ∅) fun r u => by obtain ⟨_, _, _, v⟩ := u; exact (no _ r v).elim).trans (by simp)
  · obtain ⟨_, _, _, _, _, m, -⟩ := v [] _ _ _ _ _ [] rfl _ a₃
    exact nomatch m

/-! ## A void lasts -/
theorem ran_finite {W : Gear G} (w : Log (layered W)) (P : Task G → Prop) : {rid | ∃ t, P t ∧ Ran w t rid}.Finite :=
  (w.events.filterMap fun | .step _ _ _ y _ => y.mark.map (·.2.1) | _ => none).finite_toSet.subset fun _ ⟨_, _, _, _, _, _, _, _, m, e⟩ =>
    List.mem_filterMap.2 ⟨_, m, congrArg (Option.map (·.2.1)) e⟩
theorem lasts : Lasts := fun G W g h => by
  refine ⟨fun l w e ⟨b, c, t⟩ => h ?_, fun o => ⟨fun f y m => ?_, fun a y m => ?_⟩⟩
  · have sub : g.log.events ⊆ w.events := e ▸ List.subset_append_right ..
    have ran {t r} : Ran g.log t r → Ran w t r := fun ⟨_, _, _, _, _, _, m, v⟩ => ⟨_, _, _, _, _, _, sub m, v⟩
    refine ⟨⟨fun ρ => le_trans (card_le_card (inter_subset_inter_left fun j m => ?_)) (b.1 ρ), fun t r v => ?_⟩, ⟨le_trans (Set.ncard_le_ncard (by exact fun _ ⟨_, v⟩ => ⟨_, ran v⟩) ?_) c.1,
      le_trans (Set.ncard_le_ncard (by exact fun _ ⟨_, _, _, v⟩ => ⟨_, _, _, ran v⟩) ?_) c.2⟩, fun k i run x y n k' d => t (l ++ k) i run x y n k' (by rw [e, d, List.append_assoc])⟩
    · exact mem_filter.2 ⟨mem_univ _, sub (mem_filter.1 m).2⟩
    · obtain ⟨j, m, up, nd⟩ := b.2 t r (ran v)
      refine ⟨j, m, fun u => up (sub u), nd.sublist ?_⟩
      rw [ages, ages, e]; exact (List.sublist_append_right ..).filterMap _
    · exact (ran_finite w fun _ => True).subset fun _ ⟨_, v⟩ => ⟨_, trivial, v⟩
    · exact (ran_finite w fun _ => True).subset fun _ ⟨_, _, _, v⟩ => ⟨_, trivial, v⟩
  · rw [forged, Hop.fixed_bind] at m
    obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain rfl := (PMF.mem_support_pure_iff ..).1 m
    exact fun u => h ⟨u.2.2.2.1, u.2.2.2.2.1, u.2.2.2.2.2.2⟩
  · rw [exposed, Hop.fixed_bind] at m
    obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain rfl := (PMF.mem_support_pure_iff ..).1 m
    exact fun u => h ⟨u.2.1, u.2.2.1, u.2.2.2.2⟩

/-! ## The number of steps -/
variable (o) in
/-- While no machine has fallen, p adds n steps and no fall. -/
def Adds (n : ℕ) (p : Net T K G α) : Prop := ∀ w, (∀ i, ¬ w.log.Corrupt i) → (∀ i, ¬ (ran o p w).2.log.Corrupt i) ∧ (ran o p w).2.log.events.length = w.log.events.length + n
theorem Adds.bind {m n k} {p : Net T K G α} {f : α → Net T K G β} (a : Adds o m p) (b : ∀ u, Adds o n (f u)) (e : k = m + n := by omega) : Adds o k (p >>= f) := fun w c => by
  rw [ran_bind]; exact ⟨(b _ _ (a w c).1).1, by rw [(b _ _ (a w c).1).2, (a w c).2, e, Nat.add_assoc]⟩
theorem adds_pure (a : α) : Adds (T := T) (K := K) o 0 (pure a) := fun _ c => ⟨c, rfl⟩
theorem adds_look (p : Octets G α) : Adds o 0 (look T K p) := fun w c => by rw [ran_look]; exact ⟨c, rfl⟩
theorem adds_each {n : ℕ} {f : Fin n → Net T K G α} {k : Fin n → ℕ} (a : ∀ j, Adds o (k j) (f j)) : Adds o (∑ j, k j) (each n f) := by
  induction n with
  | zero => exact adds_pure _
  | succ n ih => rw [each_succ]; exact (a 0).bind (fun _ => (ih fun j => a j.succ).bind (fun _ => adds_pure _) rfl) (Fin.sum_univ_succ _)
theorem adds_toEach (s : Finset (Party G)) (b) : Adds o #s (toEach T K s b) := by
  rw [show #s = ∑ j : Party G, if j ∈ s then 1 else 0 by simp]
  refine adds_each fun j => ?_
  split_ifs
  · intro w c
    rw [tell, ran_ask, answer_step, if_pos ⟨c j, nofun⟩]
    exact ⟨fun k m => (List.mem_cons.1 m).elim nofun (c k), rfl⟩
  · exact adds_pure _
theorem adds_cohort (ρ) : Adds o 0 (cohortOf T K ρ) :=
  Adds.bind (m := ∑ _j : Party G, 0) (adds_each fun j w c => by rw [ran_ask, Model.answer, if_pos nofun]; exact ⟨c, rfl⟩) (n := 0) (fun _ => (adds_look _).bind fun _ => adds_pure _) (by simp)
theorem adds_greeting (p w) : Adds o #(everyone t) (greeting T K p t y w) := by
  have all {γ} (f : γ → Octets G Stream) (l : List γ) : Adds (T := T) (K := K) o 0 (l.mapM fun a => (·.read 0 64) <$> look T K (f a)) := by
    induction l with
    | nil => exact adds_pure _
    | cons a l ih => rw [List.mapM_cons]; exact Adds.bind (m := 0) (n := 0) ((adds_look _).bind fun _ => adds_pure _) fun _ => ih.bind fun _ => adds_pure _
  exact (adds_look _).bind (n := #(everyone t)) fun _ => Adds.bind (m := 0) (n := #(everyone t)) ((all _ _).bind fun _ => adds_pure _) fun _ =>
    (adds_look _).bind (n := #(everyone t)) fun _ => (adds_toEach _ _).bind fun _ => adds_pure _

/-! ## The first reply at each table -/
theorem cohort_at (sh : z.w.shared = keysOf K x) (ρ) : runs o (cohortOf T K ρ) z = (hashAt T K o x ρ, z) := by
  have one (j : Party G) : runs o (.ask (.ideal none j) fun y => .ret (y.getD []) : Net T K G Bytes) z = (keysOf K x j, z) := by
    have : ran o ((.ask (.ideal none j) fun y => .ret (y.getD []) : Net T K G Bytes).serve (acting T K) z.d) z.w = ((keysOf K x j, z.d), z.w) := by
      refine (ran_ask o (.ideal none j) (fun y => .ret (y.getD [], z.d)) z.w).trans ?_
      rw [Model.answer, if_pos nofun, ← sh]; rfl
    unfold runs; rw [this]
  rw [cohortOf, runs_then o (runs_each o one), runs_map]
  erw [runs_look]
  rw [hashAt, lead_hash]; rfl
theorem greet_any {a : (x : Wish G) → x.Ans} (hG : Ready G) (hp : Parts T K o x t y name) (hh : Hashes o a) {s : Seat G} (ht : s.proc.t = t) (hy : s.proc.parts = y) (lv : s.proc.live) (dp : s.proc.depth = 0)
    {ν cts list own} (c₁ : (gear K G).cts (bare t) i own = some cts) (c₃ : list i = list.row.getD ((placed t (everyone t)).idxOf i) 0) (c₄ : list i = lead o 64 (xofIn "private" [own]))
    (c₅ : own.length < 2 ^ 64) (c₆ : ν i = s.proc.nonce) : ∃ w s', eval a (s.take (gear K G) i [] (.greet ν cts list own)) = some (w, s', none) ∧ s'.proc.depth ≠ 0 ∧ s'.proc.t = t ∧
      s'.proc.rid = lead o 64 (hashIn "rid" (y ++ ((placed t (everyone t)).map ν).map List.ofFn)) := by
  obtain ⟨k, short⟩ := parts_short hG hp
  have nb : ¬ s.proc.t matches .batch .. := by rw [ht]; obtain rfl | ⟨_, -, rfl⟩ := k <;> exact Bool.false_ne_true
  subst ht hy
  unfold Seat.take; dsimp only
  rw [if_pos ⟨lv, dp, nb, c₁, c₃.symm⟩, Seat.greet, eval_bind, eval_wish, hh.cts _ c₅, if_neg (by simp [c₄, c₆]), eval_bind, eval_old,
    hh.rid _ _ _ short.1 short.2.1 short.2.2 ((List.length_map ..).trans_le ((places_le hG k).1.trans_le (places_le hG k).2.1)), eval_bind, eval_bind, eval_bind, eval_pure]
  refine ⟨_, _, rfl, ?_, rfl, rfl⟩
  rw [Proc.depth, if_pos]
  · exact Nat.succ_ne_zero _
  simp only [eval_via, dealt, eval_bind, eval_pure, Option.isSome_some]
theorem greeting_runs (hG : Ready G) (hp : Parts T K o x t y name) (tk : z.Taken) {p} {w : Words G} {ν : Party G → Dig} (hw : ∀ i ∈ everyone t, (w i).word = .nonce (ν i))
    (hs : ∀ i ∈ everyone t, (z.held i).2.armed = [] ∧ ∃ s ∈ (z.held i).2.procs p, s.proc.t = t ∧ s.proc.parts = y ∧ s.proc.live ∧ s.proc.depth = 0 ∧ s.proc.age = 0 ∧ s.proc.nonce = ν i) :
    ∃ r z' b d, runs o (greeting T K p t y w) z = (r, z') ∧ Went (everyone t) b r.2 d z z' ∧ ∀ i ∈ everyone t, (r.2 i).trusts = none ∧
      (r.2 i).mark = some (t, lead o 64 (hashIn "rid" (y ++ ((placed t (everyone t)).map ν).map List.ofFn)), 0) ∧ (d i).2.armed = [] ∧ ∀ q ≠ p, (d i).2.procs q = (z.held i).2.procs q := by
  have k := (parts_short hG hp).1
  obtain ⟨len, -, -, mem⟩ := places_le hG k
  let l := placed t (everyone t)
  let own (i : Party G) : Bytes := (fieldsAt t 0).flatMap fun f => (f.sources t i).flatMap fun j => List.ofFn (sentTo t w i j)
  let row := l.map fun i => lead o 64 (xofIn "private" [own i])
  let common := (l.map fun j => List.ofFn (ν j)).flatten
  let b (i : Party G) : Bid := .feed p (.reply (le 4 common.length ++ common ++ own i ++ row.flatMap List.ofFn))
  have eu : (l.map fun i => bytesIn (w i)) = l.map fun j => List.ofFn (ν j) := List.map_congr_left fun j m => by rw [bytesIn, hw j ((mem j).1 m)]
  have rows (l : List (Party G)) : runs o (l.mapM fun i => (·.read 0 64) <$> look T K (fn (xofIn "private" [own i]))) z = (l.map fun i => List.ofFn (lead o 64 (xofIn "private" [own i])), z) := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.mapM_cons, runs_bind, runs_map, runs_look, runs_then o ih, List.map_cons, ← lead_read]; rfl
  let Y : Words G := fun i => if i ∈ everyone t then (stepAt T K o i (z.held i) (.inr (b i))).1 else {}
  obtain ⟨z', r, went⟩ := runs_toEach (o := o) (s := everyone t) (x := b) (y := Y)
    (d := fun i => (stepAt T K o i (z.held i) (.inr (b i))).2) tk (fun i m => Prod.ext (if_pos m).symm rfl) fun i m => if_neg m
  have flat : (l.map fun i => List.ofFn (lead o 64 (xofIn "private" [own i]))).flatten = row.flatMap List.ofFn := by rw [List.flatMap_map, List.flatMap_def]
  refine ⟨((runs o (greeting T K p t y w) z).1.1, Y), z', b, _, ?_, went, fun i m => ?_⟩
  · have e (th : Dig) : ∃ th', runs o (replying T K p t (everyone t) th common own) z = ((th', Y), z') :=
      ⟨_, (runs_then o ((runs_map ..).trans (by rw [rows, flat]))).trans ((runs_then o (runs_look ..)).trans ((runs_then o r).trans rfl))⟩
    obtain ⟨th', e⟩ := e (eval o (fn (hashIn "rid" (y ++ l.map fun j => List.ofFn (ν j)))))
    have : runs o (greeting T K p t y w) z = ((th', Y), z') := by
      unfold greeting; dsimp only; rw [eu]
      exact (runs_then o (runs_look ..)).trans e
    rw [this]
  · obtain ⟨ar, s, hs, a₁, a₂, a₃, a₄, a₅, a₆⟩ := hs i m
    obtain ⟨-, c, u, cts, list, rd, c₁, c₂, -, -, c₅, c₆⟩ := reads_first (K := K) hG k a₁ a₄ m ν (sentTo t w i) (row := row) ((List.length_map ..).trans len)
    obtain ⟨w', s', e, dp, e₁, e₂⟩ := greet_any hG hp (hashes (T := T) (K := K) (i := i) (z.held i).1) a₁ a₂ a₃ a₄ (ν := u) c₁ (c₅.symm ▸ c₆) (c₆.trans (by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact List.idxOf_lt_length_of_mem ((mem i).2 m)), List.getElem_map, List.getElem_idxOf])) (c.trans (by norm_num)) ((c₂ i m).trans a₆.symm)
    dsimp only [Y, b]
    rw [if_pos m, step_feed, feed_at hs ar rd e dp, e₁, e₂, a₅, List.map_congr_left fun j m => c₂ j ((mem j).1 m)]
    exact ⟨rfl, rfl, ar, fun q ne => update_of_ne ne ..⟩

/-! ## Copies that take the same reply -/
theorem spoilt : Spoilt := fun G hG T K o S h x ev ap => by
  have all : everyone (born G) = G.members 0 := union_empty _
  let y := partsOne T K o x
  let z₀ : Both T K G := ⟨fun _ => none, opening T K S h x⟩
  let ν (i : Party G) := nonceOf T K o i (born G) y (storeZero K i S h x)
  let a (i : Party G) := seatZero T K o i h x (born G) y (storeZero K i S h x) 0 ⟨fun _ => none, ∅⟩
  let Y : Words G := fun i => if i ∈ everyone (born G) then { word := .nonce (ν i), cts := (placed (born G) (mates i (born G))).map fun j => (capsule K (born G) o h x y i j).1 } else {}
  have t₀ : z₀.Taken := fun _ => ⟨nofun, nofun⟩
  obtain ⟨z₁, r₁, w₁⟩ := runs_toEach (o := o) (s := everyone (born G)) (x := fun i => .open 0 (encode y) 0 0 (if i ∈ (born G).receivers then keyIn (born G) else none))
    (y := Y)
    (d := fun i => (started K o i h x (born G) y (storeZero K i S h x), { procs := update (fun _ => none) 0 (some (a i)) })) t₀ (fun i m => by
      dsimp only [Y]
      rw [if_pos m, step_open (h := h) (v := 0) (κ := ⟨fun _ => none, ∅⟩) hG ev ap .one m rfl rfl rfl rfl nofun fun _ => ⟨rfl, rfl⟩, if_pos (show i ∈ (born G).parties from (mem_union.1 m).resolve_right (notMem_empty _))]; rfl) fun i m => if_neg m
  obtain ⟨z₂, r₂, w₂⟩ := runs_toEach (o := o) (s := G.members 0) (x := fun _ => .copy 0 1) (y := fun _ => {})
    (d := fun i => ((z₁.held i).1, { procs := update (update (fun _ => none) 0 (some (a i))) 1 (some (a i)) })) w₁.taken (fun i m => by rw [step_copy, w₁.held, if_pos (all ▸ m)]; rfl) fun _ _ => rfl
  have hw (i) (m : i ∈ everyone (born G)) : (Y i).word = .nonce (ν i) := congrArg Said.word (if_pos m)
  obtain ⟨x₃, z₃, b₃, d₃, r₃, w₃, e₃⟩ := greeting_runs (p := 0) hG .one w₂.taken hw fun i m => by
    rw [w₂.held, if_pos (all ▸ m)]; exact ⟨rfl, a i, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨x₄, z₄, b₄, d₄, r₄, w₄, e₄⟩ := greeting_runs (p := 1) hG .one w₃.taken hw fun i m => by
    rw [w₃.held, if_pos m, (e₃ i m).2.2.2 1 one_ne_zero, w₂.held, if_pos (all ▸ m)]; exact ⟨(e₃ i m).2.2.1, a i, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  generalize lead o 64 (hashIn "rid" _) = rid at e₃ e₄
  have c₀ (i) : ¬ z₀.w.log.Corrupt i := nofun
  have c₁ (i) := (w₁.corrupt i).not.2 (c₀ i)
  have c₂ (i) := (w₂.corrupt i).not.2 (c₁ i)
  have c₃ (i) := (w₃.corrupt i).not.2 (c₂ i)
  have c₄ (i) := (w₄.corrupt i).not.2 (c₃ i)
  have r : ran o (spoiling T K) (opening T K S h x) = ((), z₄.w) := ran_of_runs (by
    refine (runs_then o (cohort_at rfl 0)).trans ((runs_then o ((runs_map ..).trans (congrArg (fun u : Words G × Both T K G => (((0 : Dig), u.1), u.2)) r₁))).trans
      ((runs_then o r₂).trans ((runs_then o r₃).trans ?_)))
    exact (runs_map o _ (greeting T K 1 (born G) y _) z₃).trans (congrArg (fun u : Round G × Both T K G => ((), u.2)) r₄)) w₄.taken c₄
  have said {i run c} {u : Said G} {l} (m : .step i run c u l ∈ z₄.w.log.events) : u.trusts = none ∧ ∀ k ∈ u.mark, k = (born G, rid, 0) := by
    simp only [w₄.events, w₃.events, w₂.events, w₁.events] at m
    rcases m with (((m | ⟨j, a, -, e⟩) | ⟨j, a, -, e⟩) | ⟨j, a, -, e⟩) | ⟨j, a, -, e⟩
    · exact nomatch m
    · cases e; dsimp only [Y]; rw [if_pos a]; exact ⟨rfl, nofun⟩
    · cases e; exact ⟨rfl, nofun⟩
    · cases e; exact ⟨(e₃ _ a).1, fun k u => Option.mem_unique u (e₃ _ a).2.1⟩
    · cases e; exact ⟨(e₄ _ a).1, fun k u => Option.mem_unique u (e₄ _ a).2.1⟩
  have marks {t r} : Ran (asRead z₄.w).log t r → t = born G ∧ r = rid := fun ⟨_, _, _, _, _, _, m, e⟩ => by
    obtain ⟨_, m, -⟩ := read_step.1 m
    cases (said m).2 _ e; exact ⟨rfl, rfl⟩
  have fed : Fed (asRead z₄.w).log := fun _ _ _ _ _ _ m => by
    obtain ⟨c, -, e⟩ := read_step.1 m
    cases c <;> cases e
  have count : Adds o (4 * #(G.members 0)) (spoiling T K) :=
    (adds_cohort 0).bind (n := 4 * #(G.members 0)) fun _ => Adds.bind (m := #(everyone (born G))) (n := 3 * #(G.members 0)) ((adds_toEach _ _).bind fun _ => adds_pure _) (fun _ =>
      (adds_toEach _ _).bind (n := 2 * #(G.members 0)) fun _ => (adds_greeting _ _).bind (n := #(everyone (born G))) (fun _ => (adds_greeting _ _).bind fun _ => adds_pure _) (by rw [all]; omega)) (by rw [all]; omega)
  refine ⟨z₄.w, mem_of_ran o r, by have := (count (opening T K S h x) c₀).2; rw [r] at this; exact this.trans (Nat.zero_add _), eq_empty_of_forall_notMem fun j m => c₄ j (mem_fallen.1 m),
    ⟨⟨(Set.ncard_le_ncard (t := {rid}) fun _ v => v.elim fun _ u => (marks u).2).trans (by rw [Set.ncard_singleton]; exact hG.2.2.2.1),
      (Set.ncard_le_ncard (t := ∅) fun _ v => by obtain ⟨_, _, _, u⟩ := v; cases (marks u).1).trans (by simp)⟩, fed, fun l i run c u n l' e k mk => ?_⟩, fun b => ?_⟩
  · obtain ⟨_, m, -⟩ := read_step.1 (show .step i run c u n ∈ (asRead z₄.w).log.events from e ▸ List.mem_append_right _ List.mem_cons_self)
    rw [(said m).1] at mk; exact nomatch mk
  · obtain ⟨j, mj⟩ := hG.2.1
    have mj : j ∈ everyone (born G) := all ▸ mj
    obtain ⟨g, mg, -, nd⟩ := b.2 (born G) rid ⟨j, 0, _, _, 0, [], read_step.2 ⟨_, (w₄.events _).2 (.inr ⟨j, mj, c₃ j, rfl⟩), rfl⟩, (e₄ j mj).2.1⟩
    replace mg : g ∈ everyone (born G) := mg
    rw [w₄.ages, w₃.ages, if_pos ⟨mg, c₃ g⟩, if_pos ⟨mg, c₂ g⟩, adds, adds, (e₄ g mg).2.1, (e₃ g mg).2.1] at nd
    simp [Option.filter] at nd
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
