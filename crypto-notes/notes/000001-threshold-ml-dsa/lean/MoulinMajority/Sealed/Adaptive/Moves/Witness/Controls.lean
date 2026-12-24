import MoulinMajority.Sealed.Adaptive.Moves.Witness.Steps
/-! # What a fall shows, and the tests on a reply and on a start -/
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
open Common.Hop (noDraw_bind noDraw_map noDraw_via noDraw_serve fixed_eval fixed_bind)
open MoulinMajority.Sealed.Seen (eval_mapM)
variable {G : Setup} {α β : Type} {T : Site} {K : MoulinMajority.Kem} {o : Tables G} {i : Party G}

/-! ## What a step keeps -/
theorem noDraw_rerun (s l) : NoDraw (rerun T K i s l) := by
  unfold rerun; generalize ((s.1, { s.2 with made := [] }), ({} : Desk G)) = d
  induction l generalizing d with
  | nil => trivial
  | cons x l ih => rw [List.foldlM_cons]; exact noDraw_bind (noDraw_map _ (noDraw_machine ..)) ih
/-- The purse keeps its seed, its list of keys and its secrets. -/
theorem purse_kept (ω) (p : Real G α) (b) : (usedBy K i ω p b).2.seed = b.seed ∧ (usedBy K i ω p b).2.pk = b.pk ∧ b.made ⊆ (usedBy K i ω p b).2.made := by
  induction p generalizing b with
  | ret a => exact ⟨rfl, rfl, fun _ => id⟩
  | draw q k ih => exact ih _ b
  | ask x k ih =>
    rcases x with z | ⟨j, m⟩ | _
    · exact ih _ b
    · obtain ⟨a, c, d⟩ := ih (encaps (gear K G) (b.pk j) m).1 { b with made := b.made ++ [((j, (encaps (gear K G) (b.pk j) m).1), (encaps (gear K G) (b.pk j) m).2)] }
      exact ⟨a, c, fun _ u => d (List.mem_append_left _ u)⟩
    · exact ih _ b
theorem used_leaves {P : α → Prop} {p : Acts G α} (h : Leaves P p) (ω spare hedge b) : P (usedBy K i ω (p.via (Wish.real i spare hedge)) b).1 := by
  induction p generalizing b with
  | ret a => exact h
  | draw q k ih => exact ih _ (h _) b
  | ask x k ih =>
    rw [show (Prog.ask x k).via (Wish.real i spare hedge) = x.real i spare hedge >>= fun y => (k y).via (Wish.real i spare hedge) from rfl, usedBy_bind]
    exact ih _ (h _) _
theorem leaves_after {Q : Type} {R : Q → Type} {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : Leaves P p) (h' : ∀ a, P a → Leaves P' (f a)) :
    Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact h' a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun y => ih y (h y)
theorem leaves_any {Q : Type} {R : Q → Type} {P' : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact ih
  | ask x k ih => exact ih
/-- The shares of d are kept, and a share that is stored is recorded under its name. -/
def Recorded (d : Desk G) (y : Said G × Desk G) : Prop := d.named ⊆ y.2.named ∧ ∀ key ∈ y.1.stored, ∃ r ∈ y.2.named, r.1 = y.1.name ∧ r.2.1 = key
theorem give_records (W : Gear G) (d : Desk G) (p x) : Leaves (fun y => Recorded d y ∧ y.1.cts = []) (d.give W i p x) := by
  have idle : Leaves (fun y => Recorded d y ∧ y.1.cts = []) (pure ({}, d) : Acts G _) := ⟨⟨fun _ => id, nofun⟩, rfl⟩
  unfold Desk.give
  split
  swap; · exact idle
  refine leaves_any _ fun y => ?_
  split
  swap; · exact idle
  rename_i z
  refine ⟨⟨fun _ => List.mem_append_left _, fun key u => ?_⟩, rfl⟩
  obtain ⟨r, e, rfl⟩ := Option.map_eq_some_iff.1 u
  subst e
  exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl⟩
theorem step_records (W : Gear G) (d : Desk G) (x) : Leaves (fun y => Recorded d y ∧ ((∀ p t s parts, x ≠ .inr (.start p t s parts)) → y.1.cts = [])) (d.step W i x) := by
  have idle : Leaves (fun y => Recorded d y ∧ ((∀ p t s parts, x ≠ .inr (.start p t s parts)) → y.1.cts = [])) (pure ({}, d) : Acts G _) := ⟨⟨fun _ => id, nofun⟩, fun _ => rfl⟩
  unfold Desk.step
  split
  · exact ⟨⟨fun _ => id, nofun⟩, fun _ => rfl⟩
  · exact idle
  · have ite {P : Said G × Desk G → Prop} {c : Prop} [Decidable c] {p q : Acts G _} (h : Leaves P p) (h' : Leaves P q) : Leaves P (if c then p else q) := by split_ifs; exacts [h, h']
    split
    · exact ite (leaves_any _ fun _ => ite idle (leaves_any _ fun _ => leaves_any _ fun _ => ⟨⟨fun _ => id, nofun⟩, fun u => (u _ _ _ _ rfl).elim⟩)) idle
    · exact idle
  · exact ⟨⟨by split_ifs <;> exact fun _ => id, nofun⟩, fun _ => rfl⟩
  · exact (bind_pure (d.give W i _ _)) ▸ leaves_after (give_records W d _ _) fun _ u => ⟨u.1, fun _ => u.2⟩
  · exact leaves_any _ fun _ => leaves_after (give_records W d _ _) fun _ u => ⟨u.1, fun _ => u.2⟩
/-- Each ciphertext of l is an encapsulation to a key of pk, and the purse b holds its secret. -/
def Capsules (K : MoulinMajority.Kem) (pk : Party G → Bytes) (l : List Ct) (b : Purse G) : Prop := ∀ c ∈ l, ∃ j m k, encaps (gear K G) (pk j) m = (c, k) ∧ ((j, c), k) ∈ b.made
theorem sends_kept (ω spare hedge u t) (l : List (Party G)) (b : Purse G) : let y := usedBy K i ω ((l.mapM fun j => wish (.send u t j)).via (Wish.real i spare hedge)) b
    Capsules K b.pk y.1 y.2 := by
  induction l generalizing b with
  | nil => exact nofun
  | cons j l ih =>
    obtain ⟨m, e⟩ : ∃ m, usedBy K i ω ((wish (.send u t j)).via (Wish.real i spare hedge)) b = ((encaps (gear K G) (b.pk j) m).1,
      { b with made := b.made ++ [((j, (encaps (gear K G) (b.pk j) m).1), (encaps (gear K G) (b.pk j) m).2)] }) := ⟨_, rfl⟩
    rw [List.mapM_cons, Hop.via_bind, usedBy_bind, e, Hop.via_bind, usedBy_bind]
    intro y c mc
    rcases List.mem_cons.1 mc with rfl | mc
    · exact ⟨j, m, _, rfl, (purse_kept ..).2.2 ((purse_kept ..).2.2 (List.mem_append_right _ (List.mem_singleton_self _)))⟩
    · exact ih _ c mc
theorem step_capsules (ω spare hedge) (d : Desk G) (x) (b : Purse G) : let y := usedBy K i ω ((d.step (gear K G) i x).via (Wish.real i spare hedge)) b
    Capsules K b.pk y.1.1.cts y.2 := by
  by_cases h : ∀ p t s parts, x ≠ .inr (.start p t s parts)
  · intro y
    rw [show y.1.1.cts = [] from (used_leaves (step_records (gear K G) d x) ..).2 h]; exact nofun
  push Not at h
  obtain ⟨p, t, s, parts, rfl⟩ := h
  let Cap (q : Acts G (Said G × Desk G)) (b' : Purse G) := let y := usedBy K i ω (q.via (Wish.real i spare hedge)) b'; Capsules K b.pk y.1.1.cts y.2
  have idle (b') : Cap (pure ({}, d)) b' := fun _ m => absurd m List.not_mem_nil
  have ite {c : Prop} [Decidable c] {q q' b'} (h : Cap q b') (h' : Cap q' b') : Cap (if c then q else q') b' := by split_ifs; exacts [h, h']
  have next {γ} (q : Acts G γ) {f b'} (e : b'.pk = b.pk) (h : ∀ a b'', b''.pk = b.pk → Cap (f a) b'') : Cap (q >>= f) b' := by
    simp only [Cap, Hop.via_bind, usedBy_bind]; exact h _ _ ((purse_kept ..).2.1.trans e)
  show Cap _ b
  rw [Desk.step]
  split
  swap; · exact idle _
  refine ite (next _ rfl fun _ _ e => ite (idle _) (next _ e fun _ b' e' => ?_)) (idle _)
  simp only [Cap, Hop.via_bind, usedBy_bind, ← e']
  exact sends_kept _ _ _ _ _ _ _

/-! ## What a fall shows -/
theorem fall_answer {g : Board T K G} (h : ¬ g.log.Corrupt i) :
    (modelOnBytes T K G).answer (.corrupt i) g = pure (some (g.state i), { g with log := g.log.add (.corrupt i) }) := by rw [Model.answer, if_pos ⟨trivial, h⟩]
/-- A property that steps and falls keep holds on each path. -/
theorem kept_path {I : Board T K G → Prop} (fall : ∀ g i, I g → I { g with log := g.log.add (.corrupt i) })
    (step : ∀ g i run x, I g → I ⟨g.log.add (.step i run x (stepAt T K o i (g.state i) x).1 []), update g.state i (stepAt T K o i (g.state i) x).2, g.shared⟩)
    (p : Net T K G α) : ∀ g, I g → ∀ y ∈ outcomes o p g, I y.2 := by
  induction p with
  | ret a => intro g h y m; cases (PMF.mem_support_pure_iff ..).1 m; exact h
  | draw q k ih => intro g h y m; obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b g h y m
  | ask x k ih =>
    intro g h y m
    have m : y ∈ (fixed o ((modelOnBytes T K G).answer x g >>= fun r => (k r.1).serve (modelOnBytes T K G).answer r.2)).support := m
    rw [fixed_bind] at m
    obtain ⟨r, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    refine ih r.1 r.2 ?_ y m
    cases x with
    | oracle z => cases (PMF.mem_support_pure_iff ..).1 u; exact h
    | ideal c x =>
      rw [Model.answer] at u
      split_ifs at u <;> cases (PMF.mem_support_pure_iff ..).1 u <;> exact h
    | corrupt i =>
      cases (PMF.mem_support_pure_iff ..).1 u
      split_ifs; exacts [fall g i h, h]
    | step i run x =>
      rw [fixed_step] at u
      cases (PMF.mem_support_pure_iff ..).1 u
      split_ifs; exacts [step g i run x h, h]
variable (o) in
/-- What holds of machine i on each path. -/
structure Reveals (g : Board T K G) (i : Party G) : Prop where
  key : g.shared i = (K.gen (g.state i).1.2.seed).1 ∧ (g.state i).1.2.pk = g.shared
  again : eval o (rerun T K i (g.state i).1 (inputs g i)) = g.state i
  said : ∀ run x z n, .step i run x z n ∈ g.log.events → Capsules K g.shared z.cts (g.state i).1.2 ∧ ∀ key ∈ z.stored, ∃ r ∈ (g.state i).2.named, r.1 = z.name ∧ r.2.1 = key
theorem Reveals.step {g : Board T K G} {j run x} (h : Reveals o g j) :
    Reveals o (⟨g.log.add (.step i run x (stepAt T K o i (g.state i) x).1 []), update g.state i (stepAt T K o i (g.state i) x).2, g.shared⟩ : Board T K G) j := by
  by_cases u : j = i
  swap
  · have e (y st) : inputs (⟨g.log.add (.step i run x y []), st, g.shared⟩ : Board T K G) j = inputs g j := by simp [inputs, Log.add, Ne.symm u]
    exact ⟨by dsimp only; rw [update_of_ne u]; exact h.key, by rw [e]; dsimp only; rw [update_of_ne u]; exact h.again,
      fun _ _ _ _ m => by dsimp only; rw [update_of_ne u]; exact h.said _ _ _ _ ((List.mem_cons.1 m).resolve_left fun v => u (by injection v))⟩
  subst u
  have e (y st) : inputs (⟨g.log.add (.step j run x y []), st, g.shared⟩ : Board T K G) j = inputs g j ++ [x] := by simp [inputs, Log.add]
  have kp : (stepAt T K o j (g.state j) x).2.1.2.seed = (g.state j).1.2.seed ∧ (stepAt T K o j (g.state j) x).2.1.2.pk = (g.state j).1.2.pk ∧
      (g.state j).1.2.made ⊆ (stepAt T K o j (g.state j) x).2.1.2.made := by rw [stepAt_eq]; exact purse_kept ..
  have fx : (stepAt T K o j (g.state j) x).2.1.1 = (g.state j).1.1 := by rw [stepAt_eq]
  have rc : Recorded (g.state j).2 ((stepAt T K o j (g.state j) x).1, (stepAt T K o j (g.state j) x).2.2) := by rw [stepAt_eq]; exact (used_leaves (step_records _ _ _) ..).1
  have cp : Capsules K (g.state j).1.2.pk (stepAt T K o j (g.state j) x).1.cts (stepAt T K o j (g.state j) x).2.1.2 := by rw [stepAt_eq]; exact step_capsules _ _ _ _ _ _
  refine ⟨?_, ?_, fun run' x' z n m => ?_⟩
  · dsimp only; rw [update_self, kp.1, kp.2.1]; exact h.key
  · have := h.again
    rw [rerun] at this
    rw [e, rerun, List.foldlM_append, eval_bind]
    dsimp only at this ⊢
    rw [update_self, fx, kp.1, kp.2.1, this]
    simp only [List.foldlM_cons, List.foldlM_nil, eval_bind, eval_map, eval_pure]; rfl
  · dsimp only; rw [update_self]
    rcases List.mem_cons.1 m with v | m
    · cases v; exact ⟨h.key.2 ▸ cp, rc.2⟩
    · obtain ⟨a, b⟩ := h.said _ _ _ _ m
      exact ⟨fun c mc => let ⟨j, m, k, u, v⟩ := a c mc; ⟨j, m, k, u, kp.2.2 v⟩, fun key mk => let ⟨r, u, v⟩ := b key mk; ⟨r, rc.1 u, v⟩⟩
theorem shows_path {p : Net T K G α} {S h x y} (m : y ∈ outcomes o p (opening T K S h x)) (i) : Reveals o y.2 i :=
  kept_path (I := fun g => ∀ i, Reveals o g i) (fun g j u i => ⟨(u i).key, by simpa [inputs, Log.add] using (u i).again,
      fun _ _ _ _ m => (u i).said _ _ _ _ ((List.mem_cons.1 m).resolve_left nofun)⟩)
    (fun _ _ _ _ u i => (u i).step) p _ (fun _ => ⟨⟨rfl, rfl⟩, rfl, fun _ _ _ _ m => absurd m List.not_mem_nil⟩) y m i
theorem fallShows : FallShows := fun G T K => ⟨fun _ _ => fall_answer, fun g i run x h => by rw [Model.answer, if_neg fun u => u.1 h], fun α o A y m i => by
  obtain ⟨S, h, x, m⟩ := play_opening.1 m
  have s := shows_path m i
  exact ⟨s.key, by rw [fixed_eval o (noDraw_rerun ..), s.again], s.said, fun c _ _ u => u.1 (List.mem_map.2 ⟨_, c, rfl⟩)⟩⟩

/-! ## The tests on a reply and on a start -/
theorem drops_of {s : Machine G} {p y} {a : Seat G} (ha : s.2.procs p = some a) (h : eval (answers T K o i s.1)
    (a.take (gear K G) i s.2.armed (eval (answers T K o i s.1) (a.reads (gear K G) i (.reply y)))) = some (.nothing, { a with proc.live := false }, none)) : Drops T K o i s p y := by
  refine ⟨(stepAt T K o i s (.inr (.feed p (.reply y)))).1, (stepAt T K o i s (.inr (.feed p (.reply y)))).2, fixed_machine .., ?_⟩
  rw [step_feed]
  simp only [Desk.step, Desk.give, ha, Option.elim, eval_bind, h, eval_pure]
  exact ⟨rfl, List.append_nil _, _, update_self .., nofun⟩
variable {W : Gear G} {a : Seat G} {armed : List (Request (types G Unit))}
theorem take_drop (live : a.proc.live) (nb : ¬ a.proc.t matches .batch ..) (w : a.proc.depth = 0 ∨ a.proc.waits) : a.take W i armed (.layer .drop) = a.drop :=
  (if_neg nb).trans (if_pos ⟨live, w⟩)
theorem take_reply (live : a.proc.live) (nb : ¬ a.proc.t matches .batch ..) (w : a.proc.waits) (r u v sum list own) :
    a.take W i armed (.layer (.reply r u v sum list own)) = a.reply W i r u v sum list own := (if_neg nb).trans (if_pos ⟨live, w⟩)
theorem placed_card (t : Task G) (s : Finset (Party G)) : (placed t s).length = #s := by
  rw [placed, List.length_append, length_sort, length_sort, card_sdiff_add_card_inter]
variable (W a i) in
/-- What a process in a key run reads from the reply y. -/
def Parsed (y : Bytes) (x : Given G) : Prop := let l := placed a.proc.t (everyone a.proc.t); let m := if a.proc.depth ≤ 1 then 0 else 48
  let n := y.length - 64 * l.length - m; let c := (unframe (y.take n)).2; let sum := (y.drop n).take m; let row := (List.range l.length).map (block 64 (y.drop (n + m)))
  x = .layer .drop ∨ ∃ list : Listing G, list i = row.getD (l.idxOf i) 0 ∧ list.row = row ∧ (a.proc.depth = 0 ∧ (∃ u cts, x = .greet u cts list c ∧ W.cts (bare a.proc.t) i c = some cts) ∨
    a.proc.depth ≠ 0 ∧ ∃ r u v, x = .layer (.reply r u v (if m = 0 then none else some (block 48 sum 0)) list (c ++ sum)))
theorem reads_cases (nb : ¬ a.proc.t matches .batch ..) (y : Bytes) : ∃ x, a.reads W i (.reply y) = pure x ∧ Parsed i W a y x := by
  refine ⟨_, if_neg nb, ?_⟩
  have ite {e : Prop} {_ : Decidable e} {x x'} (h : e → Parsed i W a y x) (h' : ¬ e → Parsed i W a y x') : Parsed i W a y (if e then x else x') := by split_ifs with u; exacts [h u, h' u]
  refine ite (fun _ => .inl rfl) fun _ => ite (fun d => ?_) fun d => ?_
  · split
    · rename_i e; exact .inr ⟨_, rfl, rfl, .inl ⟨d, _, _, rfl, e⟩⟩
    · exact .inl rfl
  · split
    · exact .inr ⟨_, rfl, rfl, .inr ⟨d, _, _, _, rfl⟩⟩
    · exact .inl rfl
theorem reply_sum {g : (x : Wish G) → x.Ans} {r u v σ list own} (d : a.proc.depth ≠ 1) (h : g (.old a.ring (.due a.proc.th (tagging a.proc.t a.proc.depth) σ)) = false) :
    eval g (a.reply W i r u v (some σ) list own) = some (.nothing, { a with proc.live := false }, none) := by
  rw [Seat.reply, eval_bind]
  generalize eval g (old a.ring (want (.hash _))) = z
  by_cases c : list i ≠ z
  · rw [if_pos c]; rfl
  rw [if_neg c]
  dsimp only
  rw [if_neg d, eval_bind]
  exact congrArg (eval g) (if_pos fun e => Bool.false_ne_true (h.symm.trans e))
theorem needsHash : NeedsHash := by
  intro G T K o i s p y a ha t l m n live nb w mi short ne
  have H := hashes (T := T) (K := K) (o := o) (i := i) s.1
  have at' : ((List.range l.length).map (block 64 (y.drop (n + m)))).getD (l.idxOf i) 0 = block 64 (y.drop (n + m)) (l.idxOf i) := by
    have : l.idxOf i < l.length := List.idxOf_lt_length_of_mem (by simp only [l, placed, List.mem_append, mem_sort, mem_sdiff, mem_inter]; tauto)
    rw [List.getD_eq_getElem _ _ (by simpa using this), List.getElem_map, List.getElem_range]
  have len : ((unframe (y.take n)).2 ++ (y.drop n).take m).length < 2 ^ 64 := by
    simp only [unframe, List.length_append, List.length_drop, List.length_take]; omega
  refine drops_of ha ?_
  obtain ⟨x, e, rfl | ⟨list, l₁, l₂, ⟨d, u, cts, rfl, c⟩ | ⟨d, r, u, v, rfl⟩⟩⟩ := reads_cases (W := gear K G) (i := i) nb y <;> rw [e, eval_pure]
  · rw [take_drop live nb w]; rfl
  · have z : m = 0 := if_pos (by omega)
    rw [z, List.take_zero, List.append_nil] at ne len
    rw [show a.take (gear K G) i s.2.armed (.greet u cts list _) = a.greet (gear K G) i u cts list _ from if_pos ⟨live, d, nb, c, l₂ ▸ l₁.symm⟩, Seat.greet, eval_bind,
      show eval _ (wish (.cts _)) = answers T K o i s.1 (.cts _) from rfl, H.cts _ len, if_pos (.inl (z ▸ (l₁.trans at').trans_ne (z ▸ ne)))]
    rfl
  · rw [take_reply live nb (w.resolve_left d), Seat.reply, eval_bind, show eval _ (old a.ring (want (.hash _))) = answers T K o i s.1 (.old a.ring (.hash _)) from rfl, H.part _ _ _ _ len,
      if_pos ((l₁.trans at').trans_ne ne)]
    rfl
/-- The key that a machine reads under a name. -/
theorem pair_value {s : Store G} {j e k} (h : pairKey T K o i s j e = .pure k) : eval (realAt T K o i s.2) (keyOf i s.1.1 j (some e)) = k :=
  Eq.trans rfl (eval_of h)
theorem lookup_own (f : Party G → Dig) {l : List (Party G)} {j} (m : j ∈ l) : ((l.map fun j => (j, f j)).lookup j).getD 0 = f j := by
  induction l with
  | nil => cases m
  | cons k l ih =>
    by_cases u : j = k
    · subst u; simp
    · rw [List.map_cons, List.lookup_cons, beq_false_of_ne u]; exact ih ((List.mem_cons.1 m).resolve_left u)
theorem due_at (fit : G.Fit) {s : Store G} {κ : Ring G} {k : Party G → Dig} {S v} (keys : ∀ j ∈ others S i, ∃ e ∈ κ j, Proper (some e) κ.new j i ∧ pairKey T K o i s j e = .pure (k j)) (y) :
    answers T K o i s (.old κ (.due v S y)) =
      decide (y = total ((others S i).map fun j => lead o 48 (prfIn (k j) "view tag" [le 2 (number κ.new j), le 2 (number κ.new i), List.ofFn v]))) := by
  unfold answers Wish.real
  rw [eval_bind, eval_mapM, eval_via]
  refine (eval_map ..).trans ?_
  rw [eval_mapM]
  refine congrArg (fun l => decide (y = total l)) (List.map_congr_left fun j m => ?_)
  obtain ⟨e, he, pr, key⟩ := keys j m
  have ne : j ≠ i := ne_of_mem_erase ((mem_sort _).1 m)
  have small (c : Party G) : number κ.new c < 2 ^ 16 := by have := (fit.1 c).2; unfold number; split_ifs <;> omega
  show pointAt T o s.2.pk (.inl (.inr (.keyed _ (.mark .view (nums (κ (if j = i then i else j)) κ.new j i) v)))) = _
  have each (c) : eval (realAt T K o i s.2) ((c, ·) <$> keyOf i s.1.1 c (κ c)) = (c, eval (realAt T K o i s.2) (keyOf i s.1.1 c (κ c))) := eval_map ..
  rw [show peers i (.due v S y) = others S i from rfl, List.map_congr_left fun c _ => each c]
  dsimp only
  rw [lookup_own _ m, if_neg ne, Option.mem_def.1 he, pair_value key, nums, if_pos pr]
  show eval o (Option.elim ((inTwo (G := G) (.inl (number κ.new j), .inl (number κ.new i))).map _) _ _) = _
  rw [inTwo, if_pos ⟨small j, small i⟩]
  rfl
theorem needsSum : NeedsSum := by
  intro G T K o i s p y k a ha t l R fit live nb two w keys ne
  refine drops_of ha ?_
  obtain ⟨x, e, rfl | ⟨list, -, -, ⟨d, -⟩ | ⟨-, r, u, v, rfl⟩⟩⟩ := reads_cases (W := gear K G) (i := i) nb y
  · rw [e, eval_pure, take_drop live nb (.inr w)]; rfl
  · omega
  have cut (z : Bytes) : block 48 (z.take 48) 0 = block 48 z 0 := funext fun n => by
    simp only [block, List.getD_eq_getElem?_getD, Nat.mul_zero, Nat.zero_add, List.getElem?_take_of_lt n.2]
  rw [e, eval_pure, take_reply live nb w, if_neg (show ¬ a.proc.depth ≤ 1 by omega), if_neg (by decide), cut, placed_card]
  exact reply_sum (by omega) ((due_at fit keys _).trans (decide_eq_false ne))
theorem needsKeys : NeedsKeys := fun _ _ _ _ _ _ _ _ _ _ ⟨_, ha, _, hb, n, e⟩ => if_neg fun u => n (u.1 ha hb e)
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
