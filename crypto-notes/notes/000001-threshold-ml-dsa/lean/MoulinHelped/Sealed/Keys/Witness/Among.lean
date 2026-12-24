import MoulinHelped.Sealed.Keys.Witness.Making
/-! # Rounds of a key run among some of the machines at a fixed table -/
noncomputable section
namespace MoulinHelped.Sealed.Keys.Seen
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority
open MoulinHelped.Sessions (types pairOf Need Mac Memory Out Batch Phase hear send)
open MoulinHelped.Sealed.Seen (wants needsAt markAt dueAt tagsAt Stand On wants_due wants_close lookup_zip under_under)
variable {G : Setup} {α β : Type} {W : Wire G} {o : Tables G}

/-- The numbers that the answer y adds under rid. -/
def adds (y : Said G) (rid : Dig) : List ℕ := ((y.mark.filter (·.2.1 = rid)).map (·.2.2)).toList
/-- From c to c' the machines of s gave the answers y and went to the desks d. -/
structure Went (s : Finset (Party G)) (y : Party G → Said G) (d : Party G → Desk G) (c c' : Config (layered W)) : Prop where
  clear : Clear c'
  desk : ∀ i, (c'.state i).2 = if i ∈ s then d i else (c.state i).2
  ages : ∀ i rid, ages c'.log i rid = (if i ∈ s then adds (y i) rid else []) ++ ages c.log i rid
  old : ∀ z ∈ c.log.events, z ∈ c'.log.events
  new : ∀ i ∈ s, ∃ x, .step i 0 x (y i) [] ∈ c'.log.events
  only : ∀ i run x z l, .step i run x z l ∈ c'.log.events → .step i run x z l ∈ c.log.events ∨ i ∈ s ∧ z = y i
theorem ran_some (f : Flat o) (s : Finset (Party G)) (x : Party G → Order G) {n : ℕ} (e : Fin n → Party G) (inj : Injective e) (c : Config (layered W)) (h : Clear c) :
    ∃ c', ran o (each n fun j => if e j ∈ s then tell W (e j) 0 (.inr (x (e j))) else pure {}) c =
      (fun j => if e j ∈ s then (stepAt o c (e j) (.inr (x (e j)))).1 else {}, c') ∧
      Went (s ∩ univ.image e) (fun i => (stepAt o c i (.inr (x i))).1) (fun i => (stepAt o c i (.inr (x i))).2) c c' := by
  induction n generalizing c with
  | zero => exact ⟨c, Prod.ext (Subsingleton.elim _ _) rfl, h, by simp, by simp, fun _ m => m, by simp, fun _ _ _ _ _ m => .inl m⟩
  | succ n ih =>
    have ne (j : Fin n) : e j.succ ≠ e 0 := fun u => Fin.succ_ne_zero j (inj u)
    have out : e 0 ∉ s ∩ univ.image fun j : Fin n => e j.succ := fun m => by
      obtain ⟨j, -, u⟩ := mem_image.1 (mem_inter.1 m).2; exact ne j u
    have mem (i) : i ∈ s ∩ univ.image e ↔ i = e 0 ∧ e 0 ∈ s ∨ i ∈ s ∩ univ.image fun j : Fin n => e j.succ := by
      simp only [mem_inter, mem_image, mem_univ, true_and, Fin.exists_fin_succ]
      exact ⟨fun ⟨a, b⟩ => b.elim (fun u => .inl ⟨u.symm, u ▸ a⟩) fun u => .inr ⟨a, u⟩, fun u => u.elim (fun u => ⟨u.1 ▸ u.2, .inl u.1.symm⟩) fun u => ⟨u.1, .inr u.2⟩⟩
    by_cases h0 : e 0 ∈ s
    · obtain ⟨z, pz, r₀⟩ := ran_tell (i := e 0) (run := 0) (x := .inr (x (e 0))) f h nofun
      set c₁ : Config (layered W) := ⟨c.log.add (.step (e 0) 0 (.inr (x (e 0))) (stepAt o c (e 0) (.inr (x (e 0)))).1 []),
        update c.state (e 0) ((0, 0), (stepAt o c (e 0) (.inr (x (e 0)))).2), z⟩ with hc₁
      have same (i) (u : i ≠ e 0) : stepAt o c₁ i (.inr (x i)) = stepAt o c i (.inr (x i)) := by simp only [stepAt, c₁, update_of_ne u]
      have off (i) (m : i ∈ s ∩ univ.image fun j : Fin n => e j.succ) : i ≠ e 0 := fun u => out (u ▸ m)
      obtain ⟨c', r, w⟩ := ih (fun j => e j.succ) (fun _ _ u => Fin.succ_injective _ (inj u)) c₁ (h.step _ _ _ _ _ pz)
      refine ⟨c', ?_, w.clear, fun i => ?_, fun i rid => ?_, fun z m => w.old z (List.mem_cons_of_mem _ m), fun i m => ?_, fun i run x' z l m => ?_⟩
      · rw [each_succ, if_pos h0, ran_then o r₀, ran_then o r, ran_pure]
        refine congrArg (·, c') (funext fun j => ?_)
        refine Fin.cases (if_pos h0).symm (fun j => ?_) j
        simp only [Fin.cons_succ, same _ (ne j)]
      · rw [w.desk]
        by_cases u : i = e 0
        · subst u; rw [if_neg out, if_pos ((mem _).2 (.inl ⟨rfl, h0⟩))]; simp only [c₁, update_self]
        · simp only [mem, u, false_and, false_or, same i u, c₁, update_of_ne u]
      · rw [w.ages, ages_cons]
        by_cases u : i = e 0
        · subst u; rw [if_neg out, if_pos ((mem _).2 (.inl ⟨rfl, h0⟩)), aged, if_pos rfl]; rfl
        · simp only [mem, u, false_and, false_or, same i u, aged, if_neg (Ne.symm u), Option.toList_none, List.nil_append]
      · rcases (mem i).1 m with ⟨rfl, -⟩ | m
        · exact ⟨_, w.old _ (List.mem_cons_self ..)⟩
        · obtain ⟨x', u⟩ := w.new i m; exact ⟨x', same i (off i m) ▸ u⟩
      · rcases w.only _ _ _ _ _ m with u | ⟨u, v⟩
        · rcases List.mem_cons.1 u with u | u
          · cases u; exact .inr ⟨(mem _).2 (.inl ⟨rfl, h0⟩), rfl⟩
          · exact .inl u
        · exact .inr ⟨(mem _).2 (.inr u), v.trans (by rw [same i (off i u)])⟩
    · obtain ⟨c', r, w⟩ := ih (fun j => e j.succ) (fun _ _ u => Fin.succ_injective _ (inj u)) c h
      have : s ∩ univ.image e = s ∩ univ.image fun j : Fin n => e j.succ := ext fun i => by rw [mem]; simp [h0]
      refine ⟨c', ?_, this ▸ w⟩
      rw [each_succ, if_neg h0, ran_then o (ran_pure o _ c), ran_then o r, ran_pure]
      refine congrArg (·, c') (funext fun j => ?_)
      exact Fin.cases (if_neg h0).symm (fun j => rfl) j
theorem ran_toEach (f : Flat o) {s : Finset (Party G)} {x : Party G → Order G} {c : Config (layered W)} (h : Clear c) {y d}
    (e : ∀ i ∈ s, stepAt o c i (.inr (x i)) = (y i, d i)) :
    ∃ c', ran o (toEach W s x) c = (fun i => if i ∈ s then y i else {}, c') ∧ Went s y d c c' := by
  obtain ⟨c', r, w⟩ := ran_some f s x id injective_id c h
  rw [image_id, inter_univ] at w
  refine ⟨c', r.trans (congrArg (·, c') (funext fun i => ite_congr rfl (fun u => congrArg Prod.fst (e i u)) fun _ => rfl)), w.clear,
    fun i => (w.desk i).trans (ite_congr rfl (fun u => congrArg Prod.snd (e i u)) fun _ => rfl),
    fun i rid => (w.ages i rid).trans (congrArg (· ++ _) (ite_congr rfl (fun u => by rw [e i u]) fun _ => rfl)), w.old,
    fun i u => by have := w.new i u; rwa [e i u] at this, fun i run x' z l m => (w.only _ _ _ _ _ m).imp_right fun u => ⟨u.1, by rw [u.2, e i u.1]⟩⟩

/-- The board is clear, marks name the sessions M, each record was stored, and no party has an armed entry. -/
structure Tidy (M : Task G → Dig → Prop) (c : Config (layered W)) : Prop where
  (clear : Clear c) (marks : ∀ t rid, Ran c.log t rid → M t rid) (stored : ∀ i, ∀ z ∈ (c.state i).2.records, Stored c.log z.1)
  armed : ∀ i, (c.state i).2.armed = []
theorem Tidy.went {M s y d} {c c' : Config (layered W)} (h : Tidy M c) (w : Went s y d c c') (hm : ∀ i ∈ s, ∀ m ∈ (y i).mark, M m.1 m.2.1)
    (hr : ∀ i ∈ s, (d i).armed = [] ∧ ∀ z ∈ (d i).records, z ∈ (c.state i).2.records ∨ (y i).stored = some z.1) : Tidy M c' := by
  refine ⟨w.clear, fun t rid ⟨i, run, x, z, n, l, m, e⟩ => ?_, fun i z m => ?_, fun i => ?_⟩
  · exact (w.only _ _ _ _ _ m).elim (fun u => h.marks _ _ ⟨_, _, _, _, _, _, u, e⟩) fun u => hm i u.1 (t, rid, n) (u.2 ▸ e)
  · have up (u : z ∈ (c.state i).2.records) : Stored c'.log z.1 := let ⟨_, _, _, _, _, a, b⟩ := h.stored i z u; ⟨_, _, _, _, _, w.old _ a, b⟩
    rw [w.desk] at m
    split_ifs at m with u
    · exact ((hr i u).2 z m).elim up fun v => let ⟨_, a⟩ := w.new i u; ⟨_, _, _, _, _, a, v⟩
    · exact up m
  · rw [w.desk]; split_ifs with u; exacts [(hr i u).1, h.armed i]
/-- One input for process p. -/
theorem give_at {c : Config (layered W)} {i p x} {a b : Seat G} {w z} (ar : (c.state i).2.armed = []) (ha : (c.state i).2.procs p = some a)
    (e : eval (wishes o i) (a.take i W [] x) = some (w, b, z)) (hd : b.proc.depth ≠ 0) :
    stepAt o c i (.inr (.give p x)) = ({ word := w, mark := some (b.proc.t, b.proc.rid, a.proc.age), stored := z.map (·.1) }, { (c.state i).2 with
      records := (c.state i).2.records ++ z.toList, procs := update (c.state i).2.procs p (some { b with proc.age := a.proc.age + 1 }) }) := by
  simp only [stepAt, Desk.step, ar, ha, eval_bind, e, eval_pure, if_neg hd]
/-- An old party of a resharing ends with its message of round 6. -/
def Ends (t : Task G) (i : Party G) (d : ℕ) : Prop := (∃ S key ρ, t = .reshare S key ρ) ∧ i ∉ t.receivers ∧ d = 5
theorem eval_reply_on {t : Task G} {rid th : Dig} {d i} {a : Seat G} (h : Stand t rid th d a.proc) {r handed tags sum list}
    (hl : list i = o (.inl (.inr (.hash (.part handed tags sum))))) (hsum : sum = if d = 1 then none else some (dueAt (inner o) 0 .view th (tagging t d) i))
    (hw : ∀ x, wideOf (o (.inr (.wide x))) = 0) {th' : Dig} (e' : th' = o (.inl (.inr (.hash (.view th r (only (tagging t d) list)))))) {b y m z}
    (e : eval (needsAt (inner o) i (bare G i) rid th th') (replied i t a.proc.memory a.share rid 0 r handed tags) = ((.sent b, y), m, z)) (hb : m.batch.isSome) :
    let p := { a.proc with th := th', past := r :: a.proc.past, memory := m }; let s := tagging t (d + 1)
    ∃ hs l, (¬ Ends t i (d + 1) → l = true) ∧ eval (wishes o i) (a.reply i W r handed tags sum list) = some (.sealed ((others s i).map fun k => markAt (inner o) 0 .view i k th', hs,
      under (o (.inl (.inr (.cover .view (dueAt (inner o) 0 .view th' s i) th' i)))) (List.replicate 48 0 ++ p.bytes i (formOf W) b 0 y)),
      { a with proc := { p with live := l } },
      z.map fun x => (x.1, x.2, fun j => if j ∈ G.members x.1.committee then a.ring j else none)) := by
  intro p s
  have dp : p.depth = d + 1 := (h.next th' r a.proc.age hb).depth
  obtain ⟨⟨t₀, src, nn, rid₀, fst, th₀, past, age, live, mem, ph, qk⟩, ring, share, snt⟩ := a
  obtain ⟨h₁, h₂, h₃, h₄, hd, -⟩ := h
  dsimp only at h₁ h₂ h₃ h₄ e
  subst h₁ h₂ h₃ h₄
  have old' {γ : Type} (q : Steps G γ) : eval (wishes o i) (old ring q) = eval (wants (inner o) i (bare G i)) q := eval_old _ [] _
  have ec (l) := wants_close (o := inner o) (i := i) keyed_bare .view th' s l (p.bytes i (formOf W) b 0 y)
  choose hs ec using ec
  have wd (s v) : eval (α := Vals) (wishes o i) (wish (.wide s v)) = 0 := hw _
  have e₁ : eval (α := Dig) (wishes o i) (old ring (want (.hash (.part handed tags sum)))) = list i := hl.symm
  have e₂ (y) : eval (α := Bool) (wishes o i) (old ring (want (.due th₀ (tagging t₀ d) y))) = decide (y = dueAt (inner o) 0 .view th₀ (tagging t₀ d) i) := by
    rw [old']; exact wants_due keyed_bare ..
  have e₃ : eval (α := Dig) (wishes o i) (old ring (want (.hash (.view th₀ r (only (tagging t₀ d) list))))) = th' := e'.symm
  have go (a' : Seat G) (h : a'.proc.rid = rid₀) : eval (wishes o i) ((replied i t₀ mem share rid₀ 0 r handed tags).via (a'.needs i th₀ th')) =
      ((.sent b, y), m, z) := by rw [eval_via, needs_eq, h, e]
  have e₄ (l x) : eval (α := Closed) (wishes o i) (old ring (want (.close .view th' s l x))) = wants (inner o) i (bare G i) (.close .view th' s l x) := rfl
  have fin (c : Prop) [Decidable c] [Decidable ¬ c] (e : c → Ends t₀ i p.depth) (f : Closed → Bool → Result G) : ∃ hs l, (¬ Ends t₀ i (d + 1) → l = true) ∧
      f (eval (α := Closed) (wishes o i) (old ring (want (.close .view th' (tagging t₀ p.depth) (decide c) (p.bytes i (formOf W) b 0 y))))) (decide ¬ c) =
        f ((others s i).map fun k => markAt (inner o) 0 .view i k th', hs,
          under (o (.inl (.inr (.cover .view (dueAt (inner o) 0 .view th' s i) th' i)))) (List.replicate 48 0 ++ p.bytes i (formOf W) b 0 y)) l := by
    rw [dp] at e ⊢; exact ⟨hs _, _, fun u => decide_eq_true fun v => u (e v), by rw [e₄, ec]⟩
  unfold Seat.reply
  rw [eval_bind, e₁, if_neg (not_not.2 rfl)]
  subst hd
  by_cases u : Proc.depth ⟨t₀, src, nn, rid₀, fst, th₀, past, age, true, mem, ph, qk⟩ = 1
  case' pos => rw [if_pos u] at hsum; dsimp only; rw [if_pos u, eval_bind, eval_pure, hsum, if_neg (not_not.2 Option.isNone_none), eval_bind]
  case' neg => rw [if_neg u] at hsum; dsimp only; rw [if_neg u, eval_bind, hsum, Option.elim_some, e₂, if_neg (not_not.2 (decide_eq_true rfl)), eval_bind]
  all_goals
    rw [e₃]
    split_ifs <;> simp only [eval_bind, eval_pure, wd] <;> rw [go _ rfl] <;> simp only [eval_bind, eval_pure] <;>
      exact fin _ (fun v => ⟨by have := v.1.1; cases t₀ <;> simp_all, v.1.2, v.2⟩) fun c l => some (.sealed c, ⟨{ p with live := l }, ring, share, snt⟩, _)
end MoulinHelped.Sealed.Keys.Seen
