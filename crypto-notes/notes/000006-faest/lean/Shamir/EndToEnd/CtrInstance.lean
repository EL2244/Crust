import Shamir.EndToEnd.CtrLaw
import Rep3.EndToEnd.Fixed
import Rep3.Basic.Fields
/-! One real instance against one instance of the distinguisher. For each hidden stream, the string of its first holder is unseen, and
is not needed until all honest members have joined. -/
namespace Faest.Shamir.E2E.Ctr
open Rep3 (K Output)
open SetUp
open List (finRange)
variable (D : Scenario)

abbrev St := Strings D.G.n
abbrev Early := StreamId D.G.n → Option Seed

def secret : List (StreamId D.G.n) := D.ids.filter (hidden D.corrupted)
def holder (s : StreamId D.G.n) : Option D.G.Party := (finRange D.G.n).find? (s.heldBy ·)
/-- The hidden streams whose first holder is i. -/
def leads (i : D.G.Party) (s : StreamId D.G.n) : Bool := s ∈ secret D ∧ holder D s = some i

def others (f : D.G.Party → St D) (s : StreamId D.G.n) : Seed :=
  (sum fun j => if holder D s = some j then 0 else times (s.heldBy j) (f j s).1,
   sum fun j => if holder D s = some j then 0 else times (s.heldBy j) (f j s).2)

def shift (f : D.G.Party → St D) (x : St D) : St D := fun s => ((x s).1 + (others D f s).1, (x s).2 + (others D f s).2)

def streamOf (job : Job D.G) (f : D.G.Party → St D) (x : St D) : Streams D.G.n := fun s =>
  (if s ∈ secret D then blockBits D.counter (D.length job) (shift D f x s) else 0).getLsbD

def log (m : Move D.G) (I : Instance D.G) : Instance D.G := { I with history := I.history ++ [m.action] }

def enter (i : D.G.Party) (f : St D) (m : Move D.G) (I : Instance D.G) : Instance D.G :=
  ⟨I.history ++ [m.action], fun j => if j = i then f else I.fresh j, fun j => if j = i then m.pk else I.pk j, I.streams⟩

def close (job : Job D.G) (I : Instance D.G) (x : St D) : Instance D.G := { I with streams := some (streamOf D job I.fresh x) }

def newcomer (m : Move D.G) (I : Instance D.G) : Option D.G.Party :=
  match m.action with
  | .join i _ _ => if i ∈ D.corrupt ∨ (joined I.history i).isSome then none else some i
  | _ => none

def viewOf (job : Job D.G) (I : Instance D.G) : View D.G.n Output :=
  I.streams.elim (D.setUpView job I) fun σ => (D.setting job I).real (fun i => D.protocol job (I.pk i) i) D.ids σ I.history

def orElse (p : Early D) (x : St D) : St D := fun s => (p s).getD (x s)
def fillOn (S : StreamId D.G.n → Bool) (p : Early D) (y : St D) : Early D := fun s => if S s then some ((p s).getD (y s)) else p s

/-- A move of the distinguisher, if the strings p were drawn early. -/
noncomputable def step (m : Move D.G) (I : Instance D.G) (p : Early D) (K : Instance D.G → Early D → Rat) : Rat :=
  (newcomer D m I).elim (K (log D m I) p) fun i => avg fun a : St D =>
    if allJoined D.corrupted (I.history ++ [m.action]) then
      avg fun x : St D => K (close D m.job (enter D i (clip D.ids a) m I) (orElse D p x)) fun _ => none
    else K (enter D i (clip D.ids a) m I) p

abbrev ctr (_job : Job D.G) : StreamId D.G.n → Seed → Rep3.Stream := fun _ => ctrStream D.counter

noncomputable def realStep (m : Move D.G) (N : Net D.G.n Output) (K : Net D.G.n Output → Rat) : Rat :=
  avg fun a : St D => K (N.act D.corrupted (fun i => (D.protocol m.job m.pk).start D.ids (ctr D m.job) (clip D.ids a) i) m.action)

theorem step_avg (m I p) (K : St D → Instance D.G → Early D → Rat) :
    step D m I p (fun I p => avg fun x => K x I p) = avg fun x => step D m I p (K x) := by
  unfold step
  cases newcomer D m I with
  | none => rfl
  | some i =>
    simp only [Option.elim_some]
    refine Eq.trans (avg_congr fun a => ?_) (avg_comm _)
    split
    · exact avg_comm _
    · rfl

theorem orElse_fill (S p y x) : orElse D (fillOn D S p y) x = orElse D p (mix S y x) := by
  funext s; simp only [orElse, fillOn, mix]; split <;> simp

theorem step_defer (m I p S) {K : Instance D.G → Early D → Rat} (h : ∀ I, K I p = avg fun y => K I (fillOn D S p y)) :
    step D m I p K = avg fun y => step D m I (fillOn D S p y) K := by
  unfold step
  cases newcomer D m I with
  | none => exact h _
  | some i =>
    simp only [Option.elim_some]
    refine Eq.trans (avg_congr fun a => ?_) (avg_comm _)
    split
    · simp only [orElse_fill]
      exact (avg_mix S fun x => K (close D m.job (enter D i (clip D.ids a) m I) (orElse D p x)) fun _ => none).symm
    · exact h _

def withX (f : D.G.Party → St D) (x : St D) (i : D.G.Party) : St D := mix (leads D i) x (f i)

def code (job : Job D.G) (I : Instance D.G) (x : St D) (i : D.G.Party) : Bits → Input → Proc D.G.n Output :=
  (D.protocol job (I.pk i)).start D.ids (ctr D job) (withX D I.fresh x i) i

def known (h : List (Action D.G.n)) (s : StreamId D.G.n) : Bool := (holder D s).any fun i => leads D i s && (joined h i).isSome

def Rel (job : Job D.G) (N : Net D.G.n Output) (I : Instance D.G) (p : Early D) : Prop :=
  ∃ x, N = netAfter D.corrupted (code D job I x) I.history ∧
    if allJoined D.corrupted I.history then job.Proper ∧ I.streams = some (streamOf D job I.fresh x)
    else I.streams = none ∧ p = fun s => if known D I.history s then some (x s) else none

variable {D}

theorem known_iff {h s} : known D h s = true ↔ ∃ i, leads D i s = true ∧ (joined h i).isSome = true := by
  simp only [known, Option.any_eq_true, Bool.and_eq_true]
  exact ⟨fun ⟨i, _, a⟩ => ⟨i, a⟩, fun ⟨i, a, b⟩ => ⟨i, (of_decide_eq_true a).2, a, b⟩⟩

theorem leads_unique {i j s} (a : leads D i s = true) (b : leads D j s = true) : i = j :=
  Option.some.inj ((of_decide_eq_true a).2.symm.trans (of_decide_eq_true b).2)

theorem hidden_iff {n} {c : Members n} {s} : hidden c s = true ↔ ∀ i, s.heldBy i = true → c i = false := by
  simp only [hidden, List.all_eq_true, List.mem_finRange, true_imp_iff]
  exact forall_congr' fun i => by cases c i <;> cases s.heldBy i <;> simp

theorem leads_hidden {i s} (a : leads D i s = true) : hidden D.corrupted s = true := (List.mem_filter.1 (of_decide_eq_true a).1).2

theorem leads_honest {i s} (a : leads D i s = true) : D.corrupted i = false :=
  hidden_iff.1 (leads_hidden a) i (List.find?_some (p := (s.heldBy ·)) (of_decide_eq_true a).2)

theorem rel_start (hD : D.Standard) (job) : Rel D job {} {} fun _ => none := by
  refine ⟨fun _ => (0, 0), rfl, (ite_eq_right fun h : allJoined D.corrupted [] = true => ?_).mpr ⟨rfl, funext fun s => ?_⟩⟩
  · obtain ⟨-, -, -, a, b, c, -⟩ := hD
    have := Rep3.E2E.Fixed.length_le (List.nodup_finRange D.G.n) (m := D.corrupt) fun i _ => Decidable.byContradiction fun n =>
      Bool.false_ne_true (allJoined_iff.1 h i (decide_eq_false n))
    rw [List.length_finRange] at this; omega
  · rw [ite_eq_right fun h => by obtain ⟨i, -, e⟩ := known_iff.1 h; cases e]

theorem sum_split {n} (a : Fin n) (v : K) (f g : Fin n → K) (h : ∀ j, f j = (if a = j then v else 0) + g j) : sum f = v + sum g := by
  rw [funext h, sum, Rep3.total_add]
  congr 1
  have nd := List.nodup_finRange n
  have m := List.mem_finRange a
  generalize finRange n = l at nd m
  induction l with
  | nil => cases m
  | cons b l ih =>
    rw [List.nodup_cons] at nd
    by_cases e : a = b
    · subst e; rw [Rep3.total_cons, ite_eq_left rfl, Rep3.total_eq_zero fun j hj => ite_eq_right fun (x : a = j) => nd.1 (x ▸ hj), Rep3.K.add_zero]
    · rw [Rep3.total_cons, ite_eq_right e, ih nd.2 ((List.mem_cons.1 m).resolve_left e), Rep3.K.zero_add]

theorem Rel.view {job N I p} (r : Rel D job N I p) (reads : ∀ pk, job.Proper → (D.protocol job pk).Reads D.ids (D.length job)) :
    N.view D.corrupted = viewOf D job I := by
  obtain ⟨x, rfl, r⟩ := r
  have open_ (i s) (e : hidden D.corrupted s = false) : withX D I.fresh x i s = I.fresh i s :=
    ite_eq_right fun h => by rw [leads_hidden h] at e; cases e
  have hf (i j) (e : D.corrupted j = true) : strings D.ids (withX D I.fresh x i) i j = strings D.ids (I.fresh i) i j := by
    unfold strings
    rw [List.flatMap_def, List.flatMap_def, List.map_congr_left fun s hs => ?_]
    rw [open_ i s]
    cases h : hidden D.corrupted s
    · rfl
    · have := (List.mem_filter.1 hs).2
      rw [Bool.and_eq_true] at this
      rw [hidden_iff.1 h j this.2] at e; cases e
  split at r
  case isFalse e =>
    rw [viewOf, r.1]
    exact view_congr (π := fun i => D.protocol job (I.pk i) i) hf fun y => absurd y e
  rw [viewOf, r.2]
  refine view_congr (π := fun i => D.protocol job (I.pk i) i) hf fun _ i ident input a a' hi ha => ?_
  refine reads _ r.1 _ _ _ _ _ fun s hs held k h1 => ?_
  have mem {j} (e : s.heldBy j = true) : s ∈ common D.ids j i := List.mem_filter.2 ⟨hs, by simp [e, held]⟩
  show ctr D job s (seedOf D.ids (withX D I.fresh x i) i a s) k = (if hidden D.corrupted s = true then streamOf D job I.fresh x s
    else ctrStream D.counter (seedOf D.ids (I.fresh i) i a' s)) k
  replace ha : Received D.corrupted D.ids (withX D I.fresh x) I.fresh i a a' := ha
  rcases Bool.eq_false_or_eq_true (hidden D.corrupted s) |>.symm with h | h
  · have : seedOf D.ids (withX D I.fresh x i) i a s = seedOf D.ids (I.fresh i) i a' s := by
      simp only [seedOf, open_ i s h]
      have e (b) (hb : b = 0 ∨ b = 1) (j) (hj : j ≠ i) : times (s.heldBy j) ((a j).getD (2 * (common D.ids j i).idxOf s + b) 0) =
          times (s.heldBy j) ((a' j).getD (2 * (common D.ids j i).idxOf s + b) 0) := by
        have := ha j hj
        cases e : s.heldBy j
        · rfl
        split at this
        · rw [this]
        · rw [this.1, this.2]
          obtain rfl | rfl := hb
          · rw [(strings_get (mem e) _).1, (strings_get (mem e) _).1, open_ j s h]
          · rw [(strings_get (mem e) _).2, (strings_get (mem e) _).2, open_ j s h]
      congr 2 <;> funext j <;> split <;> first | rfl | exact e _ (by simp) j ‹_›
    simp only [this, h, Bool.false_eq_true, ite_false]
  · have sec : s ∈ secret D := List.mem_filter.2 ⟨hs, h⟩
    obtain ⟨i₀, e₀⟩ : ∃ i₀, holder D s = some i₀ :=
      Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨i, List.mem_finRange i, held⟩)
    have held₀ : s.heldBy i₀ = true := List.find?_some (p := (s.heldBy ·)) e₀
    have val (j) : withX D I.fresh x j s = if i₀ = j then x s else I.fresh j s := by
      simp only [withX, mix, leads, sec, e₀, true_and, Option.some.injEq, decide_eq_true_eq]
    have : seedOf D.ids (withX D I.fresh x i) i a s = shift D I.fresh x s := by
      have got (j) (hj : j ≠ i) (e : s.heldBy j = true) : a j = strings D.ids (withX D I.fresh x j) j i := by
        have := ha j hj
        rw [hidden_iff.1 h j e] at this
        exact this.1
      simp only [seedOf, shift, others, e₀, Option.some.injEq]
      congr 1 <;> refine sum_split i₀ _ _ _ fun j => ?_ <;> by_cases hj : j = i
      · subst hj; rw [ite_eq_left rfl, val]; split <;> simp [times, held]
      · rw [ite_eq_right hj]
        cases e : s.heldBy j
        · rw [ite_eq_right fun (x : i₀ = j) => by rw [← x, held₀] at e; cases e]; simp [times]
        · rw [got j hj e, (strings_get (mem e) _).1, val]; split <;> simp [times]
      · subst hj; rw [ite_eq_left rfl, val]; split <;> simp [times, held]
      · rw [ite_eq_right hj]
        cases e : s.heldBy j
        · rw [ite_eq_right fun (x : i₀ = j) => by rw [← x, held₀] at e; cases e]; simp [times]
        · rw [got j hj e, (strings_get (mem e) _).2, val]; split <;> simp [times]
    simp only [this, h, ite_true, streamOf, sec, ctrStream, blockBits, getLsbD_bvOfFn, h1, decide_true, Bool.true_and]

theorem corrupted_iff {i} : D.corrupted i = true ↔ i ∈ D.corrupt := decide_eq_true_iff

/-- A move in which no honest member joins for the first time. -/
theorem Rel.log {m : Move D.G} {N I p} (r : Rel D m.job N I p) (e : newcomer D m I = none) (k) :
    Rel D m.job (N.act D.corrupted k m.action) (log D m I) p := by
  obtain ⟨x, rfl, r⟩ := r
  have idle {i a b} (h : m.action = .join i a b) : D.corrupted i = true ∨ (joined I.history i).isSome = true :=
    Or.imp_left corrupted_iff.2 (Decidable.byContradiction fun n : ¬ (i ∈ D.corrupt ∨ (joined I.history i).isSome = true) => by
      simp only [newcomer, h, ite_eq_right n] at e; cases e)
  have same (j) (hj : D.corrupted j = false) : (joined (I.history ++ [m.action]) j).isSome = (joined I.history j).isSome := by
    cases h : m.action with
    | join i a b =>
      by_cases y : i = j
      · subst y; simp [(idle h).resolve_left (by simp [hj])]
      · simp [y]
    | _ => simp
  have all : allJoined D.corrupted (I.history ++ [m.action]) = allJoined D.corrupted I.history := by
    rw [Bool.eq_iff_iff, allJoined_iff, allJoined_iff]
    exact forall_congr' fun j => forall_congr' fun hj => by rw [same j hj]
  have kn : known D (I.history ++ [m.action]) = known D I.history := by
    funext s
    rw [Bool.eq_iff_iff, known_iff, known_iff]
    exact exists_congr fun i => and_congr_right fun h => by rw [same i (leads_honest h)]
  refine ⟨x, Eq.trans ?_ (netAfter_snoc _ (code D m.job I x) _ _).symm, ?_⟩
  · cases h : m.action with
    | join i a b => rw [join_idle _ _ (idle h), join_idle _ _ (idle h)]
    | _ => rfl
  · simp only [Ctr.log, all, kn]; exact r

theorem step_real {m : Move D.G} {N I p} (r : Rel D m.job N I p) (proper : ∀ i a b, m.action = .join i a b → m.job.Proper)
    {K : Instance D.G → Early D → Rat} {K' : Net D.G.n Output → Rat} (defer : ∀ S I, K I p = avg fun y => K I (fillOn D S p y))
    (next : ∀ N I p, Rel D m.job N I p → K' N = K I p) : realStep D m N K' = step D m I p K := by
  cases e : newcomer D m I with
  | none => simp only [realStep, step, e, Option.elim_none, next _ _ _ (r.log e _), avg_const]
  | some i =>
  obtain ⟨ident, input, hm, hc, hj⟩ : ∃ a b, m.action = .join i a b ∧ i ∉ D.corrupt ∧ ¬ (joined I.history i).isSome = true := by
    unfold newcomer at e; split at e
    next a b hm =>
      split at e
      next => cases e
      next n => cases e; exact ⟨a, b, hm, n ∘ .inl, n ∘ .inr⟩
    next => cases e
  obtain ⟨x, rfl, r⟩ := r
  rw [ite_eq_right fun h => hj (allJoined_iff.1 h i (decide_eq_false hc))] at r
  have fresh {s} (h : leads D i s = true) : known D I.history s = false := Bool.eq_false_iff.2 fun k => by
    obtain ⟨j, a, b⟩ := known_iff.1 k
    exact hj (leads_unique h a ▸ b)
  rw [step_defer D m I p (leads D i) (defer _), realStep, ← avg_mix (leads D i)]
  refine avg_congr fun y => ?_
  simp only [step, e, Option.elim_some]
  refine avg_congr fun a => ?_
  have net (x' : St D) (h1 : ∀ s, known D I.history s = true → x' s = x s) (h2 : ∀ s, leads D i s = true → x' s = y s) :
      (netAfter D.corrupted (code D m.job I x) I.history).act D.corrupted
        (fun j => (D.protocol m.job m.pk).start D.ids (ctr D m.job) (clip D.ids (mix (leads D i) y a)) j) m.action =
      netAfter D.corrupted (code D m.job (enter D i (clip D.ids a) m I) x') (I.history ++ [m.action]) := by
    rw [netAfter_snoc, netAfter_congr (code := code D m.job I x) (code' := code D m.job (enter D i (clip D.ids a) m I) x') fun j _ z => ?_]
    · have : clip D.ids (mix (leads D i) y a) = mix (leads D i) x' (clip D.ids a) := by
        funext s
        cases h : leads D i s
        · simp [clip, mix, h]
        · simp [clip, mix, h, h2 s h, (List.mem_filter.1 (of_decide_eq_true h).1).1]
      simp only [hm, Net.act, code, enter, withX, ite_true, this]
    · have n : j ≠ i := fun w => hj (w ▸ z)
      have : mix (leads D j) x (I.fresh j) = mix (leads D j) x' (I.fresh j) := by
        funext s
        cases h : leads D j s
        · simp [mix, h]
        · simp [mix, h, h1 s (known_iff.2 ⟨j, h, z⟩)]
      simp only [code, enter, withX, ite_eq_right n, this]
  have h1 (z : St D) (s) (h : known D I.history s = true) : orElse D (fillOn D (leads D i) p y) z s = x s := by
    simp only [orElse, fillOn, r.2, h, ite_true]; split <;> rfl
  have h2 (z : St D) (s) (h : leads D i s = true) : orElse D (fillOn D (leads D i) p y) z s = y s := by
    simp [orElse, fillOn, r.2, h, fresh h]
  split
  next w =>
    refine (avg_const (α := St D) _).symm.trans (avg_congr fun z => ?_)
    rw [net _ (h1 z) (h2 z)]
    exact next _ _ _ ⟨_, rfl, (ite_eq_left w).mpr ⟨proper _ _ _ hm, rfl⟩⟩
  next w =>
    rw [net _ (h1 x) (h2 x)]
    refine next _ _ _ ⟨_, rfl, (ite_eq_right w).mpr ⟨r.1, funext fun s => ?_⟩⟩
    have kn : known D (I.history ++ [m.action]) s = (known D I.history s || leads D i s) := by
      rw [Bool.eq_iff_iff, Bool.or_eq_true, known_iff, known_iff, hm]
      constructor
      · rintro ⟨j, a, b⟩
        by_cases e : i = j
        · exact .inr (e ▸ a)
        · exact .inl ⟨j, a, by simpa [e] using b⟩
      · rintro (⟨j, a, b⟩ | a)
        · exact ⟨j, a, joined_mono _ b⟩
        · exact ⟨i, a, by simp⟩
    show _ = if known D (I.history ++ [m.action]) s = true then _ else _
    rw [kn]
    cases k : known D I.history s <;> cases l : leads D i s <;> simp [orElse, fillOn, r.2, k, l]

end Faest.Shamir.E2E.Ctr
