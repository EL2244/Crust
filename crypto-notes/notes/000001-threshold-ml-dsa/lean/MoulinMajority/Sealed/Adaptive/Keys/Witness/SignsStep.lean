import MoulinMajority.Sealed.Adaptive.Keys.WitnessSigns
import MoulinMajority.Sealed.Adaptive.Keys.Witness.Stores
import MoulinMajority.Sealed.Adaptive.Witness.Kept
/-! # A step of a batch on a stored share is a step of the layer for batches -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Witness
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_via eval_ask)
open MoulinMajority.Adaptive.Sessions hiding Given
variable {G : Setup} {α β : Type} {o : Tables G} {W : Gear G} {i : Party G}

/-! ## Calls along one path -/
section
variable {Q : Type} {R : Q → Type} {g g' : (x : Q) → R x} {P : Q → Prop} {p : Prog Q R α}
/-- The calls on the path at g meet P. -/
def Along (g : (x : Q) → R x) (P : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw q k => Along g P (k q.support_nonempty.some)
  | .ask x k => P x ∧ Along g P (k (g x))
theorem Asks.along (h : Asks P p) : Along g P p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih _ (h _)
  | ask x k ih => exact ⟨h.1, ih _ (h.2 _)⟩
theorem Along.bind {f : α → Prog Q R β} (h : Along g P p) (h' : Along g P (f (Hop.eval g p))) : Along g P (p >>= f) := by
  show Along g P (p.bind f)
  induction p with
  | ret a => exact h'
  | draw q k ih => exact ih _ h h'
  | ask x k ih => exact ⟨h.1, ih _ h.2 h'⟩
theorem Along.eval (h : Along g P p) (e : ∀ x, P x → g x = g' x) : eval g p = eval g' p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _ h
  | ask x k ih => rw [eval_ask, eval_ask, ← e x h.1]; exact ih _ h.2
end

/-! ## The table for batches -/
/-- It agrees with o, but that run keys of the identifier 0 are those of the identifier 1. -/
def batchTable (o : Tables G) : Sealed.Witness.Tables G
  | .inr (.keyed k (.run rid p)) => o (.inl (.inr (.keyed k (.run (if rid = 0 then 1 else rid) p))))
  | z => o (.inl z)
def Shared' : Sealed.Oracle G → Prop | .inr (.keyed _ (.run rid _)) => rid ≠ 0 | _ => True
theorem batch_at {z} (h : Shared' z) : o (.inl z) = batchTable o z := by
  rcases z with _ | _ | ⟨k, ⟨rid, p⟩ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | exact congrArg (fun r => (o (.inl (.inr (.keyed k (.run r p)))) : Dig)) (if_neg h).symm
def Fine : Want G → Prop | .runKey _ rid => rid ≠ 0 | .pub x => Shared' (.inr x) | _ => True
theorem real_fine (keys hedge) {x : Want G} (h : Fine x) : Asks Shared' (x.real i keys hedge) := by
  have m (l : List (Party G)) (f : Party G → Dig) (lb) (a b : Party G → Party G) (v) : Asks Shared' (l.mapM fun j => at' (G := G) (.keyed (f j) (.mark lb (a j) (b j) v))) := .mapM (fun _ => by exact .one trivial) l
  cases x with
  | pub | runKey => exact .one h
  | ora | hash | tag | check | expects => exact ⟨trivial, fun _ => trivial⟩
  | nonce => exact ⟨trivial, fun _ => .one trivial⟩
  | seeds => exact ⟨trivial, fun _ => ⟨trivial, fun _ => .one trivial⟩⟩
  | due => exact (m ..).bind fun _ => trivial
  | close l v s last b =>
    refine (m ..).bind fun _ => (m ..).bind fun _ => ?_
    cases last
    exacts [⟨trivial, fun _ => trivial⟩, Asks.bind (.mapM (fun _ => by exact .one trivial) _) fun _ => ⟨trivial, fun _ => trivial⟩]
theorem mapM_same {Q : Type} {R : Q → Type} {f g : α → Prog Q R β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by rw [List.mapM_cons, List.mapM_cons, h a (List.mem_cons_self ..), mapM_same fun b m => h b (List.mem_cons_of_mem _ m)]
theorem real_keys {keys keys' : Party G → Dig} (hedge) (x : Want G) (h : ∀ j ∈ peers i x, keys j = keys' j) : x.real i keys hedge = x.real i keys' hedge := by
  cases x with
  | runKey j | tag j | check j | expects _ j => have e := h j (List.mem_singleton_self j); dsimp only [Want.real]; rw [e]
  | close l v s last b =>
    have e₁ := mapM_same (f := fun j => at' (G := G) (.keyed (keys j) (.mark l i j v))) (g := fun j => at' (.keyed (keys' j) (.mark l i j v))) fun j (m : j ∈ others s i) => by rw [h j m]
    have e₂ := mapM_same (f := fun j => at' (G := G) (.keyed (keys j) (.mark l j i v))) (g := fun j => at' (.keyed (keys' j) (.mark l j i v))) fun j (m : j ∈ others s i) => by rw [h j m]
    dsimp only [Want.real]; erw [e₁, e₂]
  | due v s =>
    have e := mapM_same (f := fun j => at' (G := G) (.keyed (keys j) (.mark .view j i v))) (g := fun j => at' (.keyed (keys' j) (.mark .view j i v))) fun j (m : j ∈ others s i) => by rw [h j m]
    dsimp only [Want.real]; erw [e]
  | _ => rfl
theorem answer_fine {s : Store G} {κ : Ring G} {keys} (hK : ∀ j, keyAt o W i s j (κ j) = keys j) (x) (h : Fine x) :
    answers o W i s (.old κ x) = eval (batchTable o) (x.real i keys s.1.2) := by
  rw [answers_old, real_keys (keys' := keys) _ x fun j m => (look_key _ m).trans (hK j)]
  exact (real_fine _ _ h).eval fun _ => batch_at

/-! ## A process of a batch -/
/-- The process is on the task t, and has an identifier other than 0 unless it has taken no reply. -/
def Sound (t : Task G) (a : Proc G) : Prop := a.t = t ∧ (a.rid ≠ 0 ∨ a.memory = {})
def Lands (g : (x : Want G) → x.Ans) (t : Task G) (p : Steps G (Option (Word G × Proc G))) : Prop := ∀ y ∈ eval g p, Sound t y.2
section
variable {g : (x : Want G) → x.Ans} {t : Task G}
theorem Lands.none : Lands g t (pure none) := fun _ u => by cases u
theorem Lands.some {w} {b : Proc G} (h : Sound t b) : Lands g t (pure (some (w, b))) := fun _ u => by cases u; exact h
theorem Lands.ite {c : Prop} [Decidable c] {p q} (h : c → Lands g t p) (h' : Lands g t q) : Lands g t (if c then p else q) := by
  split_ifs with u
  exacts [h u, h']
theorem Lands.bind' {p : Steps G α} {f} (h : Lands g t (f (eval g p))) : Lands g t (p >>= f) := fun y u => h y (by rwa [eval_bind] at u)
theorem Lands.bind {p : Steps G α} {f} (h : ∀ a, Lands g t (f a)) : Lands g t (p >>= f) := .bind' (h _)
end
variable (g : (x : Want G) → x.Ans) {t : Task G} {a : Proc G} (s : Sound t a) (named : ∀ u, g (.hash (.rid a.t u)) ≠ (0 : Dig)) (D : Form G Unit) (l : Shares G)
  (ar : List (Request (types G Unit))) (x : Input G Unit)
include s named
theorem take_sound : Lands g t (a.take i D l ar x) := by
  have busy (w : a.waits = true) : a.rid ≠ 0 := s.2.resolve_right fun e => by simp [Proc.waits, e] at w
  refine .ite (fun _ => .none) ?_
  cases x with
  | first u v => exact .ite (fun _ => .bind fun _ => .ite (fun _ => .some s) (.bind' (.bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ =>
      .some ⟨s.1, .inl (named _)⟩))) .none
  | reply r h tags sum list =>
    refine .ite (fun w => .bind fun _ => .ite (fun _ => .some s) ?_) .none
    have z := busy w
    have (c : Bool) : Lands g t (if ¬ c ∨ r.request.1 ≠ [] then a.drop .nothing else do
        let th ← want (.hash (.view a.th r (only (taggers a.t a.depth) list)))
        let y ← a.inner i D l (← a.coins i r.sid) a.th th 0 (.inr (.reply r h tags))
        let a := { a with th := th, past := r :: a.past, memory := y.2 }
        match y.1.1 with
        | .sent b => do
          let last := i ∉ a.t.signers ∧ commits a.memory
          let z ← want (.close .view th (taggers a.t a.depth) last (a.bytes i D b (← want (.seeds a.source a.first)) y.1.2))
          pure (some (.sealed z, { a with live := ¬ last }))
        | .complaint j => a.drop (.complaint j)
        | _ => if ready a.memory then pure (some (.nothing, a)) else a.drop .nothing) := by
      refine .ite (fun _ => .some s) (.bind fun _ => .bind fun _ => .bind fun y => ?_)
      dsimp only; split
      exacts [.bind fun _ => .bind fun _ => .some ⟨s.1, .inl z⟩, .some ⟨s.1, .inl z⟩, .ite (fun _ => .some ⟨s.1, .inl z⟩) (.some ⟨s.1, .inl z⟩)]
    exact .ite (fun _ => .bind this) (.bind this)
  | handed m => exact .ite (fun _ => .bind fun _ => .some s) .none
  | stop => exact .ite (fun _ => .ite (fun _ => .none) (.bind fun _ => .bind fun _ => .bind fun _ => .some s)) .none
  | sign k r =>
    refine .ite (fun w => ?_) .none
    have z : a.rid ≠ 0 := s.2.resolve_right fun e => by simp [ready, e] at w
    unfold Proc.sign; split
    · refine .bind fun _ => .bind fun y z' u => ?_
      rw [eval_pure] at u; split_ifs at u <;> cases u; exact ⟨s.1, .inl z⟩
    · exact .none
  | online k x tags =>
    show Lands g t (a.online i D l k x tags)
    unfold Proc.online; split
    · rename_i e
      have z : a.rid ≠ 0 := s.2.resolve_right fun v => by rw [v] at e; cases e
      split
      exacts [.bind fun _ => .bind fun _ => .some ⟨s.1, .inl z⟩, .none]
    · exact .none
theorem take_fine : Along g Fine (a.take i D l ar x) := by
  have busy (w : a.waits = true) : a.rid ≠ 0 := s.2.resolve_right fun e => by simp [Proc.waits, e] at w
  have one {x : Want G} (h : Fine x) : Asks Fine (want x) := .one h
  have inner {b : Proc G} (z : b.rid ≠ 0) (c u v k y) : Asks Fine (b.inner i D l c u v k y) := (Asks.any _).via fun x _ => by
    rcases x with _ | ⟨_, _, _ | _⟩ | _ | _ <;> first | exact ⟨trivial, fun _ => trivial⟩ | exact ⟨z, fun _ => .one trivial⟩
  have coins (y) : Asks Fine (a.coins i y) := by
    have all {n} (f : Fin n → Steps G Pair) (h : ∀ c, Asks Fine (f c)) : Asks Fine (each n f) := by
      induction n with
      | zero => trivial
      | succ n ih => rw [each_succ]; exact (h 0).bind fun _ => (ih _ fun _ => h _).bind fun _ => trivial
    unfold Proc.coins; split_ifs
    exacts [⟨trivial, fun _ => (all _ fun _ => by exact ⟨trivial, fun _ => trivial⟩).bind fun _ => trivial⟩, trivial]
  unfold Proc.take
  by_cases lv : ¬ a.live
  · rw [if_pos lv]; trivial
  rw [if_neg lv]
  cases x with
  | first u v =>
    dsimp only; split_ifs
    swap; · trivial
    refine ⟨trivial, ?_⟩
    dsimp only [Prog.bind]; split_ifs
    · trivial
    refine Along.bind (Asks.along (one (x := .hash _) trivial)) (Asks.along (Asks.bind (one trivial) fun th => ?_))
    exact Asks.bind (inner (named _) ..) fun _ => Asks.bind (one trivial) fun _ => Asks.bind (.mapM (fun _ => by exact .one trivial) _) fun _ =>
      Asks.bind (.mapM (fun _ => by exact ⟨named _, fun _ => .one trivial⟩) _) fun _ => trivial
  | reply r h tags sum list =>
    dsimp only; split_ifs with w
    swap; · trivial
    have z := busy w
    have due (S : Finset (Party G)) : Asks Fine (sum.elim (pure false) fun y => want (.due a.th S y)) := by cases sum; exacts [trivial, .one trivial]
    refine Asks.along ?_
    unfold Proc.reply Proc.drop
    dsimp only
    repeat' first | trivial | exact one trivial | exact due _ | exact inner z .. | exact coins _ | refine Asks.bind ?_ fun _ => ?_ | split
  | handed m =>
    dsimp only; split_ifs
    exacts [Asks.along (Asks.bind (.mapM (fun _ => by exact .one trivial) _) fun _ => trivial), trivial]
  | stop =>
    dsimp only; split_ifs with w
    swap; · trivial
    unfold Proc.stop; split_ifs
    exacts [trivial, Asks.along (Asks.bind (one trivial) fun _ => Asks.bind (.mapM (fun _ => by exact .one (busy w)) _) fun _ => Asks.bind (one trivial) fun _ => trivial)]
  | sign k r =>
    dsimp only; split_ifs with w
    swap; · trivial
    have z : a.rid ≠ 0 := s.2.resolve_right fun e => by simp [ready, e] at w
    unfold Proc.sign; split
    exacts [Asks.along ⟨trivial, fun _ => (inner z ..).bind fun _ => trivial⟩, trivial]
  | online k x tags =>
    show Along g Fine (a.online i D l k x tags)
    unfold Proc.online; split
    swap; · trivial
    rename_i e
    have z : a.rid ≠ 0 := s.2.resolve_right fun v => by rw [v] at e; cases e
    split
    exacts [Asks.along ⟨trivial, fun _ => (inner z ..).bind fun _ => trivial⟩, trivial]
omit s named

/-! ## One step -/
variable (i) (key : KeyInfo) (v : Vals) (κ : Ring G) (keys : Party G → Dig) (st : Store G) in
/-- The machine for batches holds the share and the keys that the machine here has stored. -/
structure Twins (s : Sealed.Store G × Sealed.Desk G Unit) (s' : Store G × Desk G) : Prop where
  (store : s.1 = ([(i, key, v)], keys, st.1.2)) (store' : s'.1 = st) (armed : s'.2.armed = s.2.armed) (records : s'.2.records = [(key, v, κ)])
  procs : ∀ p, s'.2.procs (p + 1) = (s.2.procs p).map fun a => ⟨a, κ, v, 0⟩
  sound : ∀ p, ∀ a ∈ s.2.procs p, Sound (.batch univ key 4) a
def said (y : Sealed.Said G) : Said G := { word := y.1, mark := y.2 }
/-- Each start is that of the batch. -/
def Starts (key : KeyInfo) : Command (types G Unit) ⊕ Sealed.Order G Unit → Prop | .inr (.start _ t _) => t = .batch univ key 4 | _ => True
theorem Twins.step {key v κ keys st s s'} (h : Twins i key v κ keys st s s') (hK : ∀ j, keyAt o W i st j (κ j) = keys j)
    (named : ∀ S key K u, o (.inl (.inr (.hash (.rid (.batch S key K) u)))) ≠ (0 : Dig)) {x} (fair : Starts key x) :
    let y := Sealed.Witness.stepAt (formOf W) (batchTable o) s i x; let y' := stepAt W o s' i (x.map id shifted)
    y'.1 = said y.1 ∧ Twins i key v κ keys st (s.1, y.2) y'.2 ∧ ∀ m ∈ y.1.2, m.2.1 ≠ 0 := by
  obtain ⟨s₁, d⟩ := s
  obtain ⟨s₂, d'⟩ := s'
  obtain ⟨rfl, rfl, ar, rc, pr, sd⟩ := h
  dsimp only at ar rc pr sd
  have idle : Twins i key v κ keys s₂ (([(i, key, v)], keys, s₂.1.2), d) (s₂, d') := ⟨rfl, rfl, ar, rc, pr, sd⟩
  have put {p} {o : Option (Proc G)} (u : ∀ a ∈ o, Sound (.batch univ key 4) a) {l} (e : l = d'.records) : Twins i key v κ keys s₂ (([(i, key, v)], keys, s₂.1.2), { d with procs := update d.procs p o })
      (s₂, { d' with records := l, procs := update d'.procs (p + 1) (o.map fun a => ⟨a, κ, v, 0⟩) }) := by
    refine ⟨rfl, rfl, ar, e.trans rc, fun q => ?_, fun q a m => ?_⟩ <;> by_cases c : q = p
    · subst c; simp
    · simp only [update_of_ne c, update_of_ne (show q + 1 ≠ p + 1 by omega), pr]
    · subst c; exact u a (by simpa using m)
    · exact sd q a (by simpa only [update_of_ne c] using m)
  rcases x with x | ⟨p, t, u⟩ | ⟨p, p'⟩ | ⟨p, x⟩
  · cases x <;> first | exact ⟨rfl, idle, nofun⟩ | exact ⟨rfl, ⟨rfl, rfl, congrArg (_ :: ·) ar, rc, pr, sd⟩, nofun⟩
  · obtain rfl : t = _ := fair
    intro y y'
    have hold : d'.holds i (.batch univ key 4) = some (v, κ) := by simp [Desk.holds, Task.parties, keyIn, rc]
    have same : (d'.procs (p + 1) = none ∧ (Task.batch univ key 4 : Task G).Ok ∧ i ∈ everyone (.batch univ key 4)) ↔
        (d.procs p = none ∧ Admits i [(i, key, v)] (.batch univ key 4)) := by
      simp [pr, Admits, everyone, Task.parties, share, State.share]
    simp only [y, y', Sum.map_inr, shifted, Sealed.Witness.stepAt, Sealed.Desk.step, show stepAt W o = fun s i x => stepOf W o i s x from rfl, stepOf_eq, Desk.step, hold, same]
    split_ifs
    swap; · exact ⟨rfl, idle, nofun⟩
    simp only [mates, sort_empty]
    exact ⟨rfl, put (o := some _) (fun a m => by cases m; exact ⟨rfl, .inr rfl⟩) rfl, nofun⟩
  · refine ⟨rfl, ?_, nofun⟩
    show Twins i key v κ keys s₂ (_, if d.procs p' = none then _ else d) (s₂, if d'.procs (p' + 1) = none then _ else d')
    simp only [pr, Option.map_eq_none_iff]
    split_ifs
    exacts [put (sd p) rfl, idle]
  · intro y y'
    simp only [y, y', Sum.map_inr, shifted, Sealed.Witness.stepAt, Sealed.Desk.step, stepAt, running, Desk.step, pr, eval_via, eval_map]
    cases e : d.procs p with
    | none => exact ⟨rfl, idle, nofun⟩
    | some a =>
      have sa := sd p a e
      have nm (u) : answers o W i s₂ (.old κ (.hash (.rid a.t u))) ≠ (0 : Dig) := by rw [sa.1]; exact named _ _ _ _
      have tk : Seat.take W i ⟨a, κ, v, 0⟩ d'.armed (.layer x) = Option.map (fun y => (y.1, (⟨y.2, κ, v, 0⟩ : Seat G), none)) <$>
          old κ (a.take i (formOf W) [(i, key, v)] d.armed x) := by
        unfold Seat.take; dsimp only; rw [sa.1, if_pos rfl, ar]; rfl
      have r : Asks Reads ((Seat.take W i ⟨a, κ, v, 0⟩ d'.armed (.layer x)).via (Wish.real W i s₂.1.1 s₂.1.2)) := by
        rw [tk, Hop.via_map]
        exact Asks.bind (Asks.via (P := fun x => ∀ u t j, x ≠ .send u t j) ((Asks.any _).via fun _ _ => .one nofun) fun _ => reads_wish _ _) fun _ => trivial
      have ev := (take_fine (fun x => answers o W i s₂ (.old κ x)) sa nm (formOf W) [(i, key, v)] d.armed x (i := i)).eval (answer_fine hK)
      have land := take_sound (fun x => answers o W i s₂ (.old κ x)) sa nm (formOf W) [(i, key, v)] d.armed x (i := i)
      simp only [Option.map_some, Hop.via_bind, eval_bind]
      have e' : eval (realAt o W i s₂.2) ((Seat.take W i ⟨a, κ, v, 0⟩ d'.armed (.layer x)).via (Wish.real W i s₂.1.1 s₂.1.2)) = Option.map (fun y => (y.1, (⟨y.2, κ, v, 0⟩ : Seat G), none))
          (eval (fun x => answers o W i s₂ (.old κ x)) (a.take i (formOf W) [(i, key, v)] d.armed x)) := by rw [eval_via, tk, eval_map, old, eval_via]; rfl
      erw [Prog.serve_bind, eval_bind, reads_serve r, e', ← ev]
      unfold Lands at land
      generalize eval (fun x => answers o W i s₂ (.old κ x)) (a.take i (formOf W) [(i, key, v)] d.armed x) = z at land ⊢
      rcases z with _ | ⟨w, b⟩
      · exact ⟨rfl, idle, nofun⟩
      have sb := land _ rfl
      refine ⟨rfl, put (o := some _) (fun c m => by cases m; exact sb) (List.append_nil _), fun m c => ?_⟩
      dsimp only [eval_pure] at c
      split_ifs at c with n <;> cases c
      exact sb.2.resolve_right fun e : b.memory = {} => n (by simp [Proc.depth, e])
end MoulinMajority.Adaptive.Sealed.Keys.Witness
