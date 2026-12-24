import Gyre.Engine.Proof.Shape
import Gyre.Engine.Proof.CarryDefs
/-! # After the lock: sets of attempts, and the end of key generation -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset
variable {p : Setup} {S S' α : Type}

/-- The sum of the lengths of the notes at the proper prefixes of a transcript. -/
def notesBefore : Plan S → View p → ℕ
  | _, [] => 0
  | c, e :: V => c.front.2.2.length + notesBefore (c.after e).1 V
theorem notesBefore_append (c : Plan S) (V W : View p) :
    notesBefore c (V ++ W) = notesBefore c V + notesBefore (c.run V).1 W := by
  induction V generalizing c with
  | nil => simp [notesBefore, Plan.run_nil]
  | cons e V ih => simp [notesBefore, ih, Plan.run_cons, Nat.add_assoc]
theorem notesBefore_snoc (c : Plan S) (V : View p) (e : Event p) :
    notesBefore c (V ++ [e]) = notesBefore c V + (c.run V).1.front.2.2.length := by
  simp [notesBefore_append, notesBefore]
theorem notesBefore_eq_sum (c : Plan S) (V : View p) :
    notesBefore c V = ∑ i ∈ range V.length, (c.run (V.take i)).1.front.2.2.length := by
  induction V using List.reverseRecOn with
  | nil => rfl
  | append_singleton V e ih =>
    rw [notesBefore_snoc, ih, List.length_append, List.length_singleton, sum_range_succ, List.take_left' rfl]
    congr 1
    exact sum_congr rfl fun i hi => by rw [List.take_append_of_le_length (mem_range.1 hi).le]
theorem notesBefore_map (φ : S → S') (c : Plan S) (V : View p) : notesBefore (c.map φ) V = notesBefore c V := by
  induction V generalizing c with
  | nil => rfl
  | cons e V ih => simp [notesBefore, Plan.after_map, Plan.front_map, ih]
theorem notesBefore_stop (V : View p) : notesBefore (.stop : Plan S) V = 0 := by
  induction V with
  | nil => rfl
  | cons e V ih => simp [notesBefore, Plan.stop_after, Plan.front, ih]
/-- Before the lock, and up to it, there is no note. -/
theorem Hole.notes {F : (α → Plan S) → Plan S} {w : View p → Option α} (h : Hole F w) (k : α → Plan S) (V : View p)
    (hV : ((F k).run V).2 = false) : ((F k).run V).1.front.2.2 = [] := by
  induction h generalizing V with
  | sum v F w h ih =>
    cases V with
    | nil => rfl
    | cons e V => simp only [Hole.sum_run h] at hV ⊢; cases e <;> first | exact ih _ V hV | rfl
  | coin F w h ih =>
    cases V with
    | nil => rfl
    | cons e V => simp only [Hole.coin_run h] at hV ⊢; cases e <;> first | exact ih _ V hV | rfl
  | stop w => simp [Plan.stop_run, Plan.front]
  | ends v a w h =>
    simp only [tail_run] at hV ⊢
    rcases tail_cases v V with rfl | rfl | ⟨o, W, _, e⟩ | ⟨_, e⟩
    · rfl
    · rfl
    · simp [e] at hV
    · rw [e]; rfl
theorem Hole.notesBefore {F : (α → Plan S) → Plan S} {w : View p → Option α} (h : Hole F w) (k : α → Plan S) (V : View p)
    (hV : ((F k).run V.dropLast).2 = false) : notesBefore (F k) V = 0 := by
  rw [notesBefore_eq_sum]
  refine sum_eq_zero fun i hi => ?_
  rw [h.notes k _ ((F k).unlocked_prefix ?_ hV)]; · rfl
  rw [List.dropLast_eq_take]
  exact List.take_prefix_take_left (by have := mem_range.1 hi; omega)

/-! ## Plain circuits -/
/-- A circuit after the given openings. -/
def advance : Circ S α → List (List Fq) → Circ S α
  | .ask _ k, o :: os => advance (k o) os
  | c, _ => c
theorem byShows_settle {k : α → Plan S} (hk : ∀ a, (k a).settle = (k a, false)) (c : Circ S α) (note : Note) :
    (byShows k c note).settle = (byShows k c note, false) := by cases c; exacts [hk _, rfl]
theorem show_run {v : List S} {note : Note} {k : List Fq → Plan S} (hk : ∀ o, (k o).settle = (k o, false)) (e : Event p)
    (V : View p) : (Plan.show v note k).run (e :: V) = match e with | .shown o => (k o).run V | _ => (.stop, false) := by
  rw [Plan.run_cons, Plan.after_eq]
  cases e <;> simp only [Plan.pre, hk, Bool.false_or] <;> simp [Plan.settle, Plan.stop_run]
theorem show_notes {v : List S} {note : Note} {k : List Fq → Plan S} (hk : ∀ o, (k o).settle = (k o, false)) (o : List Fq)
    (V : View p) : notesBefore (Plan.show v note k) (.shown o :: V) = note.length + notesBefore (k o) V := by
  rw [notesBefore, Plan.after_eq]; simp only [Plan.pre, hk]; rfl
/-- A run through plain openings ends beyond them, among them, or at a stop. -/
theorem byShows_run {k : α → Plan S} (hk : ∀ a, (k a).settle = (k a, false)) (c : Circ S α) (note : Note) (W : View p) :
    (∃ os a W', W = os.map .shown ++ W' ∧ advance c os = .ret a ∧ (byShows k c note).run W = (k a).run W' ∧
      notesBefore (byShows k c note) W = (if running c then note.length else 0) + notesBefore (k a) W') ∨
    (∃ os r c', W = os.map .shown ∧ advance c os = .ask r c' ∧
      (byShows k c note).run W = (byShows k (.ask r c') (if os = [] then note else []), false)) ∨
    (byShows k c note).run W = (.stop, false) := by
  induction c generalizing note W with
  | ret a => exact .inl ⟨[], a, W, rfl, rfl, rfl, by simp [running, byShows]⟩
  | ask r c ih =>
    have hs := fun o => byShows_settle hk (c o) []
    cases W with
    | nil => exact .inr (.inl ⟨[], r, c, rfl, rfl, rfl⟩)
    | cons e W =>
      rw [byShows, show_run hs]
      cases e <;> try exact .inr (.inr rfl)
      rename_i o
      rcases ih o [] W with ⟨os, a, W', e1, e2, e3, e4⟩ | ⟨os, r', c', e1, e2, e3⟩ | e
      · exact .inl ⟨o :: os, a, W', by rw [e1]; rfl, e2, e3, by rw [show_notes hs, e4, List.length_nil, ite_self, zero_add]; rfl⟩
      · exact .inr (.inl ⟨o :: os, r', c', by rw [e1]; rfl, e2, by simpa using e3⟩)
      · exact .inr (.inr e)

/-! ## Sets of attempts -/
section Spend
variable [CommRing S] [Algebra Fq S] {Γ : Suite} (G : Γ.Good) (H : Bytes → Out) (pk : PK) (t : Vec 6 Fq) (s1 : Vec 5 S) (w : ℕ)
omit [Algebra Fq S] in
theorem together_running (gates : Bool) {n lo hi : ℕ} (hn : 0 < n) (hlo : 0 < lo) {cs : List (Circ S α)} (hne : cs ≠ [])
    (h : ∀ c ∈ cs, PlainRounds c lo hi) : ¬ (∀ c ∈ cs, Ended c) ∧ running (together gates n cs) = true := by
  have h1 : ¬ ∀ c ∈ cs, Ended c := fun he => by
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil cs hne
    obtain ⟨a, rfl⟩ := he c hc
    have : lo = 0 := h _ hc
    omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact ⟨h1, by rw [together_succ _ _ h1]; rfl⟩
theorem spend_settle (n : ℕ) (m : Option Bytes) (rs : List (Γ.Ready S)) :
    (spend Γ H pk t s1 w n m rs).settle = (spend Γ H pk t s1 w n m rs, false) := by
  induction n generalizing m rs with
  | zero => rw [spend_zero]; rfl
  | succ n ih =>
    by_cases he : rs = []
    · subst he; rw [spend_nil]; rfl
    · cases m with
      | none => rw [spend_none _ _ _ _ _ _ _ he]; rfl
      | some m =>
        rw [spend_some _ _ _ _ _ _ _ _ he]
        refine byShows_settle (fun left => ?_) _ _
        unfold afterSet; split; exacts [rfl, ih _ _]
theorem afterSet_settle (n : ℕ) (m : Bytes) (rs : List (Γ.Ready S)) (left : List (Circ S α)) :
    (afterSet (spend Γ H pk t s1 w n none rs) (spend Γ H pk t s1 w n (some m) rs) left).settle =
      (afterSet (spend Γ H pk t s1 w n none rs) (spend Γ H pk t s1 w n (some m) rs) left, false) := by
  unfold afterSet; split; exacts [rfl, spend_settle ..]
/-- The circuits of the set that begins the list rs, on the message m. -/
def setOf (Γ : Suite) (H : Bytes → Out) (pk : PK) (t : Vec 6 Fq) (s1 : Vec 5 S) (w : ℕ) (m : Bytes) (rs : List (Γ.Ready S)) :
    List (Circ S (Option Sig)) := (rs.take (w + 1)).map (Γ.finish H pk.A t s1 · (muOf H pk m))
include G in
theorem setOf_plain (m : Bytes) (rs : List (Γ.Ready S)) : ∀ c ∈ setOf Γ H pk t s1 w m rs, PlainRounds c Γ.joint (Γ.joint + 1) := by
  intro c hc; obtain ⟨r, _, rfl⟩ := List.mem_map.1 hc; exact G.plain ..
omit G in
theorem setOf_ne (m : Bytes) {rs : List (Γ.Ready S)} (h : rs ≠ []) : setOf Γ H pk t s1 w m rs ≠ [] := by
  cases rs with | nil => exact absurd rfl h | cons => simp [setOf]
include G in
/-- A set begins with a show whose note names its attempts. -/
theorem spend_front (n : ℕ) (m : Bytes) {rs : List (Γ.Ready S)} (h : rs ≠ []) :
    (spend Γ H pk t s1 w (n + 1) (some m) rs).front.1 = 3 ∧
      (spend Γ H pk t s1 w (n + 1) (some m) rs).front.2.2 = (rs.take (w + 1)).map fun r => (Γ.pub r, m) := by
  have := (together_running false G.joint_pos G.joint_pos (setOf_ne H pk t s1 w m h) (setOf_plain G H pk t s1 w m rs)).2
  rw [spend_some _ _ _ _ _ _ _ _ h]
  unfold setOf at this
  generalize together (S := S) (α := Option Sig) false Γ.joint _ = c at this ⊢
  cases c with
  | ret => simp [running] at this
  | ask => exact ⟨rfl, rfl⟩
/-- m is the message in force after W, from the message mo at its start. -/
def InForce (mo : Option Bytes) (W : View p) (m : Bytes) : Prop :=
  (mo = some m ∧ ∀ m', .message m' ∉ W) ∨ ∃ W₁ W₂, W = W₁ ++ [.message m, .echoed] ++ W₂ ∧ ∀ m', .message m' ∉ W₂
omit G in
theorem InForce.prepend {mo mo' : Option Bytes} {W : View p} {m : Bytes} (h : InForce mo W m) (U : View p)
    (hU : mo = some m → mo' = some m ∧ ∀ m', .message m' ∉ U) : InForce mo' (U ++ W) m := by
  rcases h with ⟨h1, h2⟩ | ⟨W₁, W₂, rfl, h⟩
  · exact .inl ⟨(hU h1).1, fun m' hm => (List.mem_append.1 hm).elim ((hU h1).2 m') (h2 m')⟩
  · exact .inr ⟨U ++ W₁, W₂, by simp, h⟩
include G in
/-- A node with a note begins a set: the set of the attempts that no earlier note named, on the message in force. -/
theorem spend_set (n : ℕ) (mo : Option Bytes) (rs : List (Γ.Ready S)) (W : View p)
    (h : ((spend Γ H pk t s1 w n mo rs).run W).1.front.2.2 ≠ []) :
    ∃ n' m, InForce mo W m ∧ rs.drop (notesBefore (spend Γ H pk t s1 w n mo rs) W) ≠ [] ∧
      (spend Γ H pk t s1 w n mo rs).run W =
        (spend Γ H pk t s1 w (n' + 1) (some m) (rs.drop (notesBefore (spend Γ H pk t s1 w n mo rs) W)), false) := by
  induction n generalizing mo rs W with
  | zero => simp [spend_zero, Plan.stop_run, Plan.front] at h
  | succ n ih =>
    by_cases he : rs = []
    · subst he; simp [spend_nil, Plan.stop_run, Plan.front] at h
    cases mo with
    | none =>
      rw [spend_none _ _ _ _ _ _ _ he] at h ⊢
      match W with
      | [] => simp [Plan.run_nil, Plan.front] at h
      | [e] => cases e <;> simp [Plan.run_cons, Plan.run_nil, Plan.after_eq, Plan.pre, Plan.settle, Plan.front] at h
      | e :: e' :: W =>
        cases e <;> try (simp [Plan.run_cons, Plan.after_eq, Plan.pre, Plan.settle, Plan.front, Plan.stop_run] at h; done)
        cases e' <;> try (simp [Plan.run_cons, Plan.after_eq, Plan.pre, Plan.settle, Plan.front, Plan.stop_run] at h; done)
        rename_i m
        have e1 : (Plan.ask fun m => .echo (spend Γ H pk t s1 w n (some m) rs)).run (.message m :: .echoed :: W) =
            (spend Γ H pk t s1 w n (some m) rs).run W := by
          rw [Plan.run_cons, Plan.after_eq, Plan.pre, Plan.settle, Plan.run_cons, Plan.after_eq, Plan.pre, spend_settle]
          · simp
          · intro _ hh; cases hh
        have e2 : notesBefore (Plan.ask fun m => .echo (spend Γ H pk t s1 w n (some m) rs)) (.message m :: .echoed :: W) =
            notesBefore (spend Γ H pk t s1 w n (some m) rs) W := by
          rw [notesBefore, Plan.after_eq, Plan.pre, Plan.settle, notesBefore, Plan.after_eq, Plan.pre, spend_settle]
          · simp [Plan.front]
          · intro _ hh; cases hh
        rw [e1] at h ⊢; rw [e2]
        obtain ⟨n', m', h1, h2, h3⟩ := ih _ _ _ h
        refine ⟨n', m', ?_, h2, h3⟩
        rcases h1 with ⟨h1, h4⟩ | ⟨W₁, W₂, rfl, h4⟩
        · cases h1; exact .inr ⟨[], W, rfl, h4⟩
        · exact .inr ⟨.message m :: .echoed :: W₁, W₂, rfl, h4⟩
    | some m =>
      have hrun := (together_running false G.joint_pos G.joint_pos (setOf_ne H pk t s1 w m he) (setOf_plain G H pk t s1 w m rs)).2
      have hd : ∀ a, (rs.drop (w + 1)).drop a = rs.drop (((rs.take (w + 1)).map fun r => (Γ.pub r, m)).length + a) := fun a => by
        rw [List.drop_drop, List.length_map, List.length_take]
        rcases le_total (w + 1) rs.length with hl | hl
        · rw [min_eq_left hl]
        · rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]
      have hsp := spend_some Γ H pk t s1 w n m he
      rcases byShows_run (afterSet_settle H pk t s1 w n m (rs.drop (w + 1))) (together false Γ.joint (setOf Γ H pk t s1 w m rs))
        ((rs.take (w + 1)).map fun r => (Γ.pub r, m)) W with ⟨os, left, W', e1, _, e3, e4⟩ | ⟨os, r, c, e1, _, e3⟩ | e
      · rw [hrun, if_pos rfl] at e4
        unfold setOf at e3 e4
        rw [← hsp] at e3 e4
        rw [e3] at h ⊢; rw [e4]
        have hos : ∀ m', Event.message m' ∉ (os.map .shown : View p) := fun m' => by simp
        unfold afterSet at h ⊢
        split at h
        · rename_i last _ _
          cases W' with
          | nil => simp [Plan.run_nil, Plan.front] at h
          | cons e W' =>
            cases e <;> try (simp [Plan.run_cons, Plan.after_eq, Plan.pre, Plan.settle, Plan.front, Plan.stop_run] at h; done)
            have f1 : (Plan.tell last.plain (spend Γ H pk t s1 w n none (rs.drop (w + 1)))).run (.told :: W') =
                (spend Γ H pk t s1 w n none (rs.drop (w + 1))).run W' := by
              rw [Plan.run_cons, Plan.after_eq, Plan.pre, spend_settle]; simp
            have f2 : notesBefore (Plan.tell last.plain (spend Γ H pk t s1 w n none (rs.drop (w + 1)))) (.told :: W') =
                notesBefore (spend Γ H pk t s1 w n none (rs.drop (w + 1))) W' := by
              rw [notesBefore, Plan.after_eq, Plan.pre, spend_settle]; simp [Plan.front]
            rw [f1] at h ⊢; rw [f2]
            obtain ⟨n', m', h1, h2, h3⟩ := ih _ _ _ h
            rw [hd] at h2 h3
            refine ⟨n', m', ?_, h2, h3⟩
            rw [e1, ← List.singleton_append, ← List.append_assoc]
            exact h1.prepend _ fun hh => by cases hh
        · obtain ⟨n', m', h1, h2, h3⟩ := ih _ _ _ h
          rw [hd] at h2 h3
          exact ⟨n', m', e1 ▸ h1.prepend _ fun hh => ⟨hh, hos⟩, h2, h3⟩
      · unfold setOf at e3
        rw [← hsp] at e3
        cases os with
        | nil => subst e1; exact ⟨n, m, .inl ⟨rfl, by simp⟩, he, rfl⟩
        | cons => rw [e3] at h; simp [byShows, Plan.front] at h
      · unfold setOf at e
        rw [← hsp] at e
        rw [e] at h; simp [Plan.front] at h
end Spend

/-! ## A set in the clear -/
/-- The first i joint openings of circuits whose runs open os. -/
def joined (os : List (List (List Fq))) (i : ℕ) : View p := (List.range i).map fun j => .shown (os.flatMap (·.getD j []))
theorem joined_succ' (os : List (List (List Fq))) (i : ℕ) :
    (joined os (i + 1) : View p) = .shown (os.flatMap (·.getD 0 [])) :: joined (os.map List.tail) i := by
  simp only [joined, List.range_succ_eq_map, List.map_cons, List.map_map, List.flatMap_map]
  congr 1; apply List.map_congr_left; intro j _
  simp only [Function.comp]; congr 2; funext o; cases o <;> simp
theorem joined_succ (os : List (List (List Fq))) (i : ℕ) :
    (joined os (i + 1) : View p) = joined os i ++ [.shown (os.flatMap (·.getD i []))] := by
  simp [joined, List.range_succ]
/-- One true step of a circuit in the clear. -/
def stepClear : Circ Fq α → Circ Fq α | .ret a => .ret a | .ask r k => k r.value
theorem stepClear_run (c : Circ Fq α) : (stepClear c).run.1 = c.run.1.tail := by cases c <;> rfl
theorem plain_first {c : Circ Fq α} {lo hi : ℕ} (h : PlainRounds c lo hi) :
    (nextGates c).map (fun g => -g.2.2) = c.run.1.getD 0 [] := by
  cases c with
  | ret => rfl
  | ask r k => simp [nextGates, gatesOf, h.1, Circ.run, Round.value, Function.comp_def]
theorem drop_take_flatMap {A B : Type} (g : A → List B) (l : List A) (i : ℕ) (hi : i < l.length) :
    ((l.flatMap g).drop ((l.take i).flatMap g).length).take (g l[i]).length = g l[i] := by
  have : l.flatMap g = (l.take i).flatMap g ++ (g l[i] ++ (l.drop (i + 1)).flatMap g) := by
    conv_lhs => rw [← List.take_append_drop i l, List.drop_eq_getElem_cons hi]
    rw [List.flatMap_append, List.flatMap_cons]
  rw [this, List.drop_left, List.take_left]
theorem feed_true {cs : List (Circ Fq α)} {lo hi : ℕ} (h : ∀ c ∈ cs, PlainRounds c lo hi) :
    feed cs (cs.flatMap (·.run.1.getD 0 [])) = cs.map stepClear := by
  apply List.ext_getElem (by simp [feed])
  intro i h1 h2
  have hi' : i < cs.length := by simpa [feed] using h1
  have len : ∀ c ∈ cs, (nextGates c).length = (c.run.1.getD 0 []).length := fun c hc => by
    rw [← plain_first (h c hc), List.length_map]
  have e := drop_take_flatMap (fun c : Circ Fq α => c.run.1.getD 0 []) cs i hi'
  have e1 : ((cs.take i).flatMap nextGates).length = ((cs.take i).flatMap fun c => c.run.1.getD 0 []).length := by
    simp only [List.length_flatMap]; congr 1
    exact List.map_congr_left fun c hc => len c (List.mem_of_mem_take hc)
  have e2 := len _ (List.getElem_mem hi')
  simp only [feed, List.getElem_mapIdx, List.getElem_map, e1]
  generalize cs[i] = c at e e2
  cases c with
  | ret => rfl
  | ask r k => exact congrArg k (by rw [show (gatesOf r).length = _ from e2, e]; rfl)
theorem plain_step {c : Circ Fq α} {k : ℕ} (h : PlainRounds c (k + 1) (k + 1 + 1)) : PlainRounds (stepClear c) k (k + 1) := by
  cases c with
  | ret => exact absurd h (by simp [PlainRounds])
  | ask r c => exact h.2.2 _
/-- Along true openings, the joint rounds show the joined vectors, and then the rest reads what is left of each circuit. -/
theorem together_true {K : List (Circ Fq α) → Plan Fq} (hK : ∀ a, (K a).settle = (K a, false)) (k : ℕ) (cs : List (Circ Fq α))
    (hne : cs ≠ []) (h : ∀ c ∈ cs, PlainRounds c k (k + 1)) (note : Note) :
    let c := byShows K (together false k cs) note; let os := cs.map (·.run.1)
    (∀ i < k, (c.run (joined os i : View p)).2 = false ∧
      (c.run (joined os i : View p)).1.front = (3, os.flatMap (·.getD i []), if i = 0 then note else [])) ∧
    c.run (joined os k : View p) = (K (cs.map (stepClear^[k] ·)), false) := by
  induction k generalizing cs note with
  | zero => exact ⟨fun i hi => absurd hi (by omega), by simp [together_zero, byShows, joined, Plan.run_nil]⟩
  | succ k ih =>
    have h1 := (together_running false (n := 1) one_pos (Nat.succ_pos k) hne h).1
    have e0 : (jointRound false cs).plain = cs.flatMap (·.run.1.getD 0 []) := by
      simp only [jointRound, Bool.false_eq_true, if_false, List.map_flatMap]
      exact List.flatMap_congr fun c hc => plain_first (h c hc)
    obtain ⟨ih1, ih2⟩ := ih (cs.map stepClear) (by simpa using hne)
      (fun c hc => by obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc; exact plain_step (h c₀ hc₀)) []
    have e1 : (cs.map stepClear).map (·.run.1) = (cs.map (·.run.1)).map List.tail := by
      simp [Function.comp_def, stepClear_run]
    have hs := fun o => byShows_settle hK (together false k (feed cs o)) []
    have e2 : ∀ i, (byShows K (together false (k + 1) cs) note).run (joined (cs.map (·.run.1)) (i + 1) : View p) =
        (byShows K (together false k (cs.map stepClear)) []).run (joined ((cs.map stepClear).map (·.run.1)) i : View p) := fun i => by
      rw [together_succ _ _ h1, byShows, joined_succ', show_run hs, e1, List.flatMap_map]
      simp only [feed_true h]
    refine ⟨fun i hi => ?_, ?_⟩
    · cases i with
      | zero => rw [together_succ _ _ h1, byShows, e0, List.flatMap_map]; exact ⟨rfl, rfl⟩
      | succ i =>
        rw [e2, (ih1 i (by omega)).1, (ih1 i (by omega)).2, e1, ite_self, if_neg (by omega), List.flatMap_map, List.flatMap_map,
          List.flatMap_map]
        refine ⟨rfl, ?_⟩
        congr 2; apply List.flatMap_congr; intro c _; cases c.run.1 <;> simp
    · rw [e2, ih2, List.map_map]; rfl
theorem plain_iterate {c : Circ Fq α} {k : ℕ} (h : PlainRounds c k (k + 1)) :
    PlainRounds (stepClear^[k] c) 0 1 ∧ (stepClear^[k] c).run.1 = c.run.1.drop k := by
  induction k generalizing c with
  | zero => exact ⟨h, rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (plain_step h)
    exact ⟨h1, by rw [Function.iterate_succ_apply, h2, stepClear_run, List.drop_tail]⟩
/-- After the joint rounds, the first circuit that has one more opening tells it. -/
theorem afterSet_true (yes no : Plan Fq) (k : ℕ) (cs : List (Circ Fq α)) (h : ∀ c ∈ cs, PlainRounds c k (k + 1)) :
    afterSet yes no (cs.map (stepClear^[k] ·)) =
      ((cs.map (·.run.1)).find? (k < ·.length)).elim no fun o => .tell (o.getD k []) yes := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨h1, h2⟩ := plain_iterate (h c (by simp))
    have ih := ih fun c hc => h c (by simp [hc])
    have hl := congrArg List.length h2
    have h0 := congrArg (·.getD 0 []) h2
    simp only [List.map_cons]
    generalize stepClear^[k] c = c' at h1 hl h0
    rw [List.length_drop] at hl
    cases c' with
    | ret a =>
      rw [List.find?_cons_of_neg (by simp [Circ.run] at hl ⊢; omega), ← ih]; rfl
    | ask r kk =>
      rw [List.find?_cons_of_pos (by simp [Circ.run] at hl ⊢; omega)]
      have : r.plain = c.run.1.getD k [] := by simpa [Circ.run, Round.value, h1.1] using h0
      simp only [Option.elim, ← this]; rfl
/-- The entries that script adds. -/
theorem mem_script (Γ : Suite) (sid : Sid p) (os : List (List (List Fq))) (z : Cache p) (V : View p) (x : Sid p × View p × List Fq) :
    x ∈ script Γ sid os z Γ.joint V ↔ x ∈ z ∨ (∃ i < Γ.joint, x = (sid, V ++ joined os i, os.flatMap (·.getD i []))) ∨
      ∃ o ∈ os.find? (Γ.joint < ·.length), x = (sid, V ++ joined os Γ.joint, o.getD Γ.joint []) := by
  suffices ∀ k ≤ Γ.joint, ∀ z, x ∈ script Γ sid os z k (V ++ joined os (Γ.joint - k)) ↔ x ∈ z ∨
      (∃ i < Γ.joint, Γ.joint - k ≤ i ∧ x = (sid, V ++ joined os i, os.flatMap (·.getD i []))) ∨
      ∃ o ∈ os.find? (Γ.joint < ·.length), x = (sid, V ++ joined os Γ.joint, o.getD Γ.joint []) by
    simpa [joined] using this _ le_rfl z
  intro k
  induction k with
  | zero =>
    intro _ z
    have : ¬ ∃ i < Γ.joint, Γ.joint - 0 ≤ i ∧ x = (sid, V ++ joined os i, os.flatMap (·.getD i [])) := by
      rintro ⟨i, h1, h2, _⟩; omega
    rw [script, or_iff_right this]
    cases os.find? (Γ.joint < ·.length) <;> simp [or_comm]
  | succ k ih =>
    intro hk z
    have e : Γ.joint - k = Γ.joint - (k + 1) + 1 := by omega
    rw [script, List.append_assoc, ← joined_succ, ← e, ih (by omega), List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨i, h1, h2, h⟩ | h)
      exacts [.inr (.inl ⟨_, by omega, le_rfl, h⟩), .inl h, .inr (.inl ⟨i, h1, by omega, h⟩), .inr (.inr h)]
    · rintro (h | ⟨i, h1, h2, h⟩ | h)
      · exact .inl (.inr h)
      · rcases eq_or_lt_of_le h2 with rfl | h3
        exacts [.inl (.inl h), .inr (.inl ⟨i, h1, by omega, h⟩)]
      · exact .inr (.inr h)

section SetTrue
variable {Γ : Suite} (G : Γ.Good) (H : Bytes → Out) (pk : PK) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (w n : ℕ) (m : Bytes)
  {rs : List (Γ.Ready Fq)}
/-- The openings of the attempts of a set, each run in the clear. -/
def setRuns (Γ : Suite) (H : Bytes → Out) (pk : PK) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (w : ℕ) (m : Bytes) (rs : List (Γ.Ready Fq)) :
    List (List (List Fq)) := (rs.take (w + 1)).map fun r => (Γ.finish H pk.A t s1 r (muOf H pk m)).run.1
include G in
/-- The nodes of a set along its true openings. -/
theorem set_true (h : rs ≠ []) :
    let c := spend Γ H pk t s1 w (n + 1) (some m) rs; let os := setRuns Γ H pk t s1 w m rs
    (∀ i < Γ.joint, (c.run (joined os i : View p)).2 = false ∧ (c.run (joined os i : View p)).1.front =
      (3, os.flatMap (·.getD i []), if i = 0 then (rs.take (w + 1)).map fun r => (Γ.pub r, m) else [])) ∧
    c.run (joined os Γ.joint : View p) = ((os.find? (Γ.joint < ·.length)).elim (spend Γ H pk t s1 w n (some m) (rs.drop (w + 1)))
      fun o => .tell (o.getD Γ.joint []) (spend Γ H pk t s1 w n none (rs.drop (w + 1))), false) := by
  have := together_true (p := p) (afterSet_settle H pk t s1 w n m (rs.drop (w + 1))) Γ.joint _ (setOf_ne H pk t s1 w m h)
    (setOf_plain G H pk t s1 w m rs) ((rs.take (w + 1)).map fun r => (Γ.pub r, m))
  rw [afterSet_true _ _ _ _ (setOf_plain G H pk t s1 w m rs)] at this
  have e : (setOf Γ H pk t s1 w m rs).map (·.run.1) = setRuns Γ H pk t s1 w m rs := by simp [setOf, setRuns, Function.comp_def]
  rw [e] at this
  rw [spend_some _ _ _ _ _ _ _ _ h]
  exact this
include G in
/-- Each entry that script adds for a set holds the values of the clear program at its place, and no note lies after the first. -/
theorem script_sound (h : rs ≠ []) (sid : Sid p) (z : Cache p) (V : View p) (x : Sid p × View p × List Fq)
    (hx : x ∈ script Γ sid (setRuns Γ H pk t s1 w m rs) z Γ.joint V) : x ∈ z ∨ ∃ U o, x = (sid, V ++ U, o) ∧
      let c := spend Γ H pk t s1 w (n + 1) (some m) rs
      o = (c.run U).1.front.2.1 ∧ (c.run U).1.front.1 ∈ ({3, 4} : Set ℕ) ∧
        ∀ U', U' <+: U → U' ≠ [] → (c.run U').1.front.2.2 = [] := by
  obtain ⟨h1, h2⟩ := set_true (p := p) G H pk t s1 w n m h
  have pre : ∀ i (U' : View p), U' <+: joined (setRuns Γ H pk t s1 w m rs) i → ∃ j ≤ i, U' = joined (setRuns Γ H pk t s1 w m rs) j := by
    intro i U' hU
    refine ⟨U'.length, by simpa [joined] using hU.length_le, ?_⟩
    have hl : U'.length ≤ i := by simpa [joined] using hU.length_le
    rw [List.prefix_iff_eq_take.1 hU, joined, joined, ← List.map_take, List.take_range]
    simp [hl]
  have low : ∀ j < Γ.joint, (joined (setRuns Γ H pk t s1 w m rs) j : View p) ≠ [] →
      ((spend Γ H pk t s1 w (n + 1) (some m) rs).run (joined (setRuns Γ H pk t s1 w m rs) j : View p)).1.front.2.2 = [] := by
    intro j hj hne
    rw [(h1 j hj).2]; exact if_neg (by rintro rfl; exact hne rfl)
  rcases (mem_script ..).1 hx with hz | ⟨i, hi, rfl⟩ | ⟨o, ho, rfl⟩
  · exact .inl hz
  · refine .inr ⟨_, _, rfl, by rw [(h1 i hi).2], by rw [(h1 i hi).2]; simp, fun U' hU hne => ?_⟩
    obtain ⟨j, hj, rfl⟩ := pre _ _ hU
    exact low j (by omega) hne
  · rw [Option.mem_def.1 ho] at h2
    refine .inr ⟨_, _, rfl, by rw [h2]; rfl, by rw [h2]; simp [Plan.front], fun U' hU hne => ?_⟩
    obtain ⟨j, hj, rfl⟩ := pre _ _ hU
    rcases eq_or_lt_of_le hj with rfl | hj
    · rw [h2]; rfl
    · exact low j hj hne
theorem Plan.true_append (c : Plan Fq) (V W : View p) : c.True (V ++ W) ↔ c.True V ∧ (c.run V).1.True W := by
  induction V generalizing c with
  | nil => simp [Plan.True, Plan.run_nil]
  | cons e V ih => simp [Plan.True, ih, Plan.run_cons, and_assoc]
theorem spend_none_kind {S : Type} [CommRing S] [Algebra Fq S] (s1 : Vec 5 S) (rs : List (Γ.Ready S)) :
    (spend Γ H pk t s1 w n none rs).front.1 ∈ ({6, 8} : Set ℕ) := by
  cases n <;> cases rs <;> simp [spend, Plan.front]
include G in
/-- A true transcript that runs along shows and tells with no new note is the place of an entry of script. -/
theorem script_whole (h : rs ≠ []) (sid : Sid p) (z : Cache p) (V U : View p)
    (ht : (spend Γ H pk t s1 w (n + 1) (some m) rs).True U)
    (hU : ∀ U', U' <+: U → U' ≠ [] → ((spend Γ H pk t s1 w (n + 1) (some m) rs).run U').1.front.1 ∈ ({3, 4} : Set ℕ) ∧
      ((spend Γ H pk t s1 w (n + 1) (some m) rs).run U').1.front.2.2 = []) :
    ∃ o, (sid, V ++ U, o) ∈ script Γ sid (setRuns Γ H pk t s1 w m rs) z Γ.joint V := by
  obtain ⟨h1, h2⟩ := set_true (p := p) G H pk t s1 w n m h
  have told : (joined (setRuns Γ H pk t s1 w m rs) Γ.joint : View p) <+: U →
      ∃ o, (setRuns Γ H pk t s1 w m rs).find? (Γ.joint < ·.length) = some o := by
    intro hp
    cases e : (setRuns Γ H pk t s1 w m rs).find? (Γ.joint < ·.length) with
    | some o => exact ⟨o, rfl⟩
    | none =>
      obtain ⟨k1, k2⟩ := hU _ hp (by have := G.joint_pos; intro hh; simp [joined] at hh; omega)
      rw [h2, e, Option.elim] at k1 k2
      cases n with
      | zero => simp [spend_zero, Plan.front] at k1
      | succ n =>
        by_cases he : rs.drop (w + 1) = []
        · simp [he, spend_nil, Plan.front] at k1
        · rw [(spend_front G H pk t s1 w n m he).2] at k2
          cases hr : rs.drop (w + 1) with
          | nil => exact absurd hr he
          | cons => simp [hr] at k2
  have : ∀ U' : View p, U' <+: U → ∃ i ≤ Γ.joint, U' = joined (setRuns Γ H pk t s1 w m rs) i := by
    intro U'
    induction U' using List.reverseRecOn with
    | nil => exact fun _ => ⟨0, by omega, rfl⟩
    | append_singleton U' e ih =>
      intro hp
      obtain ⟨i, hi, rfl⟩ := ih ((List.prefix_append _ _).trans hp)
      have k1 := (hU _ hp (by simp)).1
      obtain ⟨U'', rfl⟩ := hp
      have k2 := ((Plan.true_append _ _ _).1 ((Plan.true_append _ _ _).1 ht).1).2.1
      rw [Plan.run_snoc, Plan.after_eq] at k1
      rcases eq_or_lt_of_le hi with rfl | hi
      · obtain ⟨o, ho⟩ := told (by simp [List.append_assoc])
        rw [h2, ho, Option.elim] at k1
        have := spend_none_kind H pk t w n s1 (rs.drop (w + 1))
        cases e <;> simp only [Plan.pre, spend_settle] at k1 <;> first | (simp [Plan.settle, Plan.front] at k1; done) | skip
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at k1 this; omega
      · have k3 := (h1 i hi).2
        generalize ((spend Γ H pk t s1 w (n + 1) (some m) rs).run (joined (setRuns Γ H pk t s1 w m rs) i : View p)).1 = c at k1 k2 k3
        cases c <;> simp only [Plan.front, Prod.mk.injEq] at k3 <;> try omega
        cases e <;> try (simp [Plan.pre, Plan.settle, Plan.front] at k1; done)
        exact ⟨i + 1, hi, by rw [joined_succ, ← k3.2.1, show _ = _ from k2]⟩
  obtain ⟨i, hi, rfl⟩ := this U (List.prefix_refl _)
  rcases eq_or_lt_of_le hi with rfl | hi
  · obtain ⟨o, ho⟩ := told (List.prefix_refl _)
    exact ⟨_, (mem_script ..).2 (.inr (.inr ⟨o, ho, rfl⟩))⟩
  · exact ⟨_, (mem_script ..).2 (.inr (.inl ⟨i, hi, rfl⟩))⟩
end SetTrue

/-! ## From the lock on -/
section Program
variable [CommRing S] [Algebra Fq S] {Γ : Suite} (H : Bytes → Out) (E : Rho → Mat)
theorem batch_after {τ : ℕ → S} {c : Circ S α} {k : α → Plan S} {V₀ : View p} (h : (batch τ c k).LocksAt V₀) :
    ∃ a, walk c V₀ = some a ∧ ∀ U, (batch τ c k).run (V₀ ++ U) = (((k a).run U).1, true) ∧
      notesBefore (batch τ c k) (V₀ ++ U) = notesBefore (k a) U := by
  obtain ⟨a, _, _, e1, e2, _⟩ := (hole_batch τ c).locks k V₀ h
  exact ⟨a, e1, fun U => ⟨by rw [Plan.run_append, e2, h.1]; rfl,
    by rw [notesBefore_append, e2, (hole_batch τ c).notesBefore k V₀ h.2, zero_add]⟩⟩
/-- A signing batch spends its prepared attempts from the lock on. -/
theorem sign_after {n w B : ℕ} {name : Name p} {s1 : Vec 5 S} {τ : ℕ → S} {V₀ : View p}
    (h : (programIn Γ H E n s1 τ (.sign name w B)).LocksAt V₀) :
    let B' := min B ((n - 2944) / Γ.len)
    let c := spend Γ H (.of (name.rho, E name.rho) name.t) name.t s1 w (2 * B') none
      (readyIn ((walk (prepareAll Γ (E name.rho) B' τ) V₀).getD []))
    2944 ≤ n ∧ ∀ U, (programIn Γ H E n s1 τ (.sign name w B)).run (V₀ ++ U) = ((c.run U).1, true) ∧
      notesBefore (programIn Γ H E n s1 τ (.sign name w B)) (V₀ ++ U) = notesBefore c U := by
  simp only [programIn] at h ⊢
  split_ifs at h ⊢ with hn
  · rw [sign_eq] at h ⊢
    obtain ⟨a, e, h'⟩ := batch_after h
    rw [e]; exact ⟨hn, h'⟩
  · simp [Plan.LocksAt, Plan.stop_run] at h
/-- A key generation runs keyRest from the lock on. -/
theorem keygen_after {n : ℕ} {s1 : Vec 5 S} {τ : ℕ → S} {V₀ : View p} (h : (programIn Γ H E n s1 τ (.keygen : Task p)).LocksAt V₀) :
    2944 + 11544 ≤ n ∧ ∀ U, (programIn Γ H E n s1 τ (.keygen : Task p)).run (V₀ ++ U) =
      (((keyRest E (walk (keyPrepare fun i => τ (2944 + i)) V₀).join).run U).1, true) := by
  simp only [programIn] at h ⊢
  split_ifs at h ⊢ with hn
  · rw [keygen_eq] at h ⊢
    obtain ⟨a, e, h'⟩ := batch_after h
    rw [e]; exact ⟨hn, fun U => (h' U).1⟩
  · simp [Plan.LocksAt, Plan.stop_run] at h
theorem readyOf_eq (ω : Coins p) {name : Name p} {w B : ℕ} {M : Members p} (D : Finset (Party p)) (h : Party p → Option (Header p))
    (V₀ : View p) (L : Finset (Party p)) :
    readyOf (Γ := Γ) E ω ⟨(.sign name w B, M), .dealt D h :: V₀, L⟩ = readyIn ((walk (prepareAll Γ (E name.rho)
      (min B ((size (Task.sign name w B, M) D - 2944) / Γ.len)) (tapeClear ω M D h)) V₀).getD []) := by
  unfold readyOf readyIn prepareAll
  simp only
  congr 1; funext c; cases c <;> rfl
/-- The seed that the first opening of keyFinish gives. -/
def rhoOf (o : List Fq) : Rho := fun j => .ofNat 256 (unpack 2 256 (o.getD · 0) j)
theorem keyRest_none (U : View p) : (keyRest E (none : Option (Material S))).run U = (.stop, false) := Plan.stop_run U
/-- The two vectors that keyFinish opens. -/
def rhoVec (k : Material S) : List S := (List.range 16).map (nth k.rho)
def tVec (k : Material S) (o : List Fq) : List S := (List.range 1536).map (nth (matAct (E (rhoOf o)) k.s1 + k.s2))
def tOf (o : List Fq) : Vec 6 Fq := fun i => o.getD i 0
theorem keyFinish_eq (k : Material S) :
    keyFinish E k = .ask ⟨[], rhoVec k⟩ fun o => .ask ⟨[], tVec E k o⟩ fun o' => .ret (rhoOf o, tOf o') := by
  simp only [keyFinish, opens, bind, Circ.bind, pure, List.range_zero, List.map_nil, rhoVec, tVec]
  rfl
theorem keyRest_eq (k : Material S) : keyRest E (some k) =
    .echo (.show (rhoVec k) [] fun o => .show (tVec E k o) [] fun o' => .store (rhoOf o) (tOf o') k.s1) := by
  simp only [keyRest, Option.elim, keyFinish_eq, byShows]
/-- The nodes after the lock of a key generation: the echo, the seed, the vector t, the store, and then the end. -/
theorem keyRest_some (k : Material S) (U : View p) :
    let c := keyRest E (some k)
    (U = [] ∧ (c.run U).1.front = (2, [], [])) ∨ (U = [.echoed] ∧ (c.run U).1.front = (3, rhoVec k, [])) ∨
    (∃ o, U = [.echoed, .shown o] ∧ (c.run U).1.front = (3, tVec E k o, [])) ∨
    (∃ o o', U = [.echoed, .shown o, .shown o'] ∧ (c.run U).1 = .store (rhoOf o) (tOf o') k.s1) ∨ (c.run U).1 = .stop := by
  rw [keyRest_eq]
  generalize rhoVec k = a
  generalize tVec E k = b
  match U with
  | [] => exact .inl ⟨rfl, rfl⟩
  | [e] => cases e <;> first | exact .inr (.inl ⟨rfl, rfl⟩) | exact .inr (.inr (.inr (.inr rfl)))
  | [e, e'] =>
    cases e <;> cases e' <;> first | exact .inr (.inr (.inl ⟨_, rfl, rfl⟩)) | exact .inr (.inr (.inr (.inr rfl)))
  | e :: e' :: e'' :: U =>
    have stop : ∀ c : Plan S, c = .stop → ∀ U : View p, (c.run U).1 = .stop := by rintro _ rfl U; rw [Plan.stop_run]
    have e3 := (Plan.echo (.show a [] fun o => .show (b o) [] fun o' => .store (rhoOf o) (tOf o') k.s1)).run_append [e, e', e''] U
    cases e <;> cases e' <;> cases e'' <;>
      try exact .inr (.inr (.inr (.inr ((congrArg Prod.fst e3).trans (stop _ rfl U)))))
    cases U with
    | nil => exact .inr (.inr (.inr (.inl ⟨_, _, rfl, rfl⟩)))
    | cons e U =>
      refine .inr (.inr (.inr (.inr ((congrArg Prod.fst e3).trans ?_))))
      rw [Plan.run_cons]
      exact stop _ (by cases e <;> rfl) U
/-- On true openings the two vectors and the store are those of keyFinish. -/
theorem keyRest_true (k : Material Fq) (o o' : List Fq) (h : (keyRest E (some k)).True ([.echoed, .shown o, .shown o'] : View p)) :
    o = rhoVec k ∧ o' = tVec E k o ∧ (keyFinish E k).run = ([o, o'], rhoOf o, tOf o') := by
  rw [keyRest_eq] at h
  obtain ⟨_, h1, h2, _⟩ := h
  have h1 : o = rhoVec k := h1
  have h2 : o' = tVec E k o := h2
  refine ⟨h1, h2, ?_⟩
  rw [keyFinish_eq]
  simp only [Circ.run, Round.value, List.map_nil, List.nil_append, ← h1, ← h2]
end Program
end Gyre.Engine
