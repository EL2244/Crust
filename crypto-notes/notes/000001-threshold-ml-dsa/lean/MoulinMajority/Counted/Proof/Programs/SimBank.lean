import MoulinMajority.Counted.Proof.Programs.GameWReply
import MoulinMajority.Counted.Proof.Programs.SimFar
open Cost
noncomputable section
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs.Simulator
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Common
variable {G : Setup} {α β σ Q : Type} {R : Q → Type}

def Yields (P : α → Prop) (m : StateT σ (Prog Q R) α) : Prop := ∀ s, Leaves (fun r => P r.1) (m s)
theorem leaves_then {P : α → Prop} {T : β → Prop} {f : α → Prog Q R β} (h : ∀ a, P a → Leaves T (f a)) :
    ∀ {p : Prog Q R α}, Leaves P p → Leaves T (p.bind f)
  | .ret a, e => h a e | .draw .., e => fun b => leaves_then h (e b) | .ask .., e => fun b => leaves_then h (e b)
theorem leaves_any : ∀ p : Prog Q R α, Leaves (fun _ => True) p
  | .ret _ => trivial | .draw _ k => fun b => leaves_any (k b) | .ask _ k => fun b => leaves_any (k b)
section
variable {P : α → Prop} {T : β → Prop} {m : StateT σ (Prog Q R) α}
theorem Yields.pure {a : α} (h : P a) : Yields P (Pure.pure a : StateT σ (Prog Q R) α) := fun _ => h
theorem Yields.bind {f : α → StateT σ (Prog Q R) β} (h : Yields P m) (h' : ∀ a, P a → Yields T (f a)) : Yields T (m >>= f) :=
  fun s => leaves_then (fun r e => h' r.1 e r.2) (h s)
theorem Yields.skip {f : α → StateT σ (Prog Q R) β} (h : ∀ a, Yields T (f a)) : Yields T (m >>= f) :=
  .bind (P := fun _ => True) (fun _ => leaves_any _) fun a _ => h a
theorem Yields.map {f : α → β} (h : ∀ a, T (f a)) : Yields T (f <$> m) := fun s =>
  leaves_then (f := fun r : α × σ => .ret (f r.1, r.2)) (T := fun r : β × σ => T r.1) (fun r _ => (h r.1 : T (f r.1, r.2).1)) (leaves_any (m s))
theorem Yields.mono {P' : α → Prop} (h : Yields P m) (e : ∀ a, P a → P' a) : Yields P' m := fun s => by
  have k : ∀ {p : Prog Q R (α × σ)}, Leaves (fun r => P r.1) p → Leaves (fun r => P' r.1) p := by
    intro p; induction p with
    | ret a => exact e _
    | draw _ _ ih => exact fun u b => ih b (u b)
    | ask _ _ ih => exact fun u b => ih b (u b)
  exact k (h s)
end

theorem sim_meets {γ : Type} {δ} {J : Port Q R} {P : α → γ → ℕ → Prop} {p : Prog Q R α} {m : _root_.Cost.Run γ} (h : Sim δ J P p m)
    {T : α → Prop} : Leaves T p → Sim δ J (fun a y g => P a y g ∧ T a) p m := by
  induction h with
  | ret h => exact fun l => .ret ⟨h, l⟩
  | ask hc _ ih => exact fun l => .ask hc fun r w hr => ih r w hr (l r)
  | draw C b hC _ ih => exact fun l => .draw C b hC fun z hz => ih z hz (l _)
  | alike h h' _ ih => exact fun l => .alike h h' (ih (h.2.leaves l))
theorem ex_meets {E δ v c n} {J : Port Q R} {p : Prog Q R α} {r : _root_.Cost.Rep α} {T : α → Prop} (h : _root_.Cost.Ex E δ J v p r c n) (h' : Leaves T p) :
    _root_.Cost.Ex E δ J v p (fun a w => r a w ∧ T a) c n := ⟨(sim_meets h.out h').mono fun _ _ _ g => ⟨⟨g.1.1, g.2⟩, g.1.2⟩⟩

structure Pays (C D : ℕ) (P : Task G → ℕ) (φ : ℕ → ℕ) : Prop where
  start : φ 0 ≤ C
  first : φ 1 + D ≤ φ 0 + C
  later : ∀ n, φ (n + 1) ≤ φ n + C
  pass : ∀ t n, ahead t ≤ n + 1 → P t ≤ φ n + C
def worth (C D n : ℕ) : ℕ := C * (n + 1) - if n = 0 then 0 else D
theorem three_le (t : Task G) : 3 ≤ ahead t := by unfold ahead; split_ifs <;> omega
theorem pays {C D : ℕ} {P : Task G → ℕ} (h : D ≤ 2 * C) (h' : ∀ t, P t + D ≤ C * (ahead t + 1)) : Pays C D P (worth C D) where
  start := by simp [worth]
  first := by simp only [worth, if_true, one_ne_zero, if_false]; omega
  later n := by simp only [worth, Nat.mul_succ, n.succ_ne_zero, if_false]; split_ifs <;> omega
  pass t n e := by
    have := h' t; have := three_le t; have := Nat.mul_le_mul_left C (Nat.succ_le_succ e)
    simp only [worth, if_neg (show n ≠ 0 by omega), Nat.mul_succ] at *; omega
def due (n : ℕ) : Option (Response G ⊕ PreCommit G (PrepResult G)) → ℕ | some (.inr (.done _)) => n | _ => 0
theorem passFee_reply (g : Task G → ℕ) (c r p) (z : World G) : passFee g (.reply c r p) z =
    z.runs[c]?.elim 0 fun a => due (g a.transcript.task) (a.take z.tags (fun j => a.transcript.past.length = 2 ∧ z.KeysDiffer a j) r p) := rfl
def banks (C : ℕ) : Move G → ℕ | .start .. | .reply .. => C | _ => 0
def Green (T : List (SessionId G × Table G)) (a : PrepRun G) : Prop := ∀ k ∈ a.wait,
  (∀ r l, Far (k r l) (ahead a.transcript.task - (a.transcript.past.length + 1))) ∧ a.log ≠ [] ∧ ∀ I ∈ a.transcript.sid, (T.lookup I).isSome
variable (φ : ℕ → ℕ)
def saved (a : PrepRun G) : ℕ := if a.wait.isSome then φ a.transcript.past.length else 0
def bank (l : List (PrepRun G)) : ℕ := (l.map (saved φ)).sum
variable {φ}
theorem bank_set {a b : PrepRun G} : ∀ {l : List (PrepRun G)} {c : ℕ}, l[c]? = some a →
    bank φ (l.set c b) + saved φ a = bank φ l + saved φ b
  | [], _, e => by simp at e
  | x :: l, 0, e => by obtain rfl : x = a := by simpa using e
                       simp only [bank, List.set_cons_zero, List.map_cons, List.sum_cons]; omega
  | x :: l, c + 1, e => by
    have := bank_set (b := b) (l := l) (c := c) (by simpa using e)
    simp only [bank, List.set_cons_succ, List.map_cons, List.sum_cons] at *; omega
theorem green_set {T} {l : List (PrepRun G)} {c b} (h : ∀ a ∈ l, Green T a) (e : Green T b) : ∀ a ∈ l.set c b, Green T a :=
  fun a u => (List.mem_or_eq_of_mem_set u).elim (h a) fun q => q ▸ e
variable (μ : Mode G (StateT σ (Prog Q R)))
theorem yields_pass (w : World G) (a κ) : Yields (fun y => y.2.runs = w.runs ∧ y.2.tables = w.tables) (w.commit μ a κ) := by
  unfold World.commit
  cases a.transcript.sid with
  | none => exact .pure ⟨rfl, rfl⟩
  | some I =>
    simp only [Option.elim]
    split_ifs
    exacts [.bind (P := fun w' : World G => w'.runs = w.runs ∧ w'.tables = w.tables) (.pure ⟨rfl, rfl⟩) fun w' e => .map fun _ => e,
      .bind (P := fun w' : World G => w'.runs = w.runs ∧ w'.tables = w.tables) (.map fun _ => ⟨rfl, rfl⟩) fun w' e => .map fun _ => e]
def waits : PreCommit G α → Option (Broadcast G → (Party G → Vals) → PreCommit G α) | .send _ k => some k | _ => none
theorem yields_settle (w : World G) (c) {a : PrepRun G} (h : a.wait = none) (f) : Yields (fun y => y.2.tables = w.tables ∧
    ∃ b, y.2.runs = w.runs.set c b ∧ b.transcript = a.transcript ∧ b.wait = waits f ∧ (b.wait.isSome → b.log ≠ [])) (w.settle μ c a f) := by
  cases f with
  | done κ => exact (yields_pass μ _ _ _).mono fun y e => ⟨e.2, _, e.1, rfl, h, by simp [h]⟩
  | send s k => exact .pure ⟨rfl, _, rfl, rfl, rfl, fun _ => List.cons_ne_nil _ _⟩
  | _ => exact .pure ⟨rfl, _, rfl, rfl, h, by simp [h]⟩
theorem green_of {T} {b : PrepRun G} {f} (e : b.wait = waits f) (h : Far f (ahead b.transcript.task - b.transcript.past.length))
    (h' : b.wait.isSome → b.log ≠ []) (h'' : ∀ I ∈ b.transcript.sid, (T.lookup I).isSome) : Green T b := by
  intro k u
  refine ⟨?_, h' (by rw [u]; rfl), h''⟩
  rw [e] at u
  cases f <;> cases u
  exact h
theorem take_some {a : PrepRun G} {tags P r p y} (h : a.take tags P r p = some y) :
    ∃ k, a.wait = some k ∧ ∀ f, y = .inr f → ∃ l, f = k r l := by
  unfold Run.take at h
  cases e : a.wait <;> rw [e] at h
  · cases h
  cases e' : a.log.head? <;> rw [e'] at h
  · cases h
  refine ⟨_, rfl, fun f q => ?_⟩
  subst q
  simp only [Option.bind_eq_bind, Option.bind_some, pure, Option.some.injEq] at h
  have k {o : Option (Party G)} {x : PreCommit G (PrepResult G)} (q : o.elim (Sum.inr x) (fun j => .inl (Response.complaint j)) = (.inr f : Response G ⊕ _)) : f = x := by
    cases o <;> cases q; rfl
  split_ifs at h <;> exact ⟨_, k h⟩
theorem take_none {a : PrepRun G} {T tags P r p} (h : a.take tags P r p = none) (g : Green T a) : a.wait = none := by
  cases e : a.wait with
  | none => rfl
  | some k =>
    obtain ⟨x, l, q⟩ := List.exists_cons_of_ne_nil (g k e).2.1
    simp [Run.take, e, q] at h
variable {C D : ℕ} {P : Task G → ℕ}
theorem yields_answer (H : Pays C D P φ) (x : Move G) (w : World G) (h : ∀ a ∈ w.runs, Green w.tables a) :
    Yields (fun y => (∀ a ∈ y.2.runs, Green y.2.tables a) ∧ bank φ y.2.runs + passFee P x w + drawFee D x w ≤ bank φ w.runs + banks C x)
      (MoulinMajority.answer Task.plan μ x w) := by
  have halt {c a} (e : w.runs[c]? = some a) : (∀ b ∈ w.runs.set c { a with wait := none }, Green w.tables b) ∧
      bank φ (w.runs.set c { a with wait := none }) + saved φ a = bank φ w.runs :=
    ⟨green_set h fun _ u => (by cases u), bank_set e⟩
  cases x with
  | online x => exact .map fun _ => ⟨h, le_rfl⟩
  | look => exact .pure ⟨h, le_rfl⟩
  | abort c =>
    simp only [MoulinMajority.answer]
    cases e : w.runs[c]? with
    | none => exact .pure ⟨h, le_rfl⟩
    | some a => exact .pure ⟨(halt e).1, by have := (halt e).2; simp only [passFee, drawFee, banks]; omega⟩
  | start j t =>
    simp only [MoulinMajority.answer]
    refine .skip fun b => ?_
    split_ifs with e
    · refine (yields_settle μ _ _ rfl _).mono fun y ⟨e₀, b, e₁, e₂, e₃, e₄⟩ => ?_
      have := bank_set (φ := φ) (b := b) (List.getElem?_concat_length (l := w.runs) (a := ⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [], none, none⟩))
      rw [e₁, e₀]
      refine ⟨green_set (fun a u => (List.mem_append.1 u).elim (h a) fun q => ?_)
        (green_of e₃ (by rw [e₂]; exact far_member t j e.1) e₄ (by rw [e₂]; nofun)), ?_⟩
      · obtain rfl := List.mem_singleton.1 q; exact fun _ u => by cases u
      · have q : saved φ b ≤ C := by have := H.start; rw [saved, e₂]; split_ifs; exacts [this, Nat.zero_le _]
        rw [bank, bank, List.map_append, List.sum_append] at this
        exact (Nat.le_add_right _ _).trans (this.trans_le (by simpa [saved, bank, banks] using q))
    · exact .pure ⟨h, Nat.le_add_right _ _⟩
  | reply c r p =>
    simp only [MoulinMajority.answer, passFee_reply, drawFee, banks]
    cases e : w.runs[c]? with
    | none => exact .pure ⟨h, by simp⟩
    | some a =>
      dsimp only [Option.elim]
      have g := h a (List.mem_of_getElem? e)
      cases e' : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p with
      | none => exact .pure ⟨h, by simp [due, take_none e' g]⟩
      | some y =>
        obtain ⟨k, u, u'⟩ := take_some e'
        have s₀ : saved φ a = φ a.transcript.past.length := by simp [saved, u]
        have far (f) (q : y = .inr f) : Far f (ahead a.transcript.task - (a.transcript.past.length + 1)) := by obtain ⟨l, rfl⟩ := u' f q; exact (g k u).1 r l
        have lent : newFee D w (Transcript.sid ⟨a.transcript.task, r :: a.transcript.past⟩) ≤ if a.transcript.past.length = 0 then D else 0 := by
          cases q : Transcript.sid (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G) with
          | none => exact Nat.zero_le _
          | some I =>
            simp only [newFee, Option.elim]
            split_ifs with q₁ q₂ q₂ <;> try omega
            refine absurd ((g k u).2.2 I ?_) q₁
            obtain ⟨x, l, s⟩ := List.exists_cons_of_ne_nil (mt List.length_eq_zero_iff.2 q₂)
            rw [Option.mem_def, ← q]; simp [Transcript.sid, s]
        rw [u, Option.isSome_some, if_pos rfl]
        generalize newFee D w (Transcript.sid ⟨a.transcript.task, r :: a.transcript.past⟩) = b₀ at lent ⊢
        have go₁ : φ (a.transcript.past.length + 1) + b₀ ≤ saved φ a + C := by
          have := H.first; have := H.later a.transcript.past.length
          split_ifs at lent with q
          · rw [s₀, q, Nat.zero_add]; omega
          · omega
        have paid : due (P a.transcript.task) (some y) + b₀ ≤ saved φ a + C := by
          unfold due; split
          · rename_i κ q
            have : _ = 0 := far _ (Option.some.inj q)
            have := H.pass a.transcript.task a.transcript.past.length (by omega); have := three_le a.transcript.task
            rw [if_neg (by omega)] at lent; omega
          · omega
        have free (f) (q : y = .inr f) (u : (waits f).isSome) : due (P a.transcript.task) (some y) = 0 := by
          subst q; cases f <;> first | rfl | cases u
        generalize due (P a.transcript.task) (some y) = o at paid free ⊢
        dsimp only
        split
        · rename_i f q
          obtain rfl : y = .inr f := by split_ifs at q; exact q
          let T (w' : World G) : Prop := w'.runs = w.runs ∧ (∀ I, (w.tables.lookup I).isSome → (w'.tables.lookup I).isSome) ∧
            ∀ I ∈ Transcript.sid (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G), (w'.tables.lookup I).isSome
          have go (w' : World G) (u : T w') (a' : PrepRun G) (q : a'.wait = none) (q' : a'.transcript = ⟨a.transcript.task, r :: a.transcript.past⟩) :
              Yields (fun y => (∀ a ∈ y.2.runs, Green y.2.tables a) ∧ bank φ y.2.runs + o + b₀ ≤ bank φ w.runs + C) (w'.settle μ c a' f) := by
            refine (yields_settle μ _ _ q _).mono fun y ⟨e₀, b, e₁, e₂, e₃, e₄⟩ => ?_
            have := bank_set (φ := φ) (b := b) e
            rw [e₁, e₀, u.1]; rw [q'] at e₂
            refine ⟨green_set (fun x s k s' => let v := h x s k s'; ⟨v.1, v.2.1, fun I i => u.2.1 I (v.2.2 I i)⟩)
              (green_of e₃ (by rw [e₂]; exact far f rfl) e₄ (by rw [e₂]; exact u.2.2)), ?_⟩
            have s : saved φ b = if (waits f).isSome then φ (a.transcript.past.length + 1) else 0 := by rw [saved, e₂, e₃]; rfl
            split_ifs at s with q
            · have := free f rfl q; omega
            · omega
          have A₁ (I) (q : Transcript.sid (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G) = some I) (s : (w.tables.lookup I).isSome) : T w :=
            ⟨rfl, fun _ => id, fun _ i => by obtain rfl := Option.some.inj (q.symm.trans i); exact s⟩
          have A₂ (I v) (q : Transcript.sid (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G) = some I) : T { w with tables := (I, v) :: w.tables } :=
            ⟨rfl, fun J s => by simp only [List.lookup_cons]; split; exacts [rfl, s],
              fun _ i => by obtain rfl := Option.some.inj (q.symm.trans i); simp⟩
          clear q
          split
          · rename_i I q
            split_ifs <;> exact Yields.bind (P := T) (by first | exact .pure (A₁ I q ‹_›) | exact .map fun _ => A₂ I _ q)
              fun w' u => .skip fun v => go w' u _ rfl rfl
          · rename_i q
            split_ifs <;> exact Yields.bind (P := T) (.pure ⟨rfl, fun _ => id, fun _ i => by rw [q] at i; cases i⟩)
              fun w' u => .skip fun v => go w' u _ rfl rfl
        · exact .pure ⟨(halt e).1, by have := (halt e).2; dsimp only; omega⟩
theorem leaves_host (H : Pays C D P φ) (x : Move G) (z : GameState G) (μ : Mode G (StateT (State G) (Prog Q R)))
    (h : ∀ a ∈ z.1.runs, Green z.1.tables a) : Leaves (fun y => (∀ a ∈ y.2.1.runs, Green y.2.1.tables a) ∧
      bank φ y.2.1.runs + passFee P x z.1 + drawFee D x z.1 ≤ bank φ z.1.runs + banks C x) (host μ x z) :=
  leaves_then (fun _ e => e) (yields_answer μ H x z.1 h z.2)
end MoulinMajority.Counted.Programs.Simulator
