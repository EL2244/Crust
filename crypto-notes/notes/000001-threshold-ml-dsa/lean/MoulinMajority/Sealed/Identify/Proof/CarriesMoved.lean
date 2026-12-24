import MoulinMajority.Sealed.Identify.Proof.Carry
/-! # How the moves of the game change the runs before the commit point -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Root
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Mch MoulinMajority.Approvals.Core
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {α β : Type} {w w' : World G}

/-- The run takes no reply. -/
def Still (a : PrepRun G) : Prop := a.wait = none ∨ a.log = []
/-- The first reply of the run is settled. -/
def Firm (a : PrepRun G) : Prop := a.transcript.past ≠ [] ∨ Still a
def Moved : (x : Move G) → World G → x.Reply → World G → Prop
  | .look, w, y, w' => y.2 = w.runs.length ∧ w'.runs = w.runs
  | .online _, w, _, w' => w'.runs = w.runs
  | .start _ t, w, _, w' => w'.runs = w.runs ∨ ∃ a, w'.runs = w.runs ++ [a] ∧ a.transcript = ⟨t, []⟩
  | .abort c, w, _, w' => w'.runs = w.runs ∨ ∃ a, w.runs[c]? = some a ∧ w'.runs = w.runs.set c { a with wait := none }
  | .reply c r _, w, _, w' => (w'.runs = w.runs ∧ ∀ a ∈ w.runs[c]?, Still a) ∨ ∃ a b, w.runs[c]? = some a ∧ ¬ Still a ∧ w'.runs = w.runs.set c b ∧
      (b.transcript = a.transcript ∧ b.wait = none ∨ b.transcript = ⟨a.transcript.task, r :: a.transcript.past⟩)
theorem settle_runs {o : Oracles} (w : World G) (s : State G) (c : ℕ) (a : PrepRun G) (q) :
    Linking.Mch.At o (fun y => ∃ b, y.1.2.runs = w.runs.set c b ∧ b.transcript = a.transcript) (w.settle μ₀ c a q s) := by
  cases q with
  | ask x _ => exact x.elim
  | fail => exact at_pure ⟨a, rfl, rfl⟩
  | send m k => rw [settle_fly]; exact at_pure ⟨_, rfl, rfl⟩
  | done κ =>
    rw [settle_done]
    rcases hI : ({ a with result := some κ } : PrepRun G).transcript.sid with _ | I
    · rw [pass_none (h := hI)]; exact at_pure ⟨_, rfl, rfl⟩
    rw [pass_eq (h := hI)]
    refine at_then o (P := fun y => y.1.runs = w.runs.set c { a with result := some κ }) ?_ fun w' s' u => ?_
    · unfold World.firstAt; split_ifs
      · exact at_pure rfl
      · exact at_map (at_map (at_pure rfl))
    · exact at_map (at_any fun _ => ⟨_, u, rfl⟩)
theorem still_of_take {a : PrepRun G} {tags f r p} : a.take tags f r p = none ↔ Still a := by
  unfold Run.take Still
  rcases a.wait with _ | k
  · simp
  rcases a.log with _ | ⟨⟨s, b⟩, l⟩ <;> simp
theorem moved {o : Oracles} {z z' : GameState G} (x : Move G) {y} (d : Approvals.Does o x z y z') : Moved x z.1 y z'.1 := by
  obtain ⟨w, s⟩ := z
  cases x with
  | look => exact does_at (U := fun r => Moved .look w r.1.1 r.1.2) d (at_pure ⟨rfl, rfl⟩)
  | online x => exact congrArg World.runs (does_after (U := fun _ => True) d (at_true _)).1
  | abort e =>
    refine does_at (U := fun r => Moved (.abort e) w r.1.1 r.1.2) d ?_
    rw [answer_stop]
    rcases ha : w.runs[e]? with _ | a
    exacts [at_pure (.inl rfl), at_pure (.inr ⟨a, ha, rfl⟩)]
  | start j t =>
    refine does_at (U := fun r => Moved (.start j t) w r.1.1 r.1.2) d ?_
    rw [answer_start]
    refine at_then o (at_true _) fun b s' _ => ?_
    split_ifs
    exacts [at_pure (.inr ⟨_, rfl, rfl⟩), at_pure (.inl rfl)]
  | reply e r p =>
    refine does_at (U := fun y => Moved (.reply e r p) w y.1.1 y.1.2) d ?_
    rcases hh : w.hears e r p with _ | y
    · rw [answer_reply_none _ _ _ hh]
      refine at_pure (.inl ⟨rfl, fun a ha => by_contra fun n => ?_⟩)
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 fun u : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p = none => n (still_of_take.1 u)
      simp [World.hears, Option.mem_def.1 ha, hy] at hh
    rcases ha : w.runs[e]? with _ | a
    · simp [World.hears, ha] at hh
    have live : ¬ Still a := fun u => by simp [World.hears, ha, still_of_take.2 u] at hh
    rcases y with x | k
    · rw [answer_reply_word _ _ _ ha hh]; exact at_pure (.inr ⟨a, _, ha, live, rfl, .inl ⟨rfl, rfl⟩⟩)
    rw [answer_reply _ _ _ ha hh]
    refine at_then o (P := fun y => y.1.runs = w.runs) ?_ fun w₁ s₁ u => ?_
    · unfold World.drawn
      rcases (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
      · exact at_pure rfl
      · dsimp only; split_ifs
        exacts [at_pure rfl, at_map (at_any fun _ => rfl)]
    refine at_then o (at_true _) fun dv s₂ _ => (settle_runs w₁ s₂ e _ k).mono fun y ⟨b, v, v'⟩ => .inr ⟨a, b, ha, live, ?_, .inr v'⟩
    rw [v]; exact congrArg (List.set · e b) u

/-- On each path of the calls, with the moves read as above, the result and the last world meet Q. -/
def Wo : Calls G α → World G → (α → World G → Prop) → Prop
  | .ret a, w, Q => Q a w
  | .draw p k, w, Q => ∀ b ∈ p.support, Wo (k b) w Q
  | .ask (.inl x) k, w, Q => ∀ y w', Moved x.1 w y w' → Wo (k y) w' Q
  | .ask (.inr _) k, w, Q => ∀ y, Wo (k y) w Q
variable {Q Q' : α → World G → Prop} {p : Calls G α}
theorem Wo.both {F : World G → Prop} (hF : ∀ x w y w', Moved x w y w' → F w → F w') (f : F w) (h : Wo p w Q) (u : ∀ a w', F w' → Q a w' → Q' a w') : Wo p w Q' := by
  induction p generalizing w with
  | ret a => exact u _ _ f h
  | draw q k ih => exact fun b m => ih b f (h b m)
  | ask x k ih =>
    rcases x with x | x
    exacts [fun y w' m => ih y (hF _ _ _ _ m f) (h y w' m), fun y => ih y f (h y)]
theorem Wo.mono (h : Wo p w Q) (u : ∀ a w', Q a w' → Q' a w') : Wo p w Q' := h.both (F := fun _ => True) (fun _ _ _ _ _ _ => trivial) trivial fun a w' _ => u a w'
theorem Wo.bind {f : α → Calls G β} {U : β → World G → Prop} (h : Wo p w fun a w' => Wo (f a) w' U) : Wo (p >>= f) w U := by
  show Wo (p.bind f) w U
  induction p generalizing w with
  | ret a => exact h
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih =>
    rcases x with x | x
    exacts [fun y w' m => ih y (h y w' m), fun y => ih y (h y)]
theorem cells_keep (g : (z : Cell G ⊕ Ora) → Below G z) (q : Cells G α) (z : GameState G) :
    Linking.Mch.At g (·.2 = z) ((q.via fun c => .ask (.inr c) .ret : Under' G α).serve (floor G) z) := by
  induction q with
  | ret a => exact at_pure rfl
  | draw q k ih => exact at_draw ih
  | ask c k ih => exact at_bind (P := (·.2 = z)) (fun r m => by rw [(PMF.mem_support_pure_iff ..).1 m]) fun r u => u ▸ ih r.1
theorem Wo.sound (g : (z : Cell G ⊕ Ora) → Below G z) {z : GameState G} (h : Wo p z.1 Q) (u : Shelf G) :
    Linking.Mch.At g (fun r => Q r.1.1 r.2.1) ((p.serve route u).serve (floor G) z) := by
  induction p generalizing z u with
  | ret a => exact at_pure h
  | draw q k ih => exact fun r m => let ⟨b, v, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih b (h b v) u r m
  | ask x k ih =>
    rw [show (Prog.ask x k).serve route u = route x u >>= fun y => (k y.1).serve route y.2 from rfl, Settle.serve_then]
    rcases x with x | x
    · refine at_bind (P := fun r => Moved x.1 z.1 r.1.1 r.2.1) ?_ fun r v => ih _ (h _ _ v) _
      refine at_bind (P := fun r => Moved x.1 z.1 r.1 r.2.1) (fun r m => ?_) fun r v => at_pure v
      rw [show floor G (.inl x.1) z = second (Sessions.core x.1 z) from rfl, fixed_second'] at m
      exact moved x.1 (y := r.1) (z' := r.2) m
    · exact at_bind (cells_keep g (x.serve u) z) fun r v => ih _ (v ▸ h _) _

/-! ## The invariant -/
abbrev Roots (G : Setup) := List (Dig × Task G × (Party G → ℕ ⊕ ℕ))
def Has (w : World G) (c : ℕ) (t : Task G) : Prop := ∃ a ∈ w.runs[c]?, a.transcript.task = t
structure Held (L : Roots G) (N : ℕ → Prop) (w : World G) : Prop where
  root : ∀ a ∈ w.runs, (∃ S key K, a.transcript.task = .batch S key K) → ∀ r ∈ a.transcript.past.getLast?, L.lookup r.sid = some (a.transcript.task, r.nonces)
  task : ∀ rid t root, L.lookup rid = some (t, root) → ∀ j c, root j = .inl c → Has w c t
  firm : ∀ c, N c → ∃ a ∈ w.runs[c]?, Firm a
variable {L : Roots G} {N N' : ℕ → Prop}
theorem Held.less (h : Held L N w) (u : ∀ c, N' c → N c) : Held L N' w := ⟨h.root, h.task, fun c v => h.firm c (u c v)⟩
theorem get_set {P : PrepRun G → Prop} {l : List (PrepRun G)} {c e : ℕ} {a b} (ha : l[c]? = some a) (u : P a → P b) (h : ∃ x ∈ l[e]?, P x) : ∃ x ∈ (l.set c b)[e]?, P x := by
  obtain ⟨x, hx, v⟩ := h
  by_cases q : c = e
  · subst q; cases ha.symm.trans hx
    exact ⟨b, by rw [Option.mem_def, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1], u v⟩
  · exact ⟨x, by rw [Option.mem_def, List.getElem?_set_ne q]; exact hx, v⟩
/-- What every move keeps: a property of one run that survives the changes of a run. -/
theorem Moved.keeps {P : PrepRun G → Prop} (stop : ∀ a b : PrepRun G, b.transcript = a.transcript → b.wait = none → P a → P b)
    (next : ∀ (a b : PrepRun G) r, ¬ Still a → b.transcript = ⟨a.transcript.task, r :: a.transcript.past⟩ → P a → P b) {x y} (m : Moved x w y w') {e : ℕ}
    (h : ∃ a ∈ w.runs[e]?, P a) : ∃ a ∈ w'.runs[e]?, P a := by
  cases x with
  | look => exact m.2 ▸ h
  | online => exact (show w'.runs = w.runs from m) ▸ h
  | start =>
    rcases m with m | ⟨a, m, -⟩
    · exact m ▸ h
    · obtain ⟨x, hx, v⟩ := h
      exact ⟨x, by rw [Option.mem_def, m, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1]; exact hx, v⟩
  | abort =>
    rcases m with m | ⟨a, ha, m⟩
    exacts [m ▸ h, m ▸ get_set ha (stop _ _ rfl rfl) h]
  | reply =>
    rcases m with m | ⟨a, b, ha, live, m, u | u⟩
    exacts [m.1 ▸ h, m ▸ get_set ha (stop _ _ u.1 u.2) h, m ▸ get_set ha (next _ _ _ live u) h]
theorem Moved.has {x y c t} (m : Moved x w y w') (h : Has w c t) : Has w' c t :=
  m.keeps (P := (·.transcript.task = t)) (fun _ _ u _ v => u ▸ v) (fun _ _ _ _ u v => by rw [u]; exact v) h
theorem Moved.firm {x y} {c : ℕ} (m : Moved x w y w') (h : ∃ a ∈ w.runs[c]?, Firm a) : ∃ a ∈ w'.runs[c]?, Firm a :=
  m.keeps (fun _ _ _ u _ => .inr (.inl u)) (fun _ _ _ _ u _ => .inl (by rw [u]; nofun)) h
/-- A move keeps the invariant if each first reply that it gives comes from the list. -/
theorem Held.step (h : Held L N w) {x y} (m : Moved x w y w') (u : ∀ c r p a, x = .reply c r p → w.runs[c]? = some a → ¬ Firm a →
    L.lookup r.sid = some (a.transcript.task, r.nonces)) : Held L N w' := by
  refine ⟨?_, fun rid t root e j c v => m.has (h.task rid t root e j c v), fun c v => m.firm (h.firm c v)⟩
  have put {c : ℕ} {a b} (ha : w.runs[c]? = some a) (e : w'.runs = w.runs.set c b) (v : (∃ S key K, b.transcript.task = .batch S key K) →
      ∀ r ∈ b.transcript.past.getLast?, L.lookup r.sid = some (b.transcript.task, r.nonces)) : ∀ a ∈ w'.runs, (∃ S key K, a.transcript.task = .batch S key K) →
      ∀ r ∈ a.transcript.past.getLast?, L.lookup r.sid = some (a.transcript.task, r.nonces) := fun x hx => by
    rw [e] at hx
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    exacts [h.root x hx, v]
  cases x with
  | look => exact m.2 ▸ h.root
  | online => exact (show w'.runs = w.runs from m) ▸ h.root
  | start =>
    rcases m with m | ⟨a, m, e⟩
    · exact m ▸ h.root
    · intro x hx
      rw [m] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact h.root x hx
      · cases List.mem_singleton.1 hx; rw [e]; nofun
  | abort =>
    rcases m with m | ⟨a, ha, m⟩
    exacts [m ▸ h.root, put ha m (h.root a (List.mem_of_getElem? ha))]
  | reply c r p =>
    rcases m with m | ⟨a, b, ha, live, m, e | e⟩
    · exact m.1 ▸ h.root
    · exact put ha m (e.1 ▸ h.root a (List.mem_of_getElem? ha))
    · refine put ha m ?_
      rw [e]
      intro bt r' hr
      rcases hp : a.transcript.past with _ | ⟨r₀, l⟩
      · rw [hp] at hr; cases hr
        exact u c r p a rfl ha fun v => v.elim (· hp) live
      · exact h.root a (List.mem_of_getElem? ha) bt r' (by rw [hp] at hr ⊢; exact hr)
/-- After a reply the first reply of the run is settled. -/
theorem Moved.settles {c r p y t} (m : Moved (.reply c r p) w y w') (h : Has w c t) : ∃ a ∈ w'.runs[c]?, Firm a := by
  obtain ⟨a, ha, -⟩ := h
  rcases m with m | ⟨a', b, ha', -, m, e⟩
  · exact ⟨a, m.1 ▸ ha, .inr (m.2 a ha)⟩
  · refine ⟨b, by rw [Option.mem_def, m, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha').1], ?_⟩
    rcases e with e | e
    exacts [.inr (.inl e.2), .inl (by rw [e]; nofun)]
/-- The weight of a reply to a run outside N. -/
def fine (N : ℕ → Prop) : Call G → ℕ
  | .inl (.reply c _ _, _) => if N c then 0 else 1
  | _ => 0
theorem Held.pay {P : α → Prop} (h : Held L N w) (u : Pay (fine N) p 0 P) : Wo p w fun a w' => P a ∧ Held L N w' := by
  induction p generalizing w with
  | ret a => exact ⟨u, h⟩
  | draw q k ih => exact fun b m => ih b h (u b m)
  | ask x k ih =>
    rcases x with ⟨x, o⟩ | x
    · refine fun y w' m => ih y (h.step m fun c r p a e ha n => ?_) ((u.2 y).up (Nat.sub_le ..))
      subst e
      have v : N c := by_contra fun v => by have := u.1; simp [fine, v] at this
      obtain ⟨a', ha', f⟩ := h.firm c v
      cases ha.symm.trans ha'
      exact (n f).elim
    · exact fun y => ih y h ((u.2 y).up (Nat.sub_le ..))
end MoulinMajority.Sealed.Identify.Root
