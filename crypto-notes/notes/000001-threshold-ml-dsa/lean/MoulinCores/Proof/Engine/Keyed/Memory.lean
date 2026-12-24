import MoulinCores.Statement.Engine.Keyed
import MoulinCores.Proof.Engine.Specified.Stack
import SeedEngine.Keyed.Proof.Base

/-! # The memory of the code above the functionality: admissions, named keys and reads of streams -/
noncomputable section
namespace MoulinCores.Run.Stack
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open SeedEngine.Specified (Streaming Hashing Down)
open SeedEngine.Setup.Setting (Look Draw Gate)
open SeedEngine.Keyed.Proof
open Frame.Supply Enters

section General
variable {Q Q₁ σ α : Type} {A : Q → Type} {A₁ : Q₁ → Type}
/-- A relation on states that each call keeps holds at the end of a run. -/
theorem leaves_serve {h : (c : Q) → σ → Prog Q₁ A₁ (A c × σ)} {Rel : σ → σ → Prop} (refl : ∀ s, Rel s s) (trans : ∀ s t u, Rel s t → Rel t u → Rel s u)
    (hh : ∀ c s, Common.Leaves (fun r => Rel s r.2) (h c s)) {P : α → Prop} {x : Prog Q A α} (hx : Leaves P x) (s : σ) :
    Common.Leaves (fun r => P r.1 ∧ Rel s r.2) (x.serve h s) := by
  induction x generalizing s with
  | ret a => exact ⟨hx, refl s⟩
  | draw l k ih => exact fun b => ih b (hx b) s
  | ask c k ih => exact Ends.bind (hh c s) fun r e => Ends.mono (ih r.1 (hx r.1) r.2) fun _ y => ⟨y.1, trans _ _ _ e y.2⟩
theorem leaves_fst (h : (c : Q) → σ → Prog Q₁ A₁ (A c × σ)) {P : α → Prop} {x : Prog Q A α} (hx : Leaves P x) (s : σ) :
    Common.Leaves (fun r => P r.1) (x.serve h s) :=
  Ends.mono (leaves_serve (Rel := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ => Ends.triv _) hx s) fun _ y => y.1
/-- Two hosts that differ on calls which are never made. -/
theorem serve_congr {o : Q → Bool} {h h' : (c : Q) → σ → Prog Q₁ A₁ (A c × σ)} (e : ∀ c s, o c = false → h c s = h' c s) {x : Prog Q A α}
    (hx : x.Calls o 0) (s : σ) : x.serve h s = x.serve h' s := by
  induction x generalizing s with
  | ret => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hx b) s)
  | ask c k ih =>
    rw [ask_eq, serve_seq, serve_seq, serve_call, serve_call, e c s (by simpa using hx.1)]
    exact congrArg _ (funext fun r => ih r.1 (by simpa using hx.2 r.1) r.2)
theorem map_congr_leaves {β : Type} {P : α → Prop} {x : Prog Q A α} (hx : Leaves P x) {f g : α → β} (e : ∀ a, P a → f a = g a) : f <$> x = g <$> x :=
  Ends.congr hx fun a y => congrArg Prog.ret (e a y)
end General

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (K : F.Supply C C') (X : F.Rules C C') {B α : Type} {RB : B → Type}
  (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB) (w : K.Lots Z)
/-- All levels below the code that admits runs. -/
def low := stacked (stacked (K.ideally opens Z) (keeps (Draw.law K.setup))) (deep K X Z w)
theorem stack_low (c s) : K.stack X opens Z w c s = (fun r => (r.1.1.1, ((((r.1.1.2, r.1.2), r.2.1.1), r.2.1.2), r.2.2.1), r.2.2.2)) <$>
    ((K.salting c s.1.1.1.1.1).serve (Specified.gate K.serves) s.1.1.1.1.2).serve (low K X opens Z w) ((s.1.1.1.2, s.1.1.2), s.1.2, s.2) := by
  rw [stack_eq, low, show ∀ x, Prog.serve (stacked _ _) x _ = (fun r => (r.1.1, r.1.2, r.2)) <$> (x.serve _ _).serve _ _ from
    fun x => by rw [serve_stacked, Functor.map_map, id_map'], show ∀ x, Prog.serve (stacked (K.ideally opens Z) _) x _ =
      (fun r => (r.1.1, r.1.2, r.2)) <$> (x.serve _ _).serve _ _ from fun x => by rw [serve_stacked, Functor.map_map, id_map']]
  simp only [upper, stacked, serve_map, Functor.map_map]

variable {K Z}
theorem stays_trans {β : Type} {a b c : Option β} (h₁ : a.isSome → b = a) (h₂ : b.isSome → c = b) (h : a.isSome) : c = a :=
  (h₂ (by rw [h₁ h]; exact h)).trans (h₁ h)
/-- The party has admitted a run. -/
def Admitted (s : K.Memory Z) (j : p.Party) : Prop := (s.1.1.1.1.2.runs j).isSome
/-- Keys are named before a party has admitted. -/
def Firm (s : K.Memory Z) : Prop := ∀ j, Admitted s j → s.1.2.2.isSome
/-- Admissions and named keys stay. -/
def Step (s s' : K.Memory Z) : Prop := (∀ j, Admitted s j → Admitted s' j) ∧ (s.1.2.2.isSome → s'.1.2.2 = s.1.2.2)
theorem Step.refl (s : K.Memory Z) : Step s s := ⟨fun _ h => h, fun _ => rfl⟩
theorem Step.trans {s t u : K.Memory Z} (a : Step s t) (b : Step t u) : Step s u :=
  ⟨fun j h => b.1 j (a.1 j h), fun h => (b.2 (a.2 h ▸ h)).trans (a.2 h)⟩
theorem firm_first (w : K.Lots Z) : Firm (K.first Z w) := fun _ h => nomatch h
variable (K Z)

theorem deep_named (c s) : Common.Leaves (fun r => (s.1.2.isSome → r.2.1.2 = s.1.2) ∧ ((∃ k, c = .fix k) → r.2.1.2.isSome)) (deep K X Z w c s) := by
  refine Ends.map' (leaves_fst _ (P := fun r => (s.1.2.isSome → r.2.2 = s.1.2) ∧ ((∃ k, c = .fix k) → r.2.2.isSome)) ?_ _) fun _ h => h
  rcases c with c | _ | k | _ | _ | _
  · cases c <;> first | exact ⟨fun _ => rfl, nofun⟩ | exact Ends.map _ fun _ => ⟨fun _ => rfl, nofun⟩
  · exact Ends.map _ fun _ => ⟨fun _ => rfl, nofun⟩
  · refine Ends.map _ fun _ => ⟨fun h => ?_, fun _ => rfl⟩
    obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 h
    simp [e]
  · exact ⟨fun _ => rfl, nofun⟩
  all_goals exact Ends.map _ fun _ => ⟨fun _ => rfl, nofun⟩
theorem deep_serve {β : Type} (x : K.streams.Holder β) (s) :
    Common.Leaves (fun r => s.1.2.isSome → r.2.1.2 = s.1.2) (x.serve (deep K X Z w) s) :=
  Ends.mono (leaves_serve (Rel := fun s t => s.1.2.isSome → t.1.2 = s.1.2) (fun _ _ => rfl) (fun _ _ _ a b => stays_trans a b)
    (fun c s => Ends.mono (deep_named K X Z w c s) fun _ h => h.1) (Ends.triv x) s) fun _ h => h.2
theorem low_named (c s) : Common.Leaves (fun r => s.2.1.2.isSome → r.2.2.1.2 = s.2.1.2) (low K X opens Z w c s) :=
  Ends.map' (deep_serve K X Z w _ _) fun _ h => h
theorem low_fix (n s) : Common.Leaves (fun r => r.2.2.1.2.isSome) (low K X opens Z w (.inr (.fix n)) s) := by
  refine Ends.map' (P := fun r => r.2.1.2.isSome) ?_ fun _ h => h
  simp only [stacked, ideally, ask_eq, serve_map, serve_seq, map_bind]
  refine Ends.seq _ fun r => ?_
  simp only [serve_call, keeps, serve_map, bind_map_left]
  exact Ends.bind (deep_named K X Z w (.fix _) r.2) fun _ h => h.2 ⟨_, rfl⟩
theorem low_serve {β : Type} (x : Specified.Between K.streams K.setup B RB β) (s) :
    Common.Leaves (fun r => s.2.1.2.isSome → r.2.2.1.2 = s.2.1.2) (x.serve (low K X opens Z w) s) :=
  Ends.mono (leaves_serve (Rel := fun s t => s.2.1.2.isSome → t.2.1.2 = s.2.1.2) (fun _ _ => rfl) (fun _ _ _ a b => stays_trans a b)
    (low_named K X opens Z w) (Ends.triv x) s) fun _ h => h.2
theorem gate_serve (c t s) : Common.Leaves (fun r => (∀ j, (Gate.runs t j).isSome → (r.1.2.runs j).isSome) ∧ (r.1.2.runs = t.runs ∨ r.2.2.1.2.isSome))
    ((Specified.gate (RB := RB) K.serves c t).serve (low K X opens Z w) s) := by
  have same {x : Specified.Between K.streams K.setup B RB (Two (Two RB Look.Ans) Specified.Top.Ans c × Gate (F.setting C C') K.setup)}
      (h : Common.Leaves (fun r => r.2.runs = t.runs) x) : Common.Leaves (fun r => (∀ j, (Gate.runs t j).isSome → (r.1.2.runs j).isSome) ∧
        (r.1.2.runs = t.runs ∨ r.2.2.1.2.isSome)) (x.serve (low K X opens Z w) s) :=
    Ends.mono (leaves_fst _ h s) fun _ e => ⟨fun _ y => e ▸ y, .inl e⟩
  rcases c with (c | c | c) | c | ⟨i, z⟩ | ⟨i, m⟩ | ⟨i, a, x⟩ | z | _
  case inr.admit =>
    simp only [Specified.gate, Setup.Setting.gate, serve_seq]
    refine Ends.seq _ fun r => ?_
    obtain ⟨_ | a, s'⟩ := r
    · exact ⟨fun _ y => y, .inl rfl⟩
    · dsimp only
      split
      · rw [serve_map]
        have e : Prog.serve (low K X opens Z w) (.ask (.inr (.fix a.name)) .ret) s' = low K X opens Z w (.inr (.fix a.name)) s' := serve_call ..
        refine Ends.map' (e ▸ low_fix K X opens Z w a.name s') fun r h => ⟨fun j y => ?_, .inr h⟩
        by_cases e : j = i
        · simp [e]
        · simpa [e] using y
      · exact ⟨fun _ y => y, .inl rfl⟩
  all_goals refine same ?_; simp only [Specified.gate, Setup.Setting.gate]
  · exact Ends.map _ fun _ => rfl
  · refine Ends.map _ fun a => ?_
    split
    · rfl
    · split <;> rfl
  · split
    · refine Ends.seq _ fun a => ?_
      split
      · split
        exacts [rfl, Ends.map _ fun _ => rfl]
      · rfl
    · exact Ends.map _ fun _ => rfl
  · exact Ends.map _ fun _ => rfl
  · split
    exacts [Ends.map _ fun _ => rfl, rfl]
  · split
    · split
      exacts [Ends.map _ fun _ => rfl, rfl]
    · rfl
  all_goals exact Ends.map _ fun _ => rfl
/-- **Each call keeps admissions and named keys.** -/
theorem stack_step (c) {s : K.Memory Z} (h : Firm s) : Common.Leaves (fun r => Firm r.2 ∧ Step s r.2) (K.stack X opens Z w c s) := by
  rw [stack_low]
  refine Ends.map' (Ends.and (low_serve K X opens Z w _ _) (P' := fun r => (∀ j, Admitted s j → (r.1.2.runs j).isSome) ∧
    (r.1.2.runs = s.1.1.1.1.2.runs ∨ r.2.2.1.2.isSome)) ?_) fun r y => ⟨fun j a => ?_, y.2.1, y.1⟩
  · rcases c with c | j | z
    · simp only [salting, serve_map, serve_call]
      exact Ends.map' (gate_serve K X opens Z w _ _ _) fun _ y => y
    · simp only [salting, serve_map, serve_call]
      exact Ends.map' (gate_serve K X opens Z w (.inr (.draw j _)) _ _) fun _ y => y
    · exact ⟨fun _ y => y, .inl rfl⟩
  · refine y.2.2.elim (fun e => ?_) id
    have : s.1.2.2.isSome := h j (show (s.1.1.1.1.2.runs j).isSome from e ▸ a)
    exact y.1 this ▸ this
theorem serve_step (x : Prog (K.Port B) (Port.Ans RB) α) {s : K.Memory Z} (h : Firm s) :
    Common.Leaves (fun r => Firm r.2 ∧ Step s r.2) (x.serve (K.stack X opens Z w) s) := by
  induction x generalizing s with
  | ret a => exact ⟨h, .refl s⟩
  | draw l k ih => exact fun b => ih b h
  | ask c k ih => exact Ends.bind (stack_step K X opens Z w c h) fun r e => Ends.mono (ih r.1 e.1) fun _ y => ⟨y.1, e.2.trans y.2⟩

/-! ## Reads of streams -/
variable {K} in
/-- The answer to a read. -/
def streamed (s : K.Memory Z) (j : p.Party) (a : (F.setting C C').KeyName) (x : K.streams.Other) : Option (K.streams.long.Out x) :=
  if Admitted s j ∧ Has (G := F.setting C C') j a then some (K.known Z w s a x) else none
theorem streamed_pos {s : K.Memory Z} {j a} (x) (h : Admitted s j) (h' : Has (G := F.setting C C') j a) : streamed Z w s j a x = some (K.known Z w s a x) :=
  if_pos ⟨h, h'⟩
theorem streamed_neg {s : K.Memory Z} {j a} (x) (h : ¬ (Admitted s j ∧ Has (G := F.setting C C') j a)) : streamed Z w s j a x = none := if_neg h
/-- **A read is answered from the memory.** -/
theorem stack_stream (j a x s) : K.stack X opens Z w (.top (.inr (.stream j a x))) s = pure (streamed Z w s j a x, s) := by
  rw [stack_low]
  simp only [salting, serve_map, serve_call, Specified.gate]
  split
  · next m e =>
    by_cases h : Has (G := F.setting C C') j a
    · rw [if_pos h]
      exact Eq.trans rfl (congrArg (fun v => Prog.ret (v, s)) (streamed_pos K Z w (s := s) x (by rw [Admitted, e]; rfl) h)).symm
    · rw [if_neg h]
      exact Eq.trans rfl (congrArg (fun v => Prog.ret (v, s)) (streamed_neg K Z w (s := s) x fun y => h y.2)).symm
  · next e => exact Eq.trans rfl (congrArg (fun v => Prog.ret (v, s)) (streamed_neg K Z w (s := s) (a := a) x fun y => by rw [Admitted, e] at y; cases y.1)).symm
theorem read_serve (j a x s) : (K.read j a x).serve (K.stack X opens Z w) s = pure (streamed Z w s j a x, s) := (serve_call ..).trans (stack_stream ..)
theorem known_step {s s' : K.Memory Z} (e : s'.1.2.2 = s.1.2.2) (a x) : K.known Z w s' a x = K.known Z w s a x :=
  congrArg (fun k => Specified.given _ _ _ _ (Option.getD k _) _) e
variable {K} (L : K.Layer)
/-- The layer keys of a party that has admitted. -/
def keysOf (s : K.Memory Z) (j i : p.Party) : L.Key := if i = j then Classical.arbitrary _ else L.cut (K.known Z w s (.inr (.inl s(j, i))) L.label)
theorem has_pair (j i : p.Party) : Has (G := F.setting C C') j (.inr (.inl s(j, i))) ↔ i ≠ j := by simp [Has, eq_comm]
theorem serve_each_pure {Q Q₁ σ β : Type} {A : Q → Type} {A₁ : Q₁ → Type} {h : (c : Q) → σ → Prog Q₁ A₁ (A c × σ)} {s : σ} {n : ℕ}
    {f : Fin n → Prog Q A β} {v : Fin n → β} (e : ∀ i, (f i).serve h s = pure (v i, s)) : (each n f).serve h s = pure (v, s) := by
  induction n with
  | zero => exact congrArg (fun y => Prog.ret (y, s)) (Subsingleton.elim _ _)
  | succ n ih => simp only [each_succ, serve_seq, e, pure_bind, ih (fun i => e i.succ), serve_pure]; exact congrArg (fun y => Prog.ret (y, s)) (Fin.cons_self_tail v)
/-- **The derivation of layer keys.** -/
theorem derive_eq (j s) : (L.derive j).serve (K.stack X opens Z w) s = pure (if 1 < p.N ∧ Admitted s j then some (keysOf Z w L s j) else none, s) := by
  rw [Layer.derive, serve_seq, serve_each_pure fun i => read_serve K X opens Z w j _ _ s, pure_bind, serve_pure]
  dsimp only
  congr 2
  by_cases h : 1 < p.N ∧ Admitted s j
  · rw [if_pos h, if_pos ⟨h.1, fun i e => by rw [streamed_pos K Z w _ h.2 ((has_pair j i).2 e)]; rfl⟩]
    congr 1; funext i
    by_cases e : i = j
    · rw [streamed_neg K Z w _ fun y => (has_pair j i).1 y.2 e, keysOf, if_pos e]; rfl
    · rw [streamed_pos K Z w _ h.2 ((has_pair j i).2 e), keysOf, if_neg e]; rfl
  · rw [if_neg h, if_neg]
    rintro ⟨a, b⟩
    have : Nontrivial p.Party := Fin.nontrivial_iff_two_le.2 a
    obtain ⟨i, e⟩ := exists_ne j
    have := b i e
    rw [streamed_neg K Z w _ fun y => h ⟨a, y.1⟩] at this
    cases this

/-! ## Streams that only reads touch -/
variable (K) {w} {w' : K.Lots Z}
theorem deep_congr (e₁ : w'.2.1 = w.2.1) (e₂ : ∀ u, w'.2.2 (.inl u) = w.2.2 (.inl u)) (c s) (h : ∀ a x, c ≠ .read a x) : deep K X Z w' c s = deep K X Z w c s := by
  simp only [deep, stacked, e₁]
  rcases c with c | _ | k | _ | _ | ⟨i, n, u⟩
  · cases c <;> rfl
  · rfl
  · simp only [Specified.simulator, Specified.given]
    congr! 10 with P u
    exact congrArg (fun v => K.streams.read P u (ite _ v _)) (e₂ u)
  · exact absurd rfl (h _ _)
  · rfl
  · simp only [Specified.simulator, Specified.given]
    congr! 10
    exact e₂ u
/-- **A call that is no read of a stream does not see the streams under labels of other steps.** -/
theorem stack_congr (e₁ : w'.2.1 = w.2.1) (e₂ : ∀ u, w'.2.2 (.inl u) = w.2.2 (.inl u)) (c s) (h : ∀ j a x, c ≠ .top (.inr (.stream j a x))) :
    K.stack X opens Z w' c s = K.stack X opens Z w c s := by
  rw [stack_eq, stack_eq]
  refine congrArg _ (serve_congr (o := fun | .read .. => true | _ => false) (fun c s y => deep_congr K X Z e₁ e₂ c s (by rintro a x rfl; cases y)) ?_ _)
  let o₁ : (B ⊕ K.setup.Look) ⊕ Down K.streams K.setup → Bool := fun | .inr (.stream ..) => true | _ => false
  let o₀ : (B ⊕ K.setup.Look) ⊕ Specified.Top K.streams K.setup → Bool := fun | .inr (.stream ..) => true | _ => false
  refine calls_stacked (calls_keeps _ _) (calls_stacked (o := o₁) ?_ (calls_stacked (o := o₀) ?_ ?_))
  · rintro (c | _ | _ | _ | _ | _ | _) t
    · exact Calls.map (via_none (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) _ _)
    · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    all_goals exact ⟨le_rfl, fun _ => trivial⟩
  · have low (c) : (Prog.ask (.inl c) .ret : Specified.Between K.streams K.setup B RB _).Calls o₁ 0 := ⟨le_rfl, fun _ => trivial⟩
    rintro ((c | c | c) | c | ⟨i, z⟩ | ⟨i, m⟩ | ⟨i, a, x⟩ | z | _) t <;> simp only [Specified.gate, Setup.Setting.gate]
    · exact (low _).map
    · exact (low _).map
    · refine Calls.ite (Calls.bind_le (b := 0) (low _) (fun a => ?_) le_rfl) (low _).map
      split
      exacts [Calls.ite trivial (low _).map, trivial]
    · exact Calls.map ⟨le_rfl, fun _ => trivial⟩
    · exact Calls.ite (Calls.map ⟨le_rfl, fun _ => trivial⟩) trivial
    · refine Calls.bind_le (b := 0) (low _) (fun a => ?_) le_rfl
      split
      exacts [Calls.ite (Calls.map ⟨le_rfl, fun _ => trivial⟩) trivial, trivial]
    · split
      exacts [Calls.ite (Calls.map ⟨le_rfl, fun _ => trivial⟩) trivial, trivial]
    all_goals exact Calls.map ⟨le_rfl, fun _ => trivial⟩
  · rcases c with ((_ | _) | _ | _ | _ | _ | _ | _) | _ | _ <;> first | exact absurd rfl (h _ _ _) | exact (Calls.call _).map | trivial

end MoulinCores.Run.Stack
