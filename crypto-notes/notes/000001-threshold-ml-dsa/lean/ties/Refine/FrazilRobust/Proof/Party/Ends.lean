import Refine.FrazilRobust.Proof.Party.Loose
/-! # Ends of steps, and the steps on the batch in work -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Fits
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.sources (Want Expanded)
open frazil_robust.holder (Holder)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof.Lists (mem_rising rising_sorted rising_nodup umax shl_one grown push_at deref_mut_spec mapM_take nats_at copy_eq
  try_inj bind_some pure_some pure_ok)
open Refine.Frazil.Shelf (index_eq index_eq' index_mut_eq index_mut_eq' slice_index_eq vec_ext bytes_eq ident_inj)
set_option linter.unusedSectionVars false

open frazil_robust.stock (Held Ready Mark)
open frazil_robust.ahead (Ahead)

/-- Each end of the steps from s meets Q. -/
def Ends {σ α : Type} (x : Acts σ α) (s : σ) (Q : Except Abort α → σ → Prop) : Prop := ∀ r t, x.run s = .ok (r, t) → Q r t
namespace Ends
variable {σ α β : Type} {s : σ} {Q : Except Abort β → σ → Prop}
theorem pure {b} (h : Q (.ok b) s) : Ends (Pure.pure b) s Q := fun _ _ u => by cases ok_inj u; exact h
theorem throw {e} (h : Q (.error e) s) : Ends (throw e) s Q := fun _ _ u => by cases ok_inj u; exact h
theorem mono {P} {x : Acts σ β} (h : Ends x s P) (c : ∀ r t, P r t → Q r t) : Ends x s Q := fun r t u => c r t (h r t u)
theorem bind {x : Acts σ α} {f : α → Acts σ β} (P) (h : Ends x s P) (he : ∀ e t, P (.error e) t → Q (.error e) t)
    (ho : ∀ a t, P (.ok a) t → Ends (f a) t Q) : Ends (x >>= f) s Q := fun _ _ u => by
  obtain ⟨e, t, v, ⟨⟩⟩ | ⟨a, t, v, w⟩ := acts_ok u
  exacts [he e _ (h _ _ v), ho a t (h _ _ v) _ _ w]
theorem last {x : Calling β} (h : ∀ r, x.run = .ok r → Q r s) : Ends (FrazilRobust.inside x) s Q := fun _ _ u => by
  obtain ⟨r, v, ⟨⟩⟩ := inside_ok u; exact h _ v
theorem inside {x : Calling α} {f : α → Acts σ β} (he : ∀ e, Q (.error e) s) (ho : ∀ a, x.run = .ok (.ok a) → Ends (f a) s Q) :
    Ends (FrazilRobust.inside x >>= f) s Q :=
  bind (fun r t => x.run = .ok r ∧ t = s) (last fun _ v => ⟨v, rfl⟩) (fun e _ v => v.2 ▸ he e) fun a _ v => v.2 ▸ ho a v.1
theorem test {c e} {f : Unit → Acts σ β} (he : ∀ e, Q (.error e) s) (ho : c → Ends (f ()) s Q) : Ends (FrazilRobust.inside (test c e) >>= f) s Q :=
  inside he fun _ v => by obtain ⟨hc, -⟩ | ⟨-, ⟨⟩⟩ := test_ok v; exact ho hc
theorem get {f : σ → Acts σ β} (h : Ends (f s) s Q) : Ends (get >>= f) s Q :=
  bind (fun r t => r = .ok s ∧ t = s) (fun _ _ u => by cases ok_inj (acts_get s ▸ u); exact ⟨rfl, rfl⟩) nofun fun _ _ ⟨a, b⟩ => by cases a; exact b ▸ h
theorem set {t} {Q : Except Abort Unit → σ → Prop} (h : Q (.ok ()) t) : Ends (becomes t) s Q := fun _ _ u => by cases ok_inj u; exact h
theorem change {g} {Q : Except Abort Unit → σ → Prop} (h : Q (.ok ()) (g s)) : Ends (modify g) s Q :=
  fun _ _ u => by cases ok_inj (acts_modify g s ▸ u); exact h
theorem becomes {t} {f : Unit → Acts σ β} (h : Ends (f ()) t Q) : Ends (becomes t >>= f) s Q :=
  bind (fun r u => r = .ok () ∧ u = t) (set ⟨rfl, rfl⟩) nofun fun _ _ v => v.2 ▸ h
theorem modify {g} {f : Unit → Acts σ β} (h : Ends (f ()) (g s) Q) : Ends (modify g >>= f) s Q :=
  bind (fun r u => r = .ok () ∧ u = g s) (change ⟨rfl, rfl⟩) nofun fun _ _ v => v.2 ▸ h
theorem value {a : α} {f : α → Acts σ β} (h : Ends (f a) s Q) : Ends (Pure.pure a >>= f) s Q :=
  bind (fun r u => r = .ok a ∧ u = s) (pure ⟨rfl, rfl⟩) nofun fun _ _ ⟨a, b⟩ => by cases a; exact b ▸ h
theorem map {x : Acts σ α} {g : α → β} (h : Ends x s fun r => Q (r.map g)) : Ends (g <$> x) s Q :=
  acts_map g x ▸ bind _ h (fun _ _ => id) fun _ _ => pure
theorem catch' {x : Acts σ β} {f : Abort → Acts σ β} (P) (h : Ends x s P) (ho : ∀ a t, P (.ok a) t → Q (.ok a) t)
    (he : ∀ e t, P (.error e) t → Ends (f e) t Q) : Ends (tryCatch x f) s Q := fun _ _ u => by
  obtain ⟨⟨e | a, t⟩, v, w⟩ := ok_of_bind (acts_catch x f s ▸ u)
  · exact he e t (h _ _ v) _ _ w
  · cases ok_inj w; exact ho a _ (h _ _ v)
theorem ite {c : Prop} [Decidable c] {x y : Acts σ β} (hx : c → Ends x s Q) (hy : ¬ c → Ends y s Q) : Ends (if c then x else y) s Q := by
  split
  exacts [hx ‹_›, hy ‹_›]
/-- A first part that keeps I. -/
theorem keep {I : σ → Prop} {x : Acts σ α} {f : α → Acts σ β} (h : Ends x s fun _ => I) (he : ∀ e t, I t → Q (.error e) t)
    (ho : ∀ a t, I t → Ends (f a) t Q) : Ends (x >>= f) s Q := bind _ h he ho
theorem fold {ι : Type} {I : σ → Prop} {g : β → ι → Acts σ β} (hg : ∀ b x t, I t → Ends (g b x) t fun _ => I) (l : List ι) {b s} (h : I s) :
    Ends (l.foldlM g b) s fun _ => I := by
  induction l generalizing b s with
  | nil => exact pure h
  | cons x l ih => rw [List.foldlM_cons]; exact keep (hg b x s h) (fun _ _ => id) fun _ _ => ih
theorem each {ι : Type} {I : σ → Prop} {g : ι → Acts σ β} (hg : ∀ x t, I t → Ends (g x) t fun _ => I) (l : List ι) {s} (h : I s) :
    Ends (l.mapM g) s fun _ => I := by
  induction l generalizing s with
  | nil => exact pure h
  | cons x l ih => rw [List.mapM_cons]; exact keep (hg x s h) (fun _ _ => id) fun _ _ q => keep (ih q) (fun _ _ => id) fun _ _ z => pure z
theorem caught {x : Acts σ α} {f : Except Abort α → Acts σ β} (P) (h : Ends x s P) (ho : ∀ r t, P r t → Ends (f r) t Q) :
    Ends (caught x >>= f) s Q :=
  bind (fun r t => ∃ a, r = .ok a ∧ P a t) (fun _ _ u => by obtain ⟨⟨c, t⟩, v, e⟩ := map_ok u; cases e; exact ⟨_, rfl, h _ _ v⟩)
    (fun _ _ ⟨_, e, _⟩ => nomatch e)
    fun _ t ⟨_, e, q⟩ => by cases e; exact ho _ t q
end Ends

theorem orElse_ok {α : Type} {e} {x : Option α} {a} (h : orElse e x = .ok a) : x = some a := by cases x <;> cases h; rfl

variable [X : Ext] {aes : Cipher}
def Running (A : Ahead) : Prop := ∃ r O, A.stage = .Run r O
/-- The memory and the last digest stay, and no run starts. -/
def Near (b t : Bench) : Prop := t.shelf = b.shelf ∧ t.work.digest = b.work.digest ∧ (Running t.work → Running b.work)
theorem Near.refl (b : Bench) : Near b b := ⟨rfl, rfl, id⟩
theorem coins_ends {b t : Bench} (h : Near b t) : Ends (onHolder nextCoins) t fun _ => Near b :=
  fun _ _ u => by obtain ⟨_, -, ⟨⟩⟩ := map_ok u; exact h
theorem phase_ends {σ : Type} {I : σ → Prop} {r s} (h : I s) : Ends (phaseOf r) s fun _ => I := .last fun _ _ => h
theorem sends_ends {σ : Type} {I : σ → Prop} {r k s} (h : I s) : Ends (sends r k) s fun _ => I :=
  .inside (fun _ => h) fun _ _ => .inside (fun _ => h) fun _ _ => .pure h
/-- A batch enters under a new name. -/
def Enters (b t : Bench) : Prop := ∃ h : Held, t.shelf = b.shelf ++ [h] ∧ h.digest = t.work.digest ∧ b.shelf.batch ((bytes h.digest.val).take 8) = none
def Passes (b t : Bench) : Prop := Running b.work ∧ ¬ Running t.work ∧ ∃ i f, b.shelf.batch (bytes b.work.digest.val) = some i ∧ t.shelf = b.shelf.modify i f ∧
  ∀ h, (f h).digest = h.digest ∧ (f h).kits = h.kits ∧ (f h).coins = h.coins
/-- What a step does before it may end the batch. -/
def Went (b t : Bench) : Prop := Near b t ∨ Enters b t ∨ Passes b t
theorem ready_ends {r L reply} {b t : Bench} (h : Near b t) : Ends (ready r L reply) t fun _ u => Went b u ∨ ∃ v, Went b v ∧ u = v.ended := by
  have a (_ : Abort) : Went b t ∨ ∃ v, Went b v ∧ t = v.ended := .inl (.inl h)
  refine .inside a fun x _ => .inside a fun g _ => .get (.test a fun c => .inside a fun _ _ => .becomes ?_)
  generalize hv : Bench.mk _ _ _ = v
  have e : Enters b v := ⟨_, by rw [← hv, ← h.1], by rw [← hv], h.1 ▸ c⟩
  have k {u} (q : Near v u ∨ ∃ w r O, Near v w ∧ u = { w with work.stage := .Run r O }) : Went b u ∨ ∃ v, Went b v ∧ u = v.ended := by
    obtain ⟨z, e1, e2, e3⟩ := e
    rcases q with q | ⟨w, _, _, q, rfl⟩ <;> exact .inl (.inr (.inl ⟨z, q.1.trans e1, e2.trans q.2.1.symm, e3⟩))
  refine .ite (fun _ => .modify (.pure (.inr ⟨v, .inr (.inl e), rfl⟩))) fun _ => .inside (fun _ => k (.inl (.refl v))) fun ⟨O, G⟩ _ =>
    .keep (coins_ends (.refl v)) (fun _ _ q => k (.inl q)) fun _ u q => ?_
  have a (_ : Abort) := k (.inl q)
  exact .inside a fun _ _ => .inside a fun _ _ => .inside a fun _ _ => .keep (I := (· = u)) (sends_ends rfl) (fun e _ z => z ▸ a e)
    fun _ _ z => .modify (.pure (k (.inr ⟨_, _, _, z ▸ q, rfl⟩)))
theorem rooted_ends {r L} {b t : Bench} (h : Near b t) : Ends (rooted r L) t fun _ => Near b := by
  refine .get (.inside (fun _ => h) fun _ _ => .keep (coins_ends h) (fun _ _ => id) fun _ u q => .keep (.each (fun _ w z => ?_) _ q) (fun _ _ => id)
    fun _ _ z => .modify (.pure z))
  exact .ite (fun _ => .inside (fun _ => z) fun _ _ => .pure z) fun _ => .pure z
theorem covers_ends {b c t : Bench} {r l} (h : Near b t) : Ends (covers c r l) t fun _ => Near b :=
  .keep (phase_ends h) (fun _ _ => id) fun _ _ q => .inside (fun _ => q) fun _ _ =>
    .ite (fun _ => .inside (fun _ => q) fun _ _ => .last fun _ _ => q) fun _ => .pure q
theorem inBatch_ends {r L reply} {b : Bench} : Ends (inBatch aes r L reply) b fun _ u => Went b u ∨ ∃ v, Went b v ∧ u = v.ended := by
  have k {u} (q : Near b u) : Went b u ∨ ∃ v, Went b v ∧ u = v.ended := .inl (.inl q)
  unfold inBatch
  refine .keep (phase_ends (.refl b)) (fun _ _ => k) fun _ _ q => .ite (fun _ => ready_ends q) fun _ => .get ?_
  extract_lets κ fin
  have hf (y u) (q : Near b u) : Ends (fin y) u fun _ u => Went b u ∨ ∃ v, Went b v ∧ u = v.ended := by
    have z {w} (q : Near b w) : Near b { w with work.stage := .Batch y.2 L } := ⟨q.1, q.2.1, fun ⟨_, _, e⟩ => nomatch e⟩
    exact .keep (phase_ends q) (fun _ _ => k) fun _ _ q => .get (.inside (fun _ => k q) fun _ _ => .ite
      (fun _ => .keep (rooted_ends q) (fun _ _ => k) fun _ _ q => .modify (.pure (k (z q)))) fun _ => .value (.modify (.pure (k (z q)))))
  clear_value fin
  refine .inside (fun _ => k q) fun x _ => .keep (phase_ends q) (fun _ _ => k) fun _ u q => .ite (fun _ => .value (hf _ _ q)) fun _ =>
    .inside (fun _ => k q) fun _ _ => ?_
  extract_lets mid
  have hm (y u) (q : Near b u) : Ends (mid y) u fun _ u => Went b u ∨ ∃ v, Went b v ∧ u = v.ended :=
    .get (.keep (.fold (fun _ _ _ => covers_ends) _ q) (fun _ _ => k) fun _ _ q => .keep (sends_ends q) (fun _ _ => k) hf)
  clear_value mid
  exact .ite (fun _ => .modify (hm _ _ q)) fun _ => hm _ _ q
theorem inRun_ends {r O reply} {b : Bench} (hb : Running b.work) : Ends (inRun r O reply) b fun _ => Went b := by
  have z {w : Bench} {r} (q : Near b w) : Went b { w with work.stage := .Run r O } := .inl ⟨q.1, q.2.1, fun _ => hb⟩
  have a (_ : Abort) : Went b b := .inl (.refl b)
  unfold inRun
  refine .get ?_
  extract_lets s κ
  refine .inside a fun _ _ => .inside a fun x _ => .inside a fun _ _ => .ite (fun _ => .becomes (.pure (z (.refl b)))) fun _ => .inside a fun _ _ => ?_
  extract_lets h rest
  have hr (y u) (q : Near b u) : Ends (rest y) u fun _ => Went b := by
    have a (_ : Abort) : Went b u := .inl q
    refine .inside a fun _ _ => .ite (fun _ => .inside a fun _ _ => .inside a fun _ _ => .modify (.get (.inside a fun i e => .becomes (.pure ?_))))
      fun _ => .keep (sends_ends q) (fun _ _ => .inl) fun _ _ q => .modify (.pure (z q))
    refine .inr (.inr ⟨hb, fun ⟨_, _, e⟩ => (nomatch e), i, _, ?_, congrArg (List.modify · i _) q.1, fun _ => ⟨rfl, rfl, rfl⟩⟩)
    rw [← q.1, ← q.2.1]
    exact orElse_ok (ok_inj e)
  clear_value rest
  exact .ite (fun _ => .inside a fun _ _ => .inside a fun _ _ => .becomes (hr _ _ (.refl b))) fun _ => hr _ _ (.refl b)
omit X in
theorem ended_ended (v : Bench) : ¬ Running v.ended.work := fun ⟨_, _, e⟩ => nomatch e
/-- A step goes and may end the batch, once or twice. -/
theorem stepped_ends {reply} (b : Bench) : Ends (stepped aes reply) b fun _ u => ∃ v, Went b v ∧ (u = v ∨ u = v.ended ∨ u = v.ended.ended) := by
  refine .get ?_
  dsimp only
  split
  · refine .catch' _ inBatch_ends (fun _ t q => ?_) fun _ t q => .modify (.throw ?_)
    · exact q.elim (⟨t, ·, .inl rfl⟩) fun ⟨v, a, c⟩ => ⟨v, a, .inr (.inl c)⟩
    · exact q.elim (⟨t, ·, .inr (.inl rfl)⟩) fun ⟨v, a, c⟩ => ⟨v, a, .inr (.inr (c ▸ rfl))⟩
  · exact .catch' _ (inRun_ends ⟨_, _, ‹_›⟩) (fun _ t q => ⟨t, q, .inl rfl⟩) fun _ t q => .modify (.throw ⟨t, q, .inr (.inl rfl)⟩)
  · exact .throw ⟨b, .inl (.refl b), .inl rfl⟩
omit X in
theorem takes_ends {v} (b : Bench) : Ends (takes v) b fun _ u => u = b ∨ u = (b.taking v).ended :=
  .get (.test (fun _ => .inl rfl) fun _ => .test (fun _ => .inl rfl) fun _ => .set (.inr rfl))

end Refine.FrazilRobust.Proof.Fits
