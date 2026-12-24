import RobustTables.Witness.Controls.Frame
import MoulinTables.Proof.Wire.Ends.Outcomes

/-! # Controls: under the true rules no audited attempt is held or committed -/
noncomputable section
namespace RobustTables.Witness.Controls
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinTables.Wire.Witness.Controls (oracles fixed_booked)
open MoulinTables.Wire.Ends (Goes goes half fair_half beside)
variable {p : Profile} {X : Firm p} {α : Type}

/-- Some party has a mark on the attempt, or it was committed. -/
def Touched (B : Book p) (a : Name) : Prop := (∃ j, B.mark j (.attempt a) ≠ none) ∨ a ∈ B.committed
def Keyed (key : Key) (B : Book p) : Prop := ∀ k ∈ B.key, k = key.pub
/-- The book `B'` follows `B`, and only attempts that meet `U` are newly touched. -/
def Follows (key : Key) (U : Name → Prop) (B B' : Book p) : Prop := Keyed key B' ∧ ∀ a, Touched B' a → Touched B a ∨ U a
/-- The call names the attempt for use. -/
def Uses : Call p → Name → Prop | .hold _ y, a => y = .attempt a | .commit b _, a => b = a | _, _ => False
/-- What each run keeps. -/
structure Unmixed (key : Key) (F : X.Front) (B : Book p) : Prop where
  keyed : Keyed key B
  passed : ∀ j b, F.stage j b = .passed → F.chosen b ≠ none
  touched : ∀ a, Touched B a → ∃ K, F.chosen (X.batch (.attempt a)) = some K ∧ a ∉ K

variable {C C' : Finset p.Party} {Q : ℕ} {G : Fix X} {key : Key} {F : X.Front} {W : X.Held} {V : Vault p} {B B' : Book p} {U : Name → Prop}
theorem Follows.refl (h : Keyed key B) : Follows key U B B := ⟨h, fun _ => .inl⟩
theorem follows_marks (h : Keyed key B) (k : B'.key = B.key) (c : B'.committed = B.committed) {j : p.Party} {f : Item → Option Mark}
    (m : B'.mark = update B.mark j f) (hf : ∀ a, B.mark j (.attempt a) = none → f (.attempt a) = none ∨ U a) : Follows key U B B' := by
  refine ⟨by rwa [Keyed, k], fun a t => ?_⟩
  rcases t with ⟨i, t⟩ | t
  · rw [m] at t
    by_cases e : i = j
    · subst e
      rw [update_self] at t
      by_cases z : B.mark i (.attempt a) = none
      exacts [.inr ((hf a z).resolve_left t), .inl (.inl ⟨i, z⟩)]
    · rw [update_of_ne e] at t; exact .inl (.inl ⟨i, t⟩)
  · exact .inl (.inr (c ▸ t))
theorem follows_leave (h : Keyed key B) (j n keep) : Follows key U B (B.leave j n keep) :=
  follows_marks h rfl rfl rfl fun a z => .inl (by simp [Book.In, z])
theorem follows_goes {ans S} {x : Call p} {a V'} (h : Keyed key B) (e : Goes G.H key ans C S Q B V x a B' V') : Follows key (Uses x) B B' := by
  cases e with
  | key => exact ⟨fun k hk => by dsimp only at hk; split_ifs at hk <;> simp_all, fun _ => .inl⟩
  | commit => exact ⟨h, fun a t => t.elim (fun t => .inl (.inl t)) fun t => t.elim (fun e => .inr e.symm) fun t => .inl (.inr t)⟩
  | @hold j y => exact follows_marks h rfl rfl rfl fun a z => by by_cases e : y = .attempt a; exacts [.inr e, .inl (by rw [update_of_ne (Ne.symm e), z])]
  | take m => exact follows_marks h rfl rfl rfl fun a z => .inl (by rw [update_of_ne (by rintro ⟨⟩; simp [m] at z), z])
  | list l | complete l => exact follows_marks h rfl rfl rfl fun a z => .inl (by rw [if_neg (by simp), if_neg fun i => by simp [l.items _ i] at z, z])
  | step | masks => exact follows_marks h rfl rfl rfl fun a z => .inl (by simp [z])
  | shut | reclaim | close | spendIn => exact follows_leave h ..
  | spend m => exact follows_marks h rfl rfl rfl fun a z => .inl (by rw [update_of_ne (by rintro rfl; exact m z), z])
  | restart => exact follows_marks h rfl rfl rfl fun a z => .inl (by simp [z])
  | _ => exact ⟨h, fun _ => .inl⟩
theorem follows_booked {S} {x : Call p} {D : Desk X.R} (h : Keyed key D.book) {y} (hy : y ∈ (fixed (oracles G.table G.H) (booked C Q key S x (D, V))).support) :
    Follows key (Uses x) D.book y.1.2 := by
  have e : kept (p := p) G key = beside G.H (half key) := by funext z V; cases z <;> rfl
  rw [fixed_booked, ← kept, e] at hy
  exact follows_goes h (goes (fair_half key) h x V hy)
theorem follows_show {j n i k} {D : Desk X.R} (h : Keyed key D.book) {y}
    (hy : y ∈ (fixed (oracles G.table G.H) (Wire.move C C' Q key (.show j n i k) (D, V))).support) : Follows key U D.book y.2.1.book := by
  simp only [Wire.move] at hy
  cases e : D.kitAt j n i <;> simp only [e, Option.elim, fixed_bind, PMF.mem_support_bind_iff] at hy
  · rw [(PMF.mem_support_pure_iff _ _).1 hy]; exact .refl h
  · obtain ⟨_, -, hy⟩ := hy
    split_ifs at hy
    · rw [fixed_map, PMF.mem_support_map_iff] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact (follows_booked h hz).imp_right fun f a t => (f a t).imp_right False.elim
    · rw [(PMF.mem_support_pure_iff _ _).1 hy]; exact .refl h
theorem follows_showing {β : Type} {j n i k} {f : Open p → X.Held → X.Rear (β × X.Held)} (h : Keyed key W.desk.book)
    (hf : ∀ o W, ∀ z ∈ (fixed G.rear (f o W)).support, z.2.desk = W.desk) {y}
    (hy : y ∈ (fixed G.rear (onShowing C C' Q key j n i k W V f)).support) : Follows key U W.desk.book y.2.1.desk.book := by
  cases e : W.seen j n <;> simp only [onShowing, e, Option.elim] at hy
  · rw [(PMF.mem_support_pure_iff _ _).1 hy]; exact .refl h
  split_ifs at hy
  · simp only [fixed_bind, PMF.mem_support_bind_iff] at hy
    obtain ⟨_, -, hy⟩ := hy
    split_ifs at hy
    · simp only [fixed_bind, rear_lift, fixed_map, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hy
      obtain ⟨z, hz, u, hu, rfl⟩ := hy
      rw [hf _ _ u hu]; exact follows_show h hz
    · rw [(PMF.mem_support_pure_iff _ _).1 hy]; exact .refl h
  · rw [(PMF.mem_support_pure_iff _ _).1 hy]; exact .refl h
theorem follows_step {x : X.Step} (h : Keyed key W.desk.book) {y} (hy : y ∈ (fixed G.rear (step C C' Q key x (W, V))).support) :
    Follows key (fun a => ∃ j n, x = .call (.hold j (.attempt a)) n) W.desk.book y.2.1.desk.book := by
  have ret {β : Type} {b : β} {W' : X.Held} {V' : Vault p} {U y} (e : W'.desk = W.desk) (hy : y ∈ (fixed G.rear (pure (b, W', V'))).support) :
      Follows key U W.desk.book y.2.1.desk.book := by rw [(PMF.mem_support_pure_iff _ _).1 hy, e]; exact .refl h
  have map {β γ : Type} {c : X.Rear γ} {f : γ → β × X.Held × Vault p} {U y} (e : ∀ z, (f z).2.1.desk = W.desk) (hy : y ∈ (fixed G.rear (f <$> c)).support) :
      Follows key U W.desk.book y.2.1.desk.book := by
    rw [fixed_map, PMF.mem_support_map_iff] at hy
    obtain ⟨z, -, rfl⟩ := hy; rw [e]; exact .refl h
  cases x with
  | hash | ask | masks | probe | judge => exact map (fun _ => rfl) hy
  | pads | pair => simp only [step] at hy; split_ifs at hy; exacts [map (fun _ => rfl) hy, ret rfl hy]
  | dismiss => rw [(PMF.mem_support_pure_iff _ _).1 hy]; exact .refl h
  | sign j n l =>
    rw [(PMF.mem_support_pure_iff _ _).1 hy]
    cases W.answered j n <;> simp only [Option.elim]
    · exact .refl h
    · split_ifs <;> exact .refl h
  | «show» =>
    simp only [step, fixed_map, rear_lift, PMF.mem_support_map_iff] at hy
    obtain ⟨z, hz, rfl⟩ := hy; exact follows_show h hz
  | places =>
    simp only [step] at hy
    refine follows_showing h (fun _ _ z hz => ?_) hy
    rw [fixed_pure, PMF.mem_support_pure_iff] at hz; rw [hz]
  | lanes =>
    simp only [step] at hy
    refine follows_showing h (fun _ _ z hz => ?_) hy
    simp only [fixed_bind, PMF.mem_support_bind_iff, fixed_pure, PMF.mem_support_pure_iff] at hz
    obtain ⟨_, -, hz⟩ := hz; rw [hz]
  | dispute j n =>
    cases e : W.seen j n <;> simp only [step, e, Option.elim] at hy
    · exact ret rfl hy
    split_ifs at hy
    · simp only [fixed_bind, PMF.mem_support_bind_iff] at hy
      obtain ⟨_, -, hy⟩ := hy
      split_ifs at hy
      · simp only [fixed_bind, PMF.mem_support_bind_iff] at hy
        obtain ⟨_, -, _, -, _, -, hy⟩ := hy
        rw [(PMF.mem_support_pure_iff _ _).1 hy]; exact follows_leave h ..
      · exact ret rfl hy
    · exact ret rfl hy
  | call x named =>
    simp only [step] at hy
    split_ifs at hy with c
    · simp only [fixed_bind, rear_lift, PMF.mem_support_bind_iff] at hy
      obtain ⟨z, hz, hy⟩ := hy
      have b : (W.toCore.note named z.1.2 x z.1.1).1.desk.book = z.1.2 := by
        generalize z.1.1 = a; cases x <;> first | rfl | (cases a <;> rfl)
      have f : Follows key (fun a => ∃ j n, Step.call x named = .call (.hold j (.attempt a)) n) W.desk.book z.1.2 :=
        (follows_booked h hz).imp_right fun f a t => (f a t).imp_right fun u => by
          cases x <;> first | exact u.elim | exact c.1.elim | exact ⟨_, _, by rw [show _ = Item.attempt a from u]⟩
      split at hy
      · simp only [fixed_bind, PMF.mem_support_bind_iff] at hy
        obtain ⟨_, -, hy⟩ := hy
        rw [(PMF.mem_support_pure_iff _ _).1 hy]; exact (congrArg (Follows key _ _) b).mpr f
      · rw [(PMF.mem_support_pure_iff _ _).1 hy]; exact (congrArg (Follows key _ _) b).mpr f
    · exact ret rfl hy

theorem Unmixed.front (h : Unmixed key F B) {F' : X.Front} (c : F'.chosen = F.chosen) (s : ∀ j b, F'.stage j b = .passed → F.stage j b = .passed) : Unmixed key F' B :=
  ⟨h.1, fun j b e => c ▸ h.2 j b (s j b e), c ▸ h.3⟩
theorem Unmixed.book (h : Unmixed key F B) (f : Follows key U B B') (u : ∀ a, U a → ∃ j, F.MayHold j (.attempt a)) : Unmixed key F B' :=
  ⟨f.1, h.2, fun a t => (f.2 a t).elim (h.3 a) fun t => by
    obtain ⟨j, s, n⟩ := u a t
    obtain ⟨K, e⟩ := Option.ne_none_iff_exists'.1 (h.2 j _ s)
    exact ⟨K, e, fun i => n ⟨s, K, e, i⟩⟩⟩
theorem stage_move {j b s i c} (hs : s ≠ Stage.passed) (e : (F.move j b s).stage i c = .passed) : F.stage i c = .passed := by
  simp only [Front.move] at e
  by_cases a : i = j
  · subst a; by_cases a : c = b
    · subst a; simp [hs] at e
    · simpa [a] using e
  · simpa [a] using e
theorem Unmixed.note (h : Unmixed key F B) (made : Set Item) (x : X.Move) : Unmixed key (F.note made x) B := by
  unfold Front.note
  split
  · split_ifs; exacts [h.front rfl fun _ _ => id, h]
  · split_ifs; exacts [h, h.front rfl fun _ _ => id]
  · split_ifs; exacts [h.front rfl fun _ _ => stage_move (by simp), h]
  · rename_i j b K
    split_ifs with c
    · refine ⟨h.1, fun i d e => ?_, fun a t => ?_⟩
      · by_cases a : d = b
        · simp [a]
        · refine (update_of_ne a _ _).trans_ne (h.2 i d ?_)
          by_cases u : i = j
          · subst u; simpa [Front.move, a] using e
          · simpa [Front.move, u] using e
      · obtain ⟨K', e, n⟩ := h.3 a t
        refine ⟨K', ?_, n⟩
        by_cases u : X.batch (.attempt a) = b
        · rw [c.2.2 K' (u ▸ e), u]; exact update_self ..
        · exact (update_of_ne u _ _).trans e
    · exact h
  · exact h.front rfl fun _ _ => stage_move (by simp)
  · rename_i j _
    refine h.front rfl fun i b e => ?_
    by_cases u : i = j
    · subst u; simp only [update_self] at e; split_ifs at e
    · simpa [u] using e
  · exact h
theorem apart_move (x : X.Move) (h : Unmixed key F W.desk.book) {y} (hy : y ∈ (fixed G.all (Firm.move C C' Q key x (F, W, V))).support) :
    Unmixed key y.2.1 y.2.2.1.desk.book := by
  have ret {β : Type} {b : β} {F' : X.Front} {V' : Vault p} {y} (e : Unmixed key F' W.desk.book) (hy : y ∈ (fixed G.all (pure (b, F', W, V'))).support) :
      Unmixed key y.2.1 y.2.2.1.desk.book := by rw [(PMF.mem_support_pure_iff _ _).1 hy]; exact e
  have map {β γ : Type} {c : X.Whole γ} {f : γ → β × X.State} {y} (e : ∀ z, Unmixed key (f z).2.1 (f z).2.2.1.desk.book)
      (hy : y ∈ (fixed G.all (f <$> c)).support) : Unmixed key y.2.1 y.2.2.1.desk.book := by
    rw [fixed_map, PMF.mem_support_map_iff] at hy
    obtain ⟨z, -, rfl⟩ := hy; exact e z
  cases x with
  | ask | keys | judge => exact map (fun _ => h) hy
  | shown => exact ret h hy
  | name | spoil | ready | pass | dismiss => exact ret (h.note ..) hy
  | audit | sums | single => simp only [Firm.move] at hy; split_ifs at hy; exacts [map (fun _ => ⟨h.1, h.2, h.3⟩) hy, ret h hy]
  | lock =>
    simp only [Firm.move] at hy
    split_ifs at hy
    · simp only [fixed_bind, PMF.mem_support_bind_iff] at hy
      obtain ⟨_, -, _, -, hy⟩ := hy
      rw [(PMF.mem_support_pure_iff _ _).1 hy]; exact h.front rfl fun _ _ => stage_move (by simp)
    · exact ret h hy
  | hold j y =>
    simp only [Firm.move] at hy
    split_ifs at hy with c
    · simp only [fixed_map, all_lift, PMF.mem_support_map_iff] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact h.book (follows_step h.1 hz) fun a ⟨_, _, e⟩ => by cases e; exact ⟨_, c⟩
    · exact ret h hy
  | commit j a =>
    by_cases c : F.MayHold j (.attempt a) ∧ W.desk.Waits j a
    · simp only [Firm.move, if_pos c, fixed_bind, all_lift, rear_lift, PMF.mem_support_bind_iff] at hy
      obtain ⟨z, hz, hy⟩ := hy
      rw [(PMF.mem_support_pure_iff _ _).1 hy]
      by_cases d : a ∈ z.1.2.committed
      · rw [if_pos d]; exact h.book (follows_booked h.1 hz) fun b e => ⟨j, (show a = b from e) ▸ c.1⟩
      · rw [if_neg d]; exact h
    · simp only [Firm.move, if_neg c] at hy; exact ret h hy
  | late x =>
    have rest (ne : ∀ j y n, x ≠ .call (.hold j y) n) {y : x.Reply × X.State} (hy : y ∈ (fixed G.all ((fun r => (r.1, F.note ∅ (.late x), r.2)) <$>
        lift (step C C' Q key x (W, V)))).support) : Unmixed key y.2.1 y.2.2.1.desk.book := by
      simp only [fixed_map, all_lift, PMF.mem_support_map_iff] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact (h.book (follows_step h.1 hz) fun a ⟨_, _, e⟩ => (ne _ _ _ e).elim).note ..
    cases x with
    | call x n => cases x <;> first | exact rest (by simp) hy | exact ret h hy
    | _ => exact rest (by simp) hy

/-- **Under the true rules no audited attempt is used.** For each profile, pair of sets, cap, key and adversary, under fixed oracles, at each end of a run of the
game no party has a mark on an attempt in the set `K` of its batch, and this attempt was not committed. (A1), (A2) and single keys answer only on such attempts. -/
theorem audited_unused (A : X.Player α) : ∀ y ∈ (fixed G.all (played C C' Q key A)).support, ∀ a K, y.2.1.chosen (X.batch (.attempt a)) = some K → a ∈ K →
    (∀ j, y.2.2.1.desk.book.mark j (.attempt a) = none) ∧ a ∉ y.2.2.1.desk.book.committed := fun y hy a K e i => by
  have h : Unmixed key y.2.1 y.2.2.1.desk.book := fixed_keeps G.all _ (fun s : X.State => Unmixed key s.1 s.2.1.desk.book) (fun x s hs z hz => by
    cases x with
    | inl x => rw [fixed_map, PMF.mem_support_map_iff] at hz; obtain ⟨_, -, rfl⟩ := hz; exact hs
    | inr x => exact apart_move x hs hz) A _ ⟨by simp [Keyed], by simp, by simp [Touched]⟩ y hy
  have n : ¬ Touched y.2.2.1.desk.book a := fun t => by
    obtain ⟨K', e', n⟩ := h.3 a t
    exact n (Option.some.inj (e.symm.trans e') ▸ i)
  exact ⟨fun j => by_contra fun c => n (.inl ⟨j, c⟩), fun c => n (.inr c)⟩

end RobustTables.Witness.Controls
