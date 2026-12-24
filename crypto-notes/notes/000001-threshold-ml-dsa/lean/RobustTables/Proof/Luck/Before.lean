import RobustTables.Proof.Luck.BeforeMoves

/-! # A batch up to the claims of (A1), and the facts after a batch -/
noncomputable section
namespace RobustTables.Luck
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
namespace Early
variable {p : Profile} {X : Firm p} {σ : Type} {st : (x : Bytes ⊕ X.Order) → σ → Two (fun _ => Out) Order.Reply x → σ → Prop} {s t : σ}
theorem orders_bind {β : Type} {x : X.Order} {f : x.Reply → X.Work β} {r} (h : Path st (orders x >>= f).run s r t) :
    ∃ a u, st (.inr x) s a u ∧ Path st (f a).run u r t :=
  let ⟨a, u, h1, h2⟩ := path_run_lift_bind.1 h; ⟨a, u, path_call.1 h1, h2⟩
theorem ok_bind {α β : Type} {x : X.Work α} {f : α → X.Work β} {b} (h : Path st (x >>= f).run s (.ok b) t) :
    ∃ a u, Path st x.run s (.ok a) u ∧ Path st (f a).run u (.ok b) t :=
  (path_run_bind.1 h).elim (fun ⟨_, _, e⟩ => by cases e) id
theorem draw_bind {α β : Type} {l : PMF α} {f : α → X.Work β} {r} (h : Path st (does (sample l) >>= f).run s r t) : ∃ a, Path st (f a).run s r t :=
  let ⟨a, _, h1, h2⟩ := path_run_lift_bind.1 h; ⟨a, (path_sample.1 h1).2 ▸ h2⟩
theorem path_raise {e : Event p} {r} (h : Path st (raise (X := X) e).run s r t) : t = s ∧ (r = .ok () → ¬ e.all.Nonempty) := by
  simp only [raise, path_run_ite, path_run_throw, path_run_pure] at h
  rcases h with ⟨-, rfl, rfl⟩ | ⟨c, -, rfl⟩
  exacts [⟨rfl, fun c => by cases c⟩, ⟨rfl, fun _ => c⟩]
theorem path_settle {b K r} (h : Path st (settle (X := X) b K).run s r t) : ∃ a, st (.inr (.settle b K)) s a t := by
  obtain ⟨a, u, h1, h2⟩ := orders_bind (x := .settle b K) h
  cases a with
  | none => obtain ⟨-, rfl⟩ := h2; exact ⟨_, h1⟩
  | some y => obtain ⟨-, rfl⟩ := h2; exact ⟨_, h1⟩
theorem path_round {S} {x : X.Round} {r} (h : Path st (Firm.round S x).run s r t) :
    ∃ a, st (.inr (.round S x)) s a t ∧ ∀ v, r = .ok v → ∀ j ∈ S, a j = some (v j) := by
  obtain ⟨a, u, h1, h⟩ := orders_bind (x := .round S x) h
  obtain ⟨e, h2, rfl⟩ | ⟨_, _, h2, rfl, rfl⟩ := path_run_bind.1 h
  · obtain ⟨rfl, -⟩ := path_raise h2; exact ⟨a, h1, fun _ c => by cases c⟩
  · obtain ⟨rfl, c⟩ := path_raise h2
    refine ⟨a, h1, fun v e j hj => ?_⟩
    obtain rfl := Except.ok.inj e
    cases e' : a j with
    | none => exact absurd ⟨j, by simp [Event.all, hj, e']⟩ (c rfl)
    | some w => simp only [e', Option.getD_some]
/-- The round of the roots records the answers. -/
theorem lock_roots {C : Finset p.Party} {Z : X.Cheats} {τ : Type} {mv : (x : Bytes ⊕ X.Move) → τ → Two (fun _ => Out) Firm.Move.Reply x → τ → Prop}
    {S b N u a N' u'} (h : Path mv (network C Z (.inr (.round S (.lock b))) N) u (a, N') u') : (N'.roots b).1 = a := by
  simp only [network, path_bind, path_pure, Prod.mk.injEq] at h
  obtain ⟨_, _, -, _, _, -, ⟨rfl, rfl⟩, -⟩ := h
  simp only [update_self]
end Early
open Early

theorem before_of (hk : Sound.Keeps) (hf : Frames) (hr : FramesRun) (ha : Apart) : Before := by
  intro p X C C' Q ε key Z g H ν fine B b σ kept nb r hr' x ex
  have hf := hf p X C C' Q ε key Z g H ν fine
  have whole := hr p X C C' Q ε key Z g H ν fine _ _ _ σ ((ha p X ε fine.ok).2 b ∅).2.1 kept.toFit r hr'
  refine ⟨?_, by rw [whole.2.chosen b (by simp)]; exact kept.unchosen b nb⟩
  rw [mem_path, ex] at hr'
  obtain ⟨slot, σ₁, h1, k1⟩ := orders_bind (x := .make b) hr'
  obtain ⟨_, σ₂, h2, k2⟩ := ok_bind k1
  obtain ⟨roots, σ₃, h3, k3⟩ := ok_bind k2
  obtain ⟨_, σ₄, h4, e', e⟩ := orders_bind (x := .notice _ _) k3
  obtain rfl := Except.ok.inj e'
  obtain ⟨_, h2⟩ := path_settle h2
  obtain ⟨a, h3, sent⟩ := path_round h3
  have f1 := hf _ _ kept.toFit _ h1
  have f2 := hf _ _ f1.1 _ h2
  have f3 := hf _ _ f2.1 _ h3
  have f4 := hf _ _ f3.1 _ h4
  have m := make_path hk fine (fine.ok.items b).1 (order_path h1) kept.sane kept.keyed fun y hy =>
    kept.unnamed y (by rwa [((fine.ok.items b).2 y).1 hy])
  rw [e]
  refine locked_beside ⟨f3.1, fun a' ha' => ?_, fun j hj => ?_⟩ f4.1 f4.2.1 (by simp [Touches])
  · obtain ⟨n, e1, e2⟩ := (m.2 a').2 (((fine.ok.items b).2 _).2 ((batch_of_mem fine.ok).1 ha'))
    exact ⟨n, f3.2.1.later.names _ _ (f2.2.1.later.names _ _ e1), e2⟩
  · rw [lock_roots (order_path h3)]; exact sent _ rfl j hj

theorem between_of (hf : Frames) (hr : FramesRun) (ha : Apart) : Between := by
  intro p X C C' Q ε key Z g H ν fine b K slot roots σ lk ch r hr'
  have hf := hf p X C C' Q ε key Z g H ν fine
  have whole := hr p X C C' Q ε key Z g H ν fine _ _ _ σ ((ha p X ε fine.ok).2 b K).2.2.1 lk.toFit r hr'
  refine ⟨locked_beside lk whole.1 whole.2 (by simp), whole.2.later, whole.2.grown, funext fun b' => whole.2.roots b' (by simp), ?_⟩
  rw [mem_path] at hr'
  have still {τ : Except (Event p) Unit × St Z} (h : Path (fun x s a t => (a, t) ∈ (onOrder C C' Q key Z (ahead H ν g) x s).support) (settle b (some K)).run σ τ.1 τ.2) :
      Fit C key τ.2 ∧ τ.2.2.1.1.chosen b = none := by
    obtain ⟨_, h⟩ := path_settle h
    have f := hf _ _ lk.toFit _ h
    exact ⟨f.1, by rw [f.2.1.chosen b (by simp [Touches])]; exact ch⟩
  rcases path_run_bind.1 hr' with ⟨e, h, -⟩ | ⟨u, σ₁, h1, h2⟩
  · rw [(still (τ := (_, _)) h).2]; simp
  · have s1 := still (τ := (_, _)) h1
    obtain ⟨_, h2, -⟩ := path_round h2
    rcases (hf _ _ s1.1 _ h2).2.2.1 _ b K rfl with e | e
    · rw [show r.2.2.1.1.chosen b = none from e.trans s1.2]; simp
    · rw [show r.2.2.1.1.chosen b = some K from e]; simp

theorem batchKeeps_of (hs : Split) (hb : Before) (hw : Between) (hc : Closing) (hr : FramesRun) (ha : Apart) : BatchKeeps := by
  intro p X C C' Q ε key Z g H ν fine B b size σ kept adm r hr'
  have hr := hr p X C C' Q ε key Z g H ν fine
  have ha := (ha p X ε fine.ok).2 b
  have whole := hr _ _ _ σ ((ha ∅).1 key.1.2 size) kept.toFit r hr'
  obtain ⟨nb, -, -, cap⟩ := adm
  have given (x) (ex : r.1 = .ok x) : x.length ≤ (X.attempts b).length ∧
      ∀ y ∈ x, y.attempt ∈ X.attempts b ∧ r.2.2.1.1.names (some (.attempt y.attempt)) ≠ none := by
    rw [hs, mem_path, ex] at hr'
    obtain ⟨w, σ₁, h1, k1⟩ := ok_bind hr'
    obtain ⟨K, k1⟩ := draw_bind k1
    obtain ⟨o, σ₂, h2, k2⟩ := ok_bind k1
    obtain ⟨s, k2⟩ := draw_bind k2
    obtain ⟨_, σ₃, h3, h4⟩ := ok_bind k2
    have l1 := hb p X C C' Q ε key Z g H ν fine B b σ kept nb (.ok w, σ₁) (mem_path.2 h1) w rfl
    have l2 := (hw p X C C' Q ε key Z g H ν fine b K w.1 w.2 σ₁ l1.1 l1.2 (.ok o, σ₂) (mem_path.2 h2)).1
    have f3 := hr _ _ _ σ₂ ((ha K).2.2.2.1 w.1 o s) l2.toFit (.ok _, σ₃) (mem_path.2 h3)
    have l3 := locked_beside l2 f3.1 f3.2 id
    have f4 := hr _ _ _ σ₃ ((ha K).2.2.2.2 key.1.2 w.2 o) l3.toFit (.ok x, r.2) (mem_path.2 h4)
    have l4 := locked_beside l3 f4.1 f4.2 (by simp)
    have c := (hc p X C C' Q ε key Z g H ν fine b K w.1 w.2 o σ₃ l3 (.ok x, r.2) (mem_path.2 h4) x rfl).1
    refine ⟨by rw [← List.length_map (f := (·.attempt)), c]; exact List.length_filter_le _ _, fun y hy => ?_⟩
    have m : y.attempt ∈ X.attempts b := List.mem_of_mem_filter (c ▸ List.mem_map_of_mem hy)
    obtain ⟨n, e, -⟩ := l4.named _ m
    exact ⟨m, fun c => by cases c.symm.trans e⟩
  refine ⟨?_, fun x ex y hy => ((given x ex).2 y hy).1⟩
  have bg : begun (B.afterBatch X b r.1) = insert b (begun B) := by
    ext b'; cases r.1 <;> simp [begun, Books.afterBatch]
  have out {b'} (h : b' ∉ begun (B.afterBatch X b r.1)) : b' ≠ b ∧ b' ∉ begun B := by rw [bg, Set.mem_insert_iff, not_or] at h; exact h
  have old (y) (hy : y ∈ B.given) : X.batch (.attempt y.attempt) ∈ begun (B.afterBatch X b r.1) ∧ r.2.2.1.1.names (some (.attempt y.attempt)) ≠ none := by
    obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 (kept.given y hy).2
    exact ⟨bg ▸ Set.mem_insert_of_mem _ (kept.given y hy).1, by simp [whole.2.later.names _ _ e]⟩
  refine ⟨whole.1, fun y h => ?_, fun b' h => ?_, fun b' h => ?_, fun z mz h e => ?_, ?_, ?_⟩
  · rw [whole.2.names y (out h).1]; exact kept.unnamed y (out h).2
  · rw [whole.2.chosen b' (out h).1]; exact kept.unchosen b' (out h).2
  · rw [whole.2.roots b' (out h).1]; exact kept.unlocked b' (out h).2
  · exact (whole.2.known z mz (out h).1 e).elim (fun e => whole.2.heard z (kept.known z mz (out h).2 e)) id
  · cases ex : r.1 with
    | error e => rw [ex] at old; exact fun y hy => old y (by simpa [Books.given, Books.afterBatch] using hy)
    | ok x =>
      intro y hy
      rcases List.mem_append.1 (show y ∈ x ++ B.given from hy) with hy | hy
      · have m := (given x ex).2 y hy
        exact ⟨by rw [← ex, bg, (batch_of_mem fine.ok).1 m.1]; exact Set.mem_insert _ _, m.2⟩
      · exact ex ▸ old y hy
  · have k := kept.count
    cases ex : r.1 with
    | error e => exact ⟨(show B.given.length ≤ B.tries + _ by omega), cap⟩
    | ok x =>
      have := (given x ex).1
      exact ⟨(show (x ++ B.given).length ≤ B.tries + _ by rw [List.length_append]; omega), cap⟩

end RobustTables.Luck
