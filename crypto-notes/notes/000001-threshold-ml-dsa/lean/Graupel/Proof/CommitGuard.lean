import Graupel.Proof.CommitVia
open Common.Hop
noncomputable section
namespace Graupel.Proof.Commit
open Classical Function Graupel.Proof.Games Common
open Common (Game)
open Common.Hop (Caller)
open scoped ENNReal
variable {Q Z α β σ : Type} {R : Q → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {S : Setup}

theorem leaves_mono {P P' : β → Prop} {p : Prog Z V β} (h : Leaves P p) (h' : ∀ a, P a → P' a) : Leaves P' p := by
  have := leaves_then (f := id) h h'
  rwa [id_map] at this
theorem after_on {P : β → Prop} {p : Prog Z V β} (hp : Leaves P p) (T : Tab V) {F F'} (h : ∀ b T, P b → F b T ≤ F' b T) :
    after ν p T F ≤ after ν p T F' := avg_le_avg fun r m => h _ _ (leaves_of_path hp r m)
theorem wins_split {h : (x : Q) → σ → Prog Z V (R x × σ)} {f f₁ f₂ : α → σ → Bool} (e : ∀ a s, f a s → f₁ a s ∨ f₂ a s)
    (p : Prog Q R α) : ∀ s T, wins ν h f p s T ≤ wins ν h f₁ p s T + wins ν h f₂ p s T := by
  induction p with
  | ret a =>
    intro s T
    have := e a s
    simp only [wins_ret]
    revert this; cases f a s <;> cases f₁ a s <;> cases f₂ a s <;> simp [indB]
  | draw q k ih => exact fun s T => by simp only [wins_draw]; exact (avg_mono _ fun b => ih b s T).trans (mean_add ..).le
  | ask x k ih => exact fun s T => by simp only [wins_ask]; exact (after_mono (h x s) T fun r T => ih r.1 r.2 T).trans (mean_add ..).le
theorem place_inl {s : State S} {st n y} (e : s.place st n = .inl y) : ∃ h, (h, n) ∈ s.shown ∧ s.stage h = .opened st y := by
  unfold State.place at e
  split at e
  · cases e
  · next p f =>
    have a := List.find?_some f
    simp only [decide_eq_true_eq] at a
    split at e
    · next st' y' g =>
      split_ifs at e with c
      cases e; exact ⟨p.1, a.1 ▸ List.mem_of_find?_eq_some f, c ▸ g⟩
    · cases e
def Stage.mark : Stage S → Option Dig | .new => none | .sealed _ c => some c | .opened _ y => some y.1
def Apart (s : State S) : Prop := (∀ h c, (s.stage h).mark = some c → c ∈ s.drawn) ∧
  ∀ h h' c, (s.stage h).mark = some c → (s.stage h').mark = some c → h = h'
theorem Apart.sealAt {s : State S} (a : Apart s) (h st) {c} (n : c ∉ s.drawn) : Apart (s.sealAt h st c) := by
  have e (h' c') (m : ((s.sealAt h st c).stage h').mark = some c') : (h' = h ∧ c' = c) ∨ (s.stage h').mark = some c' := by
    by_cases u : h' = h
    · subst u; exact .inl ⟨rfl, by simpa [State.sealAt, Stage.mark, eq_comm] using m⟩
    · exact .inr (by simpa [State.sealAt, u] using m)
  refine ⟨fun h' c' m => (e h' c' m).elim (fun u => u.2 ▸ List.mem_cons_self) fun u => List.mem_cons_of_mem _ (a.1 _ _ u),
    fun h₁ h₂ c' m₁ m₂ => ?_⟩
  rcases e _ _ m₁ with u | u <;> rcases e _ _ m₂ with w | w
  exacts [u.1.trans w.1.symm, absurd (u.2 ▸ a.1 _ _ w) n, absurd (w.2 ▸ a.1 _ _ u) n, a.2 _ _ _ u w]
theorem Apart.openAt {s : State S} (a : Apart s) {h st c} (e : s.stage h = .sealed st c) (x n) : Apart (s.openAt h st (c, x) n) := by
  have : ∀ h', ((s.openAt h st (c, x) n).stage h').mark = (s.stage h').mark := fun h' => by
    by_cases u : h' = h
    · subst u; simp [State.openAt, Stage.mark, e]
    · simp [State.openAt, u]
  simp only [Apart, this]; exact a
theorem guard_le (B : Caller (Call.Reply S)) :
    (late S).chance B ≤ (guarded S).chance B + ((strayed S).chance B + (clashed S).chance B) := by
  simp only [late, guarded, strayed, clashed, boxed, chance_wins]
  rw [← ENNReal.toReal_add (wins_ne_top _ _ _) (wins_ne_top _ _ _),
    ← ENNReal.toReal_add (wins_ne_top _ _ _) (ENNReal.add_ne_top.2 ⟨wins_ne_top _ _ _, wins_ne_top _ _ _⟩)]
  refine ENNReal.toReal_mono (by simp [wins_ne_top]) ((wins_split (f₁ := fun b s => b && !(s.1.stray || s.1.clash))
    (f₂ := fun _ s => s.1.stray || s.1.clash) (fun b s => by cases b <;> cases (s.1.stray || s.1.clash) <;> simp) _ _ _).trans
    (add_le_add ?_ (wins_split (fun _ s => by simp) _ _ _)))
  refine wins_le (fun s T t T' => s = t ∧ T = T' ∧ Apart s.1) (fun s => s.1.stray ∨ s.1.clash)
    (fun x s d => leaves_mono (late_keeps _ _ _ _ x s) fun _ k => d.imp k.stray k.clash)
    (fun a s d => by rcases d with d | d <;> simp [d]) (by rintro a s T _ _ ⟨rfl, -⟩; simp; tauto) ?_ _ _ _ _ _
    ⟨rfl, rfl, by simp [Apart, State.start, Stage.mark]⟩
  rintro x ⟨s, f⟩ T _ _ F F' ⟨rfl, rfl, a⟩ le dead fill
  rcases x with (z | c) | ⟨h, st, v⟩ | h | ⟨st, c, n⟩
  · simp only [midHost, lateHost, after_map]; exact after_mono _ _ fun _ _ => le _ _ _ _ _ ⟨rfl, rfl, a⟩
  · simp only [midHost, lateHost, after_map]; exact after_mono _ _ fun _ _ => le _ _ _ _ _ ⟨rfl, rfl, a⟩
  · simp only [midHost, lateHost]
    by_cases ok : s.stage h = .new ∧ S.kind st = h.1
    · simp only [lot_new ok.1 ok.2, after_map, after_bind, after_sample, after_pure]
      refine avg_mono _ fun c => avg_mono _ fun b => ?_
      by_cases n : c ∈ s.drawn
      · exact (dead _ _ (.inr (by simp [State.sealAt, n]))).trans_le zero_le
      · exact le _ _ _ _ _ ⟨rfl, rfl, a.sealAt h st n⟩
    · rw [lot_no ok]; exact pure_le (le _ _ _ _ _ ⟨rfl, rfl, a⟩)
  · simp only [midHost, lateHost, after_bind, after_map]
    refine after_mono _ _ fun x T => ?_
    by_cases e : ∃ st c, s.stage h = .sealed st c
    · obtain ⟨st, c, e⟩ := e
      simp only [opens_sealed e, after_map]
      exact after_mono _ _ fun n T => le _ _ _ _ _ ⟨rfl, rfl, a.openAt e x n⟩
    · rw [opens_no fun st c u => e ⟨st, c, u⟩]; exact pure_le (le _ _ _ _ _ ⟨rfl, rfl, a⟩)
  · simp only [midHost, lateHost, State.test, after_map, Bool.false_eq_true, false_and, if_false, true_and]
    split_ifs with b
    · have one (y : Value S) (T) (u : y.1 = c → (s.place st n).isRight) := show F (passes c y, { s with
          named := (st, c) :: s.named, stray := s.stray || decide (s.Bars st c n ∧ (s.place st n).isRight ∧ y.1 = c) }, f) T ≤
          F' (none, { s with named := (st, c) :: s.named }, f) T by
        by_cases e : y.1 = c
        · exact (dead _ _ (.inl (by simp [b, u e, e]))).trans_le zero_le
        · simpa [passes, e] using le none ({ s with named := (st, c) :: s.named }, f) T _ T ⟨rfl, rfl, a⟩
      rw [after_pure, State.read]
      cases e : s.place st n with
      | inl y =>
        refine (after_pure ..).trans_le (e ▸ one y T fun u => ?_)
        obtain ⟨h, -, o⟩ := place_inl e
        rcases b with ⟨h', w⟩ | ⟨-, w⟩
        · have := a.2 h h' c (by simp [o, Stage.mark, u]) (by simp [w, Stage.mark])
          rw [this, w] at o; cases o
        · exact w
      | inr k =>
        rw [Sum.elim_inr, after_call]
        cases t : T (.inr k) with
        | some y => exact e ▸ one y T fun _ => by simp [e]
        | none => exact (avg_mono _ fun y => e ▸ one y _ fun _ => by simp [e]).trans (fill _ T (.inr k) t).ge
    · rw [after_map]; exact after_mono _ _ fun _ _ => le _ _ _ _ _ ⟨rfl, rfl, a⟩
end Graupel.Proof.Commit
