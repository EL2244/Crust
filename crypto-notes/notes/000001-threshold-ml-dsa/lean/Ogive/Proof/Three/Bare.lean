import Ogive.Proof.Three.BareName
import Ogive.Proof.Three.Base
/-! # A mask is read once, and a number E at one closing -/
noncomputable section
namespace Ogive.Three.Proof
namespace BareStep
open Classical Finset Function Common Common.Hop Three.Front
open scoped ENNReal
variable {Γ : Setting} {α : Type} {A : Mat} {g : Table Γ} {w : Written Γ}

theorem leaves_eval {Z : Type} {V : Z → Type} {P : α → Prop} (g : (z : Z) → V z) {p : Prog Z V α} (h : Leaves P p) : P (Hop.eval g p) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact ih _ (h _)
  | ask z k ih => exact ih _ (h _)
theorem next_host (v : Way) (x : Op Γ) (s : All Γ) : Leaves (fun y => y.2.2.2.2.1.Fine →
    Allowed s.2.2.1 s.2.2.2.1 v.level x ∧ Next v s.1 s.2.1 s.2.2.1 s.2.2.2.1 x y.1 y.2.2.2.1 y.2.2.2.2.1) (host v x s) :=
  lv_map _ (lv_mono (lv_serve (lv_answer v s.1 s.2.1 x _ _) _ _) fun _ h f => (h f).2)
/-- A call that fails a check loses. -/
theorem refused {v : Way} (m : v.mode ≠ .plain) {sp x} {s : All Γ} {T : Drawn Γ} (f : s.2.2.2.1.Fine) (al : ¬ Allowed s.2.2.1 s.2.2.2.1 v.level x)
    {F : x.Reply × All Γ × Drawn Γ → ℝ≥0∞} (lost : ∀ r s, Lost v s.1 → F (r, s) = 0) : avg (mixedHost v sp g x (s, T)) F = 0 := by
  rw [avg_mixedHost, answer_fine _ _ _ _ _ f, if_neg al, onT_pure, avg_pure]; exact lost _ _ ((lost_iff m _).2 fun f => f.2 trivial)
theorem at_of' {β : Books Γ} {i d₁ l P₀} (hl : β.lists (i, d₁) = some l) (h₀ : β.pools l.pid = some P₀) : ∃ P, β.at i d₁ = some (l, P) := by
  simp [Books.at, Books.seat, hl, h₀]
variable {v : Way} {β : Books Γ} {e : Extra Γ} {i : Γ.Party} {P : Pool Γ} {r x₀ t d₁} {l : Listed (Ask .three Γ)} {rq : Request Γ}
variable (A g w β i t d₁ l rq) in
/-- The numbers of the places of a Score. -/
def numbers : List ℕ :=
  let b := Hop.eval (seen .late A g w) (begin d₁ (β.stages (i, d₁)).getLast? rq)
  (Hop.eval (seenPub g w) (picks A t d₁ l b.1 b.2.2.1 rq.sizes.1)).map (·.1)
theorem once_score (hv : v.direct = false) (named : v.named) (s : Seated .three P.S) : OnceC A g w (score v A β e i P r x₀ t d₁ l rq)
    (readAt P l.pid d₁ rq.sizes.2 (numbers A g w β i t d₁ l rq) (Closing β i d₁ P rq)) fun y => y.2.2.Fine → y.1.1 = numbers A g w β i t d₁ l rq := by
  simp only [score, named, if_true]
  refine (OnceC.run' (only_begin fun _ => .inr id)).after fun b hb => (OnceC.run' (only_H (.inr id))).after fun pb _ =>
    (OnceC.open'' (only_picks (fun _ => .inr id) fun _ => .inr id)).after fun places hp => ?_
  subst hb hp
  refine (once_byName hv s (leaves_eval _ (lv_picks ..)).1 fun o T c => ⟨_, rfl, c⟩).before fun y _ => ?_
  cases y with
  | none => exact .pure' fun f => (f.1 trivial).elim
  | some y => exact (OnceC.run' (only_veils fun _ _ => mild_streams)).after fun _ _ => (OnceC.run' (only_veils fun _ _ => mild_streams)).after fun _ _ => .pure' fun _ => rfl
theorem newC_score : newC A g w (score named A β e i P r x₀ t d₁ l rq) = newC A g w (score bare A β e i P r x₀ t d₁ l rq) := by
  simp only [score, show named.named = true from rfl, show bare.named = true from rfl, if_true, newC_bind, newC_byName]
theorem numbers_ge (p : Pre β e (.score i d₁ rq)) : ∀ m ∈ numbers A g w β i t d₁ l rq, covered' β i d₁ ≤ m := by
  intro m hm
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hm
  refine le_trans ?_ ((leaves_eval _ (lv_picks ..)).2 z hz).1
  have b := leaves_eval (seen .late A g w) (lv_begin β i d₁ rq)
  obtain ⟨_, -, -, -, -, -, h⟩ := p
  cases rq with
  | first => simp [covered', h.1]
  | later => obtain ⟨y, hy, -⟩ := h; rw [(b y hy).2.2, covered', hy]; rfl
  | release => exact h.elim
theorem host_same (x : Op Γ) (h : ¬ isScore x) (s : All Γ) : host named x s = host bare x s := by
  cases x <;> first | rfl | exact (h trivial).elim
/-- Equal states, tidy books, and unread cells on both tables. -/
def Rel (_ : Table Γ) (s t : All Γ × Drawn Γ) : Prop :=
  s.1 = t.1 ∧ Tidy named s.1.2.2.1 s.1.2.2.2.1 ∧ Unread s.1.2.2.1 s.1.2.2.2.1 s.2 ∧ Unread s.1.2.2.1 s.1.2.2.2.1 t.2
theorem step_score (td : Tidies) {s : All Γ} {T T' : Drawn Γ} (rel : Rel g (s, T) (s, T')) (f : s.2.2.2.1.Fine) {F F'}
    (W : Worth (Lost named ·.1) (Won bare ·.1) (Rel g) F F') :
    avg (mixedHost named KitCell g (.score i d₁ rq) (s, T)) F ≤ avg (mixedHost bare KitCell g (.score i d₁ rq) (s, T')) F' := by
  obtain ⟨a, x₀, β, e, w⟩ := s
  obtain ⟨-, ty, u, u'⟩ := rel
  by_cases al : Allowed β e 2 (.score i d₁ rq)
  swap
  · rw [refused (v := named) (by decide) f al W.lost]; exact zero_le
  have p := al.1 (by decide)
  obtain ⟨l, hl, -, -, -, k, -⟩ := id p
  obtain ⟨P₀, h₀, -⟩ := ty.lists.lists i d₁ l hl
  obtain ⟨key, hk⟩ := Option.isSome_iff_exists.1 (ty.blocks.pools _ _ h₀).2.1
  obtain ⟨P, h⟩ := at_of' hl h₀
  have st := (seated ty h).choose_spec.2.2.2.2.2
  have eq (v : Way) (m : v.mode = .late) (lv : v.level = 2) : host v (.score i d₁ rq) (a, x₀, β, e, w) =
      (fun y => (y.1.1, a, x₀, y.1.2.1, y.1.2.2, y.2)) <$> under .late a.2 w (score v a.2 β e i P key.1 x₀ key.2 d₁ l rq) := by
    rw [host_eq, answer_fine _ _ _ _ _ f, lv, if_pos al, m]; simp only [step, show β.key = some key from hk, h]
  let S := readAt P l.pid d₁ rq.sizes.2 (numbers a.2 g w β i key.2 d₁ l rq) (Closing β i d₁ P rq)
  have once (v : Way) (m : v.mode = .late) (lv : v.level = 2) (hv : v.direct = false) (nm : v.named) :
      Once KitCell g (host v (.score i d₁ rq) (a, x₀, β, e, w)) S fun y => y.2.2.2.2.1.Fine → y.1.1 = numbers a.2 g w β i key.2 d₁ l rq := by
    rw [eq v m lv]; exact Once.map (Once.mono (once_score hv nm st) subset_rfl fun _ y => y.2)
  have fits {T : Drawn Γ} (u : Unread β e T) : Fits KitCell g KitCell g S T := fun z =>
    ⟨fun s => ⟨s, u.fresh ty h k (numbers_ge p) z⟩, fun s => by rw [if_neg s]⟩
  have same : anew (Cell.law true) KitCell g (host named (.score i d₁ rq) (a, x₀, β, e, w)) = anew (Cell.law true) KitCell g (host bare (.score i d₁ rq) (a, x₀, β, e, w)) := by
    rw [eq named rfl rfl, eq bare rfl rfl, anew_map, anew_map]; exact congrArg _ newC_score
  have left := ((once named rfl rfl rfl rfl).both (next_host named _ _)).both (tidy_host td (by decide) _ ty)
  rw [mixedHost, mixedHost, avg_map, avg_map]
  let Q (y : (Op.score i d₁ rq).Reply × All Γ) : Prop := ((y.2.2.2.2.1.Fine → y.1.1 = numbers a.2 g w β i key.2 d₁ l rq) ∧ (y.2.2.2.2.1.Fine →
    Allowed β e 2 (.score i d₁ rq) ∧ Next named a x₀ β e (.score i d₁ rq) y.1 y.2.2.2.1 y.2.2.2.2.1)) ∧ (y.2.2.2.2.1.Fine → Tidy named y.2.2.2.1 y.2.2.2.2.1)
  let G (y : (Op.score i d₁ rq).Reply × All Γ) : ℝ≥0∞ := ⨆ (T₁ : Drawn Γ) (_ : Q y ∧ ∀ z ∉ S, T₁ z = T z), F (y.1, y.2, T₁)
  refine ((lazy_once left (fits u) _ G).1 fun y T₁ q k => le_iSup₂_of_le (f := fun T₁ (_ : Q y ∧ ∀ z ∉ S, T₁ z = T z) => F (y.1, y.2, T₁)) T₁ ⟨q, k⟩ le_rfl).trans
    (same ▸ (lazy_once (once bare rfl rfl rfl rfl) (fits u') _ G).2 fun y T₂ _ k₂ => iSup₂_le fun T₁ ⟨q, k₁⟩ => ?_)
  by_cases fy : y.2.2.2.2.1.Fine
  · refine W.rel _ _ _ ⟨rfl, q.2 fy, u.after ty h rfl p (q.1.2 fy).2 fy ?_, u'.after ty h rfl p (q.1.2 fy).2 fy ?_⟩
    · rw [q.1.1 fy]; exact k₁
    · rw [q.1.1 fy]; exact k₂
  · rw [W.lost _ (y.2, T₁) ((lost_iff (by decide) _).2 fy)]; exact zero_le
end BareStep
open BareStep Common Common.Hop in
theorem bares (td : Tidies) : Bares := by
  intro Γ B
  refine hop_mixed (v := named) (v' := bare) (sp := KitCell) (fun _ _ => rfl) B Rel (fun g a x => ⟨rfl, (td Γ named).1, .start, .start⟩) (fun g o s t rel _ _ => ?_) fun g x s t F F' rel nl _ W => ?_
  · rw [mixedFinal_eq named KitCell g (fun _ => id), mixedFinal_eq bare KitCell g (fun _ => id), ← rel.1]; exact le_of_eq rfl
  obtain ⟨s, T⟩ := s; obtain ⟨t, T'⟩ := t
  obtain rfl : s = t := rel.1
  have f : s.2.2.2.1.Fine := not_not.1 fun n => nl ((lost_iff (by decide) _).2 n)
  by_cases h : isScore x
  · cases x <;> first | exact h.elim | exact step_score td rel f W
  have off : Within (¬ KitCell ·) (host named x s) := (spared_host rfl rfl rfl x s).mono fun _ k => k.1.resolve_left h
  rw [mixedHost, mixedHost, ← host_same x h, onL_off _ off, onL_off _ off, PMF.map_comp, PMF.map_comp, avg_map, avg_map]
  refine avg_le_avg fun y hy => ?_
  by_cases fy : y.2.2.2.2.1.Fine
  · obtain ⟨al, n⟩ := leaves_fixed g (next_host named x s) y hy fy
    have gr := next_grows n fy (al.1 (by decide))
    exact W.rel _ _ _ ⟨rfl, leaves_fixed g (tidy_host td (by decide) x rel.2.1) y hy fy, rel.2.2.1.grows gr, rel.2.2.2.grows gr⟩
  · exact (W.lost _ (y.2, T) ((lost_iff (by decide) _).2 fy)).trans_le zero_le
end Ogive.Three.Proof
