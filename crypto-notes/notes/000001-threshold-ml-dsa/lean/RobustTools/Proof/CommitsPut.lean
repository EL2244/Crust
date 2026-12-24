import RobustTools.Proof.CommitsRisk
import SeedEngine.Proof.Join
/-! Steps that show a value, steps that change a seat, and what a list that fits stands on. -/
noncomputable section
namespace RobustTools.Proof.Commit
open Finset Function Classical Common Committing
open scoped ENNReal
variable {H : Type} [Fintype H] {S : Committing H}

namespace Pub
variable {p : Pub S} {T T₀ : Tb S} {w : Draws S} {κ : S.Key} {j : H} {x x' : Chair S}

/-- A step that shows `φ` of the draws. -/
theorem Small.shows {Y : Type} (φ : Draws S → Y) (next : Y → Pub S) {X : Draws S → Prop} {X' : Y → Draws S → Prop}
    {g : Y → Draws S → ℝ≥0∞} {c : ℝ≥0∞} (hn : ∀ w₀ w, p.Knows w₀ → ((next (φ w₀)).Knows w ↔ p.Knows w ∧ φ w = φ w₀))
    (h : ∀ w₀, p.Knows w₀ → (next (φ w₀)).Small (X' (φ w₀)) (g (φ w₀)) c) (hX : ∀ w, p.Knows w → X w → X' (φ w) w) :
    p.Small X (fun w => g (φ w) w) c := by
  have := SeedEngine.Proof.Join.fibres_le (unif (Draws S)) p.Knows φ (fun y w => ind (X' y w) * g y w) (fun _ _ => 0) c fun y => by
    by_cases e : ∃ w₀, p.Knows w₀ ∧ φ w₀ = y
    · obtain ⟨w₀, k, rfl⟩ := e
      simpa only [Small, hn w₀ _ k, mul_zero, mean_const, zero_add, ← mul_assoc, ← ind_and] using h w₀ k
    · simp [fun w => ind_neg fun c : p.Knows w ∧ φ w = y => e ⟨w, c⟩]
  simp only [mul_zero, mean_const, zero_add, ← mul_assoc, ← ind_and] at this
  exact le_trans (mean_mono _ fun w _ => mul_le_mul_left (ind_mono fun a => ⟨a.1, hX w a.1 a.2⟩) _) this

theorem Small.of {p' : Pub S} {X : Draws S → Prop} {g : Draws S → ℝ≥0∞} {c : ℝ≥0∞} (h : p'.Small X g c) (e : ∀ w, p'.Knows w ↔ p.Knows w) :
    p.Small X g c := by simpa only [Small, e] using h

omit [Fintype H] in
theorem zero_tidy (t : p.Tidy T₀ T) (z : p.Zero T w) : p.Zero T₀ w := by
  have old {z g} (e : T z = some g) (s : g ∈ p.Seen T₀) : T₀ z = some g := by
    rcases a : T₀ z with _ | g'
    · exact absurd s (t.2.2 _ _ a e)
    · rw [← e, t.1 _ _ a]
  obtain ⟨κ, v, x, ρ, d, hx, r, hs, hρ, a, b, m, st, z⟩ := z
  have h₀ := old hρ (.inr (.inr ⟨κ, v, x, hx, .inr ⟨d, r⟩⟩))
  refine ⟨κ, v, x, ρ, d, hx, r, hs, h₀, a, b, m, fun l hl => (st l hl).imp_right ?_, z⟩
  rintro ⟨σ, g, e, o⟩
  exact ⟨σ, g, old e (.inr (.inl ⟨κ, hs, l, by simp [h₀], o⟩)), o⟩

omit [Fintype H] in
theorem state_put (x : Chair S) : (p.state w).put κ j (p.fill w κ j x) = (p.put κ j x).state w := by
  refine congrArg (State.mk · p.tight p.freed) (funext₂ fun κ' l => ?_)
  refine (Commit.put_seat (p.state w) κ κ' j l _).trans ?_
  rw [put_seat]
  split_ifs with e
  · cases e; rfl
  · rfl

variable (p κ j x x') in
/-- The seat keeps its frame and its commitment. -/
def Tweak : Prop := p.seat κ j = some x ∧ x'.frame = x.frame ∧ x'.h = x.h

namespace Tweak
variable (t : p.Tweak κ j x x')
include t
omit [Fintype H]
/-- Each seat after the step comes from a seat before it. -/
theorem back {κ' l y'} (h : (p.put κ j x').seat κ' l = some y') : ∃ y, p.seat κ' l = some y ∧ y'.frame = y.frame ∧ y'.h = y.h ∧
    (y' = y ∧ (κ', l) ≠ (κ, j) ∨ κ' = κ ∧ l = j ∧ y' = x' ∧ y = x) := by
  rw [put_seat] at h
  split_ifs at h with e
  · cases e; cases h; exact ⟨x, t.1, t.2.1, t.2.2, .inr ⟨rfl, rfl, rfl, rfl⟩⟩
  · exact ⟨y', h, rfl, rfl, .inl ⟨rfl, e⟩⟩
theorem map {β : Type} (κ' l) {f : Chair S → β} (h : f x' = f x) : ((p.put κ j x').seat κ' l).map f = (p.seat κ' l).map f := by
  rw [put_seat]
  split_ifs with e
  · cases e; simp [t.1, h]
  · rfl
theorem forth {κ' l y} (h : p.seat κ' l = some y) : ∃ y', (p.put κ j x').seat κ' l = some y' ∧ y'.frame = y.frame ∧ y'.h = y.h := by
  have := t.map κ' l (f := fun y => (y.frame, y.h)) (Prod.ext t.2.1 t.2.2)
  rw [h, Option.map_some, Option.map_eq_some_iff] at this
  obtain ⟨y', a, b⟩ := this
  exact ⟨y', a, (Prod.mk.inj b).1, (Prod.mk.inj b).2⟩
theorem taken (κ' l) : (p.put κ j x').seat κ' l ≠ none ↔ p.seat κ' l ≠ none := by
  simpa using not_congr (congrArg (· = none) (t.map κ' l (f := fun _ => ()) rfl)).to_iff
theorem full (κ' P) : (p.put κ j x').Full κ' P ↔ p.Full κ' P := forall₂_congr fun l _ => t.taken κ' l
theorem table : (p.put κ j x').table T w = p.table T w := funext fun z => by
  cases z with
  | root => rfl
  | commit κ' l m σ =>
    simp only [Pub.table, laid, t.map κ' l (f := (·.h)) t.2.2]
    refine if_congr ⟨fun ⟨y', a, b⟩ => ?_, fun ⟨y, a, b⟩ => ?_⟩ rfl rfl
    · obtain ⟨y, c, e, -⟩ := t.back a; exact ⟨y, c, e ▸ b⟩
    · obtain ⟨y', c, e, -⟩ := t.forth a; exact ⟨y', c, e ▸ b⟩
theorem clean (c : p.Clean T) : (p.put κ j x').Clean T := ⟨c.1, fun z κ' l y' h => by
  obtain ⟨y, a, -, e, -⟩ := t.back h; exact e ▸ c.2 z κ' l y a⟩
theorem stands {κ' l o v} (h : (p.put κ j x').Stands T w κ' l o v) : p.Stands T w κ' l o v := h.imp_left fun ⟨y', a, b, c⟩ => by
  obtain ⟨y, a, e, e', -⟩ := t.back a; exact ⟨y, a, e' ▸ b, e ▸ c⟩
theorem zeroAt {κ' v y ρ} (h : (p.put κ j x').ZeroAt T w κ' v y ρ) : p.ZeroAt T w κ' v y ρ := by
  obtain ⟨hs, a, b, c, m, st, z⟩ := h
  exact ⟨hs, a, b, c, m, fun l hl => t.stands (st l hl), z⟩
theorem hit (r : x'.root = none → x.root = none) (h : (p.put κ j x').Hit T w) : p.Hit T w := by
  obtain ⟨κ', l, m, a, s⟩ := h
  refine ⟨κ', l, m, a, fun y hy => ?_⟩
  obtain ⟨y', c, -⟩ := t.forth hy
  obtain ⟨y₀, d, -, -, ⟨rfl, -⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩ := t.back c <;> rw [hy] at d <;> cases d
  · exact s _ c
  · exact r (s _ c)
theorem zero (h : (p.put κ j x').Zero T w) : p.Zero T w ∨ ∃ ρ d, x'.root = some (ρ, d) ∧ p.ZeroAt T w κ j x' ρ := by
  obtain ⟨κ', v, y', ρ, d, a, r, z⟩ := h
  obtain ⟨y, b, -, -, ⟨rfl, -⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩ := t.back a
  · exact .inl ⟨κ', v, _, ρ, d, b, r, t.zeroAt z⟩
  · exact .inr ⟨ρ, d, r, t.zeroAt z⟩
theorem seen {g} (h : g ∈ (p.put κ j x').Seen T) : g ∈ p.Seen T ∨ ∃ d, x'.root = some (g, d) := by
  rcases h with h | h | ⟨κ', l, y', a, b⟩
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  obtain ⟨y, c, -, e, ⟨rfl, -⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩ := t.back a
  · exact .inl (.inr (.inr ⟨κ', l, _, c, b⟩))
  · exact b.elim (fun b => .inl (.inr (.inr ⟨_, _, _, c, .inl (e ▸ b)⟩))) .inr
theorem inv (i : p.Inv) (given : x'.given ≠ none → x'.gone ∧ p.freed x.frame.blind) (r : x'.root = none → x.root = none)
    (own : x'.root ≠ none → ∀ hs, ¬ x'.risky hs → x'.full ∧ p.Full κ x.frame.P ∧ (p.freed x.frame.blind ∨ (p.tight κ ∧
      ∀ l ∈ x.frame.P \ S.corrupt, l ≠ j → ∀ y, p.seat κ l = some y → y.root = none → hs l = some y.h))) : (p.put κ j x').Inv := by
  refine ⟨fun κ' l y' h => ?_, fun κ' z h => ?_, fun κ' l y' h f => ?_, fun κ' l y' h g => ?_, fun κ' h => ?_, fun κ' v y' h ρ hs n => ?_⟩
  · obtain ⟨y, a, e, -⟩ := t.back h
    rw [e]
    refine ⟨(i.frame _ _ _ a).1, (i.frame _ _ _ a).2.1, fun l' z' h' => ?_⟩
    obtain ⟨z, a', e', -⟩ := t.back h'
    exact e'.trans ((i.frame _ _ _ a).2.2 _ _ a')
  · obtain ⟨y, a, b⟩ := i.fin κ' z h
    obtain ⟨y', c, e, -⟩ := t.forth a
    exact ⟨y', c, by rw [e, t.full]; exact b⟩
  · obtain ⟨y, a, e, -⟩ := t.back h
    exact i.full _ _ _ a (by rwa [e, t.full] at f)
  · obtain ⟨y, a, e, -, ⟨rfl, -⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩ := t.back h
    · exact i.given _ _ _ a g
    · exact e ▸ given g
  · obtain ⟨l, y, a, b⟩ := i.sums κ' h
    obtain ⟨y', c, e, -⟩ := t.forth a
    exact ⟨l, y', c, by rw [e, t.full]; exact b⟩
  · obtain ⟨y, a, e, -, ⟨rfl, -⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩ := t.back h
    · refine (i.risky _ _ _ a ρ hs n).imp_right (And.imp (t.full ..).2 (Or.imp_right (And.imp_right fun f l hl z' hz' rz => ?_)))
      obtain ⟨z, b, -, e', ⟨rfl, -⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩ := t.back hz'
      · exact f l hl _ b rz
      · exact e' ▸ f l hl _ b (r rz)
    · rw [e]
      refine (own ρ hs n).imp_right (And.imp (t.full ..).2 (Or.imp_right (And.imp_right fun f l hl z' hz' rz => ?_)))
      obtain ⟨z, b, -, e', ⟨rfl, ne⟩ | ⟨-, rfl, rfl, rfl⟩⟩ := t.back hz'
      · exact f l hl (fun c => ne (c ▸ rfl)) _ b rz
      · exact absurd rz ρ
end Tweak

theorem Tweak.total (t : p.Tweak κ j x x') (κ') : (p.put κ j x').total w κ' = p.total w κ' :=
  sum_congr rfl fun l _ => congrArg (·.getD 0) (t.map κ' l (f := fun x => p.val w κ' l x.frame) (by rw [t.2.1]))

/-- What the draws must give after a seat has changed. -/
theorem Tweak.knows (t : p.Tweak κ j x x') {E : Prop}
    (h : ((∀ ρ d, x'.root = some (ρ, d) → (p.val w κ j x.frame, (w (κ, j)).2) = d) ∧ ∀ m, x'.given = some m → p.val w κ j x.frame = m) ↔
      ((∀ ρ d, x.root = some (ρ, d) → (p.val w κ j x.frame, (w (κ, j)).2) = d) ∧ ∀ m, x.given = some m → p.val w κ j x.frame = m) ∧ E) :
    (p.put κ j x').Knows w ↔ p.Knows w ∧ E := by
  have self : (p.put κ j x').seat κ j = some x' := by simp [put_seat]
  constructor
  · intro k
    have mine := h.1 (t.2.1 ▸ (k κ).1 j x' self)
    refine ⟨fun κ' => ⟨fun l y hy => ?_, fun m hm => (t.total κ').symm.trans ((k κ').2 m hm)⟩, mine.2⟩
    by_cases e : (κ', l) = (κ, j)
    · cases e; rw [t.1] at hy; cases hy; exact mine.1
    · exact (k κ').1 l y (by rw [put_seat, if_neg e, hy])
  · refine fun ⟨k, e⟩ κ' => ⟨fun l y' hy => ?_, fun m hm => (t.total κ').trans ((k κ').2 m hm)⟩
    obtain ⟨y, a, f, -, ⟨rfl, -⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩ := t.back hy
    · exact (k κ').1 l _ a
    · exact f ▸ h.2 ⟨(k _).1 _ _ a, e⟩

/-! ## A list that fits -/

omit [Fintype H] in
theorem mem_pub {z : S.Hash} {r : S.Dg × Tb S} (hr : r ∈ (p.pub z T).support) :
    p.look r.2 z = some r.1 ∧ ∀ z' g, p.look T z' = some g → p.look r.2 z' = some g := by
  unfold pub at hr
  rcases e : p.look T z with _ | g <;> rw [e] at hr
  · obtain ⟨g, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    rw [look, ← laid_update g e]
    exact ⟨update_self .., fun z' g' h => by rw [update_of_ne fun c => by rw [c, e] at h; cases h]; exact h⟩
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact ⟨e, fun _ _ => id⟩

theorem mem_leaves {E : H → S.Entry × S.Salt} (ls : List H) {r} (hr : r ∈ (lawWith p.pub (leaves κ E ls) T).support) :
    (∀ l ∈ ls, r.1 l ≠ none ∧ r.1 l = p.look r.2 (.commit κ l (E l).1 (E l).2)) ∧ ∀ z' g, p.look T z' = some g → p.look r.2 z' = some g := by
  induction ls generalizing T r with
  | nil => obtain rfl := mem_lawWith_pure.1 hr; simp
  | cons l ls ih =>
    obtain ⟨o, ho, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨o', ho', hr⟩ := mem_lawWith_seq.1 hr
    obtain rfl := mem_lawWith_pure.1 hr
    rw [lawWith_call] at ho
    obtain ⟨a, b⟩ := ih ho'
    refine ⟨fun l' hl => ?_, fun z g h => b _ _ ((mem_pub ho).2 _ _ h)⟩
    by_cases e : l' = l
    · subst e; simp [b _ _ (mem_pub ho).1]
    · simpa only [update_of_ne e] using a l' ((List.mem_cons.1 hl).resolve_left e)

theorem mem_fits {E : H → S.Entry × S.Salt} {a : S.Frame} {ρ : S.Dg} {r} (hr : r ∈ (lawWith p.pub (fits κ a ρ E) T).support) (ok : r.1) :
    ∃ hs, r.2 (.root κ hs) = some ρ ∧ (∀ l ∈ a.P, ∃ g, hs l = some g ∧ p.look r.2 (.commit κ l (E l).1 (E l).2) = some g) ∧
      ∀ c ∈ a.rings, ∑ l ∈ a.P, (E l).1 c = 0 := by
  obtain ⟨o, ho, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨o', ho', hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := mem_lawWith_pure.1 hr
  rw [lawWith_call] at ho'
  refine ⟨o.1, ok.1 ▸ (mem_pub ho').1, fun l hl => ?_, ok.2⟩
  obtain ⟨n, e⟩ := (mem_leaves _ ho).1 l (Finset.mem_toList.2 hl)
  obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 n
  exact ⟨g, hg, (mem_pub ho').2 _ _ (e ▸ hg)⟩

omit [Fintype H] in
theorem leaves_calls (E : H → S.Entry × S.Salt) (ls : List H) {β : Type} (k : (H → Option S.Dg) → S.Code β) {a b : ℕ}
    (ha : ∀ hs, (k hs).Calls isLeaf a) (hb : ∀ hs, (k hs).Calls isTop b) :
    (leaves κ E ls >>= k).Calls isLeaf (ls.length + a) ∧ (leaves κ E ls >>= k).Calls isTop b := by
  induction ls generalizing k with
  | nil => exact ⟨by rw [List.length_nil, zero_add]; exact ha _, hb _⟩
  | cons l ls ih =>
    simp only [leaves, bind_assoc, pure_bind]
    refine ⟨⟨by simp [isLeaf]; omega, fun h => ?_⟩, zero_le, fun h => (ih _ (fun _ => ha _) fun _ => hb _).2⟩
    have : (l :: ls).length + a - (isLeaf (Hash.commit κ l (E l).1 (E l).2)).toNat = ls.length + a := by simp [isLeaf]
    exact this ▸ (ih _ (fun _ => ha _) fun _ => hb _).1

theorem fits_calls (E : H → S.Entry × S.Salt) (a : S.Frame) (ρ : S.Dg) :
    (fits κ a ρ E).Calls isLeaf (Fintype.card H) ∧ (fits κ a ρ E).Calls isTop 1 := by
  have := leaves_calls (κ := κ) E a.P.toList (fun hs => do
    let ρ' : S.Dg ← call (Hash.root κ hs)
    pure (ρ' = ρ ∧ ∀ c ∈ a.rings, ∑ l ∈ a.P, (E l).1 c = 0)) (a := 0) (b := 1) (fun _ => ⟨le_rfl, fun _ => trivial⟩)
    fun _ => ⟨le_rfl, fun _ => trivial⟩
  exact ⟨this.1.mono (by simpa using card_le_univ a.P), this.2⟩
end Pub
end RobustTools.Proof.Commit
