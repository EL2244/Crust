import Ogive.Proof.Pairs.BareBase
/-! # A cell that is read once is a draw -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common Common.Hop
open scoped ENNReal
section
variable {Z α : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {S : Z → Prop}
/-- Code that reads no cell of S runs alike on tables that agree off S. -/
theorem lockstep {p : Prog Z V α} (tame : Tame (¬ S ·) p) {T T' : Tab V} (off : ∀ z, ¬ S z → T z = T' z) :
    Under₂ (lazyT ν p T) (lazyT ν p T') fun r r' => r.1 = r'.1 ∧ (∀ z, ¬ S z → r.2 z = r'.2 z) ∧ ∀ z, S z → r.2 z = T z := by
  induction p generalizing T T' with
  | ret a => exact .pure ⟨rfl, off, fun _ _ => rfl⟩
  | draw q k ih => exact .same q fun b => ih b (tame b) off
  | ask z k ih =>
    cases e : T z with
    | some v => rw [lazyT_ask_some k e, lazyT_ask_some k ((off z tame.1).symm.trans e)]; exact ih v (tame.2 v) off
    | none =>
      rw [lazyT_ask_none k e, lazyT_ask_none k ((off z tame.1).symm.trans e)]
      refine .same _ fun v => (ih v (tame.2 v) fun y n => ?_).mono fun r r' c => ⟨c.1, c.2.1, fun y m => (c.2.2 y m).trans ?_⟩
      · by_cases c : y = z
        · subst c; rw [update_self, update_self]
        · rw [update_of_ne c, update_of_ne c, off y n]
      · exact update_of_ne (fun c : y = z => tame.1 (c ▸ m)) _ _
variable {𝒯 : Terms} {ok : Z → Prop}
theorem tame_values {r : (h : 𝒯.H) → Prog Z V (𝒯.V h)} {l : List 𝒯.H} (e : ∀ h ∈ l, Tame ok (r h)) : Tame ok (Terms.values r l) := by
  induction l with
  | nil => trivial
  | cons h l ih => exact (e h (List.mem_cons_self ..)).bind fun _ => (ih fun x m => e x (List.mem_cons_of_mem _ m)).map _
theorem tame_worth {pub : (z : 𝒯.Z) → Prog Z V (𝒯.W z)} {mine : (h : 𝒯.H) → Option (Prog Z V (𝒯.V h))} (P : 𝒯.H → Prop)
    (needs : ∀ h, ∀ d ∈ 𝒯.needs h, P d) (hp : ∀ z, Tame ok (pub z)) (hm : ∀ h, P h → ∀ p ∈ mine h, Tame ok p) (n : ℕ) (h : 𝒯.H) (c : P h) :
    Tame ok (Terms.worth pub mine n h) := by
  induction n generalizing h with
  | zero => trivial
  | succ n ih =>
    unfold Terms.worth
    cases e : mine h with
    | some p => exact hm h c p e
    | none => exact (tame_values fun d m => ih d (needs h d m)).bind fun _ => (hp _).map _
end
variable {slots : Bool} {Γ : Setting} {A : Mat} {s : Pair}
/-- The cells of handles that are read once. -/
def Single (c : Cell slots Γ) : Prop := ∃ h, c = .own h ∧ h.single
theorem needs_not_single (h : Hd slots Γ) : ∀ d ∈ h.needs, ¬ d.single := by
  rcases h with _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _ | ⟨_, _ | _, _⟩⟩ | ⟨_, _, _, _ | _, _⟩ | _ | ⟨_, _, _, _ | _, _⟩ <;>
    simp [Hd.needs, Hd.pieces, Hd.starts, Hd.keys, Hd.prior, Hd.single]
theorem tame_cell {c : Cell slots Γ} (n : ∀ h, c = .own h → ¬ h.single) : Tame (¬ Single ·) (cell c) := tame_call fun ⟨h, e, m⟩ => n h e m
theorem tame_nonceOf (pid : Hash) (S : Seats slots Γ) (j : ℕ) : Tame (¬ Single ·) (nonceOf pid S j) :=
  (tame_cell fun _ e => by cases e).bind fun b => by split_ifs; exacts [trivial, (tame_cell fun _ e => by cases e).map _]
theorem tame_valueOf {h : Hd slots Γ} (c : ¬ h.single) : Tame (¬ Single ·) (valueOf A s h) := by
  refine tame_worth (𝒯 := terms slots Γ A s) (¬ Hd.single ·) needs_not_single (fun _ => tame_cell fun _ e => (by cases e)) (fun h c p m => ?_) _ h c
  have own (m : p ∈ if h.own then some (cell (.own h)) else none) : Tame (¬ Single ·) p := by
    split_ifs at m <;> cases m
    exact tame_cell fun _ e => by cases e; exact c
  cases h with
  | com pid S q a K =>
    cases m
    exact (tame_cell fun _ e => by cases e).bind fun _ => (tame_cell fun _ e => by cases e).bind fun _ =>
      (tame_each fun t => by split_ifs; exacts [tame_nonceOf .., trivial]).bind fun _ => trivial
  | _ => exact own m
theorem tame_cellHost (fresh : Bool) {ℓ : Trace slots Γ} {x : Op slots Γ} (f : Fine ℓ x) (n : ∀ h, x ≠ .once h) (T) :
    Tame (¬ Single ·) (cellHost A s fresh x T) := by
  have vals {l : List (Hd slots Γ)} (e : ∀ h ∈ l, ¬ h.single) : Tame (¬ Single ·) (Terms.values (𝒯 := terms slots Γ A s) (valueOf A s) l) :=
    tame_values (𝒯 := terms slots Γ A s) fun h m => tame_valueOf (e h m)
  cases x with
  | pub z => refine Tame.map _ ?_; cases T z; exacts [tame_cell fun _ e => (by cases e), trivial]
  | get h =>
    refine Tame.map _ (tame_valueOf fun c => ?_)
    rcases h with _ | _ | _ | _ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _, _⟩ <;>
      first | exact c | exact f
  | once h => exact (n h rfl).elim
  | look b =>
    refine Tame.map _ ?_
    cases b with
    | sent => exact (tame_cell fun _ e => by cases e).map _
    | fails => exact tame_cell fun _ e => (by cases e)
    | value => exact (tame_nonceOf ..).map _
    | flag => exact (tame_nonceOf ..).bind fun _ => (tame_cell fun _ e => by cases e; exact id).bind fun _ => trivial
    | resp => exact (tame_nonceOf ..).map _
    | salted => exact (vals (by simp [Look.reads, Hd.single])).map _
    | string => exact (vals (by simp [Look.reads, Hd.single])).map _
  | test t => exact (vals (by cases t <;> simp [Test.uses, Hd.pieces, Hd.single])).map _
  | unlock l =>
    refine (vals fun h m => ?_).map _
    obtain ⟨y, my, m⟩ := List.mem_flatMap.1 m
    rcases List.mem_cons.1 m with rfl | m
    · have := (f.2 h my).1
      cases h <;> first | exact id | exact this.elim
    · exact needs_not_single y h m
  | _ => trivial
theorem valueOf_single {h : Hd slots Γ} (c : h.single) : valueOf A s h = cell (.own h) := by
  rcases h with _ | _ | _ | _ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | ⟨_, _, _, _ | _, _⟩ <;>
    first | exact c.elim | rfl
theorem once_step {ℓ : Trace slots Γ} {x : Op slots Γ} (f : Fine ℓ x) (W : Tab (terms slots Γ A s).W) {T T' : Tab (Cell.Ans (slots := slots) (Γ := Γ))}
    (off : ∀ z, ¬ Single z → T z = T' z) (new : ∀ h, h.single → .once h ∉ ℓ → T (.own h) = none) :
    Under₂ (lazyT (Cell.law A) (cellHost A s false x W) T) (lazyT (Cell.law A) (cellHost A s true x W) T') fun r r' =>
      r.1 = r'.1 ∧ (∀ z, ¬ Single z → r.2 z = r'.2 z) ∧ ∀ h, h.single → .once h ∉ x :: ℓ → r.2 (.own h) = none := by
  by_cases n : ∃ h, x = .once h
  · obtain ⟨h, rfl⟩ := n
    have e : lazyT (Cell.law A) (cellHost A s false (.once h) W) T = h.law.bind fun v => .pure ((v, W), update T (.own h) (some v)) := by
      simp only [cellHost, Bool.false_eq_true, if_false, valueOf_single f.1]
      exact lazyT_ask_none (ν := Cell.law A) (z := .own h) _ (new h f.1 f.2)
    have e' : lazyT (Cell.law A) (cellHost A s true (.once h) W) T' = h.law.bind fun v => .pure ((v, W), T') := rfl
    rw [e, e']
    refine .same h.law fun v => .pure ⟨rfl, fun z c => ?_, fun y c m => ?_⟩
    · exact (update_of_ne (fun k : z = .own h => c ⟨h, k, f.1⟩) _ _).trans (off z c)
    · refine (update_of_ne (fun k => m ?_) _ _).trans (new y c fun k => m (List.mem_cons_of_mem _ k))
      cases k; exact List.mem_cons_self ..
  · have e : cellHost A s true x W = cellHost A s false x W := by cases x <;> first | exact (n ⟨_, rfl⟩).elim | rfl
    rw [e]
    refine (lockstep (tame_cellHost false f (fun h k => n ⟨h, k⟩) _) off).mono fun r r' c => ⟨c.1, c.2.1, fun y k m => ?_⟩
    exact (c.2.2 _ ⟨y, rfl, k⟩).trans (new y k fun k => m (List.mem_cons_of_mem _ k))
theorem once_le : Once := by
  intro slots Γ A s B
  rw [cells, cells, Hop.box, Hop.box, chance_logged, chance_logged]
  refine chance_le_until (ok := fun _ => True) (fun u => ¬ Sound u.1)
    (fun u T t T' => u = t ∧ (∀ z, ¬ Single z → T z = T' z) ∧ ∀ h, h.single → .once h ∉ u.1 → T (.own h) = none)
    (fun x u l => leaves_map _ fun _ k => l k.2) (fun b u T l => ?_) (fun b u T t T' r => ?_) (fun x u T t T' _ r => ?_) (tame_true B)
    ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  · rw [lazy_pure, PMF.pure_apply, if_neg]
    simp [l]
  · rw [lazy_pure, lazy_pure, r.1]
  · obtain ⟨rfl, off, new⟩ := r
    by_cases f : Fine u.1 x
    · rw [lazyT_map, lazyT_map]
      exact .inr (.map ((once_step f u.2 off new).mono fun r r' c => ⟨by rw [c.1], by rw [c.1], c.2⟩))
    · exact .inl (leaves_map _ fun _ k => f k.1)
end Ogive.Pairs.Sym
