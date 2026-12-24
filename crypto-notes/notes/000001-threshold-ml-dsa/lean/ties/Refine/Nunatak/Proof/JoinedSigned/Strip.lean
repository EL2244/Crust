import Refine.Nunatak.Proof.JoinedSigned.Forge
/-! # Until a reply is forged, the game is that of Statement.JoinedBound -/
noncomputable section
namespace Refine.Nunatak.Joined.Signed
open Classical Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Function
open _root_.Nunatak.Engine.Keygen (third)
open _root_.Nunatak.Engine.Keygen.Signed (Scheme shut_serve shut_via shut_pure)
open _root_.Nunatak.Engine.Keygen.Signed renaming shut → quiet
open _root_.Nunatak.Whole (corrupt)
open Refine.Nunatak.Keygen
open Refine.Nunatak.Keygen.Game (Twin value value_of_spec rustRoles party_val isRoles_rust)
open Refine.Nunatak.Keygen.Linked (Identity Keyed twin_refl twin_map)
open Refine.Nunatak.Wire (world)
open Refine.Nunatak.Code (Output)

section Near
variable {α β : Type}
theorem _root_.Refine.Nunatak.Joined.Near.odds_ge {R : α → β → Prop} {Bad p q} (h : Near R Bad p q) {E : α → Prop} {F : β → Prop}
    (i : ∀ a b, R a b → F b → E a) (j : ∀ b, Bad b → ¬ F b) : Code.odds (F <$> q) ≤ Code.odds (E <$> p) := by
  induction h with
  | @ret a b r =>
    rw [Code.odds_ret, Code.odds_ret]
    by_cases e : F b
    · rw [eq_true e, eq_true (i a b r e)]
    · rw [eq_false e]; simp
  | draw l _ ih => rw [Code.odds_draw, Code.odds_draw]; exact ENNReal.tsum_le_tsum fun x => mul_le_mul_right (ih x) _
  | @right γ l p k' _ ih =>
    rw [Code.odds_draw, ← one_mul (Code.odds (E <$> p)), ← l.tsum_coe, ← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun x => mul_le_mul_right (ih x) _
  | bad b => rw [Code.odds_of_never (Code.leaves_mono b j)]; exact zero_le
theorem near_same {γ : Type} {R : α → β → Prop} {Bad} {P : γ → Prop} {p : world.Prog γ} (l : Leaves P p) {f : γ → α} {g : γ → β}
    (h : ∀ a, P a → R (f a) (g a)) : Near R Bad (f <$> p) (g <$> p) := by
  induction p with
  | ret a => exact .ret (h a l)
  | draw m k ih => exact .draw m fun x => ih x (l x)
  | ask x => exact x.elim
/-- A run through s against h is a run against g, until g reaches a bad state. -/
theorem near_nest {Q Q' σ μ τ : Type} {S : Q → Type} {S' : Q' → Type} {I : τ → μ → σ → Prop} {Bad : σ → Prop}
    {g : (x : Q) → σ → world.Prog (S x × σ)} {s : (x : Q) → μ → Prog Q' S' (S x × μ)} {h : (x : Q') → τ → world.Prog (S' x × τ)}
    (step : ∀ x v N w, I v N w → Near (fun a b => a.1.1 = b.1 ∧ I a.2 a.1.2 b.2) (Bad ·.2) ((s x N).serve h v) (g x w))
    (stay : ∀ x w, Bad w → Leaves (Bad ·.2) (g x w)) (p : Prog Q S α) {v N w} (i : I v N w) :
    Near (fun a b => a.1.1 = b.1 ∧ I a.2 a.1.2 b.2) (Bad ·.2) ((p.serve s N).serve h v) (p.serve g w) := by
  induction p generalizing w N v with
  | ret a => exact .ret ⟨rfl, i⟩
  | draw l k ih => exact .draw l fun x => ih x i
  | ask m k ih =>
    show Near _ _ ((s m N >>= _).serve _ _) (g m w >>= _)
    rw [Common.serve_seq]
    refine (step m v N w i).bind (fun a b r => ?_) fun b x => Code.leaves_serve_inv stay _ x
    obtain ⟨⟨r₁, N'⟩, v'⟩ := a
    obtain ⟨e, i⟩ := r
    dsimp only at e i ⊢
    rw [← e]; exact ih r₁ i
end Near

variable {B : Keygen.Hashes} {Γ : Scheme} {C : Linked.Outside B} {T : Game.Tables B × Whole.Tables} {c : Party} {keys : Identity}
  {sk : Party → Γ.PK × Γ.SK}
/-- The memo of a run holds its replies of round 1 and the steps of its live parties. -/
def Noted (c : Party) (t : Keygen.Bound.Table B) (n : Memo) : Prop :=
  n.said = t.sent 1 ∧ ∀ i ≠ c, ∀ x, t.phase i = .live x → n.stage i = x.step.val
variable (C T c keys) in
def Level (v : Keygen.Bound.World B) (N : List Memo) (s : Signed.State B Γ) : Prop :=
  s.w = v ∧ s.forged = none ∧ Sound C T c keys v ∧ List.Forall₂ (Noted c) v.runs N
theorem forall_get {α β : Type} {R : α → β → Prop} {l l'} (h : List.Forall₂ R l l') (k : ℕ) :
    l[k]? = none ∧ l'[k]? = none ∨ ∃ a b, l[k]? = some a ∧ l'[k]? = some b ∧ R a b := by
  induction h generalizing k with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons r _ ih => cases k; exacts [.inr ⟨_, _, rfl, rfl, r⟩, ih _]
theorem forall_set {α β : Type} {R : α → β → Prop} {l l'} (h : List.Forall₂ R l l') (k : ℕ) {a b} (r : R a b) :
    List.Forall₂ R (l.set k a) (l'.set k b) := by
  induction h generalizing k with
  | nil => exact .nil
  | cons x y ih => cases k; exacts [.cons r y, .cons x (ih _)]
theorem source_eq {l : List (Keygen.Bound.Table B)} {N} (h : List.Forall₂ (Noted c) l N) (j y) :
    (N.findIdx? fun n => n.said j = some y) = l.findIdx? fun u => u.sent 1 j = some y := by
  induction h with
  | nil => rfl
  | cons r _ ih => rw [List.findIdx?_cons, List.findIdx?_cons, ih, r.1]
variable (sk) in
/-- Each caller signs under its own key. -/
abbrev signer (y : Party × Bytes) : world.Prog (Option Γ.Sig) := Γ.sign (sk y.1).2 y.2
variable (C T c keys sk) in
abbrev keyed (cl) (m : Run B Γ) (s : Signed.State B Γ) := (runs C T c (fun i => (sk i).1) keys cl m s).via (signer sk)
theorem forged_stays (cl) (m : Run B Γ) (s : Signed.State B Γ) (f : s.forged.isSome = true) :
    Leaves (·.2.forged.isSome = true) (keyed C T c keys sk cl m s) := by
  cases m <;> simp only [keyed, runs, f, true_or, if_true] <;> (repeat' split) <;> exact f
variable (g : Game.Coded) (G : Generates) (D : Keygen.Bound) (W : Words64) {F : Prf B} (P : Game.Points B T.1) (K : Game.Takes B)
  (E : Game.Expands B F) (ks : Keyed keys) (V : ∀ pk m σ, NoDraw (Γ.verify pk m σ))
include g G D W P K E ks V
theorem step_near (cl) (m : Run B Γ) (v N) (s : Signed.State B Γ) (I : Level C T c keys v N s) :
    Near (fun a b => a.1.1 = b.1 ∧ Level C T c keys a.2 a.1.2 b.2) (·.2.forged.isSome = true)
      ((layer c keys sk m N).serve (Bound.runs C T c keys cl) v) (keyed C T c keys sk cl m s) := by
  obtain ⟨rfl, no, sound, notes⟩ := id I
  have f : (s.forged.isSome = true) = False := by rw [no]; simp
  have next := fun m => sound.next g G D W P K E ks cl m
  cases m with
  | start ρ =>
    simp only [keyed, runs, layer, f, if_false, serve_seq, serve_call, serve_pure, via_map, bind_pure_comp, serve_map]
    erw [shut_via, quiet_self]
    refine near_same (leaves_both (next (.start ρ))
      (P' := fun r => List.Forall₂ (Noted c) r.2.runs (N ++ [⟨fun _ => 0, fun _ => none⟩])) fun fresh coins => ?_) ?_
    · refine List.rel_append notes (.cons ⟨rfl, fun i _ x e => ?_⟩ .nil)
      letI := C.X T.1 (fresh i) (coins i)
      obtain ⟨r, er, p⟩ := value_of_spec ((@G W _ _ (C.runs T.1 (fresh i) (coins i) P)).2.1.new ⟨BitVec.ofNat _ i⟩ (rustRoles ρ) Game.zeros 0#u64)
      dsimp only at e
      rw [Linked.opened_new _ ks.2, er] at e
      rcases r with _ | y
      · cases e
      obtain ⟨_, _, -, -, p⟩ := p
      cases e
      exact p.place.2.1.symm
    · exact fun a x => ⟨by trivial, rfl, no, x.1, x.2⟩
  | deliver k i z signed =>
    rcases forall_get notes k with ⟨a, b⟩ | ⟨t, n, a, b, M⟩ <;> simp only [keyed, runs, layer, a, b, f, false_or]
    · exact .ret ⟨rfl, I⟩
    simp only [taken_eq V, shut_pure, pure_bind, serve_seq, serve_call]
    rw [show ((took (sk (third i c)).1 signed).bind fun y => N.findIdx? fun n' => n'.said (third i c) = some y) =
      source s.w (third i c) (took (sk (third i c)).1 signed) from congrArg _ (funext fun y => source_eq notes _ y)]
    have idle (src) (h : (∀ x, t.phase i ≠ .live x) ∨ i = c ∨ 2 ^ 30 ≤ z.length) :
        Bound.runs C T c keys cl (.deliver k i z src) s.w = pure (none, s.w) := by
      simp only [Bound.runs, Keygen.Bound.host, a]
      split
      · rw [if_pos (h.resolve_left fun h => h _ ‹_›)]
      · rfl
    rcases l : t.phase i with x | y | _
    iterate 2
      swap
      · rw [idle _ (.inl (by rw [l]; nofun))]
        exact .ret ⟨rfl, I⟩
    dsimp only
    by_cases ok : i = c ∨ 2 ^ 30 ≤ z.length
    · rw [idle _ (.inr ok), if_pos ok]
      exact .ret ⟨rfl, I⟩
    rw [if_neg ok]
    have ne := (not_or.1 ok).1
    rcases deliver_cases (pk := fun i => (sk i).1) (fun n cs => (@G W (C.X T.1 n cs) _ (C.runs T.1 n cs P)).2.1)
      (fun n cs => (@D W (C.X T.1 n cs) _ (C.runs T.1 n cs P)).1) ks V sound signed cl a l ok rfl with
      ⟨y, r, ends, e₁, e₂⟩ | ⟨y, σ, o, u, -, -, -, e⟩
    swap
    · rw [e]; exact .bad rfl
    have sound' := next (.deliver k i z (source s.w (third i c) (took (sk (third i c)).1 signed)))
    rw [e₁] at sound'
    erw [e₁]
    rw [e₂, pure_bind, via_map]
    simp only [M.2 i ne x l]
    have other {ph : Game.Phase} {j x'} (e : update t.phase i ph j = .live x') (nj : j ≠ c) (m : ℕ)
        (h : ph = .live x' → m = x'.step.val) : update n.stage i m j = x'.step.val := by
      by_cases ij : j = i
      · subst ij; rw [update_self] at e ⊢; exact h e
      · rw [update_of_ne ij] at e ⊢; exact M.2 j nj x' e
    rcases ends with rfl | ⟨s9, sh, rfl⟩ | ⟨x', w, d, rfl, s', -⟩
    · simp only [Option.elim, ite_self]
      refine .ret ⟨rfl, rfl, rfl, sound', Game.set_same b ▸ forall_set notes k ⟨M.1, fun j nj x' e => ?_⟩⟩
      exact (update_eq_self i n.stage ▸ other e nj (n.stage i) nofun :)
    · simp only [show ¬ x.step.val = 1 by omega, if_false]
      exact .ret ⟨rfl, rfl, rfl, sound', forall_set notes k ⟨M.1, fun j nj x' e => other e nj _ nofun⟩⟩
    have noted : Noted c ⟨liveT t.toLinked i x.step.val x' w d, t.note⟩ ⟨update n.stage i (x.step.val + 1),
        if x.step.val = 1 then update n.said i (some w) else n.said⟩ := by
      refine ⟨?_, fun j nj y e => other e nj _ fun e => by cases e; exact s'.symm⟩
      show _ = update t.sent x.step.val (update (t.sent x.step.val) i (some w)) 1
      rw [M.1]
      split
      · rename_i s1; rw [s1, update_self]
      · rw [update_of_ne (Ne.symm ‹_›)]
    have level : Level C T c keys _ (N.set k _) (⟨_, s.abroad, none⟩ : Signed.State B Γ) :=
      ⟨rfl, rfl, sound', forall_set notes k (a := ⟨_, _⟩) noted⟩
    dsimp only
    split
    · rw [if_pos ‹_›] at level
      simp only [serve_seq, shut_serve, bind_map_left, serve_pure, Option.elim, sign, via_call]
      erw [quiet_self]
      refine .of_twin ((twin_refl _).bind ?_)
      rintro σ _ rfl
      exact .ret ⟨rfl, level⟩
    · rw [if_neg ‹_›] at level
      exact .ret ⟨rfl, level⟩
  | oracle z => exact .ret ⟨rfl, I⟩
  | opens k i =>
    simp only [keyed, runs, layer, f, if_false, serve_map, serve_call, via_map]
    erw [shut_via, quiet_self]
    refine near_same (leaves_both (next (.opens k i)) (P' := fun r => List.Forall₂ (Noted c) r.2.runs N) ?_) ?_
    · simp only [Bound.runs, Keygen.Bound.host]
      split
      · exact notes
      show List.Forall₂ _ (Keygen.Bound.World.runs _) _
      rcases forall_get notes k with ⟨a, -⟩ | ⟨t, n, a, b, M⟩ <;> simp only [a]
      · exact notes
      split
      · exact notes
      · exact Game.set_same b ▸ forall_set notes k M
    · exact fun a x => ⟨rfl, rfl, no, x.1, x.2⟩
  | other i m =>
    simp only [keyed, runs, layer, f, false_or]
    split
    · exact .ret ⟨rfl, I⟩
    rw [serve_map, shut_serve, Functor.map_map, via_map, sign, via_call]
    erw [quiet_self]
    exact .of_twin (twin_map (twin_refl _) fun a b r => ⟨r, I⟩)
  | abroad i x cts =>
    simp only [keyed, runs, layer, f, false_or]
    split
    · exact .ret ⟨rfl, I⟩
    rw [serve_map, shut_serve, Functor.map_map, via_map, sign, via_call]
    erw [quiet_self]
    exact .of_twin (twin_map (twin_refl _) fun a b r => ⟨r, I⟩)

end Refine.Nunatak.Joined.Signed
