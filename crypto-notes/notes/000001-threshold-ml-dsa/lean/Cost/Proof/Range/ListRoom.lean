import Cost.Proof.Range.ListPlan
import Cost.Proof.Range.InnerRank
import RangeKeys.Proof.TightBase
import RangeKeys.Proof.FewNames
import RangeKeys.Proof.ListsSim
/-! # Only lots of opened sessions are shown -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
namespace Cost.Range.Lists
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open RangeKeys.Sampler (Blocks dealing)
open RangeKeys.Hashed (Book Name Start Members Front Cut Bits)
open RangeKeys.Lists (Turn Listing bareDealing blank)
open RangeKeys (Only only_map only_call only_via only_seq only_each only_true leaves_mono leaves_via leaves_serve)
open RangeKeys.Lists (askedFull only_mono Here act_here leaves_fmap')
variable {I Q α I' Q' α' I₁ Q₁ α₁ Z K β σ : Type} {R : Q → Type} {R' : Q' → Type} {R₁ : Q₁ → Type} {V : Z → Type} {G : Setting}

theorem serve_only {ok : Q → Prop} {J : σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, ok x → J s → Leaves (fun r => J r.2) (h x s)) :
    ∀ {p : Prog Q R β}, Only ok p → ∀ s, J s → Leaves (fun r => J r.2) (p.serve h s)
  | .ret _, _, _, u => u | .draw _ _, o, s, u => fun b => serve_only hh (o b) s u
  | .ask x _, o, s, u => RangeKeys.leaves_bind (hh x s o.1 u) fun r v => serve_only hh (o.2 r.1) r.2 v
theorem only_served {ok : Q → Prop} {ok' : Q' → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, ok x → Only ok' (h x s)) :
    ∀ {p : Prog Q R β}, Only ok p → ∀ s, Only ok' (p.serve h s)
  | .ret _, _, _ => trivial | .draw _ _, o, s => fun b => only_served hh (o b) s
  | .ask x _, o, s => only_seq (hh x s o.1) fun r => only_served hh (o.2 r.1) r.2
theorem only_kept {sess : Q → Option K} {T : K → Prop} (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) β} (h : Only (fun y => ∀ k ∈ y.elim sess fun _ => none, T k) p) (s) :
    Only (fun y => ∀ k ∈ sess y, T k) (p.serve (keeps ν) s) :=
  only_served (fun | .inl _, _, w => only_map _ (only_call w) | .inr _, _, _ => by simp only [keeps]; split; exacts [trivial, fun _ => trivial]) h s
/-- The solver `P` keeps what `inv` says of a set of sessions, if each request goes to one of them. -/
structure Keeps (sess : Q → Option K) (P : Plays I Q R α I' Q' R' α') (inv : (K → Prop) → P.σ → Prop) : Prop where
  first : ∀ T i, Leaves (fun y => inv T y.2) (P.first i)
  wider : ∀ T T' s, (∀ κ, T κ → T' κ) → inv T s → inv T' s
  host : ∀ T y s, (∀ κ ∈ sess y, T κ) → inv T s → Leaves (fun r => inv T r.2) (P.host y s)
variable {sess : Q → Option K} {P : Plays I Q R α I' Q' R' α'} {inv : (K → Prop) → P.σ → Prop}
theorem Keeps.trivial : Keeps sess P fun _ _ => True := ⟨fun _ _ => RangeKeys.leaves_true _, fun _ _ _ _ => id, fun _ _ _ _ _ => RangeKeys.leaves_true _⟩
theorem Keeps.via {Q'' : Type} {R'' : Q'' → Type} (h : Keeps sess P inv) (ι : (x : Q') → Prog Q'' R'' (R' x)) : Keeps sess (P.via ι) inv :=
  ⟨fun T i => leaves_via (h.first T i) ι, h.wider, fun T y s a b => leaves_via (h.host T y s a b) ι⟩
theorem Keeps.serve (h : Keeps sess P inv) (lo : (z : Z) → Prog Q' R' (V z)) {T : K → Prop} {p : Prog (Q ⊕ Z) (Two R V) β}
    (o : Only (fun y => ∀ κ ∈ y.elim sess fun _ => none, T κ) p) (s) (u : inv T s) : Leaves (fun r => inv T r.2) (p.serve (P.mid lo) s) :=
  serve_only (fun | .inl y, s, a, b => h.host T y s a b | .inr _, _, _, b => RangeKeys.leaves_map _ fun _ => b) o s u
theorem Keeps.on {sess₁ : Q₁ → Option K} {U : Plays I₁ Q₁ R₁ α₁ I (Q ⊕ Z) (Two R V) α} {inv₁} (h₁ : Keeps sess₁ U inv₁) (h : Keeps sess P inv) (lo : (z : Z) → Prog Q' R' (V z))
    (o₀ : ∀ i, Only (fun y => ∀ κ ∈ y.elim sess fun _ => none, False) (U.first i)) (o : ∀ x s, Only (fun y => ∀ κ ∈ y.elim sess fun _ => none, κ ∈ sess₁ x) (U.host x s)) :
    Keeps sess₁ (U.on P lo) fun T s => inv₁ T s.1 ∧ inv T s.2 :=
  ⟨fun T i => RangeKeys.leaves_bind (h.first T i) fun y u => leaves_fmap' (leaves_and (leaves_serve (h₁.first T y.1) _ _)
      (h.serve lo (only_mono (o₀ _) fun _ a κ b => (a κ b).elim) _ u)),
    fun T T' s e u => ⟨h₁.wider T T' _ e u.1, h.wider T T' _ e u.2⟩, fun T x s a u => leaves_fmap' (leaves_and (leaves_serve (h₁.host T x s.1 a u.1) _ _)
      (h.serve lo (only_mono (o _ _) fun _ c κ b => a κ (c κ b)) _ u.2))⟩
/-- Each label that is shown has its session in `T`. -/
def In (T : Fin G.U → Prop) (sh : Label G → Option β) : Prop := ∀ e, sh e ≠ none → T e.1
theorem In.card {T : Fin G.U → Prop} {sh : Label G → Option β} (h : In T sh) {n : ℕ} (c : ∀ S : Finset (Fin G.U), (∀ κ ∈ S, T κ) → #S ≤ n)
    {_ : Fintype (Label G)} {_ : DecidablePred fun e => sh e ≠ none} : #{e | sh e ≠ none} ≤ n * G.N * G.Λ := by
  refine (card_le_card (t := ({κ | T κ} : Finset _) ×ˢ univ) fun e he => mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, h e (mem_filter.1 he).2⟩, mem_univ _⟩).trans ?_
  rw [card_product, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (c _ fun _ u => (mem_filter.1 u).2)

/-! ## The cells of the simulation -/
theorem simulated_in {T : Fin G.U → Prop} (E : Fin G.f ↪ Party G) (A τ) {y : Need G} (hy : (∃ κ, Here κ y ∧ T κ) ∨ (∃ x, y = .hash x) ∨ ∃ e op, y = .commit e op) (s : Shown G)
    (h : In T s) : Leaves (fun r => In T r.2) (simulated E A τ y s) := by
  rcases hy with ⟨κ, a, b⟩ | ⟨x, rfl⟩ | ⟨e, op, rfl⟩
  · exact leaves_mono ((Tight.near_simulated E A τ a).run s).2 fun r u e c => (u.2 e c).elim (h e) fun z => z ▸ b
  · exact fun _ => h
  · change Leaves _ ((match (s e).filter (·.1 = op) with
      | some y => (fun o : Dig × Cover G => (o.1, y.2)) <$> own (.sealed e) | none => do let d : Dig ← own (.cm e op); pure (d, ← own (.pad e d)) : RangeKeys.Sim G _) s)
    cases (s e).filter (·.1 = op); exacts [fun _ _ => h, fun _ => h]
theorem host_needs {T : Fin G.U → Prop} (a) (y : Move G) (s) (hy : ∀ κ ∈ RangeKeys.Lists.asked y, T κ) : Only (fun n => ∀ x, n = .inl x →
    (∃ κ, Here κ x ∧ T κ) ∨ (∃ z, x = .hash z) ∨ ∃ e op, x = .commit e op) (host a y s) := by
  cases y with
  | hash z => exact only_map _ (only_call fun _ e => .inr (.inl ⟨z, (Sum.inl.inj e).symm⟩))
  | commit e op => exact only_map _ (only_call fun _ u => .inr (.inr ⟨e, op, (Sum.inl.inj u).symm⟩))
  | ask κ l x =>
    simp only [host]; split
    exacts [trivial, only_via (act_here a s κ l x).1 fun z hz => only_call fun _ e => .inl ⟨κ, Sum.inl.inj e ▸ hz, hy κ rfl⟩]
  | sign i m => simp only [host]; split; exacts [only_map _ (only_call nofun), trivial]
theorem rank_keeps {F : Form} [Roomy F] {h : F.pre = []} (E j g W sis first last) :
    Keeps RangeKeys.Lists.asked (innerRank (h := h) (α' := α') E j g W sis first last) fun T s => In T s.2.1.2.2.1 :=
  ⟨fun _ _ => RangeKeys.leaves_map _ fun _ _ c => absurd rfl c, fun _ _ _ e u x c => e _ (u x c), fun T y s a u => by
    have one := serve_only (J := fun s : Ranked (F.bare h).G => In T s.2.1) (h := rankBelow E j s.1.2) (fun
      | .inl x, s', o, b => leaves_fmap' (leaves_serve (simulated_in E s.1.2 (RangeKeys.Lists.ranked s'.1 x)[j]? (o x rfl) s'.2.1 b) held s'.2.2)
      | .inr _, _, _, b => b) (host_needs s.1 y s.2.1.1 a) s.2.1.2 u
    exact leaves_fmap' (leaves_fmap' (leaves_serve (P := fun r : y.Reply × State (F.bare h).G × Ranked (F.bare h).G => In T r.2.2.2.1) (leaves_fmap' one) _ _))⟩

/-! ## The seeds -/
section
variable {r : Row} {k : ℕ} (E : Fin G.f ↪ Party G) (S : Rep (Seeds.Noted G (dealing G r k)))
theorem plays_in {X : Full.Dealing G} {T : Fin G.U → Prop} (x : Full.Move G X) (n : Full.Notes G X) (a : ∀ κ ∈ askedFull x, T κ) (h : In T n.shown) :
    Leaves (fun y => In T y.2.shown) (Full.plays E x n) := by
  have many {γ : Type} {m : ℕ} {f : Fin m → StateT (Full.Shown G X) (Full.Lower G X) γ} (hf : ∀ i u, In T u → Leaves (fun y => In T y.2) (f i u)) :
      ∀ u, In T u → Leaves (fun y => In T y.2) (each m f u) := by
    induction m with
    | zero => exact fun _ => id
    | succ m ih => exact fun u v => RangeKeys.leaves_bind (hf 0 u v) fun y w => RangeKeys.leaves_bind (ih (fun i => hf i.succ) y.2 w) fun _ => id
  cases x with
  | base y =>
    refine RangeKeys.leaves_map _ fun z => ?_
    unfold Full.Notes.see; split <;> exact h
  | draw e σ => exact RangeKeys.leaves_map _ fun _ => h
  | points κ i => simp only [Full.plays]; split; exacts [RangeKeys.leaves_any _ fun _ => RangeKeys.leaves_any _ fun _ => h, h]
  | seeds κ l =>
    refine RangeKeys.leaves_any _ fun v => ?_
    split
    · refine leaves_fmap' (many (fun i => many fun b u w => ?_) _ h)
      split
      · exact RangeKeys.leaves_any _ fun _ => RangeKeys.leaves_any _ fun _ => RangeKeys.leaves_any _ fun _ e c => by
          by_cases z : e = (κ, i, b)
          exacts [z ▸ a κ rfl, w e fun u => c ((update_of_ne z ..).trans u)]
      · exact w
    · exact h
  | scores κ i φ =>
    simp only [Full.plays]; split
    · split; exacts [RangeKeys.leaves_any _ fun _ => RangeKeys.leaves_any _ fun _ _ => h, h]
    · exact h
theorem layer_keeps : Keeps askedFull (Seeds.layer E S) fun T s => In T s.1.shown :=
  ⟨fun _ _ _ c => absurd rfl c, fun _ _ _ e u x c => e _ (u x c), fun _ x s a u => leaves_fmap' (leaves_serve (plays_in E x s.1 a u) _ _)⟩
theorem layer_tied (x s) : Only (fun y => ∀ κ ∈ y.elim RangeKeys.Lists.asked fun _ => none, κ ∈ askedFull x) ((Seeds.layer E S).host x s) :=
  only_map _ (only_served (fun
    | .inl m, _, o => only_map _ (only_call fun κ c => by have := o κ c; cases e : askedFull x <;> simp_all)
    | .inr (.draw ..), _, _ => only_map _ (only_call nofun)
    | .inr (.seed _), T, _ | .inr (.mask ..), T, _ | .inr (.bits ..), T, _ => by
      simp only [Seeds.held]; cases T _; exacts [fun _ => trivial, trivial]) (RangeKeys.Lists.plays_tied E x s.1) _)
variable {P : Base G I' Q' R' α'} {inv : (Fin G.U → Prop) → P.σ → Prop}
theorem seeded_keeps (h : Keeps RangeKeys.Lists.asked P inv) (lo) : Keeps askedFull ((Seeds.layer E S).on P lo) fun T s => In T s.1.1.shown ∧ inv T s.2 :=
  (layer_keeps E S).on h lo (fun _ => trivial) (layer_tied E S)
end

/-! ## The opened sessions -/
variable {P : Pool} [Sound P] (S : Rep (Kept P))
def Opened (s : Kept P) (κ : Fin P.G.U) : Prop := s.2.opened κ ≠ none
/-- The number of opened sessions. -/
def tally {B : Book G} (u : Front B) : ℕ := #{k | u.opened k ≠ none}
theorem le_count {B : Book G} (u : Front B) (S : Finset (Fin G.U)) (h : ∀ κ ∈ S, u.opened κ ≠ none) : #S ≤ tally u := card_le_card fun k hk => mem_filter.2 ⟨mem_univ _, h k hk⟩
theorem count_none {B : Book G} {u : Front B} (h : ∀ κ, ¬ u.opened κ ≠ none) : tally u = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun κ _ => h κ)
theorem begin_opened {B : Book G} (u : Front B) (κ x) (h : tally u ≤ B.most) :
    (∀ k, u.opened k ≠ none → (u.begin κ x).opened k ≠ none) ∧ tally (u.begin κ x) ≤ B.most := by
  unfold Front.begin tally at *; split
  · rename_i z
    refine ⟨fun k hk => ?_, (card_le_card (t := insert κ (univ.filter fun k => u.opened k ≠ none)) fun k hk => ?_).trans ((card_insert_le ..).trans z.2.2)⟩
    · by_cases q : k = κ; exacts [by simp [q], by simpa [q] using hk]
    · by_cases q : k = κ; exacts [by simp [q], by simpa [q] using hk]
  · exact ⟨fun _ => id, h⟩
section
open RangeKeys.Hashed.Lazy
variable {B : Book G} {X : Full.Dealing G} (c : Cut G) (E : Fin G.f ↪ Party G) (a sk) (x : Hashed.Move B X) (u : Hashed.Lazy.Held B X)
theorem acts_opened (h : tally u.toFront ≤ B.most) : Leaves (fun r => (∀ k, u.opened k ≠ none → r.2.opened k ≠ none) ∧ tally r.2.toFront ≤ B.most)
    (acts c E a sk x u) := by
  have same : (∀ k, u.opened k ≠ none → u.opened k ≠ none) ∧ tally u.toFront ≤ B.most := ⟨fun _ => id, h⟩
  cases x <;> simp only [acts]
  case «open» => exact RangeKeys.leaves_any _ fun _ => RangeKeys.leaves_any _ fun _ => begin_opened _ _ _ h
  case turn => split; exacts [RangeKeys.leaves_map _ fun _ => same, same]
  case vouch =>
    split
    · split; exacts [leaves_fmap' (RangeKeys.leaves_any _ fun _ => RangeKeys.leaves_map _ fun _ => same), same]
    · exact same
  case other => split; exacts [leaves_fmap' (RangeKeys.leaves_any _ fun _ => RangeKeys.leaves_map _ fun _ => same), same]
  case sign => split; exacts [RangeKeys.leaves_map _ fun _ => same, same]
  all_goals exact RangeKeys.leaves_map _ fun _ => same
theorem acts_tied : Only (fun y => ∀ κ ∈ y.elim askedFull fun _ => none, u.opened κ ≠ none) (acts c E a sk x u) := by
  let ok (y : Hashed.Lazy.Down X ⊕ Spot c B) : Prop := ∀ κ ∈ y.elim askedFull fun _ => none, u.opened κ ≠ none
  have h {γ : Type} (p : Common.P γ) : Only ok (passH (B := B) (X := X) c p) := only_via (only_true p) fun _ _ => only_call nofun
  have sh (side d) : Only ok (shows (B := B) (X := X) c side d) := only_map _ (only_call nofun)
  have hi (side y S) : Only ok (hides (B := B) (X := X) c side y S) := only_seq (only_call nofun) fun _ => only_map _ (only_call nofun)
  have an (y) : Only ok (Hashed.Lazy.answers (B := B) (X := X) c y) := by cases y; exacts [only_seq (sh ..) fun _ => hi .., hi ..]
  have sg (j y pk terms o) : Only ok (Hashed.signs (fun y => Hashed.Lazy.answers (X := X) c (.list y)) (fun j m => passH c (G.Γ.sign (sk j) m)) u.toFront j y pk terms o) :=
    only_seq (an _) fun _ => only_map _ (h _)
  cases x <;> simp only [acts, Hashed.Lazy.reads, Hashed.onCalls]
  case hash => exact only_map _ (only_call nofun)
  case commit => exact only_map _ (only_seq (only_map _ (sh ..)) fun _ => only_call nofun)
  case draw => exact only_map _ (only_seq (only_map _ (sh ..)) fun _ => only_call nofun)
  case name => exact only_map _ (an _)
  case «open» => exact only_seq (an _) fun _ => only_seq (an _) fun _ => trivial
  case turn κ S t =>
    split
    · rename_i o
      have z : u.opened κ ≠ none := fun e => by simp [e] at o
      have one := (RangeKeys.Lists.tame_turn (G := RangeKeys.Lists.bare G) (X := bareDealing X) (L := B.inner κ S) (E := E) (a := a) (κ := κ)
        (g := fun z => (RangeKeys.Lists.lowLaw _ _ z).support_nonempty.some) (u.steps (B.inner κ S)) u.notes t).1.1
      have two := only_kept Full.Point.law (only_mono one fun _ w => w.2) u.coins
      exact only_map _ (only_via two fun y w => ⟨fun k e => w k e ▸ z, fun _ => trivial⟩)
    · trivial
  case vouch => split; · split; exacts [only_map _ (sg ..), trivial]
                · trivial
  case other => split; exacts [only_map _ (sg ..), trivial]
  case sign => split; exacts [only_map _ (h _), trivial]
end
theorem spot_tied {T : Fin P.G.U → Prop} {p : Hashed.Lazy.Reader P.cut P.B P.X β} (h : Only (fun y => ∀ κ ∈ y.elim askedFull fun _ => none, T κ) p) :
    Only (fun y : Down P ⊕ Spots P => ∀ κ ∈ y.elim askedFull fun _ => none, T κ) (p.via spot) :=
  only_via h fun | .inl _, w => only_call w | .inr (.inl _), _ | .inr (.inr (.inl _)), _ | .inr (.inr (.inr _)), _ => only_call nofun
variable {U : Plays ((Rho × Mat) × Keys P.inner.G) (Down P) Full.Move.Reply (Forgery P.inner.G) I' Q' R' α'} {inv : (Fin P.G.U → Prop) → U.σ → Prop}
/-- At most `most` sessions are opened, and the solver below keeps `inv` for them. -/
def Roomed (inv : (Fin P.G.U → Prop) → U.σ → Prop) (s : Kept P × U.σ) : Prop := tally s.1.2.toFront ≤ P.most ∧ inv (Opened s.1) s.2
theorem late_first (h : Keeps askedFull U inv) (lo) (i) : Leaves (fun y => Roomed inv y.2) (((late S).on U lo).first i) :=
  RangeKeys.leaves_bind (h.first (fun _ => False) i) fun y u => leaves_fmap' (leaves_mono (leaves_and (leaves_serve (P := fun r => ∀ κ, ¬ Opened r.2 κ)
    (RangeKeys.leaves_map _ fun _ _ c => c rfl) _ _) (h.serve lo (only_map _ (spot_tied (only_each fun _ => only_via (only_true _) fun _ _ => only_call nofun))) _ u))
    fun r v => ⟨(count_none v.1).trans_le (Nat.zero_le _), h.wider _ _ _ (fun _ => False.elim) v.2⟩)
theorem late_host (h : Keeps askedFull U inv) (lo) (y s) (u : Roomed inv s) : Leaves (fun r => Roomed inv r.2) (((late S).on U lo).host y s) := by
  have a : Leaves (fun r => (∀ κ, Opened s.1 κ → Opened r.2 κ) ∧ tally r.2.2.toFront ≤ P.B.most) ((late S).host y s.1) :=
    leaves_fmap' (leaves_via (acts_opened (B := P.B) P.cut P.first s.1.1.1 (fun j => (s.1.1.2 j).2) y s.1.2 u.1) _)
  have b : Only (fun z : Down P ⊕ Spots P => ∀ κ ∈ z.elim askedFull fun _ => none, Opened s.1 κ) ((late S).host y s.1) :=
    only_map _ (spot_tied (acts_tied (B := P.B) P.cut P.first s.1.1.1 (fun j => (s.1.1.2 j).2) y s.1.2))
  exact leaves_fmap' (leaves_mono (leaves_and (leaves_serve a _ _) (h.serve lo b _ u.2)) fun r v => ⟨v.1.2, h.wider _ _ _ v.1.1 v.2⟩)
theorem Roomed.card {inv : (Fin P.G.U → Prop) → U.σ → Prop} {s} (u : Roomed inv s) {sh : Label P.inner.G → Option β} (h : In (G := P.inner.G) (Opened s.1) sh)
    {_ : Fintype (Label P.inner.G)} {_ : DecidablePred fun e => sh e ≠ none} : #{e | sh e ≠ none} ≤ P.most * P.N * P.Λ :=
  In.card (G := P.inner.G) h fun S c => (le_count (B := P.B) s.1.2.toFront S c).trans u.1
end Cost.Range.Lists
