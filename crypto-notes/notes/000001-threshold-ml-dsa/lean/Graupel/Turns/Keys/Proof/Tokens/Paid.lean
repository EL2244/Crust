import Graupel.Proof.IdealKeygen.Drawn
import Graupel.Proof.Release.Counts
import Graupel.Proof.Top.NumSolvers
import Graupel.Turns.Keys.Proof.Tokens.Plan
import Graupel.Turns.Whole.Proof.OwnMasks
open Common.Hop Graupel.Proof
/-! # After key generation, Graupel with tokens: one call for a mask at most for each opening that was granted

A refusal before the change may look like a grant. So the count is kept together with the stage, and each layer below
ownMasks gets calls of oracles alone until the stage allows more. -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens.Credit
open Classical Function Common
open Common (Layer)
open Graupel.Proof.Sign Graupel.Proof.Sign.Tokens
open Graupel.Tamper (Named Near Only only_weigh late wider any)
open Graupel.IdealKeygen (drawn relayed)
variable {I Q α β I' Q' α' I₀ D D' Z S S' τ ρ ρ' : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {W : D → Type}

/-- A rule on the calls of a program: which calls a state allows, and the state after a reply. -/
structure Rule {Q : Type} (R : Q → Type) (S : Type) where (ok : S → Q → Prop) (next : S → (x : Q) → R x → S)
/-- On each path from the state s, each call is allowed, and the result meets P with the last state. -/
def Rule.Runs (A : Rule R S) : Prog Q R α → S → (α → S → Prop) → Prop
  | .ret a, s, P => P a s
  | .draw p k, s, P => ∀ b ∈ p.support, A.Runs (k b) s P
  | .ask x k, s, P => A.ok s x ∧ ∀ r, A.Runs (k r) (A.next s x r) P
/-- Private calls are free. -/
def Rule.side (A : Rule R S) : Rule (Two R V) S :=
  ⟨fun s => fun | .inl x => A.ok s x | .inr _ => True, fun s => fun | .inl x, r => A.next s x r | .inr _, _ => s⟩
/-- A call of a second kind opens a gate. If strict holds, only calls that ora marks come before it. -/
def Rule.gate (A : Rule R S) (strict : Prop) (ora : Q → Bool) : Rule (Two R W) (Bool × S) :=
  ⟨fun s => fun | .inl x => (strict → s.1 ∨ ora x) ∧ A.ok s.2 x | .inr _ => True,
    fun s => fun | .inl x, r => (s.1, A.next s.2 x r) | .inr _, _ => (true, s.2)⟩
/-- The rule of Pays. -/
def credit (o : Q → Bool) (g : (x : Q) → R x → Bool) : Rule R ℕ :=
  ⟨fun n x => (o x).toNat ≤ n, fun n x r => n - (o x).toNat + (g x r).toNat⟩
namespace Rule.Runs
variable {A : Rule R S} {p : Prog Q R α} {s : S} {P P' : α → S → Prop}
theorem imp (h : A.Runs p s P) (i : ∀ a m, P a m → P' a m) : A.Runs p s P' := by
  induction p generalizing s with
  | ret a => exact i _ _ h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem bind {f : α → Prog Q R β} {P : β → S → Prop} (h : A.Runs p s fun a m => A.Runs (f a) m P) : A.Runs (p >>= f) s P := by
  induction p generalizing s with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem map {f : α → β} {P : β → S → Prop} (h : A.Runs p s fun a m => P (f a) m) : A.Runs (f <$> p) s P := bind h
theorem aside (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α} (h : A.side.Runs p s P) (T) :
    A.Runs (p.serve (keeps ν) T) s fun r m => P r.1 m := by
  induction p generalizing s T with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb) T
  | ask x k ih =>
    rcases x with x | z
    · exact ⟨h.1, fun r => ih r (h.2 r) T⟩
    · refine bind ?_
      rw [keeps]
      cases T z
      swap
      exacts [ih _ (h.2 _) T, fun v _ => ih v (h.2 v) _]
theorem wide {ora : Q → Bool} {b : Bool} {p : Prog (Q ⊕ Z) (Two R V) α}
    {w : (y : Q ⊕ Z) → Prog ((Q ⊕ D) ⊕ Z) (Two (Two R W) V) (Two R V y)} (e : ∀ x, w (.inl x) = call (Sum.inl (Sum.inl x)))
    (e' : ∀ z, w (.inr z) = call (Sum.inr z)) (h : A.side.Runs p s P) (u : b ∨ Only ora p) :
    (A.gate True ora).side.Runs (p.via w) (b, s) fun a t => t.1 = b ∧ P a t.2 := by
  induction p generalizing s with
  | ret a => exact ⟨rfl, h⟩
  | draw q k ih => exact fun c hc => ih c (h c hc) (u.imp_right (· c))
  | ask y k ih =>
    rcases y with x | z
    · exact bind (e x ▸ ⟨⟨fun _ => u.imp_right (·.1), h.1⟩, fun r => ih r (h.2 r) (u.imp_right (·.2 r))⟩)
    · exact bind (e' z ▸ ⟨trivial, fun r => ih r (h.2 r) (u.imp_right (· r))⟩)
theorem of_pays {o g n} {p : Prog (Q ⊕ Z) (Two R V) α} {P} (h : Pays (onBelow o) (fromBelow g) p n P) :
    (credit o g).side.Runs p n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask y k ih => rcases y with x | z; exacts [⟨h.1, fun r => ih r (h.2 r)⟩, ⟨trivial, fun r => ih r (h.2 r)⟩]
theorem calls {o n} {P : α → ℕ → Prop} (h : (credit o fun _ _ => false).Runs p n P) : Law.Calls o p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem free (ok : ∀ s x, A.ok s x) (p : Prog Q R α) (s) : A.Runs p s fun _ _ => True := by
  induction p generalizing s with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b s
  | ask x k ih => exact ⟨ok .., fun r => ih r _⟩
end Rule.Runs
open Rule.Runs

/-- The layer turns a caller under the rule A from k₀ into one under the rule A' from m₀. -/
structure Keeps (L : Layer I R α I' R' α') (A : Rule R S) (A' : Rule R' S') (k₀ : S) (m₀ : S') (Rel : S → L.σ → S' → Prop) : Prop where
  first : ∀ i, A'.side.Runs (L.first i) m₀ fun y m => Rel k₀ y.2 m
  host : ∀ x k s m, A.ok k x → Rel k s m → A'.side.Runs (L.host x s) m fun r m' => Rel (A.next k x r.1) r.2 m'
  last : ∀ a k s m, Rel k s m → A'.side.Runs (L.last a s) m fun _ _ => True
section
variable {L : Layer I R α I' R' α'} {A : Rule R S} {A' : Rule R' S'} {k₀ : S} {m₀ : S'} {Rel : S → L.σ → S' → Prop}
  {ora : Q → Bool} {ora' : Q' → Bool} {no : (x : Q) → R x} {lost : α'} {strict : Prop} {c : ℕ → ℕ}
theorem Keeps.run (h : Keeps L A A' k₀ m₀ Rel) {B : I → Prog Q R α} (u : ∀ i, A.Runs (B i) k₀ fun _ _ => True) (i) :
    A'.Runs (L.run B i) m₀ fun _ _ => True := by
  have all (p : Prog Q R α) : ∀ k s m, A.Runs p k (fun _ _ => True) → Rel k s m →
      A'.side.Runs (p.serve L.host s) m fun r m' => ∃ k, Rel k r.2 m' := by
    induction p with
    | ret a => exact fun k _ _ _ l => ⟨k, l⟩
    | draw q f ih => exact fun k s m u l b hb => ih b k s m (u b hb) l
    | ask x f ih => exact fun k s m u l => bind ((h.host x k s m u.1 l).imp fun r j v => ih r.1 _ r.2 j (u.2 r.1) v)
  exact map (aside L.ν (P := fun _ _ => True) (bind ((h.first i).imp fun y m l => bind
    ((all _ _ _ _ (u y.1) l).imp fun r j ⟨k, v⟩ => h.last _ k _ _ v))) _)
/-- The premises of pays_run. -/
theorem keeps_credit {o o' g g'} (φ : L.σ → ℕ) {n : ℕ}
    (first : ∀ i, Pays (onBelow o') (fromBelow g') (L.first i) n fun y m => φ y.2 ≤ m)
    (step : ∀ x s, Pays (onBelow o') (fromBelow g') (L.host x s) ((o x).toNat + φ s) fun r m => (g x r.1).toNat + φ r.2 ≤ m)
    (last : ∀ a s, Law.Calls (onBelow o') (L.last a s) 0) : Keeps L (credit o g) (credit o' g') 0 n fun k s m => k + φ s ≤ m := by
  refine ⟨fun i => of_pays ((first i).imp fun _ _ l => (zero_add _).trans_le l), fun x k s m (u : _ ≤ k) l => of_pays ?_,
    fun a _ s _ _ => of_pays (pays_of (last a s) (leaves_true _) (Nat.zero_le _) fun _ _ _ _ => trivial)⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show (o x).toNat + φ s ≤ m by omega)
  exact ((step x s).add d).imp fun r j ⟨_, v, e⟩ => show k - _ + _ + _ ≤ j by omega
variable (h : Keeps L A A' k₀ m₀ Rel)
include h
/-- A layer that takes the change itself. -/
theorem Keeps.late {move : D → L.σ → _} (moved : ∀ d k s m, Rel k s m → A'.side.Runs (move d s) m fun y m' => Rel k y.2 m') :
    Keeps (late L ora no lost move) (A.gate True ora) A' (false, k₀) m₀ fun k s m => k.1 = s.1.isSome ∧ Rel k.2 s.2 m := by
  refine ⟨fun i => map ((h.first i).imp fun _ _ l => ⟨rfl, l⟩), fun x k ⟨b, s⟩ m u l => ?_, fun a k ⟨b, s⟩ m l => ?_⟩
  · rcases x with x | d
    · rw [Tamper.host_live L ora no lost move x (b, s) (l.1 ▸ u.1 trivial)]
      exact map ((h.host x _ s m u.2 l.2).imp fun _ _ v => ⟨l.1, v⟩)
    · cases b
      exacts [map ((moved d _ s m l.2).imp fun _ _ v => ⟨rfl, v⟩), ⟨rfl, l.2⟩]
  · cases b
    exacts [trivial, map (h.last a _ s m l.2)]
/-- A layer that takes the choice itself. -/
theorem Keeps.drawn {first : I₀ → _} {move : D → τ → L.σ → Prog _ _ (ρ × L.σ)}
    (start : ∀ i, A'.side.Runs (first i) m₀ fun y m => Rel k₀ y.2.2 m)
    (moved : ∀ d t k s m, Rel k s m → A'.side.Runs (move d t s) m fun y m' => Rel k y.2 m') :
    Keeps (drawn L ora no first move) (A.gate True ora) A' (false, k₀) m₀ fun k s m => k.1 = s.1.isNone ∧ Rel k.2 s.2 m := by
  refine ⟨fun i => map ((start i).imp fun _ _ l => ⟨rfl, l⟩), fun x k ⟨b, s⟩ m u l => ?_, fun a k s m l => h.last a _ s.2 m l.2⟩
  rcases x with x | d
  · rw [IdealKeygen.host_live L ora no first move x (b, s) (l.1 ▸ u.1 trivial)]
    exact map ((h.host x _ s m u.2 l.2).imp fun _ _ v => ⟨l.1, v⟩)
  · cases b
    exacts [⟨rfl, l.2⟩, map ((moved d _ _ s m l.2).imp fun _ _ v => ⟨rfl, v⟩)]
variable (pr : L.Profile ora ora' c) (only : ∀ i, Only ora' (L.first i))
  (idle : ¬ strict → ∀ x k s m, A.ok k x → Rel k s m → Rel (A.next k x (no x)) s m)
include pr only idle
/-- A layer that sends the change below. -/
theorem Keeps.sends (down : D → L.σ → D') :
    Keeps (Tamper.late (wider L D') ora no lost fun d s => (fun _ => (true, s)) <$> call (Sum.inl (Sum.inr (down d s))))
      (A.gate strict ora) (A'.gate True ora') (false, k₀) (false, m₀)
      fun k s m => (strict → k.1 = s.1.isSome) ∧ m.1 = s.1.isSome ∧ Rel k.2 s.2 m.2 := by
  have w {β b m P} {p : Prog _ _ β} := Rule.Runs.wide (A := A') (ora := ora') (b := b) (s := m) (P := P) (p := p)
    (w := Tamper.widen (D' := D') (V := L.V)) (fun _ => rfl) fun _ => rfl
  refine ⟨fun i => map ((w (h.first i) (.inr (only i))).imp fun _ _ l => ⟨fun _ => rfl, l⟩), ?_, ?_⟩
  · rintro (x | d) k ⟨b, s⟩ ⟨_, m⟩ u ⟨l, rfl, l'⟩
    · by_cases v : b.isSome ∨ ora x
      · rw [Tamper.host_live (wider L D') ora no lost _ x (b, s) v]
        exact map ((w (h.host x _ s m u.2 l') (v.imp_right fun hx =>
          let ⟨f, e, w⟩ := pr x s hx; e ▸ (only_weigh (w 0)).map _)).imp fun _ _ w => ⟨l, w⟩)
      · rw [Tamper.host_refused (wider L D') ora no lost _ x (b, s) v]
        exact ⟨l, rfl, idle (fun t => v ((u.1 t).imp_left (l t).symm.trans)) x _ s m u.2 l'⟩
    · cases b
      exacts [⟨trivial, fun _ => ⟨fun _ => rfl, rfl, l'⟩⟩, ⟨fun _ => rfl, rfl, l'⟩]
  · rintro a k ⟨_ | b, s⟩ ⟨_, m⟩ ⟨l, rfl, l'⟩
    exacts [trivial, map ((w (h.last a _ s m l') (.inl rfl)).imp fun _ _ _ => trivial)]
/-- A layer that sends the choice below. -/
theorem Keeps.relayed [Nonempty ρ'] (ends : ∀ a s, Only ora' (L.last a s)) {shown} {up : ρ' → ρ} {store}
    (stored : ∀ r k s m, Rel k s m → Rel k (store r s) m) :
    Keeps (relayed (D := D) L ora no shown up store) (A.gate strict ora) (A'.gate True ora') (false, k₀) (false, m₀)
      fun k s m => (strict → k.1 = s.1.isNone) ∧ m.1 = s.1.isNone ∧ Rel k.2 s.2 m.2 := by
  have w {β b m P} {p : Prog _ _ β} := Rule.Runs.wide (A := A') (ora := ora') (b := b) (s := m) (P := P) (p := p)
    (w := IdealKeygen.widen (D := D) (ρ' := ρ') (V := L.V)) (fun _ => rfl) fun _ => rfl
  refine ⟨fun i => map (map ((w (h.first i) (.inr (only i))).imp fun _ _ l => ⟨fun _ => rfl, l⟩)), ?_,
    fun a k s m l => (w (h.last a _ s.2 m.2 l.2.2) (.inr (ends ..))).imp fun _ _ _ => trivial⟩
  rintro (x | d) k ⟨b, s⟩ ⟨_, m⟩ u ⟨l, rfl, l'⟩
  · by_cases v : b.isNone ∨ ora x
    · refine (congrArg (Rule.Runs _ · _ _) (if_pos v)).mpr ?_
      exact map ((w (h.host x _ s m u.2 l') (v.imp_right fun hx =>
        let ⟨f, e, w⟩ := pr x s hx; e ▸ (only_weigh (w 0)).map _)).imp fun _ _ w => ⟨l, w⟩)
    · refine (congrArg (Rule.Runs _ · _ _) (if_neg v)).mpr ?_
      exact ⟨l, rfl, idle (fun t => v ((u.1 t).imp_left (l t).symm.trans)) x _ s m u.2 l'⟩
  · cases b
    exacts [⟨fun _ => rfl, rfl, l'⟩, ⟨trivial, fun _ => ⟨fun _ => rfl, rfl, stored _ _ _ _ l'⟩⟩]
end
theorem only_widen {o : Q → Bool} {p : Prog (Q ⊕ Z) (Two R V) β} (h : Only o p) : Only (onBelow o) (p.via (Tamper.widen (D' := D))) := by
  induction p with
  | ret a => trivial
  | draw q f ih => exact fun b => ih b (h b)
  | ask y f ih => rcases y with x | z; exacts [⟨h.1, fun r => ih r (h.2 r)⟩, fun r => ih r (h r)]
/-- A layer that sends both calls below and keeps its state. -/
theorem Keeps.both [∀ x, Nonempty (R x)] {L : Layer I R α I' R' α'} {A : Rule R S} {A' : Rule R' S'} {k₀ m₀ Rel}
    (h : Keeps L A A' k₀ m₀ Rel) {ora ora' c} (pr : L.Profile ora ora' c) (only : ∀ i, Only ora' (L.first i))
    (ends : ∀ a s, Only ora' (L.last a s)) {strict : Prop}
    (idle : ¬ strict → ∀ x r k s m, A.ok k x → Rel k s m → Rel (A.next k x r) s m) (o : Origin) (lost : α') {B}
    (u : ∀ i, ((A.gate strict ora).gate strict (onBelow ora)).Runs (B i) (false, false, k₀) fun _ _ => True) (i) :
    ((A'.gate True ora').gate True (onBelow ora')).Runs ((both o L ora lost (id : D → D) (fun _ s => s) fun _ s => s).run B i)
      (false, false, m₀) fun _ _ => True := by
  refine ((h.sends (no := any) (lost := lost) pr only (fun n x => idle n x _) fun (d : D) _ => d).relayed
    (Tamper.profile_passing (down := id) (move := fun _ s => pure s) pr)
    (fun i => (only_widen (only i)).map _) (fun n x k s m v l => ?_) (fun a s => ?_) fun _ _ _ _ l => l).run u i
  · rcases x with x | d
    exacts [⟨l.1, l.2.1, idle n x _ _ _ _ v.2 l.2.2⟩, ⟨fun t => (n t).elim, l.2⟩]
  · obtain ⟨_ | b, s⟩ := s
    exacts [trivial, (only_widen (ends a s)).map _]

/-! ## The layers -/
section
variable (E : Two.Sign.Engine)
theorem masks_keeps : Keeps (Sign.Tokens.ownMasks E) (credit (fun _ => false) fun _ _ => false) (credit Call.isMask fun _ _ => false) 0 0
    fun k _ m => k + 0 ≤ m := by
  refine keeps_credit (fun _ => 0) (fun _ => le_rfl) (fun x s => ?_) fun _ _ => trivial
  rcases x with ((((_ | _) | _) | _) | _) | _ | _ | _ | _ <;> exact ⟨le_rfl, fun _ => le_rfl⟩
theorem tokens_keeps (r) : Keeps (Sign.Tokens.toTokens E r) (credit Call.isMask fun _ _ => false) (credit (onOra isMask) granted) 0 0
    fun k s m => k + untested s.1 ≤ m :=
  keeps_credit (L := Sign.Tokens.toTokens E r) (fun s => untested s.1)
    (fun _ => by simp [Sign.Tokens.toTokens, untested, Pays, pure]) (tokens_pays r) fun _ _ => trivial
theorem core_pays (x s) : Pays (onBelow (onOra (onBelow isHide))) (fromBelow granted) ((Reductions.toCore E).host x s)
    ((onOra isMask x).toNat + 0) fun r m => (granted x r.1).toNat + 0 ≤ m := by
  rcases x with (z | z) | x | u | u
  · exact ⟨le_rfl, fun _ => Nat.zero_le _⟩
  · refine pays_of (k := 0) (Law.calls_map.2 ?_) (leaves_true _) le_rfl fun _ _ _ _ => Nat.zero_le _
    cases z <;> exact calls_ite trivial ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => le_rfl⟩
  · exact ⟨le_rfl, fun _ => Nat.le_add_left ..⟩
  · exact ⟨le_rfl, fun _ => le_rfl⟩
theorem inner_keeps : Keeps Reductions.toInner (credit (onOra (onBelow isHide)) granted) (credit (onOra isHide) granted) 0 0
    fun k _ m => k + 0 ≤ m := by
  refine keeps_credit (fun _ => 0) (fun _ => le_rfl) (fun x s => ?_) fun _ _ => trivial
  rcases x with (z | z) | x | u | u
  · exact ⟨le_rfl, fun _ => Nat.zero_le _⟩
  · refine pays_of (k := 0) (Law.calls_map.2 ?_) (leaves_true _) le_rfl fun _ _ _ _ => Nat.zero_le _
    unfold Marks.read
    cases s z; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  · refine ⟨le_rfl, fun | none => le_rfl | some _ => ?_⟩
    exact pays_of (Law.calls_map.2 (calls_rewrite (d := 0) (Law.calls_map.2 (calls_sample _)) x s)) (leaves_true _) le_rfl
      fun _ _ _ _ => Nat.zero_le _
  · exact ⟨le_rfl, fun _ => Nat.le_add_left ..⟩
  · exact ⟨le_rfl, fun _ => le_rfl⟩
end
variable (o : Origin)
theorem core_runs {B} (u : ∀ i, (((credit (onOra isMask) granted).gate True Sign.Call.isOra).gate True Tamper.ora).Runs (B i)
    (false, false, 0) fun _ _ => True) (i) :
    ((credit (onOra (onBelow isHide)) granted).gate True Sign.Call.isOra).Runs ((toCore o).run B i) (false, 0) fun _ _ => True := by
  have pr := Graupel.Solver.shaped_profile (core_shaped engine.toEngine).1
  cases o
  · refine (congrArg (fun p => Rule.Runs _ (p i) _ _) (composes ..)).mpr (((keeps_credit (L := Reductions.toCore engine.toEngine)
      (fun _ => 0) (fun _ _ _ => le_rfl) (core_pays engine) fun _ _ => trivial).sends (strict := True) pr (fun _ _ => trivial)
        (fun n => (n trivial).elim) fun (d : GeneratorSeed × Near) _ => d.2).run (fun i => ?_) i)
    refine (Keeps.drawn (Rel := fun k _ m => k = m) ⟨?_, ?_, ?_⟩ ?_ ?_).run u i
    exacts [fun _ => rfl, fun _ _ _ _ v e => e ▸ ⟨v, fun _ => rfl⟩, fun _ _ _ _ _ => trivial, fun _ => rfl, fun _ _ _ _ _ e => e]
  · let K := Graupel.Release.recorded (Reductions.toCore engine.toEngine) (⟨0, by simp⟩ : IdealKeygen.Coset) (fun _ _ _ c => c)
      fun a s _ => (Reductions.toCore engine.toEngine).last a s
    refine (((keeps_credit (L := K) (fun _ => 0) (fun _ _ _ => le_rfl) (fun x s => Pays.bind ((core_pays engine x s.1).imp fun _ _ u => u))
      fun _ _ => trivial).sends (strict := True) (Graupel.Release.recorded_profile pr fun _ _ _ _ _ => rfl) (fun _ _ => trivial)
        (fun n => (n trivial).elim) fun (d : GeneratorSeed × Near) s => ((s.2, d.2) : IdealKeygen.Drift)).drawn ?_ ?_).run u i
    exacts [fun _ _ _ => ⟨fun _ => rfl, rfl, le_rfl⟩, fun _ _ _ _ _ l => l]
/-- Only the layer toTokens asks for masks, once at most for each opening that was granted, and no message comes before the
change. -/
theorem masks_few (r B i) : ((credit (onOra isHide) granted).gate True Sign.Call.isOra).Runs (fresh o r ((ownMasks o).run B) i)
    (false, 0) fun _ _ => True := by
  refine (inner_keeps.sends (strict := True) (Graupel.Solver.shaped_profile inner_shaped.1) (fun _ => trivial) (fun n => (n trivial).elim)
    fun (d : Moved o) _ => d).run (core_runs o ((tokens_keeps engine r).both (strict := True) (c := id) ?_ (fun _ => trivial)
      (fun _ _ => trivial) (fun n => (n trivial).elim) o none ((masks_keeps engine).both (strict := False) masks_profile (fun _ => trivial)
        (fun _ _ => trivial) (fun _ _ _ _ _ _ _ l => l) o none fun i => free ?_ ..))) i
  · rintro (z | _ | _ | _ | _) s hx <;> try cases hx
    exact ⟨call (Sum.inl (Sign.Call.ora z)), rfl, fun _ => weigh_below rfl le_rfl⟩
  · rintro s ((x | d) | c)
    exacts [⟨nofun, nofun, Nat.zero_le _⟩, ⟨nofun, trivial⟩, trivial]
end Graupel.Turns.Keys.WithTokens.Credit
