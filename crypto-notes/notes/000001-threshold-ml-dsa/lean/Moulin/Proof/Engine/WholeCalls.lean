import Common.Hops.Proof.SolverShape
import MoulinUnaided.Proof.Box.Base
import MoulinUnaided.Proof.Signer.G.TopCalls
import MoulinUnaided.Whole.Parts.Layouts
open _root_.Common Common.Coin Common.Hop Shared.Gauss.Core Moulin.Engine Moulin.Proof.Box MoulinUnaided.Join
noncomputable section
namespace MoulinUnaided.Whole.Parts.Layouts
open Classical Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Rules Act Move Code After Face Mid Top Mode World M plain simulator)
open Moulin.Engine (advance inTop family elt below real draws)
open _root_.Common (Layer Nothing onBelow)
open Common.Hop (lower)
open Shared.Gauss.Core (calls_map calls_if)
open Moulin.Proof.Chain (spends_any)
open Quantum (Yields yields_bind)
open Common.Hop.Pass (weigh_bind)
variable {Q Q' σ β γ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → Bool} {c' : Q' → Bool} {n m k : ℕ}

theorem serve_calls {h : (x : Q) → σ → Common.Prog Q' R' (R x × σ)} (hh : ∀ x s, Law.Calls c' (h x s) (k * (c x).toNat))
    {p : Common.Prog Q R β} (hp : Law.Calls c p n) (s : σ) : Law.Calls c' (p.serve h s) (k * n) := by
  induction p generalizing n s with
  | ret b => trivial
  | draw q f ih => exact fun b hb => ih b (hp b hb) s
  | ask x f ih =>
    refine calls_le (hh x s) (fun r => ih r.1 (hp.2 r.1) r.2) ?_
    rw [← mul_add, Nat.add_sub_cancel' hp.1]
theorem via_calls {h : (x : Q) → Common.Prog Q' R' (R x)} (hh : ∀ x, Law.Calls c' (h x) (k * (c x).toNat))
    {p : Common.Prog Q R β} (hp : Law.Calls c p n) : Law.Calls c' (p.via h) (k * n) := by
  induction p generalizing n with
  | ret b => trivial
  | draw q f ih => exact fun b hb => ih b (hp b hb)
  | ask x f ih =>
    refine calls_le (hh x) (fun r => ih r (hp.2 r)) ?_
    rw [← mul_add, Nat.add_sub_cancel' hp.1]

def Cnt (c : Q → Bool) (p : Coin.Prog Q R β) (n : ℕ) : Prop := Law.Calls c (ofCoins p) n
theorem Cnt.pure (b : β) : Cnt c (Pure.pure b : Coin.Prog Q R β) n := trivial
theorem Cnt.bind {p : Coin.Prog Q R β} {f : β → Coin.Prog Q R γ} (h : Cnt c p n) (h' : ∀ b, Cnt c (f b) m) :
    Cnt c (p >>= f) (n + m) := by
  unfold Cnt; erw [ofCoins_bind]; exact calls_add h h'
theorem Cnt.map {p : Coin.Prog Q R β} (f : β → γ) (h : Cnt c p n) : Cnt c (f <$> p) n := h.bind (m := 0) fun _ => trivial
theorem Cnt.ite {p p' : Coin.Prog Q R β} {b : Prop} {i : Decidable b} (h : Cnt c p n) (h' : Cnt c p' n) :
    Cnt c (@_root_.ite _ b i p p') n := by cases i <;> assumption
theorem Cnt.call {x : Q} (h : (c x).toNat ≤ n) : Cnt c (Coin.call x : Coin.Prog Q R (R x)) n := ⟨h, fun _ => trivial⟩
theorem Cnt.each {j : ℕ} {p : Fin j → Coin.Prog Q R β} (h : ∀ i, Cnt c (p i) 0) : Cnt c (Common.each j p) 0 := by
  induction j with
  | zero => trivial
  | succ j ih => exact (h 0).bind (m := 0) fun _ => (ih fun i => h i.succ).bind (m := 0) fun _ => trivial
theorem Cnt.family {ι : Type} [Fintype ι] {p : ι → Coin.Prog Q R β} (h : ∀ i, Cnt c (p i) 0) : Cnt c (Moulin.Engine.family p) 0 :=
  .map _ (.each fun _ => h _)
theorem Cnt.elt {d : ℕ} {p : Coin.Prog Q R ℤ} (h : Cnt c p 0) : Cnt c (Moulin.Engine.elt d p) 0 := .map _ (.each fun _ => h)
theorem Cnt.below (N : ℕ) : Cnt c (Moulin.Engine.below N : Coin.Prog Q R ℤ) 0 := fun _ _ => trivial
theorem draws_calls (p : M β) : Law.Calls c (draws p : Common.Prog Q R β) 0 :=
  via_calls (k := 0) (c := fun _ => false) (n := 0) (fun | .hash _ => trivial | .gauss .. | .pick _ => fun _ _ => trivial) (by
    induction p with
    | ret b => trivial
    | coin j f ih => exact fun i _ => ih i
    | ask x f ih => exact ⟨le_rfl, ih⟩)

attribute [local irreducible] family elt Moulin.Engine.below
variable {E : Moulin.Engine.Setup} {F : Face E} {e : Moulin.Engine.Top F → Bool} (hd : ∀ x l, e (.draw x l) = false)
theorem cnt_string : Cnt c (crs : Coin.Prog Q R (Crs E)) 0 := by
  unfold crs
  repeat' first
    | exact .pure _ | refine Cnt.bind (n := 0) (m := 0) ?_ fun _ => ?_ | refine .family fun _ => ?_ | exact .elt (.below _)
include hd
theorem cnt_plant : Cnt e (trapdoor : Mid F _) 0 := by
  unfold trapdoor
  repeat' first
    | exact .pure _ | refine Cnt.bind (n := 0) (m := 0) ?_ fun _ => ?_ | refine .family fun _ => ?_
    | exact .elt (.call (by rw [hd]; rfl))
attribute [local irreducible] crs trapdoor
theorem cnt_advance (x : Bool) (p : PartyProg E β) : Cnt e (advance (F := F) x p) 0 := by
  induction p with
  | ret b => trivial
  | coin j f ih => exact fun i _ => ih i
  | ask y f ih =>
    cases y with
    | draw l => exact ⟨by rw [hd]; rfl, fun r => by rw [hd]; exact ih r⟩
    | send _ => trivial
theorem cnt_settle (μ : Mode F) (w : World E) (i a p) : Cnt e (w.settle μ i a p) 0 :=
  (cnt_advance hd _ _).bind (m := 0) fun | .inl none | .inl (some _) | .inr _ => trivial
variable (hb : ∀ v x, Cnt e (inTop F (F.box v x)) n)
include hb
omit hd in
theorem cnt_four (μ : Mode F) (w : World E) (d) : Cnt e (w.four μ d) n := by
  unfold World.four
  cases w.fours.lookup d.near
  exacts [.map _ (hb _ _), trivial]
theorem cnt_answer (ρ : Rules E) (s : Crs E) {μ : Mode F} (hg : ∀ w i a v, Cnt e (μ.pass w i a v) n) (x : Move F)
    (hx : ∀ y, x = .base y → (e (.base y)).toNat ≤ n) (w : World E) : Cnt e (Moulin.Engine.answer ρ s μ x w) n := by
  cases x <;> simp only [Moulin.Engine.answer]
  · exact .ite (.map _ (.call (hx _ rfl))) trivial
  · refine .ite (Law.calls_mono ((cnt_advance hd _ _).bind (m := 0) fun r => ?_) (Nat.zero_le _)) trivial
    cases r
    exacts [cnt_settle hd _ _ _ _ _, trivial]
  · trivial
  · exact .ite (.ite (.map _ (cnt_four hb _ _ _)) trivial) trivial
  · split
    exacts [.ite (.map _ (hg _ _ _ _)) trivial, trivial]
  · split
    · split
      · exact .ite (.ite ((cnt_four hb _ _ _).bind (m := 0) fun _ => cnt_settle hd _ _ _ _ _)
          (Law.calls_mono (cnt_settle hd _ _ _ _ _) (Nat.zero_le _))) trivial
      · trivial
    · trivial
  · trivial
omit hd hb in
theorem gate_real (he : ∀ v x, (e (.enter v x)).toNat ≤ n) (ρ : Rules E) (s : Crs E) (w i a v) :
    Cnt e ((real ρ s : Mode F).pass w i a v) n := by
  simp only [real]
  cases w.entry ρ s a
  exacts [trivial, .call (he _ _)]
omit hd in
theorem gate_hybrid (he : ∀ v x, (e (.enter v x)).toNat ≤ n) (ρ : Rules E) (s : Crs E) (π j own back) (w i a v) :
    Cnt e ((hybrid ρ s π j own back : Mode F).pass w i a v) n := by
  simp only [hybrid]
  split_ifs
  · unfold World.finalCall
    split
    · split
      exacts [hb _ _, trivial]
    · trivial
  · exact gate_real he ρ s w i a v
omit hd hb
variable {α : Type} {o : F.Q → Bool}
structure Open (F : Face E) (o : F.Q → Bool) : Prop where
  outer : ∀ y, o y → F.outer y
  box : ∀ (e : Moulin.Engine.Top F → Bool) n, (∀ y, ¬ o y → (e (.base y)).toNat ≤ n) → ∀ v x, Cnt e (inTop F (F.box v x)) n

def forward {Z : Type} {V : Z → Type} : (x : Move F) → Common.Prog (F.Q ⊕ Z) (Two F.R V) x.Reply
  | .base y => .ask (.inl y) fun r => .ret (some r)
  | .look => pure [] | .start .. | .audit _ | .coin .. | .pass .. | .reply .. => pure none
theorem Open.reads (h : Open F o) (ρ : Rules E) : (simulator (F := F) (α := α) ρ).Reads (Move.isOra o) o (fun _ => ())
    (fun _ => forward) id := by
  refine ⟨fun s x hx => ?_, fun t x j hx => ?_⟩ <;> rcases x with y | _ | _ | _ | _ | _ | _ <;> try cases hx
  · simp only [simulator, Moulin.Engine.answer]
    rw [if_pos (h.outer y hx)]; rfl
  · exact ⟨hx, le_rfl, fun _ => trivial⟩
theorem Open.steps (h : Open F o) (ρ : Rules E) (d : F.Q ⊕ Empty → Bool) (hd : ∀ y, ¬ o y → (d (.inl y)).toNat ≤ n) :
    (simulator (F := F) (α := α) ρ).Steps (Move.isOra o) d (fun _ => True) n := by
  let e : Moulin.Engine.Top F → Bool := fun | .base y => d (.inl y) | _ => false
  have out {β : Type} {p : Mid F β} {j} (h : Cnt e p j) : Law.Calls d (inIdeal p) j :=
    (one_mul j) ▸ via_calls (k := 1) (fun
      | .base y => calls_call _ (by simp [e]) | .draw .. => fun _ _ => trivial | .enter .. => trivial) h
  refine ⟨fun i => spends_any (Law.calls_mono (out (cnt_string.bind (m := 0) fun _ => (cnt_plant fun _ _ => rfl).bind (m := 0)
    fun _ => trivial)) (Nat.zero_le _)), fun x t hx _ => spends_any (out (.map _ (cnt_answer (fun _ _ => rfl) (h.box e n hd) ρ _
      (gate_hybrid (h.box e n hd) (fun _ _ => Nat.zero_le _) ρ _ _ _ _ _) x (fun y h => hd y (by subst h; exact hx)) _))),
    fun _ _ _ => trivial⟩

def asks : Moulin.Engine.Top F → Bool | .draw .. => false | _ => true
structure Small (K : After F α) (o : F.Q → Bool) (w : ℕ) (φ : K.σ → ℕ) : Prop extends Open F o where
  plain : ∃ g : (y : F.Q) → Common.Prog K.Z K.V (F.R y), ∀ y s, o y → K.answer y s = (·, s) <$> g y ∧ Law.Plain (fun _ => true) (g y) 1
  init : Law.Spends (fun _ => true) K.init w fun y _ => φ y.2 = 0
  calls : ∀ x s, Law.Calls (fun _ => true) (K.around x s) (w * (asks x).toNat)
  adds : ∀ x s, Yields (K.around x s) fun r => True ∧ φ r.2 ≤ φ s + (asks x).toNat
  last : ∀ a s, Law.Calls (fun _ => true) (K.last a s) (w + φ s)
theorem weigh_lower {Z : Type} {V : Z → Type} {p : Common.Prog Z V β} (h : Law.Plain (fun _ => true) p n) :
    Weigh (fun _ => false) k (lower p) n := by
  induction p generalizing n with
  | ret b => trivial
  | draw q f ih => exact h
  | ask x f ih => exact ⟨h.2.1, fun r => ih r (h.2.2 r)⟩
theorem lower_spends {Z : Type} {V : Z → Type} {p : Common.Prog Z V β} {P : β → Prop} {d : Empty ⊕ Z → Bool}
    (h : Law.Spends (fun _ => true) p n fun b _ => P b) : Law.Spends d (lower p) n fun b _ => P b := by
  induction p generalizing n with
  | ret b => exact h
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih =>
    exact ⟨(Bool.toNat_le _).trans h.1, fun r => spends_mono (ih r (h.2 r)) (Nat.sub_le_sub_left (Bool.toNat_le _) _)⟩
theorem spends_and {p : Common.Prog Q R β} {A B : β → Prop} (h : Law.Spends c p n fun y _ => A y) (h' : Yields p B) :
    Law.Spends c p n fun y _ => A y ∧ B y := by
  induction p generalizing n with
  | ret b => exact ⟨h, h'⟩
  | draw q f ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r) (h'.2 r)⟩
theorem yields_serve {h : (x : Q) → σ → Common.Prog Q' R' (R x × σ)} (φ : σ → ℕ) (Inv : σ → Prop)
    (hh : ∀ x s, Inv s → Yields (h x s) fun r => Inv r.2 ∧ φ r.2 ≤ φ s + (c x).toNat)
    {p : Common.Prog Q R β} (hp : Law.Calls c p n) {s : σ} (hs : Inv s) : Yields (p.serve h s) fun r => Inv r.2 ∧ φ r.2 ≤ φ s + n := by
  induction p generalizing n s with
  | ret b => exact ⟨hs, Nat.le_add_right _ _⟩
  | draw q f ih => exact fun b hb => ih b (hp b hb) hs
  | ask x f ih =>
    exact yields_bind.2 ((hh x s hs).imp fun r hr => (ih r.1 (hp.2 r.1) hr.1).imp fun y hy =>
      ⟨hy.1, by have := hp.1; have := hr.2; have := hy.2; omega⟩)
def Lean (μ : Mode F) : Prop := ∀ w i a v, Cnt asks (μ.pass w i a v) 1
variable {K : After F α} {w : ℕ} {φ : K.σ → ℕ} (hK : Small K o w φ)
theorem serve_post {P : γ → Prop} {p : Mid F γ} (h : Law.Spends asks (ofCoins p) 0 fun b _ => P b) (s) :
    Law.Spends (fun _ => true) ((ofCoins p).serve K.around s) n fun r _ => P r.1 ∧ r.2 = s := by
  induction p generalizing s with
  | ret b => exact ⟨h, rfl⟩
  | coin j f ih => exact fun i hi => ih i (h i hi) s
  | ask x f ih =>
    cases x with
    | draw y l => exact fun z _ => ih z (h.2 z) s
    | _ => exact absurd h.1 (by simp [asks])
include hK
omit hK

variable {G : Box.Setup}
theorem open_face : Open (face G) Ask.isOra := by
  refine ⟨fun y h => ?_, fun e n h v x => ?_⟩
  · cases y <;> first | exact ⟨_, rfl⟩ | cases h
  · rcases x with _ | _
    · exact ⟨h _ nofun, fun _ => trivial⟩
    · cases v
      exacts [trivial, ⟨h _ nofun, fun _ => trivial⟩]
theorem reads_relay : (relay G (α := α)).Reads Ask.isOra Box.Call.isOra (fun _ => ())
    (fun _ x => (Join.translate x).via fun y => Common.call (Sum.inl y)) id := by
  refine ⟨fun _ _ _ => rfl, fun t x j h => ?_⟩
  cases x <;> first | exact ⟨h, le_rfl, fun _ => trivial⟩ | cases h
theorem translate_calls {d : Box.Call G → Bool} (hd : ∀ y : Box.Call G, ¬ y.isOra → (d y).toNat ≤ n) (x : Join.Ask G)
    (hx : ∀ y, x = .up y → (d y.1).toNat ≤ n) : Law.Calls d (Join.translate x) n := by
  rcases x with y | _ | ⟨rid, a, u, out⟩
  · exact calls_call _ (hx y rfl)
  · exact Shared.Gauss.Core.calls_map _ (calls_call _ (hd _ nofun))
  · simp only [Join.translate]
    split
    exacts [calls_call _ (hd _ nofun), calls_if (calls_call _ (hd _ nofun)) trivial, calls_if (calls_call _ (hd _ nofun)) trivial]
theorem steps_relay (d : Box.Call G ⊕ Empty → Bool) (hd : ∀ y : Box.Call G, ¬ y.isOra → (d (.inl y)).toNat ≤ n) :
    (relay G (α := α)).Steps Ask.isOra d (fun _ => True) n :=
  ⟨fun _ => trivial, fun x _ hx _ => spends_any (Shared.Gauss.Core.calls_map _ ((one_mul n) ▸ via_calls (k := 1) (c := fun y => d (.inl y))
    (fun y => calls_call _ (by simp)) (translate_calls hd x fun y h => hd _ (h ▸ hx :)))), fun _ _ _ => trivial⟩
theorem profiles : Profiles := fun _ _ _ => ⟨⟨_, open_face.reads _⟩,
  open_face.steps _ _ fun _ h => (congrArg Bool.toNat (Bool.eq_false_iff.2 h)).le, open_face.steps _ _ fun _ _ => Bool.toNat_le _,
  ⟨_, reads_relay⟩, steps_relay _ fun _ h => (congrArg Bool.toNat (Bool.eq_false_iff.2 h)).le,
  steps_relay _ fun _ _ => Bool.toNat_le _⟩
theorem around_calls (last : α → State G → X Bool) {d : Ora → Bool} (x : Moulin.Engine.Top (face G)) (w) :
    Law.Calls d ((after last).around x w) (1024 * (asks x).toNat) := by
  rcases x with (y | _ | _) | _ | ⟨rid, x⟩
  · exact Shared.Gauss.Core.calls_map _ (calls_answer _ _)
  · exact calls_if (fun _ _ => trivial) trivial
  · exact Shared.Gauss.Core.calls_map _ (serve_calls (c := fun _ => true) (fun y s => calls_answer y s)
      (translate_calls (fun _ _ => le_rfl) _ fun _ _ => le_rfl) _)
  · exact fun _ _ => trivial
  · refine Shared.Gauss.Core.calls_map _ (calls_if ?_ trivial)
    split
    exacts [trivial, ⟨(Bool.toNat_le _).trans (show 1 ≤ 1024 * 1 by decide), fun _ _ _ _ _ => trivial⟩, fun _ _ => trivial]
end MoulinUnaided.Whole.Parts.Layouts
