import MoulinUnaided.Proof.Shared.LinkWitEngine
import MoulinUnaided.Proof.Whole.Channels.LateNetSound
open Common Common.Coin
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Carry
open Classical Finset MoulinUnaided.Whole.Pairwise MoulinUnaided.Engine.Witness.Walk
open Common (ofCoins Two)
open Common (Game Nothing)
variable {G : Moulin.Engine.Setup} {It Pad Share Long σ σ' I I' Q Q' α α' β : Type} {R : Q → Type} {R' : Q' → Type}
  [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long] {A : Codes G It Pad Share Long}

structure Twin (B : Stack G It Pad Share Long σ R) (σ' : Type) {Q' : Type} (R' : Q' → Type) where
  (free : Q' → Bool) (act : Deed G It B.Other → Coin.Prog Q' R' (Option B.Out)) (look : Coin.Prog Q' R' (View G It))
  (said : B.Out → List ℕ) (padded : B.Out → Bool)
  (sealed : σ' → Moulin.Engine.Digest G → Moulin.Engine.Party G → Moulin.Engine.Party G → Moulin.Engine.Dealt) (regate : Finset (Moulin.Engine.Party G) → Pairs G (Pad × Share) → σ' → B.Out × σ')
  (pads : σ' → ℕ → List It → Option (Pairs G Long)) (repad : ℕ → List It → Moulin.Engine.Party G → Pairs G Long → σ' → B.Out × σ')
abbrev Twin.stack {B : Stack G It Pad Share Long σ R} (X : Twin B σ' R') : Stack G It Pad Share Long σ' R' :=
  ⟨B.Out, B.Other, X.free, X.act, X.look, X.said, X.padded, B.near, B.wave, B.listed, B.len, B.made, B.ring, B.key, X.sealed,
    X.regate, X.pads, X.repad⟩
section
variable {B : Stack G It Pad Share Long σ R} (X : Twin B σ' R') (b : Book G It) (v v' : View G It)
theorem links_twin (s t l) : links A X.stack s t l = links A B s t l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [links, links, ih]; rfl
theorem chain_twin : Hold.chain A X.stack = Hold.chain A B := funext fun a => by rw [Hold.chain, Hold.chain, links_twin]
theorem aim_twin (x) : b.aim A X.stack v x = b.aim A B v x := by
  cases x <;> simp only [Book.aim, chain_twin] <;> rfl
theorem deed_twin (nb off x) : b.deed A X.stack nb v off x = b.deed A B nb v off x := by
  cases x with
  | gate c => exact congrArg (Option.bind · _) (aim_twin X b v (.gate c))
  | relay r j l g z => rw [Book.deed, Book.deed, aim_twin]
  | turn c y => exact congrArg (Option.map _) (aim_twin X b v (.turn c y))
  | _ => simp only [Book.deed, chain_twin]
theorem echo_twin : Book.echo A X.stack = Book.echo A B := by
  funext b j n a x r L
  simp only [Book.echo, chain_twin]
theorem pad_twin : Book.pad A X.stack = Book.pad A B := by
  funext b w
  simp only [Book.pad, chain_twin]; rfl
theorem note_twin (hs : X.said = B.said) (hp : X.padded = B.padded) (o N x) : b.note A X.stack v v' o N x = b.note A B v v' o N x := by
  cases x <;> simp only [Book.note, Book.first, Book.next, echo_twin, pad_twin, hs, hp] <;> rfl
def gain {O γ : Type} (l : List (Moulin.Engine.Party G × Moulin.Engine.Digest G × Option Moulin.Engine.Echo)) (o : Option γ) : Deed G It O → List (Moulin.Engine.Task G)
  | .gate c _ => if o.isSome then (l[c]?.map (·.2.1.1)).toList else [] | _ => []
theorem note_gain {nb off x y} (hd : b.deed A B nb v off x = some y) (o N) : let b' := (b.note A B v v' o N x).2
    b'.gates.map (·.d.1) = b.gates.map (·.d.1) ++ gain v.runs o y ∧
      ∀ j t, y = .start j t → v.runs.length < v'.runs.length → t ∈ b'.runs.map (·.task) := by
  refine ⟨?_, fun j t e l => ?_⟩
  swap
  · subst e
    cases x with
    | start => cases (Option.ite_none_right_eq_some.1 hd).2; simp [Book.note, l]
    | gate => obtain ⟨_, _, _, _, _, _, _, ⟨⟩, -⟩ := of_deed_gate hd
    | other => cases hd
    | early => cases hd
    | _ => obtain ⟨_, -, ⟨⟩⟩ := Option.map_eq_some_iff.1 hd
  by_cases hx : ∃ c, x = .gate c
  · obtain ⟨c, rfl⟩ := hx
    obtain ⟨z, ρ, h', h1, h2, -, h4, rfl, -⟩ := of_deed_gate hd
    obtain ⟨w, hw, e⟩ := Option.map_eq_some_iff.1 h4
    rcases o with _ | o <;> simp [Book.note, h1, h2, gain, hw, e]
  have hn := noting (A := A) (B := B) (b := b) (v := v) (v' := v') o N x
  have pad (w) : (b.pad A B w).2.gates = b.gates := by
    rcases pad_cases (A := A) (B := B) (b := b) w with e | ⟨_, _, _, _, _, e⟩ <;> rw [e]
  rw [show (b.note A B v v' o N x).2.gates = b.gates from ?_, show gain v.runs o y = [] from ?_, List.append_nil]
  · cases x with
    | gate c => exact (hx ⟨c, rfl⟩).elim
    | start => cases (Option.ite_none_right_eq_some.1 hd).2; rfl
    | other => cases hd; rfl
    | early => cases hd
    | _ => obtain ⟨_, -, ⟨⟩⟩ := Option.map_eq_some_iff.1 hd; rfl
  · generalize b.note A B v v' o N x = m at hn
    cases hn with
    | gated c => exact (hx ⟨c, rfl⟩).elim
    | next c r ns held y d e d' e' ρ n x =>
      rcases next_cases (A := A) (B := B) (c := c) (j := y.seat) n _ x with e | ⟨_, _, _, e⟩ <;> rw [e]
      rfl
    | opened | turned => exact pad _
    | took _ _ _ _ _ _ _ _ _ e => subst e; rfl
    | _ => rfl
end
variable {Λ : Game I R α} {Λ' : Game I' R' α'} {B : Stack G It Pad Share Long Λ.σ R} (X : Twin B Λ'.σ R')
  (O : (y : Empty ⊕ Λ.Z) → Two Nothing Λ.V y) (O' : (y : Empty ⊕ Λ'.Z) → Two Nothing Λ'.V y)
  (Rel : List (Moulin.Engine.Task G) → Λ.σ → Λ'.σ → Prop) (runs : Λ.σ → List (Moulin.Engine.Party G × Moulin.Engine.Digest G × Option Moulin.Engine.Echo)) (T : Moulin.Engine.Task G → Prop)
structure Carries : Prop where
  said : X.said = B.said ∧ X.padded = B.padded
  sees : ∀ s v s₁, Under O Λ.host (ofCoins B.look) s v s₁ → v.runs = runs s ∧ runs s₁ = runs s
  look : ∀ ts s s' v s₁, Rel ts s s' → Under O Λ.host (ofCoins B.look) s v s₁ →
    ∃ s₁', Under O' Λ'.host (ofCoins X.look) s' v s₁' ∧ Rel ts s₁ s₁'
  act : ∀ ts s s' y o s₁, Rel ts s s' → Under O Λ.host (ofCoins (B.act y)) s o s₁ →
    (∀ j t, y = .start j t → (runs s).length < (runs s₁).length → T t) →
    ∃ s₁', Under O' Λ'.host (ofCoins (X.act y)) s' o s₁' ∧ Rel (ts ++ gain (runs s) o y) s₁ s₁'
  free : ∀ x s r s₁, B.free x → Walk O (Λ.host x s) (r, s₁) → s₁ = s
  sealed : ∀ ts s s', Rel ts s s' → X.sealed s' = B.sealed s ∧ X.pads s' = B.pads s
  regate : ∀ ts s s' P π, Rel ts s s' → (X.regate P π s').1 = (B.regate P π s).1 ∧ Rel ts (B.regate P π s).2 (X.regate P π s').2
  repad : ∀ ts s s' g L j π, Rel ts s s' → (X.repad g L j π s').1 = (B.repad g L j π s).1 ∧
    Rel ts (B.repad g L j π s).2 (X.repad g L j π s').2
def Level (z : Book G It × Λ.σ) (z' : Book G It × Λ'.σ) : Prop := z'.1 = z.1 ∧ Rel (z.1.gates.map (·.d.1)) z.2 z'.2
def Within (z : Book G It × Λ.σ) : Prop := ∀ y ∈ z.1.runs, T y.task
variable {X O O' Rel runs T} {nb : ℕ} {z z₁ : Book G It × Λ.σ} {z' : Book G It × Λ'.σ}
theorem walk_game {x r} : Walk O ((game A nb Λ B).host x z) (r, z₁) ↔
    Under O Λ.host (ofCoins (layer A B nb x z.1)) z.2 (r, z₁.1) z₁.2 :=
  walk_map.trans ⟨fun ⟨_, h, e⟩ => by cases e; exact h, fun h => ⟨_, h, rfl⟩⟩
theorem under_unif {σ Z : Type} {V : Z → Type} {O : (z : Z) → V z} {h : (x : Q) → σ → Common.Prog Z V (R x × σ)} [Fintype β] [Nonempty β]
    {s s' : σ} {b : β} (w : Under O h (ofCoins (Coin.unif β)) s b s') : s' = s := by
  unfold Coin.unif at w
  cases w with | draw _ _ w => cases w; rfl
theorem pass_back {x off r} (h : Walk O ((game A nb Λ B).host (.pass x off) z) (r, z₁)) (f : Within T z₁) : Within T z := by
  obtain ⟨v, _, -, h2⟩ := under_cbind.1 (walk_game.1 h)
  split at h2
  · obtain ⟨o, _, -, h3⟩ := under_cbind.1 h2
    obtain ⟨v', _, -, h4⟩ := under_cbind.1 h3
    obtain ⟨N, _, -, h5⟩ := under_cbind.1 h4
    exact fun y hy => f y ((Prod.mk.inj (under_cpure.1 h5).1).2 ▸ (noting o N x).le.runs.subset hy)
  · exact fun y hy => f y ((Prod.mk.inj (under_cpure.1 h2).1).2 ▸ hy)
variable (C : Carries X O O' Rel runs T) (L : Level Rel z z')
include C L
theorem book_both {r} (h : Walk O ((game A nb Λ B).host .book z) (r, z₁)) : z₁.1 = z.1 ∧
    ∃ z₁', Walk O' ((game A nb Λ' X.stack).host .book z') (r, z₁') ∧ Level Rel z₁ z₁' := by
  obtain ⟨v, h1, e⟩ := under_cmap.1 (walk_game.1 h)
  obtain ⟨rfl, e₁⟩ := Prod.mk.inj e
  obtain ⟨s, p, q⟩ := C.look _ _ _ _ _ L.2 h1
  exact ⟨e₁, (z.1, s), walk_game.2 (L.1 ▸ p.cmap _), e₁.symm, e₁ ▸ q⟩
theorem pass_both {x off r} (h : Walk O ((game A nb Λ B).host (.pass x off) z) (r, z₁)) (f : Within T z₁) :
    ∃ z₁', Walk O' ((game A nb Λ' X.stack).host (.pass x off) z') (r, z₁') ∧ Level Rel z₁ z₁' := by
  obtain ⟨v, s₁, h1, h2⟩ := under_cbind.1 (walk_game.1 h)
  obtain ⟨s₁', p1, q1⟩ := C.look _ _ _ _ _ L.2 h1
  obtain ⟨e1, e2⟩ := C.sees _ _ _ h1
  split at h2
  · rename_i y hd
    obtain ⟨o, s₂, h3, h4⟩ := under_cbind.1 h2
    obtain ⟨v', s₃, h5, h6⟩ := under_cbind.1 h4
    obtain ⟨N, s₄, h7, h8⟩ := under_cbind.1 h6
    obtain ⟨e, e'⟩ := under_cpure.1 h8
    obtain ⟨rfl, e₁⟩ := Prod.mk.inj e
    obtain rfl := under_unif h7
    have g := note_gain z.1 v v' hd o N
    obtain ⟨s₂', p2, q2⟩ := C.act _ _ _ _ _ _ q1 h3 fun j t e l => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (g.2 j t e (by rwa [e1, ← e2, (C.sees _ _ _ h5).1]))
      exact f a (e₁ ▸ ha)
    obtain ⟨s₃', p3, q3⟩ := C.look _ _ _ _ _ q2 h5
    refine ⟨(z₁.1, s₃'), walk_game.2 (p1.cbind ?_), rfl, by rw [e₁, g.1, e', e1, ← e2]; exact q3⟩
    rw [L.1, deed_twin, hd]
    refine p2.cbind (p3.cbind ((Under.unif N).cbind ?_))
    rw [note_twin X _ _ _ C.said.1 C.said.2, e₁]
    exact .pure _
  · rename_i no
    obtain ⟨e, e'⟩ := under_cpure.1 h2
    obtain ⟨rfl, e₁⟩ := Prod.mk.inj e
    refine ⟨(z.1, s₁'), walk_game.2 (p1.cbind ?_), e₁.symm, by rw [e₁, e']; exact q1⟩
    rw [L.1, deed_twin]
    split
    exacts [(no _ ‹_›).elim, .pure _]
end MoulinUnaided.Whole.DigestLayer.Carry
