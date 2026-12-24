import MoulinUnaided.Proof.Shared.LinkWitJoin
import MoulinUnaided.Proof.Shared.LinkWitKeys
import MoulinUnaided.Proof.Whole.Committees.PlayStart
open _root_.Common Common.Hop Moulin.Engine MoulinUnaided.Engine.Witness MoulinUnaided.Whole.BaseView MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.Pairwise
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Lines.Over
open Classical Finset MoulinUnaided.Whole.Pairwise MoulinUnaided.Engine.Witness.Walk
open _root_.Common (ofCoins Two)
open _root_.Common (Nothing)
variable {G : Setup} {It Pad Share Long σ₀ Q α β β' γ γ' ι : Type} {R : Q → Type} [Fintype Pad] [Nonempty Pad]
  [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long]

section
variable {I : Type} {Λ : Game I R α} {B : Stack G It Pad Share Long Λ.σ R} {A : Codes G It Pad Share Long} {nb : ℕ}
  {O : (y : Empty ⊕ Λ.Z) → Two Nothing Λ.V y} {N : Hosts G} {K : Kem} {f : Prf G (chained G It Pad Share Long)}
  {s s₁ : (keyed N K nb f (DigestLayer.game A nb Λ B) (DigestLayer.sight (I := I) A B)).σ}
  (free : ∀ x z r z₁, (DigestLayer.net (I := I) A B).free x → Walk O ((DigestLayer.game A nb Λ B).host x z) (r, z₁) → z₁ = z)
include free
theorem runs_back {x y L} (w : Walk (Path.high (Λ := DigestLayer.game A nb Λ B) _ N O)
    ((keyed N K nb f (DigestLayer.game A nb Λ B) (DigestLayer.sight (I := I) A B)).host x s) (y, s₁)) (h : s₁.2.2.2.1.1.runs <+: L) :
    s.2.2.2.1.1.runs <+: L := by
  let M := DigestLayer.net (I := I) A B
  refine (Carry.step_both (X := ⟨M.free, M.notes, M.aim, M.go⟩) (Λ' := DigestLayer.game A nb Λ B) (O' := O) (S' := DigestLayer.sight (I := I) A B)
    (L := Eq) (F := fun z => z.1.runs <+: L) ⟨fun x m z r z₁ w => ⟨fun h => ?_, fun _ e => ⟨_, e ▸ w, rfl⟩⟩,
      fun x o m z r z₁ w h => ⟨?_, fun _ e => ⟨_, e ▸ w, rfl⟩⟩, fun _ _ _ e => e ▸ ⟨rfl, rfl⟩,
      fun x t k π r z => ⟨?_, fun _ e => e ▸ ⟨rfl, rfl⟩⟩, free⟩ w h).1
  · obtain ⟨_, w, -⟩ := under_cmap.1 w
    exact (of_book (under_ccall.1 w)).2.1 ▸ h
  · obtain ⟨_, w, -⟩ := under_cmap.1 w
    obtain ⟨v, _, -, ⟨-, rfl⟩ | ⟨_, o, _, v', M, -, -, -, e⟩⟩ := of_pass (under_ccall.1 w)
    · exact h
    · exact (noting (A := A) (B := B) (b := z.1) (v := v) (v' := v') o M x).le.runs.trans ((congrArg (·.2) e :) ▸ h)
  · obtain ⟨b, z⟩ := z
    rcases k with _ | k
    · exact id
    · rcases e : b.step with _ | ⟨j, g, L⟩ <;> simp only [DigestLayer.sight, e] <;> exact id
theorem other_still {x y} (hx : ∀ a e, x ≠ .go a e) (w : Walk (Path.high (Λ := DigestLayer.game A nb Λ B) _ N O)
    ((keyed N K nb f (DigestLayer.game A nb Λ B) (DigestLayer.sight (I := I) A B)).host x s) (y, s₁)) : s₁ = s := by
  obtain ⟨k, u, m, z, v⟩ := s
  obtain ⟨k₁, u₁, t⟩ := s₁
  obtain ⟨e, w⟩ := Carry.of_keyed w
  cases e
  cases x with
  | go a e => exact (hx a e rfl).elim
  | key a j i =>
    obtain ⟨_, w', e⟩ := under_cmap.1 w
    obtain rfl : u₁ = u := congrArg Prod.snd e
    cases walk_pure.1 (under_ccall.1 w')
    rfl
  | outside a c i =>
    rw [Path.Run, Pairwise.layer] at w
    split at w
    · obtain ⟨_, w, e⟩ := under_cmap.1 w
      have w := under_ccall.1 w
      simp only [Path.server, vault, opened, dif_neg fun h : 1 ≤ 0 ∧ _ => absurd h.1 (by decide)] at w
      cases walk_pure.1 w
      cases e; rfl
    · obtain ⟨e₁, e₂⟩ := under_cpure.1 w
      cases e₁; cases e₂; rfl
  | ora x =>
    rw [Path.Run, Pairwise.layer] at w
    split at w
    · obtain ⟨r, h1, e₁⟩ := under_cmap.1 w
      obtain ⟨r', h2, e₂⟩ := walk_map.1 (under_ccall.1 h1)
      cases free x z r'.1 r'.2 ‹_› (Carry.of_inside (Λ := DigestLayer.game A nb Λ B) h2)
      cases e₁; cases e₂; rfl
    · obtain ⟨e₁, e₂⟩ := under_cpure.1 w
      cases e₁; cases e₂; rfl
end
end MoulinUnaided.Whole.DigestLayer.Lines.Over

namespace MoulinUnaided.Engine.Shared.Carry
open Classical Finset MoulinUnaided.Engine.Witness.Walk
open _root_.Common (ofCoins Two)
open MoulinUnaided.Whole.LatticeCommit (seenOf)
variable {G : Setup} {F : Face G} {α : Type} {W : Whole.LatticeCommit.Keyed F α} {ρ : Rules G} {OK : (z : W.K.Z) → W.K.V z} {OG : Point G → Val G}
  {It Pad Share Long : Type} [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long]
  {S : Whole.BaseView.Side F It Pad Share Long W.K.σ} {x x₁ : St W}
theorem look_still (still : ∀ z r z₁, Walk OK (W.K.answer S.look z) (r, z₁) → z₁ = z) {v}
    (h : Under (Walk.mid OK OG) (W.whole sidOf ρ).host (ofCoins (stack W S).look) x v x₁) : x = x₁ := by
  obtain ⟨⟨⟨s, K₀⟩, u, w, z⟩, _⟩ := x
  obtain ⟨l, x₂, h1, h2⟩ := under_cbind.1 h
  obtain ⟨y, x₃, h3, h4⟩ := under_cbind.1 h2
  obtain ⟨rfl, rfl⟩ := under_cpure.1 h4
  obtain ⟨_, _, rfl, a⟩ := of_whole (under_ccall.1 h1)
  obtain ⟨_, a', e⟩ := under_map.1 a
  cases e
  obtain ⟨rfl, rfl⟩ := told_look a'
  obtain ⟨_, ⟨w₁, z₁⟩, rfl, b⟩ := of_whole (under_ccall.1 h3)
  obtain ⟨_, b', e⟩ := under_map.1 b
  cases e
  have c := told b'
  unfold Goes at c
  rw [Moulin.Engine.answer] at c
  split at c
  · obtain ⟨_, c', e⟩ := under_cmap.1 c
    cases e
    cases still z _ z₁ (under_ccall.1 c' :)
    rfl
  · obtain ⟨e, e'⟩ := under_cpure.1 c
    cases e; cases e'; rfl
theorem start_still {j t o} (h : Under (Walk.mid OK OG) (W.whole sidOf ρ).host (ofCoins ((stack W S).act (.start j t))) x o x₁)
    (no : ¬ (Whole.BaseView.world W x).runs.length < (Whole.BaseView.world W x₁).runs.length) : x = x₁ := by
  obtain ⟨⟨⟨s, K₀⟩, u, w, z⟩, _⟩ := x
  obtain ⟨_, h1, -⟩ := under_cmap.1 h
  clear h
  obtain ⟨u₁, t₁, rfl, h⟩ := of_whole (under_ccall.1 h1)
  clear h1
  simp only [Whole.LatticeCommit.layer] at h
  split at h
  · obtain ⟨e, rfl⟩ := under_pure.1 h
    cases e; rfl
  obtain ⟨_, _, h1, h2⟩ := under_bind.1 h
  obtain ⟨rfl, rfl⟩ := told_look h1
  obtain ⟨y₀, ⟨w₁, z₁⟩, h3, h4⟩ := under_bind.1 h2
  obtain ⟨e, a⟩ := goes_start.1 (told h3)
  dsimp only at e a
  subst e
  rcases a with ⟨-, rfl, rfl⟩ | ⟨-, d, r, -, -, -, ew⟩
  · obtain ⟨e, rfl⟩ := under_pure.1 h4
    cases e; rfl
  have et : t₁.1 = w₁ := by
    rcases y₀ with _ | b
    · rw [(under_pure.1 h4).2]
    · obtain ⟨_, _, h5, h6⟩ := under_bind.1 h4
      rw [(under_pure.1 h6).2, (under_sample.1 h5).2]
  exact (no (by show w.runs.length < t₁.1.runs.length; rw [et, ew, put_runs]; simp)).elim
end MoulinUnaided.Engine.Shared.Carry

namespace Common.Game
open _root_.Common (Tab lazyT)
variable {I Q α : Type} {R : Q → Type} (Γ : Game I R α)
theorem likely {i} {z z' : Γ.σ × Tab Γ.V} {e T} (h₀ : ((i, z.1), z.2) ∈ (lazyT Γ.ν (raise (Γ.first ())) fun _ => none).support)
    (h : Relation.ReflTransGen (fun z z' => ∃ x r, ((r, z'.1), z'.2) ∈ (lazyT Γ.ν (raise (Γ.host x z.1)) z.2).support) z z')
    (h₁ : (true, T) ∈ (lazyT Γ.ν (raise (e z'.1)) z'.2).support) : ∃ A, 0 < Game.chance { Γ with last := fun _ : Unit => e } A := by
  obtain ⟨p, hp⟩ : ∃ p : Prog Q R Unit,
      (((), z'.1), z'.2) ∈ (lazyT Γ.ν (p.serve (fun x s => raise (Γ.host x s)) z.1) z.2).support := by
    clear h₀
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨.ret (), (PMF.mem_support_pure_iff _ _).2 rfl⟩
    | head a _ ih =>
      obtain ⟨x, r, a⟩ := a
      obtain ⟨p, hp⟩ := ih
      exact ⟨.ask x fun _ => p, (lazyT_bind (raise _) _ _) ▸ (PMF.mem_support_bind_iff _ _ _).2 ⟨_, a, hp⟩⟩
  refine ⟨fun _ => p, ?_⟩
  rw [chance_eq, lazy_eq_map]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 ((PMF.mem_support_map_iff _ _ _).2 ⟨(true, T), ?_, rfl⟩)) (PMF.apply_ne_top _ _)
  exact (lazyT_bind (raise (Γ.first ())) _ _) ▸ (PMF.mem_support_bind_iff _ _ _).2 ⟨_, h₀,
    (lazyT_bind (p.serve (fun x s => raise (Γ.host x s)) z.1) _ _) ▸ (PMF.mem_support_bind_iff _ _ _).2 ⟨_, hp, h₁⟩⟩
end Common.Game
