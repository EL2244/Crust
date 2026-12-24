import Refine.Ogive.Witness.Pool
/-! # A party makes a pool -/
noncomputable section
namespace Refine.Ogive.Witness
open Classical Rust
open Common hiding fixed
open Fips204 (part)
set_option maxRecDepth 100000
attribute [local irreducible] Row.program levelsTo

/-- The terms and the set of a run: all parties take part, in the order of their numbers. -/
structure Whole (τ : Terms) (S : ℕ) : Prop extends Tame τ where
  (serves : τ.Serves S) (places : τ.places S = List.range' 1 τ.width) (N : τ.N = τ.width) (cells : τ.row.L = 0)
  (asks : Order.read τ.form (order τ S).bytes = .ok (order τ S)) (first : τ.form = .three → τ = three ∧ S = 7)
def fresh : Bytes := List.replicate 48 1 ++ List.replicate 48 2
/-- The reply to Toss, and the request that follows. -/
def tossed (τ : Terms) : Bytes := if τ.form = .three then ones 128 else List.replicate 48 1
def joined (τ : Terms) : Bytes := if τ.form = .three then ones 384 else List.replicate 192 1
variable {τ : Terms} {S p : ℕ} {s : Signer}
theorem Whole.fits (h : Whole τ S) : (order τ S).Fits τ := ⟨h.serves, by simp [order], by simp [order], fun e => by
  have e : τ.form = .three := e
  simp [order, e]⟩
theorem Whole.place (h : Whole τ S) (hp : p < τ.width) : has S (p + 1) ∧ (τ.places S).idxOf (p + 1) = p ∧ p + 1 ∈ τ.parties := by
  have m : p + 1 ∈ τ.places S := by rw [h.places, List.mem_range'_1]; omega
  refine ⟨Terms.mem_places.1 m, ?_, h.serves.party m⟩
  have : ∀ n ≤ 4, ∀ p < n, (List.range' 1 n).idxOf (p + 1) = p := by decide
  rw [h.places]; exact this _ (by rcases τ.width_cases with e | e <;> omega) _ hp
theorem pool_toy (h : Whole τ S) (hp : p < τ.width) (hs : s.g = grp τ ∧ s.i = p + 1) : ∃ m rest a,
    s.toss toy (order τ S).bytes fresh = .ok (m, tossed τ) ∧ m.τ = τ ∧ Walks s m (joined τ :: rest) a ∧ (∀ b ∈ rest, Brief b) ∧
      Fresh τ S p a := by
  obtain ⟨a1, a2, -⟩ := h.place hp
  have g : s.g.gid = ones 64 := by rw [hs.1]; rfl
  have e : s.toss toy (order τ S).bytes fresh = .ok (⟨τ, order τ S, p + 1, τ.places S, p, 1, fresh, [], none⟩, tossed τ) := by
    unfold Signer.toss
    simp only [hs.1, hs.2, show (grp τ).τ = τ from rfl, h.asks, ok_bind]
    rw [need_pos ⟨rfl, h.fits, a1⟩, ok_bind, need_pos ⟨by decide, fun _ => by decide⟩, ok_bind, pure_ok]
    simp only [Order.digest, H_toy _ "toss", show (order τ S).set = S from rfl, a2, tossed]
    rfl
  suffices ∃ rest a, Walks s ⟨τ, order τ S, p + 1, τ.places S, p, 1, fresh, [], none⟩ (joined τ :: rest) a ∧ (∀ b ∈ rest, Brief b) ∧
      Fresh τ S p a from let ⟨rest, a, k⟩ := this; ⟨_, rest, a, e, rfl, k⟩
  by_cases f : τ.form = .three
  · obtain ⟨rfl, rfl⟩ := h.first f
    have hp : p < 3 := hp
    have e₁ : Making.step toy ⟨three, order three 7, p + 1, three.places 7, p, 1, fresh, [], none⟩ s (joined three) = .ok (.round
        ⟨three, order three 7, p + 1, three.places 7, p, 2, fresh, ones 384, none⟩ (fresh.take 48)) := by
      unfold Making.step
      rw [need_pos ⟨g, hs.2⟩, ok_bind, if_neg fun e => e rfl]
      simp only [if_true, Making.open, Order.digest, H_toy _ "toss", show joined three = ones 384 from rfl]
      rw [need_pos (by simp), ok_bind, need_pos (by rw [part_ones (by omega)]; rfl), ok_bind, pure_ok, Making.next]
    have e₂ : ∃ m' x r', Making.step toy ⟨three, order three 7, p + 1, three.places 7, p, 2, fresh, ones 384, none⟩ s (ones 144) =
        .ok (.round m' x) ∧ m'.τ = three ∧ m'.order = order three 7 ∧ m'.round = 3 ∧ Running p m' r' := by
      unfold Making.step
      rw [need_pos ⟨g, hs.2⟩, ok_bind, if_neg fun e => e rfl]
      simp only [Making.derive]
      rw [if_neg (by decide), need_pos (by simp), ok_bind, opens_toy rfl (by decide), ok_bind, pure_ok]
      exact ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl, h.places, rfl, rfl, rfl, H_toy _ "pool" _ _, rfl, by rw [hs.1]; rfl, rfl⟩
    obtain ⟨m', x, r', e₂, t, o, n, h'⟩ := e₂
    obtain ⟨bs, a, w, l, k⟩ := layers ⟨g, hs.2⟩ row₁.program.layers h' (by omega) (by omega)
    exact ⟨ones 144 :: bs, a, .cons e₁ rfl rfl (.cons e₂ t o w), List.forall_mem_cons.2 ⟨by simp [Brief], l⟩, k⟩
  · have hp : p < 4 := by rcases τ.width_cases with e | e <;> [exact absurd e.1 f; omega]
    have e₁ : ∃ a, Making.step toy ⟨τ, order τ S, p + 1, τ.places S, p, 1, fresh, [], none⟩ s (joined τ) = .ok (.kept a) ∧
        Fresh τ S p a := by
      unfold Making.step
      rw [need_pos ⟨g, hs.2⟩, ok_bind, if_pos (show (order τ S).form ≠ .three from f), Making.join, joined, if_neg f,
        need_pos (by simp), ok_bind, need_pos (by
          show part (List.replicate 192 1) (48 * p) 48 = fresh.take 48
          rw [Fips204.part, List.drop_replicate, List.take_replicate, min_eq_left (by omega)]; rfl), ok_bind, pure_ok]
      exact ⟨_, rfl, rfl, rfl, H_toy _ "pool" _ _, rfl, h.places, rfl, rfl, rfl, rfl, rfl, by simp [Making.pool, f], fun e => absurd e f⟩
    obtain ⟨a, e₁, k⟩ := e₁
    exact ⟨[], a, e₁, by simp, k⟩
end Refine.Ogive.Witness
