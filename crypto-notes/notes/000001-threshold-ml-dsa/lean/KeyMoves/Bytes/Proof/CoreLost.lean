import KeyMoves.Bytes.Proof.Joint
import KeyMoves.Bytes.Proof.RelUp
import KeyMoves.Proof.Kept

/-! # A state on bytes that reads as a state of the table game has not lost the key -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T}

/-- The premises of the claim on loss hold, and the claim fails. -/
def Lost (F : Frame T) (P : Public) (st : State (On T)) : Prop :=
  ∃ σ G, st.gens σ = some G ∧ G.first.setting = σ ∧ G.first.Ok F.design ∧ (∀ K ∈ voters G.first (st.chain σ), K.setting = σ) ∧
    (∀ K, K = G.first ∨ (σ, K) ∈ st.past.triggers → #(K.all.filter fun j => ¬ Sound P st F K j) ≤ K.f) ∧
    ¬ ∃ K, (K = G.first ∨ (σ, K) ∈ st.past.triggers ∧ K ∈ voters G.first (st.chain σ)) ∧
      (∀ j, ∀ p ∈ owner P F K j, Sound P st F K j → (st.place p).gone = false) ∧ ∃ R Q, Q ⊆ K.all ∧ K.f + 1 ≤ #Q ∧ ∀ j ∈ Q, Sound P st F K j ∧
        ∃ p ∈ owner P F K j, ∃ v, (st.place p).seat = some (K, j) ∧ (st.place p).Holds R G.key v
theorem voters_read (G : Scene F) (K : Com (On T)) (l : List (Block (On T))) : voters (G.com K) (l.map G.block) = (voters K l).map G.com := by
  induction l generalizing K with
  | nil => rfl
  | cons b l ih => cases b <;> exact congrArg _ (ih _)

namespace Case
variable {X : Case F} {b : Book F} {s s' : State (On T)} {K : Com (On T)} {j p : ℕ}
theorem Rel.seat (h : X.Rel b s s') : (s'.place p).seat = some (X.G.com K, j) ↔ (s.place p).seat = some (K, j) := by
  rw [(h.place p).seat]
  rcases (s.place p).seat with _ | ⟨K', j'⟩ <;> simp [X.G.com_inj.eq_iff]
theorem Rel.sound (h : X.Rel b s s') : KeyMoves.Sound X.G.D s' (X.G.com K) j ↔ Bytes.Sound X.G.P s F K j := by
  have seat (p) : (∀ y ∈ (s'.place p).seat, y = (X.G.com K, j)) ↔ ∀ y ∈ (s.place p).seat, y = (K, j) := by
    rw [(h.place p).seat]
    rcases (s.place p).seat with _ | ⟨K', j'⟩ <;> simp [X.G.com_inj.eq_iff]
  constructor
  · rintro ⟨⟨p, q⟩, a, eq, c, d, e, g⟩
    obtain rfl : p = q := eq
    exact ⟨⟨p, by simpa using c⟩, X.G.owner_iff.2 a, d, (seat p).1 e, h.lost ▸ g⟩
  · rintro ⟨p, a, d, e, g⟩
    exact ⟨(p, p), X.G.owner_iff.1 a, rfl, by simp, d, (seat p).2 e, h.lost ▸ g⟩
theorem Rel.held (h : X.Rel b s s') {R g v} (e : (s'.place p).Holds R g v) : ∃ d, X.Name b d R := by
  rcases e with ⟨_, -, -, row, e, -⟩ | e
  · obtain ⟨y, -, a⟩ := forall₂_right (h.place p).rows (mem_of_lookup e); exact ⟨_, a.1⟩
  · exact (h.place p).firsts.right R (by rw [e]; rfl)
theorem Rel.holds (h : X.Rel b s s') (f : X.Fine b) {d R g v} (n : X.Name b d R) (e : (s'.place p).Holds R g v) : (s.place p).Holds d g v := by
  rcases e with ⟨G', a, rfl, row, e, rfl⟩ | e
  · have c := (h.place p).gen; have r := lookup_rel (h.place p).rows f n
    rw [Option.mem_def.1 a] at c; rw [Option.mem_def.1 e] at r
    generalize eg : (s.place p).gen = x, er : (s.place p).rows.lookup d = y at c r
    cases c with | some c => cases r with | some r => exact .inl ⟨_, eg, by rw [← c b le_rfl f]; rfl, _, er, r.1.symm⟩
  · have r := (h.place p).firsts.rel d R n
    rw [e] at r
    generalize er : (s.place p).firsts d = y at r
    cases r with | some r => exact .inr (r ▸ er)
theorem Base.not_lost {C k u tr} (h : X.Base C k u s s' tr) : ¬ Lost F X.G.P s := by
  rintro ⟨σ, G, gens, first, ok, votes, few, no⟩
  have f : X.Fine u.book := ⟨h.good, h.wf.fit⟩
  have g := h.rel.gens σ
  rw [gens] at g
  generalize e : s'.gens σ = x at g
  cases g with | some g =>
  cases (g _ le_rfl f).symm
  have back {K'} (a : K' = X.G.com G.first ∨ (σ, K') ∈ s'.past.triggers) : ∃ K, K' = X.G.com K ∧ (K = G.first ∨ (σ, K) ∈ s.past.triggers) := by
    rcases a with a | a
    · exact ⟨_, a, .inl rfl⟩
    · obtain ⟨y, m, c⟩ := List.mem_map.1 (h.rel.triggers ▸ a); cases c; exact ⟨_, rfl, .inr m⟩
  have vote : voters (X.G.com G.first) (s'.chain σ) = _ := (h.rel.chain σ ▸ voters_read ..)
  obtain ⟨K', a, c, R, Q, sub, size, all⟩ := h.trace.notLost X.G.H_inj e first (X.G.com_ok.2 ok)
    (fun K a => by obtain ⟨K, m, rfl⟩ := List.mem_map.1 (vote ▸ a); exact votes K m)
    fun K a => by obtain ⟨K, rfl, m⟩ := back a; simpa only [Scene.com_all, Scene.com_f, h.rel.sound] using few K m
  obtain ⟨K, rfl, a'⟩ := back (a.imp_right And.left)
  obtain ⟨j₀, m⟩ := card_pos.1 (show 0 < #Q by omega)
  obtain ⟨d, name⟩ : ∃ d, X.Name u.book d R := let ⟨_, _, _, _, _, e⟩ := all j₀ m; h.rel.held e
  refine no ⟨K, ?_, fun j p o sound => (h.rel.place p).gone ▸ c j p (X.G.owner_iff.1 o) (h.rel.sound.2 sound), d, Q, by simpa using sub, by simpa using size,
    fun j m => ?_⟩
  · rcases a with a | a
    · exact .inl (X.G.com_inj a)
    · obtain ⟨K₁, v, e⟩ := List.mem_map.1 (vote ▸ a.2); cases X.G.com_inj e
      exact a'.imp_right fun t => ⟨t, v⟩
  · obtain ⟨sound, p, v, line, seat, holds⟩ := all j m
    obtain ⟨q, o, rest⟩ := h.rel.sound.1 sound
    cases (X.G.owner_iff.1 o).symm.trans line
    exact ⟨⟨q, o, rest⟩, q, o, v, h.rel.seat.1 seat, h.rel.holds f name holds⟩
end Case

end KeyMoves.Bytes
