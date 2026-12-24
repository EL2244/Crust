import HelpedWhiteout.Proof.PoolGood
import ShortLived.Proof.Ledger
import Common.Tools.Ring
/-! # The relation between the sums of true nonces and the game on nonces -/
noncomputable section
namespace HelpedWhiteout.Sessions.Pool
open Common Common.Hop Classical Finset Function
variable {G : Setting} {A : Mat} {L L' : Log G} {K K' : Kept G} {k : Nonces.Count Place} {Y : Place → Pair} {π : Place} {i : Party G}

/-- The parties that have lent or bound at the place. -/
def seen (L : Log G) (π : Place) : Finset (Party G) :=
  univ.filter fun j => (π.1, π.2, j) ∈ L.lent ∨ ∃ β, ∃ rq : Request G, (rq.rid, rq.k) = π ∧ (j, β, rq) ∈ L.bound
/-- The record grows by a step of `i` at the place `π`. -/
def Grows (L L' : Log G) (π : Place) (i : Party G) : Prop :=
  (∀ rq, L.Complete rq → L'.Complete rq) ∧ ∀ π', ∀ j ∈ seen L' π', j ∈ seen L π' ∨ π' = π ∧ j = i
theorem grows_lent (a : L'.lent = (π.1, π.2, i) :: L.lent) (b : L'.bound = L.bound) : Grows L L' π i := by
  refine ⟨fun rq c => by unfold Log.Complete at c ⊢; rwa [b], fun π' j m => ?_⟩
  simp only [seen, mem_filter, mem_univ, true_and, a, b, List.mem_cons, Prod.mk.injEq] at m ⊢
  rcases m with (⟨x, y, z⟩ | m) | m
  exacts [.inr ⟨Prod.ext x y, z⟩, .inl (.inl m), .inl (.inr m)]
theorem grows_bound {β} {rq : Request G} (a : L'.lent = L.lent) (b : L'.bound = (i, β, rq) :: L.bound) :
    Grows L L' (rq.rid, rq.k) i := by
  refine ⟨fun rq c => complete_cons c b, fun π' j m => ?_⟩
  simp only [seen, mem_filter, mem_univ, true_and, a, b, List.mem_cons] at m ⊢
  rcases m with m | ⟨β', rq', x, m | m⟩
  · exact .inl (.inl m)
  · cases m; exact .inr ⟨x.symm, rfl⟩
  · exact .inl (.inr ⟨β', rq', x, m⟩)
theorem Grows.opened (g : Grows L L' π i) {π'} (n : ¬ Closed L' π') : ¬ Closed L π' := fun ⟨rq, a, b⟩ => n ⟨rq, a, g.1 rq b⟩
theorem Grows.other (g : Grows L L' π i) {π'} (n : π' ≠ π) : #(seen L' π') ≤ #(seen L π') :=
  card_le_card fun j m => (g.2 π' j m).resolve_right fun c => n c.1
theorem Grows.here (g : Grows L L' π i) : #(seen L' π) ≤ #(seen L π) + 1 :=
  (card_le_card fun j m => mem_insert.2 ((g.2 π j m).symm.imp_left (·.2))).trans (card_insert_le i _)
/-- At a last binding all other honest makers have lent or bound. -/
theorem seen_last {β} {rq : Request G} (f : L.Fits β) (hC : #G.C ≤ G.f) (a : ∀ j ∈ (β.M \ β.S) \ G.C, (rq.rid, rq.k, j) ∈ L.lent)
    (b : ∀ j ∈ (β.S \ G.C).erase i, (j, β, rq) ∈ L.bound) : G.m - G.f ≤ #(seen L (rq.rid, rq.k)) + 1 := by
  have : β.M \ G.C ⊆ insert i (seen L (rq.rid, rq.k)) := fun j m => by
    by_cases e : j = i
    · exact mem_insert.2 (.inl e)
    refine mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, ?_⟩)
    obtain ⟨m1, m2⟩ := mem_sdiff.1 m
    by_cases s : j ∈ β.S
    · exact .inr ⟨β, rq, rfl, b j (mem_erase.2 ⟨e, mem_sdiff.2 ⟨s, m2⟩⟩)⟩
    · exact .inl (a j (mem_sdiff.2 ⟨mem_sdiff.2 ⟨m1, s⟩, m2⟩))
  have := (card_le_card this).trans (card_insert_le ..)
  have := le_card_sdiff G.C β.M
  have := f.1
  omega

def charge (K : Kept G) (rq : Request G) (j : Fin 128) : ℕ :=
  (K.hint rq).elim 0 fun h => if h.1 = 0 then 0 else ShortLived.charge h.1 j
/-- No hint was refused. Before its last binding a place has the image of its sum and a count of all that have shown. The weight that
is spent is within the charges of the hints. -/
structure Match (A : Mat) (L : Log G) (K : Kept G) (k : Nonces.Count Place) (Y : Place → Pair) : Prop where
  alive : ¬ K.dead
  early : ∀ π, ¬ Closed L π → K.early π = image A (Y π) ∧ #(seen L π) ≤ k.off π
  spent : ∃ F : Finset (Request G), (∀ rq ∈ F, K.hint rq ≠ none) ∧
    ∀ j, k.spent j * (2 ^ 32 * (G.m - G.f : ℕ)) ≤ (∑ rq ∈ F, charge K rq j : ℕ)
theorem Match.empty : Match (G := G) A .empty .empty .empty 0 :=
  ⟨id, fun _ _ => ⟨(image_zero A).symm, by simp [seen, Log.empty]⟩, ∅, by simp, fun _ => by simp [Nonces.Count.empty]⟩
theorem Match.same (m : Match A L K k Y) (a : L'.lent = L.lent) (b : L'.bound = L.bound) (d : K'.dead = K.dead) (e : K'.early = K.early)
    (h : K'.hint = K.hint) : Match A L' K' k Y := by
  refine ⟨d ▸ m.alive, fun π n => ?_, by unfold charge; rw [h]; exact m.spent⟩
  unfold Closed Log.Complete at n
  unfold seen
  rw [b] at n; rw [a, b, e]; exact m.early π n
theorem Match.more (m : Match A L K k Y) (g : Grows L L' π i) {y} (d : K'.dead = K.dead)
    (e : K'.early = update K.early π (K.early π + Common.image A y)) (h : K'.hint = K.hint) :
    Match A L' K' (k.more π) (update Y π (Y π + y)) := by
  refine ⟨d ▸ m.alive, fun π' n => ?_, by unfold charge; rw [h]; exact m.spent⟩
  obtain ⟨a, b⟩ := m.early π' (g.opened n)
  by_cases c : π' = π
  · subst c
    simp only [e, update_self, Nonces.Count.more, Common.image_add, a, true_and]
    exact g.here.trans (Nat.succ_le_succ b)
  · simp only [e, update_apply, if_neg c, Nonces.Count.more, a, true_and]
    exact (g.other c).trans b
/-- The weight of a hint on `m - f` or more nonces is within its charge. -/
theorem cost_le (o : Out) (h : G.m - G.f ≤ k.off π + 1) (j : Fin 128) : let c := clip (G := G) (sampleInBall o)
    k.cost π c j * (2 ^ 32 * (G.m - G.f : ℕ)) ≤ ((if c = 0 then 0 else ShortLived.charge c j : ℕ) : ℝ) := by
  intro c
  by_cases z : c = 0
  · simp [z, Nonces.Count.cost, ShortLived.atRoot]
  have e : c = sampleInBall o := by
    simp only [c, clip] at z ⊢
    split_ifs at z ⊢ with p
    exacts [rfl, (z rfl).elim]
  rw [if_neg z, e]
  refine le_trans ?_ (ShortLived.chargeBounds o j).1
  have h' : ((G.m - G.f : ℕ) : ℝ) ≤ k.off π + 1 := by exact_mod_cast h
  have n := Complex.normSq_nonneg (ShortLived.atRoot (sampleInBall o) j)
  rw [Nonces.Count.cost, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h' n]
variable {rq : Request G} {o : Out} {v : Share G} (m : Match A L K k Y) (n : K.hint rq = none) (off : G.m - G.f ≤ k.off π + 1)
  (h : K'.hint = update K.hint rq (some (clip (G := G) (sampleInBall o), v)))
include m n off h
theorem Match.paid : ∃ F : Finset (Request G), (∀ rq ∈ F, K'.hint rq ≠ none) ∧ ∀ j,
    (k.spent j + k.cost π (clip (G := G) (sampleInBall o)) j) * (2 ^ 32 * (G.m - G.f : ℕ)) ≤ (∑ rq ∈ F, charge K' rq j : ℕ) := by
  obtain ⟨F, a, b⟩ := m.spent
  have new : rq ∉ F := fun c => a rq c n
  have old (x) (c : x ∈ F) : K'.hint x = K.hint x := by rw [h, update_of_ne fun e : x = rq => new (e ▸ c)]
  refine ⟨insert rq F, fun x c => ?_, fun j => ?_⟩
  · rcases mem_insert.1 c with rfl | c
    · simp [h]
    · rw [old x c]; exact a x c
  · rw [sum_insert new, sum_congr rfl (g := fun x => charge K x j) fun x c => by rw [charge, old x c]; rfl, add_mul, add_comm,
      Nat.cast_add]
    refine add_le_add (le_of_le_of_eq (cost_le o off j) ?_) (b j)
    rw [charge, h, update_self]; rfl
/-- A hint that keeps the charges within the limit fits the budget. -/
theorem Match.takes (pos : G.f < G.m) (s : K'.Spent) : k.Takes G.row π (clip (G := G) (sampleInBall o)) := fun j => by
  obtain ⟨F, -, b⟩ := m.paid n off h
  have c : ((∑ rq ∈ F, charge K' rq j : ℕ) : ℝ) ≤ ((G.m - G.f) * G.B * 2 ^ 32 : ℕ) := Nat.cast_le.2 (s j F)
  have p : (0 : ℝ) < (G.m - G.f : ℕ) := Nat.cast_pos.2 (Nat.sub_pos_of_lt pos)
  refine le_of_mul_le_mul_right (((b j).trans c).trans_eq ?_) (by positivity : (0 : ℝ) < 2 ^ 32 * (G.m - G.f : ℕ))
  simp only [Setting.row]; push_cast; ring
theorem Match.last (g : Grows L L' π i) (c : Closed L' π) (d : ¬ K'.dead) (e : K'.early = K.early) :
    Match A L' K' (k.paid π (clip (G := G) (sampleInBall o))) (update Y π 0) := by
  refine ⟨d, fun π' x => ?_, m.paid n off h⟩
  obtain ⟨a, b⟩ := m.early π' (g.opened x)
  have c : π' ≠ π := fun e => x (e ▸ c)
  simp only [e, update_apply, if_neg c, Nonces.Count.paid, a, true_and]
  exact (g.other c).trans b
end HelpedWhiteout.Sessions.Pool
