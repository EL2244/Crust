import MoulinMajority.Adaptive.Proof.SaneBase
import MoulinMajority.Adaptive.Static.Proof.Packed.RedrawMoved
import MoulinMajority.Adaptive.Static.Proof.Packed.ShapeAll
import MoulinMajority.Adaptive.Static.Proof.Packed.UpAfter
import MoulinMajority.Adaptive.Static.Proof.Simulation.FrontPass
import MoulinMajority.Adaptive.Static.Proof.Simulation.TruthAlg
/-! # Points on polynomials, read at two sets of fallen parties -/
noncomputable section
namespace MoulinMajority.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {F D : Finset (Party G)} {t : Task G} {d : Transcript G} {j : Party G} {b : Bool}

section
variable [Bad] {V : Type} [AddCommGroup V] [Module Twin V] {v : Party G → Vals} {c : ℕ → Vals}
theorem through_on (hG : G.Ok) {s : Finset (Party G)} {ρ f : ℕ} (hs : s ⊆ G.members ρ) (hf : f + 1 ≤ #s) {v : Party G → V} {c : ℕ → V}
    (h : ∀ j ∈ s, v j = curve f c (G.point j)) (e : ℕ) : through G.point s v e = curve f c e := by
  rw [← through_curve ((point_injOn hG ρ).mono (coe_subset.2 hs)) (fun j _ => (point_le hG j).2) hf c e]
  exact sum_congr rfl fun j hj => by rw [h j hj]
/-- Points that fit the degree give their polynomial. -/
theorem core_curve (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) (h : ∀ j ∈ t.holders b, j ∉ G.corrupt → v j = curve t.f c (G.point j)) (e : ℕ) :
    through G.point (t.core b) v e = curve t.f c e :=
  through_on hG ((core_sub t b).trans (sdiff_subset.trans ((seats_subset_old hn b).trans (old_subset ht))))
    (by rw [core_card hG ht, degree_of ht b (.inr hn)]) (fun j hj => have m := mem_sdiff.1 (core_sub t b hj); h j (List.mem_toFinset.1 m.1) m.2) e
theorem Packed.core_curve (ht : Packed.Ok t) {n : ℕ × ℕ}
    (h : ∀ j ∈ Packed.holders t b, j ∉ G.corrupt → cut n (v j) = curve (Packed.degree t b) c (G.point j)) (e : ℕ) :
    cut n (through G.point (Packed.core t b) v e) = curve (Packed.degree t b) c e := by
  have k := Packed.core_facts ht b
  rw [← through_cut]
  exact through_on ht.setup (k.1.trans (sdiff_subset.trans ((Packed.seats_sub b).trans (old_subset ht.task)))) k.2.ge
    (fun j hj => have m := mem_sdiff.1 (k.1 hj); h j (List.mem_toFinset.1 m.1) m.2) e
theorem secretOf_curve (hG : G.Ok) (ht : t.Ok) {v : Party G → OutputShares} {c : ℕ → OutputShares}
    (h : ∀ j ∈ t.signers \ G.corrupt, v j = curve t.f c (G.point j)) : secretOf t.parties t.f v = curve t.f c 0 := by
  have ok := ht.after hG
  have h1 := card_sdiff_add_card_inter t.afterCommit.parties G.corrupt
  have h2 := f_bounds hG ok
  have h3 := corrupt_le hG ok
  simp only [Task.after_old, Task.after_f] at h1 h2 h3
  rw [← total_keepers hG ht, total_eq]
  exact through_on hG ((coreOf_subset _ _).trans (sdiff_subset.trans (t.keepers_subset.trans (old_subset ht))))
    (coreOf_card (by omega)).ge (fun j hj => h j (coreOf_subset _ _ hj)) 0
end
/-- The part modulo P of the vector is 0 from place n on. -/
def StopsAt (n : ℕ) (v : Vals) : Prop := ∀ k, n ≤ k → (v k).1 = 0
theorem StopsAt.cut {n m : ℕ} {v : Vals} (h : StopsAt n v) (k : ℕ) : (cut (n, m) v k).1 = (v k).1 := by
  simp only [MoulinMajority.cut]; split_ifs with e
  · rfl
  · exact (h k (by omega)).symm
theorem StopsAt.through {n : ℕ} {v : Party G → Vals} (h : ∀ j, StopsAt n (v j)) (s : Finset (Party G)) (e : ℕ) : StopsAt n (through G.point s v e) := fun k hk => by
  simp only [MoulinMajority.through, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_sum, Prod.fst_mul]
  exact sum_eq_zero fun j _ => by rw [h j k hk, mul_zero]
theorem Packed.points_ends (o : PartyState G) : StopsAt (Packed.place t b 11) (Packed.points t j o b) := fun k hk => by
  unfold Packed.points; split_ifs
  · simp only [cut]; rw [if_neg (by omega)]
  · rfl

section
variable [Bad] (P : Plan) (d : Transcript G) (x : Bool → Party G → Vals) (E : Finset (Party G))
/-- What `World.Sound` asks of the points of a key generation or a plain batch. -/
def Plan.SoundOn : Prop := (∀ b, ∃ c, ∀ j ∈ d.task.holders b, j ∉ G.corrupt → x b j = curve d.task.f c (G.point j)) ∧
  ∀ y ∈ P.trace d, Met (fun b n => (through G.point (d.task.core b) (x b) 0 n).1) y.2.1
/-- The points of the parties of E lie on the polynomials through the points of the parties that count as honest. -/
def Transcript.Along : Prop := ∀ b, ∀ j ∈ d.task.holders b, j ∈ E → x b j = through G.point (d.task.core b) (x b) (G.point j)
/-- The same in a packed batch, on the places that the degree test reads. -/
def Packed.Along : Prop := ∀ b, ∀ j ∈ Packed.holders d.task b, j ∈ E → let n := (Packed.place d.task b 11, (Packed.count d.task b).2 - 16)
  cut n (x b j) = cut n (through G.point (Packed.core d.task b) (x b) (G.point j))
end

variable (fit : G.Fit) (bears : G.Bears D) (s : F ⊆ D) {x : Bool → Party G → Vals}
include fit bears s
section
variable (ht : d.task.Ok) (hn : d.task.receivers = ∅)
include ht hn
theorem through_core_eq {v : Party G → Vals} (h : ∃ c, ∀ j ∈ d.task.holders b, j ∉ F → v j = curve d.task.f c (G.point j)) (e : ℕ) :
    through G.point (@Task.core (Bad.of D) G d.task b) v e = through G.point (@Task.core (Bad.of F) G d.task b) v e := by
  obtain ⟨c, h⟩ := h
  rw [@core_curve G _ _ (Bad.of D) _ c (fit.ok bears) ht hn fun j hj hD => h j hj fun hF => hD (by simpa using s hF),
    @core_curve G _ _ (Bad.of F) _ c (fit.ok (bears.mono s)) ht hn fun j hj hF => h j hj (by simpa using hF)]
theorem Plan.soundOn_iff (P : Plan) : @Plan.SoundOn G (Bad.of F) P d x ↔
    @Plan.SoundOn G (Bad.of D) P d x ∧ @Transcript.Along G (Bad.of D) d x (D \ F) := by
  have key (h : ∀ b, ∃ c, ∀ j ∈ d.task.holders b, j ∉ F → x b j = curve d.task.f c (G.point j)) :
      (fun b n => (through G.point (@Task.core (Bad.of D) G d.task b) (x b) 0 n).1) =
        fun b n => (through G.point (@Task.core (Bad.of F) G d.task b) (x b) 0 n).1 := by
    funext b n; rw [through_core_eq fit bears s ht hn (h b)]
  simp only [Plan.SoundOn, Transcript.Along, corrupt_of]
  constructor
  · rintro ⟨h, met⟩
    refine ⟨⟨fun b => (h b).imp fun c hc j hj hD => hc j hj fun hF => hD (s hF), by rw [key h]; exact met⟩, fun b j hj hE => ?_⟩
    obtain ⟨c, hc⟩ := h b
    rw [@core_curve G _ _ (Bad.of D) _ c (fit.ok bears) ht hn fun j hj hD => hc j hj fun hF => hD (by simpa using s hF), hc j hj (mem_sdiff.1 hE).2]
  · rintro ⟨⟨h, met⟩, along⟩
    have h' (b) : ∃ c, ∀ j ∈ d.task.holders b, j ∉ F → x b j = curve d.task.f c (G.point j) := (h b).imp fun c hc j hj hF => by
      by_cases hD : j ∈ D
      · rw [along b j hj (mem_sdiff.2 ⟨hD, hF⟩), @core_curve G _ _ (Bad.of D) _ c (fit.ok bears) ht hn fun j hj hD => hc j hj (by simpa using hD)]
      · exact hc j hj hD
    exact ⟨h', by rw [← key h']; exact met⟩
end
section
variable (ht : d.task.Ok) (hk : d.task.slots ≠ 0)
include ht hk
theorem Packed.through_core_eq {v : Party G → Vals} {n : ℕ × ℕ}
    (h : ∃ c, ∀ j ∈ Packed.holders d.task b, j ∉ F → cut n (v j) = curve (Packed.degree d.task b) c (G.point j)) (e : ℕ) :
    cut n (through G.point (@Packed.core (Bad.of D) G d.task b) v e) = cut n (through G.point (@Packed.core (Bad.of F) G d.task b) v e) := by
  obtain ⟨c, h⟩ := h
  rw [@Packed.core_curve G _ _ (Bad.of D) _ c (@Packed.Ok.mk (Bad.of D) G _ (fit.ok bears) ht hk) n fun j hj hD => h j hj fun hF => hD (by simpa using s hF),
    @Packed.core_curve G _ _ (Bad.of F) _ c (@Packed.Ok.mk (Bad.of F) G _ (fit.ok (bears.mono s)) ht hk) n fun j hj hF => h j hj (by simpa using hF)]
theorem Packed.values_eq (ends : ∀ b j, StopsAt (Packed.place d.task b 11) (x b j)) (h : ∀ b, ∃ c, ∀ j ∈ Packed.holders d.task b, j ∉ F →
      cut (Packed.place d.task b 11, (Packed.count d.task b).2 - 16) (x b j) = curve (Packed.degree d.task b) c (G.point j)) :
    @Packed.values (Bad.of D) G d.task x = @Packed.values (Bad.of F) G d.task x := by
  have one (b e k) : (through G.point (@Packed.core (Bad.of D) G d.task b) (x b) e k).1 = (through G.point (@Packed.core (Bad.of F) G d.task b) (x b) e k).1 := by
    rw [← (StopsAt.through (ends b) _ e).cut, Packed.through_core_eq fit bears s ht hk (h b), (StopsAt.through (ends b) _ e).cut]
  funext b n; simp only [Packed.values, one]
theorem Packed.sound_iff (ends : ∀ b j, StopsAt (Packed.place d.task b 11) (x b j)) : @Packed.Sound (Bad.of F) G d x ↔
    @Packed.Sound (Bad.of D) G d x ∧ @Packed.Along G (Bad.of D) d x (D \ F) := by
  have key := Packed.values_eq fit bears s ht hk ends
  have ok := @Packed.Ok.mk (Bad.of D) G _ (fit.ok bears) ht hk
  simp only [Packed.Sound, Packed.Along, corrupt_of]
  constructor
  · rintro ⟨h, met⟩
    refine ⟨⟨fun b => (h b).imp fun c hc j hj hD => hc j hj fun hF => hD (s hF), by rw [key h]; exact met⟩, fun b j hj hE => ?_⟩
    obtain ⟨c, hc⟩ := h b
    rw [@Packed.core_curve G _ _ (Bad.of D) _ c ok _ fun j hj hD => hc j hj fun hF => hD (by simpa using s hF), hc j hj (mem_sdiff.1 hE).2]
  · rintro ⟨⟨h, met⟩, along⟩
    have h' (b) : ∃ c, ∀ j ∈ Packed.holders d.task b, j ∉ F →
        cut (Packed.place d.task b 11, (Packed.count d.task b).2 - 16) (x b j) = curve (Packed.degree d.task b) c (G.point j) := (h b).imp fun c hc j hj hF => by
      by_cases hD : j ∈ D
      · rw [along b j hj (mem_sdiff.2 ⟨hD, hF⟩), @Packed.core_curve G _ _ (Bad.of D) _ c ok _ fun j hj hD => hc j hj (by simpa using hD)]
      · exact hc j hj hD
    exact ⟨h', by rw [← key h']; exact met⟩
end
end MoulinMajority.Adaptive
