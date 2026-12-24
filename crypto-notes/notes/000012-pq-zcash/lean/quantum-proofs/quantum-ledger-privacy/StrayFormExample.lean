import StrayForm
import QuantumLedger.TreeWordToy
/-! Non-vacuity of stray_form_outcomes: a deposit, then a spend of its change; notes of all three kinds, a closed plan, a term. -/
open Classical
namespace BindingLedger.Toy
open Par Tm
def o0 : P.Opening := A.op n0
def N0 : P.Note := ⟨o0.op, o0.a, o0.j, o0.y, .full o0 0⟩
def opS : P.Op := ⟨(1, z 98, 1), 1, 0⟩
def N1 : P.Note := ⟨opS, 1, 0, fun _ => z 99, .shut⟩
def opH : P.Op := ⟨P.mkOw (z 97) (P.tg .nk 3) 4, P.tg .cv (P.rv 4), P.msk 5 (P.rv 4)⟩
def N2 : P.Note := ⟨opH, 1, 0, P.yf 3 4 (P.com opH 1 0), .half (z 97) 3 4 5⟩
def u0 : P.Item := (⟨0, f0⟩, q0)
def u1 : P.Item := (⟨8, f1⟩, q1)
def B0 : Pb Tm P.Hd P.S := (1, (0, 0, 0), [z 96, z 96])
/-- A closed plan, not released. -/
def π0 : P.Gp := ⟨1, { f0.sd with a := P.bits (hh (.na B0 opS.ow 1 (some 7) 2)) }, B0, opS.ow, 1, fun _ => some N1, fun _ _ => z 99, none⟩
/-- The open plan of the spend. -/
def π1 : P.Gp := ⟨0, f1.sd, q1.B, (q1.out 0).ow, (q1.out 0).tv, fun i => if i = 1 then some N0 else none, fun _ => o0.y,
  some ⟨63, P.rv (r1.rcm0 A), 4, 2, 9⟩⟩
/-- g = false: π1 is no plan, so the spend is a stray. g = true: it is a release of π1. -/
def G (g : Bool) : P.Game := ⟨[z 99, z 97], [N0, N1, N2], if g then [π0, π1] else [π0], [(opS, 1, 0)],
  fun u => if g ∧ u.1.t = 8 then some π1 else none⟩
theorem ins1 {i n} (h : π1.ins i = some n) : i = 1 ∧ n = N0 := by
  simp only [π1] at h; split_ifs at h with e; exact ⟨e, (Option.some.inj h).symm⟩
theorem memp {g π} (h : π ∈ (G g).plans) : π = π0 ∨ π = π1 := by cases g <;> simp_all [G]
theorem memn {g n} (h : n ∈ (G g).notes) : n = N0 ∨ n = N1 ∨ n = N2 := by simpa [G] using h
theorem ns {C : List P.Cl} (h : ∀ x ∈ C.map hh, ∀ y ∈ C.map hh, P.bits x = P.bits y → x = y) : NS P C :=
  fun _ ha _ hb e => hh_inj (h _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb) e)
theorem odd (r : ℕ) : 1 ≠ 2 * r := by omega
theorem toyStray (g : Bool) : ∃ C C1, Clear V C C1 ∧ P.Bind ∧ (G g).Ok V ∧ (G g).wide ⊆ C ∧ (G g).short ⊆ C1 ∧ u1 ∈ V.items ∧
    (∀ u ∈ V.items, u.1.t ≤ u1.1.t) ∧ Differ V u1.1.t ∧ ¬ (G g).Seed ∧ ¬ (G g).Fls V u1 ∧
    (if g then (G g).rel u1 = some π1 else (G g).Fault V u1) ∧ ∀ d < 2, ∀ i < 2, ∀ f < 4, ¬ (G g).Hit V u1 d i f N1 ∧ ¬ (G g).Hit V u1 d i f N2 := by
  obtain ⟨b, cl, nc, nf, ng, sh, -⟩ := toyA
  obtain ⟨Ω, E⟩ := View.ex b cl nc nf
  have h1 : u1 ∈ V.items := by simp [V, u1]
  have ho : o0 ∈ V.named := by simp [V, o0]
  refine ⟨V.wide ++ (G g).wide, V.short ++ (G g).short, ⟨cl, fun _ _ _ _ e => hh_inj e, ns (by cases g <;> decide +kernel),
    List.subset_append_left _ _, List.subset_append_left _ _⟩, b, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    List.subset_append_right _ _, List.subset_append_right _ _, h1, ?_, E.differ _, ?_, fun c => nf ⟨u1, h1, c.2⟩, ?_, ?_⟩
  · intro n hn k f; rcases memn hn with rfl | rfl | rfl <;> cases k; exact List.mem_cons_self
  · intro n hn _ _ _ _ k; rcases memn hn with rfl | rfl | rfl <;> cases k
    exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl, by decide, by decide⟩
  · intro n hn o b k; rcases memn hn with rfl | rfl | rfl <;> cases k; exact ⟨rfl, rfl, rfl, rfl, cl.fits _ ho, rfl⟩
  · intro n hn n' hn' e
    rcases memn hn with rfl | rfl | rfl <;> rcases memn hn' with rfl | rfl | rfl <;> first | rfl | exact absurd e (by decide +kernel)
  · intro π h; rcases memp h with rfl | rfl; exacts [rfl, (cl.tie u1 h1).a]
  · intro π h π' h' e
    rcases memp h with rfl | rfl <;> rcases memp h' with rfl | rfl <;> first | rfl | exact absurd e (by decide +kernel)
  · intro π h i n e; rcases memp h with rfl | rfl
    · cases e; simp [G]
    · rw [(ins1 e).2]; simp [G]
  · intro π h e i f; rcases memp h with rfl | rfl <;> cases e; exact List.mem_cons_self
  · intro π h d e; rcases memp h with rfl | rfl <;> cases e
    exact ⟨by decide +kernel, by decide +kernel, by decide, by decide, by decide, fun i n e => ⟨o0, 0, by rw [(ins1 e).2]; rfl⟩⟩
  · intro u hu π e
    simp only [G] at e
    split_ifs at e with c
    cases e
    obtain rfl : u = u1 := by
      simp only [V, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact absurd c.2 (by decide)
      · rfl
    refine ⟨by simp [G, c.1], rfl, fun i _ n e => ?_, fun h => absurd (h 1 (by decide)) (by simp [π1]), fun i n hn s => ?_⟩
    · obtain ⟨rfl, rfl⟩ := ins1 e
      obtain ⟨z, hz, e, s⟩ := E.shown h1 ho sh (a := none) (m := false) fun f => ng false ⟨u1, h1, 1, o0, ho, none, by simp, f⟩
      obtain rfl : z = (u0, 0) := E.cm_inj hz (mem_leaves.mpr ⟨by simp [V, u0], by decide⟩) (e.trans (by decide +kernel))
      exact ⟨_, hz, by decide, e, s⟩
    · obtain ⟨d, f, hf, ⟨hi, -⟩, e⟩ := s
      have e' : f1.nf0 i = P.name (n.y f) ∨ f1.nf1 i = P.name (n.y f) := by
        unfold Form.nf at e; split_ifs at e; exacts [.inl e, .inr e]
      rcases memn hn with rfl | rfl | rfl
      · obtain rfl : i = 1 := (by decide +kernel : ∀ i < 2, ∀ f < 4, f1.nf0 i = P.name (N0.y f) ∨ f1.nf1 i = P.name (N0.y f) → i = 1)
          i hi f hf e'
        rfl
      · exact absurd e' ((by decide +kernel : ∀ i < 2, ∀ f < 4, ¬ (f1.nf0 i = P.name (N1.y f) ∨ f1.nf1 i = P.name (N1.y f))) i hi f hf)
      · exact absurd e' ((by decide +kernel : ∀ i < 2, ∀ f < 4, ¬ (f1.nf0 i = P.name (N2.y f) ∨ f1.nf1 i = P.name (N2.y f))) i hi f hf)
  · simp only [V, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl) <;> decide
  · rintro (⟨π, h, e, θ, q⟩ | ⟨t, h, r, q⟩)
    · rcases memp h with rfl | rfl <;> cases e
      exact odd θ q
    · obtain rfl := List.mem_singleton.mp h
      exact odd r q
  · cases g
    · exact ⟨rfl, .inr (.inl ⟨N0, by simp [G], 1, ⟨0, 1, by decide, ⟨by decide, by decide⟩, by decide +kernel⟩,
        fun ⟨_, h, _, e, _⟩ => by rw [List.mem_singleton.mp h] at e; cases e⟩)⟩
    · rfl
  · refine fun d hd i hi f hf => ⟨?_, ?_⟩
    · rintro (⟨-, -, e⟩ | ⟨_, _, _, _, k, -⟩ | ⟨_, _, k, -⟩)
      · exact (by decide +kernel : ∀ d < 2, ∀ i < 2, u1.2.y d i ≠ z 99) d hd i hi e
      · cases k
      · cases k
    · rintro (⟨k, -⟩ | ⟨_, _, _, _, k, -, -, -, -, -, e⟩ | ⟨_, _, k, -⟩) <;> cases k
      exact (by decide +kernel : ∀ d < 2, ∀ i < 2, ∀ f < 4, u1.2.y d i ≠ N2.y f) d hd i hi f hf e
end BindingLedger.Toy
#print axioms BindingLedger.Toy.toyStray
