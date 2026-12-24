import Adaptive.AlMute
/-! From refinement to the statement on shares in phases, under adaptive corruption. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX E2E.AS Fields MM Spec Classical Orc
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop}

theorem stand_len {σ τ α : Type} (s : State σ τ) (h : α → Nat) (l : List α) : (s.stand h l).length ≤ 128 :=
  Nat.le_trans (List.length_filter_le ..) (List.length_take_le ..)
theorem replies_within (x : Shade) {l} (h : l.length ≤ 128) : WithinA (fun _ => upA (replay (x.replies l))) 0 0 128 0 := fun _ =>
  have n : (x.replies l).length ≤ 128 := Nat.le_trans (List.length_filterMap_le ..) h
  have z : ∀ {c k}, (∀ a b x y z, c (.phase a b x y z) = 0) → Budget (RCmdA.cost c k) (upA (replay (x.replies l))) 0 := fun e =>
    budget_upA ((replay_budget e _).mono (by omega))
  ⟨z fun _ _ _ _ _ => rfl, z fun _ _ _ _ _ => rfl, budget_upA ((replay_budget (m := 1) (fun _ _ _ _ _ => rfl) _).mono (by omega)),
    z fun _ _ _ _ _ => rfl⟩
theorem endA_gives {β : Type} {Z E Ω pr} {fin : EndA K β} {T z b a z' b'} (g : Gives Ω (playA Z E T z b) ((a, z'), b')) (F) :
    (under Ω (endA Z E pr fin T z b)).E F = (under Ω (endA Z E pr fin (.ret a) z' b')).E F := by
  rw [endA, endA, under_bind, under_bind, gives_under g, playA_ret, under_ret]
theorem Adaptive.alignedA_of (hR : Refines code room Rep) (hB : Blind Rep) (hN : StmtCountA K) (hS : StmtStoreA K) (hF : StmtFit K) :
    AlignedA code (Adaptive.reduceA code room) := fun W A Z ν γ h => by
  have hK : ∀ e s x, Budget (fun _ => 1) ((codeMachine code).exec e s x) (2 ^ 31) := fun e s x =>
    let ⟨_, h1, h2⟩ := hR.cost_le e; (Lang.events_budget _ _ h2).mono h1
  have hq := h.2.2.1; have hn := h.2.2.2.1
  have f := hF codec _ Z.cap Z.n Z.k Z.r ν (by omega) (setsOf h.1) (advLate code room W A fun _ _ o x => .ret (x.replies (x.stand (·.1) o)))
  simp only [advLate_bind, upC_eq, checks_eq] at f
  rw [stepA_eq]
  refine below_of hS h.2.1 hn (fin := runfitA) (fun _ _ _ _ => trivial) (joined_last hR hB hN h (fun _ _ _ _ _ => ⟨beside_true, trivial⟩) _
    ((late_budget (over1 fun _ _ _ _ => ()) code _ A hR.cost_le h.2.2.2.2.1 h.2.2.2.2.2.1 _).bind (m := 2 ^ 31 * 128) fun r => budget_map
      ((answers_budget _ _ hK _).mono (Nat.mul_le_mul_left _ (stand_len ..))) _) (by omega) _ (fun _ _ _ _ => trivial)
    (fun _ o x E => have k := replies_within x (l := x.stand Prod.fst o) (stand_len ..) E
      ⟨k.1.mono (Nat.zero_le _), k.2.1.mono (Nat.zero_le _), k.2.2.1.mono (by decide), k.2.2.2.mono (Nat.zero_le _)⟩)
    fun E pad Ω o w t x h0 z b gs fs u v hE hp r _ _ _ => ?_) f
  refine Rat.le_trans (le_of_eq' (gives_under (gives_onto (gives_askE Ω E pad) ((answers_gives _ code _).map _)) ind))
    (ind_le_of (E_nonneg _ fun _ => Rat.add_nonneg (ind_nonneg _) (ind_nonneg _)) fun c => ?_)
  obtain ⟨nb, nd, ρ, ns, p, c⟩ := (c.resolve_left (by show ¬ w.flag = true; rw [r.rel.flag]; nofun)).resolve_left fun ⟨y, m, z⟩ =>
    let ⟨_, _, m2⟩ := List.mem_filterMap.1 m; heard_ne hR hE hp r.rel m2 z
  obtain ⟨es, t', b', g, bn, ne, -, k⟩ := r.replayed (Z := Z) _ nd fun y m => (List.mem_filter.1 m).2
  rw [r.stand t, endA_gives g]
  refine endA_one rfl fun n => ⟨bn n nb, fun f => ?_⟩
  have al := fun a (ha : a = 1 ∨ a = 2) => r.aligns_down (aligns (p := p) r.rel.good (r.fit_up f) ne
    (fun y m h2 z hz nz => let ⟨q, m1, m2⟩ := List.mem_filterMap.1 m; spoke hR hE hp r.rel m2 (k q m1) h2 ha hz nz) ρ ns)
  exact c.elim (· (al 1 (.inl rfl))) (· (al 2 (.inr rfl)))
end Threshold.Moulin
