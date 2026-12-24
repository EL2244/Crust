import ExactSeeds.Robust.Proof.Join.RunReads
/-! # A run and the audits after it read only sharings that the request needs -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Runs.Forms
open Classical Finset Function Common Engine
open Shares (Rg Seat Place Product Wire)
open Robust.Proof.Setup.Congr (Gated)

variable {Γ : Profile} {G : Engine Γ} {s s' : G.Seen} {h h' : G.Store} {g : Prop} {φ : ℕ → ℕ} {m : G.Mem noRule} {r : Request Γ}
  {l : List G.Lay}

theorem touches_congr (n : s'.name = s.name) (k : s'.kept = s.kept) (f : s'.fresh = s.fresh) :
    ∀ c x w, (Gated c x → s'.gate = s.gate) → Touches s c x w → Touches s' c x w := by
  have o : s'.owner = s.owner := by funext pt; cases pt; exacts [n, k, f]
  intro c x w e
  rcases c with _ | _ | _ <;> cases x <;> simp only [Touches, n, k, f, o] <;> first | exact id | (rw [e trivial]; exact id)
theorem apart_congr (e : s'.lay = s.lay) (c w) : s'.apart c w = s.apart c w := by
  rcases c with _ | _ | _ <;> cases w <;> simp only [Seen.apart, e]
theorem home_congr (e : s'.lay = s.lay) (e' : s'.slot = s.slot) (c x) : s'.home c x = s.home c x := by
  rcases c with _ | _ | _ <;> cases x <;> simp only [Seen.home, e, e']
theorem apart_none : ∀ c (x : Place Γ.σ c) w, Gated c x → s.apart c w = none
  | .two, _, _, d | .short, _, _, d => d.elim
  | .long, _, _, _ => rfl
theorem not_gate : ∀ c x w, ¬ Gated c x → Touches s c x w → ∀ y k, (⟨c, w⟩ : Σ c, Wire c) ≠ ⟨.long, .gate y k⟩
  | .two, _, _, _, _, _, _ | .short, _, _, _, _, _, _ => nofun
  | .long, .low _, _, d, _, _, _ | .long, .band _, _, d, _, _, _ => (d trivial).elim
  | .long, .release _, _, _, t, _, _ => by rcases t with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> nofun
theorem onWire_key : ∀ c w, Shares.Wire.batch c w = none → onWire φ c w = w := by
  intro c w e
  rcases c with _ | _ | _ <;> cases w <;> first | rfl | cases e

/-- The request needs each wire that a place of one of its attempts reads. -/
theorem needs_of {u : G.Sight} {b : ℕ} (o : r.gates ≠ []) (lt : b < r.attempts.length) (n : (u.seen b).name = s.name)
    (k : (u.seen b).kept = s.kept) (f : (u.seen b).fresh = s.fresh) (e : (u.seen b).lay = s.lay) (e' : (u.seen b).slot = s.slot) {c x w}
    (d : Gated c x → ∃ g < r.gates.length, s.gate = r.gates.getD g default ∧ r.gateSlot g = r.slot b) (t : Touches s c x w) :
    Needs r u c w ((s.apart c w).getD (s.home c x)) := by
  refine ⟨b, lt, x, ?_⟩
  rcases q : s.apart c w with _ | y
  · have side (g : ℕ) : ({ u.seen b with gate := r.gates.getD g default } : G.Seen).apart c w = none ∧
        ({ u.seen b with gate := r.gates.getD g default } : G.Seen).home c x = s.home c x ∧
        ((Gated c x → r.gates.getD g default = s.gate) → Touches { u.seen b with gate := r.gates.getD g default } c x w) :=
      ⟨(apart_congr e c w).trans q, home_congr e e' c x,
        fun z => touches_congr (s' := { u.seen b with gate := r.gates.getD g default }) n k f c x w z t⟩
    by_cases a : Gated c x
    · obtain ⟨g, lg, eg, es⟩ := d a
      exact .inr ⟨g, lg, (side g).1, (side g).2.1, (side g).2.2 fun _ => eg.symm, fun _ => es⟩
    · exact .inr ⟨0, List.length_pos_iff.2 o, (side 0).1, (side 0).2.1, (side 0).2.2 fun z => (a z).elim,
        fun ⟨j, z⟩ => (not_gate c x w a t _ j z).elim⟩
  · refine .inl ⟨(apart_congr e c w).trans q, touches_congr n k f c x w (fun z => ?_) t⟩
    rw [apart_none c x w z] at q
    cases q
/-- An attempt of a request that both sides share. -/
theorem twin_of (d : Shared φ m h h' r l) {b : ℕ} {x : Name} (q : r.attempts[b]? = some x) (k : Seens φ m r x s s')
    (e : s.lay = l.getD b (Classical.arbitrary _)) (e' : s.slot = r.slot b) (o : g → GateOf φ r b s s') : Twin φ g s s' h h' := by
  obtain ⟨n, tg, ps, -⟩ := k.own
  have lb := d.labels x (List.mem_of_getElem? q)
  refine ⟨k.same, ⟨n ▸ k.names.1, k.names.2⟩, fun z => let ⟨_, _, _, _, y⟩ := o z; y,
    ⟨tg ▸ lb.1, fun c w z => ?_, fun c y w z t => d.wires c w _ ?_⟩, tg ▸ lb.2, d.words⟩
  · funext t
    simp only [pulled, onWire_key c w z, d.key c w z]
  · refine needs_of d.gates (List.getElem?_eq_some_iff.1 q).1 ?_ ?_ ?_ e.symm e'.symm
      (fun a => let ⟨g, lg, eg, es, _⟩ := o (z a); ⟨g, lg, eg, es⟩) t
    · simp only [Mem.first, q, Option.getD_some, n]
    · simp only [Mem.first, q, Option.bind_some, ps, Option.getD_some]
    · simp only [Mem.first, q, Option.bind_some, ps, Option.getD_some]
end ExactSeeds.Robust.Join.Proof.Runs.Forms
