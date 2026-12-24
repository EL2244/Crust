import ExactSeeds.Robust.Proof.RunsRound
/-! # The rounds after the last Mark -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Runs
open Classical Finset Function Common Robust.Completes
open Protocol (Hold Item Batch Val partsOf newOf topsIn)
open LowerBounds.Exact (law fixedHash)

/-! ## The schedule -/

section Schedule
variable {Γ : Profile} {r : Request Γ} {w1 : ℕ → Tops} {e' : ℕ → Vec 6 ℤ} {a g : ℕ} {more free : List ℕ} {V m : Vec 6 Fq}
/-- The first free gate in the slot of the attempt at position `a`. -/
def pick (r : Request Γ) (a : ℕ) (free : List ℕ) : Option ℕ := free.find? fun g => r.gateSlot g = r.slot a
/-- The replies before Low. -/
def before (short : Bool) : List Reply := if short then [.pass] else [.tick, .tick, .pass]
theorem tail_stop (h : pick r a free = none) (u) : r.tail w1 e' (a :: more) free u = .stop := by
  rw [Request.tail.eq_def]; simp only [show free.find? _ = none from h]
variable (h : pick r a free = some g)
include h
theorem tail_early (c : r.short = true) : r.tail w1 e' (a :: more) free [] = .reveal .early a g := by
  rw [Request.tail.eq_def]; simp only [show free.find? _ = some g from h, c]; rfl
theorem tail_long (c : r.short = false) : r.tail w1 e' (a :: more) free [] = .levels a g ∧
    r.tail w1 e' (a :: more) free [.tick] = .commit .first a g ∧ r.tail w1 e' (a :: more) free [.tick, .tick] = .reveal .first a g := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [Request.tail.eq_def] <;> simp only [show free.find? _ = some g from h, c] <;> rfl
theorem tail_low : r.tail w1 e' (a :: more) free (before r.short) = .low a g := by
  rw [Request.tail.eq_def]; simp only [show free.find? _ = some g from h]; cases r.short <;> rfl
theorem tail_shut (c : Shut Γ.setting.B (w1 a) (e' a) (lift V)) (u) :
    r.tail w1 e' (a :: more) free (before r.short ++ .low V :: u) = r.tail w1 e' more (free.erase g) u := by
  rw [Request.tail.eq_def]; simp only [show free.find? _ = some g from h]; cases r.short <;> exact if_pos c
variable (c : ¬ Shut Γ.setting.B (w1 a) (e' a) (lift V))
include c
theorem tail_second : r.tail w1 e' (a :: more) free (before r.short ++ [.low V]) = .commit .second a g ∧
    r.tail w1 e' (a :: more) free (before r.short ++ [.low V, .tick]) = .reveal .second a g := by
  constructor <;> rw [Request.tail.eq_def] <;> simp only [show free.find? _ = some g from h] <;> cases r.short <;> exact if_neg c
theorem tail_decided (d : Decided Γ.setting.B (w1 a) (e' a) (lift V)) :
    r.tail w1 e' (a :: more) free (before r.short ++ [.low V, .tick, .pass]) = .release a := by
  rw [Request.tail.eq_def]; simp only [show free.find? _ = some g from h]
  cases r.short <;> exact (if_neg c).trans ((if_pos d).trans (if_pos rfl))
variable (d : ¬ Decided Γ.setting.B (w1 a) (e' a) (lift V))
include d
theorem tail_band : r.tail w1 e' (a :: more) free (before r.short ++ [.low V, .tick, .pass]) =
    .band a g (doubt Γ.setting.B (w1 a) (e' a) (lift V)) := by
  rw [Request.tail.eq_def]; simp only [show free.find? _ = some g from h]
  cases r.short <;> exact (if_neg c).trans (if_neg d)
theorem tail_fails (b : ¬ BandPasses Γ.setting.B (w1 a) (e' a) (lift V) (lift m)) (u) :
    r.tail w1 e' (a :: more) free (before r.short ++ .low V :: .tick :: .pass :: .band m :: u) =
      r.tail w1 e' more (free.erase g) u := by
  rw [Request.tail.eq_def]; simp only [show free.find? _ = some g from h]
  cases r.short <;> exact (if_neg c).trans ((if_neg d).trans (if_neg b))
theorem tail_third (b : BandPasses Γ.setting.B (w1 a) (e' a) (lift V) (lift m)) :
    r.tail w1 e' (a :: more) free (before r.short ++ [.low V, .tick, .pass, .band m]) = .commit .third a g ∧
    r.tail w1 e' (a :: more) free (before r.short ++ [.low V, .tick, .pass, .band m, .tick]) = .reveal .third a g ∧
    r.tail w1 e' (a :: more) free (before r.short ++ [.low V, .tick, .pass, .band m, .tick, .pass]) = .release a := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [Request.tail.eq_def] <;> simp only [show free.find? _ = some g from h] <;> cases r.short <;>
    exact (if_neg c).trans ((if_neg d).trans (if_pos b))
end Schedule

/-! ## The checks pass -/

variable {E : Scene} {r : Request E.Γ} {n : ℕ} {st s s' : E.St} {o : Answer E.ρ}
  {w1 : ℕ → Tops} {s0 s1 : ℕ → PerSlot Fp} {φ0 φ1 : ℕ → PerSlot (ZMod 2)}
/-- The rows of the attempt at position `a` up to its last Mark hold no error and no false reply. -/
structure Rows (r : Request E.Γ) (h : Held E.ρ) (w1 : ℕ → Tops) (s0 s1 : ℕ → PerSlot Fp) (φ0 φ1 : ℕ → PerSlot (ZMod 2))
    (a : ℕ) (s : E.St) : Prop where
  top : w1 a = tops (E.a.2.app (modq (h.nonce (r.name a))))
  low : s.errors (r.name a) false = some 0 ∧ (r, [.tops w1], a, .shifts (s0 a)) ∈ s.seen ∧
    (r, [.tops w1, .shifts s0], a, .marks (φ0 a)) ∈ s.seen
  nonce : s.errors (r.name a) true = some 0 ∧ (r, [.tops w1, .shifts s0, .marks φ0], a, .shifts (s1 a)) ∈ s.seen ∧
    (r, [.tops w1, .shifts s0, .marks φ0, .shifts s1], a, .marks (φ1 a)) ∈ s.seen
theorem Rows.mono {h a} (x : Rows r h w1 s0 s1 φ0 φ1 a s) (e : s'.errors = s.errors) (i : s.seen ⊆ s'.seen) :
    Rows r h w1 s0 s1 φ0 φ1 a s' :=
  ⟨x.top, ⟨e ▸ x.low.1, i x.low.2.1, i x.low.2.2⟩, ⟨e ▸ x.nonce.1, i x.nonce.2.1, i x.nonce.2.2⟩⟩
theorem Rows.row {h a v} (x : Rows r h w1 s0 s1 φ0 φ1 a s) (hv : [.tops w1, .shifts s0, .marks φ0, .shifts s1, .marks φ1] <+: v) :
    ∀ i < 5, Row s r v a (tops (E.a.2.app (modq (h.nonce (r.name a))))) i := fun i hi => by
  obtain ⟨u, rfl⟩ := hv
  interval_cases i
  exacts [x.top, ⟨x.low.1, x.low.2.1⟩, x.low.2.2, ⟨x.nonce.1, x.nonce.2.1⟩, x.nonce.2.2]
theorem row_last {v a w y z} (hz : z = .low y ∨ z = .band y) (seen : (r, v, a, .residues y) ∈ s.seen) (u) :
    Row s r (v ++ z :: u) a w v.length := by
  have e : (v ++ z :: u)[v.length]? = some z := by simp
  unfold Row
  rw [e, List.take_left' rfl]
  rcases hz with rfl | rfl <;> exact seen
theorem allowed_of_ne {v x t} (e : E.stepAt r v = t) (h : ∀ k a g, t ≠ .reveal k a g) : Allowed r v x s :=
  fun k a g c => absurd (e ▸ c) (h k a g)
theorem allowed_first {v a g k} (h : At r n st v o s) (hv : [.tops w1, .shifts s0, .marks φ0, .shifts s1, .marks φ1] <+: v)
    (x : Rows r st.values w1 s0 s1 φ0 φ1 a s) (e : E.stepAt r v = .reveal k a g) (hk : k = .first ∨ k = .early) :
    Allowed r v .pass s := fun k' a' g' c _ => by
  obtain ⟨rfl, rfl, rfl⟩ := Step.reveal.inj (e.symm.trans c)
  rw [h.values]
  rcases hk with rfl | rfl
  · exact ⟨h.sent, x.row hv⟩
  · refine ⟨h.sent, fun i hi => x.row hv i (by omega), ?_⟩
    obtain ⟨u, rfl⟩ := hv
    exact ⟨_, x.nonce.2.2⟩
theorem allowed_last {v a g k y z} (h : At r n st (v ++ [z] ++ [.tick]) o s)
    (hv : [.tops w1, .shifts s0, .marks φ0, .shifts s1, .marks φ1] <+: v)
    (x : Rows r st.values w1 s0 s1 φ0 φ1 a s) (e : E.stepAt r (v ++ [z] ++ [.tick]) = .reveal k a g) (hk : k = .second ∨ k = .third)
    (hz : z = .low y ∨ z = .band y) (seen : (r, v, a, .residues y) ∈ s.seen) :
    Allowed r (v ++ [z] ++ [.tick]) .pass s := fun k' a' g' c _ => by
  obtain ⟨rfl, rfl, rfl⟩ := Step.reveal.inj (e.symm.trans c)
  have last (w) : Row s r (v ++ [z] ++ [.tick]) a w ((v ++ [z] ++ [Reply.tick]).length - 2) := by
    simpa using row_last hz seen [.tick]
  rw [h.values]
  rcases hk with rfl | rfl
  · exact ⟨h.sent, last _, fun _ => x.row (hv.trans (by simp)) 4 (by omega)⟩
  · exact ⟨h.sent, last _⟩

/-! ## How a run ends -/

/-- What the attempts at the given positions give in turn, under the gates at the positions `free`, after the view `b`. -/
def result (r : Request E.Γ) (h : Held E.ρ) (b : List Reply) : List ℕ → List ℕ → Option Sig
  | [], _ => none
  | a :: more, free => (pick r a free).bind fun g =>
    let V := lift (E.lowAt r h b a g)
    if Releases E.Γ.setting.B (topsIn b a) (E.eps r b a) V
      (lift (E.bandAt r h g (doubt E.Γ.setting.B (topsIn b a) (E.eps r b a) V))) then some (E.sigAt r h b a)
    else result r h b more (free.erase g)
/-- The run has ended with the output `out`, which is the pair given. -/
def Done (r : Request E.Γ) (n : ℕ) (st : E.St) (out : Option Sig) (p : Option Sig × List Reply) (s : E.St) : Prop :=
  p.1 = out ∧ (∃ o, At r n st p.2 o s) ∧ E.givenOf r st.values p.2 (E.stepAt r p.2) = (out.map (r.msg, ·)).toList
/-- The last reply of the run is a pass before a signature, or it closes an attempt for an audit, and its rows are true. -/
def Last (r : Request E.Γ) (h : Held E.ρ) (p : Option Sig × List Reply) (s : E.St) : Prop :=
  ∃ u x, p.2 = u ++ [x] ∧ if p.1 = none then ∃ a < r.attempts.length, r.Refuses (E.eps r (u ++ [x])) u x a ∧
    Refusal.Sound s ⟨r, p.2, a⟩ (tops (E.a.2.app (modq (h.nonce (r.name a))))) else x = .pass
theorem lowAt_prefix {b v h} (hb : b ≠ []) (p : b <+: v) : E.lowAt r h v = E.lowAt r h b := by
  obtain ⟨u, rfl⟩ := p
  unfold Scene.lowAt; rw [topsIn_append hb, chal_append hb]
theorem sigAt_prefix {b v h} (hb : b ≠ []) (p : b <+: v) : E.sigAt r h v = E.sigAt r h b := by
  obtain ⟨u, rfl⟩ := p
  unfold Scene.sigAt Scene.zAt; rw [topsIn_append hb, chal_append hb]
/-- A run that stops at the reply to Low or to Band has closed the attempt for an audit. -/
theorem last_closed {h v a g D y z} (ha : a < r.attempts.length) (x : Rows r h w1 s0 s1 φ0 φ1 a s)
    (hv : [.tops w1, .shifts s0, .marks φ0, .shifts s1, .marks φ1] <+: v)
    (hz : E.stepAt r v = .low a g ∧ z = .low y ∨ E.stepAt r v = .band a g D ∧ z = .band y)
    (seen : (r, v, a, .residues y) ∈ s.seen) (stop : E.stepAt r (v ++ [z]) = .stop) : Last r h (none, v ++ [z]) s := by
  refine ⟨v, z, rfl, (if_pos rfl).mpr ⟨a, ha, ?_, fun i _ hi => ?_⟩⟩
  · unfold Request.Refuses
    rw [step_before, show r.step (E.eps r (v ++ [z])) (v ++ [z]) = .stop from stop]
    obtain ⟨e, rfl⟩ | ⟨e, rfl⟩ := hz <;> rw [e] <;> exact ⟨rfl, nofun⟩
  · rcases hi with hi | hi
    · exact x.row (hv.trans (List.prefix_append _ _)) i hi
    · obtain rfl : i = v.length := by simpa using hi
      exact row_last (hz.imp And.right And.right) seen []
end ExactSeeds.Robust.Proof.Runs
