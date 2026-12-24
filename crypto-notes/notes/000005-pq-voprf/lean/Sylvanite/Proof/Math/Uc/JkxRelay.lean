import Sylvanite.Spec.Uc.JkxSim
import Sylvanite.Proof.Math.Uc.Track
/-! The invariants that tie the two functionalities together, and one step of the simulator. -/
namespace Sylvanite.Final.Uc.Jkx
open _root_.Sylvanite.Comp Model
variable {Q O : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {W : World Q R O} {tag : Bytes}

/-- The books without the inputs. -/
def blank (f : Fn) : Fn :=
  { f with sessions := f.sessions.map (Option.map fun s => { s with inputs := [[]] }) }

abbrev srv (tag : Bytes) : Idx := (.own 0, tag)

structure Core (tag : Bytes) (f : Fn) (J : State) (c : ℕ) : Prop where
  corrupt : 0 ∈ f.corrupt ↔ J.compromised
  only : ∀ i ∈ f.corrupt, i = 0
  other : ∀ i t, (i, t) ≠ (0, tag) → f.tickets i t = 0
  tx : ¬ J.compromised → f.tickets 0 tag ≤ J.tx
  early : ¬ J.inited → f.tickets 0 tag = 0
  new : ∀ n ≥ c, J.user (n, true) = .idle ∧ J.sender (n, true) = .idle ∧ .inr n ∉ J.used

/-- What the adversary's own evaluations leave unchanged. -/
structure Frame (J J' : State) : Prop where
  inited : J'.inited = J.inited
  compromised : J'.compromised = J.compromised
  out : J'.out = J.out
  user : ∀ n, J'.user (n, false) = J.user (n, false)
  sender : ∀ n, J'.sender (n, false) = J.sender (n, false)
  used : ∀ x, .inl x ∈ J'.used ↔ .inl x ∈ J.used

theorem Frame.refl (J : State) : Frame J J := ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => .rfl⟩

def After (tag : Bytes) (f₀ : Fn) (J₀ : State) (f : Fn) (s : (Fn × ℕ) × State) : Prop :=
  s.1.1 = blank f ∧ Core tag f s.2 s.1.2 ∧ f = { f₀ with tickets := f.tickets } ∧ Frame J₀ s.2

abbrev both : Amend := ⟨true, true⟩

theorem blank_spend (f : Fn) (i t n) : (blank f).spend i t n = (f.spend i t n).map blank := by
  unfold Fn.spend
  by_cases h : i ∈ f.corrupt <;> by_cases h' : f.tickets i t < n <;> simp [blank, h, h']

theorem relay_track {a : Amend} (f₀ : Fn) (J₀ : State) (q) (f : Fn) (s : (Fn × ℕ) × State)
    (h : After tag f₀ J₀ f s) :
    Track (fun _ => False) (fun o o' => o.1 = o'.1 ∧ After tag f₀ J₀ o.2 o'.2) (access (W := W) q f)
      ((fun o => (o.1.1, o.1.2, o.2)) <$> (relay q s.1).sim (act a (srv tag)) s.2) := by
  obtain ⟨⟨g, c⟩, J⟩ := s
  obtain ⟨rfl, hc, hf, hJ⟩ := h
  dsimp only at hc hJ
  have keep : After tag f₀ J₀ f ((blank f, c), J) := ⟨rfl, hc, hf, hJ⟩
  have lock : ∀ p, J.locked (srv tag) p → f.locked p := by
    rintro ⟨i, t, x⟩ ⟨e, e'⟩
    cases e; exact fun m => e' (hc.corrupt.1 m)
  rcases q with (e | q | p) | ⟨i, t, x⟩
  · have : (fun p => (blank f).locked p ∨ J.locked (srv tag) p) = f.locked :=
      funext fun p => propext ⟨fun e => e.elim (by cases p with | mk i _ => cases i <;> exact id) (lock p),
        fun e => .inl (by cases p with | mk i _ => cases i <;> exact e)⟩
    simp only [access, relay, sim_map, sim_ask, act, this, Functor.map_map]
    exact (Track.refl _).map (fun _ => id) fun _ _ e => ⟨e, keep⟩
  · simp only [access, relay, sim_map, sim_ask, act, Functor.map_map]
    exact (Track.refl _).map (fun _ => id) fun _ _ e => ⟨e, keep⟩
  · have e : (blank f).locked p ↔ f.locked p := by cases p with | mk i _ => cases i <;> rfl
    simp only [access, relay, e]
    split_ifs with hl
    · exact Track.pure ⟨rfl, keep⟩
    · have : (p.1, p.2.1) ≠ srv tag ∨ J.compromised := by
        by_contra n; push Not at n
        exact hl (lock p ⟨n.1, n.2⟩)
      simp only [send, sim_map, sim_ask, act, if_pos this, Functor.map_map]
      exact (Track.refl _).map (fun _ => id) fun _ _ e => ⟨e, keep⟩
  · simp only [access, relay, blank_spend]
    rcases hs : f.spend i t 1 with _ | g
    · exact Track.pure ⟨rfl, keep⟩
    simp only [Option.map_some]
    unfold Fn.spend at hs
    by_cases hi : i ∈ f.corrupt
    · rw [if_pos hi] at hs; cases hs
      have : (Index.own i, t) ≠ srv tag ∨ J.compromised := .inr (hc.corrupt.1 (hc.only i hi ▸ hi))
      rw [if_pos (show i ∈ (blank f).corrupt from hi)]
      simp only [send, sim_map, sim_ask, act, if_pos this, Functor.map_map]
      exact (Track.refl _).map (fun _ => id) fun _ _ e => ⟨congrArg some e, keep⟩
    · rw [if_neg hi] at hs
      split_ifs at hs with ht
      cases hs
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ t = tag := by
        by_contra n
        exact ht (by rw [hc.other i t (by simpa using n)]; omega)
      have nc : ¬ J.compromised := fun e => hi (hc.corrupt.2 e)
      have htx := hc.tx nc
      obtain ⟨u1, u2, u3⟩ := hc.new c le_rfl
      rw [if_neg (show 0 ∉ (blank f).corrupt from hi)]
      have h0 : J.tx ≠ 0 := by omega
      simp only [send, sim_bind, sim_map, sim_ask, act, pure_def, pure_bind', State.evalBy, u1, if_true,
        State.prefixU, Function.update_self, u3, if_false, State.rcv, h0, false_and, and_false,
        Functor.map_map, ne_eq, reduceCtorEq, not_false_eq_true, and_self]
      refine (Track.refl _).map (fun _ => id) fun _ _ e => ⟨congrArg some e, rfl, 
        ⟨hc.corrupt, hc.only, ?_, ?_, fun e => by simp [hc.early e], ?_⟩, ?_, ?_⟩
      · intro i t n; simp [hc.other i t n]
      · intro _; simp; omega
      · intro n hn
        replace hn : c + 1 ≤ n := hn
        obtain ⟨v1, v2, v3⟩ := hc.new n (by omega)
        have : n ≠ c := by omega
        simp [Function.update_of_ne, this, v1, v2, v3]
      · rw [hf]
      · exact ⟨hJ.inited, hJ.compromised, by simp [hJ.out], fun n => by simp [Function.update_of_ne, hJ.user],
          hJ.sender, fun x => by simp [hJ.used]⟩

variable {X : Uc.Simulator M W Leak}

theorem run_track {a : Amend} (q) (t : X.σ) {f : Fn} {J : State} {c : ℕ} (h : Core tag f J c) :
    Track (fun _ => False) (fun o o' => o.1 = o'.1.1 ∧ o.2.1 = o'.1.2.1 ∧
        After tag f J o.2.2 (o'.1.2.2, o'.2))
      (Uc.sim X q (t, f)) ((run X q (t, blank f, c)).sim (act a (srv tag)) J) := by
  simp only [Uc.sim, run, sim_map, sim_sim, Functor.map_map]
  exact (Track.sim (After tag f J) (relay_track f J) (X.step q t)
    (t := ((blank f, c), J)) ⟨rfl, h, rfl, .refl _⟩).map (fun _ => id) fun a b e =>
      ⟨congrArg Prod.fst e.1, congrArg Prod.snd e.1, e.2⟩

theorem run_then {a : Amend} (q) (t : X.σ) {f : Fn} {J : State} {c : ℕ} (h : Core tag f J c) {γ δ}
    {bad : γ → Prop} {Ψ : γ → δ → Prop} {k k'}
    (hk : ∀ r t g c' J', Core tag g J' c' → g = { f with tickets := g.tickets } → Frame J J' →
      Track bad Ψ (k (r, t, g)) (k' ((r, t, blank g, c'), J'))) :
    Track bad Ψ (Uc.sim X q (t, f) >>= k) ((run X q (t, blank f, c)).sim (act a (srv tag)) J >>= k') :=
  (run_track q t h).bind fun ⟨_, _, _⟩ ⟨⟨_, _, _, _⟩, _⟩ ⟨e, e', e'', h⟩ => by
    cases e; cases e'; cases e''; exact hk _ _ _ _ _ h.1 h.2.1 h.2.2

end Sylvanite.Final.Uc.Jkx
