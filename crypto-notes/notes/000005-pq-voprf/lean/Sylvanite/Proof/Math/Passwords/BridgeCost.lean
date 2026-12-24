import Sylvanite.Spec.Math.Passwords.BridgeCost
import Sylvanite.Proof.Math.Passwords.BridgeCostBase
/-! The cost of a game's environment and of its ideal world, from the costs of its steps. -/
namespace Sylvanite.Pw
open Final Final.Model Sylvanite.Comp

variable {K St SK Leak G α β : Type} {RG : G → Type}

theorem length_bytes {n b} (h : b ∈ (bytes n).support) : b.length = n := by
  obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  simp

variable (hard : Stretch → Bytes → Bytes → Bytes) {M : Model Bytes H}

def Price.uc (a : Price) : Uc.Call free → ℕ
  | .hash .. => a.block | .key _ => a.gen | .corrupt _ => a.corrupt | .eval .. => a.eval
  | .cli (.load _) => a.load | .cli (.start ..) => a.start | .cli (.finish ..) => a.fin | _ => 0

theorem lower_cost (a : Price) (x : M.E ⊕ Bytes → ℕ) (q : Call ℕ ℕ ℕ) (c : Cnt Leak) :
    SP (Sum.elim x a.uc) (fun _ _ => True) (fun o => q.fit o.1 ∧ True) (lower hard (M := M) q c) (a.of q) := by
  rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _
  case rand => exact (SP.coin _).map fun _ e => ⟨length_bytes e, trivial⟩
  case hard => exact ⟨trivial, trivial⟩
  all_goals exact (SP.ask _).map (fun _ _ => ⟨trivial, trivial⟩) le_rfl

theorem envOf_cost {g : Game G RG α} {a v₀ v u U} (C : g.Costed a v₀ v u U) (x : M.E ⊕ Bytes → ℕ)
    {A : Adv M Leak G RG α} {n} (hA : A.Cost (Sum.elim x (Sum.elim v fun _ => 0)) n)
    (hU : Calls A (Sum.elim u fun _ => 0) U) : (envOf hard g A).prune.Cost (Sum.elim x a.uc) (v₀ + n) := by
  refine SP.prune (P := fun _ => True) ?_
  refine (SP.sim (fun _ => True) (fun q s _ => lower_cost hard a x q s) C.init trivial).bind fun s hs => ?_
  refine (SP.sim_idx (fun m (s : g.σ ℕ ℕ ℕ × Cnt Leak) => C.I m s.1) ?_ hA hU hs.1).map fun _ _ => trivial
  rintro (q | q | q) m s h
  · exact (SP.ask _).map (fun _ _ => C.tick _ _ _ (by simpa using h)) le_rfl
  · exact (SP.sim (fun _ => True) (fun q s _ => lower_cost hard a x q s) (C.step q m _ h) trivial).map (fun _ e => e.1) le_rfl
  · exact SP.pure' (by simpa using h)

/-- The bounds that the theorems of Proof/Math/Uc ask for. They hold of the pruned environment, which has the same
advantage (`Uc.ucAdv_prune`). -/
theorem envOf_bound {g : Game G RG α} {v₀ : Price → ℕ} {v : Price → G → ℕ} {u U} (C : ∀ a, g.Costed a (v₀ a) (v a) u U)
    {A : Adv M Leak G RG α} {qH nH nK nE nL nS nF} (hH : Hashes A qH) (hU : Calls A (Sum.elim u fun _ => 0) U)
    (h : Calls A (Sum.elim (v { block := 1 }) fun _ => 0) nH) (hK : Calls A (Sum.elim (v { gen := 1 }) fun _ => 0) nK)
    (hE : Calls A (Sum.elim (v { eval := 1 }) fun _ => 0) nE) (hL : Calls A (Sum.elim (v { load := 1 }) fun _ => 0) nL)
    (hS : Calls A (Sum.elim (v { start := 1 }) fun _ => 0) nS) (hF : Calls A (Sum.elim (v { fin := 1 }) fun _ => 0) nF) :
    Uc.Bound (envOf hard g A).prune (v₀ { block := 1 } + (qH + nH)) (v₀ { gen := 1 } + nK) 0 (v₀ { eval := 1 } + nE) 0
      (v₀ { load := 1 } + nL) (v₀ { start := 1 } + nS) (v₀ { fin := 1 } + nF) := by
  have z : ∀ {w : (M.E ⊕ Bytes) ⊕ Uc.Call free → ℕ}, (∀ q, w q ≤ Sum.elim (fun _ => 0) (fun
      | .upkeep _ => 1 | .value .. => 1 | .check .. => 1 | _ => 0) q) → (envOf hard g A).prune.Cost w 0 := fun hw => by
    refine Cost.mono_weight hw (SP.prune (P := fun _ => True) ?_)
    have l : ∀ {β} (c : Hon ℕ ℕ ℕ β) s, SCost (Sum.elim (fun _ => 0) (fun
        | .upkeep _ => 1 | .value .. => 1 | .check .. => 1 | _ => 0)) (c.sim (lower hard (M := M) (Leak := Leak)) s) 0 :=
      fun c s => .of_cost ((Cost.zero c).sim (fun q s => by
        rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _
        case rand => exact (Cost.coin _ _).map _
        case hard => exact .pure ..
        all_goals exact (Cost.ask _).map _) s)
    refine (l _ _).bind fun s _ => (SP.sim (fun _ => True) ?_ (.of_cost (fit := fun _ _ => True) (Cost.zero A)) trivial).map
      fun _ _ => trivial
    rintro (q | q | q) s -
    · exact (SP.ask _).map (fun _ _ => ⟨trivial, trivial⟩) le_rfl
    · exact (l _ _).map fun _ _ => ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩
  refine ⟨?_, ?_, z ?_, ?_, z ?_, ?_, ?_, ?_⟩
  · refine (envOf_cost hard (C _) (Sum.elim M.cost fun _ => 1) ((Cost.add hH h).mono_weight ?_) hU).mono_weight ?_
    · rintro (q | q | q) <;> simp
    · rintro (q | q); · rfl
      cases q <;> simp [Price.uc]
  case refine_3 | refine_5 => rintro (q | q); rfl; cases q <;> simp
  all_goals
    refine (envOf_cost hard (C _) _ ‹_› hU).mono_weight ?_
    rintro (q | q); · rfl
    cases q
    case cli q => cases q <;> simp [Price.uc, Cli.wLoad, Cli.wStart, Cli.wFinish]
    all_goals simp [Price.uc]

/-! ### The ideal world -/
variable {O : Type} (S : Scheme Bytes H Leak) {W : Uc.World Bytes H O} (X : Uc.Simulator M W Leak) (ver : Bool)

/-- For the weight `w` on the ideal world's oracle and effect: a hash costs at most `wh`, a point at most `wp`, the
simulator's answer to the adversary's query `q` at most `x q`, and its other answers at most `c`. -/
structure SimCosts (w : W.M.E ⊕ (Bytes ⊕ Uc.Point) → ℕ) (wh wp : ℕ) (x : M.E ⊕ Bytes → ℕ) (c : Uc.SimQ → ℕ) : Prop where
  hash : ∀ b, w (.inr (.inl b)) ≤ wh
  point : ∀ p, w (.inr (.inr p)) ≤ wp
  gate : ∀ L e, (W.gate L e).Cost w (w (.inl e))
  step : ∀ q s, (X.step q s).Cost (Sum.elim w fun _ => wp) (Sum.elim x c q)

/-- The price covers the simulator's calls. -/
structure Price.Covers (a : Price) (wh wp : ℕ) (c : Uc.SimQ → ℕ) : Prop where
  block : wh ≤ a.block
  gen : c (.key none) ≤ a.gen
  corrupt : ∀ i, c (.corrupt i) ≤ a.corrupt
  eval : ∀ i t r, c (.accept i t r) + c (.respond i t r) ≤ a.eval
  load : ∀ l, c (.load l) ≤ a.load
  start : ∀ j k t l, c (.start j k t l) ≤ a.start
  fin : ∀ j r, c (.finish j r) + wp ≤ a.fin

variable {X} {w : W.M.E ⊕ (Bytes ⊕ Uc.Point) → ℕ} {wh wp : ℕ} {x : M.E ⊕ Bytes → ℕ} {c : Uc.SimQ → ℕ}

/-- Sessions have one input. -/
def Single (f : Uc.Fn) : Prop := ∀ s, some s ∈ f.sessions → s.inputs.length = 1

theorem SimCosts.read (h : SimCosts X w wh wp x c) (p) : (Uc.read (W := W) p).Cost w wp :=
  (Cost.ask _).mono (h.point p)

theorem SimCosts.sim (h : SimCosts X w wh wp x c) (q s) :
    SP w (fun _ _ => True) (fun o => o.2.2.sessions = s.2.sessions) (Uc.sim X q s) (Sum.elim x c q) := by
  refine (SP.and (.of_cost (Cost.map (Cost.sim ?_ (h.step q s.1) _) _)) (.of_bis (sim_lists X q s))).mono
    fun _ e => e.2.2.2.1
  rintro ((e | b | p) | ⟨i, t, y⟩) f
  · exact (h.gate ..).map _
  · exact (Cost.ask _).map _
  · simp only [Uc.access]; split_ifs; exacts [.pure .., (Cost.ask _).map _]
  · simp only [Uc.access]; split; exacts [(h.read _).map _, .pure ..]

theorem hcall_cost (h : SimCosts X w wh wp x c) {a : Price} (ha : a.Covers wh wp c) (q : Call ℕ ℕ ℕ) (s : HS X)
    (hs : Single s.2.2) : SP w (fun _ _ => True) (fun o => q.fit o.1 ∧ Single o.2.2.2) (hcall hard S X ver q s) (a.of q) := by
  obtain ⟨l, t, f⟩ := s
  rcases q with _ | _ | _ | _ | _ | _ | _ | _ | ⟨j, r⟩
  · exact (SP.ask _).map (fun _ _ => ⟨trivial, hs⟩) ((h.hash _).trans ha.block)
  · exact (SP.coin _).map fun _ e => ⟨length_bytes e, hs⟩
  · exact ⟨trivial, hs⟩
  all_goals
    refine SP.map (P := fun o => Single o.2.2) ?_ (fun _ e => ⟨trivial, e⟩) le_rfl
    simp only [fcall, Uc.functionality, Price.of]
  · exact (h.sim _ _).bind (fun _ e => SP.pure' (by simpa [Single, e] using hs)) ha.gen
  · rename_i i
    refine .ite (fun _ => hs) fun _ => ?_
    have := (h.sim (.inr (.corrupt i)) (t, { f with corrupt := i :: f.corrupt })).mono
      (P' := fun o => Single o.2.2) (fun _ e => by simpa [Single, e] using hs) (ha.corrupt i)
    exact this
  · refine .ite (fun _ => hs) fun _ => (h.sim _ _).bind (fun _ e => .ite (fun _ => SP.pure' (by simpa [Single, e] using hs))
      fun _ => (h.sim _ _).bind (fun _ e' => SP.pure' ?_) (Nat.le_sub_of_add_le' (ha.eval ..))) (le_of_add_le_left (ha.eval ..))
    simp only [Uc.Fn.grant] at e'
    split_ifs at e' <;> simpa [Single, e, e'] using hs
  · exact (h.sim _ _).bind (fun _ e => SP.pure' (by simpa [Single, e] using hs)) (ha.load _)
  · split
    · exact SP.pure' (by simpa [Single] using hs)
    · refine (h.sim _ _).bind (fun _ e => SP.pure' fun s m => ?_) (ha.start ..)
      simp only [e, List.mem_append, List.mem_singleton] at m
      rcases m with m | m
      · exact hs s m
      · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 m.symm; rfl
  · split
    · exact hs
    · rename_i s₀ e₀
      have m₀ : s₀.inputs.length = 1 := hs _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 e₀))
      refine .ite (fun _ => hs) fun _ => (h.sim _ _).bind (fun o e => ?_) (le_of_add_le_left (ha.fin ..))
      have k : ∀ s, some s ∈ o.2.2.sessions.set j (some { s₀ with isOpen := false }) → s.inputs.length = 1 := fun s m => by
        rcases List.mem_or_eq_of_mem_set m with m | m
        · exact hs s (e ▸ m)
        · cases m; exact m₀
      split
      · exact SP.pure' k
      · rename_i is g e'
        split_ifs at e'
        refine (SP.mapM _ fun p _ => .of_cost ((h.read _).map _)).map
          (fun _ _ => by simpa [Single, (settle_lists e').2.2.1] using k) ?_
        have := ha.fin j r
        have : (is.zip s₀.inputs).length ≤ 1 := by simp [m₀]
        simp only [Sum.elim_inr]
        exact (Nat.mul_le_mul_left _ this).trans (by omega)

theorem party_cost (h : SimCosts X w wh wp x c) {a : Price} (ha : a.Covers wh wp c) {P : β → Prop} {p : Hon ℕ ℕ ℕ β} {n}
    (hp : Sp a P p n) {s : HS X} (hs : Single s.2.2) :
    SP w (fun _ _ => True) (fun o => P o.1 ∧ Single o.2.2.2) (p.sim (hcall hard S X ver) s) n :=
  SP.sim (fun s : HS X => Single s.2.2) (hcall_cost hard S ver h ha) hp hs

theorem hybProg_cost (h : SimCosts X w wh wp x c) {a : Price} (ha : a.Covers wh wp c) {g : Game G RG α} {v₀ v u U}
    (C : g.Costed a v₀ v u U) {A : Adv M Leak G RG α} {n} (hA : A.Cost (Sum.elim x (Sum.elim v fun _ => 0)) n)
    (hU : Calls A (Sum.elim u fun _ => 0) U) : SCost w (hybProg hard S X ver g A) (v₀ + n) := by
  refine (party_cost hard S ver h ha C.init (by simp [Single])).bind fun s hs => ?_
  refine (SP.sim_idx (fun m (s : g.σ ℕ ℕ ℕ × HS X) => C.I m s.1 ∧ Single s.2.2.2) ?_ hA hU hs).mono fun _ _ => trivial
  rintro (q | q | q) m s h'
  · exact (h.sim _ _).map (fun _ e => ⟨C.tick _ _ _ (by simpa using h'.1), by simpa [Single, e] using h'.2⟩) le_rfl
  · exact (party_cost hard S ver h ha (C.step q m _ h'.1) h'.2).map (fun _ e => e) le_rfl
  · exact SP.pure' (by simpa using h')

end Sylvanite.Pw
