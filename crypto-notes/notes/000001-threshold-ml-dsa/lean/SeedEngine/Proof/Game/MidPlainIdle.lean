import SeedEngine.Proof.Game.MidPlainAlter
import SeedEngine.Proof.Game.MidTools
/-! Each call that sends nothing, in both worlds. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {pend : Option (G.H × ℕ)} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track}

namespace Plain

theorem pick_plus {β : Type} (a : β) (k : G.Sets → β) : pick a k G.plus = a := if_pos rfl

theorem table_src (hs : Inv X M m Γ pend) (hk : m.1.known.isSome) (u : G.Table) (rid : G.Dg) {P : G.Program} :
    (tbl m u P).src rid = m.2.1.F.streams P rid := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hk
  have := hs.base.known.1
  rw [hk] at this
  simp only [tbl, Table.mix, glue, pick_plus, hk, Func.streams, this, Option.map_some, Option.getD_some]

theorem result_eq (hs : Inv X M m Γ none) (i n) :
    (realRun m Γ i n).result = match m.2.1.F.stand i n with | .passed out => some out | _ => none := by
  cases hh : Γ.hist i n with
  | none =>
    obtain ⟨a, b, -⟩ := hs.idle i n hh
    simp only [realRun, a, b, Run.result]
  | some h =>
    obtain ⟨B, T, -, -, k⟩ := hs.run i n h hh
    have := k.state
    rcases e : m.1.runs i n with _ | c | c | _ <;> rw [e] at this
    · exact this.elim
    · simp only [realRun, e, hh, this.2.2, Run.result]
    · simp only [realRun, e, hh, this.2.2, Run.result]
    · rcases this with a | ⟨out, a, -⟩ <;> simp only [realRun, e, hh, a, Run.result]

theorem passed_iff (hs : Inv X M m Γ none) (rid : G.Dg) :
    Passed (realRun m Γ) rid ↔ ∃ B, m.2.1.F.records rid = some B ∧ B.first.isSome := by
  constructor
  · rintro ⟨i, n, out, e⟩
    cases hh : Γ.hist i n with
    | none => simp [realRun, hh] at e
    | some h =>
      obtain ⟨B, T, hB, -, k⟩ := hs.run i n h hh
      have := k.state
      rcases e' : m.1.runs i n with _ | c | c | _ <;> rw [e'] at this <;> simp only [realRun, e', hh] at e
      · cases e
      · cases e
      · cases e
      · rcases this with a | ⟨out', a, b⟩ <;> simp only [a] at e
        · cases e
        · cases e; exact ⟨B, hB, b⟩
  · rintro ⟨B, hB, hf⟩
    obtain ⟨⟨g, ys⟩, hf⟩ := Option.isSome_iff_exists.1 hf
    obtain ⟨T, -, k⟩ := hs.name rid B hB
    obtain ⟨v, -, -, -, -, -, -, ⟨i, n, h, out, b1, b2, b3, b4⟩, -⟩ := k.first g ys hf
    exact ⟨i, n, out, by simp only [realRun, b1, b3, b4, b2]⟩

theorem went_known (hs : Inv X M m Γ none) {y} (e : m.2.1.F.went i n = some y) : m.1.known.isSome := by
  cases hh : Γ.hist i n with
  | none => rw [(hs.idle i n hh).2.2.1] at e; cases e
  | some h => obtain ⟨B, T, -, -, k⟩ := hs.run i n h hh; exact k.honest.2.1

/-- One step in which both worlds draw from `ν`, for all links that match. -/
def Twin (X : G.Profile) (M : G.Program → G.Matching) (m : Mid G) (Γ : Ghost G) (c : G.Call) : Prop :=
  ∃ (γ : Type) (ν : PMF γ) (a : γ → Call.Ans G c) (m' : γ → Mid G) (Γ' : γ → Ghost G),
    (∀ u, realHost X c (realOf m Γ u) = ν.map fun b => (a b, realOf (m' b) (Γ' b) u)) ∧
    mid X M true c m = ν.map (fun b => (a b, m' b)) ∧
    ∀ b ∈ ν.support, ¬ (m' b).2.2.bad → Inv X M (m' b) (Γ' b) none ∧ ∀ u, Matches X (m' b) (Γ' b) u ↔ Matches X m Γ u

theorem Twin.keeps {c : G.Call} (t : Twin X M m Γ c) : Keeps X M (mid X M true c m) := fun r hr hb => by
  obtain ⟨γ, ν, a, m', Γ', -, e, k⟩ := t
  rw [e, PMF.mem_support_map_iff] at hr
  obtain ⟨b, hb', rfl⟩ := hr
  exact ⟨_, (k b hb' hb).1⟩

theorem Twin.links {c : G.Call} (t : Twin X M m Γ c) (hm : ∃ u, Matches X m Γ u) :
    Linked X M m Γ (fun u => realHost X c (realOf m Γ u)) (mid X M true c m) 0 := by
  obtain ⟨γ, ν, a, m', Γ', e₁, e, k⟩ := t
  exact alike hm ν a m' Γ' (fun u _ => e₁ u) e k

theorem twin_pure {c : G.Call} (a : Call.Ans G c) (m' : Mid G) (Γ' : Ghost G)
    (e₁ : ∀ u, realHost X c (realOf m Γ u) = .pure (a, realOf m' Γ' u)) (e : mid X M true c m = .pure (a, m'))
    (hi : Inv X M m' Γ' none) (he : ∀ u, Matches X m' Γ' u ↔ Matches X m Γ u) : Twin X M m Γ c :=
  ⟨Unit, .pure (), fun _ => a, fun _ => m', fun _ => Γ', fun u => by rw [e₁, PMF.pure_map], by rw [e, PMF.pure_map],
    fun _ _ _ => ⟨hi, he⟩⟩

theorem twin_hash (hs : Inv X M m Γ none) (z : G.Hash) : Twin X M m Γ (.hash z) :=
  ⟨_, tape X (.hash z) m.2.2, fun r => r.1, fun r => (m.1, m.2.1, r.2), fun _ => Γ, fun u => real_hash z, mid_hash z,
    fun r hr hb => ⟨hs.hashes (call z) r (by rw [lift_call, lawWith_call]; exact hr) hb, fun _ => Iff.rfl⟩⟩

theorem twin_store (hX : X.Ok M) (hs : Inv X M m Γ none) (s l v y) : Twin X M m Γ (.store s l v y) :=
  twin_pure () (m.1, m.2.1.setF { m.2.1.F with store := m.2.1.F.store.put s l v y }, m.2.2) Γ (fun _ => realHost_pure rfl)
    (mid_store hs.pinned s l v y) (store hX hs s l v y) fun _ => Iff.rfl

theorem twin_result (hs : Inv X M m Γ none) (i n) : Twin X M m Γ (.result i n) :=
  twin_pure (realRun m Γ i n).result m Γ (fun u => realHost_pure rfl) ((mid_result hs.pinned i n).trans (by
    rw [result_eq hs]
    cases m.2.1.F.stand i n <;> rfl)) hs fun _ => Iff.rfl

theorem twin_peek (hs : Inv X M m Γ none) (i n late) : Twin X M m Γ (.peek i n late) := by
  refine twin_pure _ m Γ (fun u => ?_) (mid_peek hs.pinned i n late) hs fun _ => Iff.rfl
  refine (realHost_pure (s' := (realOf m Γ u).1) rfl).trans ?_
  congr 2
  show (m.2.1.F.went i n).bind _ = (m.2.1.F.went i n).bind _
  cases e : m.2.1.F.went i n with
  | none => rfl
  | some y =>
    have e₁ : ((realOf m Γ u).1.table y.1).src y.2 = m.2.1.F.streams y.1 y.2 := table_src hs (went_known hs e) u y.2
    have e₂ : Passed (realOf m Γ u).1.runs y.2 = ∃ B, m.2.1.F.records y.2 = some B ∧ B.first.isSome := propext (passed_iff hs y.2)
    simp only [Option.bind_some]
    show (if late = true then if Passed (realOf m Γ u).1.runs y.2 then
        some (y.1.late i (Program.held i (((realOf m Γ u).1.table y.1).src y.2))) else none
      else some (y.1.early i (Program.held i (((realOf m Γ u).1.table y.1).src y.2)))) = _
    simp only [e₁, e₂]

theorem twin_draw (hs : Inv X M m Γ none) (i) : Twin X M m Γ (.draw i) := by
  have hk : m.2.1.F.known.isSome = m.1.known.isSome := by rw [hs.base.known.1, Option.isSome_map]
  by_cases hc : i ∉ G.corrupt ∧ m.1.known.isSome
  · exact ⟨_, tape X (.salt (m.2.1.F.store.at none)) m.2.2, fun r => some r.1, drew m i, fun _ => Γ, fun u => (real_draw i).trans (if_pos hc),
      by rw [mid_draw, hk, if_pos hc]; rfl, fun r hr hb => ⟨draw hs hc.1 hc.2 hr hb, fun _ => Iff.rfl⟩⟩
  · exact twin_pure none m Γ (fun u => (real_draw i).trans (if_neg hc)) (by rw [mid_draw, hk, if_neg hc]) hs fun _ => Iff.rfl

theorem twin_fix (hs : Inv X M m Γ none) (k : G.Program → G.Table) : Twin X M m Γ (.fix k) := by
  refine twin_pure () (fixed m k) Γ (fun u => ?_) (mid_fix k) (fix hs k) fun u => ?_
  · rw [real_fix]
    have h1 := hs.base.known.1
    have h2 := hs.base.known.2
    have : (fun P => (Real.table { (realOf m Γ u).1 with known := some ((realOf m Γ u).1.known.getD k) } P |>.src,
        Real.table { (realOf m Γ u).1 with known := some ((realOf m Γ u).1.known.getD k) } P |>.side)) =
        (fixed m k).2.1.streams := by
      funext P
      simp only [Real.table, realOf, Table.mix, glue, pick_plus, fixed, Vault.streams, h1, h2, Option.getD_some]
      refine Prod.ext (funext fun rid => ?_) (funext fun rid => ?_)
      · simp only [Func.streams, Option.getD_some]
        cases m.1.known <;> rfl
      · cases m.1.known <;> rfl
    simp only [this]
    rfl
  · cases hk : m.1.known with
    | some k₀ => rw [fixed_again hs hk]
    | none => constructor <;> intro _ i n h hh <;> rw [no_hist hs hk] at hh <;> cases hh

theorem twin_aside (hs : Inv X M m Γ none) (i n p y) : Twin X M m Γ (.aside i n p y) := by
  by_cases hl : ∃ c, m.1.runs i n = .live c
  · obtain ⟨c, hc⟩ := hl
    obtain ⟨h, hh⟩ := hist_of hs (by rw [hc]; nofun)
    obtain ⟨B, T, -, -, k⟩ := hs.run i n h hh
    have st := k.state
    rw [hc] at st
    obtain ⟨rfl, st⟩ := st
    have left (u) : realHost X (.aside i n p y) (realOf m Γ u) = .pure ((), { (realOf m Γ u).1 with
        runs := put (realRun m Γ) i n (if h.P.target p = some i ∧ h.L.got p = none then
          .live { h.L with got := update h.L.got p (some y) } else .stopped) }, m.2.2) := by
      refine realHost_pure ?_
      show lift (engine X (.aside i n p y) (realOf m Γ u).1) = _
      have : (realOf m Γ u).1.runs i n = .live h.L := realRun_live hh hc
      simp only [engine, this]
      rfl
    by_cases ht : h.P.target p = some i ∧ h.L.got p = none
    · refine twin_pure () (moved m i n (.live (copy (h.alter (update h.L.got p (some y)) h.entry).L)) (m.2.1.F.stand i n)
        (m.2.1.F.went i n)) (Γ.set i n (h.alter (update h.L.got p (some y)) h.entry)) (fun u => ?_) ?_
        (alter hs hh (by rw [hc]; nofun) _ _ _ _ _ (.inl rfl) fun B T _ _ k => { k with
          count := by have := k.count; rw [if_neg nofun] at this ⊢; exact this
          state := ?_
          went := ?_ }) (alter_matches hh _ _ _ _ _ fun _ _ _ => rfl)
      · rw [left, if_pos ht]
        simp only [realOf, realRun_moved]
        simp only [moved, put_same]
        rfl
      · rw [mid_aside]
        simp only [simulator, hc]
        rw [if_pos (by exact ht), plain_pure, onInner_pure]
        simp only [moved, put_same]
        rfl
      · simp only [moved, put_self]
        exact ⟨trivial, st⟩
      · simp only [moved, put_self]
        exact k.went
    · refine twin_pure () _ Γ (fun u => ?_) ?_ (ended hs hh (by rw [hc]; nofun)) fun _ => Iff.rfl
      · rw [left, if_neg ht]
        simp only [realOf, realRun_over hh]
        rfl
      · rw [mid_aside]
        simp only [simulator, hc]
        rw [if_neg (by exact ht), plain_map, onInner_map, fails_law hs hh (by rw [hc]; nofun), PMF.pure_map]
  · have hl' : ∀ c, m.1.runs i n ≠ .live c := fun c e => hl ⟨c, e⟩
    refine twin_pure () m Γ (fun u => realHost_pure ?_) ?_ hs fun _ => Iff.rfl
    · show lift (engine X (.aside i n p y) (realOf m Γ u).1) = _
      rcases e : (realOf m Γ u).1.runs i n with _ | L | L | _ | ⟨_, _⟩
      case live => exact absurd e (realRun_not_live hl' L)
      all_goals simp only [engine, e]; rfl
    · rw [mid_aside]
      rcases e : m.1.runs i n with _ | L | L | _
      case live => exact absurd e (hl' L)
      all_goals simp only [simulator, e]; exact onInner_pure _ _ _

end Plain

end SeedEngine.Proof.Game
