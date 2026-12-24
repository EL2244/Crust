import Gyre.Records.Statement.Keeps
import Gyre.Records.Witness.Ten
/-! # The claim on the key: its premise is met in a run, and false shares set off its event -/
noncomputable section
namespace Gyre.Records.Witness
open Common Classical Finset Polynomial
open Gyre.Engine (Setup Party Suite gyre)
open Gyre.Reshare (Committee)
open Gyre.Reshare.Witness (honest mem_honest)
variable {p : Setup} {π : Primitives} {Γ : Suite}

/-- Witness: in a run of honest parties, more than `f` of them store a fit name that has moved. -/
theorem binds {z : Seeds ten.N π} (hz : Fine z) (hs : 9 ≤ π.slots) (ideal : Prop) (enc H E) : ∃ l : List (Move ten π),
    0 < chance ten.C ideal (watch gyre H E enc l fun _ s => ∃ a : Label ten π, a.root ≠ a ∧ a.bare.Fit ∧
      a.record.com.f < #{j | (s.stored j a).isSome}) := by
  obtain ⟨l, -, -, h⟩ := signs hz hs ideal enc H E []
  refine ⟨l, h.trans_le (chance_le _ _ _ fun r ⟨a, ⟨⟨root, R, _, _, _, e, hr, _, hR⟩, fit, _, _, _, _, _, _, st⟩, _⟩ => ⟨a, ?_, fit, ?_⟩)⟩
  · rw [e, Label.root, hr]; exact fun x => by simpa [Label.depth] using congrArg Label.depth x
  · have : a.record.com = second := e ▸ hR
    rw [this]
    exact (by decide : second.f < #(honest second)).trans_le (card_le_card fun j hj => mem_filter.2 ⟨mem_univ _, by rw [st j hj]; rfl⟩)
where
  chance_le {n : ℕ} {α : Type} (C : Finset (Fin n)) (ideal : Prop) (run : Prog (Service n π) Service.Reply α) {φ ψ : α → Prop}
      (h : ∀ r, φ r → ψ r) : chance C ideal (fun _ => φ <$> run) ≤ chance C ideal fun _ => ψ <$> run := by
    simp only [chance, Keyed.pr_closed, Keyed.dist_bind, mean_bind, serve_map, Functor.map_map, Keyed.dist_map, mean_map]
    exact ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one _ _) (mean_mono _ fun _ _ => mean_mono _ fun _ _ => ind_mono (h _))
theorem loses_of (E) {s : State ten π} {a : Label ten π} (fit : a.bare.Fit) (com : a.record.com = first)
    (hd : s.disk = [(0, a, 0), (1, a, 0), (2, a, 1)]) : State.Loses E s := by
  refine ⟨a, fit, ?_, fun ⟨_, _, _, h⟩ => ?_⟩
  · rw [com]
    refine (by decide : first.f < #({0, 1} : Finset (Fin 10))).trans_le (card_le_card fun j hj => mem_filter.2 ⟨mem_univ _, ?_⟩)
    rcases mem_insert.1 hj with rfl | hj
    · simp [State.stored, hd]
    · rw [mem_singleton.1 hj]; simp [State.stored, hd]
  · obtain ⟨P, hP⟩ := h a fit rfl
    obtain ⟨c, -, e⟩ := hP 0
    rw [com] at c e
    have c₂ : P 0 2 = 0 := by rw [← c]; rfl
    have line (j) : first.at (P 0) j = P 0 0 + P 0 1 * first.point j :=
      (Fin.sum_univ_three fun k : Fin 3 => P 0 k * first.point j ^ k.val).trans (by simp [c₂])
    have e₀ := e 0 0 (by simp [hd]); have e₁ := e 1 0 (by simp [hd]); have e₂ := e 2 1 (by simp [hd])
    rw [line] at e₀ e₁ e₂
    norm_num [first] at e₀ e₁ e₂
    exact absurd (show (1 : Fq) = 0 by linear_combination e₂ - 2 * e₁ + e₀) (by decide)
/-- Control: three shares that lie on no line, under a name of a committee with bound 1, set off the event. -/
theorem loses (E) (R : Record ten π) (hR : R.com = first) (r M V rho t) : let a : Label ten π := .born R r M V rho t
    State.Loses E ⟨[], [(0, a, 0), (1, a, 0), (2, a, 1)], [], []⟩ :=
  loses_of E (a := .born R r M V rho t) (show R.com.Fit from hR ▸ show #_ ≤ _ by decide) hR rfl

/-! ## Runs with forged gifts -/
/-- On the real service, a valid signature of an honest party passes on a text that the party never signed. -/
theorem gives_forged {w : Scene p π} {b} (real : ¬ w.ideal) {i} (hi : i ∉ p.C) (m) :
    Gives w b (signedBy w.enc i m (some (w.on i m))) True := ends_use (.verify i (w.enc m) (w.on i m)) fun b₁ l => by
  refine ⟨(_, b₁), (PMF.mem_support_pure_iff ..).2 rfl, l.self, eq_true ?_⟩
  rw [if_neg hi]; exact ⟨w.checks .., fun x => (real x).elim⟩
/-- The members of an honest committee draw link keys for a move of any name `old` of that committee, which no party need have made. With forged
gifts, the members `L` then store any values `v`, and no process starts. -/
theorem stores_forged {w : Scene p π} {H E} (real : ¬ w.ideal) {old : Label p π} (ok : old.record.com.Ok) (one : 1 ≤ old.record.com.f)
    (clean : p.C ∩ old.record.com.members = ∅) (hs : #(honest old.record.com) ≤ π.slots) (v : Party p → Vec 5 Fq) (L : List (Party p))
    (hL : ∀ j ∈ L, j ∈ honest old.record.com) : ∃ (c : Cfg w Γ H E) (R : Record p π) (V : Script p π),
      c.log.length ≤ #(honest old.record.com) + L.length ∧ R.com = old.record.com ∧ c.s.procs = [] ∧ c.s.first = [] ∧
      c.s.disk = L.map fun j => (j, .moved old R 0 (fun _ => none) V, v j) := by
  obtain ⟨c₁, keys, a₁, s₁, p₁, d₁, -, -, new, -⟩ := makes_record (T := ∅) (Cfg.start (w := w) (Γ := Γ) (H := H) (E := E)) nofun (some old) 1
    ok one nofun ((zero_add _).trans_le hs) (fun _ => w.spare.1) (by simp [clean]) (by simp [clean]) (by simp [clean])
  let R : Record p π := ⟨1, old.record.com, keys⟩
  let V : Script p π := ⟨∅, fun _ => none, []⟩
  have all : ∃ c, After L.length ∅ c₁ c ∧ c.s.seeds = c₁.s.seeds ∧ c.s.procs = [] ∧
      c.s.disk = L.map fun j => (j, .moved old R 0 (fun _ => none) V, v j) := by
    induction L using List.reverseRecOn with
    | nil => exact ⟨c₁, .refl _, rfl, p₁, d₁⟩
    | append_singleton L j ih =>
      obtain ⟨c₂, a₂, s₂, p₂, d₂⟩ := ih fun i hi => hL i (by simp [hi])
      obtain ⟨c₃, -, a₃, -, e⟩ := c₂.move (T := ∅) (.receive ..) nofun (P := fun _ s _ => s = { c₂.s with
          disk := c₂.s.disk ++ [(j, .moved old R 0 (fun _ => none) V, fun k => (C (v j k)).eval 0)] })
        ((step_receive (R := R) (Q := fun l k => C (v l k)) (s₂ ▸ s₁.mono a₂.book) (s₁.mono a₂.book) (new.mono (List.prefix_refl _) a₂.book)
          a₂.seeds (hL j (by simp)) ok (by rw [Committee.Fit, clean]; exact Nat.zero_le _) Subset.rfl (ok.2.1.trans ok.2.2.1)
          (fun _ => (natDegree_C _).trans_le (Nat.zero_le _))
          fun i hi => gives_forged real (fun x => notMem_empty i (clean ▸ mem_inter.2 ⟨x, hi⟩)) _).imp
          fun y _ _ x => by rw [x]; exact ⟨⟨List.prefix_append .., List.prefix_refl _, fun _ h => h, fun _ h => .inl h⟩, rfl⟩)
      exact ⟨c₃, by simpa using a₂.trans a₃, by rw [e, s₂], by rw [e, p₂], by simp [e, d₂]⟩
  obtain ⟨c, a, -, pc, dc⟩ := all
  obtain ⟨l, e, n, -⟩ := (a₁.trans a).log
  exact ⟨c, R, V, by rw [e]; simpa [Cfg.start] using n, rfl, pc,
    List.eq_nil_iff_forall_not_mem.2 fun x hx => ((a₁.trans a).new x hx).elim nofun id, dc⟩
theorem watched_script (enc : Text p π → Bytes) (H E) (φ : State p π → Prop) (l out) :
    watched enc Γ H E φ (script l out) = watch Γ H E enc l fun _ s => φ s := by
  funext k
  simp only [watched, watch, script, aside, serve_map, Functor.map_map, empty]
set_option exponentiation.threshold 300 in
/-- A short list of moves meets the premises of the claims. -/
theorem script_fair {z : Seeds p.N π} (hz : Fine z) (hN : p.N ≤ 2 ^ 20) (hr : p.rows ≤ 2 ^ 24) (hs : π.slots ≤ 2 ^ 40) [Countable π.kem.EK]
    {enc : Text p π → Bytes} (he : enc.Injective) {l : List (Move p π)} (hl : l.length ≤ 2 ^ 10) (out) : Fair p π enc (script l out) 0 l.length :=
  ⟨hN, hr, hs, inferInstance, he, script_counted _ _, by rw [zero_add]; exact hl.trans (Nat.pow_le_pow_right (by decide) (by decide)), hz.seats⟩
/-- Control, for any circuit. On the real service, an adversary that meets the premises and guesses the signatures of honest givers sets off the
event in a run. -/
theorem loses_run {z : Seeds ten.N π} (hz : Fine z) (hs : 4 ≤ π.slots) (hs' : π.slots ≤ 2 ^ 40) [Countable π.kem.EK]
    {enc : Text ten π → Bytes} (he : enc.Injective) (H E) : ∃ l out, Fair ten π enc (script l out) 0 l.length ∧
      0 < chance ten.C False (watched enc Γ H E (State.Loses E) (script l out)) := by
  obtain ⟨d₁, d₂, h⟩ := scene hz (by decide) first_ok first_ok 0 0
  obtain ⟨w, hi, rfl, rfl, -⟩ := h False enc zeros
  let old : Label ten π := .born ⟨0, first, fun _ => w.spare.1⟩ 0 (fun _ => none) ⟨∅, fun _ => none, []⟩ 0 0
  have fit : first.Fit := show #_ ≤ _ by decide
  obtain ⟨c, R, V, n, hR, -, -, d⟩ := stores_forged (Γ := Γ) (H := H) (E := E) (old := old) (hi ▸ id : ¬ w.ideal) first_ok le_rfl
    (show _ ∩ first.members = ∅ by decide) (honest_first.trans_le hs) (fun j => if j = 2 then 1 else 0) [0, 1, 2]
    (show ∀ j ∈ [0, 1, 2], j ∈ honest first by decide)
  refine ⟨c.log.map (·.1), (old, [], ⟨[], 0, fun _ => false⟩), script_fair hz (by decide) (by decide) hs' he
    (by rw [List.length_map]; exact n.trans (show #(honest first) + 3 ≤ _ by decide)) _, ?_⟩
  rw [watched_script, ← hi]
  exact c.watch hz (loses_of E (a := .moved old R 0 (fun _ => none) V) ⟨fit, (show R.com = first from hR) ▸ fit⟩ hR d)
/-- The same on the toy primitives, with no premise left. -/
theorem toy_loses (H E) : ∃ (enc : Text ten toy → Bytes) (𝒜 : Adversary ten toy) (a : ℕ), Fair ten toy enc 𝒜 0 a ∧
    0 < chance ten.C False (watched enc Γ H E (State.Loses E) 𝒜) :=
  let ⟨enc, he⟩ := encodes (p := ten) (π := toy)
  let ⟨_, _, h⟩ := loses_run (Γ := Γ) (toy_fine (by decide)) (by decide) (by decide) he H E
  ⟨enc, _, _, h⟩
end Gyre.Records.Witness
