import Gyre.Records.Witness.Givers
import Gyre.Records.Witness.Keeps
import Gyre.Records.Proof.GiversWider
/-! # Controls: runs with forged gifts set the mark, and leave a share that no honest giver backs -/
noncomputable section
namespace Gyre.Records.Witness
open Common Classical Finset
open Gyre.Engine (Setup Party Suite)
open Gyre.Reshare.Witness (honest mem_honest)
variable {p : Setup} {π : Primitives} {Γ : Suite} {w : Scene p π} {H : Bytes → Out} {E : Rho → Mat} {b : Book p.N π}

theorem host_eq (w : Scene p π) : w.host = Givers.beside w.ideal w.g w.z := by
  funext x b
  cases x with
  | inl x => exact (Env.law_fixed _ _).symm
  | inr x => rfl
/-- A run of the parties is also a run with the mark. -/
theorem Cfg.marked (c : Cfg w Γ H E) : ∃ m, ((c.log.map (·.2), c.s, m), c.b) ∈
    (lawWith w.host ((plays (c.log.map (·.1))).serve (Givers.marked w.enc Γ H E) (empty, False)) .empty).support := by
  have h := c.occurs
  rw [host_eq, lawWith_serve, PMF.mem_support_map_iff] at h
  obtain ⟨r, hr, e⟩ := h
  have := lawWith_abs (fun u : (State p π × Prop) × Book p.N π => (u.1.1, u.2))
    (Givers.beside_abs (enc := w.enc) (Γ := Γ) (H := H) (E := E) w.ideal w.g w.z) (plays (c.log.map (·.1))) ((empty, False), .empty)
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 (this ▸ hr :)
  refine ⟨y.2.1.2, ?_⟩
  rw [host_eq, lawWith_serve, PMF.mem_support_map_iff]
  simp only [Prod.mk.injEq] at e
  exact ⟨y, hy, by rw [← e.1.1, ← e.1.2, ← e.2]⟩
theorem serve_last {σ : Type} (k : (x : In p π ⊕ Move p π) → σ → Code p π (Two In.Out (fun _ => Sent p π) x × σ)) (l : List (Move p π)) (mv s) :
    (plays (l ++ [mv])).serve k s = (plays l).serve k s >>= fun r => (fun y => (r.1 ++ [y.1], y.2)) <$> k (.inr mv) r.2 := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    show (k (.inr a) s >>= fun y => ((y.1 :: ·) <$> plays (l ++ [mv])).serve _ y.2) =
      (k (.inr a) s >>= fun y => ((y.1 :: ·) <$> plays l).serve _ y.2) >>= _
    simp only [serve_map, ih, LawfulMonad.bind_assoc, _root_.map_bind, _root_.bind_map_left, Functor.map_map, List.cons_append]
/-- One more move that misreads sets the mark with a positive chance. -/
theorem Cfg.marks (c : Cfg w Γ H E) (hz : Fine w.z) {mv} (h : Gives w c.b (Givers.misread w.enc c.s (.inr mv)) True) (out) :
    0 < chance p.C w.ideal (Givers.observed w.enc Γ H E (·.2) (script (c.log.map (·.1) ++ [mv]) out)) := by
  obtain ⟨m, hm⟩ := c.marked
  unfold Gives Ends at h
  obtain ⟨r, hr, -, e⟩ := h _ c.tidy
  obtain ⟨y, hy⟩ := (lawWith w.host (answer w.enc Γ H E (.inr mv) c.s) r.2).support_nonempty
  have : ((c.log.map (·.2) ++ [y.1.1], y.1.2, m ∨ r.1), y.2) ∈ (lawWith w.host
      ((plays (c.log.map (·.1) ++ [mv])).serve (Givers.marked w.enc Γ H E) (empty, False)) .empty).support := by
    rw [serve_last]
    exact mem_lawWith_seq.2 ⟨_, hm, mem_lawWith_map.2 ⟨((y.1.1, y.1.2, m ∨ r.1), y.2),
      mem_lawWith_seq.2 ⟨r, hr, mem_lawWith_map.2 ⟨y, hy, rfl⟩⟩, rfl⟩⟩
  obtain ⟨T, hT⟩ := Keyed.Witness.occurs (ν := In.law) (fun x => by cases x <;> exact PMF.mem_support_uniformOfFintype _) _ (fun _ => none)
    nofun _ _ this
  refine chance_pos hz.drawn (r := (m ∨ r.1, y.2)) ?_ (.inr (e ▸ trivial))
  simp only [Givers.observed, script, aside, serve_map, Functor.map_map]
  exact mem_lawWith_map.2 ⟨_, hT, rfl⟩
/-- What a newcomer reads from the givers `D`, if their signatures pass. -/
theorem gives_arrive {σ} (hσ : Seeded w σ b) {old R r M V j} (new : Listed w σ b (some old, R.label, R.com) R) (hj : j ∈ honest R.com)
    (ok : old.record.com.Ok) (fit : old.record.com.Fit) {D : Finset (Party p)} (hD : D ⊆ old.record.com.members) (v : Party p → Vec 5 Fq) :
    let sid : Batch p π := (.reshare old R r, M)
    let a (i : Party p) := w.parcels σ sid V R i fun _ => v i
    (∀ i ∈ D, Gives w b (signedBy w.enc i (.gift sid V (a i)) (some (w.on i (.gift sid V (a i))))) True) →
    Gives w b (arrive w.enc σ j sid V (w.links (some old, R.label, R.com) R) fun i => if i ∈ D then some (a i, w.on i (.gift sid V (a i))) else none)
      (some fun i => if i ∈ D then some (List.ofFn (v i)) else none) := by
  intro sid a signed
  obtain ⟨hm, hc⟩ := mem_honest.1 hj
  have mem := new.drawn j hm hc
  obtain ⟨n, hn⟩ := List.getElem?_of_mem mem
  obtain ⟨lt, key, -⟩ := hσ n _ hn
  simp only [arrive, sid, hσ.slot_eq mem key.symm]
  refine new.checks.bind ?_
  rw [if_pos ⟨hm, ok, fit, trivial⟩]
  refine (Gives.each fun i => ?_).map rfl
  by_cases c : i ∈ D; swap; · simp only [if_neg c]; exact Gives.pure rfl
  simp only [if_pos c]
  refine (signed i c).bind ?_
  have o := hσ.opens i mem (u := old.purpose) (.inr rfl) key.symm
  simp only [show i ∈ (Job.reshare old R r).com.members from hD c, and_self, decide_true, a, Scene.parcels, if_pos hm]
  have o' : Gives w b (use (.decaps ⟨n, lt⟩ (w.toward σ i old.purpose (R.keys j)).1)) (w.toward σ i old.purpose (R.keys j)).2 :=
    o ▸ gives_decaps _ _
  exact o'.bind ((gives_ask _).bind (Gives.pure (congrArg some (congrArg List.ofFn (funext fun k => add_sub_cancel_right ..)))))
section
variable {z : Seeds ten.N π} (hz : Fine z) (hs : 4 ≤ π.slots) (hs' : π.slots ≤ 2 ^ 40) [Countable π.kem.EK]
  {enc : Text ten π → Bytes} (he : enc.Injective) (H : Bytes → Out) (E : Rho → Mat)
include hz hs hs' he
/-- Control, for any circuit. On the real service, an adversary that meets the premises and guesses the signatures of honest givers sets the mark
in a run. -/
theorem marks_run : ∃ l out, Fair ten π enc (script l out) 0 l.length ∧
    0 < chance ten.C False (Givers.observed enc Γ H E (·.2) (script l out)) := by
  obtain ⟨d₁, d₂, h⟩ := scene hz (by decide) first_ok first_ok 0 0
  obtain ⟨w, hi, rfl, rfl, -⟩ := h False enc zeros
  let old : Label ten π := .born ⟨0, first, fun _ => w.spare.1⟩ 0 (fun _ => none) ⟨∅, fun _ => none, []⟩ 0 0
  have clean : ten.C ∩ first.members = ∅ := by decide
  obtain ⟨c, keys, a, sd, -, -, -, -, new, -⟩ := makes_record (T := ∅) (Cfg.start (w := w) (Γ := Γ) (H := H) (E := E)) nofun (some old) 1
    first_ok le_rfl nofun ((zero_add _).trans_le (honest_first.trans_le hs)) (fun _ => w.spare.1) (by simp [clean]) (by simp [clean]) (by simp [clean])
  have g := gives_arrive (R := ⟨1, first, keys⟩) (old := old) (r := 0) (M := fun _ => none) (V := ⟨∅, fun _ => none, []⟩) (j := 0) sd new
    (show 0 ∈ honest first by decide) first_ok (show #(ten.C ∩ first.members) ≤ first.f by decide) Subset.rfl (fun i _ => if i = 2 then 1 else 0)
    fun i hi' => gives_forged (hi ▸ id : ¬ w.ideal) (fun x => notMem_empty i (clean ▸ mem_inter.2 ⟨x, hi'⟩)) _
  obtain ⟨l, e, n, -⟩ := a.log
  refine ⟨_, (old, [], ⟨[], 0, fun _ => false⟩), script_fair hz (by decide) (by decide) hs' he ?_ _,
    hi ▸ c.marks hz (mv := .receive ..) (g.map (eq_true ⟨_, rfl, off_degree⟩)) _⟩
  rw [honest_first] at n
  simp [e, Cfg.start]; omega
/-- Control, for any circuit. In the same way, a newcomer stores a share that no honest giver backs. -/
theorem unbacked_run : ∃ l out, Fair ten π enc (script l out) 0 l.length ∧
    0 < chance ten.C False (watched enc Γ H E (State.Unbacked Γ H E) (script l out)) := by
  obtain ⟨d₁, d₂, h⟩ := scene hz (by decide) first_ok first_ok 0 0
  obtain ⟨w, hi, rfl, rfl, -⟩ := h False enc zeros
  let old : Label ten π := .born ⟨0, first, fun _ => w.spare.1⟩ 0 (fun _ => none) ⟨∅, fun _ => none, []⟩ 0 0
  obtain ⟨c, R, V, n, -, pc, -, d⟩ := stores_forged (Γ := Γ) (H := H) (E := E) (old := old) (hi ▸ id : ¬ w.ideal) first_ok le_rfl
    (show _ ∩ first.members = ∅ by decide) (honest_first.trans_le hs) 0 [0] (show ∀ j ∈ [0], j ∈ honest first by decide)
  refine ⟨c.log.map (·.1), (old, [], ⟨[], 0, fun _ => false⟩), script_fair hz (by decide) (by decide) hs' he
    (by rw [List.length_map]; exact n.trans (show #(honest first) + 1 ≤ _ by decide)) _, ?_⟩
  rw [watched_script, ← hi]
  exact c.watch hz ⟨0, old, R, 0, fun _ => none, V, 0, by rw [d]; exact .head _, fun h => by simpa [pc] using h.2.2.1⟩
end
/-- Both controls on the toy primitives, with no premise left. -/
theorem toy_givers (H E) : ∃ enc : Text ten toy → Bytes,
    (∃ 𝒜 a, Fair ten toy enc 𝒜 0 a ∧ 0 < chance ten.C False (Givers.observed enc Γ H E (·.2) 𝒜)) ∧
    ∃ 𝒜 a, Fair ten toy enc 𝒜 0 a ∧ 0 < chance ten.C False (watched enc Γ H E (State.Unbacked Γ H E) 𝒜) :=
  let ⟨enc, he⟩ := encodes (p := ten) (π := toy)
  let ⟨_, _, h⟩ := marks_run (Γ := Γ) (toy_fine (by decide)) (by decide) (by decide) he H E
  let ⟨_, _, h'⟩ := unbacked_run (Γ := Γ) (toy_fine (by decide)) (by decide) (by decide) he H E
  ⟨enc, ⟨_, _, h⟩, _, _, h'⟩
end Gyre.Records.Witness
