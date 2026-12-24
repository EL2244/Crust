import Moulin.Proof.Majority.Link.FirmScribeDefs
import Moulin.Proof.Signer.U.GClash
open Moulin.Proof.FirmUp MoulinUnaided.Whole.CheckLayer
noncomputable section
namespace Moulin.Proof.Real.Firm.Scribe
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.FirmUp (Book Plea Entry verdict pointsAt fixed_given)
open Moulin.Proof.Box (X)
variable {G : Setup} {b : Bool}

theorem verdict_recs {s s' : State G} (h : s'.stored = s.stored) (o l) : FirmUp.verdict b o s' l = FirmUp.verdict b o s l := by
  cases o <;> simp only [FirmUp.verdict, h]
theorem cook_map {s s' : State G} (f : Request G → Request G) (hr : s'.runs = s.runs) (hw : s'.requests = s.requests.map f)
    (hf : ∀ a, (f a).run = a.run ∧ (f a).party = a.party ∧ ∀ τ F c u, sheet τ F c (u, f a) = sheet τ F c (u, a)) (n F) :
    cook s' n F = cook s n F := by
  refine congrArg (List.flatMap · _) (funext fun c => ?_)
  simp only [State.led, hr, hw, List.getElem?_map]
  cases s.requests[c]? with
  | none => rfl
  | some a =>
    simp only [Option.map_some, Option.bind_some, (hf a).1, (hf a).2.1]
    cases s.runs[a.run]? with
    | none => rfl
    | some u => simp only [Option.bind_some]; split_ifs; exacts [(hf a).2.2 .., rfl]
theorem judged_map {s s' : State G} (f : Request G → Request G) (hc : s'.stored = s.stored) (hr : s'.runs = s.runs)
    (hw : s'.requests = s.requests.map f)
    (hf : ∀ a, (f a).run = a.run ∧ (f a).party = a.party ∧ ∀ τ F c u, sheet τ F c (u, f a) = sheet τ F c (u, a)) (o) :
    judged b o s' = judged b o s := by
  rw [judged, judged, verdict_recs hc, cook_map f hr hw hf]
theorem judged_blind : Blind (judged (G := G) b) := fun o s _ => by
  refine judged_map id ?_ ?_ ?_ (fun _ => ⟨rfl, rfl, fun _ _ _ _ => rfl⟩) o
  exacts [rfl, rfl, (List.map_id _).symm]
theorem judged_unread : MoulinUnaided.Whole.PadLayer.Unread (judged (G := G) b) := fun o s => by
  refine judged_map (fun a => { a with out2 := none, out3 := none, out4 := none }) ?_ ?_ ?_
    (fun _ => ⟨rfl, rfl, fun _ _ _ _ => rfl⟩) o <;> rfl
theorem took_up (β) (a : Request G) : (upWave β a).took = a.took := by
  simp only [Request.took, upWave]
  rcases a.start with _ | ⟨x, L⟩
  · rfl
  · cases x <;> rfl

theorem mem_cook {s : State G} {n} {F F' : ℕ → Run G → Prop} (h : ∀ c u, F c u → F' c u) {e : Entry} (m : e ∈ cook s n F)
    (k : e.counted) : e ∈ cook s n F' := by
  obtain ⟨c, hc, m⟩ := List.mem_flatMap.1 m
  refine List.mem_flatMap.2 ⟨c, hc, ?_⟩
  cases e' : s.led c with
  | none => rw [e'] at m; cases m
  | some x =>
    rw [e'] at m
    obtain ⟨i, hi, m⟩ := List.mem_filterMap.1 m
    refine List.mem_filterMap.2 ⟨i, hi, ?_⟩
    split_ifs at m ⊢
    obtain rfl := Option.some.inj m
    have k := of_decide_eq_true k
    rw [decide_eq_true k, decide_eq_true ⟨h _ _ k.1, k.2⟩]
theorem pure_mono {P Q : Prop} {dP : Decidable P} {dQ : Decidable Q} (h : P → Q) :
    (PMF.pure (@decide P dP)) true ≤ (PMF.pure (@decide Q dQ)) true := by
  by_cases p : P
  · simp [p, h p]
  · simp [p]
theorem verdict_mono (O : Table) (b o) (s : State G) (n) {F F' : ℕ → Run G → Prop} (h : ∀ c u, F c u → F' c u) :
    fixed O (FirmUp.verdict b o s (cook s n F')) true ≤ fixed O (FirmUp.verdict b o s (cook s n F)) true := by
  cases o with
  | found no k => exact le_rfl
  | pair no f =>
    simp only [FirmUp.verdict]
    cases s.stored[no]? with
    | none => exact le_rfl
    | some x =>
      simp only [Option.elim, fixed_bind, fixed_call, PMF.pure_bind, fixed_given, fixed_pure,
        Hop.bind_true]
      refine mean_mono _ fun y _ => pure_mono fun ⟨z, hz, w⟩ => ⟨z, hz, w.imp_left fun n m => n ?_⟩
      obtain ⟨e, he, pe⟩ := List.mem_filterMap.1 m
      refine List.mem_filterMap.2 ⟨e, ?_, pe⟩
      rw [List.mem_filter] at he ⊢
      exact ⟨mem_cook h he.1 (of_decide_eq_true he.2).1, he.2⟩
end Moulin.Proof.Real.Firm.Scribe
