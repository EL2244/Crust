import MoulinMajority.Sealed.Adaptive.Late.LightSimulator
import MoulinMajority.Sealed.Adaptive.Late.Proof.Sane
import MoulinMajority.Adaptive.Proof.LightJoin
import MoulinMajority.Adaptive.Proof.LightReads
/-! # The late names commute with the step from the light state to the full one -/
noncomputable section
namespace MoulinMajority.Adaptive.Light
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Adaptive.Late
open Quantum (Same)
open MoulinMajority.IdealSigner (Call)
variable {G : Setup} {σ α β : Type} {g : (x : Call) → σ → PMF (x.Reply × σ)} {k : Kept G} {x : Act G}

/-- The streams that an act renames. -/
def renamedBy (z : Stand G) : Act G → Owed G
  | .move (.reply c _ p) => {y | ∃ a ∈ z.w.runs[c]?, (a.transcript.past.length = 1 ∧ a.wait.isSome ∧ ¬ a.transcript.task matches .batch ..) ∧
      a.transcript.sid = some y.1 ∧ a.party = y.2.1 ∧ y.2.2 ∈ z.fallen ∧ p.named y.2.2 ≠ none}
  | _ => ∅
/-- The state after the names of an act, in one form for all acts. -/
def Kept.after (k : Kept G) (x : Act G) : Kept G := { k with z := k.z.late x, owed := k.owed \ renamedBy k.z x }
theorem late_after : k.late x = k.after x := by
  unfold Kept.after
  rcases x with (_ | ⟨c, r, p⟩ | _ | _ | _) | _ <;> try (simp only [renamedBy, Set.sdiff_empty]; rfl)
  have idle (h : ∀ a ∈ k.z.w.runs[c]?, ¬ (a.transcript.past.length = 1 ∧ a.wait.isSome ∧ ¬ a.transcript.task matches .batch ..)) :
      k = { k with z := k.z.late (.move (.reply c r p)), owed := k.owed \ renamedBy k.z (.move (.reply c r p)) } := by
    let _ := Bad.of k.z.fallen
    have e₁ : renamedBy k.z (.move (.reply c r p)) = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨a, ha, u, _⟩ => h a ha u
    have e₂ : k.z.w.runs.modify c (·.rename Task.plan p.named) = k.z.w.runs := List.ext_getElem? fun n => by
      rw [List.getElem?_modify]
      rcases e : k.z.w.runs[n]? with _ | a
      · rfl
      by_cases q : c = n
      · subst q; simp only [Option.map_eq_map, Option.map_some, if_true]; exact congrArg some (if_neg (h a e))
      · simp [q]
    simp only [e₁, Set.sdiff_empty, Stand.late, World.late, e₂]
  rcases e : k.z.w.runs[c]? with _ | a
  · simp only [Kept.late, e, Option.elim]; exact idle (by simp [e])
  · simp only [Kept.late, e, Option.elim]
    split_ifs with q
    · congr 2
      exact Set.ext fun y => ⟨fun u => ⟨a, e, q, u⟩, fun ⟨b, hb, _, u⟩ => by cases e.symm.trans hb; exact u⟩
    · exact idle fun b hb => by cases e.symm.trans hb; exact q
theorem keys_after : keys (k.after x).z.w = keys k.z.w := by simp only [keys, Kept.after, late_w_tables]
theorem inv_after (i : Inv k) : Inv (k.after x) := by
  let _ := Bad.of k.z.fallen
  have e : (k.after x).z.w = k.z.w.late Task.plan (naming x) := late_w
  refine ⟨fun c b u => ?_, ?_, ?_, fun no I y u v => ?_, fun y m => ?_⟩
  · rw [keys_after]
    obtain ⟨a, ha, r, -⟩ := late_back (e ▸ u)
    have q := Sane.runs i c a ha
    exact ⟨r.transcript ▸ q.ok, by rw [r.party, r.transcript]; exact q.seat, by rw [r.wait, r.transcript]; exact q.flow,
      by rw [r.party, r.transcript]; exact q.named⟩
  · rw [e, late_tables]; exact i.count
  · rw [e, late_committed]; exact i.passed
  · rw [keys_after]; rw [e, late_committed] at u; exact i.moved no I y u v
  · obtain ⟨a, ma, u, v, n⟩ := i.noted y m.1
    obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ma
    refine ⟨lateRun Task.plan (naming x) c a, List.mem_of_getElem? (by rw [e, late_get, hc]; rfl), ?_⟩
    have r := lateRun_renames (ρ := Task.plan) (x := naming x) (a := a) c
    refine ⟨r.party.trans u, r.transcript ▸ v, ?_⟩
    unfold lateRun
    split
    · split_ifs
      · unfold PrepRun.rename; dsimp only; split_ifs
        · show Late.renamed _ _ _ ≠ none
          unfold Late.renamed; split_ifs
          · exact fun q => n (Option.or_eq_none_iff.1 q).2
          · exact n
        · exact n
      · exact n
    · exact n
theorem dealOn_seats {t : Task G} {i : Party G} {y y' : Names G} (h : ∀ j ∈ seats t, y j = y' j) : dealOn Task.plan t i y = dealOn Task.plan t i y' :=
  funext fun b => entry_eq (o := ⟨fun j => (y j).getD 0, 0, 0⟩) (o' := ⟨fun j => (y' j).getD 0, 0, 0⟩) ⟨fun j hj => by simp only [h j hj], rfl, rfl⟩ _ b
theorem fillRun_congr {owed owed' : Owed G} {V} {a : PrepRun G} (h : ∀ I ∈ a.transcript.sid, ∀ j, (I, a.party, j) ∈ owed' ↔ (I, a.party, j) ∈ owed) :
    fillRun owed' V a = fillRun owed V a := by
  simp only [fillRun]
  congr 3
  funext j
  refine congrArg (Option.map · _) (funext fun v => ?_)
  cases e : a.transcript.sid with
  | none => rfl
  | some I => simp only [Option.elim, h I e j]
theorem fill_rename {c r p} {a : PrepRun G} (ha : k.z.w.runs[c]? = some a) (V) : letI := Bad.of k.z.fallen
    (fillRun k.owed V a).rename Task.plan p.named = fillRun (k.owed \ renamedBy k.z (.move (.reply c r p))) V (a.rename Task.plan p.named) := by
  let _ := Bad.of k.z.fallen
  by_cases q : a.transcript.past.length = 1 ∧ a.wait.isSome ∧ ¬ a.transcript.task matches .batch ..
  swap
  · rw [show a.rename Task.plan p.named = a from if_neg q, show (fillRun k.owed V a).rename Task.plan p.named = _ from if_neg q]
    refine (fillRun_congr fun I _ j => and_iff_left fun ⟨b, hb, u, _⟩ => q ?_).symm
    cases ha.symm.trans hb; exact u
  obtain ⟨I, e⟩ := sid_some (d := a.transcript) fun u => by simp [u] at q
  have t := rid_task e
  have mem (j) : (I, a.party, j) ∈ renamedBy k.z (.move (.reply c r p)) ↔ j ∈ G.corrupt ∧ p.named j ≠ none :=
    ⟨fun ⟨_, _, _, _, _, u⟩ => ⟨mem_bad.2 u.1, u.2⟩, fun u => ⟨a, ha, q, e, rfl, mem_bad.1 u.1, u.2⟩⟩
  have old (j) (hj : j ∈ seats a.transcript.task) : (fillRun k.owed V a).own.1.named j = a.own.1.named j := by
    simp only [fillRun, e, Option.elim, t, hj, not_true, false_and, if_false, Option.map_id']
  have d₁ := dealOn_seats (i := a.party) old
  have d₂ := dealOn_seats (t := a.transcript.task) (i := a.party) (y := Late.renamed (fillRun k.owed V a).own.1.named p.named)
    (y' := Late.renamed a.own.1.named p.named) fun j hj => by simp only [Late.renamed, old j hj]
  have n : Late.renamed (fillRun k.owed V a).own.1.named p.named = fun j => (Late.renamed a.own.1.named p.named j).map fun v =>
      if j ∉ seats I.1 ∧ (I, a.party, j) ∈ k.owed \ renamedBy k.z (.move (.reply c r p)) then (V I a.party j, V I j a.party) else v := by
    funext j
    simp only [Late.renamed, fillRun, e, Option.elim, Set.mem_sdiff, mem]
    by_cases hj : j ∈ G.corrupt
    · simp only [hj, if_true, true_and]
      cases p.named j <;> simp
    · simp only [hj, if_false, false_and, not_false_iff, and_true]
  rw [show a.rename Task.plan p.named = _ from if_pos q, show (fillRun k.owed V a).rename Task.plan p.named = _ from if_pos q]
  rw [show (fillRun k.owed V a).transcript = a.transcript from rfl, show (fillRun k.owed V a).party = a.party from rfl, d₁, d₂, n]
  simp only [fillRun, e, Option.elim]
theorem full_after (i : Inv k) (U : Ghost G) : ((full k U).1.late x, (full k U).2) = full (k.after x) U := by
  refine Prod.ext ?_ (by simp only [full, keys_after]; rfl)
  have same (h : renamedBy k.z x = ∅) (h' : ∀ z : Stand G, z.late x = z) : (full k U).1.late x = (full (k.after x) U).1 := by
    simp only [h', Kept.after, h, Set.sdiff_empty]
  rcases x with (_ | ⟨c, r, p⟩ | _ | _ | _) | _ <;> try exact same rfl fun _ => rfl
  let _ := Bad.of k.z.fallen
  have : (k.z.w.runs.map (fillRun k.owed U.tables)).modify c (·.rename Task.plan p.named) =
      (k.z.w.runs.modify c (·.rename Task.plan p.named)).map (fillRun (k.owed \ renamedBy k.z (.move (.reply c r p))) U.tables) := by
    refine List.ext_getElem? fun n => ?_
    simp only [List.getElem?_modify, List.getElem?_map]
    rcases e : k.z.w.runs[n]? with _ | a
    · rfl
    simp only [Option.map_some, Option.map_eq_map]
    split_ifs with u
    · subst u; exact congrArg some (fill_rename e _)
    · refine congrArg some (fillRun_congr fun I hI j => and_iff_left fun ⟨b, hb, _, s, v, _⟩ => u ?_).symm
      have h₁ := ((Sane.runs i n a e).named I hI).1
      have h₂ := ((Sane.runs i c b hb).named I s).1
      rw [show b.party = a.party from v, h₁] at h₂
      exact (Sum.inl.inj (Option.some.inj h₂)).symm
  exact congrArg (fun l => ({ (full (k.after (.move (.reply c r p))) U).1 with w := { (full (k.after (.move (.reply c r p))) U).1.w with runs := l } } : Stand G)) this
theorem late_z : (k.late x).z = k.z.late x := by rw [late_after]; rfl
theorem inv_late (i : Inv k) : Inv (k.late x) := late_after (k := k) ▸ inv_after i
/-- The answers of the two simulators with late names. -/
def answerLate (x : Act G) (k : Kept G) : OverIdeal (x.Reply × Kept G) := answer x (k.late x)
def fullLate (x : Act G) (z : Stand G × Notes G) : OverIdeal (x.Reply × Stand G × Notes G) := Sim.answer ∅ x (z.1.late x, z.2)
theorem servedLate (hG : G.Fit) (last : α → Stand G × Notes G → OverIdeal β) (hl : ∀ a k U, last a (full k U) = last a (k.z, k.n))
    (p : Prog (Act G) Act.Reply α) : Joins (α := Unit) (fun _ z s => lawWith g (p.serve fullLate z >>= fun r => last r.1 r.2) s)
      fun _ k s => lawWith g (p.serve answerLate k >>= fun r => last r.1 (r.2.z, r.2.n)) s := by
  intro _ k s Λ i f
  induction p generalizing k s Λ with
  | ret a => exact (congrArg _ (funext fun U => congrArg (lawWith g · s) (hl a k U))).trans (PMF.bind_const ..)
  | draw q κ ih => exact (PMF.bind_comm ..).trans (congrArg _ (funext fun b => ih b k s Λ i f))
  | ask x κ ih =>
    have u {τ : Type} (h : (x : Act G) → τ → OverIdeal (x.Reply × τ)) (L : α × τ → OverIdeal β) (z) :
        lawWith g ((Prog.ask x κ).serve h z >>= L) s = thenV g (h x z) s fun y z s => lawWith g ((κ y).serve h z >>= L) s :=
      (congrArg (lawWith g · s) (LawfulMonad.bind_assoc (h x z) _ _)).trans (lawWith_bind ..)
    have e (U : Ghost G) : fullLate x (full k U) = Sim.answer ∅ x (full (k.after x) U) := congrArg _ (full_after i U)
    simp only [u, e, show answerLate x k = answer x (k.after x) from congrArg _ late_after]
    exact step hG (inv_after i) (by rw [keys_after]; exact f) x s fun y k s Λ i f => ih y k s Λ i f
theorem boxed_sameLate (hG : G.Fit) (last : α → Stand G × Notes G → OverIdeal β) (hl : ∀ a k U, last a (full k U) = last a (k.z, k.n))
    (p : Prog (Act G) Act.Reply α) : Same (p.serve answerLate ⟨.init, ⟨[], []⟩, [], ∅⟩ >>= fun r => last r.1 (r.2.z, r.2.n))
      (p.serve fullLate (.init, ⟨[], []⟩) >>= fun r => last r.1 r.2) := fun _ _ s =>
  (servedLate hG last hl p () ⟨.init, ⟨[], []⟩, [], ∅⟩ s (pure fun _ => ⟨0, 0, 0, 0, 0, 0⟩) ⟨nofun, rfl, rfl, nofun, nofun⟩ (.init _)).symm.trans
    (PMF.pure_bind ..)
end MoulinMajority.Adaptive.Light
