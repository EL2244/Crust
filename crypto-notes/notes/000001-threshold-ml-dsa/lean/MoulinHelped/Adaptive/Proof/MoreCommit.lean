import MoulinHelped.Adaptive.Proof.MoreOpening
import MoulinHelped.Adaptive.Proof.MoreSound
import MoulinHelped.Adaptive.Proof.MoreSigner
/-! # A pass of the commit point, on both sides -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {Sx : ℕ → ℕ → Prop} {ω ω' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}
variable {b : PrepRun G} {κ : PrepResult G} {k no : ℕ} {I : SessionId G} {y : Moved G}

theorem sid_task {d : Transcript G} (sid : d.sid = some I) : I.1 = d.task := by
  simp only [Transcript.sid, Option.map_eq_some_iff] at sid
  obtain ⟨_, -, rfl⟩ := sid; rfl
theorem added_shorn {c c' : Coins G} (e : shorn c' = shorn c) (t : Task G) (i : Party G) :
    @Moved.added G (Bad.of D) y c' t i = @Moved.added G (Bad.of D) y c t i := by
  simp only [Moved.added, (shorn_parts e).2.2.1, (shorn_parts e).2.2.2.1]
theorem role_shorn {c c' : Coins G} (e : shorn c' = shorn c) (t : Task G) (own : Vals) (i : Party G) : role P j t own c' i = role P j t own c i := by
  simp only [role, (shorn_parts e).2.2.1]
theorem entry_out [Bad] : (w.entryAt I b κ).out = κ.out b.party (w.own b) +
    Pi.single .pad (padOver b.party (b.transcript.task.padSet b.party) (w.own b).streams .online) + (w.committed.lookup I).getD 0 b.party := rfl
/-- The wide masks of an entry come from the record alone. -/
theorem entry_wide (fit : G.Fit) (h : z.Tidy) (hb : b ∈ z.w.runs) (kept : b.result = some κ) (sid : b.transcript.sid = some I)
    (zero : ∀ I ∈ z.w.committed, I.2 = 0) (make : I.1 matches .keygen _) (c : Coins G) (reach : y.total .wideMask = 0) :
    ((@World.entryAt (Bad.of z.fallen) G z.w I b κ).out + @Moved.added G (Bad.of D) y c b.transcript.afterCommit.task b.party) .wideMask =
      if @Task.IsLeader (Bad.of D) G I.1 b.party then y.own else wideOf (c.wide b.party) := by
  letI := Bad.of z.fallen
  obtain ⟨m, hm⟩ := List.getElem?_of_mem hb
  have ok := (h.tidy.runs m b hm).task.1
  have tI := sid_task sid
  have kind : b.transcript.task.receivers = ∅ ∧ b.transcript.task.attempts = 0 := by
    rw [← tI]; generalize I.1 = t at make; cases t <;> first | exact ⟨rfl, rfl⟩ | cases make
  obtain ⟨lead, hl⟩ := leads_exists (h.ok fit) ok
  have out := out_within (h.ok fit) (h.tidy.scene (h.ok fit) hb kept fit.fitting hl) rfl kind.1 b.party (z.w.own b) .wideMask
  change κ.out _ _ _ = cut (room b.transcript.task _ _) (κ.out _ _ _) at out
  have out' : κ.out b.party (z.w.own b) .wideMask = 0 := by
    rw [out]; delta room; rw [if_pos kind.2]; funext k; simp [cut]
  have none : (z.w.committed.lookup I).getD 0 = 0 := by
    rcases e : z.w.committed.lookup I with _ | v
    · rfl
    · obtain ⟨l₁, l₂, e', -⟩ := List.lookup_eq_some_iff.1 e
      exact zero (I, v) (by simp [e'])
  rw [Transcript.after_t, added_eq ok kind.1, entry_out, none, tI]
  simp [out', reach, kind.2, leader_iff]
section
variable (goal : Goal g P j Sx ω ω' tot zf nf lf) (h : z.Tidy) (sub : z.fallen ⊆ P) (fed : redo z.w ω = z.w) (gr : (cold P z).Grows (cold P zf))
  (hb : b ∈ z.w.runs) (kept : b.result = some κ) (index : z.w.index b.transcript = some k)
include goal h sub fed gr hb kept index
/-- The calls at the first commit and the record are the same. The list of commits counts by its length alone. -/
theorem opening_eq (cm : List (SessionId G × (Party G → OutputShares))) :
    @Sim.opening G (Bad.of P) (World.frozen { redo z.w ω' with committed := cm } z.fallen P) (redoRun z.w ω' b) κ k (ω' k) =
      @Sim.opening G (Bad.of (insert j P)) (World.frozen { z.w with committed := cm } z.fallen (insert j P)) b κ k (ω k) := by
  letI := Bad.of z.fallen
  obtain ⟨m, hm⟩ := List.getElem?_of_mem hb
  have ok := (h.tidy.runs m b hm).task.1
  have okE := goal.fit.ok goal.bears
  have okD := goal.fit.ok (goal.bears.mono (subset_insert j P))
  have subE : z.fallen ⊆ insert j P := sub.trans (subset_insert _ _)
  obtain ⟨h₁, hh⟩ := @leads_exists (Bad.of (insert j P)) G _ okE ok
  obtain ⟨h₂, hh'⟩ := @leads_exists (Bad.of P) G _ okD ok
  obtain ⟨h₀, hl⟩ := leads_exists (h.ok goal.fit) ok
  have e₂ : (redoRun z.w ω' b).transcript = b.transcript := by rw [redoRun_eq]
  have told (old : b.transcript.task.receivers = ∅) := (scene_live (h.ok goal.fit) (h.tidy.scene (h.ok goal.fit) hb kept goal.fit.fitting hl) old).1
  refine opening_congr e₂ rfl hh hh' (goal.pact.late k).2.1 (goal.pact.late k).2.2 (fun old => ?_) told fun τ hτ => ?_
  · by_cases pj : Patched j b.transcript.task
    · obtain ⟨no, I, at', sid⟩ := record goal h gr hb kept
      obtain ⟨y, -, X, S⟩ := side goal h sub fed gr hb kept index pj (v := I.2) at' sid
      obtain ⟨v, v', zero, hv⟩ := side_out S
      have hz : Stand.Tidy { z with w := redo z.w ω' } := tidy_redo h rfl rfl
      have k' : (redoRun z.w ω' b).result = some κ := by rw [redoRun_eq]; exact kept
      have r := @World.TidyF.secrets_curve G _ _ ((redo z.w ω').freeze z.fallen P (redoRun z.w ω' b)) _ (Bad.of P) okD (World.TidyF.frozen sub hz.tidy)
        (List.mem_map_of_mem (List.mem_map_of_mem hb)) k' (e₂ ▸ old) v' fun i hi => by
          change i ∈ (redoRun z.w ω' b).transcript.task.holders \ _ at hi
          change κ.out i (@World.holds (Bad.of P) G _ (redoRun z.w ω' b).transcript i) = curve (redoRun z.w ω' b).transcript.task.f _ _
          rw [corrupt_of, e₂] at hi
          rw [e₂, frozen_holds sub]; exact (hv i hi).2
      have l := @World.TidyF.secrets_curve G _ _ (z.w.freeze z.fallen (insert j P) b) _ (Bad.of (insert j P)) okE (World.TidyF.frozen subE h.tidy)
        (List.mem_map_of_mem hb) kept old v fun i hi => by
          rw [corrupt_of] at hi
          exact (congrArg (κ.out i) (congrFun (frozen_holds subE) i)).trans (hv i (sdiff_subset_sdiff subset_rfl (subset_insert _ _) hi)).1
      change _ = curve (redoRun z.w ω' b).transcript.task.f _ _ at r
      rw [e₂] at r
      exact r.trans (zero.trans l.symm)
    · have out : j ∉ b.transcript.task.holders := fun e => pj ⟨home_eq ok (Task.holders_subset _ e), old⟩
      have same := held_same h fed index (unpatched goal gr index pj)
      rw [secrets_form sub cm (e₂ ▸ old), secrets_form subE cm old, e₂]
      simp only [secretOf, corrupt_of, sdiff_insert_of_notMem out, redo_mate, Option.isSome_map]
      unfold held at same
      rw [same]
  · simp only [holds_form sub, holds_form subE, others_form sub, others_form subE]
    have old : b.transcript.task.receivers = ∅ := by
      generalize b.transcript.task = t at hτ; cases t <;> first | rfl | cases hτ
    by_cases pj : Patched j b.transcript.task
    · obtain ⟨no, I, at', sid⟩ := record goal h gr hb kept
      obtain ⟨y, -, X, S⟩ := side goal h sub fed gr hb kept index pj (v := I.2) at' sid
      exact S.live (leader_iff.1 hh) (leader_iff.1 hh') hτ
    · have out : j ∉ b.transcript.task.holders := fun e => pj ⟨home_eq ok (Task.holders_subset _ e), old⟩
      have same := held_same h fed index (unpatched goal gr index pj)
      have e := leader_iff.1 hh
      rw [sdiff_insert_of_notMem out] at e
      obtain rfl : h₂ = h₁ := WithTop.coe_inj.1 ((leader_iff.1 hh').symm.trans e)
      unfold held at same
      simp only [same, Patch.firsts, sdiff_insert_of_notMem out, implies_true, and_self]
/-- What is sound on the left is sound on the right. -/
theorem sound_twin (sound : @World.Sound (Bad.of z.fallen) G Task.plan z.w b.transcript) :
    @World.Sound (Bad.of z.fallen) G Task.plan (redo z.w ω') b.transcript :=
  sound_twin' goal h sub fed gr hb kept index sound
/-- The outputs of an entry differ by the gap. -/
theorem entry_eq (sid : b.transcript.sid = some I) (at' : ∃ v, z.w.committed[no]? = some (I, v)) (crew : y.crew = I.1.holders)
    (own : ∀ yf ∈ nf.moved[no]?, yf.own = y.own) (flat : I.1.receivers ≠ ∅ → y.total = 0) : let t := b.transcript.afterCommit.task
    (@World.entryAt (Bad.of z.fallen) G z.w I b κ).out + @Moved.added G (Bad.of (insert j P)) y (ω k) t b.party =
      (@World.entryAt (Bad.of z.fallen) G (redo z.w ω') I (redoRun z.w ω' b) κ).out + @Moved.added G (Bad.of P) y (ω' k) t b.party +
        ((zeroOn P I.1.committee b.party - zeroOn (insert j P) I.1.committee b.party) • (tot no - y.total) + role P j I.1 y.own (ω' k) b.party +
          Pi.single .pad (tot.dep no b.party)) := by
  letI := Bad.of z.fallen
  obtain ⟨m, hm⟩ := List.getElem?_of_mem hb
  have ok := (h.tidy.runs m b hm).task.1
  have tI := sid_task sid
  obtain ⟨v, at'⟩ := at'
  have atf : zf.w.committed[no]? = some (I, v) := by
    obtain ⟨u, e⟩ := gr.passed
    change z.w.committed ++ u = zf.w.committed at e
    rw [← e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 at').1, at']
  have hp := Later.past_of_rid (d := b.transcript) (by simp [sid])
  have own' := held_own (ω' := ω') h hb hp
  have e₁ : (redoRun z.w ω' b).party = b.party := by rw [redoRun_eq]
  have e₂ : (redoRun z.w ω' b).transcript = b.transcript := by rw [redoRun_eq]
  simp only [entry_out, e₁, e₂, redo_committed, Transcript.after_t, tI, ← own'.1, ← own'.2] at crew flat ⊢
  by_cases pj : Patched j b.transcript.task
  · obtain ⟨yf, hy, X, S⟩ := side goal h sub fed gr hb kept index pj atf sid
    have keeper := h.tidy.keeper (h.ok goal.fit) hb kept
    rw [pj.2, union_empty] at keeper
    rw [Task.side_of_new pj.2]
    linear_combination (norm := module) S.entry crew (own yf hy) keeper
  · have same := unpatched goal gr index pj
    have dep : tot.dep no = 0 := goal.pact.dep no _ atf (.inl (tI ▸ pj))
    rw [held_same h fed index same, added_shorn same, role_shorn same, dep, Pi.zero_apply, Pi.single_zero, add_zero,
      add_assoc _ (@Moved.added G (Bad.of P) _ _ _ _)]
    congr 1
    have lt : no < nf.moved.length := goal.inv.fed.length ▸ (List.getElem?_eq_some_iff.1 atf).1
    have hy := List.getElem?_eq_getElem lt
    by_cases old : b.transcript.task.receivers = ∅
    · have far : G.committee j ≠ b.transcript.task.committee := fun e => pj ⟨e, old⟩
      have out : j ∉ b.transcript.task.holders := fun e => far (home_eq ok (Task.holders_subset _ e))
      have cut : b.transcript.task.holders \ insert j P = b.transcript.task.holders \ P := sdiff_insert_of_notMem out _
      have nr : role P j b.transcript.task y.own (ω k) b.party = 0 :=
        if_neg fun e => out (mem_sdiff.1 (mem_of_min (leader_iff.1 e.2.2))).1
      rw [added_eq ok old, added_eq ok old, crew, cut, zeroOn_other far, nr, sub_self, zero_smul, add_zero, add_zero]
    · have := (goal.inv.fed.moved no _ atf _ hy).2.2.1 (tI ▸ old)
      have hid := goal.pact.total no _ atf _ hy
      have lv : loose Sx I.1 no = fun _ => 3 := by
        rw [tI]; generalize b.transcript.task = t at old
        cases t <;> first | rfl | exact absurd rfl old
      change Hidden _ (loose Sx I.1 no) _ at hid
      rw [lv, this, sub_zero] at hid
      rw [added_hand old, added_hand old, hid.eq_zero, flat old, role, if_neg fun e => old e.1]
      simp
/-- The MAC keys of an entry are those of the commit point. -/
theorem entry_mac (sid : b.transcript.sid = some I) (at' : ∃ v, z.w.committed[no]? = some (I, v)) (zero : ∀ I ∈ z.w.committed, I.2 = 0) (pj : Patched j I.1) (out : b.party ∉ P)
    (first : ∀ yf ∈ nf.moved[no]?, yf.first = y.first) (mac : y.total .macKeys = y.first .macKeys) :
    ((@World.entryAt (Bad.of z.fallen) G z.w I b κ).out + @Moved.added G (Bad.of (insert j P)) y (ω k) b.transcript.afterCommit.task b.party) .macKeys =
      tot.mac no b.party := by
  letI := Bad.of z.fallen
  obtain ⟨m, hm⟩ := List.getElem?_of_mem hb
  have ok := (h.tidy.runs m b hm).task.1
  have tI := sid_task sid
  obtain ⟨v, at'⟩ := at'
  have atf : zf.w.committed[no]? = some (I, v) := by
    obtain ⟨u, e⟩ := gr.passed
    change z.w.committed ++ u = zf.w.committed at e
    rw [← e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 at').1, at']
  have hp := Later.past_of_rid (d := b.transcript) (by simp [sid])
  have own' := (held_own (ω' := ω') h hb hp).1
  have none : (z.w.committed.lookup I).getD 0 = 0 := by
    rcases e : z.w.committed.lookup I with _ | v
    · rfl
    · obtain ⟨l₁, l₂, e', -⟩ := List.lookup_eq_some_iff.1 e
      exact zero (I, v) (by simp [e'])
  rw [tI] at pj
  obtain ⟨yf, hy, X, S⟩ := side goal h sub fed gr hb kept index pj atf sid
  have keeper := h.tidy.keeper (h.ok goal.fit) hb kept
  rw [pj.2, union_empty] at keeper
  have hi : b.party ∈ X.d.task.holders \ P := S.task ▸ mem_sdiff.2 ⟨keeper, out⟩
  have hi' : b.party ∈ b.transcript.task.parties \ P := mem_sdiff.2 ⟨Task.holders_subset _ keeper, out⟩
  have e₁ := congrFun (S.kept.out _ hi) .macKeys
  have e₂ := S.kept.mac _ hi
  rw [← S.left _ hi', ← S.right _ hi', S.out, S.task] at e₁
  rw [← S.right _ hi', S.out, S.task] at e₂
  have t₁ := (goal.pact.total no _ atf yf hy).other .macKeys nofun nofun
  have t₂ := (goal.inv.fed.first no _ atf yf hy).2.other .macKeys nofun nofun
  rw [Pi.sub_apply, sub_eq_zero] at t₁ t₂
  rw [Transcript.after_t, added_eq ok pj.2, entry_out, none, ← own', e₂]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Pi.single_eq_of_ne (show Output.macKeys ≠ .pad from nofun),
    Pi.single_eq_of_ne (show Output.macKeys ≠ .wideMask from nofun), add_zero, e₁, mac, t₁, t₂, first yf hy]
  rw [sub_smul]; abel
end
end MoulinHelped.Adaptive.More
