import GyreHelped.Links.Proof.Places.Cut
import GyreHelped.Engine.Proof.Lazy.Keys
/-! # Two processes whose streams agree at near places hold, deal and plan alike -/
noncomputable section
namespace GyreHelped.Links.Places
open Classical Finset Function Common GyreHelped.Engine GyreHelped.Engine.Lazy
variable {p : Setup} {L : Layer.LockField}

theorem getD_cut (l : List (Role p → ℕ → Fq)) (j : ℕ) (a : Role p) {i : ℕ} (hi : Near p i) :
    (l.map (cutNamed p)).getD j (fun _ _ => 0) a i = l.getD j (fun _ _ => 0) a i := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? with
  | none => rfl
  | some v => exact if_pos hi
/-- A process and the same with its named streams cut. -/
theorem twin_cut {k : ℕ} (d : Dealing p) (ω : Table p L) (x : Engine.Proc p k) : Twin d ω x ω (cutProc x) := by
  refine ⟨rfl, rfl, rfl, rfl, fun j a b i hi => ?_⟩
  show _ = (if b = x.party ∧ a.Bad then (x.takeNamed.map (cutNamed p)).getD j (fun _ _ => 0) a else if a = x.party ∧ b.Bad then
    (x.dealNamed.map (cutNamed p)).getD j (fun _ _ => 0) b else ω.streams x.run d j a b) i
  unfold Engine.Proc.stream
  split_ifs
  exacts [(getD_cut _ j a hi).symm, (getD_cut _ j b hi).symm, rfl]

namespace Twin
section Any
variable {k : ℕ} {d : Dealing p} {ω ω' : Table p L} {x x' : Engine.Proc p k} (h : Twin d ω x ω' x')
include h
theorem symm : Twin d ω' x' ω x := ⟨h.party.symm, h.run.symm, h.counts.symm, h.got.symm, fun j a b i hi => (h.stream j a b i hi).symm⟩
theorem low (j : ℕ) : LowStreams (x.streams ω d j) (x'.streams ω' d j) :=
  fun a b _ _ hu hn => h.stream j _ _ _ (near_place (by omega) (by omega))
theorem tape (V : List (Input k)) (j : ℕ) {i : ℕ} (hi : i < 2 ^ 27) : (x.held ω d V j).1 i = (x'.held ω' d V j).1 i := by
  unfold Engine.Proc.held
  rw [← h.party, ← h.got]
  split
  · split_ifs
    · exact LowStreams.tape (g := ⟨p.M, p.h, k⟩) (h.low j) _ _ hi
    · rfl
  · rfl
theorem tapes (V : List (Input k)) (j : ℕ) : ∀ u < 2 ^ 24, (x.held ω d V j).1 u = (x'.held ω' d V j).1 u :=
  fun _ hu => h.tape V j (by omega)
theorem covers (few : Few x) (V : List (Input k)) (j : ℕ) {i : ℕ} (hi : i < 2 ^ 26) :
    (x.held ω d V j).2 i = (x'.held ω' d V j).2 i := by
  have hc : (x.counts.getD j ⟨0, 0⟩).random ≤ 2 ^ 24 := by
    rw [List.getD_eq_getElem?_getD]
    cases e : x.counts[j]? with
    | none => exact Nat.zero_le _
    | some c => exact (few c (List.mem_of_getElem? e)).1
  unfold Engine.Proc.held
  rw [← h.party, ← h.got, ← h.counts]
  split
  · split_ifs
    · exact LowStreams.covers (g := ⟨p.M, p.h, k⟩) (h.low j) hc _ _ hi
    · rfl
  · rfl
/-- What a dealer sends, on the geometry with `k'` lanes. -/
theorem sent (k' j : ℕ) {c : Deal.Count} (hr : c.random ≤ 2 ^ 24) (hc : c.cover ≤ 2 ^ 24) (a : Fin p.M) :
    Deal.sent ⟨p.M, p.h, k'⟩ c (x.streams ω d j) a = Deal.sent ⟨p.M, p.h, k'⟩ c (x'.streams ω' d j) a :=
  funext fun i => LowStreams.sent (g := ⟨p.M, p.h, k'⟩) (h.low j) hr hc a i
end Any

theorem signOn {d : Dealing p} {ω ω' : Table p L} {x x' : Engine.Proc p p.κ} (h : Twin d ω x ω' x') (j : Fin p.M) (t : TaskNo p)
    (A : Mat) (V : List (Input p.κ)) : signOn (pubAt j) t A (x.held ω d V 0).1 (x.held ω d V 1).1 =
      signOn (pubAt j) t A (x'.held ω' d V 0).1 (x'.held ω' d V 1).1 :=
  batch_near p.toGeometry _ _ _ (h.tapes V 0) (h.tapes V 1) fun _ => Circuit.reads _ _ _ _ _ _ fun i hi => h.tape V 0 (by omega)

section Key
variable {ω ω' : Table p L} {x x' : Engine.Proc p 1} (h : Twin (.inr ()) ω x ω' x')
include h
theorem keyBatch1 : keyBatch1 ω x = keyBatch1 ω' x' := by
  funext j V
  exact batch_near (Key.geo p.M p.h) _ _ _ (h.tapes V 1) (h.tapes V 2) fun hn =>
    Key.counts.2.1 _ _ _ fun i hi => h.tapes V 1 i (by omega)
theorem mask (j : Fin p.N) {v : ℕ} (hv : v < 2 ^ 30) :
    x.maskStreams ω j (Deal.place .mask v) = x'.maskStreams ω' j (Deal.place .mask v) ∧
      x.maskStreams ω j (Deal.place .maskPad v) = x'.maskStreams ω' j (Deal.place .maskPad v) := by
  unfold Engine.Proc.maskStreams
  rw [← h.party]
  exact ⟨h.stream _ _ _ _ (near_use _ (by simp [Deal.Use.tag]) hv), h.stream _ _ _ _ (near_use _ (by simp [Deal.Use.tag]) hv)⟩
variable (sl : Key.Slots L) (hp : p.Ok) (hs : L.ℓ * sl.d ≤ 3124)
include hp hs
theorem maskSent (S : Finset (Fin p.N)) :
    Deal.maskSent S (x.maskStreams ω) (heldCount p.N sl.d) = Deal.maskSent S (x'.maskStreams ω') (heldCount p.N sl.d) := by
  have hc := heldCount_lt hp sl hs
  funext j
  exact Deal.maskSent_congr (fun v hv j => (h.mask j (by omega)).1) fun v hv => (h.mask j (by omega)).2
theorem toHolders : x.toHolders sl ω = x'.toHolders sl ω' := by
  have hc := heldCount_lt hp sl hs
  funext o
  unfold Engine.Proc.toHolders
  rw [← h.party]
  split
  · dsimp only
    rw [h.maskSent sl hp hs]
    congr 1
    exact List.map_congr_left fun v hv => Deal.masked_congr fun j => (h.mask j (by have := List.mem_range.1 hv; omega)).1
  · rfl
variable (hv : dealtValues sl ω x.run = dealtValues sl ω' x'.run)
include hv
theorem formsSent : formsSent sl ω x = formsSent sl ω' x' := by
  funext b
  have hc : dealtCount sl x.party ≤ 3140 := by
    unfold dealtCount
    split
    · omega
    · split <;> omega
  have hl := levels_length hp
  unfold Engine.formsSent
  rw [← hv, ← h.party]
  refine Deal.formSent_congr (fun c hc' f hf b' => h.stream _ _ _ _ (near_form (fun l e => ?_) (by omega)))
    fun y hy => h.stream _ _ _ _ (near_use _ (by simp [Deal.Use.tag]) ?_)
  · subst e
    simp only [Deal.forms, List.mem_cons, reduceCtorEq, List.mem_map, Deal.Form.level.injEq, exists_eq_right, false_or] at hf
    exact levels_le hp l hf
  · have : dealtCount sl x.party * (p.levels.length + 1) ≤ 3140 * 1026 := by gcongr; omega
    omega
omit hs in
theorem form (a : Role p) (b : Fin p.M) (got : List Fq) {c : ℕ} (hc : c < 3140) {f : Deal.Form} (hf : ∀ l, f = .level l → l ≤ p.M) :
    Deal.formTaken p.levels (formSeedsOf a) a.helper (dealtValues sl ω x.run a)
        (fun b' => x.stream ω (.inr ()) 0 a (.inl b')) b got c f =
      Deal.formTaken p.levels (formSeedsOf a) a.helper (dealtValues sl ω' x'.run a)
        (fun b' => x'.stream ω' (.inr ()) 0 a (.inl b')) b got c f := by
  have hl := levels_length hp
  have hi := Deal.formIndex_le p.levels c f
  have : (c + 1) * (p.levels.length + 1) ≤ 3140 * 1026 := by gcongr <;> omega
  rw [← hv]
  exact Deal.formTaken_congr (fun b' => h.stream _ _ _ _ (near_form hf (by omega)))
    (h.stream _ _ _ _ (near_use _ (by simp [Deal.Use.tag]) (by omega)))
theorem forms (V : List (Input 1)) : (x.forms sl ω V).trim p.M = (x'.forms sl ω' V).trim p.M := by
  have hk (e : Fin L.ℓ) (c : Fin sl.d) : e.val * sl.d + c.val < 3140 := by
    have := e.2; have := c.2; nlinarith
  have hb (e : Fin 16) : (if p.settingA then L.ℓ * sl.d else 0) + e.val < 3140 := by
    have := e.2; split <;> omega
  unfold Engine.Proc.forms
  rw [← h.party, ← h.got]
  split
  · split
    · simp only [Key.Forms.trim, Key.Forms.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · funext i e c
        exact h.form sl hp hv _ _ _ (hk e c) nofun
      · funext l
        split
        · rename_i hl
          funext i e c
          exact h.form sl hp hv _ _ _ (hk e c) fun l' e => by cases e; exact hl
        · rfl
      · funext a e
        exact h.form sl hp hv _ _ _ (hb e) nofun
      · funext l
        split
        · rename_i hl
          funext a e
          exact h.form sl hp hv _ _ _ (hb e) fun l' e => by cases e; exact hl
        · rfl
    · rfl
  · rfl
variable (E : Rho → Mat)
theorem keyPlan (V : List (Input 1)) : (x.keyPlan E sl ω V).map id trim = (x'.keyPlan E sl ω' V).map id trim := by
  unfold Engine.Proc.keyPlan
  rw [← h.party]
  split
  · simp only [Plan.map]
    rw [Key.plan_trim sl _ _ _ _ (levels_le hp), Key.plan_trim sl _ _ _ _ (levels_le hp), h.forms sl hp hs hv,
      keyOn_near sl _ _ _ _ _ _ _ (h.tapes V 1) (h.tapes V 2) (h.tapes V 3) (h.tapes V 4)]
  · rfl
theorem keyAt (V : List (Input 1)) : (x.keyAt E sl ω V).map id trim = (x'.keyAt E sl ω' V).map id trim := by
  unfold Engine.Proc.keyAt
  rw [← Plan.run_map, ← Plan.run_map, h.keyPlan sl hp hs hv E]
end Key
end Twin
end GyreHelped.Links.Places
