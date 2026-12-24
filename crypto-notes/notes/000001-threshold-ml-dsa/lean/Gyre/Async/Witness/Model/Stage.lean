import Gyre.Async.Witness.Model.Test

namespace Gyre.Async

namespace Wit

abbrev Sigs := List (Ev ℕ (Signed ℕ Z))

instance : DecidableEq (Ev ℕ (Signed ℕ Z)) := fun a b =>
  decidable_of_iff (a.pid = b.pid ∧ a.p = b.p ∧ a.x = b.x) (by cases a; cases b; simp)

instance : Nonempty St := ⟨State.init⟩

def fresh (k : ℕ) (sigs : Sigs) : St := ⟨List.replicate k ⟨0, 0, false, fun _ => [], []⟩, [], sigs⟩

def graft (σ τ : St) : St := ⟨σ.procs ++ τ.procs.drop σ.procs.length, σ.net ++ τ.net, τ.sigs⟩

def shiftNet (n : ℕ) : Ac → Ac
  | .arrive pid idx => .arrive pid (n + idx)
  | a => a

def Idle (k : ℕ) (τ : St) : Prop := τ.procs.take k = List.replicate k ⟨0, 0, false, fun _ => [], []⟩

variable {c : Ctx Z Z ℕ} {F : Faults} {σ τ : St}

theorem Idle.le {k : ℕ} (h : Idle k τ) : k ≤ τ.procs.length := by
  have := congrArg List.length h
  simp only [List.length_take, List.length_replicate] at this
  omega

theorem running_graft (h : Idle σ.procs.length τ) {pid : ℕ} {x : Proc ℕ Z} (hx : τ.running pid = some x) :
    σ.procs.length ≤ pid ∧ (graft σ τ).running pid = some x := by
  have hk : σ.procs.length ≤ pid := by
    by_contra hlt
    have h1 : (τ.procs.take σ.procs.length)[pid]? = τ.procs[pid]? := List.getElem?_take_of_lt (by omega)
    rw [h, List.getElem?_replicate, if_pos (by omega)] at h1
    simp only [State.running, ← h1] at hx
    cases hx
  refine ⟨hk, ?_⟩
  simp only [State.running, graft] at hx ⊢
  rw [List.getElem?_append_right hk, List.getElem?_drop, Nat.add_sub_cancel' hk]
  exact hx

theorem set_graft (h : Idle σ.procs.length τ) {pid : ℕ} (hk : σ.procs.length ≤ pid) (y : Proc ℕ Z) :
    (τ.procs.set pid y).take σ.procs.length = List.replicate σ.procs.length ⟨0, 0, false, fun _ => [], []⟩ ∧
      (graft σ τ).procs.set pid y = σ.procs ++ (τ.procs.set pid y).drop σ.procs.length := by
  refine ⟨by rw [List.take_set_of_le hk]; exact h, ?_⟩
  simp only [graft]
  rw [List.set_append_right _ _ hk, List.drop_set, if_neg (by omega)]

theorem add_graft (h : Idle σ.procs.length τ) {pid : ℕ} (hk : σ.procs.length ≤ pid) (x : Proc ℕ Z) (r : Res ℕ Z) :
    Idle σ.procs.length (τ.add pid x r) ∧ (graft σ τ).add pid x r = graft σ (τ.add pid x r) := by
  refine ⟨(set_graft h hk _).1, ?_⟩
  simp only [State.add]
  rw [(set_graft h hk _).2]
  simp only [graft, List.append_assoc]

theorem step_graft {a : Ac} {τ' : St} (h : Idle σ.procs.length τ) (hs : c.step F a τ = some τ') :
    Idle σ.procs.length τ' ∧ c.step F (shiftNet σ.net.length a) (graft σ τ) = some (graft σ τ') := by
  have hau : c.auth (graft σ τ) = c.auth τ := rfl
  cases a
  case start p life =>
    have hl : (graft σ τ).procs.length = τ.procs.length := by
      have := h.le
      simp only [graft, List.length_append, List.length_drop]
      omega
    simp only [Ctx.step, shiftNet, hl] at hs ⊢
    split at hs
    · cases hs
    · next hp =>
      cases hs
      refine ⟨by simp only [Idle]; rw [List.take_append_of_le_length h.le]; exact h, ?_⟩
      rw [if_neg hp]
      simp only [graft, List.drop_append_of_le_length h.le, List.append_assoc]
  case stop pid =>
    simp only [Ctx.step, shiftNet, Option.map_eq_some_iff] at hs ⊢
    obtain ⟨x, hx, rfl⟩ := hs
    obtain ⟨hk, hx'⟩ := running_graft h hx
    exact ⟨(set_graft h hk _).1, x, hx', by rw [(set_graft h hk _).2]; rfl⟩
  case loc pid b =>
    simp only [Ctx.step, shiftNet, Option.bind_eq_some_iff, Option.map_eq_some_iff, hau] at hs ⊢
    obtain ⟨x, hx, r, hr, rfl⟩ := hs
    obtain ⟨hk, hx'⟩ := running_graft h hx
    exact ⟨(add_graft h hk x r).1, x, hx', r, hr, (add_graft h hk x r).2⟩
  case arrive pid idx =>
    simp only [Ctx.step, shiftNet, Option.bind_eq_some_iff, hau] at hs ⊢
    obtain ⟨x, hx, y, hy, hs⟩ := hs
    obtain ⟨hk, hx'⟩ := running_graft h hx
    split at hs
    · next hp =>
      cases hs
      refine ⟨(add_graft h hk x _).1, x, hx', y, ?_, by rw [if_pos hp, (add_graft h hk x _).2]⟩
      simp only [graft]
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact hy
    · cases hs
  case read pid w e =>
    simp only [Ctx.step, shiftNet, Option.bind_eq_some_iff, hau] at hs ⊢
    obtain ⟨x, hx, hs⟩ := hs
    obtain ⟨hk, hx'⟩ := running_graft h hx
    split at hs
    · next hp =>
      cases hs
      exact ⟨(set_graft h hk _).1, x, hx', by rw [if_pos hp, (set_graft h hk _).2]; rfl⟩
    · cases hs
  all_goals
    simp only [Ctx.step, shiftNet, Option.bind_eq_some_iff, hau] at hs ⊢
    obtain ⟨x, hx, hs⟩ := hs
    obtain ⟨hk, hx'⟩ := running_graft h hx
    split at hs
    · next hp =>
      cases hs
      exact ⟨(add_graft h hk x _).1, x, hx', by rw [if_pos hp, (add_graft h hk x _).2]⟩
    · cases hs

theorem had_graft_left {y : Fact ℕ Z} (τ : St) (h : σ.Had y) : (graft σ τ).Had y := by
  obtain ⟨x, hx, hy⟩ := h
  exact ⟨x, List.mem_append_left _ hx, hy⟩

theorem mem_graft (h : Idle σ.procs.length τ) {x : Proc ℕ Z} (hx : x ∈ τ.procs) {y : Fact ℕ Z} (hy : y ∈ x.mem) :
    x ∈ (graft σ τ).procs := by
  rw [← List.take_append_drop σ.procs.length τ.procs, h] at hx
  rcases List.mem_append.1 hx with hx | hx
  · rw [(List.mem_replicate.1 hx).2] at hy
    cases hy
  · exact List.mem_append_right _ hx

theorem had_graft_right (h : Idle σ.procs.length τ) {y : Fact ℕ Z} (hy : τ.Had y) : (graft σ τ).Had y := by
  obtain ⟨x, hx, hy⟩ := hy
  exact ⟨x, mem_graft h hx hy, hy⟩

theorem noLuck_graft (h1 : c.NoLuck σ) (h2 : c.NoLuck τ) : c.NoLuck (graft σ τ) := by
  have hy : ∀ {y}, (graft σ τ).Had y → σ.Had y ∨ τ.Had y := fun ⟨x, hx, hy⟩ =>
    (List.mem_append.1 hx).imp (fun h => ⟨x, h, hy⟩) fun h => ⟨x, List.mem_of_mem_drop h, hy⟩
  exact ⟨fun s b sts h => (hy h).elim (h1.1 s b sts) (h2.1 s b sts), fun dg h => (hy h).elim (h1.2.1 dg) (h2.2.1 dg),
    fun s st j pf h => (hy h).elim (h1.2.2.1 s st j pf) (h2.2.2.1 s st j pf),
    fun s st j k Ds pf xs h => (hy h).elim (h1.2.2.2 s st j k Ds pf xs) (h2.2.2.2 s st j k Ds pf xs)⟩

def Stage (c : Ctx Z Z ℕ) (F : Faults) (k : ℕ) (top : Sigs) (P : St → Prop) (σ : St) : Prop :=
  c.Reachable F σ ∧ c.NoLuck σ ∧ σ.procs.length = k ∧ σ.sigs.take top.length = top ∧ P σ

noncomputable def playOn (c : Ctx Z Z ℕ) (F : Faults) (k : ℕ) (top : Sigs) (P : St → Prop)
    (ps : List (St → List Ac)) (t : St → Bool) : Bool :=
  playK c F ps (fresh k (top ++ (Classical.epsilon (Stage c F k top P)).sigs.drop top.length))
    fun τ => noLuckIn c τ && t τ

theorem playOn_reach (hc : PreFree c) {k : ℕ} {top : Sigs} {P : St → Prop} {ps : List (St → List Ac)} {t : St → Bool}
    (h0 : ∃ σ, Stage c F k top P σ) (h : playOn c F k top P ps t = true) :
    ∃ σ τ, P σ ∧ t τ = true ∧ Idle σ.procs.length τ ∧ c.Reachable F (graft σ τ) ∧ c.NoLuck (graft σ τ) := by
  obtain ⟨hr, hl, hk, ht, hP⟩ := Classical.epsilon_spec h0
  unfold playOn at h
  generalize Classical.epsilon (Stage c F k top P) = σ at h hr hl hk ht hP
  subst hk
  have e : top ++ σ.sigs.drop top.length = σ.sigs := by
    conv_lhs => rw [← ht]
    rw [List.length_take, List.drop_eq_drop_min, Nat.min_assoc, Nat.min_self, ← List.drop_eq_drop_min]
    exact List.take_append_drop _ _
  rw [e] at h
  obtain ⟨τ, ⟨h1, h2⟩, h3⟩ := playK_inv (R := fun τ => Idle σ.procs.length τ ∧ c.Reachable F (graft σ τ))
    (fun a τ τ' h1 h2 => ⟨(step_graft h1.1 h2).1, Relation.ReflTransGen.tail h1.2 ⟨_, (step_graft h1.1 h2).2⟩⟩)
    ⟨by simp [Idle, fresh], by simpa [graft, fresh] using hr⟩ h
  rw [Bool.and_eq_true] at h3
  exact ⟨σ, τ, hP, h3.2, h1, h2, noLuck_graft hl (noLuckIn_sound hc h3.1)⟩

def endsWith (k : ℕ) (top : Sigs) (σ : St) : Bool := decide (σ.procs.length = k ∧ σ.sigs.take top.length = top)

theorem stage_first (hc : PreFree c) {k : ℕ} {top : Sigs} {P : St → Prop} {ps : List (St → List Ac)} {t : St → Bool}
    (h : playK c F ps State.init (fun σ => noLuckIn c σ && (endsWith k top σ && t σ)) = true)
    (hP : ∀ σ, t σ = true → P σ) : ∃ σ, Stage c F k top P σ := by
  obtain ⟨σ, hσ, h⟩ := play_reach h
  simp only [Bool.and_eq_true, endsWith, decide_eq_true_eq] at h
  exact ⟨σ, hσ, noLuckIn_sound hc h.1, h.2.1.1, h.2.1.2, hP σ h.2.2⟩

theorem stage_next (hc : PreFree c) {k k' : ℕ} {top top' : Sigs} {P P' : St → Prop} {ps : List (St → List Ac)}
    {t : St → Bool} (h0 : ∃ σ, Stage c F k top P σ)
    (h : playOn c F k top P ps (fun τ => endsWith k' top' τ && t τ) = true)
    (hP : ∀ σ τ, P σ → t τ = true → Idle σ.procs.length τ → P' (graft σ τ)) : ∃ σ, Stage c F k' top' P' σ := by
  obtain ⟨σ, τ, h1, h2, h3, h4, h5⟩ := playOn_reach hc h0 h
  simp only [Bool.and_eq_true, endsWith, decide_eq_true_eq] at h2
  refine ⟨_, h4, h5, ?_, h2.1.2, hP σ τ h1 h2.2 h3⟩
  have := h3.le
  simp only [graft, List.length_append, List.length_drop]
  omega

theorem fails_of_stage (hg : c.Good) (hc : PreFree c) {k : ℕ} {top : Sigs} {P Q : St → Prop}
    {ps : List (St → List Ac)} {t : St → Bool} (h0 : ∃ σ, Stage c F k top P σ) (h : playOn c F k top P ps t = true)
    (hq : ∀ σ τ, P σ → t τ = true → Idle σ.procs.length τ → ¬ Q (graft σ τ)) : c.Fails F Q := by
  obtain ⟨σ, τ, h1, h2, h3, h4, h5⟩ := playOn_reach hc h0 h
  exact ⟨hg, _, h4, h5, hq σ τ h1 h2 h3⟩

end Wit

end Gyre.Async
