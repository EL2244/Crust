import SeedEngine.Proof.Game.MidRoundShape
/-! Fields of the state after a round. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {i : G.H} {n : ℕ} {h : Past G} {B : G.Record} {T : G.Track} {y : G.Entry}
  {hit : Bool → Prop} {u' : G.Msg} {w : G.Replies} {z : ℕ → G.K.Λ} {pt : ℕ → G.K.Λ × G.K.Λ}

variable {Tp : Tape G}

theorem new_F : (newMid m i n h B T hit y u' w z pt Tp).2.1.F = rFunc m i n h B T y u' w := rfl
theorem new_tape : (newMid m i n h B T hit y u' w z pt Tp).2.2 = Tp := rfl
theorem new_side : (newMid m i n h B T hit y u' w z pt Tp).2.1.side = m.2.1.side := rfl
theorem new_kside : (newMid m i n h B T hit y u' w z pt Tp).2.1.kside = m.2.1.kside := rfl
theorem new_pin : (newMid m i n h B T hit y u' w z pt Tp).2.1.pin = m.2.1.pin := rfl
theorem new_opened : (newMid m i n h B T hit y u' w z pt Tp).2.1.opened = m.2.1.opened := rfl
theorem new_foul : (newMid m i n h B T hit y u' w z pt Tp).2.1.foul = m.2.1.foul := rfl
theorem new_known : (newMid m i n h B T hit y u' w z pt Tp).1.known = m.1.known := rfl
theorem new_table : (newMid m i n h B T hit y u' w z pt Tp).1.table = m.1.table := rfl
theorem new_told : (newMid m i n h B T hit y u' w z pt Tp).1.told = m.1.told := rfl
theorem new_made : (newMid m i n h B T hit y u' w z pt Tp).1.made = m.1.made := rfl
theorem rFunc_hid : (rFunc m i n h B T y u' w).hid = m.2.1.F.hid := by unfold rFunc; split_ifs <;> rfl
theorem rFunc_known : (rFunc m i n h B T y u' w).known = m.2.1.F.known := by unfold rFunc; split_ifs <;> rfl
theorem rFunc_store : (rFunc m i n h B T y u' w).store = m.2.1.F.store := by unfold rFunc; split_ifs <;> rfl
theorem rFunc_count : (rFunc m i n h B T y u' w).count = m.2.1.F.count := by unfold rFunc; split_ifs <;> rfl
theorem rFunc_stood : (rFunc m i n h B T y u' w).stood = m.2.1.F.stood := by unfold rFunc; split_ifs <;> rfl
theorem rFunc_salt : (rFunc m i n h B T y u' w).salt = m.2.1.F.salt := by unfold rFunc; split_ifs <;> rfl
theorem rFunc_went : (rFunc m i n h B T y u' w).went = m.2.1.F.went := by unfold rFunc; split_ifs <;> rfl
theorem rFunc_made : (rFunc m i n h B T y u' w).made = m.2.1.F.made := by unfold rFunc; split_ifs <;> rfl
theorem rFunc_holds : (rFunc m i n h B T y u' w).holds = m.2.1.F.holds := by unfold rFunc; split_ifs <;> rfl
theorem rFunc_streams : (rFunc m i n h B T y u' w).streams = m.2.1.F.streams := by unfold rFunc; split_ifs <;> rfl
theorem new_streams : (newMid m i n h B T hit y u' w z pt Tp).2.1.streams = m.2.1.streams := by
  funext P; show (Func.streams (rFunc m i n h B T y u' w) P, _) = _; rw [rFunc_streams]; rfl
theorem new_world (rid : G.Dg) (B' : G.Record) :
    (newMid m i n h B T hit y u' w z pt Tp).2.1.world rid B' = m.2.1.world rid B' := by
  unfold Vault.world; rw [new_streams, new_F, rFunc_streams]
theorem new_handAt (rid : G.Dg) (B' : G.Record) (a : G.Stream) :
    handAt (newMid m i n h B T hit y u' w z pt Tp).2.1 rid B' a = handAt m.2.1 rid B' a := by
  unfold handAt; rw [new_F, rFunc_streams]

theorem rFunc_records (hB : m.2.1.F.records h.rid = some B) (rid : G.Dg) : (rFunc m i n h B T y u' w).records rid =
    if rid = h.rid then some (rEnter m i h B T y u' w).2 else m.2.1.F.records rid := by
  unfold rFunc rEnter; split_ifs with a b b
  · subst b; simp [Func.note]
  · simp [Func.note, update_of_ne b]
  · rw [b, hB]
  · rfl

theorem rFunc_stand (j : G.H) (k : ℕ) : (rFunc m i n h B T y u' w).stand j k =
    if j = i ∧ k = n ∧ h.v.len ≤ h.P.depth then .going h.rid (h.v.len + 2) else m.2.1.F.stand j k := by
  unfold rFunc; by_cases a : h.v.len ≤ h.P.depth
  · simp only [if_pos a, a, and_true, put]
    by_cases e : j = i
    · subst e; by_cases e' : k = n
      · subst e'; simp
      · simp [update_of_ne e', e']
    · simp [update_of_ne e, e]
  · simp [a]

theorem new_tracks (rid : G.Dg) : (newMid m i n h B T hit y u' w z pt Tp).1.tracks rid =
    if rid = h.rid then some (newTrack m i h B T y u' w pt) else m.1.tracks rid := by
  show update m.1.tracks h.rid _ rid = _
  split_ifs with e
  · subst e; simp
  · exact update_of_ne e ..

theorem new_runs (j : G.H) (k : ℕ) : (newMid m i n h B T hit y u' w z pt Tp).1.runs j k =
    if j = i ∧ k = n then .live { copy h.L with sent := newMsg m i h B T y u' w pt } else m.1.runs j k := by
  show put m.1.runs i n _ j k = _
  unfold put; by_cases e : j = i
  · subst e; by_cases e' : k = n
    · subst e'; simp
    · simp [update_of_ne e', e']
  · simp [update_of_ne e, e]

theorem new_sent (r : ℕ) (g : G.Dg) (j : G.H) : (newMid m i n h B T hit y u' w z pt Tp).1.sent r g j =
    if r = h.v.len + 1 ∧ g = h.v.now ∧ j = i then some (newMsg m i h B T y u' w pt) else m.1.sent r g j := by
  show update m.1.sent _ _ r g j = _
  by_cases a : r = h.v.len + 1
  · subst a; rw [update_self]; by_cases b : g = h.v.now
    · subst b; rw [update_self]; by_cases d : j = i
      · subst d; simp
      · simp [update_of_ne d, d]
    · simp [update_of_ne b, b]
  · simp [update_of_ne a, a]

theorem new_msg (r : ℕ) (g : G.Dg) (j : G.H) : msg (newMid m i n h B T hit y u' w z pt Tp).1 r g j =
    if r = h.v.len + 1 ∧ g = h.v.now ∧ j = i then newMsg m i h B T y u' w pt else msg m.1 r g j := by
  unfold msg; rw [new_sent]; split_ifs <;> rfl

theorem new_hist (j : G.H) (k : ℕ) : (newGhost m Γ i n h B T y u' w pt).hist j k =
    if j = i ∧ k = n then some (h.after (.round (newMsg m i h B T y u' w pt))) else Γ.hist j k := by
  show put Γ.hist i n _ j k = _
  unfold put; by_cases e : j = i
  · subst e; by_cases e' : k = n
    · subst e'; simp
    · simp [update_of_ne e', e']
  · simp [update_of_ne e, e]

theorem new_log_ne {rid : G.Dg} (e : rid ≠ h.rid) : (newMid m i n h B T hit y u' w z pt Tp).2.1.log rid = m.2.1.log rid := by
  show update (update m.2.1.log h.rid _) h.rid _ rid = _
  rw [update_of_ne e, update_of_ne e]

/-- The log on the name of the run. -/
theorem new_log (x : G.Spot) : (newMid m i n h B T hit y u' w z pt Tp).2.1.log h.rid x =
    if x ∈ rWant m i h T then (m.2.1.log h.rid x).or (some (h.v.seen, 0, rU m i h B T x))
    else match x with
      | .part l k => if l = i ∧ k.val < rCount i h ∧ i ∉ G.plus.1 then
          (m.2.1.log h.rid (.part l k)).or (some (h.v.seen, fun a => if a < k.val then z a else 0, pt k))
        else m.2.1.log h.rid (.part l k)
      | x => m.2.1.log h.rid x := by
  show update (update m.2.1.log h.rid _) h.rid _ h.rid x = _
  rw [update_self]
  cases x with
  | part l k =>
    have : Spot.part l k ∉ rWant m i h T := fun a => (mem_filter.1 a).2.2.2
    simp only [Vault.shown, update_self, if_neg this]
  | _ => simp only [Vault.shown, update_self]

theorem new_asked (rid : G.Dg) (p : G.Place) : (newMid m i n h B T hit y u' w z pt Tp).2.1.asked rid p ↔
    m.2.1.asked rid p ∨ (rid = h.rid ∧ p ∈ rAsk m i h T ∧ .prog p ∈ rWant m i h T) := Iff.rfl

end SeedEngine.Proof.Game
