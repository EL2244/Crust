import MoulinMajority.Sealed.OnBytes.Chosen.Witness.SignsSteps
/-! # The steps of a machine in the run that signs -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making.Seen
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinMajority.ByteMove.Run (Tri Sit zeros commonOf privateOf listOf handOf sumOf Plain)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinMajority.ByteMove.Run (ownOf outOf)
open MoulinMajority.Witness (servedLog servedW)
open MoulinMajority.Linking (Follows)
open MoulinMajority.Sealed.Seen (eval_send eval_asked)
variable {S : Plot} {U : Sequel} {j : Sit} {n : ℕ} {a : (x : Wish Tri) → x.Ans}

/-- The number of steps under the identifier of the batch at level n. -/
def ageAt (n : ℕ) : ℕ := if n ≤ 48 then n - 29 else n - 30
variable (S U) in
/-- The move for party j at level n: key generation, the batch, the approval, and the phase. -/
def moveAt (n : ℕ) (j : Sit) : Command (types Tri Unit) ⊕ Bid := if n < 28 then .inr (bid S n j) else if n = 28 then .inr (.open 1 (encode partsB) 0 0 []) else
  if n = 48 then .inl (.sign (asked S.key)) else .inr (.feed 1 (feedB S U (ageAt n) j))
variable (S U) in
def markAt (n : ℕ) : Option (Task Tri × Dig × ℕ) := if n = 0 ∨ n = 28 ∨ n = 48 then none else if n < 28 then some (tK, 0, n - 1) else some (tB S.key, one, ageAt n)
variable (S U) in
/-- The desk of party j at level n. -/
structure Placed (n : ℕ) (j : Sit) (d : Desk Tri) : Prop where
  (armed : d.armed = if n ≤ 48 then [] else [asked S.key]) (none₀ : n = 0 → d.procs 0 = none) (none₁ : n ≤ 28 → d.procs 1 = none)
  making : ∀ k, n = k + 1 → k < 27 → ∃ x ∈ d.procs 0, Sits S k j x ∧ x.proc.parts = parts
  named : if n < 28 then d.named = [] else ∃ ring, d.named = [(zeros 64, S.key, U.v j, ring)]
  batch : 29 ≤ n → ∃ x ∈ d.procs 1, x.share = U.v j ∧ Stand S U (ageAt n) j x.proc
theorem put_one {β : Type} {d : DecidableEq ℕ} (f : ℕ → Option β) (v : β) : v ∈ @update _ _ d f 1 (some v) 1 := @update_self _ _ d 1 (some v) f
theorem on_batch {key : KeyInfo} (x : Seat Tri) (h : x.proc.t = tB key) :
    (∀ y, x.reads j W y = .layer <$> old x.ring (x.proc.reads j (formOf W) [(j, key, x.share)] y)) ∧ ∀ ar z, x.take j W ar (.layer z) =
      Option.map (fun y => (y.1, { x with proc := y.2 }, none)) <$> old x.ring (x.proc.take j (formOf W) [(j, key, x.share)] ar z) := by
  obtain ⟨⟨t, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩ := x
  dsimp only at h; subst h
  exact ⟨fun _ => rfl, fun _ _ => rfl⟩
theorem moves (ok : S.Ok) (ok' : U.Ok S) (form : FormPart) (form' : FormNext) (q : Calm S.g S.T U.T j a) (hn : n < 55) {d : Desk Tri} (h : Placed S U n j d) :
    let y := eval a (d.step j W (orderBy S.key (moveAt S U n j)))
    Placed S U (n + 1) j y.2 ∧ y.1.mark = markAt S n ∧ (n = 27 → y.1.stored = some S.key) ∧
      (n = 50 → ∃ z, y.1.word = .octets (MoulinMajority.pack [(true, 1536)] (U.BW 1 j).toCoordinator ++ z)) ∧
      (n = 54 → y.1.word = .octets (MoulinMajority.pack [(true, 1280)] (U.BW 5 j).toCoordinator)) ∧
      if n = 27 then y.1.name = zeros 64 ∧ y.1.cohort = zeros 64 else y.1.stored = none := by
  obtain ⟨ar, h₀, h₁, mk, nm, bt⟩ := h
  unfold moveAt markAt
  by_cases c₁ : n < 28
  · rw [if_pos c₁] at nm ⊢; rw [if_pos (by omega)] at ar
    rcases n with _ | n
    · have hold : d.holds W tK parts = some (0, fun _ => none) := by simp only [Desk.holds, form.shape, if_true]
      have mem : j ∈ everyone tK := mem_union_left _ (by rw [show tK.parties = univ from MoulinMajority.Witness.trio_on_zero]; exact mem_univ j)
      simp only [bid, if_true, orderBy, Sum.map_inr, orderOf, Desk.step, hold]
      rw [if_pos ⟨h₀ rfl, MoulinMajority.Witness.mk0_ok, mem⟩, eval_bind, show eval a (wish (.cohort _)) = a (.cohort _) from rfl, q.cohort,
      if_neg (fun h => h.2 (List.ofFn_const 64 0).symm), eval_bind, show eval a (wish (.old _ (.nonce _))) = a (.old _ (.nonce _)) from rfl, q.nonce, eval_bind, eval_pure]
      refine ⟨⟨ar, nofun, fun _ => h₁ (by omega), fun k e _ => ?_, nm, by omega⟩, rfl, nofun, nofun, nofun, (if_neg (by omega)).mpr rfl⟩
      obtain rfl : k = 0 := by omega
      refine ⟨_, put_at d.procs _, ?_⟩
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, nofun⟩, rfl⟩
    obtain ⟨x, hx, sit, hp⟩ := mk n rfl (by omega)
    obtain ⟨w, b, y, e, dp, sit', hp', st⟩ := takes_with ok ok' form q (by omega) sit hp
    simp only [bid, if_neg (Nat.succ_ne_zero n), orderBy, Sum.map_inr, orderOf, Desk.step, Nat.add_sub_cancel, Desk.give, Option.mem_def.1 hx, Option.elim, eval_bind, ar, e,
      eval_pure, if_neg dp, nm]
    refine ⟨⟨(if_pos (by omega)).symm, nofun, fun _ => h₁ (by omega), fun k u v => ?_, ?_, by omega⟩, ?_, fun u => ?_, by omega, by omega, ?_⟩
    · obtain rfl : k = n + 1 := by omega
      exact ⟨_, put_at d.procs _, sit', hp'⟩
    · by_cases u : n = 26
      · rw [if_pos u] at st; rw [if_neg (by omega)]
        obtain ⟨r, rfl⟩ := st
        exact ⟨r, by rw [show b.proc.th = 0 from sit'.th]; exact congrArg (fun z => [(z, S.key, U.v j, r)]) (List.ofFn_const 64 0)⟩
      · rw [if_neg u] at st; rw [if_pos (by omega), st]; rfl
    · rw [if_neg (by omega), if_pos c₁, show b.proc.t = tK from sit'.task, show b.proc.rid = 0 from sit'.rid, sit.age]
    · rw [if_pos (by omega)] at st
      obtain ⟨r, rfl⟩ := st; rfl
    · by_cases u : n = 26
      · rw [if_pos u] at st; rw [if_pos (by omega)]
        obtain ⟨r, rfl⟩ := st
        exact ⟨(congrArg List.ofFn (show b.proc.th = 0 from sit'.th)).trans (List.ofFn_const 64 0), congrArg (·.getD 3 []) hp'⟩
      · rw [if_neg u] at st; rw [if_neg (by omega), st]; rfl
  rw [if_neg c₁] at nm ⊢
  obtain ⟨ring, nm⟩ := nm
  have nm' {m} (h : ¬ m < 28) : if m < 28 then d.named = [] else ∃ ring, d.named = [(zeros 64, S.key, U.v j, ring)] := (if_neg h).mpr ⟨ring, nm⟩
  by_cases c₂ : n = 28
  · subst c₂
    have hold : d.holds W (tB S.key) partsB = some (U.v j, ring) := by simp [Desk.holds, form'.shape, nm]
    simp only [if_true, orderBy, Desk.step, hold]
    rw [if_pos ⟨h₁ le_rfl, MoulinMajority.Witness.tb_ok S.key ok'.home, mem_union_left _ (mem_univ j)⟩, eval_bind, if_neg (fun h => h.1 trivial), eval_bind,
      show eval a (wish (.old _ (.nonce _))) = a (.old _ (.nonce _)) from rfl, q.nonce, eval_bind, eval_pure]
    refine ⟨⟨ar, nofun, by omega, by omega, nm' (by omega), fun _ => ⟨_, put_one d.procs _, ?_⟩⟩, by simp, nofun, nofun, nofun, (if_neg (by omega)).mpr rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, nofun, nofun, nofun, nofun⟩
  rw [if_neg c₂]
  obtain ⟨x, hx, sh, st⟩ := bt (by omega)
  by_cases c₃ : n = 48
  · subst c₃
    exact ⟨⟨congrArg (asked S.key :: ·) ar, nofun, by omega, by omega, nm' (by omega), fun _ => ⟨x, hx, sh, st⟩⟩, rfl, nofun, nofun, nofun, (if_neg (by omega)).mpr rfl⟩
  have ag : ageAt (n + 1) = ageAt n + 1 := by unfold ageAt; split_ifs <;> omega
  obtain ⟨w, b, e, dp, st', wd⟩ := takesB (κ := x.ring) ok' form' q (n := ageAt n) (by unfold ageAt; split_ifs <;> omega) st (armed := d.armed) fun u => by
    rw [ar, if_neg (by unfold ageAt at u; split_ifs at u <;> omega)]
  have tk : eval a (x.take j W d.armed (eval a (x.reads j W (feedB S U (ageAt n) j)))) = some (w, { x with proc := b }, none) := by
    rw [(on_batch x st.task).1, eval_map, eval_olds, (on_batch x st.task).2, eval_map, eval_olds, sh, e]; rfl
  simp only [if_neg c₃, orderBy, Sum.map_inr, orderOf, Desk.step, Desk.give, Option.mem_def.1 hx, Option.elim, eval_bind, tk, eval_pure, if_neg dp, Option.map_none, Option.toList_none,
    List.append_nil]
  have fc : ∀ y : Feed, y.slot = 1 → ∀ z : Seat Tri, z.proc.memory = b.memory → (Desk.mk d.armed d.named (update d.procs 1 (some z))).face 1 y = faceOf b.memory 1 := fun y u z v => by
    simp only [Desk.face, update_self, Option.elim, u, v]
  refine ⟨⟨by rw [ar]; split_ifs <;> first | rfl | omega, nofun, by omega, by omega, nm' (by omega), fun _ => ⟨_, put_one d.procs _, sh, ag ▸ st'⟩⟩, ?_, by omega, fun u => ?_, fun u => ?_, (if_neg (by omega)).mpr trivial⟩
  · rw [if_neg (by omega), if_neg c₁, show b.t = tB S.key from st'.task, show b.rid = one from (st'.named (by omega)).1, st.age]
  · subst u
    obtain ⟨tags, rfl⟩ := wd (by decide)
    obtain ⟨_, p, _, _, _, _, p1, _, _, _, _, _, ph, _⟩ := st'.wave (by decide)
    obtain ⟨z, v⟩ := form'.second S.key (faceAt p) j (U.BW 1 j) tags ph
    refine ⟨z, ?_⟩
    rw [fc _ rfl _ rfl, show faceOf b.memory 1 = faceAt p by simp only [faceOf, show b.memory.phases 1 = some p from p1]]
    exact congrArg Word.octets v
  · subst u
    obtain ⟨tags, rfl⟩ := wd (by decide)
    obtain ⟨_, p, s, _, _, _, p1, _, _, _, _, hd, ph, ls⟩ := st'.wave (by decide)
    obtain ⟨y, y₁, y₂⟩ := ok'.taken
    rw [fc _ rfl _ rfl, show faceOf b.memory 1 = faceAt p by simp only [faceOf, show b.memory.phases 1 = some p from p1]]
    refine congrArg Word.octets (form'.sixth S.key (faceAt p) j (U.BW 5 j) tags y ok'.home ph ?_ y₂)
    rw [show (faceAt p).past = p.transcript.past by simp only [faceAt, hd], ls rfl]; exact y₁
end MoulinMajority.Sealed.OnBytes.Chosen.Making.Seen
