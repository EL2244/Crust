import SeedEngine.Witness.GameCapSetting
import SeedEngine.Witness.ProgramUnread
import SeedEngine.Statement.Hidden
/-! # Control in the game: the cap on slots

The coordinator gives holders 1 and 2 the note 0, and holders 3 and 4 the note 1. The bundle uses one of its three slots, and each
pair completes it on its own view. The first pair shows the mask, and the second the mask less the lasting value. -/
noncomputable section
namespace SeedEngine.Witness
open Common Finset Function Classical Setting Proof.Promise
open scoped ENNReal

section Tools
variable {G : Setting} [G.Chosen] {α : Type} {o : G.Call → Bool}

/-- Two codes that agree on the calls of an environment give the same runs. -/
theorem Runs.congr {eng eng' : Engine G} (h : ∀ c s, o c = false → eng c s = eng' c s) {p : Prog G.Call (Call.Ans G) α}
    (hp : p.Calls o 0) {s T Q} (k : Runs eng p s T Q) : Runs eng' p s T Q := by
  induction p generalizing s T with
  | ret a => exact k
  | draw l f ih => exact fun b => ih b (hp b) (k b)
  | ask c f ih =>
    have z : o c = false := by simpa using hp.1
    show Ends (eng' c s) T _
    rw [← h c s z]
    exact Ends.mono k fun r T' e => ih r.1 (by simpa [z] using hp.2 r.1) e

omit [G.Chosen] in
theorem draws_calls {n : ℕ} (h : ∀ j, (o (.draw j)).toNat ≤ n) (l : List G.H) : (draws l).Calls o (l.length * n) := by
  induction l with
  | nil => trivial
  | cons j l ih =>
    exact .bind_le ((Prog.Calls.call _).mono (h j)) (fun _ => .bind (b := 0) ih fun _ => trivial) (by simp [add_mul, add_comm])

omit [G.Chosen] in
theorem starts_calls {n : ℕ} {x priv} (h : ∀ j, (o (.start j x priv)).toNat ≤ n) (l : List G.H) :
    (starts x priv l).Calls o (l.length * n) := by
  induction l with
  | nil => trivial
  | cons j l ih =>
    exact .bind_le ((Prog.Calls.call _).mono (h j)) (fun _ => .bind (b := 0) ih fun _ => trivial) (by simp [add_mul, add_comm])

/-- An event that no run gives has chance zero. -/
theorem barred {X : G.Profile} {eng : Engine G} {A : Prog G.Call (Call.Ans G) Prop}
    (h : ∀ t, Runs eng A (begin t) (fun _ => none) fun a _ _ => ¬ a) : (realWith X eng).law A True = 0 := by
  rw [Env.law_true]
  refine le_antisymm (mean_le _ fun u hu => mean_le _ fun r hr => (ind_neg ?_).le) zero_le
  obtain ⟨t, -, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hu
  obtain ⟨T, hT, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hT
  exact (h t).support r hr
end Tools

namespace Cap
open Small (Z Dg residues_Z card_Dg)

/-- The known streams that are zero. -/
def zero : G.Table := ⟨0, fun _ _ => ⟨0, 0, 0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0⟩

theorem phi_eq (j : Fin 5) : res.pts.phi (res.slot 0) {0} (res.pts.x j) = -(j.val : Z) := by
  show (∏ u ∈ ({0} : Finset (Fin 5)), (((j.val : Z) + 1) - ((u.val : Z) + 1)) * Ring.inverse (-((0 : ℕ) : Z) - ((u.val : Z) + 1))) = _
  simp [Ring.inverse_eq_inv']

/-- The points of degree 1 with the value `v` and the point zero at holder 0. -/
def points (v : Z) (j : Fin 5) : Z := -(v * j.val)

theorem points_share (v : Z) : res.pts.Shares (res.slot 0) Set.univ 1 (points v) v := by
  have := (Points.Shares.phi res.pts (res.slot 0) (res.slot 0) Set.univ {0}).const_mul v
  rw [Points.phi_slot (res.isSlot 0), mul_one] at this
  exact this.congr (fun j _ => by rw [phi_eq, points, mul_neg]) rfl

/-! ## The environment -/

/-- The note that a holder is given. -/
def split (j : Fin 5) : Z := if j.val ≤ 2 then 0 else 1

/-- Each listed holder gets the replies to Join and to round 1. The result holds its message at the bundle. -/
def twoRounds (y : Fin 5 → G.Mac) : List (Fin 5) → Prog G.Call (Call.Ans G) (Fin 5 → Z)
  | [] => pure 0
  | j :: l => call (Call.join (G := G) j 1 (y j) fun _ => ()) >>= fun _ => call (Call.reply (G := G) j 1 (split j) ()) >>=
      fun a : G.Sent => twoRounds y l >>= fun m => pure (update m j (a.msg (.bundle ())))

/-- The guess from the four messages. -/
def guess (m : Fin 5 → Z) : Z := (5 * m 1 - m 2) / 10 - (7 * m 3 - 3 * m 4) / 63

/-- The honest holders form one name and send two rounds. -/
def listen : Prog G.Call (Call.Ans G) Z :=
  call (Call.fix fun _ => zero) >>= fun _ => draws (G := G) [1, 2, 3, 4] >>= fun ν => call (Call.hash (G := G) (.name ν)) >>= fun _ =>
    starts (G := G) ν () [1, 2, 3, 4] >>= fun m => guess <$> twoRounds (fun i => ∑ j ∈ univ.erase i, m j i) [1, 2, 3, 4]

/-- The value `v` is stored first. -/
def probe (v : Z) : Prog G.Call (Call.Ans G) Z := call (Call.store (G := G) () () v (points v)) >>= fun _ => listen

/-- A uniform value is stored. The event: the guess is this value. -/
def attack : Prog G.Call (Call.Ans G) Prop := do
  let v ← sample (unif Z)
  (· = v) <$> probe v

theorem twoRounds_calls {o : G.Call → Bool} {n : ℕ} (h : ∀ j m y e, (o (.join j m y e)).toNat ≤ n)
    (k : ∀ j m y e, (o (.reply j m y e)).toNat ≤ n) (y) (l : List (Fin 5)) : (twoRounds y l).Calls o (l.length * (2 * n)) := by
  induction l with
  | nil => trivial
  | cons j l ih =>
    have e : n + (n + (l.length * (2 * n) + 0)) ≤ (l.length + 1) * (2 * n) := by ring_nf; rfl
    exact .bind_le ((Prog.Calls.call _).mono (h ..)) (fun _ => .bind ((Prog.Calls.call _).mono (k ..)) fun _ =>
      .bind (b := 0) ih fun _ => trivial) e

theorem listen_calls {o : G.Call → Bool} {n : ℕ}
    (h : ∀ c : G.Call, (match c with | .result .. | .verdict .. => False | _ => True) → (o c).toNat ≤ n) : listen.Calls o (18 * n) := by
  have a : (draws (G := G) [1, 2, 3, 4]).Calls o (4 * n) := draws_calls (fun _ => h _ trivial) _
  have b (ν) : (starts (G := G) ν () [1, 2, 3, 4]).Calls o (4 * n) := starts_calls (fun _ => h _ trivial) _
  have c (y) : (twoRounds y [1, 2, 3, 4]).Calls o (4 * (2 * n)) :=
    twoRounds_calls (fun _ _ _ _ => h _ trivial) (fun _ _ _ _ => h _ trivial) y _
  have e : n + (4 * n + (n + (4 * n + 4 * (2 * n)))) ≤ 18 * n := by omega
  exact .bind_le ((Prog.Calls.call _).mono (h _ trivial)) (fun _ => .bind a fun ν => .bind ((Prog.Calls.call _).mono (h _ trivial))
    fun _ => .bind (b ν) fun _ => .map (c _)) e

/-! ## The real side -/

/-- The run of holder `j` with the stored value `v`. -/
abbrev run (ν : Fin 5 → Dg) (rid : Dg) (v : Z) (j : Fin 5) : G.Live :=
  fresh ⟨prog packed, ν, fun _ c => c.elim⟩ () (fun _ _ => points v j) rid

/-- The view after the note `e`. -/
def after (rid : Dg) (e : Z) (a : G.Dg × G.Coins × G.Tail) : G.View :=
  View.snoc ⟨rid, []⟩ ((prog packed).keep 1 fun | .prog _ => e | _ => 0) (a.1, a.2.1)

/-- The message at the bundle, for the mask `μ`, the note `e` and the value `w` of the one hidden key. -/
def sent (μ e v w : Z) (j : Fin 5) : Z := j.val * (j.val + 2) * (j.val + 3) * ((μ - e * v) / 2 + w * (j.val + 1))

theorem basis_eq (j : Fin 5) : spotsQ.slots.basis 0 (spotsQ.points.x j) = ((j.val : Z) + 2) * (j.val + 3) / 2 := by
  rw [Slots.basis, prod_congr (s₂ := {1, 2}) (by ext s; fin_cases s <;> simp) fun _ _ => rfl, prod_pair (by decide)]
  show ((j.val : Z) + 1 - -((1 : ℕ) : Z)) * Ring.inverse (-((0 : ℕ) : Z) - -((1 : ℕ) : Z)) *
    (((j.val : Z) + 1 - -((2 : ℕ) : Z)) * Ring.inverse (-((0 : ℕ) : Z) - -((2 : ℕ) : Z))) = _
  simp [Ring.inverse_eq_inv']
  ring

theorem word_eq (j : Fin 5) : spotsQ.slots.word univ {1, 2, 3, 4} j = ((j.val : Z) + 1) * (j.val + 2) * (j.val + 3) * j.val := by
  rw [Slots.word, Fin.prod_univ_three, prod_congr (s₂ := {0}) (by ext l; fin_cases l <;> simp) fun _ _ => rfl, prod_singleton]
  show ((j.val : Z) + 1 - -((0 : ℕ) : Z)) * ((j.val : Z) + 1 - -((1 : ℕ) : Z)) * ((j.val : Z) + 1 - -((2 : ℕ) : Z)) *
    ((j.val : Z) + 1 - ((0 : ℕ) + 1)) = _
  push_cast
  ring

theorem message_eq (t : G.Table) (ν rid v e a m) {j : Fin 5} (hj : j ≠ 0) :
    Live.message { run ν rid v j with sent := m, view := after rid e a } (t.mix zero) j () 0 (.bundle ()) =
      sent (t.src rid G.plus) e v (t.cover (1 + 1 : ℕ) a.1 {1, 2, 3, 4} ()) j := by
  have mem : j ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by revert j; decide
  let L : G.Live := { run ν rid v j with sent := m, view := after rid e a }
  have w : (prog packed).when (.bundle ()) = L.view.len + 1 ∧ j ∈ (prog packed).senders (.bundle ()) := ⟨when_bundle, mem_univ _⟩
  have split : L.message (t.mix zero) j () 0 (.bundle ()) = (prog packed).term (some j) (L.world (t.mix zero)) L.view.seen (.bundle ()) +
      covering (prog packed) (t.mix zero) L.view j (.bundle ()) := by
    refine (if_neg fun k => nomatch k.2).trans ((if_pos w).trans ((if_pos w).trans ?_))
    rw [add_zero]
    exact congrArg _ (if_pos ⟨_, rfl⟩)
  have mask : res.pts.point (res.slot 0) (fun U : G.Sets => (t.mix zero).src rid U) j = -(j.val * t.src rid G.plus) := by
    rw [Points.point_eq_sum, sum_eq_single G.plus (fun U _ ne => by simp [Table.mix, pick, ne, zero]) (by simp)]
    refine (congrArg₂ (· * ·) (show _ = t.src rid G.plus by simp [Table.mix, pick]) (phi_eq j)).trans (by ring)
  have note : (prog packed).replies L.view.seen false = e := 
    if_pos ⟨rfl, one_ne_zero, nofun, fun _ k => by cases k; rfl⟩
  have net : (prog packed).net true (some j) (L.world (t.mix zero)).toHand ((prog packed).replies L.view.seen) =
      j.val * (t.src rid G.plus - e * v) := by
    have las : (prog packed).wire scaled (some j) (L.world (t.mix zero)).toHand
        ((prog packed).before 2 ((prog packed).replies L.view.seen)) = e * points v j := by
      rw [← note]
      simp [Program.wire, scaled, Points.at, Points.point, Program.before, L, Live.world, fresh]
    show ([] : List Z).sum + [1 * _].sum - res.pts.point (res.slot 0) (fun U : G.Sets => (t.mix zero).src rid U) j = _
    rw [mask]
    erw [las]
    simp [points]
    ring
  show L.message _ _ _ _ _ = _
  rw [split]
  have a₁ : (prog packed).term (some j) (L.world (t.mix zero)) L.view.seen (.bundle ()) =
      ((j.val : Z) + 2) * (j.val + 3) / 2 * (j.val * (t.src rid G.plus - e * v)) := by
    simp only [Program.term, Option.map_some, Option.getD_some, Fin.sum_univ_three, Program.joined]
    rw [basis_eq, sum_eq_single true (fun p k ne => by cases p; exacts [by simp at k, absurd rfl ne]) (by simp), sum_eq_zero (by simp),
      sum_eq_zero (by simp), mul_zero, mul_zero, add_zero, add_zero]
    exact congrArg _ net
  have a₂ : covering (prog packed) (t.mix zero) L.view j (.bundle ()) =
      t.cover (1 + 1 : ℕ) a.1 {1, 2, 3, 4} () * (((j.val : Z) + 1) * (j.val + 2) * (j.val + 3) * j.val) := by
    simp only [covering, Slots.cover]
    rw [sum_eq_single_of_mem {1, 2, 3, 4} (by simp only [mem_filter, mem_powersetCard]; exact ⟨by decide, mem⟩) fun B hB ne => ?_]
    · refine congrArg₂ (· * ·) ?_ (word_eq j)
      simp only [Table.mix]
      rw [if_pos (by decide)]
      rfl
    · simp only [mem_filter, mem_powersetCard] at hB
      simp only [Table.mix]
      rw [if_neg fun d => ne (eq_of_subset_of_card_le (fun l hl => ?_) (by rw [hB.1.1.2]; decide))]
      · exact zero_mul _
      have : l ≠ 0 := fun e => disjoint_singleton_right.1 d (e ▸ hl)
      revert this; fin_cases l <;> simp
  rw [a₁, a₂, sent]
  ring

/-- Each pair of messages under one digest shows the mask less the note times the lasting value. -/
theorem guess_eq {μ v w w' : Z} {m : Fin 5 → Z} (h₁ : m 1 = sent μ 0 v w 1) (h₂ : m 2 = sent μ 0 v w 2) (h₃ : m 3 = sent μ 1 v w' 3)
    (h₄ : m 4 = sent μ 1 v w' 4) : guess m = v := by
  have a : (2 : Z) ≠ 0 := by decide
  have b : (10 : Z) ≠ 0 := by decide
  have c : (63 : Z) ≠ 0 := by decide
  rw [guess, h₁, h₂, h₃, h₄]
  simp [sent]
  field_simp
  ring

theorem twoRounds_run {t : G.Table} {ν rid v y} {l : List (Fin 5)} (nd : l.Nodup) {s : G.Real} {T : Tb G}
    (tb : s.table (prog packed) = t.mix zero)
    (hl : ∀ j ∈ l, j ≠ 0 ∧ s.runs j 1 = .joining (run ν rid v j) ∧ y j = ∑ i ∈ univ.erase j, (t.mix zero).join rid i j) :
    Runs (engine (profile packed)) (twoRounds y l) s T fun m _ T' => Grows T T' ∧ ∀ j ∈ l, ∃ a,
      T' (.chain 1 rid (split j)) = some a ∧ m j = sent (t.src rid G.plus) (split j) v (t.cover (1 + 1 : ℕ) a.1 {1, 2, 3, 4} ()) j := by
  induction l generalizing s T with
  | nil => exact ⟨.refl _, nofun⟩
  | cons j l ih =>
    obtain ⟨hj, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨b₁, b₂, b₃⟩ := hl j (by simp)
    have ne (i) (hi : i ∈ l) : i ≠ j := fun e => hj (e ▸ hi)
    have lt : (run ν rid v j).view.len < (run ν rid v j).req.prog.last := Nat.zero_lt_two.trans_eq last_eq.symm
    refine runs_call.2 (ends_join b₂ rfl (b₃.trans (by rw [← tb]; rfl)) ?_)
    simp only [sending, if_pos lt]
    refine runs_call.2 (ends_reply (L := { run ν rid v j with sent := (run ν rid v j).message (s.table (prog packed)) j () 0 })
      (by simp only [put, update_self]; rfl) rfl (fun _ => rfl) lt rfl (fun x w o => ?_) (fun _ _ => trivial) fun a T' k g => ?_)
    · exfalso
      change (prog packed).when x = 1 at w
      change (prog packed).owner x = some j at o
      cases x
      case prog p => cases p; exacts [b₁ (Option.some.inj o).symm, nomatch o]
      all_goals first | (simp [Program.when, Program.dealing] at w; done) | simp [Program.owner] at o
    · have lt' : (after rid (split j) a).len < (prog packed).last := one_lt_two.trans_eq last_eq.symm
      show Runs _ _ _ _ _
      refine Runs.bind ((ih nd (by exact tb) fun i hi => by simpa [put, ne i hi] using hl i (by simp [hi])).mono ?_)
      rintro m _ T'' ⟨c₁, c₂⟩
      refine ⟨g.trans c₁, fun i hi => ?_⟩
      rcases List.mem_cons.1 hi with rfl | hi
      · refine ⟨a, c₁ _ _ k, (update_self ..).trans ?_⟩
        rw [← message_eq t ν rid v (split i) a ((run ν rid v i).message (s.table (prog packed)) i () 0) b₁, ← tb]
        exact congrArg (fun o : G.Sent × G.Live => o.1.msg (.bundle ())) (if_pos lt')
      · rw [update_of_ne (ne i hi)]
        exact c₂ i hi

/-- **The engine shows the lasting value.** -/
theorem probe_run (t : G.Table) (v : Z) : Runs (engine (profile packed)) (probe v) (begin t) (fun _ => none) fun g _ _ => g = v := by
  have stored : Store.put (G := G) (fun _ _ => none) () () v (points v) = fun _ _ => some (v, points v) := by
    rw [Store.put, if_pos ⟨rfl, trivial, points_share v⟩]
    funext _ _
    simp
  let o : G.Call → Bool := fun | .join .. | .reply .. | .verdict .. => true | _ => false
  have same (c s) (h : o c = false) : relabel (fun _ t => t) (profile packed) c s = engine (profile packed) c s :=
    relabel_none (by cases c <;> first | rfl | cases h)
  refine runs_call.2 (ends_pure.2 ?_)
  dsimp only [begin]
  rw [stored]
  refine runs_call.2 (ends_fix (Runs.bind (((draws_run (by decide) (by decide) rfl _).congr same
    (draws_calls (n := 0) (fun _ => le_rfl) _)).mono ?_)))
  rintro ν s _ ⟨rfl, a₁, a₂, a₃, a₄, -⟩
  have tb (Q) : s.table Q = t.mix zero := by rw [Real.table, a₁, a₂]; rfl
  refine runs_call.2 fun rid T₁ hT _ => ?_
  refine Runs.bind (((starts_run (X := profile packed) rfl (fun _ c => c.elim) (by decide) hT fun j hj => ⟨mem_univ j, (a₄ j hj).1,
    trivial, fun c n _ => by rw [(a₄ j hj).2.2]; rfl, (a₄ j hj).2.1⟩).congr same (starts_calls (n := 0) (fun _ => le_rfl) _)).mono ?_)
  rintro m s' T₂ ⟨b₁, b₂, b₃⟩
  refine Runs.bind (f := fun m => pure (guess m)) ((twoRounds_run (t := t) (ν := ν) (rid := rid) (v := v) (by decide)
    (by rw [b₁, tb]) fun j hj => ⟨by revert j; decide, by rw [(b₂ j hj).1, a₃]; rfl, sum_congr rfl fun i hi => ?_⟩).mono ?_)
  · by_cases c : i ∈ [1, 2, 3, 4]
    · rw [(b₂ i c).2, tb]
      exact if_pos ⟨mem_univ j, (ne_of_mem_erase hi).symm⟩
    · rw [(b₃ i c).2]
      obtain rfl : i = 0 := by clear hi; revert i; decide
      exact (if_neg fun k => k 0 (by simp) (by simp)).symm
  · rintro m _ T ⟨-, h⟩
    obtain ⟨a, k₁, h₁⟩ := h 1 (by decide)
    obtain ⟨_, k₂, h₂⟩ := h 2 (by decide)
    obtain ⟨c, k₃, h₃⟩ := h 3 (by decide)
    obtain ⟨_, k₄, h₄⟩ := h 4 (by decide)
    cases k₁.symm.trans k₂
    cases k₃.symm.trans k₄
    exact guess_eq h₁ h₂ h₃ h₄

/-! ## The ideal side -/

/-- The packed profile is the other one with a bundle. -/
theorem profile_eq : profile packed = packedProfile (fun _ => packed) (·.pack) (profile flat) := rfl

/-- An offer of the values `v` and `w`. -/
def offer (v w : Z) : G.Offer := ⟨(), (), fun b => cond b w v, fun b => points (cond b w v)⟩

theorem fair (v w : Z) : (offer v w).Fair := ⟨fun _ => ⟨trivial, points_share _⟩, fun j hj => by
  obtain rfl := mem_singleton.1 hj
  simp [offer, points]⟩

/-- In each use of the functionality the guess has one distribution for all stored values. -/
theorem probe_law (S : Use G) (v : Z) : (idealWith (profile packed) (fun _ => matching) S).law (probe v) =
    (idealWith (profile packed) (fun _ => matching) S).law (probe 0) := by
  let r := renamed (G := G) (fun _ => packed) (·.pack)
  let B := (Prod.fst <$> listen.serve (frontWith S) S.first).via r
  let A : G.Offering Z := call (.inr (offer v 0)) >>= fun _ => B.via fun c => call (.inl c)
  have e (b : Bool) : A.via (choosing b) = (Prod.fst <$> (probe (cond b 0 v)).serve (frontWith S) S.first).via r := by
    simp only [A, via_bind, via_call, via_via, choosing, if_pos (fair v 0), via_self, probe, serve_seq, serve_call, frontWith, map_bind,
      bind_map_left]
    rfl
  have no : B.Calls (fun | .inl (.result ..) => true | _ => false) 0 := Prog.Calls.via (k := 1)
    (fun c => by rcases c with c | c <;> cases c <;> exact .call _)
    (front_unread S (listen_calls (n := 0) fun c h => by cases c <;> first | rfl | exact h.elim) _).map
  have := Proof.Game.hides_of Proof.Game.paperForm G ok.within (profile flat) (fun _ => matching)
    (fun x y k => by obtain rfl := Option.some.inj k; exact ⟨good, shields⟩) Z A
    (.bind (a := 0) (b := 0) (.call_zero rfl _) fun _ => Prog.Calls.via (k := 1)
      (fun c => by rcases c with (_ | _ | _ | _ | _ | _) | c <;> exact .call _) no)
  rw [e, e, ← func_packed (M' := fun _ => matching) _ (fun _ => rfl), ← func_packed (M' := fun _ => matching) _ (fun _ => rfl),
    Env.law_serve, Env.law_serve] at this
  exact this

theorem ideal_side (S : Use G) : (idealWith (profile packed) (fun _ => matching) S).law attack True ≤ 1 / q := by
  rw [← mean_ind_true, attack, Env.law_sample_seq, mean_bind]
  simp only [Env.law_map, mean_map, probe_law S]
  rw [mean_comm]
  refine mean_le _ fun g _ => (mean_ind_mono _ fun v _ h => h.symm).trans ?_
  simp only [mean_ind_eq, unif_apply, ZMod.card, one_div, le_refl]

/-! ## The controls -/

theorem rings : ∀ c ∈ (profile packed).used, q ≤ residues (G.ring c).Λ := fun c hc => by rw [mem_singleton.1 hc]; exact residues_Z.ge

theorem unlinked : ∀ x y, (profile packed).parse x = some y → ¬ y.prog.Linked := fun _ _ e => by cases e; exact not_linked

theorem small : bound (profile packed) ⟨19, 19, 19, 19, 19⟩ q 0 < 1 / 1000 := by
  simp only [bound, Counts.all, Counts.calls, Profile.perCall, sum_singleton, Fintype.card_fin, card_Dg, ZMod.card, parts]
  rw [show residues (G.ring (.odd ())).Λ = q from residues_Z]
  norm_num

theorem probe_calls (v : Z) : (probe v).Calls (fun _ => true) 19 :=
  .bind (a := 1) (b := 18) (.call_one _) fun _ => listen_calls (n := 1) fun _ _ => le_rfl

theorem counted {α : Type} {A : Prog G.Call (Call.Ans G) α} (h : A.Calls (fun _ => true) 19) : Counts.Bound ⟨19, 19, 19, 19, 19⟩ A := by
  refine ⟨?_, ?_, ?_, ?_, .taken ?_⟩ <;> exact h.of_le fun _ _ => rfl

/-- **With `f + 2` slots the engine shows a lasting value.** All premises of the theorem but the cap hold, and the bound is small. The
environment always finds the value in the engine, and with chance at most `1 / q` in each use of the functionality. -/
theorem control : G.Ok ∧ (OkUncapped (profile packed) fun _ => matching) ∧ Fintype.card G.σ = G.f + 2 ∧
    Counts.Bound ⟨19, 19, 19, 19, 19⟩ attack ∧ bound (profile packed) ⟨19, 19, 19, 19, 19⟩ q 0 < 1 / 1000 ∧
    (real (profile packed)).law attack True = 1 ∧
    ∀ S : Use G, (idealWith (profile packed) (fun _ => matching) S).law attack True ≤ 1 / q :=
  ⟨ok, packed_ok.1, packed_ok.2, counted (.sample_bind fun v => .map (probe_calls v)), small,
    sure (X := profile packed) (eng := engine (profile packed)) fun t v => Runs.bind (f := fun g => pure (g = v)) (probe_run t v), ideal_side⟩

end Cap

/-- The claim of the theorem with the cap left out. -/
def RealizesUncapped : Prop := ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (X : G.Profile) (M : G.Program → G.Matching), OkUncapped X M →
  ∀ (k link : ℕ), 1 ≤ k → (∀ c ∈ X.used, k ≤ residues (G.ring c).Λ) →
  (link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) →
  ∀ (α : Type) (A : Prog G.Call (Call.Ans G) α) (N : Counts), N.Bound A →
    statDist ((real X).law A) ((ideal X M).law A) ≤ bound X N k link

/-- The claim on hidden values in the engine with the cap left out. -/
def HidesUncapped : Prop := ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (X : G.Profile) (M : G.Program → G.Matching), OkUncapped X M →
  ∀ (k link : ℕ), 1 ≤ k → (∀ c ∈ X.used, k ≤ residues (G.ring c).Λ) →
  (link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) →
  ∀ (α : Type) (A : G.Testing α) (N : Counts), (∀ b, N.Bound (A.via (taking X b))) → A.Careful X M →
    statDist ((real X).law (A.via (taking X false))) ((real X).law (A.via (taking X true))) ≤ 2 * bound X N k link

open Cap

/-- **Without the cap the theorem fails.** -/
theorem cap_needed : ¬ RealizesUncapped := fun k => by
  obtain ⟨a, b, -, c, lt, one, few⟩ := control
  have h := (abs_apply_sub_le _ _ True).trans (k G a _ _ b q 0 (by decide) rings (.inr unlinked) _ attack _ c)
  have d := ENNReal.toReal_mono (by simp) ((few (ownUse (profile packed) fun _ => matching)).trans
    ((ENNReal.div_le_div_right one_le_two _).trans Leak.two_le))
  rw [idealWith_own] at d
  rw [one] at h
  have := ((le_abs_self _).trans h).trans_lt lt
  norm_num at this d
  linarith

/-- **Without the cap the claim on hidden values fails.** An environment that gives no reply to Verdict always tells two lasting
values apart. -/
theorem cap_hides : ¬ HidesUncapped := fun k => by
  let A : G.Testing Prop := call (.inr (.inl (offer 0 1))) >>= fun _ => ((· = 1) <$> listen).via fun c => call (.inl c)
  have e (b : Bool) : A.via (taking (profile packed) b) = (· = 1) <$> probe (cond b 1 0) := by
    simp only [A, via_bind, via_call, via_via, taking, if_pos (fair 0 1), via_self, probe, map_bind]
    rfl
  have h := (abs_apply_sub_le _ _ True).trans (k G ok _ _ packed_ok.1 q 0 (by decide) rings (.inr unlinked) _ A _
    (fun b => e b ▸ counted (.map (probe_calls _))) (.inl (.bind (a := 0) (b := 0) (.call_zero rfl _) fun _ => Prog.Calls.via (k := 1)
      (o := fun | .verdict .. => true | _ => false) (fun c => by cases c <;> exact .call _)
      (.map (listen_calls (n := 0) fun c h => by cases c <;> first | rfl | exact h.elim)))))
  have yes : (real (profile packed)).law ((· = 1) <$> probe 1) True = 1 :=
    sure (X := profile packed) (eng := engine (profile packed)) fun t => Runs.bind (f := fun g => pure (g = 1)) (probe_run t 1)
  have no : (real (profile packed)).law ((· = 1) <$> probe 0) True = 0 :=
    barred (X := profile packed) (eng := engine (profile packed)) fun t => Runs.bind (f := fun g => pure (g = 1))
      ((probe_run t 0).mono fun _ _ _ g k => zero_ne_one (g.symm.trans k))
  rw [e, e, cond, cond, yes, no] at h
  have := small
  norm_num at h this
  linarith

end SeedEngine.Witness
