import Pingo.Engine.Statement.Quiet
import Pingo.Engine.Proof.Ideal
import Common.Tools.Calls
/-! After a first pass no honest signer sends on the name, and all outputs on it agree. -/
noncomputable section
namespace Pingo.Engine.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting}


section EndsIn
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → PMF (R x × σ)} {Good : σ → Prop}

/-- Each run whose states are all good ends in `P`. -/
def EndsIn (h : (x : Q) → σ → PMF (R x × σ)) (Good : σ → Prop) (P : α → σ → Prop) : Prog Q R α → σ → Prop
  | .ret a, s => P a s
  | .draw p k, s => ∀ b ∈ p.support, EndsIn h Good P (k b) s
  | .ask x k, s => ∀ r ∈ (h x s).support, Good r.2 → EndsIn h Good P (k r.1) r.2

theorem EndsIn.bind {P : β → σ → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {s : σ}
    (hp : EndsIn h Good (fun a s' => EndsIn h Good P (f a) s') p s) : EndsIn h Good P (p.bind f) s := by
  induction p generalizing s with
  | ret a => exact hp
  | draw p k ih => exact fun b hb => ih b (hp b hb)
  | ask x k ih => exact fun r hr g => ih _ (hp r hr g)

theorem EndsIn.mono {P P' : α → σ → Prop} (e : ∀ a s, P a s → P' a s) {p : Prog Q R α} {s : σ} (hp : EndsIn h Good P p s) :
    EndsIn h Good P' p s := by
  induction p generalizing s with
  | ret a => exact e _ _ hp
  | draw p k ih => exact fun b hb => ih b (hp b hb)
  | ask x k ih => exact fun r hr g => ih _ (hp r hr g)

theorem EndsIn.serve {k : (x : Q') → τ → Prog Q R (R' x × τ)} {J : τ → σ → Prop}
    (hk : ∀ x w s, J w s → EndsIn h Good (fun r s' => J r.2 s') (k x w) s) (p : Prog Q' R' α) {w : τ} {s : σ} (hj : J w s) :
    EndsIn h Good (fun r s' => J r.2 s') (p.serve k w) s := by
  induction p generalizing w s with
  | ret a => exact hj
  | draw p f ih => exact fun b _ => ih b hj
  | ask x f ih => exact EndsIn.bind ((hk x w s hj).mono fun r s' j => ih r.1 j)

theorem EndsIn.val {g g' : α → ℝ≥0∞} {p : Prog Q R α} {s : σ} (hp : EndsIn h Good (fun a _ => g a = g' a) p s) :
    val h Good g p s = val h Good g' p s := by
  induction p generalizing s with
  | ret a => exact hp
  | draw p k ih => exact mean_congr _ fun b hb => ih b (hp b hb)
  | ask x k ih =>
    refine mean_congr _ fun r hr => ?_
    by_cases e : Good r.2
    · rw [ih _ (hp r hr e)]
    · simp [ind_neg e]
end EndsIn

variable {s s' : Mid G} {ρ : Rules G} {i : G.Party} {ν : G.Nonce}

theorem Shape.hist (e : Shape ρ s s') {h : Entry G} (hh : s.hist i ν = some h) :
    ∃ h', s'.hist i ν = some h' ∧ h'.v.pid = h.v.pid := by
  cases e with
  | send T i' ν' h' o _ hr _ =>
    by_cases k : i = i' ∧ ν = ν'
    · obtain ⟨rfl, rfl⟩ := k
      refine ⟨h', hist_self _ _, ?_⟩
      rcases hr.next with ⟨-, z, -⟩ | ⟨r, -, -, z⟩
      · exact absurd (hh.symm.trans z) (by simp)
      · obtain rfl := Option.some.inj (hh.symm.trans z); rfl
    · exact ⟨h, (hist_ne _ _ k).trans hh, rfl⟩
  | _ => exact ⟨h, hh, rfl⟩

theorem Shape.passed (e : Shape ρ s s') {p : G.Dg} {o : G.Output} (hp : s.runs i ν = .passed p o) :
    s'.runs i ν = .passed p o := by
  have key : ∀ i' ν' r, (∀ p o, s.runs i' ν' ≠ .passed p o) → s.runs.set i' ν' r i ν = .passed p o := fun i' ν' r a =>
    (set_ne _ _ fun k => a p o (by rw [← k.1, ← k.2]; exact hp)).trans hp
  cases e with
  | table => exact hp
  | fix => exact hp
  | draw i' ν' a => exact key _ _ _ fun _ _ k => by rw [a] at k; cases k
  | stop T i' ν' _ a => exact key _ _ _ a
  | send T i' ν' h o _ hr _ => exact key _ _ _ hr.not_done
  | pass i' ν' L j v y a => exact key _ _ _ fun _ _ k => by rw [a] at k; cases k

theorem after_quiet (hs : Inv s) {h : Entry G} (hr : Ready s i ν h) (l : G.Log) : ¬ (s.after i ν h l).runs.Passed h.v.pid :=
  fun k => hr.not_passed hs ((passed_set hr.not_done (fun _ _ k => by cases k) _).1 k)

theorem start_spec (hs : Inv s) {x : G.Name} {r : Option (G.Dg × G.Out) × Mid G} (hr : r ∈ (gen ρ (.start i ν x) s).support)
    (hc : Clean r.2.tab) {pid : G.Dg} {o : G.Out} (e : r.1 = some (pid, o)) :
    ¬ r.2.runs.Passed pid ∧ ∃ h, r.2.hist i ν = some h ∧ h.v.pid = pid := by
  simp only [gen] at hr
  split_ifs at hr with k
  · split at hr
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; cases e
    · next L j e' =>
      obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      obtain ⟨c, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
      cases e
      exact ⟨after_quiet (hs.at (ro_extends ha) hc) (ready_start hs k e' ha) _, _, hist_self _ _, rfl⟩
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; cases e

theorem reply_spec (hs : Inv s) {e : G.Str} {r : G.Out × Mid G} (hr : r ∈ (gen ρ (.reply i ν e) s).support)
    (hc : Clean r.2.tab) (ne : r.1 ≠ .stop) : ∃ h, r.2.hist i ν = some h ∧ ¬ r.2.runs.Passed h.v.pid := by
  simp only [gen] at hr
  split at hr
  · next L j v h hl hh =>
    split_ifs at hr with lt
    · obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      split at hr
      · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact absurd rfl ne
      · next v' e' =>
        obtain ⟨c, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        exact ⟨_, hist_self _ _, after_quiet (hs.at (advance_extends ha) hc) (ready_reply hs hl hh lt ha e') _⟩
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact absurd rfl ne
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact absurd rfl ne

theorem Inv.one_output (hs : Inv s) {i' ν' p y y'} (a : s.runs i ν = .passed p y) (b : s.runs i' ν' = .passed p y') : y = y' := by
  obtain ⟨h, hh, e, l, all, -, rfl⟩ := hs.passed _ _ _ _ a
  obtain ⟨h', hh', e', -, -, -, rfl⟩ := hs.passed _ _ _ _ b
  rw [((hs.complete hh l fun l hl _ => all l hl).2.2.2 _ _ _ hh' (e'.symm.trans e)).2.2]

/-- What the watcher knows of a state. -/
structure Seen (w : G.Watch) (s : Mid G) : Prop where
  inv : Inv s
  calm : ¬ w.fault
  name : ∀ i ν pid, w.name i ν = some pid → ∃ h, s.hist i ν = some h ∧ h.v.pid = pid
  output : ∀ pid y, w.output pid = some y → ∃ i ν, s.runs i ν = .passed pid y

theorem Seen.step {w : G.Watch} (j : Seen w s) {c : G.Call} {r : Call.Ans G c × Mid G} (hr : r ∈ (gen ρ c s).support)
    (hi : Inv r.2) : Seen w r.2 :=
  ⟨hi, j.calm, fun i ν pid e => by
    obtain ⟨h, a, b⟩ := j.name i ν pid e
    obtain ⟨h', c, d⟩ := (j.inv.shape hr).hist a
    exact ⟨h', c, d.trans b⟩,
  fun pid y e => by
    obtain ⟨i, ν, a⟩ := j.output pid y e
    exact ⟨i, ν, (j.inv.shape hr).passed a⟩⟩

theorem holds_passed {P : Prop → Mid G → Prop} (hs : Inv s) (pid : G.Dg) (h : P (s.runs.Passed pid) s) :
    EndsIn (gen ρ) Inv P (hasPassed pid) s := fun r hr _ => by
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
  show P ((s.shown pid).map _).isSome s
  rwa [Option.isSome_map, propext (hs.shown pid)]

theorem watcher_holds (c : G.Call) (w : G.Watch) (s : Mid G) (j : Seen w s) :
    EndsIn (gen ρ) Inv (fun r s' => Seen r.2 s') (watcher c w) s := by
  cases c with
  | start i ν x =>
    intro r hr hi
    have j' := j.step hr hi
    rcases e : r.1 with _ | ⟨pid, o⟩ <;> simp only [Prog.bind]
    · exact j'
    · obtain ⟨a, h, b, c⟩ := start_spec j.inv hr hi.clean e
      refine EndsIn.bind (holds_passed hi pid (show Seen _ _ from ⟨hi, fun k => Or.elim k j.calm a, fun i' ν' p k => ?_, j'.output⟩))
      by_cases z : i' = i ∧ ν' = ν
      · obtain ⟨rfl, rfl⟩ := z
        exact ⟨h, b, c.trans (by simpa using k)⟩
      · exact j'.name _ _ _ (by simpa only [if_neg z] using k)
  | reply i ν e =>
    intro r hr hi
    have j' := j.step hr hi
    simp only [Prog.bind]
    rcases k : w.name i ν with _ | pid
    · exact j'
    · refine EndsIn.bind (holds_passed hi pid (show Seen _ _ from ⟨hi, fun z => Or.elim z j.calm fun z => ?_, j'.name, j'.output⟩))
      obtain ⟨h, a, b⟩ := reply_spec j.inv hr hi.clean z.2
      obtain ⟨h', a', rfl⟩ := j'.name _ _ _ k
      obtain rfl := Option.some.inj (a.symm.trans a')
      exact b z.1
  | result i ν =>
    intro r hr hi
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    simp only [Prog.bind]
    split
    · next y pid e k =>
      have p : s.runs i ν = .passed pid y := by
        cases z : s.runs i ν with
        | passed p o =>
          rw [z] at e; cases e
          obtain ⟨h, a, rfl, -⟩ := hi.passed _ _ _ _ z
          obtain ⟨h', a', rfl⟩ := j.name _ _ _ k
          obtain rfl := Option.some.inj (a.symm.trans a')
          rfl
        | _ => rw [z] at e; cases e
      refine ⟨hi, fun z => z.elim j.calm ?_, j.name, fun pid' y' z => ?_⟩
      · rintro ⟨y', a, ne⟩
        obtain ⟨i', ν', b⟩ := j.output _ _ a
        exact ne (hi.one_output b p)
      · by_cases q : pid' = pid
        · subst q
          simp only [update_self, Option.some.injEq] at z
          exact ⟨i, ν, z ▸ p⟩
        · exact j.output _ _ (by simpa only [update_of_ne q] using z)
    · exact j
  | _ => exact fun r hr hi => j.step hr hi

theorem watcher_calls (c : G.Call) (w : G.Watch) : (watcher c w).Calls Call.hashes (1 * c.hashes.toNat) := by
  cases c with
  | start i ν x =>
    refine ⟨le_rfl, fun r => ?_⟩
    rcases r with _ | ⟨pid, o⟩
    · trivial
    · exact ⟨le_rfl, fun _ => trivial⟩
  | reply i ν e =>
    refine ⟨le_rfl, fun r => ?_⟩
    simp only [Prog.bind]
    split
    · trivial
    · exact ⟨le_rfl, fun _ => trivial⟩
  | result i ν =>
    refine ⟨le_rfl, fun r => ?_⟩
    simp only [Prog.bind]
    split <;> trivial
  | _ => exact ⟨le_rfl, fun _ => trivial⟩

/-! ## Collisions -/

theorem clean_ro {T : Tb G} (hc : Clean T) {k : ℕ} (hk : Tab.size T ≤ k) (z : G.Hash) :
    mean (ro (Hash.law G) z T) (fun r => ind (¬ Clean r.2)) ≤ k / Fintype.card G.Dg := by
  cases e : T z with
  | some a => rw [ro_some _ e, mean_pure, ind_neg (not_not.2 hc)]; exact zero_le
  | none =>
    let S : Set G.Dg := (fun z' => ((T z').map (dig z')).getD (Classical.arbitrary _)) '' Tab.dom T
    have law : (Hash.law G z).map (dig z) = unif G.Dg := by
      cases z with
      | name x => exact PMF.map_id _
      | chain r g e =>
        refine ext_mean fun φ => ?_
        rw [mean_map]; exact (mean_unif_prod _).trans (by simp only [dig, mean_const])
    have hit := mean_unif_set S k ((Set.encard_image_le _ _).trans hk)
    rw [← law, mean_map] at hit
    rw [ro_none _ e, mean_map]
    refine le_trans (mean_ind_mono _ fun a _ bad => ?_) hit
    by_contra n
    have mem : ∀ z' a', T z' = some a' → dig z' a' ∈ S := fun z' a' h => ⟨z', by simp [Tab.dom, h], by simp [h]⟩
    refine bad fun z₁ z₂ a₁ a₂ h₁ h₂ d => ?_
    dsimp only at h₁ h₂
    by_cases k₁ : z₁ = z <;> by_cases k₂ : z₂ = z
    · rw [k₁, k₂]
    · subst k₁; rw [update_self] at h₁; rw [update_of_ne k₂] at h₂; cases h₁
      exact absurd (d ▸ mem _ _ h₂) n
    · subst k₂; rw [update_self] at h₂; rw [update_of_ne k₁] at h₁; cases h₂
      exact absurd (d ▸ mem _ _ h₁) n
    · rw [update_of_ne k₁] at h₁; rw [update_of_ne k₂] at h₂; exact hc _ _ _ _ h₁ h₂ d

/-- A step leaves the table as it is, or it is a counted call and makes one call of an oracle. -/
theorem gen_table (c : G.Call) (s : Mid G) : (gen ρ c s).map (·.2.tab) = .pure s.tab ∨
    (c.hashes ∧ ∃ z, (gen ρ c s).map (·.2.tab) = (ro (Hash.law G) z s.tab).map Prod.snd) := by
  have sends : ∀ (T : Tb G) i ν h, ((s.at T).sends ρ i ν h).map (·.2.tab) = .pure T := fun T i ν h => by
    rw [Mid.sends, PMF.map_comp]; exact PMF.map_const _ _
  cases c with
  | hash z => exact .inr ⟨rfl, z, PMF.map_comp ..⟩
  | fix k => left; simp only [gen, PMF.pure_map]; split_ifs <;> rfl
  | draw i =>
    left; simp only [gen]; split_ifs
    · rw [PMF.map_comp]; exact PMF.map_const _ _
    · exact PMF.pure_map ..
  | start i ν x =>
    simp only [gen]; split_ifs
    · split
      · exact .inl (PMF.pure_map ..)
      · refine .inr ⟨rfl, .name x, ?_⟩
        rw [PMF.map_bind]
        exact congrArg _ (funext fun r => (PMF.map_comp ..).trans (sends ..))
    · exact .inl (PMF.pure_map ..)
  | reply i ν e =>
    simp only [gen]; split
    · next L j v h _ _ =>
      split_ifs
      · have : ∀ (p : PMF (Option G.View × Tb G)) (f : Option G.View × Tb G → PMF (G.Out × Mid G)),
            (∀ r, (f r).map (·.2.tab) = .pure r.2) → (p.bind f).map (·.2.tab) = p.map Prod.snd := fun p f hf => by
          rw [PMF.map_bind]
          exact congrArg _ (funext hf)
        rw [this _ _ fun r => by split; exact PMF.pure_map ..; exact sends .., advance_eq]
        split
        · exact .inl (PMF.pure_map ..)
        · exact .inr ⟨rfl, _, PMF.map_comp ..⟩
      · exact .inl (PMF.pure_map ..)
    · exact .inl (PMF.pure_map ..)
  | verdict i ν y =>
    left; simp only [gen]; split
    · split_ifs <;> exact PMF.pure_map ..
    · exact PMF.pure_map ..
  | result i ν => exact .inl (PMF.pure_map ..)
  | bits A pid => exact .inl (PMF.pure_map ..)

theorem stays_clean {α : Type} (A : Prog G.Call (Call.Ans G) α) {Q : ℕ} (hQ : A.Calls Call.hashes Q) :
    1 ≤ val (gen ρ) Inv (fun _ => 1) A (Mid.first G) + (Q * Q : ℕ) / Fintype.card G.Dg := by
  let Z := {z : Mid G × ℕ // Inv z.1 ∧ Tab.size z.1.tab ≤ z.2}
  let Φ : Z → ℕ → ℕ → ℝ≥0∞ := fun z m _ => (m * (z.1.2 + m) : ℕ) / Fintype.card G.Dg
  have step : ∀ c (z : Z) m n, (Call.hashes c).toNat ≤ m → (false).toNat ≤ n →
      Step (gen ρ) (gen ρ) (fun _ => True) Inv (fun z : Z => .pure z.1.1) (fun z => .pure z.1.1) c z (Φ z m n)
        fun z' => Φ z' (m - (Call.hashes c).toNat) (n - (false).toNat) := by
    rintro c ⟨⟨s, k⟩, hs, hk⟩ m n hm - u u' hu hz
    simp only [mean_pure, ind_pos trivial, one_mul] at hz ⊢
    have size : ∀ r ∈ (gen ρ c s).support, Tab.size r.2.tab ≤ (k + (Call.hashes c).toNat : ℕ) := fun r hr => by
      have mem : r.2.tab ∈ ((gen ρ c s).map (·.2.tab)).support := (PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩
      rcases gen_table (ρ := ρ) c s with e | ⟨a, z, e⟩ <;> rw [e] at mem
      · rw [(PMF.mem_support_pure_iff _ _).1 mem]; exact hk.trans (by exact_mod_cast Nat.le_add_right _ _)
      · obtain ⟨y, hy, e'⟩ := (PMF.mem_support_map_iff _ _ _).1 mem
        rw [← e', a]; exact (ro_size _ hy).trans (by push_cast; exact add_le_add_left hk _)
    have bad : mean (gen ρ c s) (fun r => ind (¬ Clean r.2.tab)) ≤ (k * (Call.hashes c).toNat : ℕ) / Fintype.card G.Dg := by
      rw [← mean_map (gen ρ c s) (·.2.tab) fun T => ind (¬ Clean T)]
      rcases gen_table (ρ := ρ) c s with e | ⟨a, z, e⟩ <;> rw [e]
      · rw [mean_pure, ind_neg (not_not.2 hs.clean)]; exact zero_le
      · rw [mean_map, a]; simpa using clean_ro hs.clean hk z
    refine (mean_le_add_bad _ (B := fun r => ¬ Clean r.2.tab) (g' := fun r => ind (Inv r.2) * u' r.1 r.2 +
      ((m - (Call.hashes c).toNat) * (k + (Call.hashes c).toNat + (m - (Call.hashes c).toNat)) : ℕ) / Fintype.card G.Dg)
      (fun _ => hu _ _) fun r hr cl => ?_).trans ?_
    · have hi := hs.step hr (not_not.1 cl)
      rw [ind_pos hi, one_mul]
      exact hz r.1 ⟨(r.2, _), hi, size r hr⟩
    · rw [mean_add_const, add_assoc]
      refine add_le_add_right ((add_le_add_right bad _).trans ?_) _
      rw [← ENNReal.add_div, ← Nat.cast_add]
      refine ENNReal.div_le_div_right (Nat.cast_le.2 ?_) _
      generalize (Call.hashes c).toNat = b at hm
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hm
      simp only [Nat.add_sub_cancel_left]
      nlinarith [Nat.zero_le (b * b), Nat.zero_le (b * m)]
  have := link (Φ := Φ) (o' := fun _ => false) step (g := fun _ => 1) (fun _ => le_rfl) A hQ (Prog.Calls.none A 0)
    ⟨(Mid.first G, 0), Inv.first, by simp [Tab.size, Tab.dom, Mid.first]⟩
  simpa only [mean_pure, val_true, mean_const, Φ, zero_add] using this

theorem quiet : Quiet := fun G ok good α A Q hQ => by
  have calls : (watched A).Calls Call.hashes Q := (one_mul Q ▸ Prog.Calls.serve watcher_calls hQ _).map
  have safe : ∀ ρ : Rules G, val (gen ρ) Inv (fun p => ind (¬ p)) (watched A) (Mid.first G) =
      val (gen ρ) Inv (fun _ => 1) (watched A) (Mid.first G) := fun ρ =>
    EndsIn.val (EndsIn.bind ((EndsIn.serve watcher_holds A ⟨Inv.first, id, fun _ _ _ h => (by cases h), fun _ _ h => by cases h⟩).mono
      fun r s j => ind_pos j.calm))
  have low := toIdeal ok good (watched A) (g := fun p => ind (¬ p)) fun _ => ind_le_one _
  simp only [safe] at low
  have one : 1 ≤ mean ((G.ideal G.circ.law).law (watched A)) (fun p => ind (¬ p)) + (Q * Q : ℕ) / Fintype.card G.Dg := by
    refine le_trans ?_ (add_le_add_left low _)
    rw [← mean_add_const]
    exact le_mean _ fun ω _ => stays_clean _ calls
  rw [← mean_ind_add_not ((G.ideal G.circ.law).law (watched A)) id, add_comm] at one
  have := (ENNReal.add_le_add_iff_left (mean_ind_ne_top _ _)).1 one
  refine Env.pr_le_ofReal _ (by positivity) ((mean_ind_true _).symm.le.trans (this.trans (le_of_eq ?_)))
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast, sq, Nat.cast_mul]

end Pingo.Engine.Proof
