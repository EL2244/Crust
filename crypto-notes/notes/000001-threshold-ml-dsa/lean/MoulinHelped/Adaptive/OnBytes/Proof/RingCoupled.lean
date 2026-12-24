import MoulinHelped.Adaptive.OnBytes.Proof.RingPlan
import Common.Hops.Proof.TableName
/-! # The ring of the protocol against the ring with tables, while the points match -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Rg
open Classical Function Shared.Games Moulin.Proof Common Common.Hop Common.Hop.Moment
variable {G : Setup} (k : Kit G)

abbrev Cells := Prog PairPoint fun _ => Stream
abbrev Drawn' := Tab fun _ : PairPoint => Stream
abbrev lz (p : Cells Bool) (T : Drawn') := lazy (fun _ : PairPoint => unif Stream) p T true
/-- Logged reads hold one value in both tables, and all other cells are undrawn. -/
structure Tied (l : List (PairPoint × PairPoint)) (A B : Drawn') : Prop where
  same : ∀ c ∈ l, ∃ y, A c.2 = some y ∧ B c.1 = some y
  place : ∀ x, (∀ n, (n, x) ∉ l) → A x = none
  name : ∀ n, (∀ x, (n, x) ∉ l) → B n = none
theorem read_le {l : List (PairPoint × PairPoint)} {A B : Drawn'} (h : Tied l A B) {n x : PairPoint} (m : Matched ((n, x) :: l))
    {f f' : Stream → Cells Bool} (ih : ∀ y A' B', Tied ((n, x) :: l) A' B' → lz (f y) A' ≤ lz (f' y) B') :
    lz (.ask x f) A ≤ lz (.ask n f') B := by
  unfold lz at *
  by_cases c : (n, x) ∈ l
  · obtain ⟨y, a, b⟩ := h.same _ c
    rw [lazy_ask_some _ a, lazy_ask_some _ b]
    exact ih y A B ⟨fun c' hc => h.same c' ((List.mem_cons.1 hc).elim (· ▸ c) id),
      fun x u => h.place x fun n v => u n (by simp [v]), fun n u => h.name n fun x v => u x (by simp [v])⟩
  have a (n') (u : (n', x) ∈ l) : False := c (by
    obtain rfl : n = n' := (m (n, x) (by simp) (n', x) (by simp [u])).2 rfl
    exact u)
  have b (x') (u : (n, x') ∈ l) : False := c (by
    obtain rfl : x = x' := (m (n, x) (by simp) (n, x') (by simp [u])).1 rfl
    exact u)
  rw [lazy_ask_none _ (h.place x a), lazy_ask_none _ (h.name n b)]
  simp only [PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun y => mul_le_mul_right (ih y _ _ ⟨fun c' hc => ?_, fun x' u => ?_, fun n' u => ?_⟩) _
  · rcases List.mem_cons.1 hc with rfl | hl
    · exact ⟨y, upd_self, upd_self⟩
    · obtain ⟨n', x'⟩ := c'
      rw [upd_ne fun e => ?_, upd_ne fun e => ?_]
      · exact h.same _ hl
      · obtain rfl : n' = n := e
        exact b _ hl
      · obtain rfl : x' = x := e
        exact a _ hl
  · refine (upd_ne fun e => ?_).trans (h.place x' fun n' v => u n' (by simp [v]))
    obtain rfl : x' = x := e
    exact u n (by simp)
  · refine (upd_ne fun e => ?_).trans (h.name n' fun x' v => u x' (by simp [v]))
    obtain rfl : n' = n := e
    exact u x (by simp)

/-- The rest of the run in the protocol. -/
def realRun (p : Prog (RingCall G) RingCall.Reply Bool) (s : Ring G) : Cells Bool :=
  p.serve (Ring.answer k false) s >>= fun r => pure (r.1 && (!false || decide ((r.2.made.map (·.ct)).Nodup ∧ ∀ c ∈ r.2.made, (c.host, c.ct) ∉ r.2.tried)))
abbrev step' (x : RingCall G) (σ : Seen G) : Cells (x.Reply × Seen G) := (fun r => (r.1, σ.after k x r.2)) <$> Ring.answer k true x σ.s
/-- The rest of the watched run. -/
def right' (p : Prog (RingCall G) RingCall.Reply Bool) (σ : Seen G) : Cells Bool :=
  p.serve (step' k) σ >>= fun r => pure (@decide (r.1 ∨ ¬ Matched r.2.l) (propDecidable _))
theorem left_ask (x : RingCall G) (f : x.Reply → Prog (RingCall G) RingCall.Reply Bool) (s : Ring G) :
    realRun k (.ask x f) s = Ring.answer k false x s >>= fun r => realRun k (f r.1) r.2 := Law.bind_assoc ..
theorem right_ask (x : RingCall G) (f : x.Reply → Prog (RingCall G) RingCall.Reply Bool) (σ : Seen G) :
    right' k (.ask x f) σ = Ring.answer k true x σ.s >>= fun r => right' k (f r.1) (σ.after k x r.2) :=
  (Law.bind_assoc ..).trans (Law.bind_assoc ..)
theorem leaves_all {β : Type} (p : Cells β) : Leaves (fun _ => True) p := by
  induction p with
  | ret b => trivial
  | draw d f ih => exact fun b => ih b
  | ask x f ih => exact fun b => ih b
theorem won (p : Prog (RingCall G) RingCall.Reply Bool) : ∀ σ : Seen G, ¬ Matched σ.l → Leaves (· = true) (right' k p σ) := by
  induction p with
  | ret b => intro σ n; show @decide (b ∨ ¬ Matched σ.l) (propDecidable _) = true; simp [n]
  | draw d f ih => exact fun σ n b => ih b σ n
  | ask x f ih =>
    intro σ n; rw [right_ask]
    exact leaves_bind (leaves_all _) fun r _ => ih r.1 _ fun m => n fun a ha b hb =>
      m a (List.mem_append_right _ ha) b (List.mem_append_right _ hb)
theorem lz_one {p : Cells Bool} (h : Leaves (· = true) p) (T : Drawn') : lz p T = 1 := by
  unfold lz
  rw [PMF.apply_eq_one_iff]
  have s : ∀ b ∈ (lazy (fun _ : PairPoint => unif Stream) p T).support, b = true := by
    intro b hb
    rw [lazy_eq_map, PMF.mem_support_map_iff] at hb
    obtain ⟨r, hr, rfl⟩ := hb
    exact leaves_of_path h r hr
  obtain ⟨b, hb⟩ := (lazy (fun _ : PairPoint => unif Stream) p T).support_nonempty
  exact Set.eq_singleton_iff_unique_mem.2 ⟨s b hb ▸ hb, s⟩
theorem theirs_eq (b : Bool) (s : Ring G) (h : Party G) (ct y : Bytes) : ∃ z t, pointOf k b s (.theirs h ct y) = some z ∧
    Ring.answer k b (.theirs h ct y) s = .ask z fun u => .ret (u, { s with tried := t }) := by
  simp only [Ring.answer, Ring.step, pointOf]
  cases s.made.findIdx? fun c => b ∧ c.host = h ∧ c.ct = ct <;> exact ⟨_, _, rfl, rfl⟩
theorem draw_le {β : Type} (d : PMF β) {f f' : β → Cells Bool} {A B : Drawn'} (h : ∀ b, lz (f b) A ≤ lz (f' b) B) :
    lz (.draw d f) A ≤ lz (.draw d f') B := by
  show (d.bind _) true ≤ (d.bind _) true
  simp only [PMF.bind_apply]; exact ENNReal.tsum_le_tsum fun b => mul_le_mul_right (h b) _
theorem run_le (p : Prog (RingCall G) RingCall.Reply Bool) : ∀ (σ : Seen G) (t) (A B : Drawn'), Tied σ.l A B →
    lz (realRun k p { σ.s with tried := t }) A ≤ lz (right' k p σ) B := by
  induction p with
  | ret b =>
    intro σ t A B _
    show (PMF.pure (b && (!false || _))) true ≤ (PMF.pure (@decide (b ∨ ¬ Matched σ.l) (propDecidable _))) true
    cases b <;> simp
  | draw d f ih =>
    intro σ t A B h
    show (d.bind _) true ≤ (d.bind _) true
    simp only [PMF.bind_apply]; exact ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih b σ t A B h) _
  | ask x f ih =>
    intro σ t A B h
    rw [left_ask, right_ask]
    have read {n z : PairPoint} (g : Stream → Prog (RingCall G) RingCall.Reply Bool)
        (ih : ∀ u (σ : Seen G) (t) (A B : Drawn'), Tied σ.l A B → lz (realRun k (g u) { σ.s with tried := t }) A ≤ lz (right' k (g u) σ) B)
        (σ' : Seen G) (t') (l : σ'.l = (n, z) :: σ.l) :
        lz (.ask z fun u => realRun k (g u) { σ'.s with tried := t' }) A ≤ lz (.ask n fun u => right' k (g u) σ') B := by
      by_cases m : Matched ((n, z) :: σ.l)
      · exact read_le h m fun u A' B' w => ih u σ' t' A' B' (l ▸ w)
      · rw [lz_one (p := .ask n fun u => right' k (g u) σ') (fun u => won k _ σ' (l ▸ m))]; exact PMF.coe_le_one ..
    cases x with
    | ask key y => exact read f ih (σ.after k (.ask key y) σ.s) t rfl
    | mine n y => exact read f ih (σ.after k (.mine n y) σ.s) t rfl
    | theirs g ct y =>
      obtain ⟨z, t₁, e, e'⟩ := theirs_eq k false { σ.s with tried := t } g ct y
      obtain ⟨n, t₂, d, d'⟩ := theirs_eq k true σ.s g ct y
      replace e : pointOf k false σ.s (.theirs g ct y) = some z := e
      rw [e', d']
      exact read f ih (σ.after k (.theirs g ct y) { σ.s with tried := t₂ }) t₁ (by simp only [Seen.after, e, d]; rfl)
    | fall g => exact le_of_eq_of_le (by rfl) (ih _ (σ.after k (.fall g) (_ : Ring G)) t A B h)
    | enc g g' c =>
      have e : Ring.May k { σ.s with tried := t } g g' = Ring.May k σ.s g g' := rfl
      simp only [Ring.answer, Ring.step, e]
      split_ifs
      · cases c with
        | some c => exact le_of_eq_of_le (by rfl) (ih _ (σ.after k (.enc g g' (some c)) _) t A B h)
        | none =>
          refine draw_le (unif MoulinMajority.Coins) fun m => ?_
          exact ih _ (σ.after k (.enc g g' none) { σ.s with made := σ.s.made ++ [⟨g, g', (k.K.enc (k.K.gen (σ.s.seeds g')).1 m).1,
            List.ofFn (k.K.enc (k.K.gen (σ.s.seeds g')).1 m).2, List.ofFn m⟩] }) t A B h
      · exact ih _ (σ.after k (.enc g g' c) _) t A B h
theorem coupled : Coupled := fun G k B => by
  unfold ring watch
  rw [chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  show ((unif (Party G → Dig)).bind _) true ≤ ((unif (Party G → Dig)).bind _) true
  simp only [PMF.bind_apply]
  exact ENNReal.tsum_le_tsum fun x => mul_le_mul_right
    (run_le k (B fun h => (k.K.gen (x h)).1) ⟨{ seeds := x }, [], fun _ => ({ seeds := x }, [])⟩ [] _ _ ⟨by simp, fun _ _ => rfl, fun _ _ => rfl⟩) _
end MoulinHelped.Adaptive.OnBytes.Linking.Rg
