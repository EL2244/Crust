import MoulinHelped.Adaptive.OnBytes.Proof.RingGuessBase
/-! # The solver against ML-KEM with uniform secrets -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Rg.Guess
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common.Hop (indB val val_ret val_draw val_ask second fixed_bind fixed_map fixed_pure avg_le_avg)
open Common.Hop.Key (avg_mono avg_const avg_map avg_comm avg_bind')
open scoped ENNReal
variable {G : Setup} (k : Kit G) (p : Party G × Party G)

abbrev Chal := (Unit → Dig) × List (Unit × Bytes)
abbrev St (G : Setup) := (Ring G × Bytes × List PairPoint × Bool) × Chal
abbrev Fix := (z : PairPoint ⊕ Empty) → Two (fun _ => Stream) Nothing z
/-- The challenger with uniform secrets. -/
def chalOn {ι : Type} : (x : ManyKeys.Ask ι) → (ι → Dig) × List (ι × Bytes) → Prog Empty Nothing (x.Reply × (ι → Dig) × List (ι × Bytes))
  | .enc i, s => if s.2.length < k.r then (fun c : MoulinMajority.Coins × MoulinMajority.Coins => let y := k.K.enc (k.K.gen (s.1 i)).1 c.1
      (some (y.1, if false then y.2 else c.2), s.1, s.2 ++ [(i, y.1)])) <$> sample (unif _) else pure (none, s)
  | .dec i ct, s => pure (if (i, ct) ∈ s.2 then none else some (k.K.dec (k.K.gen (s.1 i)).2 ct), s)
abbrev chal := chalOn k (ι := Unit)
def decOn {ι : Type} (s : (ι → Dig) × List (ι × Bytes)) (i : ι) (ct : Bytes) : Option MoulinMajority.Coins :=
  if (i, ct) ∈ s.2 then none else some (k.K.dec (k.K.gen (s.1 i)).2 ct)
def start (ι : Type) [Fintype ι] : Prog Empty Nothing ((ι → Bytes) × (ι → Dig) × List (ι × Bytes)) :=
  (fun x : ι → Dig => (fun i => (k.K.gen (x i)).1, x, ([] : List (ι × Bytes)))) <$> sample (unif _)
theorem game_eq (ι : Type) [Fintype ι] : ManyKeys.game k.K ι k.r false =
    Game.on (Z := Empty) (V := Nothing) (fun e => e.elim) (start k ι) (chalOn k) fun b _ => pure b :=
  congrArg (Game.on _ _ · _) (funext fun x => funext fun s => by cases x <;> rfl)
def host (g : Fix) (x : RingCall G) (σ : St G) : PMF (x.Reply × St G) :=
  fixed g (Law.nest (toKem k p).host (Hop.under (toKem k p).V (chal k)) x σ)
def Won (σ : St G) : Prop := (σ.1.1.made.map (·.ct)).Nodup ∧ ∃ n, (∃ c ∈ σ.1.1.made[n]?, (c.sender, c.host) = p) ∧ σ.1.1.Met σ.1.2.2.1 n
def anew (κ : Fin k.r → MoulinMajority.Coins) (σ : St G) : St G := ((ringAt p κ σ.1.1, σ.1.2), σ.2)
structure Inv (σ : St G) : Prop where
  count : σ.2.2.length = σ.1.1.made.countP (Of p)
  cap : σ.2.2.length ≤ k.r
  shown : ∀ n ∈ σ.1.1.shown, ∃ c, σ.1.1.made[n]? = some c ∧ Of p c = false
variable {k p} {g : Fix} {s : Ring G} {y : Bytes} {l : List PairPoint} {stop : Bool} {t : Chal} {κ : Fin k.r → MoulinMajority.Coins}

theorem host_stop {x : RingCall G} (h : stop ∨ x = .fall p.1 ∨ x = .fall p.2) : host k p g x ((s, y, l, stop), t) = .pure (x.idle, (s, y, l, true), t) := by
  unfold host Law.nest; simp only [toKem, if_pos h]; rfl
theorem host_ask (key z : Bytes) : host k p g (.ask key z) ((s, y, l, false), t) =
    .pure (g (.inl (s.point true key z)), (s, y, s.point true key z :: l, false), t) := by
  unfold host Law.nest; simp only [toKem]; rw [if_neg (by simp)]; rfl
theorem host_mine (n : ℕ) (z : Bytes) : host k p g (.mine n z) ((s, y, l, false), t) =
    .pure (g (.inl (s.under true n z)), (s, y, s.under true n z :: l, false), t) := by
  unfold host Law.nest; simp only [toKem]; rw [if_neg (by simp)]; rfl
theorem host_known (h ct z) {n : ℕ} (e : s.made.findIdx? (fun c => decide (true ∧ c.host = h ∧ c.ct = ct)) = some n) :
    host k p g (.theirs h ct z) ((s, y, l, false), t) = .pure (g (.inl (s.under true n z)), (s, y, s.under true n z :: l, false), t) := by
  unfold host Law.nest; simp only [toKem]; rw [if_neg (by simp)]; dsimp only [Ring.step]; rw [e]; rfl
/-- The secret that Decaps gives the solver. -/
def decAt (k : Kit G) (p : Party G × Party G) (s : Ring G) (t : Chal) (h : Party G) (ct : Bytes) : Bytes := if h = p.2 then
  List.ofFn ((decOn k t () ct).getD 0) else s.decaps k h ct
theorem host_new (h ct z) (e : s.made.findIdx? (fun c => decide (true ∧ c.host = h ∧ c.ct = ct)) = none) :
    host k p g (.theirs h ct z) ((s, y, l, false), t) = let x := s.point true (decAt k p s t h ct) z
      .pure (g (.inl x), ({ s with tried := s.tried ++ [(h, ct)] }, y, x :: l, false), t) := by
  unfold decAt
  by_cases u : h = p.2
  · rw [if_pos u]; unfold host Law.nest; simp only [toKem]; rw [if_neg (by simp)]; dsimp only [Ring.step]; rw [e, if_pos u]; rfl
  · rw [if_neg u]; unfold host Law.nest; simp only [toKem]; rw [if_neg (by simp)]; dsimp only [Ring.step]; rw [e, if_neg u]; rfl
theorem host_fall {h : Party G} (a : h ≠ p.1) (b : h ≠ p.2) : host k p g (.fall h) ((s, y, l, false), t) =
    .pure ((s.seeds h, fun n => (s.made[n]?.filter (·.sender = h)).elim [] (·.coins)), ({ s with
      down := s.down ++ [h]
      shown := s.shown ++ (List.range s.made.length).filter fun n => n ∉ s.shown ∧ ∃ c ∈ s.made[n]?, c.sender = h ∨ c.host = h }, y, l, false), t) := by
  unfold host Law.nest; simp only [toKem]; rw [if_neg (by simp [a, b])]; rfl
theorem host_refused {a b : Party G} (c) (m : ¬ s.May k a b) : host k p g (.enc a b c) ((s, y, l, false), t) = .pure (none, (s, y, l, false), t) := by
  unfold host Law.nest; simp only [toKem]; rw [if_neg (by simp)]; simp only [Ring.step, if_neg m]; rfl
theorem host_other {a b : Party G} (c : Option MoulinMajority.Coins) (m : s.May k a b) (ne : (a, b) ≠ p) : host k p g (.enc a b c) ((s, y, l, false), t) =
    (c.elim (unif _) .pure).map fun m => let e := k.K.enc (if b = p.2 then y else (k.K.gen (s.seeds b)).1) m
      (some (e.1, s.made.length), ({ s with made := s.made ++ [⟨a, b, e.1, List.ofFn e.2, List.ofFn m⟩] }, y, l, false), t) := by
  unfold host Law.nest; simp only [toKem]; rw [if_neg (by simp)]; simp only [Ring.step, if_pos m, if_neg ne, Ring.encaps]
  cases c
  · rfl
  · show _ = PMF.map _ (PMF.pure _)
    rw [PMF.pure_map]; rfl
theorem host_pair {a b : Party G} (c) (m : s.May k a b) (e : (a, b) = p) (lt : t.2.length < k.r) : host k p g (.enc a b c) ((s, y, l, false), t) =
    (unif (MoulinMajority.Coins × MoulinMajority.Coins)).map fun c => let ct := (k.K.enc (k.K.gen (t.1 ())).1 c.1).1
      (some (ct, s.made.length), ({ s with made := s.made ++ [⟨a, b, ct, List.ofFn c.2, []⟩] }, y, l, false), t.1, t.2 ++ [((), ct)]) := by
  unfold host Law.nest; simp only [toKem]; rw [if_neg (by simp)]; simp only [Ring.step, if_pos m, if_pos e]
  show fixed g (_ <$> Prog.bind (second (chal k (.enc ()) t)) _) = _
  simp only [chalOn, if_pos lt]; rfl

section
variable (sh : ∀ n ∈ s.shown, ∃ c, s.made[n]? = some c ∧ Of p c = false)
include sh
theorem get_shown {n} (m : n ∈ s.shown) : (ringAt p κ s).made[n]? = s.made[n]? := by
  obtain ⟨c, e, o⟩ := sh n m
  show (rek p κ s.made)[n]? = _
  rw [rek_get, e, Option.map_some, fill_other o]
theorem point_anew (key z : Bytes) : (ringAt p κ s).point true key z = s.point true key z := by
  unfold Ring.point
  congr 3
  exact List.find?_congr fun n m => by rw [get_shown sh m]
theorem under_anew (n : ℕ) (z : Bytes) : (ringAt p κ s).under true n z = s.under true n z := by
  unfold Ring.under
  by_cases m : n ∈ s.shown
  · rw [if_neg fun u => u.2 m, if_neg fun u => u.2 m, point_anew sh, get_shown sh m]
  · rw [if_pos ⟨rfl, m⟩, if_pos ⟨rfl, m⟩]
end
theorem may_anew (a b : Party G) : (ringAt p κ s).May k a b ↔ s.May k a b := by
  unfold Ring.May
  rw [show (ringAt p κ s).made = rek p κ s.made from rfl, rek_countP _ fun _ _ => by simp]; rfl
theorem find_anew (h : Party G) (ct : Bytes) : (ringAt p κ s).made.findIdx? (fun c => decide (true ∧ c.host = h ∧ c.ct = ct)) =
    s.made.findIdx? fun c => decide (true ∧ c.host = h ∧ c.ct = ct) := rek_findIdx _ fun _ _ => by simp

/-- A step commutes with drawing the secrets of the pair anew, keeps the invariant and logs at most one point for a read. -/
def Steps (k : Kit G) (p : Party G × Party G) (g : Fix) (x : RingCall G) (σ : St G) : Prop :=
  (∀ F : x.Reply × St G → ℝ≥0∞, avg (unif (Fin k.r → MoulinMajority.Coins)) (fun κ => avg (host k p g x (anew k p κ σ)) F) =
    avg (host k p g x σ) fun r => avg (unif (Fin k.r → MoulinMajority.Coins)) fun κ => F (r.1, anew k p κ r.2)) ∧
  ∀ r ∈ (host k p g x σ).support, Inv k p r.2 ∧ r.2.1.2.2.1.length ≤ σ.1.2.2.1.length + (Rg.reads x).toNat
theorem steps_map {x : RingCall G} {σ : St G} {β : Type} (q : PMF β) (f : β → x.Reply × St G) (e : host k p g x σ = q.map f)
    (e' : ∀ κ, host k p g x (anew k p κ σ) = q.map fun b => ((f b).1, anew k p κ (f b).2))
    (i : ∀ b, Inv k p (f b).2 ∧ (f b).2.1.2.2.1.length ≤ σ.1.2.2.1.length + (Rg.reads x).toNat) : Steps k p g x σ := by
  refine ⟨fun F => ?_, fun r m => ?_⟩
  · simp only [e, e', avg_map]; exact avg_comm ..
  · rw [e, PMF.mem_support_map_iff] at m; obtain ⟨b, -, rfl⟩ := m; exact i b
theorem steps_pure {x : RingCall G} {σ : St G} (r : x.Reply × St G) (e : host k p g x σ = .pure r)
    (e' : ∀ κ, host k p g x (anew k p κ σ) = .pure (r.1, anew k p κ r.2))
    (i : Inv k p r.2 ∧ r.2.1.2.2.1.length ≤ σ.1.2.2.1.length + (Rg.reads x).toNat) : Steps k p g x σ :=
  steps_map (.pure ()) (fun _ => r) (by rw [e, PMF.pure_map]) (fun κ => by rw [e', PMF.pure_map]) fun _ => i
theorem shown_grow {c : Capsule G} (sh : ∀ n ∈ s.shown, ∃ c, s.made[n]? = some c ∧ Of p c = false) :
    ∀ n ∈ s.shown, ∃ d, (s.made ++ [c])[n]? = some d ∧ Of p d = false := fun n m =>
  let ⟨d, e, o⟩ := sh n m; ⟨d, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e], o⟩
theorem steps (x : RingCall G) (σ : St G) (i : Inv k p σ) : Steps k p g x σ := by
  obtain ⟨⟨s, y, l, stop⟩, t⟩ := σ
  by_cases h : stop ∨ x = .fall p.1 ∨ x = .fall p.2
  · exact steps_pure _ (host_stop h) (fun κ => host_stop h) ⟨⟨i.1, i.2, i.3⟩, Nat.le_add_right ..⟩
  obtain rfl : stop = false := by simpa using fun u => h (.inl u)
  cases x with
  | ask key z => exact steps_pure _ (host_ask ..) (fun κ => (host_ask ..).trans (by rw [point_anew i.3]; rfl)) ⟨⟨i.1, i.2, i.3⟩, le_rfl⟩
  | mine n z => exact steps_pure _ (host_mine ..) (fun κ => (host_mine ..).trans (by rw [under_anew i.3]; rfl)) ⟨⟨i.1, i.2, i.3⟩, le_rfl⟩
  | theirs a ct z =>
    cases e : s.made.findIdx? fun c => decide (true ∧ c.host = a ∧ c.ct = ct) with
    | some n =>
      exact steps_pure _ (host_known _ _ _ e) (fun κ => (host_known _ _ _ ((find_anew ..).trans e)).trans (by rw [under_anew i.3]; rfl))
        ⟨⟨i.1, i.2, i.3⟩, le_rfl⟩
    | none =>
      exact steps_pure _ (host_new _ _ _ e) (fun κ => (host_new _ _ _ ((find_anew ..).trans e)).trans (by rw [point_anew i.3]; rfl))
        ⟨⟨i.1, i.2, i.3⟩, le_rfl⟩
  | fall a =>
    have a1 : a ≠ p.1 := fun u => h (.inr (.inl (by rw [u])))
    have a2 : a ≠ p.2 := fun u => h (.inr (.inr (by rw [u])))
    refine steps_pure _ (host_fall a1 a2) (fun κ => (host_fall a1 a2).trans ?_) ⟨⟨i.1, i.2, fun n m => ?_⟩, le_rfl⟩
    · have e1 (n : ℕ) : ((ringAt p κ s).made[n]?.filter (·.sender = a)).elim [] (·.coins) = (s.made[n]?.filter (·.sender = a)).elim [] (·.coins) := by
        show ((rek p κ s.made)[n]?.filter _).elim _ _ = _
        rw [rek_get]; cases s.made[n]? <;> simp [Option.filter]; split_ifs <;> simp
      have e2 (n : ℕ) : (∃ c ∈ (ringAt p κ s).made[n]?, c.sender = a ∨ c.host = a) = ∃ c ∈ s.made[n]?, c.sender = a ∨ c.host = a := by
        show (∃ c ∈ (rek p κ s.made)[n]?, _) = _
        rw [rek_get]; cases s.made[n]? <;> simp
      simp only [e1, e2, show (ringAt p κ s).made.length = s.made.length from rek_length]; rfl
    · rcases List.mem_append.1 m with m | m
      · exact i.3 n m
      · obtain ⟨-, c, e, u⟩ := of_decide_eq_true (List.mem_filter.1 m).2
        exact ⟨c, e, decide_eq_false fun v => by subst v; exact u.elim (fun w => a1 w.symm) fun w => a2 w.symm⟩
  | enc a b c =>
    by_cases m : s.May k a b
    swap
    · exact steps_pure _ (host_refused c m) (fun κ => host_refused c fun u => m ((may_anew ..).1 u)) ⟨i, le_rfl⟩
    by_cases e : (a, b) = p
    swap
    · have o (ct key co) : Of p ⟨a, b, ct, key, co⟩ = false := decide_eq_false e
      refine steps_map _ _ (host_other c m e) (fun κ => (host_other c ((may_anew ..).2 m) e).trans ?_) fun x => ⟨⟨?_, i.2, shown_grow i.3⟩, le_rfl⟩
      · congr 1; funext x
        simp only [anew, ringAt, rek_concat, fill_other (o ..), rek_length]
      · simp only [List.countP_append, List.countP_singleton, o]; exact i.1
    · have o (ct key co) : Of p ⟨a, b, ct, key, co⟩ = true := decide_eq_true e
      have lt : t.2.length < k.r := by
        have := m.2.2.2.2
        rw [show t.2.length = _ from i.1]
        refine lt_of_eq_of_lt (List.countP_congr fun c _ => ?_) this
        simp [Of, ← e]
      refine ⟨fun F => ?_, fun r u => ?_⟩
      · have e' (κ : Fin k.r → MoulinMajority.Coins) := host_pair (g := g) (y := y) (l := l) (s := ringAt p κ s) c ((may_anew ..).2 m) e lt
        simp only [anew, e', host_pair c m e lt, avg_map, unif_two, avg_bind']
        rw [avg_comm]
        refine congrArg _ (funext fun x => ?_)
        rw [avg_comm]
        simp only [ringAt, rek_concat, fill, o, if_true, rek_length]
        rw [avg_const, redraw ⟨_, lt⟩]
        refine congrArg _ (funext fun x' => congrArg _ (funext fun κ => ?_))
        rw [rek_update (by exact i.1.ge), ← show t.2.length = _ from i.1]
        simp [keyNo, lt]
      · rw [host_pair c m e lt, PMF.mem_support_map_iff] at u; obtain ⟨x, -, rfl⟩ := u
        exact ⟨⟨by simp only [List.countP_append, List.countP_singleton, o, List.length_append]; exact congrArg (· + 1) i.1,
          by simp only [List.length_append]; exact lt, shown_grow i.3⟩, le_rfl⟩

theorem won_le {σ : St G} (i : Inv k p σ) :
    avg (unif (Fin k.r → MoulinMajority.Coins)) (fun κ => indB (decide (Won p (anew k p κ σ)))) ≤ 4 * σ.1.2.2.1.length / 2 ^ 256 := by
  by_cases d : (σ.1.1.made.map (·.ct)).Nodup
  · refine (avg_mono _ fun κ => ind_le fun w => ?_).trans (any_le (p := p) d (i.1 ▸ i.2) σ.1.2.2.1)
    rw [decide_eq_true (met_reads (l := σ.1.2.2.1) w.2)]; exact le_rfl
  · refine ((avg_mono _ fun κ => ind_le fun w => (d ?_).elim).trans_eq (avg_const _ 0)).trans zero_le
    have := w.1
    rwa [show (anew k p κ σ).1.1.made = rek p κ σ.1.1.made from rfl, rek_map _ fun _ _ => fill_ct] at this
theorem val_le (B : Prog (RingCall G) RingCall.Reply Bool) : ∀ (σ : St G) (m : ℕ), Inv k p σ → Law.Calls Rg.reads B m →
    avg (unif (Fin k.r → MoulinMajority.Coins)) (fun κ => val (host k p g) (fun _ σ => indB (decide (Won p σ))) B (anew k p κ σ)) ≤
      4 * (σ.1.2.2.1.length + m : ℕ) / 2 ^ 256 := by
  induction B with
  | ret a =>
    intro σ m i _; simp only [val_ret]
    refine (won_le i).trans ?_
    gcongr; exact_mod_cast Nat.le_add_right ..
  | draw q f ih =>
    intro σ m i c; simp only [val_draw]; rw [avg_comm]
    exact (avg_le_avg fun b u => ih b σ m i (c b u)).trans_eq (avg_const ..)
  | ask x f ih =>
    intro σ m i c; simp only [val_ask]
    obtain ⟨e, u⟩ := steps (g := g) x σ i
    rw [e]
    refine (avg_le_avg fun r v => (ih r.1 r.2 _ (u r v).1 (c.2 r.1)).trans ?_).trans_eq (avg_const ..)
    have := (u r v).2; have := c.1
    have : r.2.1.2.2.1.length + (m - (Rg.reads x).toNat) ≤ σ.1.2.2.1.length + m := by omega
    gcongr
end MoulinHelped.Adaptive.OnBytes.Linking.Rg.Guess
namespace MoulinHelped.Adaptive.OnBytes.Linking.Rg
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop Guess
open scoped ENNReal
theorem guessing : Guessing := fun G k B _ _ p c hc => by
  have : ∀ z : (toKem k p).Z ⊕ Empty, Countable (Two (toKem k p).V Nothing z) := fun z => by
    cases z
    exacts [inferInstanceAs (Countable Stream), inferInstanceAs (Countable Unit)]
  rw [game_eq, comp_on, chance_on]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (lazy_le _ _ (pure false) (pure false) 0 (4 * c / 2 ^ 256) fun g => ?one).trans ?two
  case one =>
    rw [play, fixed_bind, bind_true]
    refine le_add_left ((avg_le_avg fun y m => ?_).trans_eq (avg_const ..))
    refine (fixed_run g _ (fun a (s : (toKem k p).σ × Chal) => ((toKem k p).last a s.1).serve (Hop.under (toKem k p).V (chalOn k)) s.2 >>= fun r => second (pure r.1)) ..).trans_le ?_
    obtain ⟨x, x', rfl⟩ : ∃ (x : Unit → Dig) (x' : Party G → Dig), y = (update (fun h => (k.K.gen (x' h)).1) p.2 (k.K.gen (x ())).1,
        (({ seeds := x' }, (k.K.gen (x ())).1, [], false), x, [])) := by
      obtain ⟨x, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      obtain ⟨x', -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      exact ⟨x, x', (PMF.mem_support_pure_iff ..).1 m⟩
    have := val_le (k := k) (p := p) (g := g) _ (({ seeds := x' }, (k.K.gen (x ())).1, [], false), x, []) c ⟨rfl, Nat.zero_le _, nofun⟩
      (hc (update (fun h => (k.K.gen (x' h)).1) p.2 (k.K.gen (x ())).1))
    simp only [anew, ringAt, rek, List.mapIdx_nil, avg_const, List.length_nil, zero_add] at this
    refine le_of_eq_of_le (congrArg (val _ · _ _) (funext fun a => funext fun σ => ?_)) this
    have u (E : Prop) (d d' : Decidable E) : PMF.pure (@decide E d) true = indB (@decide E d') := by
      unfold indB; rw [PMF.pure_apply]; by_cases w : E <;> simp [w]
    exact u _ _ _
  case two =>
    rw [zero_mul, zero_add, lazy_pure, PMF.pure_apply, if_neg (by simp), zero_add, ENNReal.ofReal_div_of_pos (by positivity)]
    simp [ENNReal.ofReal_mul, ENNReal.ofReal_pow]
end MoulinHelped.Adaptive.OnBytes.Linking.Rg
