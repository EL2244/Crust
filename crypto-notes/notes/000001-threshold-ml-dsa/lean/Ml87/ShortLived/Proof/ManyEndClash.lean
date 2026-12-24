import Ml87.ShortLived.Proof.ManyEndSolve
import Ml87.Common.Hops.Main
import Ml87.Common.Hops.Proof.Eval
import Ml87.Common.KeyOnly.Proof.Count
-- A copy of `ShortLived.Proof.ManyEndClash` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The end of the bound for many signers, part 5: the notes are clean, by the rules on collisions and rare values

The last step reads the two points of each note. Two of them with equal first 64 bytes are a collision among the game's
own calls of `H`, and a value that begins as a key does is a rare value. The game makes at most `5 U cap + 2` calls of its
own: `cap` when a signer is made, two when a session opens, and two for each note at the end. -/
noncomputable section
namespace ShortLived.Many.EndProof
open Common Common.Hop ShortLived ShortLived.Many ShortLived.Many.Plan Classical Finset Function
open scoped ENNReal
variable {S : Signer} (a : Rho × Mat) (U : ℕ) (make : ℕ → Prg (Slot S × Vec 7 ℤ))

/-! ## The last step -/
/-- The values of `H` at the points of the notes. -/
def seen : List Note → Prg (Seen fun _ : Bytes => Out)
  | [] => pure []
  | n :: l => call n.pk.encode >>= fun tr => call (take 64 tr ++ n.msg) >>= fun v => seen l >>= fun r =>
      pure (⟨n.pk.encode, tr⟩ :: ⟨take 64 tr ++ n.msg, v⟩ :: r)
theorem noDraw_seen : ∀ l, NoDraw (seen l)
  | [] => trivial
  | _ :: l => noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_seen l) fun _ => trivial
theorem calls_seen : ∀ l, (seen l).Calls (fun _ => true) (2 * l.length)
  | [] => trivial
  | _ :: l => Prog.Calls.bind_le (Prog.Calls.call_one _) (fun _ => Prog.Calls.bind (Prog.Calls.call_one _) fun _ =>
      Prog.Calls.bind (b := 0) (calls_seen l) fun _ => trivial) (by simp only [List.length_cons]; omega)
theorem eval_seen (g : Bytes → Out) : ∀ l, eval (V := fun _ => Out) g (seen l) = (pts g l).map fun x => ⟨x, g x⟩
  | [] => rfl
  | n :: l => by simp only [seen, eval_bind, eval_call, eval_pure, eval_seen g l, pts, List.flatMap_cons]; rfl
theorem asked_seen (g : Bytes → Out) : ∀ l, ∀ x ∈ pts g l, x ∈ asked (V := fun _ => Out) g (seen l)
  | [], _, h => nomatch h
  | n :: l, x, h => by
    simp only [seen, asked_bind, asked_call, eval_call, asked_pure, List.mem_append, List.mem_singleton]
    simp only [pts, List.flatMap_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (h | h) | h
    · exact .inr h
    · exact .inl (.inr h)
    · exact .inl (.inl (.inr (asked_seen g l x h)))
/-- The test `E` of the values at the points of the notes, the output's among them. -/
def test' (E : Seen (fun _ : Bytes => Out) → Prop) (out : ℕ × Bytes × List Sig) (dn : Desk S × List Note) : Prg Bool :=
  (fun s => decide (E s)) <$> seen (lastNotes a out dn)
/-- The game with that test as its verdict. -/
def noted (E : Seen (fun _ : Bytes => Out) → Prop) : Game (Rho × Mat) (Move.Reply (X := S.X) (Off := S.Off)) (ℕ × Bytes × List Sig) :=
  .on (V := fun _ : Bytes => Out) (fun _ => unif Out) (pure (a, (Desk.empty, []))) (gHost a U make) (test' a E)
theorem logged_last {E : Seen (fun _ : Bytes => Out) → Prop} (up : ∀ s s', (∀ x ∈ s, x ∈ s') → E s → E s') (g : Bytes → Out)
    (n : List Note) (l : Seen fun _ : Bytes => Out) {F F' : Bool × Seen (fun _ : Bytes => Out) → Bool} (h : ∀ r, F r → r.1)
    (h' : ∀ r, E r.2 → F' r) :
    fixed (V := fun _ => Out) g (F <$> ((fun s => decide (E s)) <$> seen n).serve (logger fun _ => true) l) true ≤
      fixed (V := fun _ => Out) g (F' <$> ((fun s => decide (E s)) <$> seen n).serve (logger fun _ => true) l) true := by
  have nd := noDraw_serve (r := logger (V := fun _ : Bytes => Out) fun _ => true)
    (noDraw_map (fun s => decide (E s)) (noDraw_seen n)) (fun _ _ _ => trivial) l
  rw [fixed_eval g (noDraw_map _ nd), fixed_eval g (noDraw_map _ nd), eval_map, eval_map, eval_logger,
    PMF.pure_apply, PMF.pure_apply]
  split_ifs with e e'
  · rfl
  · have := h _ e.symm
    rw [eval_map, eval_seen] at this
    refine (e' (h' _ (up _ _ (fun x hx => ?_) (of_decide_eq_true this))).symm).elim
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    exact List.mem_append_left _ (List.mem_map.2 ⟨z, List.mem_filter.2 ⟨by rw [asked_map]; exact asked_seen g _ z hz, rfl⟩, rfl⟩)
  all_goals exact zero_le
theorem noted_le_logged {E : Seen (fun _ : Bytes => Out) → Prop} (up : ∀ s s', (∀ x ∈ s, x ∈ s') → E s → E s')
    (𝒜 : Adversary S) : (noted a U make E).chance 𝒜 ≤
      ((noted a U make E).logged Move.isHash (fun _ => true) fun _ _ l => E l).chance 𝒜 := by
  rw [← (Common.Hop.collides _ _ _ _ (noted a U make E) Move.isHash (fun _ => true) 𝒜).1]
  refine on_le (V := fun _ : Bytes => Out) (fun _ => unif Out) (fun _ s t => s = t)
    (fun g F F' h => avg_le_avg fun y _ => h y.1 y.2 _ rfl)
    (fun g x s t F F' e h => e ▸ avg_le_avg fun y _ => h y.1 y.2 _ rfl) (fun g out s t e => ?_) 𝒜
  subst e
  have e : raise ((noted a U make E).last out s.1) = (fun s => decide (E s)) <$> seen (lastNotes a out s.1) := raise_lower _
  rw [e]
  exact logged_last up g _ s.2 (fun _ h => @of_decide_eq_true _ (propDecidable _) h)
    fun _ h => @decide_eq_true _ (propDecidable _) h

/-! ## The game's profile and its own calls -/
theorem host_hash (j : ℕ) (y : Bytes) (d : Desk S) : simHost S U a make (.signer j (.hash y)) d = (·, d) <$> look d.table y := by
  rcases h : d.slots j with _ | sl
  · simp only [simHost, h]; rfl
  · cases sl with
    | real st => simp only [simHost, h, stepWith, Functor.map_map]; rw [← h, update_eq_self]
    | sim p t ss => simp only [simHost, h, simStep, Functor.map_map, desk_same d j p t ss h]
theorem profile_noted (E) : (noted a U make E).Profile Move.isHash (fun _ => false) fun _ => 1 := by
  have w (T : Bytes → Option Out) (y : Bytes) (k : ℕ) : Weigh (fun _ => false) k (lower (look T y)) 1 := by
    unfold look; cases T y
    · exact weigh_side y le_rfl
    · trivial
  intro x s hx
  cases x with
  | hash y => exact ⟨lower (look s.1.table y), by
      simp only [noted, Game.on, gHost, simHost, lower, Functor.map_map, Common.via_map]; rfl, w _ y⟩
  | new => cases hx
  | signer j m =>
    cases m with
    | hash y => exact ⟨lower (look s.1.table y), by
        simp only [noted, Game.on, gHost, host_hash, lower, Functor.map_map, Common.via_map]; rfl, w _ y⟩
    | _ => cases hx
/-- The slots of a signer that have no session. -/
def idle (o : Option (Slot S)) : ℕ := o.elim 0 fun sl => #{k ∈ range S.cap | sl.sessions k = none}
/-- The calls that the game may still make. -/
def budget (dn : Desk S × List Note) : ℕ :=
  (U - dn.1.next) * (5 * S.cap) + 4 * ∑ i ∈ range U, idle (dn.1.slots i) + 2 * dn.2.length + 2
theorem idle_update (f : ℕ → Option (Slot S)) {j : ℕ} (hj : j < U) (v : Option (Slot S)) :
    ∑ i ∈ range U, idle (update f j v i) + idle (f j) = ∑ i ∈ range U, idle (f i) + idle v := by
  rw [← add_sum_erase _ _ (mem_range.2 hj), ← add_sum_erase _ (fun i => idle (f i)) (mem_range.2 hj), update_self,
    sum_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)]]
  omega
/-- Every signer has a number under `U` and is simulated. -/
def Sims (d : Desk S) : Prop := ∀ i sl, d.slots i = some sl → i < U ∧ ∃ p t ss, sl = .sim p t ss
variable {U make}
theorem step_cost (hmake : ∀ i, i < U → (make i).Calls (fun _ => true) S.cap ∧ Leaves (fun m => ∃ p t ss, m.1 = .sim p t ss) (make i))
    (x : Move S.X S.Off) (hx : ¬ x.isHash) (d : Desk S) (l : List Note) (h : Sims U d) :
    ∃ c ≤ budget U (d, l), (gHost a U make x (d, l)).Calls (fun _ => true) c ∧
      Leaves (fun r => Sims U r.2.1 ∧ budget U r.2 + c ≤ budget U (d, l)) (gHost a U make x (d, l)) := by
  have put : ∀ i p t ss T n sh, i < U → Sims U (⟨T, update d.slots i (some (.sim p t ss)), sh, n⟩ : Desk S) :=
    fun i p t ss T n sh hi j sl hj => by
      rcases slots_update hj with ⟨rfl, rfl⟩ | ⟨-, hj⟩
      · exact ⟨hi, p, t, ss, rfl⟩
      · exact h j sl hj
  cases x with
  | hash y => exact absurd rfl hx
  | new =>
    by_cases hU : d.next < U
    · rw [gHost, host_new a U make d hU]
      obtain ⟨n, hn⟩ : ∃ n, U - d.next = n + 1 := ⟨U - d.next - 1, by omega⟩
      refine ⟨S.cap, by simp only [budget, hn, add_mul]; omega, Prog.Calls.map (Prog.Calls.bind (b := 0) (hmake _ hU).1 fun _ => trivial), ?_⟩
      rw [_root_.map_bind]
      refine Steps.leaves_seq (hmake _ hU).2 fun m ⟨p, t, ss, e⟩ => ⟨by rw [made, e]; exact put _ p t ss _ _ _ hU, ?_⟩
      have e1 := idle_update U d.slots hU (some m.1)
      have e2 : idle (some m.1) ≤ S.cap := (card_filter_le _ _).trans_eq (card_range _)
      have hn' : U - (d.next + 1) = n := by omega
      simp only [budget, made, noteOf, List.nil_append, hn, hn', add_mul]
      omega
    · rw [gHost, simHost, if_neg hU]; exact ⟨0, Nat.zero_le _, trivial, h, le_rfl⟩
  | signer i m =>
    rcases hi : d.slots i with _ | sl
    · have e : noteOf (S := S) a (.signer i m) d = [] := by simp only [noteOf]; cases m <;> simp [hi]
      simp only [gHost, simHost, hi, e]
      cases m with
      | hash y => exact absurd rfl hx
      | _ => exact ⟨0, Nat.zero_le _, trivial, h, le_rfl⟩
    obtain ⟨hU, p, t, ss, rfl⟩ := h i sl hi
    have keep : ∀ T t', budget U ((⟨T, update d.slots i (some (.sim p t' ss)), d.shifts, d.next⟩ : Desk S), l) + 0 ≤
        budget U (d, l) := fun T t' => by
      have := idle_update U d.slots hU (some (.sim p t' ss))
      rw [hi, show idle (some (Slot.sim p t' ss : Slot S)) = idle (some (Slot.sim p t ss : Slot S)) from rfl] at this
      simp only [budget]; omega
    cases m with
    | hash y => exact absurd rfl hx
    | key r o =>
      simp only [gHost, simHost, hi, simStep]
      cases t <;> exact ⟨0, Nat.zero_le _, trivial, put _ _ _ _ _ _ _ hU, keep _ _⟩
    | answer k =>
      simp only [gHost, simHost, hi, simStep]
      refine ⟨0, Nat.zero_le _, trivial, ?_⟩
      split <;> [split_ifs; skip] <;> exact ⟨put _ _ _ _ _ _ _ hU, keep _ _⟩
    | «open» k msg r o =>
      by_cases c : ∃ T, t = some T ∧ ss k = none ∧ k < S.cap
      · obtain ⟨T, rfl, hs, hk⟩ := c
        simp only [gHost, simHost, hi, simStep, hs, hk, noteOf, if_true, and_self, _root_.map_bind, map_pure]
        refine ⟨2, Nat.le_add_left _ _, Prog.Calls.bind (b := 0) (Prog.Calls.digest (k := 1) (fun y => ?_) _ _) fun _ => trivial,
          Steps.leaves_seq' _ fun mu => ⟨put _ _ _ _ _ _ _ hU, ?_⟩⟩
        · unfold look; cases d.table y
          · exact Prog.Calls.call_one _
          · trivial
        · obtain ⟨e, he⟩ : ∃ e : Session, e = ⟨mu, p.cs k, (p.h k).1, r⟩ := ⟨_, rfl⟩
          have e1 := idle_update U d.slots hU (some (.sim p (some T) (update ss k (some e))))
          have e2 : idle (some (Slot.sim p (some T) (update ss k (some e)) : Slot S)) <
              idle (some (Slot.sim p (some T) ss : Slot S)) := by
            simp only [idle, Option.elim, Slot.sessions]
            refine card_lt_card ⟨fun j hj => ?_, fun sub => ?_⟩
            · obtain ⟨h1, h2⟩ := mem_filter.1 hj
              refine mem_filter.2 ⟨h1, ?_⟩
              by_cases c : j = k
              · exact c ▸ hs
              · exact (update_of_ne c ..).symm.trans h2
            · simpa using (mem_filter.1 (sub (mem_filter.2 ⟨mem_range.2 hk, hs⟩))).2
          rw [hi] at e1
          simp only [budget, ← he, List.length_append, List.length_singleton]
          omega
      · have e : noteOf (S := S) a (.signer i (.open k msg r o)) d = [] := by
          cases t with
          | none => simp [noteOf, hi]
          | some T => simp only [noteOf, hi]; exact if_neg fun c' => c ⟨T, rfl, c'⟩
        have e' : simStep S a p (.open k msg r o) ⟨d.table, t, ss⟩ = pure (none, ⟨d.table, t, ss⟩) := by
          simp only [simStep]
          split
          · rename_i T _ h2; exact if_neg fun hk => c ⟨_, rfl, h2, hk⟩
          · rfl
        simp only [gHost, simHost, hi, e, e']
        exact ⟨0, Nat.zero_le _, trivial, put _ _ _ _ _ _ _ hU, keep _ _⟩
theorem own_noted (hmake : ∀ i, i < U → (make i).Calls (fun _ => true) S.cap ∧ Leaves (fun m => ∃ p t ss, m.1 = .sim p t ss) (make i))
    (E) (𝒜 : Adversary S) : (noted a U make E).Own Move.isHash (onSide fun _ => true) 𝒜 (5 * U * S.cap + 2) := by
  have mine : ∀ (A : Prog (Move S.X S.Off) Move.Reply (ℕ × Bytes × List Sig)) (dn : Desk S × List Note) n, Sims U dn.1 →
      budget U dn ≤ n → (noted a U make E).Mine Move.isHash (onSide fun _ => true) A dn n := by
    intro A
    induction A with
    | ret out =>
      intro dn n _ le
      have : (test' a E out dn).Calls (fun _ => true) n := (calls_seen _).map.mono (le_trans (by
        simp only [lastNotes, List.length_cons, budget]; omega) le)
      exact Law.calls_iff.2 (KeyOnly.spends_lower (KeyOnly.spends_true this))
    | draw p k ih => exact fun dn n h le b _ => ih b dn n h le
    | ask x k ih =>
      intro dn n h le
      show ite (x.isHash = true) (∀ r, (noted a U make E).Mine _ _ (k r) dn n) (Law.Spends _ (lower (gHost a U make x dn)) n
        fun r m => (noted a U make E).Mine _ _ (k r.1) r.2 m)
      split_ifs with hx
      · exact fun r => ih r dn n h le
      · obtain ⟨c, c0, c1, c2⟩ := step_cost a hmake x hx dn.1 dn.2 h
        refine KeyOnly.spends_lower (KeyOnly.spends_mono (KeyOnly.spends_of c1 c2 (n - c)) (by have := c0.trans le; omega)
          fun r m m' e y => ih r.1 r.2 m' y.2.1 ?_)
        have := y.2.2.trans le
        omega
  intro _
  exact mine (𝒜 a) (.empty, []) _ (fun _ _ h => nomatch h) (by simp [budget, Desk.empty, idle]; ring_nf; omega)

/-! ## The two bounds -/
theorem head_mass (B : Set Bytes) (k : ℕ) (h : B.encard ≤ k) :
    (unif Out).toOuterMeasure {o | take 64 o ∈ B} ≤ .ofReal (k / 2 ^ 512) := by
  refine le_trans (le_of_eq ?_) ((mean_take_set 64 (by norm_num) B k h).trans (le_of_eq ?_))
  · rw [PMF.toOuterMeasure_apply]
    refine tsum_congr fun o => ?_
    dsimp only
    by_cases e : take 64 o ∈ B
    · rw [Set.indicator_of_mem (by exact e), ind_pos (by exact e), mul_one]
    · rw [Set.indicator_of_notMem (by exact e), ind_neg (by exact e), mul_zero]
  · rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two]; simp
/-- Two points with one head. -/
def Meets (s : Seen fun _ : Bytes => Out) : Prop := ¬ Apart (fun _ o => take 64 o) s
/-- A value that begins as a key does. -/
def Begins (U : ℕ) (κ : ℕ → Vec 8 Fq) (s : Seen fun _ : Bytes => Out) : Prop := ∃ x ∈ s, x.2 ∈ {o | take 64 o ∈ heads a U κ}
variable (hmake : ∀ i, i < U → (make i).Calls (fun _ => true) S.cap ∧ Leaves (fun m => ∃ p t ss, m.1 = .sim p t ss) (make i))
  {𝒜 : Adversary S} {v : Gains} (hv : v.Bounds Move.isHash 𝒜)
include hmake hv
theorem meets_le : (noted a U make Meets).chance 𝒜 ≤ v.collide 1 (5 * U * S.cap + 2) (1 / 2 ^ 512) := by
  refine (noted_le_logged a U make (fun s s' sub h ap => h fun x hx y hy => ap x (sub x hx) y (sub y hy)) 𝒜).trans
    ((((Common.Hop.collides _ _ _ _ (noted a U make Meets) Move.isHash (fun _ => true) 𝒜).2 v 1 _ (profile_noted a U make _)
      hv).1 Bytes (fun _ o => take 64 o) _ (by positivity) fun z z' y' _ _ _ => ?_).1 (own_noted a hmake _ 𝒜))
  have := head_mass {take 64 y'} 1 (by simp)
  rw [Nat.cast_one] at this
  exact this
theorem begins_le (κ : ℕ → Vec 8 Fq) :
    (noted a U make (Begins a U κ)).chance 𝒜 ≤ max 0 (v.search 1 (5 * U * S.cap + 2) (U / 2 ^ 512)) := by
  refine (noted_le_logged a U make (fun s s' sub ⟨x, hx, h⟩ => ⟨x, sub x hx, h⟩) 𝒜).trans
    (((Common.Hop.collides _ _ _ _ (noted a U make (Begins a U κ)) Move.isHash (fun _ => true) 𝒜).2 v 1 _
      (profile_noted a U make _) hv).2 (fun _ => {o | take 64 o ∈ heads a U κ}) _ (by positivity)
      (fun _ _ => head_mass _ U ?_) (own_noted a hmake _ 𝒜))
  have : heads a U κ = (fun i => (PK.of a (κ i)).encode.take 64) '' (range U : Set ℕ) := by ext b; simp [heads, eq_comm]
  rw [this]
  exact (Set.encard_image_le _ _).trans_eq (by rw [Set.encard_coe_eq_coe_finsetCard, card_range])
end ShortLived.Many.EndProof
