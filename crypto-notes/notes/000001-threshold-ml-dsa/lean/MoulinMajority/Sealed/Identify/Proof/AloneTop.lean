import MoulinMajority.Sealed.Identify.Proof.AloneWeave
import MoulinMajority.Sealed.Identify.Proof.CountLinear
import MoulinMajority.Sealed.Identify.Proof.Top
import MoulinMajority.Sealed.Identify.Proof.SeekTop
/-! # Gains and counts pass through the coordinator -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.One
open Classical Function Common Common.Threshold Common.Hop
variable {G : Setup} {V Q Q' α β κ : Type} {R : Q → Type} {R' : Q' → Type} {D : Form G V}

theorem spends_alone {c : Q → Bool} {p : Prog Q R α} : ∀ {n P}, Law.Spends c p n P → Law.Spends (onBelow c) (alone p) n P := by
  induction p with
  | ret a => exact id
  | draw q k ih => exact fun h b m => ih b (h b m)
  | ask x k ih => exact fun h => ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_alone {c : Q → Bool} {p : Prog Q R α} : ∀ {n}, Law.Calls c p n → Law.Calls (onBelow c) (alone p) n := by
  induction p with
  | ret a => exact id
  | draw q k ih => exact fun h b m => ih b (h b m)
  | ask x k ih => exact fun h => ⟨h.1, fun r => ih r (h.2 r)⟩
variable {mv : (x : Threshold.Move (layered D)) → Prog Q' R' x.Reply} {salt : Shot G → Prog Q' R' Dig} {dec : Reader G} {n o s a : ℕ} {c : Q' → Bool}
  {H : Start D → CoordCode D κ}
abbrev Owed (o s a : ℕ) (q : CoordCode D κ) (N : ℕ) : Prop := Pay (weight o s a) q N fun _ => True
variable (hm : ∀ x, Law.Calls c (mv x) (if x.isOracle then o else s)) (hs : ∀ x, Law.Calls c (salt x) a)
include hm in
theorem upTo_spends (e : ℕ) (q : CoordCode D κ) : ∀ N K, Owed o s a q N → N + e ≤ K →
    Law.Spends c (upTo mv q) K fun u k => ∃ N', Owed o s a (Place.rest q u) N' ∧ N' + e ≤ k := by
  induction q with
  | ret y => exact fun N K h l => ⟨N, h, l⟩
  | draw p k ih => exact fun N K h l b m => Law.spends_map.2 (ih b N K (h b m) l)
  | ask x k ih =>
    intro N K h l
    cases x with
    | inr u => exact ⟨N, h, l⟩
    | inl x =>
      have w : (if x.isOracle then o else s) ≤ N := h.1
      exact Law.spends_bind.2 (Law.spends_of_calls (hm x) (by omega) fun r k' l' => Law.spends_map.2 (ih r _ k' (h.2 r) (by
        show N - (if x.isOracle then o else s) + e ≤ k'; omega)))
include hs in
theorem calls_salting (u : Sight G V) (y) : Law.Calls c (salting salt u y) a := by
  unfold salting; cases u.2.salt
  exacts [trivial, Law.calls_map.2 (hs _)]
include hm hs in
theorem mine_le (b : Foe D) : ∀ (t : Seat H) N m K, Owed o s a t.rest N → Law.Calls (!Turn.isOracle ·) b m → N + s * m ≤ K →
    (coordinating mv salt H).Mine Turn.isOracle (onBelow c) b t K := by
  induction b with
  | ret y =>
    intro t N m K h _ l
    refine calls_alone (p := ending' mv salt y t.rest) (Law.calls_mono (Pay.calls (P := fun _ => True) (h.via fun x => ?_)) (by omega))
    cases x with
    | inl x => simpa [weight] using Pay.ofCalls (k := 1) (hm x) fun _ => by simp
    | inr u => simpa [weight] using Pay.ofCalls (k := 1) (calls_salting hs u y) fun _ => by simp
  | draw p k ih => exact fun t N m K h u l b w => ih b t N m K h (u b w) l
  | ask x k ih =>
    intro t N m K h u l
    show (if Turn.isOracle x then ∀ r, (coordinating mv salt H).Mine Turn.isOracle (onBelow c) (k r) t K else Law.Spends (onBelow c) ((coordinating mv salt H).host x t) K
      fun r m => (coordinating mv salt H).Mine Turn.isOracle (onBelow c) (k r.1) r.2 m)
    split_ifs with e
    · exact fun r => ih r t N _ K h (u.2 r) (by simpa [e] using l)
    have one : 1 ≤ m := by simpa [e] using u.1
    have sm : s * (m - 1) + s = s * m := by rw [← Nat.mul_succ]; congr 1; omega
    have u' (r) : Law.Calls (!Turn.isOracle ·) (k r) (m - 1) := by simpa [e] using u.2 r
    rw [host_eq]
    refine spends_alone ?_
    cases x with
    | inl x =>
      have w : Law.Calls c (forwards mv (asks t.rest) x) s := by
        unfold forwards; split_ifs
        exacts [by simpa [show x.isOracle = false from by simpa [Turn.isOracle] using e] using hm x, trivial]
      exact Law.spends_map.2 (Law.spends_of_calls w (by omega) fun r k' l' => ih r t N _ k' h (u' r) (by omega))
    | inr y =>
      obtain ⟨q, eq⟩ : ∃ q, t.rest = q := ⟨_, rfl⟩
      obtain ⟨g, v, w⟩ := hosted_eq mv salt t q eq
      rw [w]; rw [eq] at h
      refine Law.spends_map.2 ?_
      have same (e' : resume mv salt y q = pure (.top q)) : Law.Spends c (resume mv salt y q) K fun r k' =>
          (coordinating mv salt H).Mine Turn.isOracle (onBelow c) (k (if (asks q).isSome then asks (Place.rest q r) else none)) (g r) k' := by
        rw [e']; exact ih _ _ N _ K (by rw [v, rest_top]; exact h) (u' _) (by omega)
      rcases q with _ | _ | ⟨x | z, f⟩
      iterate 3 exact same rfl
      have ha : a ≤ N := h.1
      exact Law.spends_bind.2 (Law.spends_of_calls (calls_salting hs z y) (by omega) fun r k' l' => Law.spends_map.2
        ((upTo_spends hm (s * (m - 1)) (f r) _ k' (h.2 r) (by show N - a + _ ≤ k'; omega)).imp fun p k'' ⟨N', h', l''⟩ =>
          ih _ (g (some ⟨r, p⟩)) N' _ k'' (Eq.mpr (congrArg (Owed o s a · N') (v _)) h') (u' _) l''))
theorem owed_code (z) : Owed o s a (coordCode (D := D) dec n z) (turns n * unit G o s a) := by
  refine .map _ (Cost.out ?_ _)
  refine ((cost_ask _).bind fun y => (Few.few_lifetime dec _ _ (by split_ifs with e; exacts [by simp at e; omega, le_rfl])
    (by split_ifs with e; exacts [by simp at e; omega, by omega]) n _).last).up ?_
  have := small_le (G := G) (o := o) (s := s) (a := a)
  unfold turns; nlinarith
include hm hs in
theorem own_le {A : Rogue D} {m N} (w : ∀ z, Owed o s a (H z) N) (h : Common.Sends Turn.isOracle A m) :
    (coordinating mv salt H).Own Turn.isOracle (onBelow c) A (N + s * m) := fun z =>
  spends_alone (Law.spends_map.2 ((upTo_spends hm (s * m) _ _ _ (w z) le_rfl).imp fun p k ⟨N, u, l⟩ => mine_le hm hs _ ⟨z, p⟩ N m k u (h _) l))
/-- Moves are single calls, marked as the game marks them, and salts are not marked. -/
structure Direct (mv : (x : Threshold.Move (layered D)) → Prog Q' R' x.Reply) (salt : Shot G → Prog Q' R' Dig) (c : Q' → Bool) : Prop where
  move : ∀ x, ∃ (y : Q') (f : R' y → x.Reply), mv x = .ask y (fun r => .ret (f r)) ∧ c y = x.isOracle
  (off : ∀ x, Law.Calls c (salt x) 0) (one : ∀ x, Law.Calls (!c ·) (salt x) 1)
/-- The code makes as many calls and other moves as that of the coordinator. -/
def Small (H : Start D → CoordCode D κ) (n : ℕ) : Prop := (∀ z, Owed 1 0 0 (H z) (coordCalls G n)) ∧ ∀ z, Owed 0 1 1 (H z) (coordMoves G n)
theorem small_code : Small (coordCode (D := D) dec n) n :=
  ⟨fun z => (owed_code z).up (by unfold coordCalls unit; simp), fun z => (owed_code z).up (by unfold coordMoves unit; simp)⟩
theorem passed (d : Direct mv salt c) (sm : Small H n) {A : Rogue D} {m} {v : Gains} (h : Common.Sends Turn.isOracle A m) (hv : v.Bounds Turn.isOracle A) :
    let P z := Prod.fst <$> (H z).serve (beside mv salt (cheaters A)) ⟨z, none⟩
    (v.under id (coordCalls G n)).Bounds c P ∧ Common.Sends c P (m + coordMoves G n) := by
  have pr : (coordinating mv salt H).Profile Turn.isOracle c id := by
    rintro (x | y) t e
    swap; · cases e
    refine ⟨alone (forwards mv (asks (Seat.rest H t)) x), rfl, fun k => ?_⟩
    unfold forwards; split_ifs
    · obtain ⟨y, f, w, u⟩ := d.move x
      rw [w]; exact ⟨u.trans e, le_rfl, fun _ => trivial⟩
    · trivial
  have p := tools.passes _ _ _ _ _ _ _ _ (coordinating mv salt H) _ c id pr
  have o₁ := own_le (mv := mv) (H := H) (o := 1) (s := 0) (a := 0) (c := c) (fun x => by
    obtain ⟨y, f, w, u⟩ := d.move x; rw [w]; exact ⟨by rw [u]; cases x.isOracle <;> simp, fun _ => trivial⟩) d.off sm.1 h
  have o₂ := own_le (mv := mv) (H := H) (o := 0) (s := 1) (a := 1) (c := (!c ·)) (fun x => by
    obtain ⟨y, f, w, u⟩ := d.move x; rw [w]; exact ⟨by show (!c y).toNat ≤ _; rw [u]; cases x.isOracle <;> simp, fun _ => trivial⟩) d.one sm.2 h
  have s₂ := p.2.1 A _ o₂
  rw [show coordMoves G n + 1 * m = m + coordMoves G n by ring] at s₂
  refine ⟨fun k j => ?_, fun z => ((run_pads A mv salt z).calls _ _).1 (s₂ z)⟩
  by_cases ne : Nonempty (Start D)
  · obtain ⟨z⟩ := ne
    have := bounds_pads (run_pads A mv salt) (p.1 ⟨⟨z, .top _⟩⟩ A v _ o₁ hv)
    rw [show coordCalls G n + 0 * m = coordCalls G n by ring] at this
    exact this k j
  · exact absurd ⟨Classical.choice (by
      obtain ⟨y, -⟩ := (fixed (fun z => (Oracle.law G z).support_nonempty.some) (layered D).setup).support_nonempty
      exact ⟨(y.1, fun _ => none)⟩)⟩ ne
theorem spends_then {c : Q → Bool} {g : α → Prog Q R β} {q} {p : Prog Q R α} : ∀ {n P}, Law.Spends c p n P → (∀ a m, P a m → Law.Calls c (g a) (m + q)) →
    Law.Calls c (p >>= g) (n + q) := by
  induction p with
  | ret a => exact fun h u => u a _ h
  | draw p k ih => exact fun h u b m => ih b (h b m) u
  | ask x k ih => exact fun h u => ⟨h.1.trans (Nat.le_add_right ..), fun r => Law.calls_mono (ih r (h.2 r) u) (by have := h.1; omega)⟩
theorem Direct.calls (d : Direct mv salt c) (x) : Law.Calls c (mv x) (if x.isOracle then 1 else 0) := by
  obtain ⟨y, f, w, u⟩ := d.move x; rw [w]; exact ⟨by rw [u]; cases x.isOracle <;> simp, fun _ => trivial⟩
theorem calls_left (d : Direct mv salt c) (b : Foe D) : ∀ (t : Seat H) N q, Owed 1 0 0 t.rest N → Law.Calls Turn.isOracle b q →
    Law.Calls c (leftRun mv salt H t b) (N + q) := by
  induction b with
  | ret y =>
    intro t N q h _
    refine Law.calls_mono (p := ending' mv salt y t.rest) (Pay.calls (P := fun _ => True) (h.via fun x => ?_)) (Nat.le_add_right ..)
    cases x with
    | inl x => simpa [weight] using Pay.ofCalls (k := 1) (d.calls x) fun _ => by simp
    | inr u => simpa [weight] using Pay.ofCalls (k := 1) (calls_salting d.off u y) fun _ => by simp
  | draw p k ih => exact fun t N q h u b w => ih b t N q h (u b w)
  | ask x k ih =>
    intro t N q h u
    rw [left_ask]
    cases x with
    | inl x =>
      have w : Law.Calls c (forwards mv (asks t.rest) x) x.isOracle.toNat := by
        unfold forwards; split_ifs
        exacts [Law.calls_mono (d.calls x) (by cases x.isOracle <;> simp), trivial]
      have one : x.isOracle.toNat ≤ q := u.1
      exact Law.calls_bind.2 (Law.spends_map.2 (Law.spends_of_calls w (by omega) fun r m l => Law.calls_mono (ih r t N _ h (u.2 r)) (by
        show N + (q - x.isOracle.toNat) ≤ m; omega)))
    | inr y =>
      obtain ⟨p, eq⟩ : ∃ p, t.rest = p := ⟨_, rfl⟩
      obtain ⟨g, v, w⟩ := hosted_eq mv salt t p eq
      rw [w, bm]; rw [eq] at h
      refine spends_then (P := fun z m => ∃ N', Owed 1 0 0 (Place.rest p z) N' ∧ N' + 0 ≤ m) ?_ fun z m ⟨N', h', l⟩ =>
        Law.calls_mono (ih _ (g z) N' q (Eq.mpr (congrArg (Owed 1 0 0 · N') (v _)) h') (u.2 _)) (by omega)
      rcases p with _ | _ | ⟨x | z, f⟩
      iterate 3 exact ⟨N, h, le_rfl⟩
      exact Law.spends_bind.2 (Law.spends_of_calls (calls_salting d.off z y) (Nat.zero_le _) fun r k' l' => Law.spends_map.2
        (upTo_spends d.calls 0 (f r) _ k' (h.2 r) l'))
theorem calls_passed (d : Direct mv salt c) (sm : Small H n) {A : Rogue D} {q} (h : ∀ z, Law.Calls Turn.isOracle (A z) q) (z) :
    Law.Calls c (Prod.fst <$> (H z).serve (beside mv salt (cheaters A)) ⟨z, none⟩) (q + coordCalls G n) := by
  refine ((run_pads A mv salt z).calls _ _).1 ?_
  rw [run_eq, Nat.add_comm]
  exact spends_then (upTo_spends d.calls 0 (H z) _ (coordCalls G n) (sm.1 z) (Nat.le_of_eq (Nat.add_zero _))) fun w m ⟨N, u, l⟩ => Law.calls_mono (calls_left d _ ⟨z, w⟩ N q u (h _)) (by omega)
theorem opened_eq (B : Cheaters D) (z) : B.opened dec n z =
    Prod.fst <$> (coordCode dec n z).serve (beside (fun x => .ask (.inl x) .ret) (fun u => .ask (.inr u) .ret) B) (B.first z) := by
  rw [coordCode, Common.serve_map, Functor.map_map, Cheaters.opened]
  congr 2
  funext x s
  cases x with
  | inl x => rfl
  | inr u => refine congrArg (_ >>= ·) (funext fun y => ?_); unfold salting; cases u.2.salt <;> rfl
theorem joined_eq (B : Cheaters D) (z) : B.joined dec n z =
    (fun y => (y.1, y.2.read)) <$> Prod.fst <$> (coordCode dec n z).serve (beside call (fun _ => sample (unif Dig)) B) (B.first z) := by
  rw [Cheaters.joined, opened_eq, mv', serve_via']
  congr 3
  funext x s
  cases x with
  | inl x => rfl
  | inr u =>
    refine (bind_via' ..).trans ?_
    rw [Common.via_via]
    refine congrArg₂ (· >>= ·) rfl (funext fun y => ?_); unfold salting; cases u.2.salt <;> rfl
theorem direct_opened : Direct (D := D) (R' := Two Threshold.Move.Reply fun _ : Shot G => Dig) (fun x => .ask (.inl x) .ret) (fun u => .ask (.inr u) .ret) marked :=
  ⟨fun x => ⟨.inl x, id, rfl, rfl⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem direct_joined : Direct (D := D) call (fun _ => sample (unif Dig)) Threshold.Move.isOracle :=
  ⟨fun x => ⟨x, id, rfl, rfl⟩, fun _ _ _ => trivial, fun _ _ _ => trivial⟩
theorem _root_.MoulinMajority.Sealed.Identify.Capped.gains {A : Rogue D} {m v} (h : Capped A m v) : Grows v ∧ v.Bounds Turn.isOracle A := by
  rcases h.2 with ⟨q, rfl, u⟩ | ⟨q, d, k, rfl, B, u, rfl⟩
  exacts [⟨gainsGrow.1 q, (tools.meets _ _ _ _ _).1 A q u⟩, ⟨gainsGrow.2 q d k, (tools.meets _ _ _ _ _).2 B q d k u⟩]
theorem _root_.MoulinMajority.Sealed.Identify.Grows.under {v : Gains} (h : Grows v) (N : ℕ) : Grows (v.under id N) :=
  ⟨fun _ _ _ _ l => h.1 _ _ _ _ (Nat.add_le_add_right l _), fun _ _ _ _ l => h.2.1 _ _ _ _ (Nat.add_le_add_right l _), fun _ _ _ l => h.2.2 _ _ _ (Nat.add_le_add_right l _)⟩
theorem _root_.MoulinMajority.Sealed.Identify.Capped.joined {A : Rogue D} {m v} (h : Capped A m v) : (v.under id (coordCalls G n)).Bounds Threshold.Move.isOracle ((cheaters A).joined dec n) ∧
    Common.Sends Threshold.Move.isOracle ((cheaters A).joined dec n) (m + coordMoves G n) := by
  obtain ⟨u, w⟩ := passed direct_joined (small_code (dec := dec) (n := n)) h.1 h.gains.2
  rw [show (cheaters A).joined dec n = _ from funext (joined_eq _)]
  exact ⟨Shared.Gauss.Tidy.bounds_map' _ u w, fun z => Law.calls_map.2 (w z)⟩
theorem _root_.MoulinMajority.Sealed.Identify.Capped.opened {A : Rogue D} {m v} (h : Capped A m v) : (v.under id (coordCalls G n)).Bounds marked ((cheaters A).opened dec n) ∧
    Common.Sends marked ((cheaters A).opened dec n) (m + coordMoves G n) := by
  rw [show (cheaters A).opened dec n = _ from funext (opened_eq _)]
  exact passed direct_opened small_code h.1 h.gains.2
theorem pads_chance {I Z σ : Type} {W : Z → Type} (ν : (z : Z) → PMF (W z)) (f : Prog Z W (I × σ)) (h : (x : Q) → σ → Prog Z W (R x × σ))
    (l : α → σ → Prog Z W Bool) {A B : I → Prog Q R α} (u : ∀ i, Pads (A i) (B i)) : (Game.on ν f h l).chance A = (Game.on ν f h l).chance B := by
  rw [chance_on, chance_on]
  exact congrArg (fun p : PMF Bool => (p true).toReal) ((Pads.then f fun y => ((u y.1).serve h y.2).bind fun _ => .refl _).lazy ν _)
theorem adv_alone (A : Rogue D) (P : RunSummary G → Config (layered D) → Prop) :
    (model D).adv (.random (Oracle.law G)) G.corrupt (fun y g => pure (P y.1 g)) ((coordinating call (fun _ => sample (unif Dig)) (coordCode dec n)).run A) =
    (model D).adv (.random (Oracle.law G)) G.corrupt (fun y g => pure (P y.1 g)) ((cheaters A).joined dec n) := by
  rw [adv_eq', adv_eq', show (cheaters A).joined dec n = _ from funext (joined_eq _), Shared.Gauss.Tidy.on_map']
  exact pads_chance _ _ _ _ (run_pads (H := coordCode dec n) A call fun _ => sample (unif Dig))
theorem odds_alone (A : Rogue D) (bad) : oddsAlone dec n A true bad = odds dec (cheaters A) n bad := by
  rw [oddsAlone, odds, ← adv_alone A fun y g => bad y ∧ y.1 ∈ g.log.pub.1 ∧ Budget g.log]; simp only [true_imp_iff]
theorem rareAlone {bad} (h : Rare bad) : RareAlone bad := fun G V D dec n A n₀ M₀ S₀ m v ok room rd rp cap => by
  have := h G V D dec (cheaters A) n n₀ M₀ S₀ _ _ ok room rd rp (cap.gains.1.under _) cap.joined.1 cap.joined.2
  beta_reduce
  rw [odds_alone]
  simpa only [rootTerm, addedTerm, Gains.under, id, one_mul] using this
theorem soundAlone (h : SoundWithoutBudget) : SoundWithoutBudgetAlone := fun G V D dec n A m v ok rd cap => by
  have := h G V D dec (cheaters A) n _ _ ok rd (cap.gains.1.under _) cap.joined.1 cap.joined.2
  rw [← adv_alone A fun y _ => ∃ x ∈ y.2.2.1, ¬ ({ x.2 with misfit := none } : Finding G).Sound y.1.committee G.corrupt (G.corrupt ∪ y.2.2.2) x.1] at this
  simpa only [oddsAlone, Gains.under, id, one_mul, Bool.false_eq_true, false_imp_iff, and_true] using this
theorem findsAlone (h : FailureGivesFinding) : FailureGivesFindingAlone := fun G V D dec n A n₀ M₀ S₀ m v ok room rd rp cap => by
  have := h G V D dec (cheaters A) n n₀ M₀ S₀ _ _ ok room rd rp (cap.gains.1.under _) cap.opened.1 cap.opened.2
  beta_reduce
  rw [odds_alone]
  simpa only [rootTerm, addedTerm, Gains.under, id, one_mul] using this
abbrev Hashes (G : Setup) := List (Hashed G × Dig)
/-- Logs the hashes that the coordinator forms. -/
def logger : (x : Threshold.Move (layered D) ⊕ Sight G V) → Hashes G → CoordCode D (Two Threshold.Move.Reply (fun _ => Answer G) x × Hashes G)
  | .inl x, l => .ask (.inl x) fun y => .ret (y, hashed x y ++ l)
  | .inr u, l => .ask (.inr u) fun y => .ret (y, l)
theorem owed_logged (q : CoordCode D κ) : ∀ N l, Owed o s a q N → Owed o s a (q.serve logger l) N := by
  induction q with
  | ret y => exact fun _ _ _ => trivial
  | draw p k ih => exact fun N l h b m => ih b N l (h b m)
  | ask x k ih => cases x <;> exact fun N l h => ⟨h.1, fun r => ih r _ _ (h.2 r)⟩
def tracing (B : Cheaters D) : (x : Threshold.Move (layered D) ⊕ Sight G V) → B.σ × Hashes G →
    Moving D (Two Threshold.Move.Reply (fun _ => Answer G) x × B.σ × Hashes G)
  | .inl x, s => .ask x fun y => .ret (y, s.1, hashed x y ++ s.2)
  | .inr u, s => B.act u s.1 >>= fun y => (·, y.2, s.2) <$> salting (fun _ => sample (unif Dig)) u y.1
theorem via_self (p : Prog Q R α) : p.via call = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem nested (B : Cheaters D) (q : CoordCode D κ) : ∀ l s, Prod.fst <$> (q.serve logger l).serve (beside call (fun _ => sample (unif Dig)) B) s =
    (fun y => (y.1, y.2.2)) <$> q.serve (tracing B) (s, l) := by
  induction q with
  | ret y => exact fun _ _ => rfl
  | draw p k ih => exact fun l s => congrArg (Prog.draw p) (funext fun b => ih b l s)
  | ask x k ih =>
    intro l s
    cases x with
    | inl x => exact congrArg (Prog.ask x) (funext fun y => ih y _ s)
    | inr u =>
      show Prod.fst <$> (((B.act u s).via call >>= fun y => (·, y.2) <$> salting (fun _ => sample (unif Dig)) u y.1) >>= fun r =>
        ((k r.1).serve logger l).serve (beside call (fun _ => sample (unif Dig)) B) r.2) =
        _ <$> ((B.act u s >>= fun y => (·, y.2, l) <$> salting (fun _ => sample (unif Dig)) u y.1) >>= fun r => (k r.1).serve (tracing B) r.2)
      rw [via_self, ba, ba, mb, mb]
      refine congrArg _ (funext fun y => ?_)
      rw [bm, bm, mb, mb]
      exact congrArg _ (funext fun r => ih r l y.2)
theorem traced_eq (B : Cheaters D) (z) : B.traced dec n z = (fun y => ((y.1.1, y.1.2.read), y.2)) <$>
    Prod.fst <$> ((coordCode dec n z).serve logger []).serve (beside call (fun _ => sample (unif Dig)) B) (B.first z) := by
  rw [nested, coordCode, Common.serve_map, Functor.map_map, Functor.map_map, Cheaters.traced]
  congr 2
  funext x s
  cases x with
  | inl x => rfl
  | inr u => refine congrArg (_ >>= ·) (funext fun y => ?_); unfold salting; cases u.2.salt <;> rfl
theorem _root_.MoulinMajority.Sealed.Identify.Capped.traced {A : Rogue D} {m v} (h : Capped A m v) : Bounded dec (cheaters A) n (m + coordMoves G n) (v.under id (coordCalls G n)) := by
  obtain ⟨u, w⟩ := passed (H := fun z => (coordCode dec n z).serve logger []) (n := n) direct_joined
    ⟨fun z => owed_logged _ _ _ (small_code.1 z), fun z => owed_logged _ _ _ (small_code.2 z)⟩ h.1 h.gains.2
  have e : (cheaters A).traced dec n = _ := funext (traced_eq _)
  exact ⟨h.gains.1.under _, e ▸ Shared.Gauss.Tidy.bounds_map' _ u w, e ▸ fun z => Law.calls_map.2 (w z), by unfold coordMoves turns; nlinarith [Nat.zero_le (n * G.n)]⟩
theorem root_split (x y : ℝ) : √(x + y) ≤ √x + √y := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt' (x := x), Real.sq_sqrt' (x := y), le_max_left x 0, le_max_left y 0, mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]
theorem rareTightAlone {bad} (h : RareTight bad) : RareTightAlone bad := fun G V D dec n A n₀ M₀ S₀ m v ok room rd rp cap => by
  have := h G V D dec (cheaters A) n n₀ M₀ S₀ _ _ ok room rd rp cap.traced
  have r := root_split (blameError G) (v.collide 1 (n₀ + own G (m + coordMoves G n) + coordCalls G n) (1 / 2 ^ 512) +
    addedTerm v G (n₀ + own G (m + coordMoves G n) + coordCalls G n) (m + coordMoves G n))
  beta_reduce
  rw [odds_alone, rest]
  have e₁ (c M) : addedTerm (v.under id (coordCalls G n)) G c M = addedTerm v G (c + coordCalls G n) M := by simp only [addedTerm, Gains.under, id, one_mul]
  have e₂ (c M) : rootTerm (v.under id (coordCalls G n)) G c M = rootTerm v G (c + coordCalls G n) M := by simp only [rootTerm, Gains.under, id, one_mul]
  have e₃ (c μ) : (v.under id (coordCalls G n)).collide 1 c μ = v.collide 1 (c + coordCalls G n) μ := by simp only [Gains.under, id, one_mul]
  dsimp only at this
  rw [e₁, e₂, e₃, add_assoc (blameError G)] at this
  linarith
theorem soundTightAlone (h : SoundWithoutBudgetTight) : SoundWithoutBudgetTightAlone := fun G V D dec n A m v ok rd cap => by
  have := h G V D dec (cheaters A) n _ _ ok rd cap.traced
  rw [← adv_alone A fun y _ => ∃ x ∈ y.2.2.1, ¬ ({ x.2 with misfit := none } : Finding G).Sound y.1.committee G.corrupt (G.corrupt ∪ y.2.2.2) x.1,
    show ∀ c μ, (v.under id (coordCalls G n)).collide 1 c μ = v.collide 1 (c + coordCalls G n) μ by simp only [Gains.under, id, one_mul, implies_true]] at this
  simpa only [oddsAlone, Bool.false_eq_true, false_imp_iff, and_true] using this
theorem collide_between (c : ℕ) {μ : ℝ} (p : 0 ≤ μ) (l : (c : ℝ) ≤ 2 ^ 81) : let x := (Gains.quantum (2 ^ 128) (2 ^ 64) (2 ^ 64)).collide 1 c μ
    2 ^ 196 * 2 ^ 128 * μ ≤ x ∧ x ≤ 1.001 * (2 ^ 196 * 2 ^ 128) * μ := by
  dsimp only [Gains.quantum]
  rw [show max (2 * ((1 : ℕ) : ℝ) - 1) 0 = 1 by norm_num]
  generalize hs : √_ = s
  have lo : 2 ^ 97 ≤ s := hs ▸ Real.le_sqrt_of_sq_le (by norm_num)
  have hi : s ≤ 2 ^ 97 + 2 ^ 40 := hs ▸ Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
  have nn : (0 : ℝ) ≤ c := c.cast_nonneg
  rw [show (1 : ℝ) * ((2 ^ 128 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * ((2 ^ 64 : ℕ) : ℝ) = 2 ^ 128 + 2 ^ 64 by norm_num, ← mul_assoc]
  refine ⟨mul_le_mul_of_nonneg_right ?_ p, mul_le_mul_of_nonneg_right ?_ p⟩
  · calc (2 : ℝ) ^ 196 * 2 ^ 128 = (2 * 2 ^ 97 + 0) ^ 2 * (2 ^ 128 + 0 + 0) := by norm_num
      _ ≤ _ := by gcongr; positivity
  · calc _ ≤ ((2 : ℝ) * (2 ^ 97 + 2 ^ 40) + 2 ^ 81) ^ 2 * (2 ^ 128 + 2 ^ 64 + 2 ^ 81) := by gcongr
      _ ≤ _ := by norm_num
set_option exponentiation.threshold 1100 in
theorem figuresAlone : FiguresAlone := fun G e => by
  have root {x : ℝ} (y : ℝ) (p : 0 ≤ y) (h : x ≤ y ^ 2) : √x ≤ y := Real.sqrt_le_iff.2 ⟨p, h⟩
  intro n M c v
  have hc : (c : ℝ) ≤ 2 ^ 81 := by simp only [c, n, M, own, coordCalls, turns, e]; norm_num
  suffices w : rest (.counted (2 ^ 128)) G n c M ≤ 1 / 2 ^ 92 ∧ rest v G n c M ≤ 1 / 2 ^ 91 by
    refine ⟨by simp only [n, coordCalls, turns, e]; norm_num, by simp only [n, coordMoves, turns, e]; norm_num, w.1, w.2,
      le_trans (by norm_num) (collide_between c (by positivity) hc).1, (collide_between c (by positivity) hc).2.trans (by norm_num), fun x r u => ?_⟩
    have b (y : ℝ) (p : 0 ≤ y) (l : 2 * (1 / 2 ^ 265) + (G.maxKeys : ℝ) / 2 ^ 146 ≤ y ^ 2) : x ≤ (y + 1 / 2 ^ 91) ^ 2 := (Real.sqrt_le_iff.1 (u.trans (add_le_add
      (root y p ((add_le_add (mul_le_mul_of_nonneg_left (Seek.check_small r).2 zero_le_two) le_rfl).trans l)) w.2))).2
    exact ⟨fun k => (b (1.0001 / 2 ^ 73) (by positivity) (by rw [k]; norm_num)).trans (by norm_num),
      fun k => (b (1.4143 / 2 ^ 62) (by positivity) (by rw [k]; norm_num)).trans (by norm_num)⟩
  refine ⟨?_, ?_⟩
  · refine le_trans (add_le_add (add_le_add (root (1 / 2 ^ 96) (by positivity) ?_) (le_of_eq (b := 0) ?_))
      (add_le_add (root (1.1 / 2 ^ 93) (by positivity) ?_) (le_of_eq (b := 0) ?_))) (by norm_num) <;>
    simp only [c, n, M, sought, veiled, addedTerm, rootTerm, widened, own, secrets, coordCalls, turns, Gains.under, Gains.counted, id, e] <;> norm_num
  · have u₁ := (collide_between c (μ := 1 / 2 ^ 512) (by positivity) hc).2
    have u₂ := (collide_between (own G (widened G M) + 1 * coordCalls G n) (μ := 1 / 2 ^ 512) (by positivity) (by
      simp only [n, M, widened, own, coordCalls, turns, e]; norm_num)).2
    have s₁ : sought (v.under id (coordCalls G n)) G M ≤ (1 / 2 ^ 151 + 2 * (1 / 2 ^ 96)) ^ 2 :=
      max_le (by positivity) (pow_le_pow_left₀ (by positivity) (add_le_add (root _ (by positivity) (by
        simp only [n, M, widened, own, coordCalls, turns, id, e]; norm_num)) (mul_le_mul_of_nonneg_left (root _ (by positivity) (by norm_num)) zero_le_two)) 2)
    refine le_trans (add_le_add (add_le_add (root (0.75 / 2 ^ 93) (by positivity) ?_) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (root (1 / 2 ^ 124) (by positivity) ?_) zero_le_two) (by norm_num)) (root (1 / 2 ^ 99) (by positivity) ?_)) (mul_le_mul_of_nonneg_left
      (root (1 / 2 ^ 96) (by positivity) ?_) zero_le_two))) (add_le_add (root (1.2 / 2 ^ 93) (by positivity) ?_) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (root (1 / 2 ^ 121) (by positivity) ?_) zero_le_two) (by norm_num)))) (by norm_num)
    · refine le_trans (add_le_add u₁ (add_le_add (add_le_add le_rfl u₁) le_rfl)) ?_
      simp only [v, c, n, M, own, secrets, coordCalls, turns, Gains.quantum, e]; norm_num
    iterate 2 simp only [c, n, M, own, secrets, coordCalls, turns, e]; norm_num
    · norm_num
    · refine le_trans (add_le_add s₁ (add_le_add le_rfl u₂)) ?_
      simp only [v, n, M, widened, own, secrets, coordCalls, turns, Gains.under, Gains.quantum, id, e]; norm_num
    · simp only [M, widened, secrets, id, e]; norm_num
theorem collide_cube (q d h c : ℕ) {μ : ℝ} (p : 0 ≤ μ) : (c : ℝ) ^ 3 * μ ≤ (Gains.quantum q d h).collide 1 c μ := by
  dsimp only [Gains.quantum]
  rw [show max (2 * ((1 : ℕ) : ℝ) - 1) 0 = 1 by norm_num]
  calc (c : ℝ) ^ 3 * μ = (0 + c) ^ 2 * ((0 + c) * μ) := by ring
    _ ≤ _ := by gcongr <;> positivity
theorem root_le_rest (q d h : ℕ) (G : Setup) (n c M : ℕ) : √((Gains.quantum q d h).collide 1 c (1 / 2 ^ 512)) ≤ rest (.quantum q d h) G n c M := by
  have k : 0 ≤ (Gains.quantum q d h).collide 1 c (1 / 2 ^ 512) := le_trans (by positivity) (collide_cube q d h c (by positivity))
  have a : 0 ≤ addedTerm (.quantum q d h) G c M := by
    unfold addedTerm; refine add_nonneg (add_nonneg ?_ k) (by positivity); simp only [Gains.quantum]; positivity
  have b : 0 ≤ rootTerm (.quantum q d h) G c M := by unfold rootTerm; simp only [Gains.quantum]; positivity
  have e : 0 ≤ (veiled ((Gains.quantum q d h).under id (coordCalls G n)) G M).1 := by simp only [veiled, Gains.under, Gains.quantum]; positivity
  have := Real.sqrt_le_sqrt (le_add_of_nonneg_right a : (Gains.quantum q d h).collide 1 c (1 / 2 ^ 512) ≤ _)
  have := Real.sqrt_nonneg (sought ((Gains.quantum q d h).under id (coordCalls G n)) G M + (veiled ((Gains.quantum q d h).under id (coordCalls G n)) G M).2)
  unfold rest; dsimp only; linarith
set_option exponentiation.threshold 1100 in
theorem limitsAlone : LimitsAlone := by
  refine ⟨fun G n c M => ⟨?_, ?_, ?_, ?_, ?_, ?_, fun q d h l => ?_⟩, fun c => ⟨?_, ?_, ?_, ?_, fun q d h l => ?_⟩, fun G V D n₀ M₀ S₀ m n e r => ?_⟩
  iterate 6 exact le_trans (Real.le_sqrt_of_sq_le (le_trans (by norm_num) (Seek.whole_figures.2 _ _ _ c _ (by positivity)))) (root_le_rest _ _ _ G n c M)
  · have : ((2 : ℝ) ^ 171) ^ 3 ≤ (c : ℝ) ^ 3 := by gcongr; exact_mod_cast l
    exact le_trans (Real.le_sqrt_of_sq_le (le_trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_right this (by positivity))) (collide_cube q d h c (by positivity))))
      (root_le_rest _ _ _ G n c M)
  iterate 3 exact le_trans (by norm_num) (Seek.whole_figures.2 _ _ _ c _ (by positivity))
  · exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left (Seek.whole_figures.2 _ _ _ c _ (by positivity)) (by positivity))
  · have : ((2 : ℝ) ^ 128) ^ 3 ≤ (c : ℝ) ^ 3 := by gcongr; exact_mod_cast l
    exact le_trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_right this (by positivity))) (collide_cube q d h c (by positivity))
  · obtain ⟨-, -, -, -, a, -, b⟩ := r
    unfold coordMoves turns at a b; rw [e] at a b; rw [min_self] at a
    exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
theorem pointwise : AnswersPointwise := fun G V D α H => by
  rintro (x | a) s o
  swap; · cases o
  refine ⟨_, ?_, rfl⟩
  unfold forwards; split_ifs
  exacts [⟨o, one_pos, fun _ => trivial⟩, trivial]
end MoulinMajority.Sealed.Identify.One
