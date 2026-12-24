import MoulinMajority.Sealed.Identify.Forms
import MoulinMajority.Sealed.Identify.Proof.AloneTop
import Common.Threshold.Proof.Tools
import MoulinMajority.Sealed.Identify.Proof.EndsSame
/-! # Each form of cheaters gives the other -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.One
open Classical Function Common Common.Threshold Common.Hop
variable {G : Setup} {V Q Q' α β σ κ Z : Type} {R : Q → Type} {R' : Q' → Type} {W : Z → Type} {D : Form G V}

/-- The programs agree on each path that the draws can take. -/
inductive Like : Prog Q R α → Prog Q R α → Prop
  | ret (a) : Like (.ret a) (.ret a)
  | draw {β : Type} (p : PMF β) {k k'} : (∀ b ∈ p.support, Like (k b) (k' b)) → Like (.draw p k) (.draw p k')
  | ask (x) {k k'} : (∀ r, Like (k r) (k' r)) → Like (.ask x k) (.ask x k')
theorem Like.then (p : Prog Q R α) {f g : α → Prog Q R β} (h : ∀ a, Like (f a) (g a)) : Like (p >>= f) (p >>= g) := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact .draw q fun b _ => ih b
  | ask x k ih => exact .ask x ih
theorem Like.refl (p : Prog Q R α) : Like p p := by
  induction p with
  | ret a => exact .ret a
  | draw q k ih => exact .draw q fun b _ => ih b
  | ask x k ih => exact .ask x ih
theorem Like.bind {p q : Prog Q R α} (f : α → Prog Q R β) (u : Like p q) : Like (p >>= f) (q >>= f) := by
  induction u with
  | ret a => exact .refl _
  | draw p _ ih => exact .draw p ih
  | ask x _ ih => exact .ask x ih
theorem Like.serve {p q : Prog Q R α} (u : Like p q) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) : ∀ s, Like (p.serve h s) (q.serve h s) := by
  induction u with
  | ret a => exact fun _ => .ret _
  | draw p _ ih => exact fun s => .draw p fun b m => ih b m s
  | ask x _ ih => exact fun s => Like.then (h x s) fun r => ih r.1 r.2
theorem Like.lazy {p q : Prog Z W α} (u : Like p q) (ν) : ∀ T, lazy ν p T = lazy ν q T := by
  induction u with
  | ret a => exact fun _ => rfl
  | draw p _ ih => exact fun T => bind_congr_support p fun b m => ih b m T
  | ask x _ ih =>
    intro T
    simp only [Common.lazy]
    split
    exacts [ih _ T, congrArg _ (funext fun v => ih v _)]
theorem Like.cast {p p' q q' : Prog Q R α} (h : Like p' q') (e : p = p') (e' : q = q') : Like p q := e ▸ e' ▸ h
variable {mv : (x : Threshold.Move (layered D)) → Prog Q' R' x.Reply} {salt : Shot G → Prog Q' R' Dig} {H : Start D → CoordCode D κ} {dec : Reader G} {n : ℕ}
theorem left_moves {t : Seat H} {u} (e : asks t.rest = some u) {K : α → Foe D} {L : α → Prog Q' R' κ} (h : ∀ y, Like (leftRun mv salt H t (K y)) (L y))
    (p : Moving D α) : Law.Calls (fun z => decide (u.1.Holds z)) p 0 →
    Like (leftRun mv salt H t ((p.via fun x => .ask (.inl x) .ret) >>= K)) (p.via mv >>= L) := by
  induction p with
  | ret y => exact fun _ => h y
  | draw q k ih => exact fun c => .draw q fun b m => ih b (c b m)
  | ask x k ih =>
    intro c
    have no : ¬ u.1.Holds x := fun v => by simpa [v] using c.1
    refine (Like.then (mv x) fun r => ih r (by simpa [no] using c.2 r)).cast ((left_ask ..).trans ((bm ..).trans ?_)) (ba ..)
    rw [e, forwards, if_pos ⟨u, rfl, no⟩]; rfl
theorem unweave (B : Cheaters D) (a) (q : CoordCode D κ) : ∀ (f : Place q → Seat H), (∀ w, (f w).rest = Place.rest q w) → ∀ N s, Owed 0 0 1 q N →
    Like (upTo mv q >>= fun w => leftRun mv salt H (f w) (B.inOne a N s (asks (Place.rest q w)))) (Prod.fst <$> q.serve (beside mv salt B) s) := by
  induction q with
  | ret y =>
    intro f hf N s _
    exact Like.cast (p' := .ret y) (.ret y) (Eq.trans (b := ending' mv salt a (f ()).rest) (by cases N <;> rfl) (congrArg (ending' mv salt a) (hf ()))) rfl
  | draw p k ih => exact fun f hf N s h => .draw p fun b m => (ih b (fun w => f (some ⟨b, w⟩)) (fun w => hf _) N s (h b m)).cast (bm ..) rfl
  | ask x k ih =>
    intro f hf N s h
    cases x with
    | inl x =>
      exact (Like.then (mv x) fun r => (ih r (fun w => f (some ⟨r, w⟩)) (fun w => hf _) N s ((h.2 r).up (Nat.sub_le ..))).cast (bm ..) rfl).cast (ba ..)
        ((congrArg (Prod.fst <$> ·) (bm (·, s) (mv x) fun r => (k r.1).serve (beside mv salt B) r.2)).trans (mb ..))
    | inr u =>
      obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have : 1 ≤ N := h.1; omega⟩
      have e : (f none).rest = .ask (.inr u) k := hf none
      obtain ⟨g, v, w⟩ := hosted_eq mv salt (f none) _ e
      refine (left_moves (mv := mv) (salt := salt) (t := f none) (u := u) (by rw [e]; rfl) (K := fun y => .ask (.inr y.1) (B.inOne a N y.2))
        (L := fun y => salting salt u y.1 >>= fun r => Prod.fst <$> (k r).serve (beside mv salt B) y.2) (fun y => ?_) _ (B.apart u s)).cast rfl ?_
      · refine (Like.then (salting salt u y.1) fun r => ih r (fun w => g (some ⟨r, w⟩)) (fun w => v _) N y.2 (h.2 r)).cast ?_ rfl
        refine (left_ask ..).trans ?_
        rw [w]
        exact (bm ..).trans ((ba ..).trans (congrArg _ (funext fun r => bm ..)))
      · exact (congrArg (Prod.fst <$> ·) (ba ..)).trans ((mb ..).trans (congrArg _ (funext fun y => (congrArg (Prod.fst <$> ·) (bm ..)).trans (mb ..))))
theorem like_chance {I : Type} (ν : (z : Z) → PMF (W z)) (f : Prog Z W (I × σ)) (h : (x : Q) → σ → Prog Z W (R x × σ))
    (l : α → σ → Prog Z W Bool) {A B : I → Prog Q R α} (u : ∀ i, Like (A i) (B i)) : (Game.on ν f h l).chance A = (Game.on ν f h l).chance B := by
  rw [chance_on, chance_on]
  exact congrArg (fun p : PMF Bool => (p true).toReal) ((Like.then f fun y => ((u y.1).serve h y.2).bind _).lazy ν _)
theorem pay_inOne (B : Cheaters D) (a) (w : Turn D → ℕ) {k b} (act : ∀ u s, Pay (fun x => w (.inl x)) (B.act u s) k fun _ => True) (ans : ∀ y, w (.inr y) ≤ b) :
    ∀ N s v, Pay w (B.inOne a N s v) (N * (k + b)) fun _ => True
  | 0, _, _ => trivial
  | _ + 1, _, none => trivial
  | N + 1, s, some u => (Pay.bind (m := b + N * (k + b)) ((act u s).via fun x => .ask (Sum.inl x) id le_rfl fun _ => trivial) fun y _ =>
      show Pay w (.ask (.inr y.1) (B.inOne a N y.2) : Foe D) (b + N * (k + b)) (fun _ => True) from ⟨(ans _).trans (Nat.le_add_right ..), fun r => (pay_inOne B a w act ans N y.2 r).up (by have := ans y.1; omega)⟩).up (by rw [Nat.succ_mul]; omega)
theorem covers : Covers := fun G V D dec n B a => by
  refine ⟨fun P => ?_, fun q m hq hm => ⟨fun z => ?_, .inl ⟨_, rfl, fun z => ?_⟩⟩⟩
  · rw [chanceAlone, chanceJoined, adv_eq', adv_eq', show B.joined dec n = _ from funext (joined_eq _), Shared.Gauss.Tidy.on_map']
    refine like_chance _ _ _ _ fun z => ?_
    rw [run_eq]
    exact unweave B a _ (fun w => ⟨z, w⟩) (fun _ => rfl) _ _ ((owed_code z).up (by unfold unit; omega))
  · exact (pay_inOne B a (fun x => (!Turn.isOracle x).toNat) (k := m) (b := 1)
      (fun x y => by simpa [Turn.isOracle] using Pay.ofCalls (k := 1) (hm x y) fun _ => by simp) (fun _ => le_rfl) ..).calls
  · exact (pay_inOne B a (fun x => (Turn.isOracle x).toNat) (k := q) (b := 0)
      (fun x y => by simpa [Turn.isOracle] using Pay.ofCalls (k := 1) (hq x y) fun _ => by simp) (fun _ => le_rfl) ..).calls
variable {j : Party G}
theorem _root_.MoulinMajority.Sealed.Identify.Spares.rest (a : Foe D) : ∀ w, Spares j a → Spares j (Place.rest a w) := by
  induction a with
  | ret y => exact fun _ => id
  | draw p k ih => rintro (_ | y) h; exacts [h, ih y.1 y.2 (h _)]
  | ask x k ih => rintro (_ | y) h; exacts [h, ih y.1 y.2 (h.2 _)]
theorem leaves_map {P : β → Prop} (f : α → β) (p : Prog Q R α) : Leaves (fun a => P (f a)) p → Leaves P (f <$> p) := by
  induction p with
  | ret y => exact id
  | draw p k ih => exact fun h b => ih b (h b)
  | ask x k ih => exact fun h r => ih r (h r)
theorem _root_.MoulinMajority.Sealed.Identify.Spares.seg (u : Sight G V) (a : Foe D) : Spares j a →
    Leaves (fun y => j ∉ y.1.mute) (seg u a) ∧ Law.Calls (fun z => decide (∃ y, z = .step j 0 (.inr y))) (seg u a) 0 := by
  induction a with
  | ret y => exact fun h => ⟨h, trivial⟩
  | draw p k ih => exact fun h => ⟨fun b => leaves_map _ _ (ih b (h b)).1, fun b _ => Law.calls_map.2 (ih b (h b)).2⟩
  | ask x k ih =>
    intro h
    cases x with
    | inr y => exact ⟨h.1.1 y rfl, trivial⟩
    | inl x =>
      rw [One.seg, forwards]; split_ifs
      · have no : ¬ ∃ y, x = .step j 0 (.inr y) := fun ⟨y, e⟩ => h.1.2 y (by rw [e])
        exact ⟨fun r => leaves_map _ _ (ih r (h.2 r)).1, by simp [no], fun r => Law.calls_map.2 (by simpa using (ih r (h.2 r)).2)⟩
      · exact ⟨leaves_map _ _ (ih _ (h.2 _)).1, Law.calls_map.2 (ih _ (h.2 _)).2⟩
theorem spare_cheaters {A : Rogue D} (h : ∀ z, Spares j (A z)) : (cheaters A).Spare j := fun u s => by
  refine (Spares.seg u _ ?_).imp (leaves_map _ _) Law.calls_map.2
  rcases s with ⟨z, _ | y⟩
  · exact h _
  · have := Spares.rest _ y.2 (h _)
    show Spares j (later' u _)
    generalize Place.rest _ y.2 = b at this
    rcases b with _ | _ | ⟨_ | _, _⟩
    exacts [this, this, this, this.2 _]
theorem calls_joined {A : Rogue D} {q} (h : ∀ z, Law.Calls Turn.isOracle (A z) q) (z) :
    Law.Calls Threshold.Move.isOracle ((cheaters A).joined dec n z) (q + coordCalls G n) := by
  rw [joined_eq]; exact Law.calls_map.2 (calls_passed direct_joined small_code h z)
theorem joins : Joins := fun _ _ _ _ _ A _ _ cap =>
  ⟨cheaters A, adv_alone A, cap.traced, cap.joined, cap.opened, fun _ => spare_cheaters, fun _ => calls_joined⟩
theorem namesClassical (h : TrueFindingsClassical) : TrueFindingsClassicalAlone := fun G V D dec n A n₀ M₀ S₀ m q ok room rd rp s c => by
  have cap : Capped A m (.counted q) := ⟨s, .inl ⟨q, rfl, c⟩⟩
  rw [odds_alone]; exact h G V D dec (cheaters A) n n₀ M₀ S₀ _ _ ok room rd rp (calls_joined c) cap.joined.2 (cap.traced (dec := dec)).short
theorem lastsClassical (h : FailedSetsClassical) : FailedSetsClassicalAlone := fun G V D dec n A n₀ M₀ S₀ m q ok room rd rp s c => by
  have cap : Capped A m (.counted q) := ⟨s, .inl ⟨q, rfl, c⟩⟩
  rw [odds_alone]; exact h G V D dec (cheaters A) n n₀ M₀ S₀ _ _ ok room rd rp (calls_joined c) cap.joined.2 (cap.traced (dec := dec)).short
theorem soundClassical (h : SoundClassical) : SoundClassicalAlone := fun G V D dec n A m q ok rd s c => by
  obtain ⟨B, e, b, j, -, -, k⟩ := joins G V D dec n A m (.counted q) ⟨s, .inl ⟨q, rfl, c⟩⟩
  rw [e]; exact h G V D dec B n _ _ ok rd (k q c) j.2 b.short
theorem sameAlone : SameAlone := fun G V D dec n z => by
  have e : (do let a ← askCorrupt {}; pure (a.key, ← lifetime dec z.1.1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {}) : Coordinator D _) =
      Prod.map id Prod.fst <$> (do let a ← askCorrupt {}; pure (a.key, ← lifetimeKept dec z.1.1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {})) :=
    Sure.bind_eq fun a => by rw [Sure.lifetime_eq, bind_map_left]; exact Sure.bind_eq fun y => (map_pure ..).symm
  rw [keptCode, coordCode]
  dsimp only
  rw [e, StateT.run_map]
  simp only [Functor.map_map]
  rfl
theorem pay_unmap {w : Q → ℕ} (f : α → β) (p : Prog Q R α) : ∀ {N}, Pay w (f <$> p) N (fun _ => True) → Pay w p N fun _ => True := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw q k ih => exact fun h b m => ih b (h b m)
  | ask x k ih => exact fun h => ⟨h.1, fun r => ih r (h.2 r)⟩
theorem owed_kept {o s a N} (z : Start D) (h : Owed o s a (coordCode dec n z) N) : Owed o s a (keptCode dec n z) N := by
  have e : (do let a ← askCorrupt {}; pure (a.key, ← lifetime dec z.1.1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {}) : Coordinator D _) =
      Prod.map id Prod.fst <$> (do let a ← askCorrupt {}; pure (a.key, ← lifetimeKept dec z.1.1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {})) :=
    Sure.bind_eq fun a => by rw [Sure.lifetime_eq, bind_map_left]; exact Sure.bind_eq fun y => (map_pure ..).symm
  have := pay_unmap _ _ h
  rw [e, StateT.run_map] at this
  exact .map _ (pay_unmap _ _ this)
theorem kept_eq (B : Cheaters D) (z) : B.kept dec n z = Prod.fst <$> (keptCode dec n z).serve (beside call (fun _ => sample (unif Dig)) B) (B.first z) := by
  rw [keptCode, Common.serve_map, Functor.map_map, Cheaters.kept]
  congr 2
  funext x s
  cases x with
  | inl x => rfl
  | inr u => refine congrArg₂ (· >>= ·) (via_self _).symm (funext fun y => ?_); unfold salting; cases u.2.salt <;> rfl
theorem endsAlone (h : EndsTrue) : EndsTrueAlone := fun G V D dec n A m v ok rd cap => by
  obtain ⟨u, w⟩ := passed (H := keptCode dec n) (n := n) direct_joined
    ⟨fun z => owed_kept z (small_code.1 z), fun z => owed_kept z (small_code.2 z)⟩ cap.1 cap.gains.2
  have e : (cheaters A).kept dec n = _ := funext (kept_eq _)
  have := h G V D dec (cheaters A) n _ _ ok rd (cap.gains.1.under _) (e ▸ u) (e ▸ w)
  rw [adv_eq', e] at this
  rw [adv_eq']
  refine (pads_chance _ _ _ _ (run_pads (H := keptCode dec n) A call fun _ => sample (unif Dig))).trans_le (this.trans_eq ?_)
  simp only [Gains.under, id, one_mul]
theorem probe_ok {I : Type} (o : Q → Bool) (x : Fin 2 → Q) (g : (i : Fin 2) → R (x i) → ZMod 2) (a : α) (ψ) (ox : ∀ i, o (x i)) (one : Quantum.mass ψ = 1) :
    let B : Quantum.Attacker I Q R α := ⟨twoPoints, ψ, fun _ => .layer Finset.univ (fun i => .ask (x i) fun r => .ret (g i r)) (.ret a)⟩
    Common.Sends o B.shadow 0 ∧ B.Caps o 1 1 1 0 :=
  ⟨fun _ => ⟨by simp; exact ox _, fun _ => ⟨by simp; exact ox _, fun _ => trivial⟩⟩,
    one, fun _ => ⟨fun i => ⟨ox i, one_pos, fun _ => trivial⟩, (show Finset.card (Finset.univ : Finset (Fin 1)) ≤ 1 by simp), le_rfl, trivial⟩⟩
theorem probeCapped : ProbeCapped := fun _ _ D x g a ψ one =>
  have k := probe_ok (R := Turn.Reply (D := D)) Turn.isOracle (fun i => .inl (.oracle (x i))) g a ψ (fun _ => rfl) one
  ⟨k.1, .inr ⟨1, 1, 0, rfl, _, k.2, rfl⟩⟩
theorem lateAlone (h : LateWithCause) : LateWithCauseAlone := fun G V D dec n A m v ok rd cap => by
  have := h G V D dec (cheaters A) n _ _ ok rd (cap.gains.1.under _) cap.joined.1 cap.joined.2
  intro c
  rw [chanceAlone, adv_alone A fun y g => ∃ j ∉ G.corrupt, (∀ z, Spares j (A z)) ∧ Late y j ∧ ¬ Excused j (g.state j).1.1 g.log]
  refine le_trans (Prog.Le.pr _ (Prog.Le.bind fun y => .ret ?_)) (this.trans_eq (by simp only [c, Gains.under, id, one_mul]))
  exact fun ⟨j, a, b, e⟩ => ⟨j, a, spare_cheaters b, e⟩
theorem timelyAlone (h : TimelySetsBounded) : TimelySetsBoundedAlone := fun G V D dec n A n₀ M₀ S₀ m v ok room rd rp cap N sp => by
  have := h G V D dec (cheaters A) N n n₀ M₀ S₀ _ _ ok room rd rp (fun j a => spare_cheaters (sp j a)) (cap.gains.1.under _) cap.joined.1 cap.joined.2
  rw [chanceAlone, adv_alone A (Overrun N)]
  simpa only [rootTerm, addedTerm, Gains.under, id, one_mul] using this
end MoulinMajority.Sealed.Identify.One
