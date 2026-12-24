import MoulinMajority.Sealed.Adaptive.Moves.Proof.NodesKeep
/-! # Honest calls of hashes and nonces do not collide -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
namespace Log

def valueAt : (z : Spot G) → Below G z → Dig
  | .inl (.inl (.base (.hash _))), y => y | .inl (.inl (.nonce ..)), y => y | _, _ => 0
def spotOf : Raw ⊕ Party G × Source → Spot G | .inl x => .inl (.inl (.base (.hash x))) | .inr x => .inl (.inl (.nonce x.1 x.2))
def spot : Hashed G ⊕ (Party G × Source) ⊕ Handed G → Spot G
  | .inl x => .inl (.inl (.base (.hash x.raw))) | .inr (.inl x) => .inl (.inl (.nonce x.1 x.2)) | .inr (.inr c) => .inl (.inl (.base (.hash (.part c.bytes))))
theorem spot_inj {a b : Hashed G ⊕ (Party G × Source) ⊕ Handed G} (e : spot a = spot b) : rawOf a = rawOf b := by
  have (a : Hashed G ⊕ (Party G × Source) ⊕ Handed G) : spot a = spotOf (rawOf a) := by rcases a with _ | _ | _ <;> rfl
  rw [this, this] at e
  generalize rawOf a = x at e; generalize rawOf b = y at e
  rcases x with x | ⟨_, _⟩ <;> rcases y with y | ⟨_, _⟩ <;> cases e <;> rfl
def Noted (s : Mid G) (L : Hop.Seen (Below G)) : Prop := ∀ a ∈ s.seen, ∃ b ∈ L, b.1 = spot a.1 ∧ valueAt b.1 b.2 = a.2
theorem grows (p : Low G α) (L : Hop.Seen (Below G)) : Leaves (fun r => L ⊆ r.2) (p.serve (logger watched) L) :=
  leaves_serve (logger watched) (Inv := (L ⊆ ·)) (fun z _ u _ => by dsimp only; split; exacts [List.subset_cons_of_subset _ u, u]) p L (List.Subset.refl _)
theorem leaves_under {P : α → Prop} {p : Low G α} (h : Leaves P p) (L : Hop.Seen (Below G)) : Leaves (fun r => P r.1) (p.serve (logger watched) L) := by
  induction p generalizing L with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b) L
  | ask z k ih => exact fun v => ih v (h v) _
theorem leaves_and {P P' : α → Prop} {p : Low G α} (h : Leaves P p) (h' : Leaves P' p) : Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b => ih b (h b) (h' b)
  | ask z k ih => exact fun v => ih v (h v) (h' v)
theorem noted {s : Mid G} {p : Low G (α × Mid G)} {L} (h : Leaves (fun r => r.2.seen = s.seen) p) (u : Noted s L) :
    Leaves (fun r => Noted r.1.2 r.2) (p.serve (logger watched) L) :=
  leaves_imp (leaves_and (leaves_under h L) (grows p L)) fun _ e a m => let ⟨b, mb, v⟩ := u a (e.1 ▸ m); ⟨b, e.2 mb, v⟩
variable (W : Gear G)
/-- The log under the service covers the log of the service, and an honest call reads at most one watched point. -/
theorem mid_noted (s : Mid G) (x : Svc G) (h : ¬ x.marked) :
    (∀ L, Noted s L → Leaves (fun r => Noted r.1.2 r.2) ((mid W false false false x s).serve (logger watched) L)) ∧
    Law.Calls watched (mid W false false false x s) (costly x).toNat := by
  have of {p : Low G (x.Ans × Mid G)} (k : Keeps s p (costly x).toNat) :
    (∀ L, Noted s L → Leaves (fun r => Noted r.1.2 r.2) (p.serve (logger watched) L)) ∧ Law.Calls watched p (costly x).toNat := ⟨fun _ => noted k.seen, k.few⟩
  cases x with
  | ora | ask | more => exact (h rfl).elim
  | side z => exact of ⟨fun _ => rfl, le_rfl, fun _ => trivial⟩
  | pk j => exact of ⟨rfl, trivial⟩
  | fall j => exact of (keeps_fall ..)
  | wish i x =>
    rw [mid]; split
    · exact of ⟨rfl, trivial⟩
    obtain ⟨κ, y, rfl⟩ | ⟨κ, y, rfl⟩ | ⟨y, rfl⟩ | k := @wish_keeps G W s (Bad.of s.vault.fallen.toFinset) i x
    rotate_left 3
    · exact of k
    all_goals exact ⟨fun L u w a m => (List.mem_cons.1 m).elim (fun e => ⟨_, .head _, by rw [e]; exact ⟨rfl, rfl⟩⟩) fun m =>
      let ⟨b, mb, v⟩ := u a m; ⟨b, .tail _ mb, v⟩, le_rfl, fun _ => trivial⟩
theorem side_calls {p : Low G α} {n : ℕ} (h : Law.Calls watched p n) : Law.Calls (onSide watched) (lower p) n :=
  Law.calls_mono (calls_via (k := 1) h fun _ => calls_call _ (Nat.one_mul _).ge) (Nat.one_mul _).le
/-- The keys and the seeds of the start. -/
def drawn (G : Setup) : Low G (Unit × Mid G) := do
  let k ← sample (unif (Keys G)); let x ← sample (unif (Party G → Dig))
  pure ((), { vault := { keys := k }, ring := { seeds := x } })
theorem collide_chance (B : Caller (Svc.Ans (G := G))) (v : Gains) (M : ℕ) (mono : Mono v) (hv : v.Bounds Svc.marked B) (tame : Tame B M) :
    (Game.on (belowLaw G) (drawn G) (mid W false false false) fun _ s => pure (!decide (RawApart s.seen))).chance B ≤ v.collide 1 (inside G M) (1 / 2 ^ 512) := by
  refine (collide_le (belowLaw G) (drawn G) (mid W false false false) B watched Svc.marked (fun _ s => pure (!decide (RawApart s.seen))) valueAt Noted
    (fun _ _ _ m => nomatch m) (fun x s L o u => ?_) (fun x s L o u => (mid_noted W s x o).1 L u) (fun b s L u e A => ?_) v 1 _ (1 / 2 ^ 512) (by positivity)
    (fun x s o => ?_) hv (fun z z' y w _ _ => ?_) (fun _ K _ x _ => ?_)).trans (mono.collide ((6 * G.n + 2 ^ 10) * M) _ _ ?_ (by positivity))
  · cases x with
    | ora z => exact fun _ => u
    | ask x | more x => exact Rule.leaves_bind (Rule.leaves_true _) fun _ _ => u
    | _ => cases o
  · refine (show ¬ (RawApart s.seen) from by simpa using e) fun a ma b mb ab => ?_
    obtain ⟨y, my, e₁, e₂⟩ := u a ma; obtain ⟨y', my', e₃, e₄⟩ := u b mb
    exact spot_inj (e₁.symm.trans ((A y my y' my' (e₂.trans (ab.trans e₄.symm))).trans e₃))
  · cases x with
    | ora z => exact ⟨.ask (.inr (.inr z)) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    | ask x =>
      obtain ⟨a, e⟩ | ⟨c, k, e⟩ := @ask_once G W s false (Bad.of s.vault.fallen.toFinset) x
      · exact ⟨.ret a, congrArg (fun p => lower ((·, s) <$> p)) e, fun _ => trivial⟩
      · exact ⟨.ask (.inr (.inl c)) fun y => .ret (k y), congrArg (fun p => lower ((·, s) <$> p)) e, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    | more x =>
      obtain ⟨a, e⟩ | ⟨c, k, e⟩ := more_once s.toChest x
      · exact ⟨.ret a, congrArg (fun p => lower ((·, s) <$> p)) e, fun _ => trivial⟩
      · exact ⟨.ask (.inr (.inl c)) fun y => .ret (k y), congrArg (fun p => lower ((·, s) <$> p)) e, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    | _ => cases o
  · have mass (d : Dig) : (unif Dig).toOuterMeasure {y | y = d} ≤ .ofReal (1 / 2 ^ 512) := by
      rw [show {y | y = d} = {d} from rfl, PMF.toOuterMeasure_apply_singleton, unif, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
      refine le_of_eq (congrArg _ ?_)
      rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, Nat.cast_pow, ENNReal.ofReal_ofNat]; rfl
    rcases z with (c | c) | z
    · cases c with
      | nonce => exact mass _
      | base x =>
        cases x with
        | hash => exact mass _
        | _ => cases w
      | _ => cases w
    · cases w
    · cases w
  · have (p : Served G Bool) : ∀ s n, Law.Calls costly p n → Layer.Mine (Game.on (belowLaw G) (drawn G) (mid W false false false) fun _ s => pure (!decide (RawApart s.seen)))
        Svc.marked (onSide watched) p s n := by
      induction p with
      | ret a => exact fun _ _ _ => trivial
      | draw q k ih => exact fun s n c b m => ih b s n (c b m)
      | ask x k ih =>
        intro s n c
        unfold Layer.Mine
        split
        · rename_i o
          exact fun r => ih r s n (by have := c.2 r; rwa [show costly x = false by cases x <;> first | rfl | cases o] at this)
        · rename_i o
          exact Law.spends_of_calls (side_calls (mid_noted W s x o).2) c.1 fun r m l => ih r.1 r.2 m (Law.calls_mono (c.2 r.1) l)
    exact this _ _ _ tame.wishes
  · unfold inside; nlinarith [Nat.zero_le G.n, Nat.zero_le M, Nat.zero_le (G.n * M)]
end Log
open Log in
theorem toLogged : ToLogged := fun G W B v M mono hv tame => by
  have split := tools.splits _ _ _ _ (tables W) B _ (fun b s => pure (b && decide (Mid.Sound s), decide (RawApart s.seen))) (·.1) (fun r => r.1 && r.2) (fun r => !r.2)
    fun r e => by rcases r with ⟨_ | _, _ | _⟩ <;> simp_all
  have e₀ : tables W = { tables W with last := fun b s => (·.1) <$> pure (b && decide (Mid.Sound s), decide (RawApart s.seen)) } := by
    simp only [staged, Game.on, Bool.false_eq_true, false_imp_iff, and_true, if_false]; rfl
  have e₁ : logged W = { tables W with last := fun b s => (fun r => r.1 && r.2) <$> pure (b && decide (Mid.Sound s), decide (RawApart s.seen)) } := by
    have (b : Bool) (s : Mid G) : (b && decide s.Apart) = ((b && decide s.Sound) && decide (RawApart s.seen)) := by
      rw [Bool.and_assoc, ← Bool.decide_and]; exact congrArg _ (decide_eq_decide.2 and_comm)
    simp only [staged, Game.on, Bool.false_eq_true, false_imp_iff, and_true, if_true, this]; rfl
  rw [e₀, e₁]
  exact split.trans (add_le_add le_rfl (collide_chance W B v M mono hv tame))
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves
