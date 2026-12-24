import MoulinMajority.Sealed.Keys.Proof.NodesEarly
/-! # Honest calls of hashes and nonces do not collide -/
noncomputable section
namespace MoulinMajority.Sealed.Keys
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
namespace Log

def valueAt : (z : Spot G) → Below G z → Dig
  | .inl (.inl (.base (.hash _))), y => y | .inl (.inl (.nonce ..)), y => y | .inl (.inr (.base (.cts _))), y => y | _, _ => 0
def spot : Hashed G ⊕ (Party G × Source) ⊕ (Party G → Ct) → Spot G
  | .inl x => .inl (.inl (.base (.hash x))) | .inr (.inl x) => .inl (.inl (.nonce x.1 x.2)) | .inr (.inr c) => .inl (.inr (.base (.cts c)))
theorem spot_inj : Injective (spot (G := G)) := by
  rintro (x | ⟨_, _⟩ | x) (y | ⟨_, _⟩ | y) e <;> cases e <;> rfl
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
theorem mid_few (s : Mid G) (x : Svc G) (h : ¬ x.marked) : Law.Calls watched (mid false false false x s) (costly x).toNat := by
  obtain ⟨i, κ, y, rfl⟩ | ⟨i, κ, u, rfl⟩ | ⟨i, c, rfl⟩ | ⟨i, u, t, j, rfl⟩ | k := mid_keeps s x
  · exact Law.calls_map.2 (one_look _)
  · exact Law.calls_map.2 (one_look _)
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  · simpa [h] using k.few
theorem side_calls {p : Low G α} {n : ℕ} (h : Law.Calls watched p n) : Law.Calls (onSide watched) (lower p) n :=
  Law.calls_mono (calls_via (k := 1) h fun _ => calls_call _ (Nat.one_mul _).ge) (Nat.one_mul _).le
theorem collide_chance (B : Caller (Svc.Ans (G := G))) (v : Gains) (M : ℕ) (mono : Mono v) (hv : v.Bounds Svc.marked B) (tame : Tame B M) :
    (Game.on (belowLaw G) ((fun K => ((), { keys := K })) <$> sample (unif (Keys G))) (mid false false false)
      fun _ s => pure (!decide s.seen.Apart)).chance B ≤ v.collide 1 (own G M) (1 / 2 ^ 512) := by
  let f : Low G (Unit × Mid G) := (fun K => ((), { keys := K })) <$> sample (unif (Keys G))
  refine (collide_le (belowLaw G) f (mid false false false) B watched Svc.marked (fun _ s => pure (!decide s.seen.Apart)) valueAt Noted
    (fun _ _ m => nomatch m) (fun x s L o u => ?_) (fun x s L o u => ?_) (fun b s L u e A => ?_) v 1 _ (1 / 2 ^ 512) (by positivity)
    (fun x s o => ?_) hv (fun z z' y w _ _ => ?_) (fun _ K _ => ?_)).trans (mono.collide ((6 * G.n + 2 ^ 10) * M) _ _ ?_ (by positivity))
  · cases x with
    | ora z => exact fun _ => u
    | ask x | more x => exact Rule.leaves_bind (Rule.leaves_true _) fun _ _ => u
    | _ => cases o
  · obtain ⟨i, κ, y, rfl⟩ | ⟨i, κ, y, rfl⟩ | ⟨i, y, rfl⟩ | ⟨i, y, t, j, rfl⟩ | k := mid_keeps s x
    · exact fun w a m => (List.mem_cons.1 m).elim (fun e => ⟨_, .head _, by rw [e]; exact ⟨rfl, rfl⟩⟩) fun m =>
        let ⟨b, mb, v⟩ := u a m; ⟨b, .tail _ mb, v⟩
    · exact fun w a m => (List.mem_cons.1 m).elim (fun e => ⟨_, .head _, by rw [e]; exact ⟨rfl, rfl⟩⟩) fun m =>
        let ⟨b, mb, v⟩ := u a m; ⟨b, .tail _ mb, v⟩
    · exact fun w a m => (List.mem_cons.1 m).elim (fun e => ⟨_, .head _, by rw [e]; exact ⟨rfl, rfl⟩⟩) fun m =>
        let ⟨b, mb, v⟩ := u a m; ⟨b, .tail _ mb, v⟩
    · exact fun w => u
    · exact noted (leaves_imp k.same fun _ e => e.1) u
  · refine (show ¬ s.seen.Apart from by simpa using e) fun a ma b mb ab => ?_
    obtain ⟨y, my, e₁, e₂⟩ := u a ma; obtain ⟨y', my', e₃, e₄⟩ := u b mb
    exact spot_inj (e₁.symm.trans ((A y my y' my' (e₂.trans (ab.trans e₄.symm))).trans e₃))
  · cases x with
    | ora z => exact ⟨.ask (.inr (.inr z)) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    | ask x => exact ⟨.ask (.inr (.inl (.inl (.base x)))) .ret, congrArg (fun p => lower ((·, s) <$> p)) (ask_plain s x), fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    | more x =>
      obtain ⟨c, e, -, u⟩ := more_one s x
      exact ⟨.ask (.inr (.inl (.inr c))) fun y => .ret (cast e y), congrArg (fun p => lower ((·, s) <$> p)) u, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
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
    · cases c with
      | base x =>
        cases x with
        | cts => exact mass _
        | _ => cases w
      | _ => cases w
    · cases w
  · have (p : Served G Bool) : ∀ s n, Law.Calls costly p n → Layer.Mine (Game.on (belowLaw G) f (mid false false false) fun _ s => pure (!decide s.seen.Apart))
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
          exact Law.spends_of_calls (side_calls (mid_few s x o)) c.1 fun r m l => ih r.1 r.2 m (Law.calls_mono (c.2 r.1) l)
    exact this _ _ _ tame.wishes
  · unfold own; nlinarith [Nat.zero_le G.n, Nat.zero_le M, Nat.zero_le (G.n * M)]
end Log
open Log in
theorem toLogged : ToLogged := fun G B v M mono hv tame => by
  have split := tools.splits _ _ _ _ (tables G) B _ (fun b s => pure (b, decide s.seen.Apart, s.early)) (·.1) (fun r => r.1 && (r.2.1 && !r.2.2)) (fun r => !r.2.1 || r.2.2)
    fun r e => by rcases r with ⟨_ | _, _ | _, _ | _⟩ <;> simp_all
  have split' := tools.splits _ _ _ _ (tables G) B _ (fun b s => pure (b, decide s.seen.Apart, s.early)) (fun r => !r.2.1 || r.2.2) (fun r => !r.2.1) (fun r => r.2.2)
    fun r e => by rcases r with ⟨_ | _, _ | _, _ | _⟩ <;> simp_all
  have e₀ : tables G = { tables G with last := fun b s => (·.1) <$> pure (b, decide (Seen.Apart s.seen), s.early) } := by
    simp only [staged, Game.on, Bool.false_eq_true, false_imp_iff, decide_true, Bool.and_true]; rfl
  have e₁ : logged G = { tables G with last := fun b s => (fun r => r.1 && (r.2.1 && !r.2.2)) <$> pure (b, decide (Seen.Apart s.seen), s.early) } := by
    have (s : Mid G) : decide s.Apart = (decide s.seen.Apart && !s.early) := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.and_eq_true, decide_eq_true_iff, Bool.not_eq_true']; rfl
    simp only [staged, Game.on, true_imp_iff, this]; rfl
  rw [e₀, e₁, add_assoc]
  exact split.trans (add_le_add le_rfl (split'.trans (add_le_add (collide_chance B v M mono hv tame) (early_chance B M tame))))
end MoulinMajority.Sealed.Keys
