import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.Eval
import Common.Hops.Proof.Logged
import Common.Hops.Proof.ToolsHold
/-! # Honest calls of hashes and nonces do not collide -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac Still)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}

def watched : Cell G ⊕ Ora → Bool | .inl (.base (.hash _)) | .inl (.nonce ..) => true | _ => false
def valueAt : (z : Cell G ⊕ Ora) → Below G z → Dig | .inl (.base (.hash _)), y => y | .inl (.nonce ..), y => y | _, _ => 0
def spot : Hashed G ⊕ Party G × Source → Cell G ⊕ Ora | .inl x => .inl (.base (.hash x.raw)) | .inr x => .inl (.nonce x.1 x.2)
theorem spot_inj {a b : Hashed G ⊕ Party G × Source} (e : spot a = spot b) : a.map Hashed.raw id = b.map Hashed.raw id := by
  rcases a with x | ⟨_, _⟩ <;> rcases b with y | ⟨_, _⟩
  · exact congrArg Sum.inl (Point.hash.inj (Cell.base.inj (Sum.inl.inj e)))
  all_goals cases e
  rfl
def Noted (s : Mid G) (L : Seen (Below G)) : Prop := ∀ a ∈ s.seen, ∃ b ∈ L, b.1 = spot a.1 ∧ valueAt b.1 b.2 = a.2
/-- Code that keeps the log of the service, and makes at most n watched calls. -/
structure Keeps (s : Mid G) (p : Low G (α × Mid G)) (n : ℕ) : Prop where
  (seen : Leaves (fun r => r.2.seen = s.seen) p) (few : Law.Calls watched p n)
theorem grows (p : Low G α) (L : Seen (Below G)) : Leaves (fun r => L ⊆ r.2) (p.serve (logger watched) L) :=
  leaves_serve (logger watched) (Inv := (L ⊆ ·)) (fun z _ u _ => by dsimp only; split; exacts [List.subset_cons_of_subset _ u, u]) p L (List.Subset.refl _)
theorem leaves_under {P : α → Prop} {p : Low G α} (h : Leaves P p) (L : Seen (Below G)) : Leaves (fun r => P r.1) (p.serve (logger watched) L) := by
  induction p generalizing L with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b) L
  | ask z k ih => exact fun v => ih v (h v) _
theorem leaves_and {P P' : α → Prop} {p : Low G α} (h : Leaves P p) (h' : Leaves P' p) : Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b => ih b (h b) (h' b)
  | ask z k ih => exact fun v => ih v (h v) (h' v)
theorem Keeps.noted {s : Mid G} {p : Low G (α × Mid G)} {n L} (h : Keeps s p n) (u : Noted s L) :
    Leaves (fun r => Noted r.1.2 r.2) (p.serve (logger watched) L) :=
  leaves_imp (leaves_and (leaves_under h.seen L) (grows p L)) fun _ e a m => let ⟨b, mb, v⟩ := u a (e.1 ▸ m); ⟨b, e.2 mb, v⟩
structure Dark (p : Low G α) : Prop where out : Law.Calls watched p 0
theorem Dark.ret (a : α) : Dark (pure a : Low G α) := ⟨trivial⟩
theorem Dark.bind {p : Low G α} {f : α → Low G β} (h : Dark p) (h' : ∀ a, Dark (f a)) : Dark (p >>= f) := ⟨calls_add (m := 0) h.1 fun a => (h' a).1⟩
theorem Dark.map {p : Low G α} (f : α → β) (h : Dark p) : Dark (f <$> p) := h.bind fun _ => .ret _
theorem dark_look {c : Cell G} (h : watched (.inl c) = false) : Dark (look c) := ⟨by simp [h], fun _ => trivial⟩
theorem Dark.mapM {f : α → Low G β} (h : ∀ a, Dark (f a)) (l : List α) : Dark (l.mapM f) := by
  induction l with
  | nil => exact .ret _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => .ret _
variable (s : Mid G)
theorem dark_mark (l a b v) : Dark (s.mark l a b v) := dark_look rfl
theorem dark_echo (a b v e) : Dark (s.echo a b v e) := dark_look rfl
theorem dark_fell (k : Vault G) (j) : Dark (k.fell look j) :=
  Dark.bind (.mapM (fun _ => (dark_look rfl).bind fun _ => (dark_look rfl).bind fun _ => .ret _) _) fun _ => .ret _
theorem Keeps.map {p : Low G α} {n} (h : Law.Calls watched p n) {f : α → β × Mid G} (e : ∀ a, (f a).2.seen = s.seen) : Keeps s (f <$> p) n :=
  ⟨Rule.leaves_bind (Rule.leaves_true p) fun a _ => e a, Law.calls_map.2 h⟩
def costly : Svc G → Bool | .want _ (.ora _) => false | .want .. => true | _ => false
theorem one_look (c : Cell G) : Law.Calls watched (look c) 1 := ⟨Bool.toNat_le _, fun _ => trivial⟩
section
variable [Bad]
/-- A call of the oracle reads one point. -/
theorem ask_one (x : Point G) : ∃ (c : Cell G) (f : c.Ans → x.Ans), s.ask false x = .ask (.inl c) fun y => .ret (f y) := by
  refine s.vault.ask_ind (m := Low G) (fun γ p => ∃ (c : Cell G) (f : c.Ans → γ), p = .ask (.inl c) fun y => .ret (f y)) (fun c => ⟨c, id, rfl⟩) x ?_
  refine ⟨.base x, id, ?_⟩
  split
  · split
    exacts [if_neg (by simp), rfl]
  · split
    exacts [if_neg (by simp), rfl]
  · rfl
theorem keeps_close (i l v S last m) : Keeps s (s.close false i l v S last m) 0 := by
  constructor
  · unfold Mid.close
    refine Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ => ?_
    dsimp only
    split_ifs
    all_goals simp only [pure_bind]
    all_goals repeat' first | exact rfl | refine Rule.leaves_bind (Rule.leaves_true _) fun _ _ => ?_
  · refine Dark.out ?_
    unfold Mid.close
    refine (Dark.mapM (fun _ => dark_mark ..) _).bind fun _ => (Dark.mapM (fun _ => dark_mark ..) _).bind fun due => ?_
    have pd (s : Mid G) : Dark ((s.held.lookup (l, v, i)).elim (look (.base (.cover l (total due) v i))) (pure ·.2)) := by
      cases s.held.lookup (l, v, i); exacts [dark_look rfl, .ret _]
    dsimp only
    split_ifs
    all_goals repeat' first
      | exact .ret _ | exact .mapM (fun y => by split <;> exact dark_look rfl) _ | exact pd _ | exact (dark_look rfl).map _ | refine Dark.bind ?_ fun _ => ?_
/-- Each call but those of hashes and nonces keeps the log. -/
theorem want_keeps (i) (x : Want G) : (∃ y, x = .hash y) ∨ (∃ u, x = .nonce u) ∨ Keeps s (s.want false false i x) (costly (.want i x)).toNat := by
  have dark {γ} {p : Low G γ} (h : Dark p) : Law.Calls watched p 1 := Law.calls_mono h.1 zero_le_one
  cases x with
  | hash y => exact .inl ⟨_, rfl⟩
  | nonce u => exact .inr (.inl ⟨_, rfl⟩)
  | ora z => exact .inr (.inr ⟨fun _ => rfl, le_rfl, fun _ => trivial⟩)
  | pub x =>
    obtain ⟨c, f, e⟩ := ask_one s x
    exact .inr (.inr (Keeps.map s (by rw [e]; exact ⟨Bool.toNat_le _, fun _ => trivial⟩) fun _ => rfl))
  | seeds | runKey => exact .inr (.inr (Keeps.map s (one_look _) fun _ => rfl))
  | tag => exact .inr (.inr (Keeps.map s (dark (dark_echo ..)) fun _ => rfl))
  | check =>
    refine .inr (.inr ?_); simp only [Mid.want]; split
    exacts [Keeps.map s (dark (dark_echo ..)) fun _ => rfl, ⟨rfl, trivial⟩]
  | close =>
    refine .inr (.inr ?_); simp only [Mid.want]; split
    exacts [⟨rfl, trivial⟩, ⟨(keeps_close ..).1, Law.calls_mono (keeps_close ..).2 zero_le_one⟩]
  | due =>
    refine .inr (.inr ?_); simp only [Mid.want]; split
    exacts [⟨rfl, trivial⟩, Keeps.map s (dark (.mapM (fun _ => dark_mark ..) _)) fun _ => rfl]
  | expects =>
    refine .inr (.inr ?_); simp only [Mid.want]; split
    exacts [⟨rfl, trivial⟩, Keeps.map s (dark (dark_mark ..)) fun _ => rfl]
end
/-- The log under the service covers the log of the service, and an honest call reads at most one watched point. -/
theorem mid_noted (x : Svc G) (h : ¬ x.marked) : (∀ L, Noted s L → Leaves (fun r => Noted r.1.2 r.2) ((mid false false x s).serve (logger watched) L)) ∧
    Law.Calls watched (mid false false x s) (costly x).toNat := by
  have of {p : Low G (x.Ans × Mid G)} (k : Keeps s p (costly x).toNat) :
    (∀ L, Noted s L → Leaves (fun r => Noted r.1.2 r.2) (p.serve (logger watched) L)) ∧ Law.Calls watched p (costly x).toNat := ⟨fun _ => k.noted, k.few⟩
  cases x with
  | ora | ask => exact (h rfl).elim
  | side z => exact of ⟨fun _ => rfl, le_rfl, fun _ => trivial⟩
  | fall j =>
    refine of ?_; rw [mid]; split
    exacts [⟨rfl, trivial⟩, Keeps.map s (dark_fell ..).1 fun _ => rfl]
  | want i x =>
    rw [mid]; split
    · exact of ⟨rfl, trivial⟩
    obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ | k := @want_keeps G s (Bad.of s.vault.fallen.toFinset) i x
    rotate_left 2
    · exact of k
    all_goals exact ⟨fun L u w a m => (List.mem_cons.1 m).elim (fun e => ⟨_, .head _, by rw [e]; exact ⟨rfl, rfl⟩⟩) fun m =>
      let ⟨b, mb, v⟩ := u a m; ⟨b, .tail _ mb, v⟩, Law.calls_map.2 (one_look _)⟩
theorem side_calls {p : Low G α} {n : ℕ} (h : Law.Calls watched p n) : Law.Calls (onSide watched) (lower p) n :=
  Law.calls_mono (calls_via (k := 1) h fun _ => calls_call _ (Nat.one_mul _).ge) (Nat.one_mul _).le
theorem toLogged : ToLogged := fun G B v M mono hv tame => by
  let f : Low G (Unit × Mid G) := (fun K => ((), { vault := { keys := K } })) <$> sample (unif (Keys G))
  have split := tools.splits _ _ _ _ (tables G) B _ (fun b s => pure (b, decide s.Apart)) (·.1) (fun r => r.1 && r.2) (fun r => !r.2)
    fun r e => by rcases r with ⟨_ | _, _ | _⟩ <;> simp_all
  have e₀ : tables G = { tables G with last := fun b s => (·.1) <$> pure (b, decide (Mid.Apart s)) } := by
    simp only [staged, Game.on, Bool.false_eq_true, false_imp_iff, decide_true, Bool.and_true]; rfl
  have e₁ : logged G = { tables G with last := fun b s => (fun r => r.1 && r.2) <$> pure (b, decide (Mid.Apart s)) } := by
    simp only [staged, Game.on, true_imp_iff]; rfl
  rw [e₀, e₁]
  refine split.trans (add_le_add le_rfl ?_)
  refine (collide_le (belowLaw G) f (mid false false) B watched Svc.marked (fun _ s => pure (!decide s.Apart)) valueAt Noted
    (fun _ _ m => nomatch m) (fun x s L o u => ?_) (fun x s L o u => ?_) (fun b s L u e A => ?_) v 1 _ (1 / 2 ^ 512) (by positivity)
    (fun x s o => ?_) hv (fun z z' y w _ _ => ?_) (fun _ K _ => ?_)).trans (mono.collide ((6 * G.n + 2 ^ 10) * M) _ _ ?_ (by positivity))
  · cases x with
    | ora z => exact fun _ => u
    | ask x => exact Rule.leaves_bind (Rule.leaves_true _) fun _ _ => u
    | _ => cases o
  · exact (mid_noted s x o).1 L u
  · refine (show ¬ s.Apart from by simpa using e) fun a ma b mb ab => ?_
    obtain ⟨y, my, e₁, e₂⟩ := u a ma; obtain ⟨y', my', e₃, e₄⟩ := u b mb
    exact spot_inj (e₁.symm.trans ((A y my y' my' (e₂.trans (ab.trans e₄.symm))).trans e₃))
  · cases x with
    | ora z => exact ⟨.ask (.inr (.inr z)) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    | ask x =>
      obtain ⟨c, k, e⟩ := @ask_one G s (Bad.of s.vault.fallen.toFinset) x
      exact ⟨.ask (.inr (.inl c)) fun y => .ret (k y), congrArg (fun p => lower ((·, s) <$> p)) e, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    | _ => cases o
  · have mass (d : Dig) : (unif Dig).toOuterMeasure {y | y = d} ≤ .ofReal (1 / 2 ^ 512) := by
      rw [show {y | y = d} = {d} from rfl, PMF.toOuterMeasure_apply_singleton, unif, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
      refine le_of_eq (congrArg _ ?_)
      rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, Nat.cast_pow, ENNReal.ofReal_ofNat]; rfl
    rcases z with c | z
    swap; · cases w
    cases c with
    | nonce => exact mass _
    | base x =>
      cases x with
      | hash => exact mass _
      | _ => cases w
    | _ => cases w
  · have (p : Serving G Bool) : ∀ s n, Law.Calls costly p n → Layer.Mine (Game.on (belowLaw G) f (mid false false) fun _ s => pure (!decide s.Apart))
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
          exact Law.spends_of_calls (side_calls (mid_noted s x o).2) c.1 fun r m l => ih r.1 r.2 m (Law.calls_mono (c.2 r.1) l)
    exact this _ _ _ (by convert tame.wants using 2 with x; rcases x with _ | _ | _ | _ | ⟨_, x⟩ <;> rfl)
  · unfold inside; nlinarith [Nat.zero_le G.n, Nat.zero_le M, Nat.zero_le (G.n * M)]
end MoulinMajority.Adaptive.Sealed.OnBytes
