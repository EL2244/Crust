import Graupel.Proof.Tamper.Avoids
import Graupel.Proof.Tamper.Middle
import Graupel.Proof.TwoUpHeldTop
import Graupel.Proof.UpJoinSend
open Common.Hop Graupel.Proof
/-! # Graupel after a tampered key generation: from stored shares to offsets

The caller sends no step of resharing and no list. A stored share is then the value on a sharing of 0 plus a public
multiple of the key. A value that is added to the share is added to the offset, and a named offset replaces it. -/
noncomputable section
namespace Graupel.Tamper
open Classical Function Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two Graupel.Proof.Two.Up Graupel.Proof.Two.Up.Held
open Graupel.Proof.Up.Held (Ends added)
open Graupel.Proof.Sign (Top)
open scoped ENNReal

section
variable {Q α D σ τ : Type} {R : Q → Type} {m : Q → Bool}
theorem calls_erase {p : Prog (Q ⊕ D) (Named R D) α} (h : Law.Calls (onBelow m) p 0) : Law.Calls m (erase p) 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask y k ih =>
    rcases y with x | d
    exacts [⟨h.1, fun r => (Nat.zero_sub _).symm ▸ ih r (by simpa using h.2 r)⟩, ih () (h.2 ())]
theorem val_le_free {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin fin'} (Rel : σ → τ → Prop)
    (last : ∀ a s t, Rel s t → fin a s ≤ fin' a t) (step : ∀ x s t F F', ¬ m x → Rel s t →
      (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) → avg (h x s) F ≤ avg (h' x t) F') (p : Prog Q R α) (u : Law.Calls m p 0) :
    ∀ s t, Rel s t → val h fin p s ≤ val h' fin' p t := by
  induction p with
  | ret a => intro s t e; rw [val_ret, val_ret]; exact last a s t e
  | draw q k ih => intro s t e; rw [val_draw, val_draw]; exact avg_le_avg fun b hb => ih b (u b hb) s t e
  | ask x k ih =>
    intro s t e; rw [val_ask, val_ask]
    exact step x s t _ _ (fun c => by simpa [c] using u.1) e fun r s' t' e' => ih r (by simpa using u.2 r) s' t' e'
end
variable {α D : Type} {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Rosters S) (C : Sign.Caps) (H : ℕ) (v : Ends E α)
  (G : (z : Top ⊕ Offsets.Cell 128) → Both S z)
abbrev stock := (handedWith R C H (fun (a : α) _ _ => a) v).fix G
abbrev relay := relayedAt R C H (fun z => G (.inl z)) (fun c => G (.inr c)) (fun (a : α) _ _ => a) v
theorem fixed_up {β : Type} (p : Prog Top (Top.Ans E) β) :
    fixed G (p.via fun z => call (Sum.inl z)) = fixed (fun z => G (.inl z)) p := Sign.Labels.fixed_via (fun _ => rfl) p
theorem stock_sum (x r name κ s d F) : avg ((stock R C H v G).host (.sum x r name) (κ, s, d)) F = avg (fixed G (guarded R d r name (s, d) x
    ((fun y => (y.1, y.2, d)) <$> (s.sum R C (added κ.table s.e) (direct R (added κ.table s.e)) x r (stored d r name)).via
      fun z => call (Sum.inl z)))) fun y => F (y.1, κ, y.2) := by
  rw [← sum_via]
  exact (congrArg (avg · _) ((host_on ..).trans (fixed_map ..))).trans (Hyb.avg_map ..)
theorem stock_fin (a κ s d) : (stock R C H v G).fin a (κ, s, d) = ((fixed (fun z => G (.inl z)) (v a κ.table.pk s.t.mus)).map
    (· && decide (R.Short κ (added κ.table s.e) ∧ s.lists ≤ H))) true :=
  (fin_on ..).trans (congrArg (· true) ((fixed_map ..).trans (congrArg _ (fixed_up G _))))
theorem relay_fin (a b κ s) : (relay R C H v G).fin a (b, κ, s) = ((fixed (fun z => G (.inl z)) (v a κ.table.pk s.t.mus)).map
    (· && decide (R.Short κ (added κ.table s.e)))) true := (val_pure ..).trans ((fin_on ..).trans (congrArg (· true) (fixed_map ..)))
theorem stock_add (e κ s d F) : avg ((stock R C H v G).host (.add e) (κ, s, d)) F = F ((s.add R e).1, κ, (s.add R e).2, d) :=
  (congrArg (avg · F) (host_on ..)).trans (avg_pure ..)
theorem relay_add (e b κ s F) : avg ((relay R C H v G).host (.add e) (b, κ, s)) F =
    F ((s.add R e).1, if (s.add R e).1 then { b with T := added b.T e } else b, κ, (s.add R e).2) :=
  (avg_under ..).trans ((val_map ..).trans ((val_held R C H _ κ _ v (.add e) _ s).trans (avg_pure ..)))
theorem stock_ora (z r name κ d F) : avg ((stock R C H v G).host (.sum (.ora z) r name) (κ, Held.State.start, d)) F =
    F (G (.inl z), κ, Held.State.start, d) := by
  refine (stock_sum ..).trans ((congrArg (avg · _) (fixed_map ..)).trans ((Hyb.avg_map ..).trans ?_))
  exact (congrArg (avg · _) (fixed_up G _)).trans ((fixed_still ..).trans ((val_map ..).trans ((val_ora reads_still ..).trans rfl)))
theorem relay_ora (z r name b κ F) : avg ((relay R C H v G).host (.sum (.ora z) r name) (b, κ, Held.State.start)) F =
    F (G (.inl z), b, κ, Held.State.start) :=
  (avg_under ..).trans ((val_map ..).trans ((val_held R C H _ κ _ v (.sum (.ora z) ..) _ .start).trans ((fixed_still ..).trans
    ((val_map ..).trans ((val_ora reads_still ..).trans rfl)))))
/-- Each record is the record on the sharing of 0 plus a multiple of the key. -/
def Lifted (X : S.Share) (d d₀ : Disks S) : Prop := d.disk = fun r n i => (d₀.disk r n i).map (· + R.targets.ell r i • X)
theorem relayed_step (κ : Up.Keys E) {d d₀} (lift : Lifted R (S.whole κ) d d₀) (y x r name s s') (l : Like R (S.whole κ) s s') (F F')
    (same : ∀ z, F (z, κ, s, d) ≤ F' (z, ⟨added κ.table s.e, d₀, y⟩, κ, s'))
    (le : ∀ z u u', Like R (S.whole κ) u u' → u.e = s.e → u.lists = s.lists → u.fixed = (s.fixed || !x.isOra) →
      F (z, κ, u, d) ≤ F' (z, ⟨added κ.table s.e, d₀, y⟩, κ, u')) :
    avg ((stock R C H v G).host (.sum x r name) (κ, s, d)) F ≤
      avg ((relay R C H v G).host (.sum x r name) (⟨added κ.table s.e, d₀, y⟩, κ, s')) F' := by
  refine (stock_sum ..).trans_le (le_of_le_of_eq ?_ (show _ = Hop.val (K₄ R C H _ _ v) (fun r u => F' (r.1, r.2, u))
    (relaying R (.sum x r name) ⟨added κ.table s.e, d₀, y⟩) (κ, s') from avg_under ..).symm)
  have eq (j) : (d.disk r (name j) j).isSome = (d₀.disk r (name j) j).isSome := by rw [lift]; exact Option.isSome_map
  simp only [relaying]
  rcases guarded_cases (R := R) d₀ r name x with ⟨m, rfl, n⟩ | ⟨n, u⟩
  · rw [guarded, guarded, if_neg (by simpa only [eq] using n), if_neg n, val_pure]; exact (avg_pure ..).trans_le (same _)
  obtain ⟨_, rfl, n'⟩ | ⟨-, u'⟩ := guarded_cases (R := R) d r name x
  · exact (n' (by simpa only [eq] using n _ rfl)).elim
  rw [u, u', val_map, fixed_map, Hyb.avg_map, fixed_up]
  refine le_of_le_of_eq ?_ (val_held R C H _ κ _ v (.sum ..) _ s').symm
  rw [serve, ← l.e]
  refine sum_le _ l x r _ _ (fun z e j m => ?_) _ _ le
  obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 (n z e j m)
  rw [stored, lift]
  simp [stored, e, Rosters.share, add_comm]
theorem relayed_val (κ : Up.Keys E) {d d₀} (lift : Lifted R (S.whole κ) d d₀) (y p) (free : Law.Calls hands p 0) :
    val (stock R C H v G).host (stock R C H v G).fin p (κ, Held.State.start, d) ≤
      val (relay R C H v G).host (relay R C H v G).fin p (⟨κ.table, d₀, y⟩, κ, Held.State.start) := by
  refine val_le_free (σ := Up.Keys E × Held.State S (Vec 5 Fq) × Disks S) (τ := Relays S) (fun a b => ∃ s s', a = (κ, s, d) ∧
    b = (⟨added κ.table s.e, d₀, y⟩, κ, s') ∧ Like R (S.whole κ) s s' ∧ (s.fixed = false → s.e = 0)) ?_ ?_ p free _ _
    ⟨.start, .start, rfl, congrArg (fun T => ((⟨T, d₀, y⟩ : Bare S), κ, Held.State.start)) (by simp [added, Held.State.start]), ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => trivial⟩, fun _ => rfl⟩
  · rintro a _ _ ⟨s, s', rfl, rfl, l, -⟩
    refine (stock_fin ..).trans_le (le_of_le_of_eq ?_ (relay_fin ..).symm)
    rw [l.mus, l.e, PMF.map_apply, PMF.map_apply]
    exact ENNReal.tsum_le_tsum fun b => by split_ifs <;> first | exact le_rfl | exact zero_le | simp_all
  rintro x _ _ F F' hx ⟨s, s', rfl, rfl, l, zero⟩ le
  have same (r) := le r (κ, s, d) _ ⟨s, s', rfl, rfl, l, zero⟩
  rcases x with e | ⟨x, r, name⟩ | q | ⟨p, ρ⟩
  rotate_left 2
  · exact (hx rfl).elim
  · exact (hx rfl).elim
  swap
  · exact relayed_step R C H v G κ lift y x r name s s' l F F' same fun z u u' k e1 _ e3 => le z (κ, u, d) _
      ⟨u, u', rfl, by rw [e1]; rfl, k, fun f => e1.trans (zero (by rw [e3] at f; exact (Bool.or_eq_false_iff.1 f).1))⟩
  refine (stock_add ..).trans_le (le_of_le_of_eq ?_ (relay_add ..).symm)
  rw [Held.State.add, Held.State.add, ← l.fixed]
  by_cases n : ¬ s.fixed ∧ R.spare e
  · rw [if_pos n, if_pos n]
    refine le _ (κ, _, d) _ ⟨_, { s' with e := e, fixed := true }, rfl, ?_, ⟨rfl, rfl, l.lists, l.blocks, l.used, l.mus, l.stage⟩, nofun⟩
    simp [added, zero (by simpa using n.1)]; rfl
  · rw [if_neg n, if_neg n]; exact same _
variable (pass : D → Up.Keys E → Bool) (low : D → Up.Keys E → Up.Keys E) (disks : D → Up.Keys E → Disks S → Disks S)
  (bare : D → Disks S → Disks S) (tab : D → Up.Table E → Up.Table E)
theorem stock_first (F) : avg (stock R C H v G).first F = avg (fixed (fun z => G (.inl z)) (start E)) fun κ => avg (unif _) fun a =>
    let y := R.targets.shared (S.whole κ) a; F ((κ.table.toPublic, y.1), κ, Held.State.start, y.2) := by
  refine (congrArg (avg · _) ((first_on ..).trans (fixed_bind ..))).trans ((Hyb.avg_bind' ..).trans ?_)
  refine (congrArg (avg · _) (fixed_up G _)).trans ?_
  exact congrArg _ (funext fun κ => (Hyb.avg_bind' ..).trans (congrArg _ (funext fun a => avg_pure ..)))
theorem relay_first (F) : avg (relay R C H v G).first F = avg (fixed (fun z => G (.inl z)) (start E)) fun κ => avg (unif _) fun a =>
    let y := R.targets.shared (0 : S.Share) a
    F ((κ.table.toPublic, y.1), ⟨Up.Sums.tableOf (fun z => G (.inl z)) κ.table.toPublic, y.2, fun _ => none⟩, κ, Held.State.start) := by
  refine ((first_under ..).trans ((congrArg (avg · _) ((first_on ..).trans (fixed_map ..))).trans (Hyb.avg_map ..))).trans
    (congrArg _ (funext fun κ => ?_))
  have read (z fin) := (val_held R C H (fun z => G (.inl z)) κ (fun c => G (.inr c)) v (.sum (.ora z) 0 0) fin .start).trans
    ((fixed_still ..).trans ((val_map ..).trans (val_ora reads_still ..)))
  exact (val_bind ..).trans ((read ..).trans ((val_bind ..).trans ((read ..).trans ((val_bind ..).trans
    ((read ..).trans ((val_bind ..).trans ((val_sample ..).trans (congrArg _ (funext fun a => val_pure ..)))))))))
omit G in
theorem relayed_le (fits : R.Fits) (lost : α) (table : ∀ d κ, (low d κ).table = tab d κ.table)
    (whole : ∀ d κ, S.whole (low d κ) = S.whole κ)
    (keep : ∀ d κ x x₀, Lifted R (S.whole κ) x x₀ → Lifted R (S.whole κ) (disks d κ x) (bare d x₀)) (B)
    (free : ∀ i, Law.Calls (onBelow hands) (B i) 0) :
    (game (handedWith R C H (fun (a : α) _ _ => a) v) Ask.isOra fun d s => (pass d s.1, low d s.1, s.2.1, disks d s.1 s.2.2)).chance B ≤
      (game (Up.Held.held R C H v) Up.Held.Call.isOra fun d s => (pass d s.1, low d s.1, s.2)).chance
        ((passing (Reductions.toHeld R α) Ask.isOra any lost id fun d s => pure ⟨tab d s.T, bare d s.d, s.y⟩).run B) := by
  have := @Up.Sums.top_countable E
  have : ∀ z, Countable (Both S z) := by rintro (z | z) <;> infer_instance
  have targets : R.targets.Fits := ⟨(fits.each 0).roster.unit, (fits.each 0).roster.apart, fun r => (fits.each r).room.1,
    fun r => (fits.each r).few⟩
  refine le_of_le_of_eq ?_ (chance_passing _ _ (counts_held (R := R) (look := fun (a : α) _ _ => a)).profile
    (fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ _ => trivial⟩⟩⟩) _ _ _ _ _).symm
  refine late_compare' (V := Both S) (.self (handedWith R C H (fun (a : α) _ _ => a) v)) (relayPart R C H _ v) B (stock R C H v)
    (relay R C H v) (fun _ => rfl) (fun _ => fix_comp ..) (fun _ d s => (pass d s.1, low d s.1, s.2.1, disks d s.1 s.2.2))
    (fun _ d s => (pass d s.2.1, ⟨tab d s.1.T, bare d s.1.d, s.1.y⟩, low d s.2.1, s.2.2)) (fun _ => .rfl) (fun _ => .rfl) fun G => ?_
  rw [stock_first, relay_first]
  refine avg_le_avg fun κ m => ?_
  rw [(Sums.start_keys _ m).1, Up.avg_shift fun k => (R.targets.away 0).coeff (k.val + 1) • S.whole κ]
  refine Hyb.avg_mono _ fun a => ?_
  have e := targets.shared_add (S.whole κ) (fun _ => 0) a
  have lift : Lifted R (S.whole κ) (R.targets.shared (S.whole κ) (a + fun k => (R.targets.away 0).coeff (k.val + 1) • S.whole κ)).2
      (R.targets.shared 0 a).2 := by rw [e]; rfl
  dsimp only
  rw [congrArg Prod.fst e]
  refine early_at (M := stock R C H v G) (M' := relay R C H v G) (Law.Calls (onBelow hands) · 0) (fun _ _ _ h => h)
    (fun _ _ h r => by simpa using h.2 r) (fun x F F' hx le => ?_) (fun d q h k => ⟨k, ?_⟩) _ (free _)
  · rcases x with _ | ⟨z | _ | _ | _ | _, r, name⟩ | _ | _ <;> try cases hx
    exact (stock_ora ..).trans_le ((le _).trans_eq (relay_ora ..).symm)
  · have := relayed_val R C H v G (low d κ) ((congrArg (Lifted R · _ _) (whole d κ)).mpr (keep d κ _ _ lift)) (fun _ => none) _ (calls_erase h)
    rw [table] at this
    exact this
theorem away_eq (E : Evaluator) (T N C r i) : (rosters E T N C).targets.ell r i = away C i := by
  simp [Offsets.Setting.ell, Offsets.Setting.away, Polynomial.eval_prod, rosters, Rosters.targets, away]
theorem share_lift (d : Change) (C) (X : RQ) (i v) : d.share C X i (v + away C i • X) = d.share C 0 i v + away C i • X := by
  unfold Change.share
  split_ifs
  exacts [by rw [Algebra.smul_def _ (0 : RQ), mul_zero, zero_add, add_comm], add_right_comm ..]
theorem lifted_records {E : Evaluator} {T N C} (d : Change) (κ x x₀) (h : Lifted (rosters E T N C) ((setup E T N C).whole κ) x x₀) :
    Lifted (rosters E T N C) ((setup E T N C).whole κ) (d.records E T N C κ x) (d.disks E T N C 0 x₀) := by
  funext r n i
  refine (congrArg (Option.map _) (congrFun (congrFun (congrFun h r) n) i)).trans ((Option.map_map ..).trans
    (Eq.trans (congrArg (Option.map · _) (funext fun v : RQ => ?_)) (Option.map_map ..).symm))
  have e := away_eq E T N C r i
  generalize (rosters E T N C).targets.ell r i = l at e
  subst e
  exact share_lift d C (ringElement κ.x') i v
theorem relayed : Relayed := fun E _ T N C fits B free => relayed_le (rosters E T N C) caps 0 Up.Held.forging Change.passes Change.low
  (Change.records E T N C) (·.disks E T N C 0) Change.below fits none (fun _ _ => rfl) (fun _ _ => rfl) lifted_records B
  (resharing_eq ▸ free)
end Graupel.Tamper
