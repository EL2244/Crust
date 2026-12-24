import Common.OracleGames.Proof.Chains
import Rime.Mldsa87.Proof.HashBytes.HalfProbe
import Rime.Mldsa87.Proof.KeyGeneration.ShellEufTop
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Whole.Halving
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen Rime.Mldsa87.Keygen.Shell
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α : Type} {C' : PieceSet G} {ld : Party G} {w : ℕ}
abbrev Close (T : Signer G) := Forgery G × (Shell.Ending × Key × Dig) × Seen (Below T)
def closed (f : Forgery G) (S : Kept T) : Low T (Close T) := (f, ·) <$> (closing f S.1).serve (logger watch) S.2
def cover (φ : Close T → Bool) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) :=
  Game.on (laws Ora.law Cell.law) (V := Below T) ((fun y => (y.1.1, y.1.2, y.2)) <$> (opening T).serve (logger watch) []) Shell.left
    fun f S => φ <$> closed f S
theorem logged_cover (E) (fin : Bool → Seen (Below T) → Prop) : (probe (T := T) E).logged Call.isOra watch (fun b _ l => fin b l) =
    cover fun y => decide (fin (decide (E y.1 y.2.1.1 y.2.1.2)) y.2.2) := by
  unfold Game.logged probe cover Game.on Shell.left closed
  simp only [raise_lower, map_eq_pure_bind, serve_then, LawfulMonad.bind_assoc, pure_bind]
  rfl
theorem split (tl : Tools) (A : Mldsa87.Attacker T) {E E₁ E₂ : Close T → Bool} (h : ∀ b, E b → E₁ b ∨ E₂ b) :
    (cover E).chance A ≤ (cover E₁).chance A + (cover E₂).chance A := by
  have := tl.splits _ _ _ _ (cover E) A _ (fun f S => lower (closed f S)) E E₁ E₂ h
  simp only [cover, Game.on, lower, Hop.via_map] at this ⊢
  exact this
theorem probe_own (tl : Tools) (fit : Fit T C' ld w) (E) (m) {A : Mldsa87.Attacker T} {N n} (hN : Sends Call.isOra A N) (le : calls G w N ≤ n) :
    (probe (T := T) E).Own Call.isOra m A n := by
  have o := tl.owns _ _ _ _ _ _ _ _ (probe (T := T) E) _ m A N hN
  refine o.2.2 _ n le (o.1 (fun _ => True) _ ⟨fun _ => spends_of (calls_lower ?_) (leaves_true _), fun x s _ _ =>
    spends_of (calls_lower (calls_signer (cnt_serve fit x s).1)) (leaves_true _), fun a s _ => calls_lower (calls_le (m := 0)
      (calls_add (m := 1) (calls_ending .weak a s) fun _ => calls_add (m := 0) (calls_one _) fun _ => calls_pure _)
      (fun _ => calls_pure _) (by unfold work; nlinarith))⟩)
  refine calls_le (m := 0) (calls_each (n := 1) fun i => calls_ite (calls_one _) (calls_pure _)) (fun _ => calls_pure _) ?_
  have : G.n ≤ G.width := Nat.le_add_right ..
  unfold work; nlinarith
theorem forged_probe (fit : Fit T C' ld w) (A : Mldsa87.Attacker T) :
    (probe fun _ e _ => e.forged).chance A ≤ (noted T .weak fun e _ => e.forged).chance A := by
  have := countable_below fit.count
  refine on_le _ (fun _ s t => s = t) (fun g F F' h => avg_le_avg fun y _ => h _ _ _ rfl) (fun g x s t F F' e h => ?_) (fun g a s t e => ?_) A
  · subst e; exact avg_le_avg fun y _ => h _ _ _ rfl
  · subst e
    rw [fixed_closing, fixed_map, fixed_eval g (still_ending ..), PMF.pure_map]
    simp only [closing, eval_bind, eval_map, Bool.decide_eq_true, le_refl]
def drawn : Ora T ⊕ Cell G → Bool | .inl (.h (.rho ..)) => true | _ => false
def rare : (z : Ora T ⊕ Cell G) → Set (Below T z) | .inl (.h (.rho ..)) => {y | Half y.1} | _ => ∅
theorem first_mass {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] (S : Finset α) :
    (unif (α × β)).toOuterMeasure {y | y.1 ∈ S} = #S / Fintype.card α := by
  rw [show {y : α × β | y.1 ∈ S} = ↑(S ×ˢ (univ : Finset β)) by ext; simp, PMF.toOuterMeasure_uniformOfFintype_apply, Fintype.card_prod]
  simp only [coe_sort_coe, Fintype.card_coe, card_product, card_univ]
  rw [Nat.cast_mul, Nat.cast_mul, ENNReal.mul_div_mul_right _ _ (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]
theorem some_mass (l : List Bytes) (hl : l.length ≤ 72) :
    (unif (Key × Dig)).toOuterMeasure {y | ∃ s ∈ l, y.1.bytes = s.take 32} ≤ .ofReal (72 / 2 ^ 256) := by
  obtain ⟨S, hS, mem⟩ : ∃ S : Finset Key, #S ≤ 72 ∧ ∀ s ∈ l, (fun i : Fin 32 => s.getD i 0) ∈ S :=
    ⟨(l.map fun s => fun i : Fin 32 => s.getD i 0).toFinset, (List.toFinset_card_le _).trans (by rwa [List.length_map]),
      fun s hs => List.mem_toFinset.2 (List.mem_map_of_mem hs)⟩
  have sub : {y : Key × Dig | ∃ s ∈ l, y.1.bytes = s.take 32} ⊆ {y | y.1 ∈ S} := by
    rintro ⟨k, d⟩ ⟨s, hs, e⟩
    have : k = fun i : Fin 32 => s.getD i 0 := funext fun i => by
      have := congrArg (·.getD i 0) e
      simpa only [B.bytes, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.2, dif_pos, Option.getD_some, List.getElem?_take, if_true] using this
    show k ∈ S
    rw [this]; exact mem s hs
  refine (MeasureTheory.measure_mono sub).trans ((first_mass S).trans_le ?_)
  have k : (Fintype.card Key : ℝ≥0∞) = 2 ^ 256 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
  rw [k, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  exact ENNReal.div_le_div_right (by exact_mod_cast hS) _
theorem half_mass : (unif (Key × Dig)).toOuterMeasure {y | Half y.1} ≤ .ofReal (72 / 2 ^ 256) := by
  refine le_trans (MeasureTheory.measure_mono ?_) (some_mass (tags.map Encoding.padded) (by rw [List.length_map]; rfl))
  rintro y ⟨s, hs, e⟩
  exact ⟨_, List.mem_map_of_mem hs, e⟩
theorem drawn_last (g : (z : Ora T ⊕ Cell G) → Below T z) (a : Forgery G) (s : Now T × Seen (Below T))
    (i : ∀ r : Bool × Seen (Below T), Decidable (r.1 = true)) (j : ∀ r : Bool × Seen (Below T), Decidable (∃ a ∈ r.2, a.2 ∈ rare a.1)) :
    let p := ((fun y : Shell.Ending × Key × Dig => decide (Half y.2.1)) <$> closing a s.1).serve (logger drawn) s.2
    fixed g ((fun r => @decide _ (i r)) <$> p) true ≤ fixed g ((fun r => @decide _ (j r)) <$> p) true := by
  intro p
  have nd : NoDraw p :=
    noDraw_serve (r := logger drawn) (noDraw_map _ (still_closing ..)) (fun _ _ _ => trivial) _
  rw [fixed_map, fixed_map, fixed_eval g nd, PMF.pure_map, PMF.pure_map, show Hop.eval g p = _ from eval_logger .., PMF.pure_apply, PMF.pure_apply]
  split_ifs with u v
  · exact le_rfl
  · refine (v (decide_eq_true ⟨⟨.inl (.h (.rho (toss a s.1).1 (toss a s.1).2)), g _⟩, List.mem_append_left _ (List.mem_map.2 ⟨_, ?_, rfl⟩), ?_⟩).symm).elim
    · simp [closing, asked_bind, asked_map, base, drawn]
    · simpa [eval_closing, rare, at'] using u
  · exact zero_le
  · exact le_rfl
theorem drawn_probe (tl : Tools) (fit : Fit T C' ld w) {A : Mldsa87.Attacker T} {v : Gains} {N n} (hv : v.Bounds Call.isOra A)
    (hN : Sends Call.isOra A N) (le : calls G w N ≤ n) :
    (probe fun _ _ y => Half y.1).chance A ≤ max 0 (v.search 1 n (72 / 2 ^ 256)) := by
  have := countable_below fit.count
  have c := tl.collides _ _ _ _ (probe (T := T) fun _ _ y => Half y.1) Call.isOra drawn A
  refine c.1.symm.trans_le (le_trans ?_ ((c.2 v 1 n (noted_profile .weak fun _ _ => True) hv).2 rare _ (by positivity)
    (fun z h => ?_) (probe_own tl fit _ _ hN le)))
  · refine on_le (V := Below T) (laws Ora.law Cell.law) (fun _ s t => s = t) (fun g F F' h => avg_le_avg fun y _ => h _ _ _ rfl)
      (fun g x s t F F' e h => ?_) (fun g a s t e => ?_) A
    · subst e; exact avg_le_avg fun y _ => h _ _ _ rfl
    · subst e
      simp only [probe, Game.on, raise_lower]
      exact drawn_last g a s _ _
  · rcases z with (x | x | x | x) | x
    rotate_left; iterate 4 cases h
    cases x <;> first | (cases h; done) | exact half_mass
theorem none_left (fit : Fit T C' ld w) (A : Mldsa87.Attacker T) : (cover fun y => decide (y.2.1.1.gid.isSome ∧ Half y.1.recoveryData.publicValues.rho ∧
    ¬ y.2.1.1.forged ∧ Apart mark y.2.2 ∧ ¬ Half y.2.1.2.1)).chance A = 0 := by
  have := countable_below fit.count
  rw [cover, chance_on]
  refine (ENNReal.toReal_eq_zero_iff _).2 (.inl (le_antisymm ?_ zero_le))
  refine (lazy_le _ _ (pure false) (pure false) 0 0 fun g => le_trans (b := 0) ?_ zero_le).trans (by simp [lazy_pure])
  refine ((fixes _ _ _ _ _ _ _ (laws Ora.law Cell.law) _ _ _ A).1 g).trans_le ?_
  rw [fixed_map]
  refine (avg_le_avg (F' := fun _ => 0) fun y hy => ?_).trans (avg_const ..).le
  obtain ⟨y', hy', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  refine (val_le_rel (h' := fun x S => fixed g (Shell.left x S)) (fin' := fun _ _ => 0) (fun S S' => Shell.Inv g S ∧ S = S') ?_ ?_ _ _ _
    ⟨inv_opening y' hy', rfl⟩).trans (avg_const ..).le
  · rintro f S _ ⟨h, rfl⟩
    rw [closed, fixed_eval g (noDraw_map _ (noDraw_map _ (noDraw_logged (still_closing ..) _))), eval_map, eval_map, eval_logger]
    refine le_of_eq (PMF.pure_apply_of_ne _ _ fun k => ?_)
    obtain ⟨k, u, n, a, no⟩ := of_decide_eq_true k.symm
    simp only [eval_closing] at k n no
    simp only [closing, Shell.ending, asked_bind, LawfulMonad.bind_assoc] at a
    cases fo : S.1.2.forged with
    | some y => simp [Shell.found, fo] at n
    | none =>
    cases hp : S.1.1.description with
    | none => simp [Whole.found, hp] at k
    | some p =>
    simp only [Whole.found, hp, Option.elim_some, eval_check] at k
    have k : Checks (plainly g) p f.recoveryData := by by_contra c; simp [c] at k
    simp only [Shell.found, fo, hp, Option.elim_none, Option.elim_some, eval_map, eval_plainly, asked_map] at n a
    obtain ⟨m, q, hm, -, q', hm', s⟩ := certified h hp (List.subset_append_right ..) a (fun y m => List.mem_append_left _
      (List.map_subset _ (List.filter_subset _ (List.subset_append_right ..)) m)) (by simpa using n) k fit.honest
    obtain ⟨z, hz⟩ : ∃ z, S.1.2.past.find? (Certs f.recoveryData.publicValues ·) = some z := Option.isSome_iff_exists.1 (List.find?_isSome.2
      ⟨q', List.mem_of_getElem? hm', let ⟨a, r, x, s⟩ := s; decide_eq_true ⟨a, r, _, _, x, _, s⟩⟩)
    obtain ⟨j, hj⟩ := List.getElem?_of_mem (List.mem_of_find?_eq_some hz)
    have t := List.find?_some hz
    obtain ⟨_, _, _, _, _, _, t⟩ := of_decide_eq_true t
    obtain ⟨-, e₁, s₂, e₂, E, e₃, c, e₄, secret, t⟩ := (h.chain hp hj).sealed t
    refine no ?_
    have e : toss f S.1 = (view₁ (plainly g) p e₁, fun j => (e₂ j).1.coin) := by
      rw [toss, hz]; simp only [Option.map_some, Option.getD_some, tossed, t.three.two.nth, inst₂]
    rw [e]
    rw [t.pub] at u; exact u
  · rintro x S _ F F' ⟨h, rfl⟩ e
    exact avg_le_avg fun y hy => e _ _ _ ⟨(inv_left fit x h y hy).1, rfl⟩
theorem hidden_bound (tl : Tools) (fit : Fit T C' ld w) {A : Mldsa87.Attacker T} {v : Gains} {N n} (hv : v.Bounds Call.isOra A)
    (hN : Sends Call.isOra A N) (le : calls G w N ≤ n) : (hidden seen).chance A ≤ v.collide 1 n (1 / 2 ^ 512) +
      max 0 (v.search 1 n (72 / 2 ^ 256)) + ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((toEuf T).run A)) := by
  have e (E) : (probe (T := T) E).chance A = (cover fun y => decide (E y.1 y.2.1.1 y.2.1.2)).chance A := by
    rw [← (tl.collides _ _ _ _ (probe E) Call.isOra watch A).1, logged_cover E fun b _ => b]; simp only [Bool.decide_eq_true]
  have col := ((tl.collides _ _ _ _ (probe (T := T) fun _ _ _ => True) Call.isOra watch A).2 v 1 n (noted_profile .weak fun _ _ => True) hv).1
    _ mark _ (by positivity) (Shell.spread .weak fun _ _ => True) |>.1 (probe_own tl fit _ _ hN le)
  replace col := (congrArg (Game.chance · A) (logged_cover _ fun _ l => ¬ Apart mark l)).symm.trans_le col
  have forg := (forged_probe fit A).trans ((forged_le fit .weak A).trans (tl.forges _ _ _))
  have dr := drawn_probe tl fit hv hN le
  have h := hidden_le fit.count A
  rw [e] at forg dr h
  have z := none_left fit A
  have s₂ := (split tl A (E := fun y => decide (¬ Apart mark y.2.2 ∨ Half y.2.1.2.1))
    fun y => by simp only [decide_eq_true_eq]; exact id).trans (add_le_add col dr)
  have s₃ := (split tl A (E := fun y => decide (y.2.1.1.forged ∨ y.2.1.1.gid.isSome ∧ Half y.1.recoveryData.publicValues.rho ∧ ¬ y.2.1.1.forged ∧
    Apart mark y.2.2 ∧ ¬ Half y.2.1.2.1)) fun y => by simp only [decide_eq_true_eq]; exact id).trans (add_le_add forg z.le)
  exact (h.trans ((split tl A fun y => by simp only [decide_eq_true_eq]; tauto).trans (add_le_add s₂ s₃))).trans_eq (by rw [add_zero])
theorem rec_profile : (toRec T).Profile Call.isOra Call.isOra id := fun x s o => by
  cases x with
  | ora z => exact ⟨call (Sum.inl (Call.ora z)), rfl, fun _ => weigh_below rfl le_rfl⟩
  | _ => cases o
theorem _root_.Rime.Mldsa87.Whole.halves (tl : Tools) : Halves := by
  intro G T C' ld w B v N fit pos hv hN n μ
  have : Nonempty (toRec T).σ := ⟨none⟩
  have p := tl.passes _ _ _ _ _ _ _ _ (toRec T) _ _ _ rec_profile
  have o (m) := tl.owns _ _ _ _ _ _ _ _ (toRec T) _ m B N hN
  have hv' : v.Bounds Call.isOra ((toRec T).run B) := by
    have := p.1 ‹_› B v 0 ((o _).2.1 (fun _ _ => 0) 0 ⟨fun _ => le_rfl, fun x s m n => ?_, fun _ _ _ => trivial⟩) hv
    · simpa only [Gains.under, id, mul_zero, add_zero] using this
    · cases x <;> first | exact (n rfl).elim | exact ⟨le_rfl, fun _ => le_rfl⟩
  have hN' : Sends Call.isOra ((toRec T).run B) N :=
    p.2.1 B N ((o _).2.1 (fun _ m => m) N ⟨fun _ => le_rfl, fun x s m n => by
      cases x <;> first | exact (n rfl).elim | exact ⟨Nat.le_add_left 1 m, fun _ => le_rfl⟩, fun _ _ _ => trivial⟩)
  have le : calls G w N ≤ n := Nat.le_mul_of_pos_left _ two_pos
  have s := seeds tl fit seen (fun _ _ _ => rfl) (fun f s => (cost_map _ (cost_elim (cost_pure _) fun p =>
    (pl_check p f.recoveryData).ok.1)).le (by omega)) hv' hN' le
  have b := hidden_bound tl fit hv' hN' le
  refine (handed tl fit.count B).trans ((chains.2.2.2 _ _ _ _ (chance_nonneg ..) s).trans ?_)
  have x := (pos 1 n).1 μ (by positivity)
  refine pow_le_pow_left₀ (by have := x.1; simp only [μ] at this; positivity) (add_le_add (Real.sqrt_le_sqrt ?_) le_rfl) 2
  simp only [μ]; linarith
end Rime.Mldsa87.Whole.Halving
