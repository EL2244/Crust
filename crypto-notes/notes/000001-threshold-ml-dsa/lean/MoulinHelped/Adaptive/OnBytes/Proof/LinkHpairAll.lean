import MoulinHelped.Proof.KemSeedTool
import MoulinHelped.Adaptive.OnBytes.Proof.LinkHpairBox
/-! # Pair keys are hidden until a holder falls -/
open Common Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Hpair
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss
open MoulinHelped.Linking.Hide (via_eq)
open MoulinMajority.Linking.Hide (Coup on_le_count)
open MoulinHelped.Linking.Hpair (renamed)
variable {G : Setup} {β : Type} (M : ℕ) (k : Kit G)

def host (x : SecretCall G) (s : HiddenStore G × Log) : Kp M (x.Reply × HiddenStore G × Log) := (noted k (gen k) x s).via (boxed M)
def layer : Layer (Party G → Bytes) (SecretCall.Reply (G := G)) Bool Unit (KReply M) Bool where
  σ := HiddenStore G × Log
  Z := Cell ⊕ Names
  V := LA
  ν := νL
  first _ := begin k
  host := host M k
  last b s := pure (Log.verdict b s)
/-- A level on the cells of the box. -/
theorem lvl_eq (b : Bool) (L : ℕ) (C : Caller G) : (lvl k L).chance C = (Game.on (νB M) (begin k)
    (fun x s => (noted k (level k L) x s).via (read M b)) fun b s => pure (Log.verdict b s)).chance C :=
  (renamed (ν' := νB M) (read M b) (spot M b) (back_spot M b).injective (read_spot M b) ..).symm
theorem level_eq (b : Bool) {L : ℕ} (h3 : ¬ L < 3) (h5 : L < 5) (x : SecretCall G) (σ : HiddenStore G × Log) :
    (noted k (level k L) x σ).via (read M b) = (fun r => (r.1.1, r.1.2, σ.2.note k σ.1 x r.1.1)) <$> (gen k σ.1 x).serve (plainly M b L) () := by
  rw [noted, Hop.via_map, ← gen_impl k σ.1 h3 h5, via_via, via_eq, Functor.map_map]; rfl
theorem nest_eq {τ : Type} (h) (x : SecretCall G) (σ : HiddenStore G × Log) (t : τ) :
    Law.nest (host M k) (h : (y : _) → τ → Bp M (Two (KReply M) LA y × τ)) x (σ, t) =
      (fun r => (r.1.1, (r.1.2, σ.2.note k σ.1 x r.1.1), r.2)) <$> (gen k σ.1 x).serve (fun y t => (boxed M y).serve h t) t := by
  rw [Law.nest, host, noted, Hop.via_map, serve_map, serve_via, Functor.map_map]
theorem good_init (x) : Good 0 ({ seeds := x } : HiddenStore G) [] :=
  ⟨rfl, fun _ h => (by cases h), ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩, le_rfl⟩
def Three (m : ℕ) (σ : HiddenStore G × Log) (U : Tab (BA M)) (τ : (HiddenStore G × Log) × Unit) (U' : Tab (BA M)) : Prop :=
  σ = τ.1 ∧ U = U' ∧ ∃ n L, n + m ≤ M ∧ Good n σ.1 L ∧ Held L U
def Four (m : ℕ) (τ : (HiddenStore G × Log) × List (Fin M × Common.Dig)) (U : Tab (BA M)) (σ : HiddenStore G × Log) (U' : Tab (BA M)) : Prop :=
  τ.1 = σ ∧ U = U' ∧ ∃ n, n + m ≤ M ∧ Good n σ.1 (listed τ.2)
theorem three_step (x : SecretCall G) (m σ U τ U') (h : Three M (m + (!Sec.isOra x).toNat) σ U τ U') :
    Coup (νB M) (νB M) ((noted k (level k 3) x σ).via (read M false)) U (Law.nest (host M k) (early M) x τ) U'
      fun y U y' U' => y.1 = y'.1 ∧ Three M m y.2 U y'.2 U' := by
  obtain ⟨_, ⟨⟩⟩ := τ
  obtain ⟨rfl, rfl, n, L, l, g, j⟩ := h
  rw [level_eq M k false (by decide) (by decide), nest_eq]
  refine .map ((walk_coup (fun L _ _ U => Held L U) (fun x L _ _ U ok j => early_one x L U ok j) (walk_gen k x g (by omega)) j).mono ?_)
  rintro ⟨r, _⟩ U ⟨_, _⟩ _ ⟨rfl, rfl, L', g', j'⟩
  exact ⟨rfl, rfl, rfl, _, L', by omega, g', j'⟩
theorem four_step (x : SecretCall G) (m τ U σ U') (h : Four M (m + (!Sec.isOra x).toNat) τ U σ U') :
    Coup (νB M) (νB M) (Law.nest (host M k) (late M) x τ) U ((noted k (level k 4) x σ).via (read M true)) U'
      fun y U y' U' => y.1 = y'.1 ∧ Four M m y.2 U y'.2 U' := by
  obtain ⟨σ, t⟩ := τ
  obtain ⟨rfl, rfl, n, l, g⟩ := h
  rw [level_eq M k true (by decide) (by decide), nest_eq]
  refine .map ((walk_coup (fun L t _ _ => L = listed t) (fun x L t _ U ok j => by subst j; exact late_one x t U ok)
    (walk_gen k x g (by omega)) rfl).mono ?_)
  rintro ⟨r, _⟩ U ⟨_, _⟩ _ ⟨rfl, rfl, L', g', rfl⟩
  exact ⟨rfl, rfl, rfl, _, by omega, g'⟩
theorem three_le (C : Caller G) (hN : Sends Sec.isOra C M) :
    (lvl k 3).chance C ≤ (Keyed.early (may M) fun _ : Rest => unif Stream).chance ((layer M k).run C) := by
  have e : Keyed.early (N := Common.Dig) (may M) (fun _ : Rest => unif Stream) =
      Hop.box (Keyed.Cell.law fun _ => unif Stream) () (Key.earlyCall (may M)) fun _ => True := by unfold Keyed.early; congr 1
  rw [e, Hop.box, comp_on, lvl_eq M k false]
  refine on_le_count Sec.isOra M (Three M) (.draw fun x => .ret ⟨rfl, rfl, rfl, 0, [], by simp, good_init x, fun _ h => by cases h⟩)
    (three_step M k) (fun b m σ U τ U' h => ?_) hN
  rw [h.1]; exact le_of_eq (congrArg (fun c => (PMF.pure c : PMF Bool) true) (by simp))
theorem le_four (C : Caller G) (hN : Sends Sec.isOra C M) :
    (Keyed.late (may M) fun _ : Rest => unif Stream).chance ((layer M k).run C) ≤ (lvl k 4).chance C := by
  have e : Keyed.late (N := Common.Dig) (may M) (fun _ : Rest => unif Stream) =
      Hop.box (Keyed.Cell.law fun _ => unif Stream) [] (Key.lateCall (may M)) fun _ => True := by
    unfold Keyed.late; congr 1; funext c s
    rcases c with ⟨n, x⟩ | _ | h
    · simp only [Key.lateCall, Key.shownAt]; split <;> simp only [*] <;> rfl
    · rfl
    · rfl
  rw [e, Hop.box, comp_on, lvl_eq M k true]
  refine on_le_count Sec.isOra M (Four M) (.draw fun x => .ret ⟨rfl, rfl, rfl, 0, by simp, good_init x⟩)
    (four_step M k) (fun b m τ U σ U' h => ?_) hN
  rw [← h.1]; exact le_of_eq (congrArg (fun c => (PMF.pure c : PMF Bool) true) (by simp))
variable {M}
theorem boxed_calls (x : Svc G ⊕ (Cell ⊕ Names)) : Law.Calls (onBelow KemSeed.isAsk) (boxed M x) (1 * (isAsk x).toNat) := by
  rcases x with (⟨s, key, w, y, o⟩ | ⟨s, c, w, y, o⟩ | ⟨s, c⟩) | z
  · rw [boxed]; split_ifs <;> exact calls_one _
  · rw [boxed]; split_ifs; exacts [⟨Nat.zero_le _, fun _ => trivial⟩, trivial]
  · rw [boxed]; split_ifs; exacts [⟨Nat.zero_le _, fun _ => trivial⟩, trivial]
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
theorem layer_steps : (layer M k).Steps Sec.isOra (onBelow KemSeed.isAsk) (fun _ => True) 1 :=
  ⟨fun _ => spends_of (P := fun _ => True) (fun _ _ => trivial) (leaves_true _), fun x σ _ _ => spends_of (P := fun _ => True)
    (calls_via (k := 1) (Law.calls_map.2 (calls_gen k σ.1 x)) boxed_calls) (leaves_true _), fun _ _ _ => trivial⟩
theorem own_cell (s : HiddenStore G) (x : Place) : ∃ (z : Cell) (m : z.Ans → Stream), s.own x = m <$> call z := by
  unfold HiddenStore.own; split
  exacts [⟨.own x, _, rfl⟩, ⟨.dither .., _, rfl⟩, ⟨.wide .., _, rfl⟩, ⟨.own x, _, rfl⟩, ⟨.own x, id, rfl⟩]
theorem ask_cell (s : HiddenStore G) (f : Fun) : ∃ (z : Cell) (m : z.Ans → f.Ans), s.ask f = m <$> call z := by
  cases f with
  | g w y =>
    simp only [HiddenStore.ask]; split
    · exact own_cell ..
    · split
      exacts [own_cell .., ⟨.pub (.g w y), id, rfl⟩]
  | hash y => exact ⟨.pub (.hash y), id, rfl⟩
  | prf a b c =>
    simp only [HiddenStore.ask]; split
    exacts [own_cell .., ⟨.pub (.prf a b c), id, rfl⟩]
theorem profile : (layer M k).Profile Sec.isOra KemSeed.isAsk fun n => max n 1 := by
  rintro (f | _) σ h <;> try cases h
  refine ⟨(askS σ.1 f).via (boxed M), ?_, fun n => ?_⟩
  · show (_ <$> (·, σ.1) <$> askS σ.1 f).via (boxed M) = _
    rw [Functor.map_map, Hop.via_map]; rfl
  · have other (f : Fun) : Weigh KemSeed.isAsk n ((side (G := G) (cells (σ.1.ask f))).via (boxed M)) (max n 1) := by
      obtain ⟨z, m, e⟩ := ask_cell σ.1 f
      rw [e]; exact ⟨le_max_right .., fun _ => trivial⟩
    cases f with
    | prf key w y =>
      rw [askS]; split_ifs with u
      · show Weigh _ _ (boxed M (.inl (.ask σ.1 key w y u)) >>= pure) _
        rw [boxed]; split_ifs
        exacts [⟨rfl, le_max_left .., fun _ => trivial⟩, ⟨le_max_right .., fun _ => trivial⟩]
      · exact other _
    | _ => exact other _
end MoulinHelped.Adaptive.OnBytes.Linking.Hpair
namespace MoulinHelped.Adaptive.OnBytes.Linking
open Classical Shared.Games Common Shared.Gauss MoulinHelped.Adaptive.OnBytes.Linking.Hpair
theorem hidePair : HidePair := fun G k C v N n b hv hN hn hb => by
  have card : Fintype.card (Fin N) ≤ b := by rw [Fintype.card_fin]; omega
  have : Nonempty (layer N k).σ := ⟨({ seeds := 0 }, {})⟩
  have near := KemSeed.keys_atop (N := Common.Dig) (may N) (fun _ : Rest => unif Stream) b
    (fun _ => (Finset.card_le_univ _).trans card) (layer N k) (w := 1) (profile k) (layer_steps k) hv hN (n := n) (by omega)
  have dig : (Fintype.card Common.Dig : ℝ) = 2 ^ 512 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, show (256 : ℝ) = 2 ^ 8 by norm_num, ← pow_mul]
  have sq : (Fintype.card (Fin N) : ℝ) ^ 2 / (2 * 2 ^ 512) ≤ (b : ℝ) ^ 2 / 2 ^ 513 := by
    rw [show (2 : ℝ) ^ 513 = 2 * 2 ^ 512 from pow_succ' ..]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 card) 2) (by positivity)
  rw [dig] at near
  exact (Real.sqrt_le_sqrt (three_le N k C hN)).trans ((near.mono (le_max_right 0 _) (add_le_add (le_max_right 0 _) sq)).trans
    (add_le_add (Real.sqrt_le_sqrt (add_le_add (le_four N k C hN) le_rfl)) le_rfl))
end MoulinHelped.Adaptive.OnBytes.Linking
