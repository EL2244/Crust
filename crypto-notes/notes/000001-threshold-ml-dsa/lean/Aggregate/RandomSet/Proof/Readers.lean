import Aggregate.RandomSet.Statement.Readers
import Aggregate.RandomSet.Proof.OnDemand
import Aggregate.Proof.QuantumForms
/-! The reductions for a random set, around a reader. -/
noncomputable section
namespace Aggregate.RandomSet.Readers.Proof
open Classical Common Function Form Finset _root_.Quantum Aggregate.Quantum Aggregate.Quantum.Tables Lazy.Proof
open OnDemand.Proof (shifts_over)
set_option linter.unusedSectionVars false
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ} {Y : Layout F}
  {E : Lazy.Pointwise D} {R : Core U Y} {M : F.Machine U} {t e m L : ℕ} {addr : Γ.PK → Place} {coin : PMF Bool}

theorem tester_eq (hE : E.Lawful) (hL : Y.Local) (hM : R.Plays M) (hR : R.Reads t e m L) (k)
    (hk : k.Wise (2 * t + (m + L))) : (tester E R addr coin k).Caps (fun _ => true) 1 t e (m + L) ∧
      D.gap (RandomSet.tester M addr coin) = Lazy.gap E.make ((tester E R addr coin k).shadow ()) := by
  have hp : ∀ (x : (Fin U → Γ.PK × Γ.SK) × Finset Place) z, Law.Plain (Sum.elim (fun _ => true) fun _ => true)
      (passes (Y := Y) E x.2 z) 1 := by
    rintro _ (β | y) <;> exact ⟨rfl, one_pos, fun _ => trivial⟩
  have caps := around_caps (first := fun _ : Unit => do
      let keys ← inside (each U fun _ => Γ.keygen); pure (keys, ← sample (picks addr coin (pub keys))))
    (keys := Prod.fst) (out := fun x r X => (target r x.2 (pub x.1)).isSome ∧ F.proof.rel (F.stmt X.table X.salt r.sub) r.wit)
    (sign := fun k u m => inside (Γ.sign (k.1 u).2 m)) (salt := fun _ => sample (unif F.Salt)) hR hp
    (by rintro _ (β | y) <;> exact ⟨le_rfl, fun _ => trivial⟩)
    (fun _ => calls_bind (b := 0) (calls_inside _ _) fun _ _ => trivial) (fun _ _ _ => calls_inside _ _) fun _ _ => trivial
  refine ⟨caps_serves k caps (fun _ => rfl) fun g f hf => Lifting.plain_fixSide g hf, ?_⟩
  rw [← gap_on hE]
  suffices h : ∀ T₀, wp (RandomSet.tester M addr coin T₀) ind = wp (onTable ((tester E R addr coin k).shadow ()) T₀) ind by
    simp only [DigestScheme.gap, chance_eq, Aggregate.bind_eq, sample_bind, wp_draw, h]
  intro T₀
  rw [onTable, tester, keyed_via k caps (fun _ => rfl) (by rwa [mul_one])]
  simp only [Lazy.Proof.via_via]
  rw [tsum_congr fun g => congrArg _ (Same.wp' (around_via hL hM hR hp _ (fun x => shifts D x.2 T₀)
    (fun _ => Y.split.symm g) (by
      rintro x (β | y)
      · rw [shifts_over hE]; rfl
      · exact congrArg Prog.ret (both_split _ g y).symm) ()) ind)]
  simp only [RandomSet.tester, Aggregate.bind_eq, pure_eq, wp_bind, wp_ret, via_inside, inside_closed,
    Lazy.Proof.via_sample, wp_sample, (local_only hL _ _ _).1, ← wp_tsum, Quantum.via_bind, Lazy.Proof.via_ret]
  refine congrArg _ (funext fun keys => ?_)
  rw [tsum_congr fun P => congrArg _ (unif_equiv Y.split.symm _).symm]
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun g => tsum_congr fun P => mul_left_comm _ _ _

theorem forger_eq [Inhabited Γ.Sig] (hE : E.Lawful) (hL : Y.Local) (hM : R.Plays M) (hR : R.Reads t e m L) (u) (k)
    (hk : k.Wise (2 * t + (m + L))) : (forger E R addr coin u k).Caps (fun _ => false) 0 t e 0 ∧
      Γ.euf .closed (RandomSet.forger M addr coin u) = Γ.euf .closed (forger E R addr coin u k).shadow := by
  have hp : ∀ (x : (Fin U → Γ.PK × Γ.SK) × Finset Place × E.Secret) z, Law.Plain Sum.isRight (makes (Y := Y)
      (G := Empty ⊕ Bytes) (RG := Two (fun _ => Unit) fun _ => Option Γ.Sig) E x.2.1 x.2.2 z) 1 := by
    rintro _ (β | y) <;> exact ⟨rfl, one_pos, fun _ => trivial⟩
  have caps := around_caps (first := fun pk => do
      let made ← inside (each U fun _ => Γ.keygen)
      let keys := update made u (pk, (made u).2)
      let P := insert (addr pk) (← sample (picks addr coin (pub keys)))
      pure (keys, P, ← sample (unif E.Secret))) (keys := Prod.fst) (out := fun x r X =>
      (target r x.2.1 (pub x.1)).elim default fun y => (y.2.2, decoded (E.trapdoor x.2.2) X.table r.sub r.wit y.2))
    (sign := fun x i m => if i = u then call (Sum.inl (Sum.inr m)) else inside (Γ.sign (x.1 i).2 m))
    (salt := fun _ => sample (unif F.Salt)) hR hp (by rintro _ (β | y) <;> exact ⟨le_rfl, fun _ => trivial⟩)
    (fun _ => calls_bind (b := 0) (calls_inside _ _) fun _ _ _ => trivial)
    (fun _ _ _ => by split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, calls_inside _ _]) fun _ _ => trivial
  refine ⟨caps_serves k ⟨caps.1, fun i => (caps.2 i).unmark⟩ (fun _ => rfl) fun g f hf =>
    plain_side (fun _ h => by cases h) g hf (calls_left hf), ?_⟩
  have e : ∀ A, Γ.euf .closed A = chance _ := fun _ => rfl
  rw [e, e, chance_eq, chance_eq]
  congr 1
  simp only [Aggregate.bind_eq, pure_eq, wp_bind, wp_ret]
  refine congrArg _ (funext fun x => ?_)
  rw [forger, keyed_mean (a := fun _ => false) (j := 1) k (right_eq ▸ caps :)
    (fun _ => rfl) (by rwa [mul_one]) _ fun _ _ h => by cases h]
  rw [tsum_congr fun g => congrArg _ (Same.wp' (Same.serve' (around_via hL hM hR hp _
    (fun y => shifts D y.2.1 fun β => E.make y.2.2 (g (.inl β))) (fun _ => Y.split.symm fun y => g (.inr y)) (by
      rintro y (β | z)
      · rw [shifts_over hE]; rfl
      · exact congrArg Prog.ret (both_split _ (fun y => g (.inr y)) z).symm) x.1) _ _) _)]
  rw [unif_two]
  simp only [RandomSet.forger, Aggregate.bind_eq, pure_eq, wp_bind, sample_bind, serve_draw, wp_draw, Aggregate.serve_bind,
    serve_inside, inside_closed, wp_ret, hE.1, Lazy.Proof.tsum_map, Lazy.Proof.unif_prod, Quantum.via_bind, via_inside,
    via_draw, Lazy.Proof.via_ret, serve_ret, ← wp_tsum, bind_assoc', ret_bind, draw_bind]
  refine congrArg _ (funext fun made => ?_)
  refine Eq.trans (tsum_congr fun P => congrArg _ ?_) (tsum_rotate _ _ _ _)
  rw [tsum_rotate]
  refine tsum_congr fun c => congrArg _ ((unif_equiv Y.split.symm _).symm.trans (tsum_congr fun g => congrArg _
    (tsum_congr fun b => congrArg _ ?_)))
  simp only [Lazy.Proof.via_sample, apply_ite (Prog.via (Tables.side _)), Lazy.Proof.via_call, via_inside, Tables.side]
  refine congrArg _ (funext fun r => ?_)
  cases hy : target r.1 (insert (addr x.1) P) _ with
  | none => rfl
  | some y =>
    simp only [Option.elim]
    rw [(local_only hL _ _ _).2.2 _ _ _ (RandomSet.Proof.target_spec hy).1.2.1]
    rfl

theorem player_eq (hL : Y.Local) (hM : R.Plays M) (hR : R.Reads t e m L) : (playing R).Caps Sum.isRight 1 t e (m + L) ∧
    RandomSet.inner (RandomSet.player M addr coin) = RandomSet.inner (player R addr coin) := by
  have hp : ∀ (_ : (Fin U → Γ.PK × Γ.SK) × Finset Place) z, Law.Plain Sum.isRight (call (Sum.inr z) :
      Prog (F.List' ⊕ (Place ⊕ Y.J)) (Two (fun _ => F.Salt) Y.Value) _) 1 := fun _ _ => ⟨rfl, one_pos, fun _ => trivial⟩
  refine ⟨around_caps hR hp (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ => trivial) (fun _ _ _ => calls_inside _ _)
    fun _ => ⟨le_rfl, fun _ => trivial⟩, ?_⟩
  simp only [RandomSet.inner, Player.wins, chance_eq, player, RandomSet.player, Aggregate.bind_eq, pure_eq, wp_bind, wp_ret,
    Aggregate.map_eq, wp_sample]
  refine congrArg _ (congrArg _ (funext fun keys => tsum_congr fun P => congrArg _ (tsum_congr fun z => congrArg _
    (tsum_congr fun s => congrArg _ (Same.wp' (Same.serve' (Same.symm' ?_) _ _) _)))))
  rw [fixSide_via]
  refine Same.trans' (around_via hL hM hR hp _ (fun _ => _) (fun _ => s) (fun _ _ => rfl) (keys, P)) ?_
  simp only [pure_eq, Lazy.Proof.via_ret, ret_bind, via_inside, Lazy.Proof.via_call, Tables.side]
  exact Same.refl' _

theorem player_refuted (M : F.Machine U) : RandomSet.inner (RandomSet.player M addr coin) = (Proof.overSets addr coin fun k P =>
    Proof.planted M (Proof.Refuted (pub k) P) k P).toReal := by
  refine le_antisymm ?_ (Proof.player_wins M addr coin)
  rw [RandomSet.inner, Player.wins, chance_eq]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
    (Proof.overSets_le addr coin fun _ _ => Proof.planted_le M _ _ _)) ?_
  simp only [Proof.overSets, Proof.planted, RandomSet.player, Aggregate.bind_eq, pure_eq, wp_bind, wp_ret, sample_bind,
    wp_draw, Aggregate.serve_bind, serve_ret]
  refine wp_mono _ fun keys => Common.mean_mono _ fun P _ => Common.mean_mono _ fun z _ => Common.mean_mono _ fun s _ => ?_
  simp only [play, Aggregate.bind_eq, pure_eq, wp_bind, wp_ret, Aggregate.serve_bind, serve_ret, Aggregate.serve_serve]
  refine serve_le (Rel := fun (t : F.View U × List (F.List' × F.Salt)) v => v = t.1)
    (Bad := fun _ => False) (fun _ _ h => h.elim) ?_ _ (fun _ _ h => h.elim) ?_ _ _ rfl
  · rintro x ⟨v, log⟩ _ rfl g g' - hg
    cases x with
    | sign i m =>
      simp only [host, behind, Aggregate.bind_eq, pure_eq, wp_bind, wp_ret, inside_closed, Aggregate.serve_bind,
        serve_inside, serve_ret]
      exact wp_mono _ fun a => hg _ _ _ rfl
    | corrupt i => exact hg _ _ _ rfl
    | register l =>
      simp only [host, behind]
      split
      · exact hg _ _ _ rfl
      · simp only [Aggregate.bind_eq, pure_eq, sample_bind, Aggregate.serve_bind, Aggregate.serve_call, Aggregate.map_eq,
          serve_ret, draw_bind, ret_bind, wp_draw, wp_ret]
        exact ENNReal.tsum_le_tsum fun a => mul_le_mul_right (hg _ _ _ rfl) _
  · rintro a ⟨v, log⟩ _ rfl
    refine ind_mono ?_
    rintro ⟨y, hy, ⟨-, hr, -⟩, -, hv⟩
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact ⟨x, hx, hr, hv⟩
theorem both_true {Q Z : Type} : (Sum.elim (fun _ => true) (fun _ => true) : Q ⊕ Z → Bool) = fun _ => true :=
  funext fun x => by cases x <;> rfl
theorem noTable : NoTable E R addr coin := by
  intro M t e m L k hE hL hM hR hk
  have hp : ∀ (x : (Fin U → Γ.PK × Γ.SK) × Finset Place × E.Secret) z, Law.Plain (fun _ => true) (makes (Y := Y) (G := Empty)
      (RG := fun _ => Unit) E x.2.1 x.2.2 z) 1 := by
    rintro _ (β | y) <;> exact ⟨rfl, one_pos, fun _ => trivial⟩
  have caps : (R.inside (refuting E addr coin)).Caps (fun _ => true) 1 t e (m + L) :=
    around_caps hR hp (by rintro _ (β | y) <;> exact ⟨le_rfl, fun _ => trivial⟩)
      (fun _ => calls_bind (b := 0) (calls_inside _ _) fun _ _ _ => trivial) (fun _ _ _ => calls_inside _ _) fun _ _ => trivial
  refine ⟨caps, ?_⟩
  have key := keyed_mean (a := fun _ => true) (j := 1) k (both_true ▸ caps :) (fun _ => rfl) (by rwa [mul_one])
    (fun x (_ : Unit) => x.elim) (fun x => x.elim) () () fun r => ind r.1
  simp only [closed_serve, wp_bind, wp_ret] at key
  rw [← (player_eq hL hM hR).2, player_refuted, chance_eq, key, refuting,
    tsum_congr fun g => congrArg _ (Same.wp' (around_via hL hM hR hp _
      (fun y => shifts D y.2.1 fun β => E.make y.2.2 (g (.inl β))) (fun _ => Y.split.symm fun y => g (.inr y)) (by
        rintro y (β | z)
        · rw [shifts_over hE]; rfl
        · exact congrArg Prog.ret (both_split _ (fun y => g (.inr y)) z).symm) ()) _), unif_two]
  simp only [Proof.overSets, Proof.planted, Common.mean, Aggregate.bind_eq, pure_eq, wp_bind, sample_bind, wp_draw,
    inside_closed, wp_ret, hE.1, Lazy.Proof.tsum_map, Lazy.Proof.unif_prod, Quantum.via_bind, via_inside, via_draw,
    Lazy.Proof.via_ret, ← wp_tsum, Lazy.Proof.via_sample]
  refine congrArg _ (congrArg _ (funext fun keys => ?_))
  refine Eq.trans (tsum_congr fun P => congrArg _ ?_) (tsum_rotate _ _ _ _)
  rw [tsum_rotate]
  refine tsum_congr fun c => congrArg _ ((unif_equiv Y.split.symm _).symm.trans (tsum_congr fun g => congrArg _
    (tsum_congr fun b => congrArg _ (congrArg _ (funext fun r => congrArg ind (propext (exists_congr fun y =>
      and_congr_right fun hy => ?_)))))))
  rw [(local_only hL _ _ _).1, (local_only hL _ _ _).2.2 _ _ _ (Proof.target_spec hy).1.2.1]
  rfl

variable [Inhabited Γ.Sig]
theorem counts : Counts E R addr coin := by
  intro t e m L hR
  have a : (R.inside (testing E addr coin)).Caps (fun _ => true) 1 t e (m + L) :=
    around_caps hR (by rintro _ (β | y) <;> exact ⟨rfl, one_pos, fun _ => trivial⟩)
      (by rintro _ (β | y) <;> exact ⟨le_rfl, fun _ => trivial⟩)
      (fun _ => calls_bind (b := 0) (calls_inside _ _) fun _ _ => trivial) (fun _ _ _ => calls_inside _ _) fun _ _ => trivial
  refine ⟨fun k => caps_serves k (both_true ▸ a :) (fun _ => rfl) fun g f hf => Lifting.plain_fixSide g hf, ?_,
    fun s hA u k => caps_serves (c' := Sum.isLeft) (ok := (Law.Plain Sum.isRight · 1)) k
      (around_asks hR hA ?_ ?_ (fun _ => calls_bind (b := 0) (calls_inside _ _) fun _ _ _ => trivial) (fun _ _ _ => ?_)
        fun _ _ => trivial) (fun _ => rfl) fun g f hf => plain_side (fun _ _ => rfl) g hf (calls_left hf),
    fun s hA z => ?_, a, fun u => around_caps hR ?_ ?_ (fun _ => calls_bind (b := 0) (calls_inside _ _) fun _ _ _ => trivial)
      (fun _ _ _ => ?_) fun _ _ => trivial⟩
  · refine around_caps hR (fun _ _ => ?_) (fun _ _ => ?_) (fun _ => ?_) (fun _ _ _ => calls_inside _ _) fun _ => ?_
    exacts [⟨rfl, one_pos, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, trivial, ⟨le_rfl, fun _ => trivial⟩]
  · rintro _ (β | y) <;> exact ⟨rfl, one_pos, fun _ => trivial⟩
  · rintro _ (β | y) <;> exact ⟨le_rfl, fun _ => trivial⟩
  · split_ifs
    exacts [⟨le_rfl, fun _ => trivial⟩, calls_mono (calls_inside _ _) (Nat.zero_le _)]
  · have : (playing R).Meets Sum.isLeft (Law.Plain Sum.isRight · 1) t e s := by
      refine around_asks hR hA (fun _ _ => ?_) (fun _ _ => ?_) (fun _ => ?_) (fun _ _ _ => calls_inside _ _) fun _ => ?_
      exacts [⟨rfl, one_pos, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, trivial, ⟨le_rfl, fun _ => trivial⟩]
    exact (this.2 z).skel
  · rintro _ (β | y) <;> exact ⟨rfl, one_pos, fun _ => trivial⟩
  · rintro _ (β | y) <;> exact ⟨le_rfl, fun _ => trivial⟩
  · split_ifs
    exacts [⟨le_rfl, fun _ => trivial⟩, calls_inside _ _]
theorem bound [Fintype F.proof.In] [LinearOrder F.proof.In] [Inhabited F.proof.Out] [AddCommGroup F.proof.Out]
    {V : Type} [Fintype V] {K : ℕ} (B : Reader U Y V K) : Bound E addr coin B := by
  rintro b ext ε ks kc hides W ⟨hE, hL, hB, hX, ws, wc⟩ hh hc h0 h1
  unfold Tables.Covers at hh
  have hA := (given_claim B b hB).1
  obtain ⟨p, r⟩ := (cores_claim B b hL hB).1 ext
  have e : b.m + 2 * b.L = b.m + b.L + b.L := by omega
  rw [e] at ws wc hh
  have te := tester_eq (addr := addr) (coin := coin) hE hL p r ks ws
  have := RandomSet.Proof.twoLayer (B.whole.machine ext) addr coin W hc h0 h1
  rw [te.2, (player_eq hL p r).2, sum_congr rfl fun u _ => (forger_eq hE hL p r u kc wc).2,
    ← recorded_claim _ ext _ _ _ hA] at this
  exact this.trans (add_le_add_left (add_le_add (Quantum.tabled B.whole ext ε _ _ _ hX hA).1
    (mul_le_mul_of_nonneg_left (add_le_add_left (hh _ te.1) _) (RandomSet.Proof.loss_nonneg h0 h1 W U))) _)
theorem setsAt {Λ} (hE : E.Lawful) (hΛ : Solves E Λ) : SetsAt Y E addr coin Λ :=
  fun ext ε _ W hL hX hv hc h0 h1 => ⟨hv, fun _ _ _ _ _ _ B b ks kc k _ hB hs hk hl _ =>
    bound B b ext ε ks kc _ W ⟨hE, hL, hB, hX, hs, hk⟩ (fun A => hΛ k _ _ _ A hl) hc h0 h1⟩
theorem lattices : Lattices addr coin :=
  ⟨fun _ _ => setsAt (streams_lawful Digest.Main.moduleAgrees) solves_module, fun p _ _ => setsAt family_lawful (solves_family p),
    fun _ S _ _ => setsAt (Streams.Proof.lawful S) (solves_streams S)⟩
end Aggregate.RandomSet.Readers.Proof
