import Aggregate.Proof.QuantumServe
import Aggregate.Proof.QuantumCores
import Aggregate.Proof.Shown
/-! The reductions as quantum programs, and the bounds. -/
noncomputable section
namespace Aggregate.Quantum.Tables
open Classical Common Function _root_.Quantum Lazy.Proof Form
open _root_.Quantum.Extract (Ends)
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {I G G' Z κ α β : Type} {RG : G → Type} {RG' : G' → Type} {E : Z → Type}

/-! ## Reading the named places -/
section Look
variable [∀ z, Nonempty (E z)]
theorem look_via (g : (x : G) → Prog G' RG' (RG x)) {read : (z : Z) → Prog G RG (E z)} {X : (z : Z) → E z}
    (h : ∀ z, (read z).via g = .ret (X z)) (l : List Z) : (look read l).via g = .ret (only X l) := by
  induction l with
  | nil => rfl
  | cons z l ih => simp only [look, bind_eq, pure_eq, via_bind, h, ih, ret_bind, via_ret, only]
end Look

theorem tsum_rotate {A B C : Type} (a : A → ℝ≥0∞) (b : B → ℝ≥0∞) (c : C → ℝ≥0∞) (f : A → B → C → ℝ≥0∞) :
    ∑' x, a x * ∑' y, b y * ∑' z, c z * f x y z = ∑' y, b y * ∑' z, c z * ∑' x, a x * f x y z := by
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun y => ?_
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun z => tsum_congr fun x => by ring
theorem unif_two {A B C C' : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype C'] [Nonempty C] [Nonempty C']
    {i : Fintype ((z : A ⊕ B) → Two (fun _ => C) (fun _ => C') z)} {n} (f : ((z : A ⊕ B) → Two (fun _ => C) (fun _ => C') z) → ℝ≥0∞) :
    ∑' g, @unif _ i n g * f g = ∑' c, unif (A → C) c * ∑' d, unif (B → C') d * f ((Equiv.sumPiEquivProdPi _).symm (c, d)) :=
  (unif_equiv (Equiv.sumPiEquivProdPi (Two (fun _ : A => C) fun _ : B => C')).symm f).symm.trans (Lazy.Proof.unif_prod _)

variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ} {Y : Layout F}
theorem both_salt (T : D.Table) (s : F.Salt) : (Y.both T s).salt = s := Y.split.symm_apply_apply s
theorem both_split (T : D.Table) (g : Y.J → Y.Piece) (y : Y.J) : Y.both T (Y.split.symm g) (.inr y) = g y :=
  congrFun (Y.split.apply_symm_apply g) y
theorem local_only (hL : Y.Local) (T s) (o : F.Sub) : let X : Y.Both := only (Y.both T s) (Y.names o)
    F.stmt X.table X.salt o = F.stmt T s o ∧ (∀ l, F.admitted X.table l o ↔ F.admitted T l o) ∧
      ∀ K w, ∀ e ∈ F.asserts o, decoded K X.table o w e = decoded K T o w e := by
  have := hL (only (Y.both T s) (Y.names o)) (Y.both T s) o fun z hz => only_eq _ hz
  rwa [both_salt] at this

theorem short (F : Form Γ D) : Layout.Short F := fun names hL X X' o h => by
  obtain ⟨a, b, c⟩ := hL X.table X'.table o fun β hβ => h (.inl β) (List.mem_cons_of_mem _ (List.mem_map_of_mem hβ))
  have e : X.salt = X'.salt := congrArg (Layout.short F names).split.symm (funext fun _ => h (.inr ()) List.mem_cons_self)
  exact ⟨by rw [a, e], b, c⟩

variable {R : Core U Y} {M : F.Machine U} {t e m L : ℕ} {first : I → Prog G RG κ} {keys : κ → Fin U → Γ.PK × Γ.SK}
  {read : κ → (z : Place ⊕ Y.J) → Prog G RG (Y.Value z)} {out : κ → F.Run U → Y.Both → β}
  {sign : κ → Fin U → Bytes → Prog G RG (Option Γ.Sig)} {salt : F.List' → Prog G RG F.Salt} {a : G → Bool}

theorem around_via (hL : Y.Local) (hM : R.Plays M) (hR : R.Reads t e m L) (hp : ∀ k z, Law.Plain a (read k z) 1)
    (ρ : (x : G) → Prog G' RG' (RG x)) (T : κ → D.Table) (s : κ → F.Salt)
    (h : ∀ k z, (read k z).via ρ = .ret (Y.both (T k) (s k) z)) (i : I) :
    Same (((around R first keys read out sign salt).shadow i).via ρ) (((first i).via ρ).bind fun k =>
      (play M (keys k) (T k) (s k) (fun u m => (sign k u m).via ρ) fun l => (salt l).via ρ).bind fun r =>
        .ret (out k r (only (Y.both (T k) (s k)) (Y.names r.sub)))) := by
  refine Same.trans' (Same.via' (inside_same R _ (a := a) (k := 1) hR.1 (fun x s hx => ?_) i) ρ) ?_
  · rcases x with c | z
    · cases hx
    · exact ⟨_, hp s.1 z, rfl⟩
  simp only [Code.run, code, bind_eq, map_eq, bind_assoc', ret_bind, via_bind, via_ret, look_via ρ (h _), play, pure_eq]
  refine Same.bind' (Same.refl' _) fun k => ?_
  refine Same.trans' ?_ (Same.bind' (Same.serve' (Same.symm' (hM _ (T k) (s k))) _ _) fun r => Same.refl' _)
  simp only [(local_only hL _ _ _).2.1]
  generalize R.shadow _ = p
  generalize (⟨[], [], []⟩ : F.View U) = v
  refine same_of_alike (Extract.alike_eq ?_)
  induction p generalizing v with
  | ret r => rfl
  | draw μ f ih => exact congrArg (Prog.draw μ) (funext fun b => ih b v)
  | ask x f ih =>
    rcases x with c | z
    · simp only [fixSide, serve_ask, via_bind, bind_assoc', ret_bind, host_via, ih]
    · simp only [fixSide, serve_ask, via_bind, bind_assoc', ret_bind, h, ih]

theorem around_caps (hR : R.Reads t e m L) (hp : ∀ k z, Law.Plain a (read k z) 1) (hc : ∀ k z, (read k z).Calls a 1)
    (h0 : ∀ i, (first i).Calls a 0) (h1 : ∀ k u m, (sign k u m).Calls a 0) (h2 : ∀ l, (salt l).Calls a 0) :
    (around R first keys read out sign salt).Caps a 1 t e (m + L) := by
  unfold around code
  refine (one_mul m ▸ caps_inside R (a := a) (k := 1) (n := L) (ok' := (Law.Plain a · 1)) _ hR.1 hR.2
    (fun i => ?_) (fun x s => ?_) (fun r s hr => ?_) fun f s hf =>
      (_root_.Quantum.plain_served (k := 1) (fun x s hx => ?_) hf s) :)
  · exact law_calls (calls_bind (b := 0) (h0 i) fun _ => trivial)
  · rcases x with c | z
    · exact law_calls (calls_bind (b := 0) (host_calls (o := fun _ => false) (h1 _) h2 c s.2) fun _ => trivial)
    · exact law_calls (calls_bind (b := 0) (hc _ z) fun _ => trivial)
  · exact law_calls (calls_mono (calls_bind (b := 0) (calls_look (hc _) _) fun _ => trivial) (by omega))
  · rcases x with c | z
    · cases hx
    · exact ⟨_, hp s.1 z, rfl⟩

theorem around_asks {c : G → Bool} {o : F.Call U → Bool} {n} (hR : R.Reads t e m L) (hA : R.Asks o n)
    (hp : ∀ k z, Law.Plain a (read k z) 1) (hc : ∀ k z, (read k z).Calls c 0) (h0 : ∀ i, (first i).Calls c 0)
    (h1 : ∀ k u m, (sign k u m).Calls c (o (.sign u m)).toNat) (h2 : ∀ l, (salt l).Calls c (o (.register l)).toNat) :
    (around R first keys read out sign salt).Meets c (Law.Plain a · 1) t e n := by
  unfold around code
  refine (one_mul n ▸ caps_inside R (a := c) (k := 1) (n := 0) (ok' := (Law.Plain a · 1)) _
    ⟨hR.1.1, fun pk => caps_of_skel (hR.1.2 pk) (hA pk)⟩ hR.2 (fun i => ?_) (fun x s => ?_) (fun r s hr => ?_) fun f s hf =>
      (_root_.Quantum.plain_served (k := 1) (fun x s hx => ?_) hf s) :)
  · exact law_calls (calls_bind (b := 0) (h0 i) fun _ => trivial)
  · rcases x with x | z
    · exact law_calls (calls_mono (calls_bind (b := 0) (host_calls (h1 _) h2 x s.2) fun _ => trivial) (by simp))
    · exact law_calls (calls_bind (b := 0) (hc _ z) fun _ => trivial)
  · exact law_calls (calls_mono (calls_bind (b := 0) (calls_look (hc _) _) fun _ => trivial) (by omega))
  · rcases x with c | z
    · cases hx
    · exact ⟨_, hp s.1 z, rfl⟩

variable {P : Lazy.Pointwise D} {aim : (Fin U → Γ.PK) → Place} {users : Fin U → Prop}
theorem tester_eq (hP : P.Lawful) (hL : Y.Local) (hM : R.Plays M) (hR : R.Reads t e m L) (good) (k)
    (hk : k.Wise (2 * t + (m + L))) : (tester P R aim users good k).Caps (fun _ => true) 1 t e (m + L) ∧
      D.gap (Form.tester M aim users good) = Lazy.gap P.make ((tester P R aim users good k).shadow ()) := by
  have hp : ∀ (keys : Fin U → Γ.PK × Γ.SK) z, Law.Plain (Sum.elim (fun _ => true) fun _ => true)
      (passes (Y := Y) P (aim (pub keys)) z) 1 := by
    rintro _ (β | y) <;> exact ⟨rfl, one_pos, fun _ => trivial⟩
  have caps := around_caps (first := fun _ : Unit => inside (each U fun _ => Γ.keygen)) (keys := id) (out := fun keys r X =>
      (r.target aim users (pub keys)).isSome ∧ good (F.stmt X.table X.salt r.sub) r.wit)
    (sign := fun k u m => inside (Γ.sign (id k u).2 m)) (salt := fun _ => sample (unif F.Salt)) hR hp
    (by rintro _ (β | y) <;> exact ⟨le_rfl, fun _ => trivial⟩) (fun _ => calls_inside _ _) (fun _ _ _ => calls_inside _ _)
    fun _ _ => trivial
  refine ⟨caps_serves k caps (fun _ => rfl) fun g f hf => Lifting.plain_fixSide g hf, ?_⟩
  rw [← gap_on hP]
  suffices h : ∀ T₀, wp (Form.tester M aim users good T₀) ind =
      wp (onTable ((tester P R aim users good k).shadow ()) T₀) ind by
    simp only [DigestScheme.gap, chance_eq, bind_eq, sample_bind, wp_draw, h]
  intro T₀
  rw [onTable, tester, keyed_via k caps (fun _ => rfl) (by rwa [mul_one])]
  simp only [Lazy.Proof.via_via]
  rw [tsum_congr fun g => congrArg _ (Same.wp' (around_via hL hM hR hp _ (fun keys => D.shift (aim (pub keys)) T₀)
    (fun _ => Y.split.symm g) (by
      rintro keys (β | y)
      · rw [hP.2]; rfl
      · exact congrArg Prog.ret (both_split _ g y).symm) ()) ind)]
  simp only [Form.tester, bind_eq, pure_eq, wp_bind, wp_ret, via_inside, inside_closed, Lazy.Proof.via_sample, wp_sample,
    (local_only hL _ _ _).1, ← wp_tsum, id]
  exact congrArg _ (funext fun keys => (unif_equiv Y.split.symm _).symm)

theorem forger_eq [Inhabited Γ.Sig] (hP : P.Lawful) (hL : Y.Local) (hM : R.Plays M) (hR : R.Reads t e m L) (u) (k)
    (hk : k.Wise (2 * t + (m + L))) : (forger P R aim users u k).Caps (fun _ => false) 0 t e 0 ∧
      Γ.euf .closed (Form.forger M aim users u) = Γ.euf .closed (forger P R aim users u k).shadow := by
  have hp : ∀ (x : (Fin U → Γ.PK × Γ.SK) × P.Secret) z, Law.Plain Sum.isRight (makes (Y := Y) (G := Empty ⊕ Bytes)
      (RG := Two (fun _ => Unit) fun _ => Option Γ.Sig) P (aim (pub x.1)) x.2 z) 1 := by
    rintro _ (β | y) <;> exact ⟨rfl, one_pos, fun _ => trivial⟩
  have caps := around_caps (first := fun pk => do
      let made ← inside (each U fun _ => Γ.keygen)
      pure (update made u (pk, (made u).2), ← sample (unif P.Secret))) (keys := Prod.fst) (out := fun x r X =>
      (r.target aim users (pub x.1)).elim default fun y => (y.2.2, decoded (P.trapdoor x.2) X.table r.sub r.wit y.2))
    (sign := fun x i m => if i = u then call (Sum.inl (Sum.inr m)) else inside (Γ.sign (x.1 i).2 m))
    (salt := fun _ => sample (unif F.Salt)) hR hp (by rintro _ (β | y) <;> exact ⟨le_rfl, fun _ => trivial⟩)
    (fun _ => calls_bind (b := 0) (calls_inside _ _) fun _ _ => trivial)
    (fun _ _ _ => by split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, calls_inside _ _]) fun _ _ => trivial
  refine ⟨caps_serves k ⟨caps.1, fun i => (caps.2 i).unmark⟩ (fun _ => rfl) fun g f hf =>
    plain_side (fun _ h => by cases h) g hf (calls_left hf), ?_⟩
  have e : ∀ A, Γ.euf .closed A = chance _ := fun _ => rfl
  rw [e, e, chance_eq, chance_eq]
  congr 1
  simp only [bind_eq, pure_eq, wp_bind, wp_ret]
  refine congrArg _ (funext fun x => ?_)
  rw [forger, keyed_mean (a := fun _ => false) (j := 1) k (right_eq ▸ caps :)
    (fun _ => rfl) (by rwa [mul_one]) _ fun _ _ h => by cases h]
  rw [tsum_congr fun g => congrArg _ (Same.wp' (Same.serve' (around_via hL hM hR hp _
    (fun y => D.shift (aim (pub y.1)) fun β => P.make y.2 (g (.inl β))) (fun _ => Y.split.symm fun y => g (.inr y)) (by
      rintro y (β | z)
      · rw [hP.2]; rfl
      · exact congrArg Prog.ret (both_split _ (fun y => g (.inr y)) z).symm) x.1) _ _) _)]
  rw [unif_two]
  simp only [Form.forger, bind_eq, pure_eq, wp_bind, sample_bind, serve_draw, wp_draw, serve_bind, serve_inside,
    inside_closed, wp_ret, hP.1, tsum_map, Lazy.Proof.unif_prod, via_bind, via_inside, via_draw, via_ret, serve_ret,
    ← wp_tsum, bind_assoc', ret_bind, draw_bind]
  refine congrArg _ (funext fun made => ?_)
  rw [tsum_rotate]
  refine tsum_congr fun c => congrArg _ ((unif_equiv Y.split.symm _).symm.trans (tsum_congr fun g => congrArg _
    (tsum_congr fun b => congrArg _ ?_)))
  simp only [Lazy.Proof.via_sample, apply_ite (Prog.via (side _)), Lazy.Proof.via_call, via_inside, side]
  refine congrArg _ (funext fun r => ?_)
  cases hy : r.1.target aim users _ with
  | none => rfl
  | some y =>
    simp only [Option.elim]
    rw [(local_only hL _ _ _).2.2 _ _ _ (target_spec aim users hy).2.1.2.1]
    rfl

theorem player_eq (hL : Y.Local) (hM : R.Plays M) (hR : R.Reads t e m L) :
    (playing R aim users).Caps Sum.isRight 1 t e (m + L) ∧ inner (Form.player M aim users) = inner (player R aim users) := by
  have hp : ∀ (_ : Fin U → Γ.PK × Γ.SK) z, Law.Plain Sum.isRight (call (Sum.inr z) :
      Prog (F.List' ⊕ (Place ⊕ Y.J)) (Two (fun _ => F.Salt) Y.Value) _) 1 := fun _ _ => ⟨rfl, one_pos, fun _ => trivial⟩
  refine ⟨around_caps hR hp (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ => trivial) (fun _ _ _ => calls_inside _ _)
    fun _ => ⟨le_rfl, fun _ => trivial⟩, ?_⟩
  simp only [Form.inner, Player.wins, chance_eq, player, Form.player, bind_eq, pure_eq, wp_bind, wp_ret, map_eq, wp_sample]
  refine congrArg _ (congrArg _ (funext fun keys => tsum_congr fun z => congrArg _ (tsum_congr fun s => congrArg _
    (Same.wp' (Same.serve' (Same.symm' ?_) _ _) _))))
  rw [fixSide_via]
  refine Same.trans' (around_via hL hM hR hp _ (fun _ => _) (fun _ => s) (fun _ _ => rfl) keys) ?_
  simp only [pure_eq, via_ret, ret_bind, via_inside, Lazy.Proof.via_call, side, id]
  exact Same.refl' _
theorem reductions [Inhabited Γ.Sig] : Reductions P R aim users := fun _ _ _ _ _ good u hP hL hM hR =>
  ⟨tester_eq hP hL hM hR good, forger_eq hP hL hM hR u, player_eq hL hM hR⟩

theorem requests [Inhabited Γ.Sig] : Requests P R aim users := by
  refine fun t e m L s hR => ⟨fun hA u k => caps_serves (c' := Sum.isLeft) (ok := (Law.Plain Sum.isRight · 1)) k
    (around_asks hR hA ?_ ?_ (fun _ => calls_bind (b := 0) (calls_inside _ _) fun _ _ => trivial) (fun _ _ _ => ?_)
      fun _ _ => trivial) (fun _ => rfl) fun g f hf => plain_side (fun _ _ => rfl) g hf (calls_left hf), fun hA keys => ?_⟩
  · rintro _ (β | y) <;> exact ⟨rfl, one_pos, fun _ => trivial⟩
  · rintro _ (β | y) <;> exact ⟨le_rfl, fun _ => trivial⟩
  · split_ifs
    exacts [⟨le_rfl, fun _ => trivial⟩, calls_mono (calls_inside _ _) (Nat.zero_le _)]
  · have : (playing R aim users).Meets Sum.isLeft (Law.Plain Sum.isRight · 1) t e s := by
      refine around_asks hR hA (fun _ _ => ?_) (fun _ _ => ?_) (fun _ => ?_) (fun _ _ _ => calls_inside _ _) fun _ => ?_
      exacts [⟨rfl, one_pos, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, trivial, ⟨le_rfl, fun _ => trivial⟩]
    exact (this.2 keys).skel

/-! ## The bounds -/
variable [Inhabited Γ.Sig] [Fintype F.proof.In] [LinearOrder F.proof.In] [Inhabited F.proof.Out] [AddCommGroup F.proof.Out]
  {W : Type} [Fintype W] {K : ℕ} {B : Reader U Y W K} {b : Budget} {ext : Extractor F.proof} {ε : ℕ → ℕ → ℕ → ℝ} {ks kc}
omit [Inhabited Γ.Sig] in
theorem ask : B.Ask b := fun h o s hs => by
  have c (pk) : Law.Calls (Sum.elim (Sum.elim o fun _ => false) fun _ => false) (B.checked pk).skel (s + 0) :=
    calls_closing (fun y _ => law_calls (calls_mono (last_calls h _ 0 0 (fun _ => le_rfl) (fun _ => le_rfl) y) (by simp)))
      (hs pk) (ends_true _)
  exact ⟨fun ext pk => (caps_shorten (caps_of_skel (Steps.caps_stepped _ (checked_spends h pk) _ _)
      (Steps.calls_stepped _ (c pk) _ _))).skel,
    fun k w₀ pk κ _ => (caps_hashed (V := F.proof.Out) _ _ (checked_spends h pk) (c pk)).skel⟩
theorem prices : Prices P B b ext ks kc := by
  intro h aim users R n s w
  have one (pk) : Steps.Priced s w (Extract.empty B.start) (R.tree pk) :=
    have run := Steps.runs (fun (r : (F.Sub × F.proof.Pf) × F.Stmt × Prop) R M => (r.1.1, r.2.2, ext R M r.2.1 r.1.2)) _
      B.start _ _ _ _ _ _ (checked_spends h pk)
    ⟨_, rfl, run.2.2.2.2.1, run.2.2.2.2.2.2.1⟩
  have code {J G γ : Type} {RG : G → Type} (c : Code _ _ _ J RG γ) := (Steps.keeps s w _ _ _ _ _).1 R.tree J G γ RG c one
  exact ⟨one, fun _ => (Steps.keeps s w _ _ _ _ _).2 _ _ _ _ _ _ (code _) (), fun _ => (Steps.keeps s w _ _ _ _ _).2 _ _ _ _ _ _ (code _),
    code _⟩
theorem bounds : Bounds P B b ext ε ks kc := by
  rintro hides ⟨hP, hL, hB, hE, ws, wc⟩ hh
  unfold Covers at hh
  have hA := (given_claim B b hB).1
  obtain ⟨rec, hash⟩ := cores_claim B b hL hB
  have e : b.m + 2 * b.L = b.m + b.L + b.L := by omega
  rw [e] at ws wc hh
  have red {R' : Core U Y} {M} (hM : R'.Plays M) (hR : R'.Reads b.t b.e (b.m + b.L) b.L) (aim users) :
      (∀ good, D.gap (Form.tester M aim users good) ≤ hides (tester P R' aim users good ks)) ∧
        ∀ u, Γ.euf .closed (Form.forger M aim users u) = Γ.euf .closed (forger P R' aim users u kc).shadow :=
    ⟨fun good => (tester_eq hP hL hM hR good ks ws).2.trans_le (hh _ (tester_eq hP hL hM hR good ks ws).1),
      fun u => (forger_eq hP hL hM hR u kc wc).2⟩
  have r := red (rec ext).1 (rec ext).2
  have pl (aim users) := (player_eq (aim := aim) (users := users) hL (rec ext).1 (rec ext).2).2
  have tab := Quantum.tabled B.whole ext ε _ _ _ hE hA
  have real : advantage B.whole.shadow.machine = advantage (B.whole.machine ext) := recorded_claim _ ext _ _ _ hA
  refine ⟨real.trans_le ((Aggregate.Proof.byPosition _).trans (add_le_add tab.1 (Finset.sum_le_sum fun a _ => ?_))),
    fun addr hp => ⟨real.trans_le ((Aggregate.Proof.twoLayer _ addr hp).trans (add_le_add tab.1
      (Finset.sum_le_sum fun u _ => ?_))), fun kh w₀ wh hd => ?_⟩⟩
  · rw [pl, Finset.sum_congr rfl fun u _ => (r _ _).2 u]
    exact add_le_add_left (add_le_add_left ((r _ _).1 _) _) _
  · rw [pl, (r _ _).2]
    exact add_le_add_left (add_le_add_left ((r _ _).1 _) _) _
  have h := red (hash kh w₀ wh).2 (hash kh w₀ wh).1
  have un (aim users u) := unread_proof U F hd B.whole.shadow.machine w₀ aim users u
  obtain ⟨one, more⟩ := shown_claim F U W K B.whole ext ε _ _ _ addr hp hd hE hA
  refine ⟨one.trans (add_le_add_right (Finset.sum_le_sum fun u _ => ?_) _), fun narrow hb hf =>
    ⟨(more narrow hb hf).1.trans (add_le_add_right (Finset.sum_le_sum fun u _ => ?_) _),
      (more narrow hb hf).2.trans (add_le_add_right (Finset.sum_le_sum fun u _ => ?_) _)⟩⟩ <;> dsimp only
  · rw [pl, (un _ _ u).1, (h _ _).2]
    exact add_le_add_left (add_le_add_left ((r _ _).1 _) _) _
  · rw [(un _ _ u).1, (h _ _).2]
    exact add_le_add_left (add_le_add_left ((r _ _).1 _) _) _
  · rw [(un _ _ u).1, (un _ _ u).2, (h _ _).2]
    exact add_le_add_left (add_le_add_left ((h _ _).1 _) _) _
theorem flat {F : Form Γ (noDigest Γ.Sig)} {Y : Layout F} [Fintype F.proof.In]
    [LinearOrder F.proof.In] [Inhabited F.proof.Out] [AddCommGroup F.proof.Out] {B : Reader U Y W K} :
    Flat B := by
  refine ⟨⟨(PMF.map_const _ _).symm, fun _ _ => rfl⟩, ?_⟩
  rintro b ext ε ks kc ⟨hP, hL, hB, hE, -, wc⟩ hf
  have hA := (given_claim B b hB).1
  obtain ⟨p, r⟩ := (cores_claim B b hL hB).1 ext
  unfold Tables.NoDigest
  rw [recorded_claim _ ext _ _ _ hA]
  exact (Aggregate.Proof.flat _ hf).trans (add_le_add (Quantum.tabled B.whole ext ε _ _ _ hE hA).1 (Finset.sum_le_sum
    fun u _ => (forger_eq hP hL p r u kc (by rwa [add_assoc, ← two_mul])).2.le))
end Aggregate.Quantum.Tables
