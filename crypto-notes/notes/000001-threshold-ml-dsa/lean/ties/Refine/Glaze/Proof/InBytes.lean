import Refine.Glaze.Statement.InBytes
import Refine.Glaze.Proof.Crate.Whole
import Refine.Glaze.Witness.Carried
import Refine.GlazeProof.Exact
import Glaze.Game.Fixed.Series
import Glaze.Game.Proof.Closed
/-! # From the crate's bytes to the reduction's form -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function
open Common (Bytes Dig fixed)
open Common.KeyOnly (Public)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open Coder Reader
variable {Y : Setup}
set_option maxRecDepth 8000

theorem written_le (π : Proof) (h1 : π.nonce < 2 ^ 64) (h2 : ∀ p, ∀ y ∈ π.shown p, y.2.2.length = 13) : (writeProof π).length ≤ 2 ^ 24 :=
  (pair_le (vec_le fun _ => byte_le _) <| pair_le (vec_le fun _ => vec_le fun _ => score_le _) <|
    pair_le (show (Coder.later.put _).length ≤ _ from vec_le fun _ => vec_le fun _ => score_le _) <|
    pair_le (pair_le (vec_le fun _ => vec_le fun _ => score_le _) (vec_le fun _ => vec_le fun _ => score_le _)) <|
    pair_le (pair_le (vec_le fun _ => vec_le fun _ => score_le _) (vec_le fun _ => vec_le fun _ => vec_le fun _ => score_le _)) <|
    pair_le (nat_le 9 _ (h1.trans (by norm_num))) (vec_le fun p => column_le (h2 p))).trans (by norm_num)
theorem written_back (π : Proof) : readProof (writeProof π) = some π := by
  have := back_proof π []
  rw [List.append_nil] at this
  rw [readProof, writeProof, Parse.all_ok.2 this]; rfl
attribute [local irreducible] readProof writeProof
def longForm (n : ℕ) (hn : n ≤ 2 ^ 29) : Form where
  enc π := List.replicate n 0 ++ writeProof π
  dec b := if n ≤ b.length then readProof (b.drop n) else none
  back π := by
    have l : (List.replicate n (0 : Fin 256)).length = n := List.length_replicate
    rw [if_pos (by rw [List.length_append, l]; exact Nat.le_add_right _ _), List.drop_left' l, written_back]
  short π h1 h2 := by
    have := written_le π h1 h2
    rw [List.length_append, List.length_replicate]; omega
theorem own_form : ∃ φ : Form, φ.Own := by
  obtain ⟨n, e⟩ : ∃ n : ℕ, n = 2 ^ 24 := ⟨_, rfl⟩
  unfold Form.Own
  rw [← e]
  exact ⟨longForm n (by rw [e]; norm_num), fun _ => rfl, fun _ => rfl⟩
theorem Form.Own.keeps {φ : Form} (h : φ.Own) {y : Bytes} (l : y.length < 2 ^ 24) : φ.toCrate y = y := by
  rw [Form.toCrate, h.2, if_neg (Nat.not_le.2 l)]; rfl
theorem Form.toCrate_enc (φ : Form) (π : Proof) : φ.toCrate (φ.enc π) = Argument.crateBytes π := by rw [Form.toCrate, φ.back]; rfl

theorem gives_same {X X' : Outer} (e1 : X'.H = X.H) (e2 : X'.shake = X.shake) (e3 : X'.leafDigest = X.leafDigest) {B} {z : Y.Point} {v}
    (h : Gives X B z v) : Gives X' B z v := by
  rcases z with (x | (z | z) | z) | z
  · unfold Gives at h ⊢; rwa [e2]
  all_goals cases z <;> simp only [Gives, e1, e3] at h ⊢ <;> exact h
/-- One table and one count of blocks. -/
theorem one_table (row : Y.ρ ∈ rows) {φ : Form} (own : φ.Own) (g : Y.Tables) (B : ℕ) (X : Outer) (reads : Y.Drawn g → ReadsCrate X g B)
    (short : ∀ st x r s s', ∀ y ∈ (X.prove st x r s s').join, y.length < 2 ^ 24) (P : Prop)
    (steers : P → Y.Drawn g → ∀ k mu w, (X.steer k mu (padList w)).map (·.c) = (picked g k mu w).map chal) :
    ∃ X' : Outer, (Y.Drawn g → ReadsAll X' g φ B) ∧ (∀ V, X'.recode φ V = { X with verify := V, steer := X'.steer }) ∧ (P → X'.steer = X.steer) := by
  have small : ∀ ρ ∈ rows, ρ.N < 2 ^ 16 := by simp [rows]
  have hN := small _ row
  obtain ⟨k₀⟩ : Nonempty Public := ⟨((fun _ => 0, fun _ _ _ => 0), fun _ => 0)⟩
  obtain ⟨steer, h1⟩ := ex_steer g
  obtain ⟨prove, h5⟩ := ex_prove hN φ g (Y.numbers X k₀) rfl
  obtain ⟨verify, h6⟩ := ex_verify hN φ g (Y.numbers X k₀) rfl
  let At (u : Proving Y) : Input × Before × ℕ × Bytes × Bytes := (statement (Y.numbers X k₀) u.r u.s (str (widen u.f.digest)) (leafList (u.m.leaf u.s.n).1),
    before (u.m.values u.s.n), u.radius, str u.seed, str u.seed')
  refine ⟨{ X with
    steer := if P then X.steer else fun k mu w => steer (k, mu, w)
    prove := fun st x r s s' => if Y.Drawn g ∧ ∃ u : Proving Y, u.Holds g ∧ At u = (st, x, r, s, s') then prove (st, x, r, s, s') else X.prove st x r s s'
    verify := fun _ st π => verify (st, π) }, fun hg => ?_, fun V => ?_, fun p => if_pos p⟩
  · have R := reads hg
    refine ⟨fun z => gives_same rfl rfl rfl (R.gives z), ?_, R.commits, R.opens, fun k r s seed seed' m a f radius o => ?_, fun _ k r s d x π h => ?_⟩
    · by_cases p : P
      · simp only [if_pos p]; exact steers p hg
      · simp only [if_neg p]; exact h1
    · intro b x z a1 a2 a3 a4 a5 a6 a7
      rw [statement_numbers _ X k k₀]
      have u : Proving.Holds g ⟨r, s, seed, seed', m, a, f, radius, o⟩ := ⟨a1, a2, a3, a4, a5, a6, a7⟩
      exact (if_pos ⟨hg, _, u, rfl⟩).trans (h5 _ u)
    · rw [statement_numbers _ X k k₀]
      exact h6 r s d x π h
  · unfold Outer.recode
    dsimp only
    congr 1
    funext st x r s s'
    split
    · rename_i c
      obtain ⟨hg, u, hu, e⟩ := c
      have p := h5 u hu
      have q := (reads hg).proves k₀ u.r u.s u.seed u.seed' u.m u.a u.f u.radius u.o hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2.1 hu.2.2.2.2.2.1 hu.2.2.2.2.2.2
      simp only [At, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
      rw [p, q, Option.map_some, Option.map_map]
      exact congrArg (fun w => some (u.o.map w)) (funext fun o => φ.toCrate_enc _)
    · have := short st x r s s'
      revert this
      rcases X.prove st x r s s' with _ | _ | y <;> intro this
      · rfl
      · rfl
      · exact congrArg (fun w => some (some w)) (own.keeps (this y rfl))
theorem bridge {φ : Form} (own : φ.Own) (C : Crated Y) (row : Y.ρ ∈ rows) : ∃ K : Calls Y, K.φ = φ ∧ K.toFuns.crate.X = C.crate ∧
    (C.Steers → ∀ V, (K.toFuns.recode V).X = C.under fun _ => V) := by
  choose X h1 h2 h3 using fun g B => one_table row own g B (C.X g B) (C.reads g B) (C.short g B) C.Steers fun p => p g B
  refine ⟨⟨⟨φ, X⟩, h1⟩, rfl, funext fun g => funext fun B => ?_, fun p V => funext fun g => funext fun B => ?_⟩
  · simp only [Funs.crate, Funs.steered, Funs.recode, h2, Crated.crate]
  · simp only [Funs.recode, h2, h3 g B p, Crated.under]
theorem inBytes : InBytes := own_form.imp fun _ own => ⟨own, fun _ C row => bridge own C row⟩

theorem hostTold_same {F F' : Funs Y} {g : Y.Tables} (e : F.X g = F'.X g) : hostTold F g = hostTold F' g := by
  funext dealt y s
  rcases y with z | ⟨i, S, x⟩ | ⟨c, x⟩
  · rfl
  · simp only [hostTold, runsTold, e]
  · rfl
theorem winsTold_same {F F' : Funs Y} {g : Y.Tables} (e : F.X g = F'.X g) (A : Listener Y) : winsTold F g A = winsTold F' g A := by
  rw [winsTold, winsTold, hostTold_same e]
theorem told_le {F : Funs Y} {K : Funs Y} {A : Listener Y} {B : Player Y} (h : ∀ g, Y.Drawn g → winsTold F g A = wins K g B) :
    chanceTold F A ≤ chance K B := by
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ?_) (le_iInf fun u => le_iInf fun mu => le_iInf fun le => ?_)
  · exact (iInf_le _ fun _ => 1).trans ((iInf_le _ measurable_const).trans ((iInf_le _ fun g => PMF.coe_le_one _ _).trans (by simp)))
  refine (iInf_le _ fun g => if Y.Drawn g then u g else 1).trans ((iInf_le _ (Measurable.ite measurable_drawn mu measurable_const)).trans
    ((iInf_le _ fun g => ?_).trans (MeasureTheory.lintegral_congr_ae (drawn_ae.mono fun g hg => if_pos hg)).le))
  dsimp only
  split
  · exact (h g ‹_›).le.trans (le g)
  · exact PMF.coe_le_one _ _
/-- The chance with the crate's bytes, against the game with the reduction's form. -/
theorem told_bytes (r : Recoded) {φ : Form} (own : φ.Own) (C : Crated Y) {V} (A : Listener Y) {R} (row : Y.ρ ∈ rows) (hs : Y.Δ.Sound R) (st : C.Steers)
    (hV : ∀ g, Y.Drawn g → Vets g (V g (C.X g 0).H)) : ∃ K : Calls Y, K.φ = φ ∧ chanceTold ⟨φ, C.under V⟩ A ≤ chance K (recoded K.φ A) := by
  obtain ⟨K, e, -, h⟩ := bridge own C row
  refine ⟨K, e, told_le fun g hg => ?_⟩
  have H : (K.X g 0).H = (C.X g 0).H := congrArg (fun u => (u g 0).H) (h st (V g))
  rw [← (r Y K A R row hs).1 g (V g) hg (H ▸ hV g hg)]
  exact winsTold_same (congrFun (h st (V g)) g).symm A
theorem toModel_same {F F' : Funs Y} (e : F.φ = F'.φ) (A : Player Y) : toModel F A = toModel F' A := by
  funext x; simp only [toModel, e]

theorem carriedInBytes_of (c : Carried) (r : Recoded) : CarriedInBytes := own_form.imp fun φ own => ⟨own, fun Y C V A R st row hs hC => by
  intro F
  obtain ⟨K, rfl, -, h⟩ := bridge own C row
  rw [toModel_same (F := F) (F' := K.toFuns) rfl]
  obtain ⟨c1, c2, c3⟩ := c Y K (recoded K.φ A) R row hs hC
  have one (g) (hg : Y.Drawn g) (hV : Vets g (V g (C.X g 0).H)) : winsTold F g A = wins K g (recoded K.φ A) := by
    have H : (K.X g 0).H = (C.X g 0).H := congrArg (fun u => (u g 0).H) (h st (V g))
    rw [← (r Y K A R row hs).1 g (V g) hg (H ▸ hV)]
    exact winsTold_same (congrFun (h st (V g)) g).symm A
  exact ⟨fun g hg hV => (one g hg hV).trans_le (c1 g hg), fun hV => (told_le fun g hg => one g hg (hV g hg)).trans c2,
    fun q M hA => c3 _ _ ((r Y K A R row hs).2 q M hA)⟩⟩
theorem repliesInBytes_of (h : Handles fun _ => True) (s : Sees fun x => ¬ (x matches .start _)) (same : SameReplies) : RepliesInBytes :=
  own_form.imp fun φ own => ⟨own, fun Y C V R st row hs g hg hV α A => by
    obtain ⟨K, rfl, -, e⟩ := bridge own C row
    have H : (K.X g 0).H = (C.X g 0).H := congrArg (fun u => (u g 0).H) (e st (V g))
    refine Eq.trans ?_ (same Y K R row hs g hg α fun x => Prod.fst <$> (A x).serve (recoding K.φ x.1.1) {})
    rw [hostTold_same (F := ⟨K.φ, C.under V⟩) (F' := K.toFuns.recode (V g)) (congrFun (e st (V g)) g).symm]
    refine bind_same fun x hx => congrArg _ ?_
    obtain ⟨keys, sim⟩ := dealt_start row hs hx
    exact recoded_run (pub := x.1) (heeded_all h s hg keys) hg (H ▸ hV) _ _ _ ⟨_, _, sim⟩ ⟨fun _ _ _ => .none, fun _ => rfl, rfl, rfl⟩⟩
theorem secureInBytes_of (s : Secure) (r : Recoded) : SecureInBytes := own_form.imp fun φ own => ⟨own, fun Y C V A U j q M st hV sp hU sharp hA hq hM tot => by
  intro F
  obtain ⟨K, rfl, mean⟩ := told_bytes r own C A sp.row sp.dealer st hV
  have counts := (r Y K A _ sp.row sp.dealer).2 q M hA
  have h := s Y K _ U j M sp hU sharp (fun x => ⟨Common.Law.calls_mono (counts x).1 hq, (counts x).2⟩) hM tot
  rw [toModel_same (F := F) (F' := K.toFuns) rfl]
  exact ⟨mean.trans h.1, fun h7 => mean.trans (h.2.1 h7), h.2.2⟩⟩
theorem closedInBytes_of (h : Carried) (r : Recoded) (tabled : Tabled) (fresh : Streams.Fresh) : ClosedInBytes := own_form.imp fun φ own => ⟨own, by
  intro rc rt st ρ row listed L C Qa Qs Qr q₀ M a s Y tot P V A U j steers hV hU hA F
  obtain ⟨⟨x, hs⟩, hC⟩ := written_sound row listed rc rt L C a s tot U hU
  obtain ⟨K, rfl, mean⟩ := told_bytes r own P A row hs steers hV
  rw [toModel_same (F := F) (F' := K.toFuns) rfl]
  intro D B
  obtain ⟨-, below, c⟩ := h Y K (recoded K.φ A) x row hs hC
  have cnt := c _ _ ((r Y K A x row hs).2 q₀ M hA)
  obtain ⟨d1, d2, d3⟩ := closed_draws tabled fresh st row listed L C a s tot _ U j hU cnt
  have main := (mean.trans (below.trans (fresh Y.G (routine Y.ρ Y.shape) Y.N Y.C Y.n Y.Qr _ (fair _ _ _ _ _ _ ⟨_, row, rfl⟩).1 cnt).1)).trans d1
  exact ⟨main, fun t r => main.trans (d2 t r), d3⟩⟩

theorem ex_vets (row : Y.ρ ∈ rows) (g : Y.Tables) : ∃ V, Vets g V := by
  have small : ∀ ρ ∈ rows, ρ.N < 2 ^ 16 := by simp [rows]
  obtain ⟨X₀⟩ : Nonempty Outer := ⟨⟨default, default, default, default, default, default, default, default⟩⟩
  obtain ⟨k₀⟩ : Nonempty Public := ⟨((fun _ => 0, fun _ _ _ => 0), fun _ => 0)⟩
  obtain ⟨t, h⟩ := exists_fun (γ := Option Bool)
    (fun a : Root Y.G × FullClaim Y.G × Dig × Glaze.Game.Opened × Bytes => a.2.1.n / Y.ρ.K < 2 ^ 16)
    (fun a => (statement (Y.numbers X₀ k₀) a.1 a.2.1 (str a.2.2.1) (leafList a.2.2.2.1), a.2.2.2.2))
    (fun a => some (decide (∃ p, fixed (argued g) (Argument.rebuilt (a.1.1, a.1.2.1, a.2.1.n / Y.ρ.K) a.2.1.shown (narrow a.2.2.1) a.2.2.2.1 a.2.2.2.2) =
      .pure (some p) ∧ fixed (argued g) (p.check (a.1.1, a.1.2.1, a.2.1.n / Y.ρ.K) a.2.1.shown (narrow a.2.2.1) a.2.2.2.1) = .pure True)))
    fun ⟨⟨id, i, root⟩, s, d, x, π⟩ ⟨⟨id', i', root'⟩, s', d', x', π'⟩ ha hb e => by
      obtain ⟨e, rfl⟩ := Prod.mk.inj e
      obtain ⟨rfl, rfl, sh, e1, e2⟩ := statement_same (G := Y.G) (small _ row) rfl ha e
      obtain rfl := str_same e1
      obtain rfl := leafList_same e2
      have n : s.n = s'.n := congrArg (·.1) sh
      dsimp only
      rw [sh, n]
  refine ⟨fun st π => t (st, π), fun X k r s d x π => ?_⟩
  intro b hb _ _
  rw [statement_numbers _ X₀ k k₀]
  exact h (r, s, d, x, π) hb
theorem cratedMet : CratedMet := fun Y row => by
  obtain ⟨K⟩ := readable Y row
  choose V hV using ex_vets row
  let cutTo (y : Bytes) : Bytes := (K.φ.dec y).elim [] Argument.crateBytes
  refine ⟨⟨fun g B => { K.X g B with prove := fun st x r s s' => ((K.X g B).prove st x r s s').map (·.map cutTo) }, fun g B hg => ?_, ?_⟩,
    fun g _ => V g, fun g B hg => (K.reads g B hg).steers, fun g _ => hV g⟩
  · have R := K.reads g B hg
    refine ⟨fun z => gives_same rfl rfl rfl (R.gives z), R.commits, R.opens, fun k r s seed seed' m a f radius o => ?_⟩
    intro b x z a1 a2 a3 a4 a5 a6 a7
    rw [statement_numbers _ (K.X g B) k k]
    dsimp only
    rw [R.proves k r s seed seed' m a f radius o a1 a2 a3 a4 a5 a6 a7, Option.map_some, Option.map_map]
    exact congrArg (fun w => some (o.map w)) (funext fun o => by simp only [cutTo, Function.comp, K.φ.back, Option.elim_some])
  · intro g B st x r s s' y hy
    dsimp only at hy
    revert hy
    rcases (K.X g B).prove st x r s s' with _ | _ | u <;> intro hy <;> cases hy
    simp only [cutTo]
    cases K.φ.dec u
    · exact Nat.two_pow_pos _
    · exact Argument.exact.2.2.1 _
theorem closedMet : ClosedMet := by
  intro ρ h
  obtain ⟨a, b, st⟩ := Fixed.Main.startsExist
  have f : ∀ ρ ∈ rows, ρ.T - 1 ≤ ρ.N := by simp [rows]
  obtain ⟨U, -, hU⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Party ρ))) (n := ρ.T - 1) (by simpa using f ρ h)
  refine ⟨a, b, st, ⟨U, hU⟩, cratedMet _ h, ?_, ?_, fun x κ p j => ?_, fun _ => .ret ([], []), fun _ => ⟨trivial, trivial⟩⟩
  rotate_left
  · exact (written_specified h (fun _ => True) le_rfl le_rfl (by norm_num [Numbers.total, Numbers.proved])).imp fun _ e => e.2
  · simpa [series, Setup.written] using Fixed.Main.newtonSteps ρ h a b st x κ p j
  show (Numbers.proved (2 ^ 72) (2 ^ 64) (2 ^ 127 + 2 ^ 23 * 2 ^ 99) (2 * 2 ^ 99)).total ≤ 2 ^ 128
  norm_num [Numbers.total, Numbers.proved]

end Refine.Glaze.Play
