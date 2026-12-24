import Refine.GlazeNamed.Statement.InBytes
import Refine.GlazeNamed.Statement.Own
import Refine.GlazeNamed.Proof.Secure
import Refine.GlazeNamed.Witness.Carried
import Refine.GlazeNamed.Argument.Proof.Exact.Recover
/-! # From the crate's bytes to the reduction's form -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function
open Common (Bytes Dig fixed lawWith)
open Common.KeyOnly (Public)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
open Coder Reader Joins
variable {Y : Setup}
set_option maxRecDepth 8000
set_option exponentiation.threshold 600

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

theorem gives_same {X X' : Outer} (e1 : X'.H = X.H) (e2 : X'.shake = X.shake) (e3 : X'.leafDigest = X.leafDigest) {B : Order Y.G} {z v}
    (h : Gives X B z v) : Gives X' B z v := by
  rcases z with (x | (z | z) | z) | z
  · unfold Gives at h ⊢; rwa [e2]
  all_goals cases z <;> simp only [Gives, e1, e3] at h ⊢ <;> exact h
/-- One table and one order. -/
theorem one_table (row : Y.ρ ∈ rows) {φ : Form} (own : φ.Own) (g : Y.Tables) (B : Order Y.G) (X : Outer) (reads : Y.Drawn g → ReadsCrate X g B)
    (short : ∀ st x r s s', ∀ y ∈ (X.prove st x r s s').join, y.length < 2 ^ 24) :
    ∃ X' : Outer, (Y.Drawn g → ReadsAll X' g φ B) ∧ X'.recode φ X.verify = X := by
  have small : ∀ ρ ∈ rows, ρ.N < 2 ^ 16 := by decide +kernel
  have hN := small _ row
  obtain ⟨k₀⟩ : Nonempty Public := ⟨((fun _ => 0, fun _ _ _ => 0), fun _ => 0)⟩
  obtain ⟨prove, h5⟩ := ex_prove hN φ g B (Y.numbers X k₀ B) rfl
  obtain ⟨verify, h6⟩ := ex_verify hN φ g B (Y.numbers X k₀ B) rfl
  let At (u : Proving Y) : Input × Before × ℕ × Bytes × Bytes := (statement (Y.numbers X k₀ B) u.r u.s (str (widen u.f.digest)) (leafList (u.m.leaf u.s.n).1),
    before (u.m.values u.s.n), u.radius, str u.seed, str u.seed')
  refine ⟨{ X with
    prove := fun st x r s s' => if Y.Drawn g ∧ ∃ u : Proving Y, u.Holds g B ∧ At u = (st, x, r, s, s') then prove (st, x, r, s, s') else X.prove st x r s s'
    verify := fun st π => verify (st, π) }, fun hg => ?_, ?_⟩
  · have R := reads hg
    refine ⟨fun z => gives_same rfl rfl rfl (R.gives z), R.steers, R.views, R.commits, R.opens, fun k r s seed seed' m f radius o => ?_,
      fun k r s d x π h h' => ?_⟩
    · intro b x z a1 a2 a0 a3 a4 a5 a6 a7
      rw [statement_numbers _ X k k₀]
      have u : Proving.Holds g B ⟨r, s, seed, seed', m, f, radius, o⟩ := ⟨a1, a2, a0, a3, a4, a5, a6, a7⟩
      exact (if_pos ⟨hg, _, u, rfl⟩).trans (h5 _ u)
    · rw [statement_numbers _ X k k₀]
      exact h6 r s d x π h h'
  · unfold Outer.recode
    dsimp only
    conv_rhs => rw [show X = { X with prove := X.prove } from rfl]
    congr 1
    funext st x r s s'
    split
    · rename_i c
      obtain ⟨hg, u, hu, e⟩ := c
      have p := h5 u hu
      obtain ⟨a1, a2, a0, a3, a4, a5, a6, a7⟩ := hu
      have q := (reads hg).proves k₀ u.r u.s u.seed u.seed' u.m u.f u.radius u.o a1 a2 a0 a3 a4 a5 a6 a7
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
theorem bridge {φ : Form} (own : φ.Own) (C : Crated Y) (row : Y.ρ ∈ rows) :
    ∃ K : Calls Y, K.φ = φ ∧ K.toFuns.recode (fun g B => (C.X g B).verify) = ⟨φ, C.X⟩ := by
  choose X h1 h2 using fun g B => one_table row own g B (C.X g B) (C.reads g B) (C.short g B)
  exact ⟨⟨⟨φ, X⟩, h1⟩, rfl, congrArg (Funs.mk φ) (funext fun g => funext fun B => h2 g B)⟩
theorem toModel_same {F F' : Funs Y} (e : F.φ = F'.φ) (A : Player Y) : toModel F A = toModel F' A := by
  funext x; simp only [toModel, e]

theorem carriedInBytes_of (c : Carried) (r : Recoded) : CarriedInBytes := own_form.imp fun φ own => ⟨own, fun Y C A R row ho hs hC => by
  intro F
  obtain ⟨K, rfl, e⟩ := bridge own C row
  obtain ⟨r1, r2, r3⟩ := r Y K (fun g B => (C.X g B).verify) R row ho hs
  obtain ⟨c1, c2, c3⟩ := c Y K (recoded K.φ A) R row ho hs hC
  rw [e] at r1 r2
  rw [toModel_same (F := F) (F' := K.toFuns) rfl]
  exact ⟨fun g hg => ((r1 g hg fun B => (C.reads g B hg).verifies).2 A).trans_le (c1 g hg),
    (r2 (fun g B hg => (C.reads g B hg).verifies) A).trans c2, fun q M h => c3 _ _ (r3 A q M h)⟩⟩
attribute [local irreducible] Common.Law.Calls toModel Streams.forging₈ hardness Streams.bound₈ chance recoded in
theorem secure_at (s : Secure) (r : Recoded) {φ : Form} (own : φ.Own) (Y : Setup) (C : Crated Y) (A : Player Y) (U : PieceSet Y.ρ) (j q M)
    (sp : Y.G.Specified Y.n.unnamed) (hU : Y.C ⊆ U.1) (sharp : ∀ r, Y.Δ.Uses r → (Y.shape r).Sharp (Y.Δ.row r)) (hA : Counted₅ A q M)
    (hq : q + 2 ^ 17 * M ≤ Y.n.q) (hM : 2 * M ≤ Y.n.qM) (tot : Y.n.unnamed.total ≤ 2 ^ 180) :
    let F : Funs Y := ⟨φ, C.X⟩; let B := Streams.forging₈ Y.C Y.n Y.Qr U j (toModel F (recoded φ A))
    chance F A ≤ Streams.bound₈ (Γ := Y.G) Y.C Y.n Y.Qr (2 ^ (-44.2 : ℝ)) (hardness (Γ := Y.G) U B) ∧
    ∀ o k, Common.Law.Calls (fun _ => true) (B o k) (Y.n.unnamed.total + 2 ^ 22 * Y.n.Qa) := by
  intro F
  obtain ⟨K, rfl, e⟩ := bridge own C sp.row
  obtain ⟨-, r2, r3⟩ := r Y K (fun g B => (C.X g B).verify) _ sp.row sp.sized sp.dealer
  rw [e] at r2
  have n := r3 A q M hA
  have h := s Y K (recoded K.φ A) U j M sp hU sharp (fun x => ⟨Common.Law.calls_mono (n x).1 hq, (n x).2⟩) hM tot
  rw [toModel_same (F := F) (F' := K.toFuns) rfl]
  exact ⟨(r2 (fun g B hg => (C.reads g B hg).verifies) A).trans h.1, h.2⟩
theorem secureInBytes_of (s : Secure) (r : Recoded) : SecureInBytes := own_form.imp fun _ own => ⟨own, secure_at s r own⟩
attribute [local irreducible] Common.Law.Calls toModel Streams.forging₈ hardness Streams.bound₈ chance in
theorem closedInBytes_of (s : Secure) (r : Recoded) : ClosedInBytes := own_form.imp fun φ own => ⟨own, by
  intro rc rt st ρ row l _ cut L C R Qa Qs Qr q M Y rate a qs tot P A U j hU hA F B x
  have sp := specified Centred.listSound Heavy.specifies row l cut (q := q + 2 ^ 17 * M + 2 ^ 20 * (2 * M)) (qM := 2 * (2 * M)) rate a qs tot
  obtain ⟨b, c⟩ := secure_at s r own Y P A U j q M sp hU (fun r _ x κ p j => by
    simp only [series, Y, Setup.listing, Fin.getElem_fin, Vector.getElem_ofFn]
    exact Fixed.Main.newtonSteps _ (sp.sized r) rc rt st x κ p j) hA le_rfl le_rfl tot
  exact ⟨b, fun t r => b.trans (bound_le (Γ := Y.G) row C x t a r (one_le_rate rate) rfl), c⟩⟩
theorem repliesInBytes_of (s : SameReplies) (r : Recoded) : RepliesInBytes := own_form.imp fun φ own => ⟨own, fun Y C R row ho hs g hg α A => by
  obtain ⟨K, rfl, e⟩ := bridge own C row
  have h := ((r Y K (fun g B => (C.X g B).verify) R row ho hs).1 g hg fun B => (C.reads g B hg).verifies).1 α A
  rw [e] at h
  refine Eq.trans ?_ (s Y K R row ho hs g hg α (recoded K.φ A))
  rw [h, played, PMF.map_bind]
  exact congrArg _ (funext fun d => by rw [PMF.map_comp]; rfl)⟩

theorem ex_vets (row : Y.ρ ∈ rows) (g : Y.Tables) (B : Order Y.G) : ∃ V, Vets g B V := by
  have small : ∀ ρ ∈ rows, ρ.N < 2 ^ 16 := by decide +kernel
  obtain ⟨X₀⟩ : Nonempty Outer := ⟨⟨default, default, default, default, default, default, default, default⟩⟩
  obtain ⟨k₀⟩ : Nonempty Public := ⟨((fun _ => 0, fun _ _ _ => 0), fun _ => 0)⟩
  obtain ⟨t, h⟩ := exists_fun (γ := Option Bool)
    (fun a : Root Y.G × FullClaim Y.G × Dig × Glaze.Game.Opened × Bytes => a.2.1.n / B.K < 2 ^ 16 ∧ a.2.1.size = B.row)
    (fun a => (statement (Y.numbers X₀ k₀ B) a.1 a.2.1 (str a.2.2.1) (leafList a.2.2.2.1), a.2.2.2.2))
    (fun a => some (decide (∃ p, fixed (argued g) (Argument.rebuilt (a.1.1, a.1.2.1, a.2.1.n / B.K) a.2.1.shown (narrow a.2.2.1) a.2.2.2.1 a.2.2.2.2) =
      .pure (some p) ∧ fixed (argued g) (p.check (a.1.1, a.1.2.1, a.2.1.n / B.K) a.2.1.shown (narrow a.2.2.1) a.2.2.2.1) = .pure True)))
    fun ⟨⟨id, i, root⟩, s, d, x, π⟩ ⟨⟨id', i', root'⟩, s', d', x', π'⟩ ha hb e => by
      obtain ⟨e, rfl⟩ := Prod.mk.inj e
      obtain ⟨rfl, rfl, sh, e1, e2⟩ := statement_same (G := Y.G) (small _ row) rfl ha.1 (ha.2.trans hb.2.symm) e
      obtain rfl := str_same e1
      obtain rfl := leafList_same e2
      have n : s.n = s'.n := congrArg (·.1) sh
      dsimp only
      rw [sh, n]
  refine ⟨fun st π => t (st, π), fun X k r s d x π => ?_⟩
  intro b hb _ hs _
  rw [statement_numbers _ X₀ k k₀]
  exact h (r, s, d, x, π) ⟨hb, hs⟩
theorem cratedMet : CratedMet := fun Y row ho => by
  obtain ⟨K⟩ := readable Y row ho
  choose V hV using ex_vets row
  let cutTo (y : Bytes) : Bytes := (K.φ.dec y).elim [] Argument.crateBytes
  refine ⟨⟨fun g B => { K.X g B with prove := fun st x r s s' => ((K.X g B).prove st x r s s').map (·.map cutTo), verify := V g B }, fun g B hg => ?_, ?_⟩⟩
  · have R := K.reads g B hg
    refine ⟨fun z => gives_same rfl rfl rfl (R.gives z), R.steers, R.views, R.commits, R.opens, fun k r s seed seed' m f radius o => ?_, hV g B⟩
    intro b x z a1 a2 a0 a3 a4 a5 a6 a7
    rw [statement_numbers _ (K.X g B) k k]
    dsimp only
    rw [R.proves k r s seed seed' m f radius o a1 a2 a0 a3 a4 a5 a6 a7, Option.map_some, Option.map_map]
    exact congrArg (fun w => some (o.map w)) (funext fun o => by simp only [cutTo, Function.comp, K.φ.back, Option.elim_some])
  · intro g B st x r s s' y hy
    dsimp only at hy
    revert hy
    rcases (K.X g B).prove st x r s s' with _ | _ | u <;> intro hy <;> cases hy
    simp only [cutTo]
    cases K.φ.dec u
    · exact Nat.two_pow_pos _
    · exact Argument.crate_short _

end Refine.Glaze.Play
