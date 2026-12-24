import Refine.Glaze.Proof.Pairs.Run
import Refine.Glaze.Proof.Pairs.Guess
import Refine.Glaze.Proof.Bytes.World
/-! # The game with the keys of honest pairs as names -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open Names (Naming)
variable {Y : Setup} {α β : Type}

abbrev KeyTable (Y : Setup) := Party Y.ρ → Party Y.ρ → B32
/-- A name for the key of a pair. -/
def nameOf (x : Party Y.ρ × Party Y.ρ) : B32 := fun e => .ofNat 256 (if e = 0 then x.1.val else x.2.val)
theorem nameOf_inj (hN : Y.ρ.N ≤ 20) : Injective (nameOf (Y := Y)) := fun x y e => by
  have a := congrArg Fin.val (congrFun e 0)
  have b := congrArg Fin.val (congrFun e 1)
  have := x.1.isLt; have := x.2.isLt; have := y.1.isLt; have := y.2.isLt
  simp only [nameOf, if_true, Fin.val_ofNat, show ¬ (1 : Fin 32) = 0 by decide, if_false] at a b
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
def keyOfName (K : KeyTable Y) : B32 → B32 := extend nameOf (fun x => K x.1 x.2) 0
def HonestName (Y : Setup) (d : B32) : Prop := ∃ i ∉ Y.C, ∃ l ∉ Y.C, nameOf (Y := Y) (i, l) = d
def Hon (z : Y.Point) : Prop := ∃ d ∈ keyAt z, HonestName Y d
/-- The point with its key replaced. -/
def rekey (r : B32 → B32) : Naming (Streams.Hashes₅ Y.N) (Streams.Hashes₅ Y.N)
  | .inl (.inr (.inl (.inl (.mask k ct n)))) => ⟨.inl (.inr (.inl (.inl (.mask (r k) ct n)))), fun v => v⟩
  | .inl (.inr (.inl (.inr (.pads k id a b n)))) => ⟨.inl (.inr (.inl (.inr (.pads (r k) id a b n)))), fun v => v⟩
  | .inl (.inr (.inl (.inr (.checkPad k id v a b)))) => ⟨.inl (.inr (.inl (.inr (.checkPad (r k) id v a b)))), fun v => v⟩
  | z => ⟨z, fun v => v⟩
theorem rekey_plain (r) {z : Y.Point} (h : keyed z = false) : rekey r z = ⟨z, fun v => v⟩ := by
  unfold rekey; split <;> first | rfl | cases h
theorem key_cases (z : Y.Point) : keyed z = false ∨ (∃ k ct n, z = .inl (.inr (.inl (.inl (.mask k ct n))))) ∨
    (∃ k id a b n, z = .inl (.inr (.inl (.inr (.pads k id a b n))))) ∨ ∃ k id v a b, z = .inl (.inr (.inl (.inr (.checkPad k id v a b)))) := by
  unfold keyed keyAt
  split
  exacts [.inr (.inl ⟨_, _, _, rfl⟩), .inr (.inr (.inl ⟨_, _, _, _, _, rfl⟩)), .inr (.inr (.inr ⟨_, _, _, _, _, rfl⟩)), .inl rfl]
theorem rekey_key (r) (z : Y.Point) : keyAt (rekey r z).1 = (keyAt z).map r := by
  rcases key_cases z with h | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> try rfl
  rw [rekey_plain r h, Option.not_isSome_iff_eq_none.1 (Bool.eq_false_iff.1 h)]; rfl
theorem rekey_congr {r r' : B32 → B32} {z : Y.Point} (h : ∀ d ∈ keyAt z, r d = r' d) : rekey r z = rekey r' z := by
  unfold rekey; split <;> first | rfl | rw [h _ rfl]
theorem rekey_law (r) (z : Y.Point) : biased z = (biased (rekey r z).1).map (rekey r z).2 := by
  rcases key_cases z with h | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> try exact (PMF.map_id _).symm
  rw [rekey_plain r h]; exact (PMF.map_id _).symm
theorem rekey_mask (r) (z : Y.Point) : atMask (rekey r z).1 = atMask z := by unfold rekey; split <;> rfl
theorem rekey_inj {r} {z z' : Y.Point} (e : (rekey r z).1 = (rekey r z').1) (k : keyAt z = keyAt z') : z = z' := by
  have back (z : Y.Point) : (rekey (fun _ => (keyAt z).getD 0) (rekey r z).1).1 = z := by
    rcases key_cases z with h | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> try rfl
    rw [rekey_plain r h, rekey_plain _ h]
  rw [← back z, e, k, back]

abbrev Named (Y : Setup) := Y.Point ⊕ {z : Y.Point // Hon z}
abbrev Named.Ans (Y : Setup) : Named Y → Type := Two (Streams.Hashes₅ Y.N) fun z => Streams.Hashes₅ Y.N z.1
abbrev Split (Y : Setup) : Y.Point ⊕ MaskAt → Type := Two (Streams.Hashes₅ Y.N) fun _ => Response
variable (K : KeyTable Y)
/-- Honest code calls a point under the name of an honest pair as it is, and each other point under its key. -/
def tagged : Naming (Streams.Hashes₅ Y.N) (Named.Ans Y) := fun z =>
  if h : Hon z then ⟨.inr ⟨z, h⟩, fun v => v⟩ else ⟨.inl (rekey (keyOfName K) z).1, (rekey (keyOfName K) z).2⟩
theorem tagged_hon {z : Y.Point} (h : Hon z) : tagged K z = ⟨.inr ⟨z, h⟩, fun v => v⟩ := dif_pos h
theorem tagged_not {z : Y.Point} (h : ¬ Hon z) : tagged K z = ⟨.inl (rekey (keyOfName K) z).1, (rekey (keyOfName K) z).2⟩ := dif_neg h
/-- One table for all, as in the game. -/
def joint : Naming (Named.Ans Y) (Streams.Hashes₅ Y.N) | .inl z => ⟨z, fun v => v⟩ | .inr z => rekey (keyOfName K) z.1
def aparted : Naming (Streams.Hashes₅ Y.N) (Split Y)
  | .inl (.inr (.inl (.inl (.mask k ct n)))) => ⟨.inr (k, ct, n), fun v => v⟩
  | z => ⟨.inl z, fun v => v⟩
/-- The masks that the adversary can name stand in a second table. -/
def twoTables : Naming (Named.Ans Y) (Split Y)
  | .inl z => aparted z
  | .inr z => ⟨.inl (rekey (keyOfName K) z.1).1, (rekey (keyOfName K) z.1).2⟩
def hostNamed : (x : Common.Threshold.Move Y.S) → Config Y.S → Prog (Named Y) (Named.Ans Y) (x.Reply × Config Y.S)
  | .oracle z, c => (·, c) <$> call (R := Named.Ans Y) (.inl z)
  | .step i run x, c => (Y.model.answer (.step i run x) c).via (tagged K).run
  | .corrupt i, c => (Y.model.answer (.corrupt i) c).via (tagged K).run
  | .ideal w x, c => (Y.model.answer (.ideal w x) c).via (tagged K).run
variable (a : Common.Rho × Common.Mat) (d : Deal Y.ρ)
def dealtAt (K : KeyTable Y) : (Public × Pair) × (Party Y.ρ → Y.S.State) × Ideal Y.G := let k : Public := (a, Common.image a.2 d.secret)
  ((k, d.estimate ∅), fun i => (((dealt (Γ := Y.G) k d K i, fun _ => none), 0, fun _ => none), {}), {})
def opens₇ (K : KeyTable Y) : Config Y.S := ⟨⟨(dealtAt a d K).1, Y.C.toList.map .corrupt⟩, (dealtAt a d K).2.1, (dealtAt a d K).2.2⟩
variable (B : Adversary Y.S (Forgery (types Y.G)))
def realGame : OnPoints Y Prop :=
  (B (inputOf (S := Y.S) Y.C (dealtAt a d K))).serve Y.model.answer (opens₇ a d K) >>= fun r => Y.model.unapproved 0 r.1 r.2
def namedGame : Prog (Named Y) (Named.Ans Y) Prop :=
  (B (inputOf (S := Y.S) Y.C (dealtAt a d K))).serve (hostNamed K) (opens₇ a d (curry nameOf)) >>= fun r => (Y.model.unapproved 0 r.1 r.2).via (tagged K).run
theorem lazy_game (ν) : Common.lazy ν (Y.model.game Y.C (Y.model.unapproved 0) B) (fun _ => none) = (Common.unif _).bind fun a =>
    (Common.given (deal Y.ρ) Y.Δ.pass).bind fun d => (Common.unif (KeyTable Y)).bind fun K => Common.lazy ν (realGame K a d B) fun _ => none := by
  rw [game_eq]; rfl

theorem fixed_named {C Z : Type} {W : C → Type} {V : Z → Type} (f : Naming W V) (g : (z : Z) → V z) (p : Prog C W α) :
    fixed g (p.via f.run) = fixed (fun c => (f c).2 (g (f c).1)) p := fixed_through (fun _ => rfl) p
theorem fixed_namedGame (u : (c : Named Y) → Named.Ans Y c) : fixed u (namedGame K a d B) =
    (lawWith (plainly (fun z => (tagged K z).2 (u (tagged K z).1)) fun z => u (.inl z)) (B (inputOf (S := Y.S) Y.C (dealtAt a d K)))
      (opens₇ a d (curry nameOf))).bind fun z => fixed (fun z => (tagged K z).2 (u (tagged K z).1)) (Y.model.unapproved 0 z.1 z.2) := by
  rw [namedGame, fix_bind, Common.fixed_serve]
  simp only [fixed_named]
  congr 2
  funext x c
  cases x <;> first | exact fixed_named .. | rfl
variable {K}
theorem paired_start : Paired (fun i l => nameOf (min i l, max i l)) (fun i l => K (min i l) (max i l)) (fun _ _ => ∅, fun _ _ _ => 0)
    (opens₇ a d K) (opens₇ a d (curry nameOf)) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, funext fun i => propext (by simp [opens₇, Log.Corrupt]), rfl, fun _ _ => ⟨rfl, rfl, nofun⟩⟩
theorem key_name (hN : Y.ρ.N ≤ 20) (x) : keyOfName K (nameOf x) = K x.1 x.2 := (nameOf_inj hN).extend_apply ..
theorem twin_of (hN : Y.ρ.N ≤ 20) {g g' : Y.Tables} (h : ∀ z, atMask z = false → g z = (rekey (keyOfName K) z).2 (g' (rekey (keyOfName K) z).1)) (i) :
    Twin g g' (fun l => nameOf (min i l, max i l)) fun l => K (min i l) (max i l) :=
  ⟨fun z hz => by rw [h z (by unfold atMask; split <;> first | rfl | cases hz), rekey_plain _ hz],
    fun _ _ _ _ _ => by rw [h _ rfl, ← key_name (K := K) hN (min i _, max i _)]; rfl, fun _ _ _ _ _ => by rw [h _ rfl, ← key_name (K := K) hN (min i _, max i _)]; rfl⟩
/-- The game is the named game on one table. -/
theorem real_joint (hN : Y.ρ.N ≤ 20) (g : Y.Tables) : fixed g (realGame K a d B) = fixed g ((namedGame K a d B).via (joint K).run) := by
  have e (z) : (tagged K z).2 ((joint K (tagged K z).1).2 (g (joint K (tagged K z).1).1)) = (rekey (keyOfName K) z).2 (g (rekey (keyOfName K) z).1) := by
    by_cases h : Hon z
    · rw [tagged_hon K h]; rfl
    · rw [tagged_not K h]; rfl
  rw [fixed_named, fixed_namedGame, ← whole_run (g' := g) (corr := fun _ _ _ => 0) _ hN (fun i _ => twin_of hN (fun z _ => e z) i) (fun _ => by rw [e]; rfl)
    (fun t i _ l x _ => .inl ?_) _ _ _ _ (paired_start a d), realGame, fix_bind, Common.fixed_serve]
  · generalize (B _) = p
    generalize ((fun _ _ => ∅, fun _ _ _ => 0) : Marks Y) = t
    generalize opens₇ a d K = c
    induction p generalizing t c with
    | ret _ => exact (PMF.pure_bind _ _).trans (PMF.pure_bind (_, t, c) fun z => fixed g (Y.model.unapproved 0 z.1 z.2.2)).symm
    | draw l k ih => rw [lawWith, lawWith, PMF.bind_bind, PMF.bind_bind]; exact congrArg _ (funext fun b => ih b t c)
    | ask x k ih =>
      have : ∃ T : x.Reply → Marks Y, mended g (fun z => g z) (fun _ _ _ => 0) x (t, c) = (fixed g (Y.model.answer x c)).map fun r => (r.1, T r.1, r.2) := by
        rcases x with z | ⟨i, run, x⟩ | _ | _
        · refine ⟨fun _ => t, ?_⟩
          show PMF.pure _ = PMF.map _ (PMF.pure (g z, c))
          rw [PMF.pure_map]
        · exact ⟨fun y => y.elim t fun y => Marks.after t i (x.map id (·.1)) y.1.1, by simp only [mended, shifted_zero, Option.map_id']⟩
        all_goals exact ⟨fun _ => t, rfl⟩
      obtain ⟨T, hT⟩ := this
      rw [lawWith, lawWith, PMF.bind_bind, PMF.bind_bind]
      refine Eq.trans ?_ (congrArg (PMF.bind · _) hT).symm
      rw [PMF.bind_map]
      exact congrArg _ (funext fun r => ih ..)
  · rw [add_zero]
    unfold gap
    split
    · cases provedAt l _ _
      · rfl
      · exact Finset.sum_eq_zero fun j _ => by
          beta_reduce
          rw [maskIn, maskIn, e, ← key_name (K := K) hN (min i j, max i j)]
          exact (ite_congr rfl (fun _ => sub_self _) fun _ => (congrArg _ (sub_self _)).trans neg_zero).trans (ite_self _)
    · rfl

end Refine.Glaze.Play
