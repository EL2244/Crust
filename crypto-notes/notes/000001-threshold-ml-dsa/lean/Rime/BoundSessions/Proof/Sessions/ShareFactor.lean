import Rime.BoundSessions.Proof.Sessions.ShareApart
import Rime.BoundSessions.Proof.Sessions.ShareFactorVia
open Common.Hop Common.SmallRange
noncomputable section
namespace Rime.BoundSessions.Share.Fac
open Classical Function Shared.Games Common
open Rime.Masked (Wraps)
open Rime.BoundSessions.Share.Masked (Req)
variable {ρ : Row} {W : World ρ.n} {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type}

def other : Low ρ W → Bool | .s (.commit ..) | .pad .. => false | _ => true
abbrev Rest (ρ : Row) (W : World ρ.n) := {z : Low ρ W // other z}
def route (cm : Stem ρ × Seed → Prog Q R (Dig × Wraps ρ)) (rest : (z : Rest ρ W) → Prog Q R z.1.Ans) : (z : Low ρ W) → Prog Q R z.Ans
  | .s (.commit gid i sd) => cm ((gid, i), sd)
  | .pad .. => pure 0
  | .s (.handle a) => rest ⟨.s (.handle a), rfl⟩
  | .s (.token a b c d) => rest ⟨.s (.token a b c d), rfl⟩
  | .s (.nonce a b) => rest ⟨.s (.nonce a b), rfl⟩
  | .s (.coin a b c) => rest ⟨.s (.coin a b c), rfl⟩
  | .s (.mask a b) => rest ⟨.s (.mask a b), rfl⟩
  | .s (.session a b c d e h) => rest ⟨.s (.session a b c d e h), rfl⟩
  | .s (.challenges a b) => rest ⟨.s (.challenges a b), rfl⟩
  | .f y => rest ⟨.f y, rfl⟩
  | .tok n => rest ⟨.tok n, rfl⟩
  | .mk i j lab => rest ⟨.mk i j lab, rfl⟩
theorem route_via (cm) (rest : (z : Rest ρ W) → Prog Q R z.1.Ans) (r : (x : Q) → Prog Q' R' (R x)) :
    (fun z => (route cm rest z).via r) = route (fun x => (cm x).via r) fun z => (rest z).via r := by
  funext z
  rcases z with x | _ | _ | _ | _
  · cases x <;> rfl
  all_goals rfl
def readCm (b : Bool) (x : Stem ρ × Seed) : L ρ W (Dig × Wraps ρ) := reads call b (fun _ => none) (.commit x.1.1 x.1.2 x.2)
theorem each_via {j : ℕ} (r : (x : Q) → Prog Q' R' (R x)) (f : Fin j → Prog Q R α) : (each j f).via r = each j fun i => (f i).via r := by
  induction j with
  | zero => rfl
  | succ j ih => exact (Hop.via_bind r (f 0) _).trans (congrArg _ (funext fun _ => (Hop.via_bind r _ _).trans (by rw [ih]; rfl)))
theorem redrawn_route (b : Bool) : (redrawn (ρ := ρ) (W := W) false).via (route (readCm b) fun z => call z.1) = redrawn b := by
  unfold Sim.via redrawn
  congr 1
  · funext x K
    cases x with
    | commit gid i sd =>
      simp only [reads]
      cases K.cells ((gid, i), sd) with
      | none => exact Rule.bind_ret (readCm b ((gid, i), sd))
      | some v => rfl
    | _ => rfl
  · funext A st n
    refine congrArg (Prog.draw (nonces ρ)) (funext fun o => ?_)
    cases o <;> rfl
  · funext i S a lab v K
    refine (Hop.via_map _ _ _).trans (congrArg _ ((each_via _ _).trans (congrArg _ (funext fun j => ?_))))
    split_ifs <;> rfl
abbrev Pairs (ρ : Row) : Stem ρ × Seed → Type := fun _ => Dig × Wraps ρ
abbrev Rest.Ans : Rest ρ W → Type := fun z => z.1.Ans
def lifted : (z : Low ρ W) → Prog (Stem ρ × Seed ⊕ Rest ρ W) (Two (Pairs ρ) Rest.Ans) z.Ans :=
  route (fun x => call (Sum.inl x)) fun z => call (Sum.inr z)
variable (C' : PieceSet (Gs ρ W)) (weak : Bool)
def toFactor : Layer (Dealt.Input (Gs ρ W)) (Dealt.Call.Reply (T := Sg ρ W)) Dealt.Output Unit (Pairs ρ) Bool where
  σ := State ρ W
  Z := Rest ρ W
  V := Rest.Ans
  ν z := Low.law false z.1
  first _ := begin
  host x s := (answer C' (redrawn false) x s).via lifted
  last o s := (final (redrawn false) weak true o s).via lifted
theorem play_toFactor (B : Player ρ W) : play ((toFactor C' weak).first ()) (toFactor C' weak).host (toFactor C' weak).last B =
    (whole (redrawn false) C' weak true B).via lifted := (via_play lifted begin _ _ B).symm
theorem through (T : Tools) (B : Player ρ W) (b : Bool) {Zb : Type} {Vb : Zb → Type} (ν : (z : Zb) → PMF (Vb z))
    (g : (x : Stem ρ × Seed) → Prog Zb Vb (Dig × Wraps ρ)) (e : Zb ⊕ Rest ρ W → Low ρ W)
    (m : (z : Zb ⊕ Rest ρ W) → (e z).Ans → Two Vb Rest.Ans z) (he : Injective e)
    (hm : ∀ z, (Low.law false (e z)).map (m z) = laws ν (toFactor C' weak).ν z)
    (cm : ∀ x, ((call (R := Two (Pairs ρ) Rest.Ans) (Sum.inl x)).via (both g)).via (fun z => m z <$> call (e z)) = readCm b x)
    (rest : ∀ z, ((call (R := Two (Pairs ρ) Rest.Ans) (Sum.inr z)).via (both g)).via (fun z => m z <$> call (e z)) = call z.1) :
    (Hop.box ν () (fun x u => (·, u) <$> g x) fun _ => True).chance ((toFactor C' weak).run B) =
      (stored C' false (redrawn b) weak true).chance B := by
  have key := T.tables.1 _ _ _ (Two Vb Rest.Ans) _ _ (Low.law false) e m
    (((whole (redrawn false) C' weak true B).via lifted).via (both g)) he hm
  rw [box_route, play_toFactor, stored, chance_on]
  refine congrArg (fun p : PMF Bool => (p true).toReal) (key.symm.trans ?_)
  congr 1
  rw [via_via, via_via]
  have : (fun z => (lifted z).via fun y => (both g y).via fun z => m z <$> call (e z)) = route (readCm b) fun z => call z.1 := by
    unfold lifted
    rw [route_via]
    congr 1
    · funext x; rw [← cm, via_via]
    · funext z; rw [← rest, via_via]
  rw [this, whole_via, redrawn_route]; rfl
def before : Stem ρ × Seed ⊕ Rest ρ W → Low ρ W | .inl x => .s (.commit x.1.1 x.1.2 x.2) | .inr z => z.1
def behind : (Stem ρ × Seed ⊕ Stem ρ × Dig) ⊕ Rest ρ W → Low ρ W
  | .inl (.inl x) => .s (.commit x.1.1 x.1.2 x.2) | .inl (.inr x) => .pad x.1.1 x.1.2 x.2 | .inr z => z.1
theorem before_inj : Injective (before (ρ := ρ) (W := W)) := by
  rintro (⟨⟨a, b⟩, c⟩ | ⟨z, h⟩) (⟨⟨a', b'⟩, c'⟩ | ⟨z', h'⟩) e <;> simp only [before] at e
  · cases e; rfl
  · subst e; cases h'
  · subst e; cases h
  · subst e; rfl
theorem behind_inj : Injective (behind (ρ := ρ) (W := W)) := by
  rintro ((⟨⟨a, b⟩, c⟩ | ⟨⟨a, b⟩, c⟩) | ⟨z, h⟩) ((⟨⟨a', b'⟩, c'⟩ | ⟨⟨a', b'⟩, c'⟩) | ⟨z', h'⟩) e <;> simp only [behind] at e <;>
    first | (cases e; rfl) | (subst e; cases h') | (subst e; cases h) | cases e
theorem calls_lifted (c) (z : Low ρ W) : Law.Calls c (lifted z) (1 * true.toNat) := by
  rcases z with x | _ | _ | _ | _
  · cases x <;> exact calls_one _
  all_goals first | exact calls_one _ | exact calls_pure _
theorem card_dig : Fintype.card Dig = 2 ^ 512 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
theorem _root_.Rime.BoundSessions.Share.factors (T : Tools) : Share.Factors := fun ρ W C' weak B _ _ v N hv hN => by
  have pr : (toFactor C' weak).Profile isOra (fun _ => true) (max · 1) := fun x s o => by
    cases x with
    | s x =>
      refine ⟨(reads call false s.kept.cells x).via lifted, Hop.via_map _ _ _, fun k => ?_⟩
      cases x with
      | commit gid i sd =>
        simp only [reads]
        cases s.kept.cells ((gid, i), sd) with
        | none => exact ⟨rfl, le_max_left _ _, fun _ => trivial⟩
        | some v => trivial
      | _ => exact ⟨le_max_right _ _, fun _ => trivial⟩
    | f y => exact ⟨(call (Low.f y)).via lifted, Hop.via_map _ _ _, fun k => ⟨le_max_right _ _, fun _ => trivial⟩⟩
    | _ => cases o
  have own := (T.owns _ _ _ _ _ _ _ _ (toFactor C' weak) isOra (onBelow fun _ => true) B N hN).1 _ _ (steps_of _ (fun _ => calls_begin)
    (fun x s => Law.calls_mono (calls_via (calls_answer (few_redrawn false) C' x s) (calls_lifted _)) (one_mul _).le)
    fun a s => Law.calls_mono (calls_via (calls_final (few_redrawn false) weak true a s) (calls_lifted _)) (one_mul _).le)
  have h := T.factors _ _ Dig (fun _ : Stem ρ => Wraps ρ) Prod.fst ((toFactor C' weak).run B) _ (2 ^ 512) false (Nat.two_pow_pos _)
    card_dig.ge ((T.passes _ _ _ _ _ _ _ _ _ _ _ _ pr).1
      ⟨⟨⟨0, 0, 0, none, none, fun _ => none, false, none, fun _ => ⟨none, none⟩, []⟩, fun _ => ⟨none, none⟩, .empty⟩⟩ B v _ own hv)
  have e0 := through C' weak T B false (fun _ => unif _) call before (fun | .inl _, v => v | .inr _, v => v) before_inj
    (fun | .inl _ => PMF.map_id _ | .inr _ => PMF.map_id _) (fun _ => rfl) fun _ => rfl
  have e1 := through C' weak T B true (Vb := Cell (Stem ρ × Seed) Dig fun _ : Stem ρ => Wraps ρ)
    (fun | .inl _ => unif Dig | .inr _ => unif (Wraps ρ)) (factored Prod.fst) behind
    (fun | .inl (.inl _), v => v.1 | .inl (.inr _), v => v | .inr _, v => v) behind_inj
    (fun | .inl (.inl _) => unif_fst | .inl (.inr _) => PMF.map_id _ | .inr _ => PMF.map_id _) (fun _ => rfl) fun _ => rfl
  have f0 : (factoring Dig (fun _ : Stem ρ => Wraps ρ) Prod.fst false).chance ((toFactor C' weak).run B) = _ := e0
  have f1 : (factoring Dig (fun _ : Stem ρ => Wraps ρ) Prod.fst true).chance ((toFactor C' weak).run B) =
      (stored C' false (redrawn true) weak true).chance B := by
    refine Eq.trans ?_ e1
    simp only [factoring]
    congr 2
    funext z; cases z <;> rfl
  simp only [Gains.under, max_self, zero_add, one_mul, Bool.not_false, f0, f1] at h
  beta_reduce
  unfold mine
  generalize 2 ^ 512 = M at h ⊢
  exact h
end Rime.BoundSessions.Share.Fac
