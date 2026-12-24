import Rime.Mldsa87.Proof.Stamped.FactorVia
import Rime.Mldsa87.Proof.Stamped.SplitBase
open Common.Hop Common.SmallRange
noncomputable section
namespace Rime.Mldsa87.Share.Cnt
open Classical Function Shared.Games Common
open Rime.Mldsa87.Stamped (Req Batch)
variable {ρ : Row} {W : World ρ.n} {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type}

def other : Low ρ W → Bool | .s (.commit ..) | .pad .. => false | _ => true
abbrev Rest (ρ : Row) (W : World ρ.n) := {z : Low ρ W // other z}
def route (cm : Stem ρ × Seed → Prog Q R (Dig × Dig)) (rest : (z : Rest ρ W) → Prog Q R z.1.Ans) : (z : Low ρ W) → Prog Q R z.Ans
  | .s (.commit gid i sd) => cm ((gid, i), sd)
  | .pad .. => pure 0
  | .s (.handle a) => rest ⟨.s (.handle a), rfl⟩
  | .s (.token a b c d e) => rest ⟨.s (.token a b c d e), rfl⟩
  | .s (.nonce a b) => rest ⟨.s (.nonce a b), rfl⟩
  | .s (.stamp a b c d e) => rest ⟨.s (.stamp a b c d e), rfl⟩
  | .s (.session a b) => rest ⟨.s (.session a b), rfl⟩
  | .s (.digits a b c) => rest ⟨.s (.digits a b c), rfl⟩
  | .s (.offset a b c) => rest ⟨.s (.offset a b c), rfl⟩
  | .s (.challenges a b) => rest ⟨.s (.challenges a b), rfl⟩
  | .s (.coin a b c) => rest ⟨.s (.coin a b c), rfl⟩
  | .s (.mask a b) => rest ⟨.s (.mask a b), rfl⟩
  | .f y => rest ⟨.f y, rfl⟩
  | .tok n => rest ⟨.tok n, rfl⟩
  | .mk i j lab => rest ⟨.mk i j lab, rfl⟩
  | .dig n => rest ⟨.dig n, rfl⟩
  | .mu n y => rest ⟨.mu n y, rfl⟩
  | .ct n mu => rest ⟨.ct n mu, rfl⟩
  | .digits n mu k => rest ⟨.digits n mu k, rfl⟩
  | .offset n mu k => rest ⟨.offset n mu k, rfl⟩
  | .gm h => rest ⟨.gm h, rfl⟩
theorem route_via (cm) (rest : (z : Rest ρ W) → Prog Q R z.1.Ans) (r : (x : Q) → Prog Q' R' (R x)) :
    (fun z => (route cm rest z).via r) = route (fun x => (cm x).via r) fun z => (rest z).via r := by
  funext z
  rcases z with x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  · cases x <;> rfl
  all_goals rfl
def readCm (b : Bool) (x : Stem ρ × Seed) : L ρ W (Dig × Dig) := reads call b false .empty (.commit x.1.1 x.1.2 x.2)
theorem each_via {j : ℕ} (r : (x : Q) → Prog Q' R' (R x)) (f : Fin j → Prog Q R α) : (each j f).via r = each j fun i => (f i).via r := by
  induction j with
  | zero => rfl
  | succ j ih => exact (Hop.via_bind r (f 0) _).trans (congrArg _ (funext fun _ => (Hop.via_bind r _ _).trans (by rw [ih]; rfl)))
theorem moved_route (b : Bool) : (moved (ρ := ρ) (W := W) false).via (route (readCm b) fun z => call z.1) = moved b := by
  unfold Sim.via moved
  congr 1
  · funext K x
    cases x with
    | commit gid i sd =>
      simp only [reads]
      cases K.cells ((gid, i), sd) with
      | none => exact Rule.bind_ret (readCm b ((gid, i), sd))
      | some v => rfl
    | stamp gid S cms total pads =>
      simp only [reads]
      cases K.stamps _ <;> rfl
    | _ => rfl
  · funext i S a lab v K
    refine (Hop.via_map _ _ _).trans (congrArg _ ((each_via _ _).trans (congrArg _ (funext fun j => ?_))))
    split_ifs <;> rfl
abbrev Pairs (ρ : Row) : Stem ρ × Seed → Type := fun _ => Dig × Dig
abbrev Rest.Ans : Rest ρ W → Type := fun z => z.1.Ans
def lifted : (z : Low ρ W) → Prog (Stem ρ × Seed ⊕ Rest ρ W) (Two (Pairs ρ) Rest.Ans) z.Ans :=
  route (fun x => call (Sum.inl x)) fun z => call (Sum.inr z)
variable (C' : PieceSet (Gs ρ W))
def toFactor : Layer (Dealt.Input (Gs ρ W)) (Dealt.Call.Reply (T := Sg ρ W)) Dealt.Output Unit (Pairs ρ) Bool where
  σ := State ρ W
  Z := Rest ρ W
  V := Rest.Ans
  ν z := Low.law false z.1
  first _ := begin
  host x s := (answer C' (moved false) x s).via lifted
  last o s := (final (moved false) false o s).via lifted
theorem play_toFactor (B : Player ρ W) : play ((toFactor C').first ()) (toFactor C').host (toFactor C').last B =
    (whole (moved false) C' false B).via lifted := (via_play lifted begin _ _ B).symm
theorem through (T : Tools) (B : Player ρ W) (b : Bool) {Zb : Type} {Vb : Zb → Type} (ν : (z : Zb) → PMF (Vb z))
    (g : (x : Stem ρ × Seed) → Prog Zb Vb (Dig × Dig)) (e : Zb ⊕ Rest ρ W → Low ρ W)
    (m : (z : Zb ⊕ Rest ρ W) → (e z).Ans → Two Vb Rest.Ans z) (he : Injective e)
    (hm : ∀ z, (Low.law false (e z)).map (m z) = laws ν (toFactor C').ν z)
    (cm : ∀ x, ((call (R := Two (Pairs ρ) Rest.Ans) (Sum.inl x)).via (both g)).via (fun z => m z <$> call (e z)) = readCm b x)
    (rest : ∀ z, ((call (R := Two (Pairs ρ) Rest.Ans) (Sum.inr z)).via (both g)).via (fun z => m z <$> call (e z)) = call z.1) :
    (Hop.box ν () (fun x u => (·, u) <$> g x) fun _ => True).chance ((toFactor C').run B) =
      (stored C' false (moved b) false).chance B := by
  have key := T.tables.1 _ _ _ (Two Vb Rest.Ans) _ _ (Low.law false) e m
    (((whole (moved false) C' false B).via lifted).via (both g)) he hm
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
  rw [this, whole_via, moved_route]; rfl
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
  rcases z with x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  · cases x <;> exact calls_one _
  all_goals first | exact calls_one _ | exact calls_pure _
theorem card_dig : Fintype.card Dig = 2 ^ 512 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
theorem _root_.Rime.Mldsa87.Share.factors (T : Tools) : Share.Factors := fun ρ W C' B _ v N hv hN => by
  have pr : (toFactor C').Profile isOra (fun _ => true) (max · 1) := fun x s o => by
    cases x with
    | s x =>
      refine ⟨(reads call false false s.kept.book x).via lifted, Hop.via_map _ _ _, fun k => ?_⟩
      cases x with
      | commit gid i sd =>
        simp only [reads]
        cases s.kept.book.cells ((gid, i), sd) with
        | none => exact ⟨rfl, le_max_left _ _, fun _ => trivial⟩
        | some v => trivial
      | stamp gid S cms total pads =>
        simp only [reads]
        cases s.kept.book.stamps _ with
        | none => exact ⟨le_max_right _ _, fun _ => trivial⟩
        | some v => trivial
      | _ => exact ⟨le_max_right _ _, fun _ => trivial⟩
    | f y => exact ⟨(call (Low.f y)).via lifted, Hop.via_map _ _ _, fun k => ⟨le_max_right _ _, fun _ => trivial⟩⟩
    | _ => cases o
  have own := (T.owns _ _ _ _ _ _ _ _ (toFactor C') isOra (onBelow fun _ => true) B N hN).1 _ _ (steps_of _ (fun _ => calls_begin)
    (fun x s => Law.calls_mono (calls_via (calls_answer (few_moved false) C' x s) (calls_lifted _)) (one_mul _).le)
    fun a s => Law.calls_mono (calls_via (calls_final (few_moved false) false a s) (calls_lifted _)) (one_mul _).le)
  have h := T.factors _ _ Dig (fun _ : Stem ρ => Dig) Prod.fst ((toFactor C').run B) _ (2 ^ 512) false (Nat.two_pow_pos _)
    card_dig.ge ((T.passes _ _ _ _ _ _ _ _ _ _ _ _ pr).1
      ⟨⟨⟨0, 0, 0, none, none, fun _ => none, false, none, fun _ => ⟨none, none⟩, []⟩, fun _ => ⟨none, none⟩, .empty⟩⟩ B v _ own hv)
  have e0 := through C' T B false (fun _ => unif _) call before (fun | .inl _, v => v | .inr _, v => v) before_inj
    (fun | .inl _ => PMF.map_id _ | .inr _ => PMF.map_id _) (fun _ => rfl) fun _ => rfl
  have e1 := through C' T B true (Vb := Cell (Stem ρ × Seed) Dig fun _ : Stem ρ => Dig)
    (fun | .inl _ => unif Dig | .inr _ => unif (Dig)) (factored Prod.fst) behind
    (fun | .inl (.inl _), v => v.1 | .inl (.inr _), v => v | .inr _, v => v) behind_inj
    (fun | .inl (.inl _) => unif_fst | .inl (.inr _) => PMF.map_id _ | .inr _ => PMF.map_id _) (fun _ => rfl) fun _ => rfl
  have f0 : (factoring Dig (fun _ : Stem ρ => Dig) Prod.fst false).chance ((toFactor C').run B) = _ := e0
  have f1 : (factoring Dig (fun _ : Stem ρ => Dig) Prod.fst true).chance ((toFactor C').run B) =
      (stored C' false (moved true) false).chance B := by
    refine Eq.trans ?_ e1
    simp only [factoring]
    congr 2
    funext z; cases z <;> rfl
  simp only [Gains.under, max_self, zero_add, one_mul, Bool.not_false, f0, f1] at h
  beta_reduce
  unfold mine
  generalize 2 ^ 512 = M at h ⊢
  exact h
end Rime.Mldsa87.Share.Cnt
