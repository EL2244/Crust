import Flurry.Proof.RebaseOra
import Flurry.Proof.Base
import Common.Basic
import Common.MLDSA
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # Rebase, part 2: acts that read neither the shares, nor base, nor the functions on keep -/
noncomputable section
open Common
namespace Flurry.Rebase
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α β : Type}

/-- The state with other shares, other values of base and another list of kept inputs. -/
def alter (K : Mid G) (F b : ℕ → Share) (l : List (Party G × Bytes × Vouch G × (Party G → Dig) × Share)) : Mid G :=
  { K with F := F, base := b, kept := l }
/-- The two oracles differ at keep alone. -/
def Agree (g g' : Ora G) : Prop := ∀ z, ¬ IsKeep z → g' z = g z
abbrev Run (G : Setting) := StateT (Mid G) (Prog (Bytes ⊕ Own G) (Plain G))
/-- The program neither reads nor writes the three fields, and calls no function on keep. -/
def Blind (p : Run G α) : Prop := ∀ g g' : Ora G, Agree g g' → ∀ K F b l,
  Common.fixed g' (p (alter K F b l)) = (Common.fixed g (p K)).map fun r => (r.1, alter r.2 F b l)
theorem Blind.pure (a : α) : Blind (pure a : Run G α) := fun _ _ _ K F b l =>
  (PMF.pure_map (fun r : α × Mid G => (r.1, alter r.2 F b l)) (a, K)).symm
theorem Blind.bind {p : Run G α} {f : α → Run G β} (hp : Blind p) (hf : ∀ a, Blind (f a)) : Blind (p >>= f) := by
  intro g g' h K F b l
  change Common.fixed g' (p _ >>= fun r => f r.1 r.2) = (Common.fixed g (p K >>= fun r => f r.1 r.2)).map _
  rw [fx_bind, fx_bind, hp g g' h, PMF.bind_map, PMF.map_bind]
  exact congrArg _ (funext fun r => hf r.1 g g' h r.2 F b l)
variable (A : Mat)
theorem blind_fips (y : Bytes) : Blind ((hiddenKeys (G := G) A).callH y) := by
  intro g g' h K F b l
  change Common.fixed g' (_ <$> call (Sum.inl y)) = (Common.fixed g (_ <$> call (Sum.inl y))).map _
  rw [fx_map, fx_map, fx_call, fx_call, h _ id, PMF.pure_map, PMF.pure_map, PMF.pure_map]; rfl
theorem blind_muOf (pk msg : Bytes) : Blind (muOf (hiddenKeys (G := G) A).callH pk msg) :=
  (blind_fips A _).bind fun _ => (blind_fips A _).bind fun _ => .pure _
theorem blind_recompute (k : PK) (msg : Bytes) (s : Sig) : Blind (recompute (hiddenKeys (G := G) A).callH k msg s) :=
  Blind.bind ((blind_fips A _).bind fun _ => (blind_fips A _).bind fun _ => .pure _) fun _ =>
    (blind_fips A _).bind fun _ => .pure _
theorem blind_verify (k : PK) (msg : Bytes) (s : Sig) : Blind (verify (hiddenKeys (G := G) A).callH k msg s) :=
  (blind_recompute A k msg s).bind fun _ => (blind_fips A _).bind fun _ => .pure _

/-- The same for acts. -/
def ABlind (p : MidAct G α) : Prop := Blind p.run
variable {A}
theorem ABlind.pure (a : α) : ABlind (pure a : MidAct G α) := Blind.pure _
theorem ABlind.need (o : Option α) : ABlind (need o : MidAct G α) := Blind.pure _
theorem ABlind.bind {p : MidAct G α} {f : α → MidAct G β} (hp : ABlind p) (hf : ∀ a, ABlind (f a)) : ABlind (p >>= f) := by
  intro g g' h K F b l
  rw [act_run_bind, act_run_bind, fx_bind, fx_bind, hp g g' h, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun r => ?_)
  rcases r with ⟨_ | a, K'⟩
  · exact Blind.pure (G := G) (none : Option β) g g' h K' F b l
  · exact hf a g g' h K' F b l
theorem ABlind.map {p : MidAct G α} (hp : ABlind p) (f : α → β) : ABlind (f <$> p) := by
  rw [map_eq_pure_bind]; exact hp.bind fun _ => .pure _
theorem ABlind.ite (c : Prop) [Decidable c] {p p' : MidAct G α} (h : ABlind p) (h' : ABlind p') :
    ABlind (if c then p else p') := by split <;> assumption
theorem ABlind.up {p : Prog (Bytes ⊕ Own G) (Plain G) α} (hp : ∀ g g' : Ora G, Agree g g' → Common.fixed g' p = Common.fixed g p) :
    ABlind (up p : MidAct G α) := by
  intro g g' h K F b l
  rw [up_run, up_run, fx_map, fx_map, hp g g' h, PMF.map_comp]; rfl
theorem ABlind.sample (p : PMF α) : ABlind (Flurry.up (sample p) : MidAct G α) := .up fun _ _ _ => by simp
theorem ABlind.own (x : Own G) (hx : ¬ IsKeep (.inr x)) : ABlind (Flurry.up (own x) : MidAct G x.Ans) :=
  .up fun _ _ h => congrArg PMF.pure (h _ hx)
theorem ABlind.modify {f : Mid G → Mid G} (hf : ∀ K F b l, f (alter K F b l) = alter (f K) F b l) :
    ABlind (modify f : MidAct G PUnit) := by
  intro g g' _ K F b l
  rw [modify_run, modify_run, hf, fx_pure, fx_pure, PMF.pure_map]
theorem ABlind.read {f : Mid G → α} (hf : ∀ K F b l, f (alter K F b l) = f K) :
    ABlind (do Pure.pure (f (← get)) : MidAct G α) := by
  intro g g' _ K F b l
  simp only [act_run_bind, get_run, pure_bind, act_run_pure, fx_pure, PMF.pure_map, hf]
theorem ABlind.lift {p : Run G α} (hp : Blind p) : ABlind (liftM p : MidAct G α) := by
  intro g g' h K F b l
  rw [lift_run, lift_run, fx_map, fx_map, hp g g' h, PMF.map_comp, PMF.map_comp]; rfl
theorem ABlind.each {n : ℕ} {f : Fin n → MidAct G α} (h : ∀ i, ABlind (f i)) : ABlind (each n f) := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => .pure _
theorem ablind_H (x : GIn G) : ABlind ((hiddenKeys A).callG x) := by
  intro g g' h K F b l
  change Common.fixed g' (_ <$> own (.g x)) = (Common.fixed g (_ <$> own (.g x))).map _
  rw [fx_map, fx_map, own, fx_call, fx_call, h _ id, PMF.pure_map, PMF.pure_map, PMF.pure_map]
  cases mark x (g (.inr (.g x))) <;> rfl
/-- The input is not one of keep. -/
def Other : Paired G → Prop | .keep .. => False | _ => True
theorem ablind_byPair (m : Mem G) (i j : Party G) (x : Paired G) (hx : Other x) : ABlind (byPair m i j x) := by
  refine .up fun g g' h => ?_
  split
  · exact congrArg PMF.pure (h _ id)
  · exact congrArg PMF.pure (h _ (by cases x <;> first | exact id | exact hx.elim))
theorem ablind_pads (S : Finset (Party G)) (st : Party G → Label G) (sd : Party G → Seed) (d : Party G → Dig) :
    ABlind ((hiddenKeys A).pads S st sd d) :=
  .each fun _ => .ite _ ((ablind_H _).bind fun _ => (ABlind.need _).bind fun _ => .pure _) (.pure _)
theorem ablind_spins (ct : Request G) : ABlind ((hiddenKeys A).spins ct) := (ablind_H _).map _
theorem ablind_shut (m : Mem G) (st : Label G) (x : Pair) (v : Cover) : ABlind (shut m st x v) :=
  (ABlind.sample _).bind fun _ => (ABlind.own _ id).bind fun _ => (ABlind.modify fun _ _ _ _ => rfl).bind fun _ => .pure _
theorem ablind_offer (m : Mem G) (grp : Bytes) (i : Party G) : ABlind ((hiddenKeys A).offer m grp i) :=
  (ABlind.sample _).bind fun _ => (ablind_shut _ _ _ _).bind fun _ =>
    (ABlind.each fun j => ablind_byPair m i j (.deal grp i j _) trivial).bind fun _ => .pure _
theorem ablind_commit (m : Mem G) (k : Key G) : ABlind ((hiddenKeys A).commit m k) :=
  (ABlind.sample _).bind fun _ => ablind_shut _ _ _ _
theorem ablind_seed (n : ℕ) : ABlind (do Pure.pure ((← get).seed n) : MidAct G Seed) :=
  ABlind.read (f := fun K => K.seed n) fun _ _ _ _ => rfl
theorem ablind_masks (m : Mem G) (k : Key G) (J : Finset (Party G)) (β : Dig) : ABlind (masksBy byPair m k J β) :=
  .each fun _ => .ite _ (ablind_byPair _ _ _ _ trivial) (.pure _)

/-! ## Acts with no draw, at a fixed oracle -/
/-- The value of byPair at a fixed oracle. -/
def value (g : Ora G) (m : Mem G) (i j : Party G) (x : Paired G) : x.Ans :=
  if j ∈ G.C then g (.inr (.g (.pair (m.named i j) x))) else g (.inr (.hidden (min i j) (max i j) x))
theorem fx_byPair (g : Ora G) (m : Mem G) (i j : Party G) (x : Paired G) (K : Mid G) :
    Common.fixed g ((byPair m i j x : MidAct G x.Ans).run K) = PMF.pure (some (value g m i j x), K) := by
  rw [byPair, up_run, fx_map, value]
  split <;> exact PMF.pure_map _ _
theorem fx_each (g : Ora G) {n : ℕ} (f : Fin n → MidAct G α) (v : Fin n → α) (K : Mid G)
    (h : ∀ i, Common.fixed g ((f i).run K) = PMF.pure (some (v i), K)) :
    Common.fixed g ((each n f).run K) = PMF.pure (some v, K) := by
  induction n with
  | zero => exact congrArg (fun w => PMF.pure (some w, K)) (Subsingleton.elim _ _)
  | succ n ih =>
    change Common.fixed g ((f 0 >>= fun a => each n (fun i => f i.succ) >>= fun w => Pure.pure (Fin.cons (α := fun _ => α) a w)).run K) = _
    simp only [act_run_bind, fx_bind, h 0, PMF.pure_bind, ih _ (fun i => v i.succ) fun i => h i.succ, act_run_pure, fx_pure]
    exact congrArg (fun w => PMF.pure (some w, K)) (Fin.cons_self_tail v)
/-- The streams of the dealers in J for the key's party. -/
theorem fx_deals (g : Ora G) (m : Mem G) (k : Key G) (J : Finset (Party G)) (K : Mid G) :
    Common.fixed g ((each G.N fun j => if j ∈ J then byPair m k.i j (.deal k.grp j k.i (k.ds j)) else Pure.pure 0 :
      MidAct G (Party G → Share)).run K) =
      PMF.pure (some fun j => if j ∈ J then value g m k.i j (.deal k.grp j k.i (k.ds j)) else 0, K) :=
  fx_each g _ _ K fun j => by
    split
    · exact fx_byPair ..
    · rfl
def turnsAt (g : Ora G) (D : Finset (Party G)) (kid : Dig) : Party G → ZMod 512 := byPlace D (g (.inr (.g (.turn kid))))
theorem fx_turns (g : Ora G) (k : Key G) (K : Mid G) :
    Common.fixed g (((hiddenKeys A).turns k).run K) = PMF.pure (some (turnsAt g k.D k.kid), K) := by
  rw [Code.turns, act_run_map, fx_map]
  exact PMF.pure_map _ _
theorem fx_turnsOf (g : Ora G) (k : Key G) (K : Mid G) :
    Common.fixed g ((turnsOf k : MidAct G _).run K) = PMF.pure (some (turnsAt g k.D k.kid), K) := by
  rw [turnsOf, act_run_map, fx_map]
  exact PMF.pure_map _ _
end Flurry.Rebase
