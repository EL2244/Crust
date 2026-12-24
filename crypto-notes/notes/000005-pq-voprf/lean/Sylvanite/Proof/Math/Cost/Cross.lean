import Sylvanite.Proof.Math.Cost.LayerKit
import Sylvanite.Proof.Math.Cost.Quiet
import Sylvanite.Proof.Math.Final.TransferVia
import Sylvanite.Spec.Final.RedAll
/-!
Programs above the forger. The forger looks at the strings `two`; every other hash call gets the value
of the fixed function.
-/
open ENNReal
namespace Sylvanite.Cost
open Final Model Scheme Bridge _root_.Sylvanite.Comp Privacy
variable {Q G α β σ Leak : Type} {R : Q → Type} {RG : G → Type} (two : Bytes → Bool) (H : Bytes → Block)

abbrev Seen (G : Type) (RG : G → Type) := Comp (Bytes ⊕ G) (SumR (fun _ => Block) RG)

def str (b : Bytes) : Seen G RG Block :=
  if two b then Comp.ask (R := SumR (fun _ => Block) RG) (.inl b) else .pure (H b)

/-- Without ticks, and with `H` outside `two`. -/
def fixP (A : timed.Adv G RG α) : Seen G RG α :=
  A.subst fun
    | .inl (.inl _) => .pure ()
    | .inl (.inr b) => str two H b
    | .inr g => Comp.ask (R := SumR (fun _ => Block) RG) (.inr g)

variable (ι : ∀ q : Bytes ⊕ Q, Comp Bytes (RB Bytes Block) (SumR (RB Bytes Block) R q))
  (ext : (Bytes → Block) → ∀ q, R q)

/-- The same for a program that also asks the queries `Q`. -/
def fixT (A : (Rom.via ι).Adv G RG α) : Seen G RG α :=
  A.subst fun
    | .inl (.inl e) => e.elim
    | .inl (.inr (.inl b)) => str two H b
    | .inl (.inr (.inr q)) => .pure (ext H q)
    | .inr g => Comp.ask (R := SumR (fun _ => Block) RG) (.inr g)

theorem fixT_typed (A : Rom.Adv G RG α) : fixT two H ι ext (typedAdv ι A) = fixP two H (timedOf A) := by
  refine (subst_subst ..).trans (Eq.trans ?_ (subst_subst ..).symm)
  congr 1; funext q
  rcases q with (e | b) | g
  · exact e.elim
  · exact (bind_pure (str two H b)).trans (bind_pure (str two H b)).symm
  · rfl

variable (S : Scheme (Bytes ⊕ Q) (SumR (RB Bytes Block) R) Leak) (L : S.Last) (X : S.ClientSim) (E : S.Echo X)

def _root_.Sylvanite.Final.Scheme.Echo.down : (S.lower ι).Echo (X.lower ι) where
  reply st := (E.reply st).subst ι
  again pk t req resp := (E.again pk t req resp).subst ι

abbrev Low := (S.lower ι).Forging (X.lower ι)

variable {S X} in
def lowered (s : S.Forging X) : Low ι S X :=
  ⟨s.book, s.live, s.labels, s.sessions, s.replies, s.fn, s.found, s.forgery⟩

/-- A program over strings and `Q` as a timed one. -/
noncomputable def low (c : (Rom.via ι).Adv G RG α) : timed.Adv G RG α := timedOf (downA ι c)

section
variable {ι}
@[simp] theorem low_pure (a : α) : low ι (Pure.pure a : (Rom.via ι).Adv G RG α) = Pure.pure a := rfl
@[simp] theorem low_bind (c : (Rom.via ι).Adv G RG α) (f : α → (Rom.via ι).Adv G RG β) :
    low ι (c >>= f) = low ι c >>= fun a => low ι (f a) := by
  rw [low, downA_bind]; exact subst_bind ..
@[simp] theorem low_map (f : α → β) (c : (Rom.via ι).Adv G RG α) : low ι (f <$> c) = f <$> low ι c := by
  rw [low, downA_map]; exact subst_map ..
@[simp] theorem low_call (g : G) : low ι (call g : (Rom.via ι).Adv G RG _) = call g := rfl
@[simp] theorem low_hon (c : Comp (Bytes ⊕ Q) (SumR (RB Bytes Block) R) α) :
    low ι (alone (hon c) : (Rom.via ι).Adv G RG α) = alone (hon (c.subst ι)) := by
  have : ∀ {γ} (d : Comp Bytes (RB Bytes Block) γ),
      timedOf (alone (hon d) : Rom.Adv G RG γ) = alone (hon d) := fun d => by
    induction d with
    | pure a => rfl
    | query q k ih => exact congrArg (Comp.query _) (funext ih)
    | sample p k ih => exact congrArg (Comp.sample p) (funext ih)
  rw [← this, low]; congr 1
  induction c with
  | pure a => rfl
  | query q k ih =>
    rw [subst_query, hon_bind, alone_bind, ← funext ih]
    refine (subst_query ..).trans ?_
    congr 1
    exact congrArg alone (bind_pure (hon (ι q) : Rom.Prog _))
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)
end

variable (made : List (Named Leak))

theorem low_request (i t lens k) (s : S.Forging X) :
    Prod.map id (lowered ι) <$> (S.forgeRequest X E i t lens k s).subst ι =
      (S.lower ι).forgeRequest (X.lower ι) (E.down ι S X) i t lens k (lowered ι s) := by
  simp only [forgeRequest, subst_bind, map_bind]
  congr 1; funext ⟨l, ck⟩; cases ck
  · rfl
  simp only [subst_bind, map_bind]
  congr 1; funext ⟨l, o⟩; rcases o with _ | ⟨req, st⟩
  · rfl
  simp only [subst_bind, map_bind]; rfl

theorem low_call' (q : Srv) (s : S.Forging X) :
    Prod.map id (lowered ι) <$> low ι (S.forgeCall L X E made q s) =
      (S.lower ι).forgeCall (L.left ι) (X.lower ι) (E.down ι S X) made q (lowered ι s) := by
  have lv : (lowered ι s).live = s.live := rfl
  cases q with
  | key src => rfl
  | corrupt i => simp only [forgeCall, onLive, lv]; cases s.live.getD i none <;> rfl
  | upkeep i => simp only [forgeCall, onLive, lv]; cases s.live.getD i none <;> rfl
  | eval i t req =>
    simp only [forgeCall, onLive, lv, show (lowered ι s).replies = s.replies from rfl]
    cases s.live.getD i none
    · rfl
    simp only [Option.elim]
    show _ = (match s.replies.lookup (i, t, S.reqId req) with | some resp => _ | none => _)
    cases s.replies.lookup (i, t, S.reqId req)
    · rfl
    · simp only [low_map, low_hon, Functor.map_map]; rfl
  | finish j resp =>
    simp only [forgeCall]
    rw [show (lowered ι s).sessions[j]? = s.sessions[j]? from rfl]
    rcases s.sessions[j]? with _ | _ | st
    · rfl
    · rfl
    · simp only [low_map, low_hon, Functor.map_map]; rfl
  | start i t xs =>
    simp only [forgeCall, onLive, lv]; cases s.live.getD i none
    · rfl
    simp only [Option.elim, low_map, low_hon, ← low_request]
    erw [hon_map, alone_map, Functor.map_map, Functor.map_map]; rfl
  | value i t x =>
    simp only [forgeCall, onLive, lv]; cases s.live.getD i none
    · rfl
    simp only [Option.elim, low_hon, ← hon_map, ← alone_map, subst_bind, map_bind]
    congr 3; funext ⟨l, ok⟩; cases ok
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, if_false, subst_map, Functor.map_map]; rfl
  | check i t x y =>
    simp only [forgeCall, onLive, lv, low_bind, low_hon, map_bind]
    congr 1; funext o; cases s.live.getD i none
    · rfl
    simp only [Option.elim, low_hon, ← hon_map, ← alone_map, subst_bind, map_bind, subst_map,
      Functor.map_map]
    rfl
  | session i t xs shown =>
    simp only [forgeCall, onLive, lv]; cases s.live.getD i none
    · rfl
    simp only [Option.elim, low_hon, ← hon_map, ← alone_map, subst_bind, map_bind, ← low_request]
    erw [bind_map_left]
    congr 3; funext ⟨⟨l, o⟩, s'⟩; rcases o with _ | ⟨req, st, resp⟩
    · rfl
    simp only [subst_bind, map_bind, Prod.map, id]
    congr 1; funext ⟨l, o⟩; cases o
    · rfl
    simp only [subst_bind, map_bind]
    congr 1; funext ⟨⟨l, d⟩, _⟩
    have rs : ∀ xs f, (S.lower ι).rands i t xs f = S.rands i t xs f := fun xs => by
      induction xs with
      | nil => exact fun _ => rfl
      | cons x xs ih => exact fun f => by simp only [rands, funext ih]; rfl
    cases d <;> cases shown
    exacts [rfl, rfl, rfl, by simp only [rs]; rfl]

theorem low_limited (b p f) : (S.limited b p f).subst ι = (S.lower ι).limited b p f := by
  show _ = S.limited b p f
  unfold limited; split_ifs <;> rfl

theorem low_hash (hι : ∀ b, ι (.inl b) = Comp.ask b) (b : Bytes) (s : S.Forging X) :
    Prod.map id (lowered ι) <$> low ι (S.forgeHash L X made (.inl b) s) =
      (S.lower ι).forgeHash (L.left ι) (X.lower ι) made b (lowered ι s) := by
  simp only [forgeHash, low_bind, low_hon, subst_ask, hι, map_bind]
  congr 1; funext r
  show _ = (match L.parse (.inl b) with | some (nm, t, x) => _ | _ => _)
  rcases L.parse (.inl b) with _ | ⟨nm, t, x⟩
  · rfl
  dsimp only
  rcases (made.map Prod.snd).idxOf? (some nm) with _ | i
  · rfl
  simp only [low_bind, low_call, map_bind]
  congr 1; funext ⟨l, ok⟩; cases ok
  · rfl
  simp only [Bool.not_true, Bool.false_eq_true, if_false, show (lowered ι s).live = s.live from rfl]
  split_ifs
  · simp only [low_bind, low_hon, map_bind]
    congr 1
    · exact congrArg (fun c => alone (hon c)) (low_limited ι S ..)
    · funext ⟨y, f⟩; cases y <;> rfl
  · rfl

theorem low_keys (n : ℕ) : low ι (S.makeKeys L n) = (S.lower ι).makeKeys (L.left ι) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [makeKeys, low_bind, low_call, low_map, low_hon, ih]
    congr 1; funext ks; congr 1; funext ⟨l, o⟩; cases o
    · rfl
    · simp only [nameOf, Option.elim, subst_map]; rfl

/-- The forger's answers under `H`. -/
noncomputable def forging : ∀ q : Bytes ⊕ Srv, Low ι S X →
    Comp Srv (Srv.Ans Leak) (SumR (fun _ => Block) (Srv.Ans Leak) q × Low ι S X)
  | .inl b, s => fix H ((S.lower ι).forgeStep (L.left ι) (X.lower ι) (E.down ι S X) made (.inl (.inr b)) s)
  | .inr q, s => fix H ((S.lower ι).forgeStep (L.left ι) (X.lower ι) (E.down ι S X) made (.inr q) s)

variable {two} (hp : ∀ b, two b = false → L.parse (.inl b) = none)
include hp

theorem str_sim (b s) : (str two H b).sim (forging H ι S L X E made) s = forging H ι S L X E made (.inl b) s := by
  unfold str; split_ifs with h
  · exact sim_ask ..
  · simp only [forging, forgeStep, forgeHash]
    split_ifs
    · rfl
    · rw [show (L.left ι).parse b = none from hp b (by simpa using h)]; rfl

theorem fix_forge (B : timed.Adv Srv (Srv.Ans Leak) α) (s) :
    fix H (B.sim ((S.lower ι).forgeStep (L.left ι) (X.lower ι) (E.down ι S X) made) s) =
      (fixP two H B).sim (forging H ι S L X E made) s := by
  rw [fix_sim, fixP, sim_subst]; congr 1; funext q s
  rcases q with (n | b) | g
  · rfl
  · exact (str_sim H ι S L X E made hp b s).symm
  · exact (sim_ask (forging H ι S L X E made) (.inr g) s).symm

variable (hι : ∀ b, ι (.inl b) = Comp.ask b) (he : ∀ H q, (ι (.inr q)).eval H = PMF.pure (ext H q))
  (hq : ∀ q, L.parse (.inr q) = none)
include hι he hq

theorem fix_forgeT (B : (Rom.via ι).Adv Srv (Srv.Ans Leak) α) (s) :
    Eqv (Prod.map id (lowered ι) <$> fix H (low ι (B.sim (S.forgeStep L X E made) s)))
      ((fixT two H ι ext B).sim (forging H ι S L X E made) (lowered ι s)) := by
  have k : ∀ {γ} {c : (Rom.via ι).Adv Srv (Srv.Ans Leak) (γ × S.Forging X)} {d}
      {f : γ → (Rom.via ι).Adv Srv (Srv.Ans Leak) α},
      Eqv (Prod.map id (lowered ι) <$> fix H (low ι c)) d →
      (∀ r s, Eqv (Prod.map id (lowered ι) <$> fix H (low ι ((f r).sim (S.forgeStep L X E made) s)))
        ((fixT two H ι ext (f r)).sim (forging H ι S L X E made) (lowered ι s))) →
      Eqv (Prod.map id (lowered ι) <$> fix H (low ι (c >>= fun o => (f o.1).sim (S.forgeStep L X E made) o.2)))
        (d >>= fun o => (fixT two H ι ext (f o.1)).sim (forging H ι S L X E made) o.2) := fun e ih => by
    refine .trans ?_ (e.bind fun _ => .refl _)
    rw [low_bind, fix_bind, map_bind, bind_map_left]
    exact (Eqv.refl _).bind fun o => ih o.1 o.2
  have fg : (lowered ι s).forgery = s.forgery := rfl
  induction B generalizing s with
  | pure a => exact .refl _
  | sample p f ih => exact fun τ h t => congrArg p.bind (funext fun b => ih b s rfl τ h t)
  | query q f ih =>
    rw [fixT, subst_query, sim_bind, sim_query]
    refine k ?_ fun r s => ih r s rfl
    rcases q with (e | b | q) | g
    · exact e.elim
    · rw [str_sim H ι S L X E made hp, ← fix_map]
      simp only [forging, forgeStep, fg]
      split_ifs
      · simp only [low_map, low_hon, subst_ask, hι, Functor.map_map]; exact .refl _
      · rw [low_hash ι S L X made hι]; exact .refl _
    · have e : Eqv (fix H (low ι (alone (hon (Comp.ask (.inr q))) : (Rom.via ι).Adv Srv (Srv.Ans Leak) _)))
          (Pure.pure (ext H q)) := by
        rw [low_hon, subst_ask]; exact (fix_hon _).trans (he H q ▸ Eqv.coin_pure _)
      simp only [forgeStep, forgeHash, hq]
      split_ifs
      · rw [low_map, fix_map]; exact (e.map _).map _
      · rw [low_bind, fix_bind]; exact (e.bind fun _ => .refl _).map _
    · rw [sim_ask, ← fix_map]
      simp only [forging, forgeStep, fg]
      split_ifs
      · exact .refl _
      · rw [← low_call', low_map, Functor.map_map, Functor.map_map]; exact .refl _

/-- **From the typed forger to the forger on strings.** `good` and `I` describe the servers, `good'` and
`J` the forger's own answers. -/
theorem forger_cross {B : (Rom.via ι).Adv Srv (Srv.Ans Leak) α} {B' : timed.Adv Srv (Srv.Ans Leak) β}
    {good : (Bytes → Block) → ∀ g : Srv, g.Ans Leak → Prop}
    {good' : ∀ q : Bytes ⊕ Srv, SumR (fun _ => Block) (Srv.Ans Leak) q → Prop} {Ψ ε}
    (I : (Bytes → Block) → (S.lower ι).fresh.Servers → Prop) (hs : ∀ H, I H {})
    (hI : ∀ H g t, I H t → ∀ o ∈ (((S.lower ι).fresh.servers g t).eval H).support, good H g o.1 ∧ I H o.2)
    (J : (Bytes → Block) → Low ι S X → Prop) (hJ : ∀ H, J H {})
    (hk : ∀ H made, (∀ k ∈ made, good H (.key none) k.1) → ∀ q s, J H s →
      ∀ τ (h : ∀ g : Srv, τ → PMF (g.Ans Leak × τ)) (I : τ → Prop),
      (∀ g t, I t → ∀ o ∈ (h g t).support, good H g o.1 ∧ I o.2) → ∀ t, I t →
      ∀ o ∈ ((forging H ι S L X E made q s).run h t).support, good' q o.1.1 ∧ J H o.1.2 ∧ I o.2)
    (hB : ∀ H, Sim good' Ψ ε (fixT two H ι ext B) (fixP two H B')) (u : ℕ) :
    S.fresh.omuAdv (S.forger L X E u B) ≤
      (S.lower ι).fresh.omuAdv ((S.lower ι).forger (L.left ι) (X.lower ι) (E.down ι S X) u B') + ε := by
  rw [← omuAdv_down, ← omuAdv_timedOf]
  refine omuAdv_le (S.lower ι).fresh I hs hI fun H => ?_
  change Sim _ _ _ (fix H (low ι _)) _
  simp only [forger, low_bind, low_keys, low_map, fix_bind, fix_map]
  have keys : ∀ n, Sim (good H) (fun a b => a = b ∧ ∀ k ∈ a, good H (.key none) k.1) 0
      (fix H ((S.lower ι).makeKeys (L.left ι) n)) (fix H ((S.lower ι).makeKeys (L.left ι) n)) := fun n => by
    induction n with
    | zero => exact Sim.pure ⟨rfl, by simp⟩
    | succ n ih =>
      simp only [makeKeys, fix_bind, fix_map, fix_call]
      refine ih.bind0 ?_
      rintro a _ ⟨rfl, ha⟩
      refine (Sim.ask _).bind0 ?_
      rintro r _ ⟨rfl, hr⟩
      refine Sim.map (Sim.congr (fix_hon _) (fix_hon _) (Sim.coin (Lift.refl _ fun _ _ => ⟨rfl, ?_⟩)))
      simpa [or_imp, forall_and, hr] using ha
  refine (keys u).bind0 ?_
  rintro made _ ⟨rfl, hm⟩
  rw [fix_forge H ι S L X E made hp]
  have e := (fix_forgeT H ι ext S L X E made hp hι he hq B {}).map fun o => o.2.forgery.getD (0, [], [])
  rw [Functor.map_map] at e
  exact Sim.congr e (.refl _) (Sim.map (((hB H).under _ (J H) (hk H made hm) (hJ H)).mono
    (fun _ _ h => by rw [h.2]) le_rfl))

end Sylvanite.Cost
