import Refine.MoulinMajorityFull.Proof.Landed
import Refine.MoulinMajorityFull.Proof.LinkSendWait
import Refine.MoulinMajorityFull.Proof.LocalRulesMeets
open Common Refine.MoulinMajorityFull.LinkSend MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable {G : Setup}

theorem meets_endsR_bind {T L β γ : Type} {X : Tables} {line : L → Line} {kind : T → Halt → Prop} {R : T → L → β × Here G → Prop}
    {c : Aeneas.Std.Result (T × L)} {x : Run G γ} {f : γ → Run G β} {H H₀ : Here G} {l : Line} {a : γ}
    (he : EndsR X x H l (.ok (a, H₀)) l) (hm : Meets X line kind c ((f a).run H₀) l R) :
    Meets X line kind c ((x >>= f).run H) l R := by
  unfold Meets at hm ⊢
  intro hg
  have hex : exec X ((x >>= f).run H).run l = exec X ((f a).run H₀).run l := by
    show exec X (Run.prog (x >>= f) H) l = _
    rw [exec_run_bind, he.1]
  have hpa : pointsAsked X ((x >>= f).run H).run l = pointsAsked X (x.run H).run l ++ pointsAsked X ((f a).run H₀).run l := by
    rw [StateT.run_bind, pointsAsked_prg_bind X]
    have := he.1
    unfold Run.prog at this
    rw [this]
  rw [hex]
  exact hm fun z hz => hg z (by rw [hpa]; exact List.mem_append_right _ hz)

def Here.afterSend {G : Setup} (sent : Option Bytes) (lock : Bool) : Run G (Last (Landing G)) :=
  Here.waitPiece sent lock >>= fun cp => Last.done <$> Here.takeHead cp.1 cp.2

def commitOf (step : Step) : Bool := step matches .commit

theorem meets_sendHead {T L : Type} {X : Tables} {line : L → Line} {kind : T → Halt → Prop}
    {R : T → L → Last (Landing G) × Here G → Prop} {c : Aeneas.Std.Result (T × L)} {H : Here G} {l : Line}
    {b : Message G} {echo : Finset (Party G)} {lists spread : Bool} {step : Step} {m : Bytes}
    (hm : Yields X ((H.staged step).message b) m) (hr : HasReply (H.staged step))
    (h : Meets X line kind c ((Here.afterSend (if (H.staged step).Sends then some m else none) (commitOf step)).run
      (sentRun H b echo lists spread step)) l R) :
    Meets X line kind c ((Here.sendHead b echo lists spread step).run H) l R := by
  unfold Here.sendHead
  refine meets_endsR_bind (endsR_get H l) ?_
  try dsimp only
  refine meets_endsR_bind (endsR_lift (hm l)) ?_
  try dsimp only
  refine meets_endsR_bind (endsR_set _ _ l) ?_
  try dsimp only
  unfold HasReply at hr
  rw [if_neg]
  swap
  · intro hc; exact absurd (hc.symm.trans hr) (by simp)
  convert h using 2
  all_goals try rfl
  unfold Here.afterSend Here.waitPiece
  rw [LawfulMonad.bind_assoc]
  congr 1
  funext got
  rcases got with _ | ⟨cm, pr, n⟩
  · dsimp only
    rw [Here.ended_bind]
    cases step <;> rfl
  · simp

theorem yields_eq {X : Tables} {α : Type} {p : Prg α} {a a' : α} (h : Yields X p a) (h' : Yields X p a') : a = a' := by
  let l : Line := ⟨[], none, [], none, none, false⟩
  have e := (h l).1.symm.trans (h' l).1
  simpa using e

def lineOf (x : link.Link) : Line := x.line

theorem meets_run_bind' {T T₁ L β γ : Type} {X : Tables} {line : L → Line} {kind₁ : T₁ → Halt → Prop} {kind : T → Halt → Prop}
    {R₁ : T₁ → L → γ × Here G → Prop} {R : T → L → β × Here G → Prop} {c₁ : Aeneas.Std.Result (T₁ × L)}
    {g : T₁ × L → Aeneas.Std.Result (T × L)} {x : Run G γ} {f : γ → Run G β} {H : Here G} {l : Line}
    (h₁ : Meets X line kind₁ c₁ (x.run H) l R₁)
    (hok : ∀ t L₁ a H₁, R₁ t L₁ (a, H₁) → Meets X line kind (g (t, L₁)) ((f a).run H₁) (line L₁) R)
    (herr : ∀ t L₁ h, kind₁ t h → ∃ t', g (t, L₁) = .ok (t', L₁) ∧ kind t' h) :
    Meets X line kind (c₁ >>= g) ((x >>= f).run H) l R := by
  have e : (c₁ >>= g) = (c₁ >>= fun p => g (p.1, p.2)) := rfl
  rw [e]
  exact meets_run_bind h₁ hok herr

variable [X : MoulinMajority.Rust.Ext]

def sentCode (rg : core.ops.range.Range Usize) (place : Usize) (msg : alloc.vec.Vec U8) : Option (alloc.vec.Vec U8) :=
  if rg.start ≤ place ∧ place < rg.end then some msg else none

theorem trade_err_spec {x : link.Link} {fs : alloc.vec.Vec wire.Field} {dt : alloc.vec.Vec (alloc.vec.Vec U8)}
    {msg : alloc.vec.Vec U8} {lst : alloc.vec.Vec (Usize × secret.Secret (alloc.vec.Vec U8))}
    (hml : x.form (alloc.vec.Vec.deref fs) dt = ok (msg, lst)) {sd : quorum.Side} (hsd : wire.senders (alloc.vec.Vec.deref fs) = ok sd)
    {rg : core.ops.range.Range Usize} (hrg : x.quorum.val.places sd = ok rg) {e : End} {x1 : link.Link}
    (hw : x.wait (sentCode rg x.place msg) ⦃ y => y = (.Err e, x1) ⦄) :
    x.trade fs dt ⦃ y => y = (.Err e, x1) ⦄ := by
  unfold link.Link.trade
  simp only [alloc.sync.Arc.Insts.CoreCloneClone.clone, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine spec_bind (link.entries_spec dt) fun v hv => ?_
  have hvd : v = dt := (alloc.vec.Vec.eq_iff v dt).2 hv
  subst hvd
  refine spec_bind (Pₘ := fun y => y = (msg, lst)) (by rw [hml]; exact (spec_ok _).2 rfl) ?_
  rintro ⟨message, listed⟩ hq
  simp only [Prod.mk.injEq] at hq
  obtain ⟨rfl, rfl⟩ := hq
  refine spec_bind (Pₘ := fun s2 => s2 = sd) (by rw [hsd]; exact (spec_ok _).2 rfl) fun s2 hs2 => ?_
  subst hs2
  refine spec_bind (Pₘ := fun r => r = rg) (by rw [hrg]; exact (spec_ok _).2 rfl) fun rg' hrg' => ?_
  subst hrg'
  refine spec_bind (Pₘ := fun y => y = sentCode rg' x.place message) ?_ fun sent hsent => ?_
  · unfold sentCode; split_ifs <;> simp_all
  subst hsent
  refine spec_bind hw ?_
  rintro ⟨r, s1⟩ hq
  simp only [Prod.mk.injEq] at hq
  obtain ⟨rfl, rfl⟩ := hq
  simp [branch_err, residual_err]

end Refine.MoulinMajorityFull
