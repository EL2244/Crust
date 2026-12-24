import MoulinMajority.Witness.AllKeys.Base
open Common Common.Hop Moulin.Proof
noncomputable section
namespace MoulinMajority.AllKeys.Witness
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Shared.Gauss.Core (support_fixed leaves_any leaves_ite leaves_mono)
open Shared.Gauss.Live (mem_bind mem_pure mem_map mem_lazy)
open Moulin.Proof.Chain (table table_mem full offset mu0 gv0 coin0 tries0 tries0_y signs0 key_zero any_mem mem_sample image_zero H serve_map' noDraw_mu noDraw_forges mem_eval ring_left)
open Common (Nothing)
variable {α β : Type} {C : Caps}

theorem via_bind' {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α)
    (f : α → Prog Q R β) : (p.bind f).via h = (p.via h).bind fun a => (f a).via h := Hop.via_bind h p f
def flat : (c : Call ⊕ Empty) → Prog Call Call.Reply (Two Call.Reply Nothing c)
  | .inl x => .ask x .ret | .inr e => e.elim
theorem aside_flat (ν : (z : Empty) → PMF (Nothing z)) (p : Prog (Call ⊕ Empty) (Two Call.Reply Nothing) α) :
    aside ν p = p.via flat := by
  unfold aside
  generalize (fun _ => none : (z : Empty) → Option (Nothing z)) = T
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih =>
    rcases x with x | e
    exacts [congrArg _ (funext ih), e.elim]
abbrev St := List Seen × Chain.Cover
def hostT (C : Caps) : (x : Call) → St → Prog (Call ⊕ Empty) (Two Call.Reply Nothing) (x.Reply × St) := (toBare C).host
def Thru (C : Caps) (p : Prog Call Call.Reply α) (st : St) (l : List KeyState) (a : α) (st' : St) (l' : List KeyState) : Prop :=
  ((a, st'), l') ∈ (fixed table (((p.serve (hostT C) st).via flat).serve (box (bare C)) l)).support
theorem Thru.bind {p : Prog Call Call.Reply α} {f : α → Prog Call Call.Reply β} {st l a st' l' b st'' l''}
    (u : Thru C p st l a st' l') (v : Thru C (f a) st' l' b st'' l'') : Thru C (p >>= f) st l b st'' l'' := by
  unfold Thru at *
  show _ ∈ (fixed table ((((p.bind f).serve (hostT C) st).via flat).serve (box (bare C)) l)).support
  rw [Law.serve_bind, via_bind', Law.serve_bind]
  exact mem_bind u v
theorem Thru.pure (a : α) (st l) : Thru C (Pure.pure a) st l a st l := mem_pure _ _
theorem Thru.call {x : Call} {st l v st' l'}
    (m : ((v, st'), l') ∈ (fixed table (((hostT C x st).via flat).serve (box (bare C)) l)).support) :
    Thru C (Common.call x) st l v st' l' := by
  unfold Thru
  show _ ∈ (fixed table ((((hostT C x st).bind fun r => .ret (r.1, r.2)).via flat).serve _ l)).support
  rw [via_bind', Law.serve_bind]; exact mem_bind m (mem_pure _ _)
def CanT (C : Caps) (p : OptionT (Prog Call Call.Reply) α) (st : St) (l : List KeyState) (a : α) (st' : St)
    (l' : List KeyState) : Prop := Thru C p.run st l (some a) st' l'
theorem CanT.bind {p : OptionT (Prog Call Call.Reply) α} {f : α → OptionT (Prog Call Call.Reply) β} {st l a st' l' b st'' l''}
    (u : CanT C p st l a st' l') (v : CanT C (f a) st' l' b st'' l'') : CanT C (p >>= f) st l b st'' l'' := by
  show Thru C (p.run >>= fun | some a => (f a).run | none => .ret none) st l (some b) st'' l''
  exact Thru.bind u v
theorem CanT.pure (a : α) (st l) : CanT C (Pure.pure a) st l a st l := mem_pure _ _
theorem CanT.discard {p : OptionT (Prog Call Call.Reply) α} {st l a st' l'} (u : CanT C p st l a st' l') :
    CanT C (Functor.discard p) st l () st' l' := CanT.bind u (.pure _ _ _)
theorem CanT.then {p : OptionT (Prog Call Call.Reply) α} {f : α → OptionT (Prog Call Call.Reply) β} {st l a st' l'}
    {P : β → St → List KeyState → Prop} (u : CanT C p st l a st' l')
    (v : ∃ b st'' l'', CanT C (f a) st' l' b st'' l'' ∧ P b st'' l'') : ∃ b st'' l'', CanT C (p >>= f) st l b st'' l'' ∧ P b st'' l'' :=
  let ⟨b, st'', l'', w, x⟩ := v; ⟨b, st'', l'', u.bind w, x⟩

theorem forging_pos {A : IdealSigner.Caller} {o st' lf} (t : Thru C (A ()) ([], fun _ => none) [] o st' lf)
    (v : true ∈ (fixed table (verdict o lf)).support) : 0 < forging C ((toBare C).run A) := by
  unfold forging
  rw [signs_on, chance_on]
  refine ENNReal.toReal_pos (mem_lazy _ table table_mem _ _ ?_) (PMF.apply_ne_top _ _)
  refine mem_bind (mem_pure _ _) (mem_bind (a := (o, lf)) ?_ v)
  change (o, lf) ∈ (fixed table ((aside (fun e : Empty => e.elim)
    ((((A ()).serve (hostT C) ([], fun _ => none)) >>= fun r => .ret r.1 : Prog (Call ⊕ Empty) (Two Call.Reply Nothing) Box.Output))).serve
    (box (bare C)) [])).support
  rw [aside_flat]
  show (o, lf) ∈ (fixed table (((((A ()).serve (hostT C) ([], fun _ => none)).bind fun r => .ret r.1).via flat).serve
    (box (bare C)) [])).support
  rw [via_bind', Law.serve_bind]; exact mem_bind t (mem_pure _ _)

abbrev g0 : Bytes → Out := fun _ => full
theorem mem_below {p : P α} {a} (m : a ∈ (fixed g0 p).support) (l : List KeyState) :
    (a, l) ∈ (fixed table (((below p).via flat).serve (box (bare C)) l)).support := by
  induction p with
  | ret b => obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact mem_pure _ _
  | draw q k ih =>
    obtain ⟨b, hb, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact (PMF.mem_support_bind_iff ..).2 ⟨b, hb, ih b m⟩
  | ask y k ih => exact ih full m
theorem thru_key {cls st l n l'} (m : (some n, l') ∈ (fixed table (box (bare C) (.key cls) l)).support) :
    Thru C (call (Call.key cls)) st l (some n) (st.1 ++ [⟨cls, 0, none, ⟨[], []⟩⟩], st.2) l' :=
  Thru.call (mem_bind m (mem_pure _ _))
theorem thru_move1 {κ j r st l v l'} (m : (v, l') ∈ (fixed table (box (bare C) (.under κ (.mask j r)) l)).support) :
    Thru C (call (Call.under κ (.mask j r))) st l v st l' :=
  Thru.call (mem_bind m (mem_pure _ _))
theorem thru_omega {κ st l ω l'} (m : (some ω, l') ∈ (fixed table (box (bare C) (.under κ (.seed 0)) l)).support) :
    Thru C (call (Call.under κ (.seed 0))) st l (some ω) (st.1.modify κ ({ · with rho := rhoOf ω }), st.2) l' :=
  Thru.call (mem_bind m (mem_pure _ _))
theorem thru_opens {κ st l b Tz l' k} (m : (some (b, Tz), l') ∈ (fixed table (box (bare C) (.under κ .publish) l)).support)
    (e : st.1[κ]? = some k) (hl : Lives b Tz) : Thru C (call (Call.under κ .publish)) st l (some (b, Tz))
      (st.1.set κ { k with live := some (⟨k.rho, 0, high (Moulin.Proof.reduced Tz)⟩, Moulin.Proof.reduced Tz) }, st.2) l' := by
  refine Thru.call (mem_bind m ?_)
  simp only [e, Prog.bind]
  rw [if_pos hl]
  exact mem_pure table _
theorem thru_dead {κ st l b Tz l' k} (m : (some (b, Tz), l') ∈ (fixed table (box (bare C) (.under κ .publish) l)).support)
    (e : st.1[κ]? = some k) (hl : ¬ Lives b Tz) : Thru C (call (Call.under κ .publish)) st l (some (b, Tz)) st l' := by
  refine Thru.call (mem_bind m ?_)
  simp only [e, Prog.bind]
  rw [if_neg hl]
  exact mem_pure table _
theorem thru_h {y st l} (e : st.2 y = none) : Thru C (call (Call.ora (.h y))) st l full st l := by
  refine Thru.call ?_
  show _ ∈ (fixed table ((((·, st) <$> below (Chain.read st.2 y)).via flat).serve _ l)).support
  rw [Chain.read, e]
  exact mem_pure table _
theorem thru_use {κ u st l k pk T x} (e : st.1[κ]? = some k) (hk : k.live = some (pk, T)) (hr : Room C (st.1.map (·.attempts)) u)
    (m : some x ∈ (fixed g0 (Reduction.simulate C k.cls.row pk T u (k.attempts, st.2))).support) :
    Thru C (call (Call.under κ (.use u))) st l (some x.1) (st.1.set κ { k with attempts := x.2.1 }, x.2.2) l := by
  refine Thru.call ?_
  obtain ⟨cls, rho, live, tries⟩ := k
  dsimp only at hk; subst hk
  show _ ∈ (fixed table (((hostT C (.under κ (.use u)) st).via flat).serve _ l)).support
  simp only [hostT, toBare, e, if_pos hr, Hop.via_map, serve_map']
  exact Shared.Gauss.Live.mem_map _ (mem_below m l)
end MoulinMajority.AllKeys.Witness
