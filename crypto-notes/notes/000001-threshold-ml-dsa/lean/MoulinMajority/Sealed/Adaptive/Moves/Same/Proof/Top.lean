import MoulinMajority.Sealed.Adaptive.Moves.Same.Proof.Steps
import MoulinMajority.Sealed.Adaptive.Moves.Same.Proof.Quiet
import MoulinMajority.Sealed.Adaptive.OnBytes.Same.Proof.Maps
import MoulinMajority.Sealed.OnBytes.Moves.Proof.Still
import MoulinMajority.Sealed.Adaptive.Moves.Proof.Still
/-! # The claims on steps and on the translation -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same
open Classical Function Common Common.Threshold Common.Hop Moulin.Proof
open MoulinMajority.Adaptive.Sessions
open Moulin.Engine (nth)
open MoulinMajority.Sessions (Still)
open Shared.Games
variable {G : Setup} {C : Finset (Party G)} {ν : MoulinMajority.Sealed.OnBytes.Moves.Made → Dig} {o : (z : Making.Octet G) → Making.Octet.Ans G z} {α : Type}

theorem cohorts_same (T : Making.Site) (index) (pk : Party G → Bytes) : Hop.eval (downTable ν o) ((T.static index).cohorts (G := G.static C) pk) = Hop.eval o (T.cohorts pk) := by
  rw [MoulinMajority.Sealed.OnBytes.Moves.Making.Site.cohorts, Making.Site.cohorts, eval_map, eval_map]
  exact congrArg (fun (v : Party G → Dig) ρ => (G.members ρ).min.elim [] fun j => List.ofFn (v j))
    ((eval_each (α := Dig) ..).trans (eval_each (α := Dig) o fun j => Making.fn (hashIn "cohort" [T.bytes pk (G.committee j)])).symm)
theorem startOn_same (pk : Party G → Bytes) (i p parts s) (key : Option MoulinMajority.KeyInfo) (joins ρ ρ') :
    (Hop.eval (downTable ν o) (MoulinMajority.Sealed.OnBytes.Moves.Making.startOn (G := G.static C) pk i p parts s key joins ρ ρ')).up = Hop.eval o (Making.startOn pk i p parts s (key.map (·.up)) joins ρ ρ') := by
  unfold MoulinMajority.Sealed.OnBytes.Moves.Making.startOn Making.startOn
  rw [up_shape (C := C), apply_ite (Hop.eval _), apply_ite MoulinMajority.Sealed.OnBytes.Moves.Order.up, apply_ite (Hop.eval _)]
  refine ite_congr rfl (fun _ => ?_) fun _ => rfl
  rcases MoulinMajority.Sealed.OnBytes.Moves.Making.shape (G := G.static C) parts ρ ρ' with _ | ⟨_ | _ | _, _⟩ <;> cases key <;> first | rfl | exact apply_ite MoulinMajority.Sealed.OnBytes.Moves.Order.up ..
theorem order_same (pk : Party G → Bytes) (cx i) (l : List (Bytes × MoulinMajority.KeyInfo)) (b) :
    (Hop.eval (downTable ν o) (MoulinMajority.Sealed.OnBytes.Moves.Making.order (G := G.static C) pk cx i l b)).up = Hop.eval o (Making.order pk cx i (l.map fun y => (y.1, y.2.up)) b.up) := by
  cases b with
  | «open» p task period seed joins =>
    have look (y : Bytes) : (joins.map (·.up)).or ((l.map fun y => (y.1, y.2.up)).lookup y) = (joins.or (l.lookup y)).map (·.up) := by
      cases joins
      · induction l with
        | nil => rfl
        | cons a l ih => obtain ⟨a, k⟩ := a; simp only [List.map_cons, List.lookup_cons, Option.map_none, Option.none_or] at ih ⊢; split; exacts [rfl, ih]
      · rfl
    have com (k : Option MoulinMajority.KeyInfo) : (k.map (·.up)).elim 0 (·.committee) = k.elim 0 (·.committee) := by cases k <;> rfl
    simp only [MoulinMajority.Sealed.OnBytes.Moves.Making.order, MoulinMajority.Sealed.OnBytes.Moves.Making.Bid.up, Making.order, look, com, Option.isSome_map]
    exact startOn_same ..
  | copy => rfl
  | feed p y => cases y <;> first | rfl | exact apply_ite MoulinMajority.Sealed.OnBytes.Moves.Order.up ..
  | file => exact apply_ite MoulinMajority.Sealed.OnBytes.Moves.Order.up ..
variable (ν o) (pk cx) (T : Making.Site) (index : ℕ → Fin 256) (K : MoulinMajority.Kem) (i : Party G) (spare : Party G → Dig) (hedge : Dig)
theorem ev_at (p : MoulinMajority.Sealed.OnBytes.Moves.Acts (G.static C) α) (s) : ev (atTable ν o pk cx T index K i spare hedge C).h p s = ev (low ν o pk cx T index K i C).h (p.via (MoulinMajority.Sealed.OnBytes.Moves.Wish.real i spare hedge)) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact ih _ s
  | ask x k ih => exact (ih _ _).trans (by rw [at_low]; exact (ev_bind (low ν o pk cx T index K i C).h (x.real i spare hedge) (fun y => (k y).via (MoulinMajority.Sealed.OnBytes.Moves.Wish.real i spare hedge)) s).symm)
theorem ev_at' (p : Acts G α) (b) : ev (atTable ν o pk cx T index K i spare hedge C).h' p b = ev (low ν o pk cx T index K i C).h' (p.via (Wish.real i spare hedge)) b := by
  induction p generalizing b with
  | ret a => rfl
  | draw q k ih => exact ih _ b
  | ask x k ih => exact (ih _ _).trans (by rw [at_low']; exact (ev_bind (low ν o pk cx T index K i C).h' (x.real i spare hedge) (fun y => (k y).via (Wish.real i spare hedge)) b).symm)
theorem served {τ : Types} {O : Type} {RO : O → Type} (S : Scheme τ O RO) (bad i z) (p : Prog O RO α) : (onOracles p).serve (S.link bad i) z = (·, z) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem pure_inj {a b : α} (e : PMF.pure a = PMF.pure b) : a = b := (PMF.mem_support_pure_iff ..).1 (e ▸ (PMF.mem_support_pure_iff ..).2 rfl)

theorem sameStep_holds : SameStep := fun G C T index K ν o cx i n x bad bad' z z' s hc hf hn => by
  obtain ⟨⟨⟨⟨spare, hedge⟩, d⟩, b⟩, l⟩ := s
  dsimp only at hc hf hn
  have hc : Hop.eval o (T.cohorts b.pk) = cx := pure_inj ((fixed_eval _ (quiet_cohorts T b.pk).1).symm.trans hc)
  let E := atTable ν o b.pk cx T index K i spare hedge C
  let u : Command (oldTypes C Unit) ⊕ MoulinMajority.Sealed.OnBytes.Moves.Order (G.static C) := x.map id fun y => Hop.eval (downTable ν o) (MoulinMajority.Sealed.OnBytes.Moves.Making.order b.pk cx i (d.named.map fun y => (y.1, y.2.1)) y)
  have F := (desk_follows (tied_at ν o b.pk cx T index K i spare hedge) (gears_match K) i d u fun p a m => knows_at ν o b.pk cx T index K i spare hedge (hn p a m)).1
    (b, l) (upPurse b) ⟨rfl, rfl, hf⟩
  let r := ev E.h (d.step i (MoulinMajority.Sealed.OnBytes.Moves.Making.wire (G.static C)) u) (b, l)
  have so (cx) : Still (x.elim (pure ∘ .inl) fun y => (Sum.inr <$> MoulinMajority.Sealed.OnBytes.Moves.Making.order (G := G.static C) b.pk cx i (d.named.map fun y => (y.1, y.2.1)) y :
      MoulinMajority.Sealed.OnBytes.Moves.Making.Octets (G.static C) (Command (oldTypes C Unit) ⊕ MoulinMajority.Sealed.OnBytes.Moves.Order (G.static C)))) := by
    cases x
    exacts [.ret _, (quiet_order₀ ..).map _]
  have so' (cx) : Still ((upBidden x).elim (pure ∘ .inl) fun y => (Sum.inr <$> Making.order b.pk cx i ((d.up ν).named.map fun y => (y.1, y.2.1)) y :
      Making.Octets G (Command (types G Unit) ⊕ Order G))) := by
    cases x
    exacts [.ret _, (quiet_order ..).map _]
  have st (u cx) : Still ((((d.step i (MoulinMajority.Sealed.OnBytes.Moves.Making.wire (G.static C)) u).via (MoulinMajority.Sealed.OnBytes.Moves.Wish.real i spare hedge)).serve (MoulinMajority.Sealed.OnBytes.Moves.RealKem.Purse.use K i) b).serve ((T.static index).serve b.pk cx) l) :=
    ⟨noDraw_serve (noDraw_serve ((MoulinMajority.Sealed.OnBytes.Moves.still_desk ..).via (quiet_real₀ _ _ _)).1 (fun _ _ => (quiet_use₀ ..).1) _) (fun _ _ => (quiet_noting ..).1) _⟩
  have st' (u cx) : Still ((running (Making.gear K G) i (((spare, hedge), upPurse b), d.up ν) u).via (T.oracle b.pk cx)) :=
    (Still.map _ ⟨noDraw_serve ((still_desk ..).via (quiet_real _ _ _)).1 (fun _ _ => (quiet_use ..).1) _⟩).via (quiet_oracle _ _ _)
  refine ⟨r.1.1, ((((spare, hedge), r.1.2), r.2.1), r.2.2), ?_, ?_, F.2.2.1, F.2.2.2, desk_keeps E.h i d u (b, l)⟩
  · refine (congrArg _ (served _ _ _ _ _)).trans ((fixed_eval _ (Still.map _ ((quiet_cohorts₀ _ _).bind fun cx => (so cx).bind fun u => (st u cx).map _)).1).trans (congrArg PMF.pure ?_))
    have e : r = _ := (ev_at ..).trans (ev_low ..)
    rw [e]
    simp only [eval_map, eval_bind, cohorts_same, hc]
    rcases x with y | y
    · rfl
    · simp only [Sum.elim_inr, eval_map]; rfl
  · refine (congrArg _ (served _ _ _ _ _)).trans ((fixed_eval _ (Still.map _ ((quiet_cohorts _ _).bind fun cx => (so' cx).bind fun u => (st' u cx).map _)).1).trans (congrArg PMF.pure ?_))
    have e : ev E.h' ((d.up ν).step (Making.gear K G) i (upInput u)) (upPurse b) = _ := (ev_at' ..).trans (ev_low' ..)
    have e' : Hop.eval o ((upBidden x).elim (pure ∘ .inl) fun y => (Sum.inr <$> Making.order b.pk cx i ((d.up ν).named.map fun y => (y.1, y.2.1)) y :
      Making.Octets G (Command (types G Unit) ⊕ Order G))) = upInput u := by
      rcases x with y | y
      · rfl
      · refine (eval_map ..).trans (congrArg Sum.inr ((congrArg (fun l => Hop.eval o (Making.order b.pk cx i l y.up)) ?_).trans (order_same ..).symm))
        simp only [MoulinMajority.Sealed.OnBytes.Moves.Desk.up, List.map_map]; rfl
    have hc' : Hop.eval o (T.cohorts (upState (T := T) (index := index) (K := K) ν ((((spare, hedge), d), b), l)).1.2.pk) = cx := hc
    simp only [eval_map, eval_bind, hc', e', running, Hop.via_map]
    rw [← e, F.1, F.2.1]; rfl
theorem sameTest_holds : SameTest := fun G C T index K ν o _ _ _ _ _ => by
  have (p : Moulin.Proof.Box.X Prop) : fixed o ((p.via fun z => (.ask (.inl (.inl z)) .ret : Prog (Oracle G) (Oracle.Ans G) _)).via (T.oracle (fun _ => []) fun _ => [])) =
      fixed (downTable ν o) ((p.via fun z => (.ask (.inl (.inl z)) .ret : Prog (MoulinMajority.Sealed.OnBytes.Moves.Oracle (G.static C)) (MoulinMajority.Sealed.OnBytes.Moves.Oracle.Ans _) _)).via ((T.static index).oracle (fun _ => []) (fun _ => []) fun _ => [])) := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg q.bind (funext ih)
    | ask z k ih => exact ih _
  exact this _

variable (C)
def downKeying : Keying G → MoulinMajority.Sealed.OnBytes.Moves.Keying (G.static C) | .run rid n => .run rid n | .echo n th e => .echo n th e | .mark l n v => .mark l.down n v
def downSpotted : Spot G → MoulinMajority.Sealed.OnBytes.Moves.Spot (G.static C)
  | .hash x => .hash x.down | .keyed k u => .keyed k (downKeying C u) | .draw h s => .draw h s | .nonce y i n => .nonce y i n | .secret y i n => .secret y i n
  | .seeds y th n => .seeds y th n | .streams k n => .streams k n | .bindKey k rid n => .bindKey k rid n | .bindSeed y u n c => .bindSeed y u n c
  | .dither y rid salt n c => .dither y rid salt n c | .markHash v a b y => .markHash v a b y | .cover l y v n => .cover l.down y v n | .audit rid y => .audit rid y
def downSaid (y : Said G) : MoulinMajority.Sealed.OnBytes.Moves.Said (G.static C) :=
  ⟨y.word.down C, y.cts, y.mark.map fun z => (z.1.down C, z.2), y.stored.map (·.down), y.name, y.trusts.map fun z => (z.1, z.2.down)⟩
def downBid : Making.Bid → MoulinMajority.Sealed.OnBytes.Moves.Making.Bid
  | .open p task period seed joins => .open p task period seed (joins.map (·.down)) | .copy p p' => .copy p p' | .feed p y => .feed p y.down
  | .file p k report y => .file p k report y
theorem oneToOne_holds : OneToOne := fun G C => by
  refine ⟨bijective_iff_has_inverse.2 ⟨Sum.map (downCommand C) downBid, fun x => ?_, fun x => ?_⟩, bijective_iff_has_inverse.2 ⟨downSaid C, fun x => ?_, fun x => ?_⟩,
    bijective_iff_has_inverse.2 ⟨fun b => ⟨b.seed, b.pk, b.made⟩, fun _ => rfl, fun _ => rfl⟩, bijective_iff_has_inverse.2 ⟨downSpotted C, fun x => ?_, fun x => ?_⟩, fun x => ?_⟩
  · rcases x with x | _ | _ | _ | _ <;> simp [upBidden, downBid, MoulinMajority.Sealed.OnBytes.Moves.Making.Bid.up, comp_def]
  · rcases x with x | _ | _ | _ | _ <;> simp [upBidden, downBid, MoulinMajority.Sealed.OnBytes.Moves.Making.Bid.up, comp_def]
  · simp [downSaid, MoulinMajority.Sealed.OnBytes.Moves.Said.up, comp_def]
  · simp [downSaid, MoulinMajority.Sealed.OnBytes.Moves.Said.up, comp_def]
  · rcases x with _ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [downSpotted, MoulinMajority.Sealed.OnBytes.Moves.Spot.up, downKeying, MoulinMajority.Sealed.OnBytes.Moves.Keying.up]
  · rcases x with _ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [downSpotted, MoulinMajority.Sealed.OnBytes.Moves.Spot.up, downKeying, MoulinMajority.Sealed.OnBytes.Moves.Keying.up]
  · rcases x with _ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
    case streams => exact bijective_iff_has_inverse.2 ⟨fun y u => y u.down, fun y => funext fun u => congrArg y (use_up_down u), fun y => funext fun u => congrArg y (use_down_up u)⟩
    all_goals exact bijective_id
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same
