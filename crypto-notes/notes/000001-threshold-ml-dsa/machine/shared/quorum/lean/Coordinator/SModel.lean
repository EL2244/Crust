import Coordinator.SDef
import Coordinator.FFin
import Coordinator.CTop
set_option exponentiation.threshold 400
/-! The claims of both games under one tail, test and ghost. -/
namespace Threshold.Moulin.Out.S
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical Lang Orc
open Skel (Prog)
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Store → Prop} {R J : Coordinator} {ask : Lang.Proc}
  {Rep' : Ops → Option (Sheet × PhaseCoord) → Store → Prop} {RepJ : Option (Case × DisputeCoord) → Store → Prop} {W : Num → Com}
  {hW : ∀ d, (W d).Fit} {c : Docket × Octets} {w : World Store} {Ω : Pt → Big} {E : Env} {pad : Orc.Pad} {σ : Shadow} {t : RWorld K}
  {b : BK} {gs : List (Option SP)} {fs : List (Id × File)} {L u : Lim}

theorem then_gives (l : List Pt) {k : (Pt → Big) → PP Unit} (h : ∀ Ω', Gives Ω (k Ω') ()) : ∀ Ω₀, Gives Ω (thenG l k Ω₀) () := by
  induction l with
  | nil => exact h
  | cons y l ih => exact fun _ => ih _
theorem ghostS_few (x : Seen) : (ghostS Rep' W c w x).Budget (fun _ => 1) (2 ^ 30) :=
  ((budget_then (n := 2 + 0) _ (fun _ => budget_then (n := 0) (k := fun _ => .ret ()) _ (fun _ => trivial) _) _).bind fun _ =>
    F.ghostD_small).mono (show 2 + (2 + 0) + 2 ^ 23 ≤ _ by decide)
theorem ghostS_sub (x : Seen) : asks Ω (ghostJ W (plaintOf c (suit x.1).1 (suit x.1).2.1) w (true, x.1.phaseCoord.1)) ⊆ asks Ω (ghostS Rep' W c w x) ∧
    asks Ω (F.ghostD Rep' c.1 w (suit x.1).2.2) ⊆ asks Ω (ghostS Rep' W c w x) := by
  have g : Gives Ω (ghostJ W (plaintOf c (suit x.1).1 (suit x.1).2.1) w (true, x.1.phaseCoord.1)) () :=
    then_gives _ (fun _ => then_gives _ (k := fun _ => .ret ()) (fun _ => rfl) _) _
  rw [ghostS, asks_bind g]
  exact ⟨List.subset_append_left .., List.subset_append_right ..⟩
theorem tailS_short (W U a) : (tailS W U a).Budget RCmd.isHash 0 ∧ (tailS W U a).Budget RCmd.isRo 0 ∧ (tailS W U a).Budget RCmd.isMsg (256 - 2) ∧
    (tailS W U a).Budget RCmd.isKeyed 0 :=
  ⟨(SR.rows_budget U (m := 0) (fun _ _ _ => rfl) _).bind (m := 0) fun _ => trivial, (SR.rows_budget U (m := 0) (fun _ _ _ => rfl) _).bind (m := 0) fun _ => trivial,
    ((SR.rows_budget U (m := 1) (fun _ _ _ => rfl) _).mono (m := 254) (by decide)).bind (m := 0) fun _ => trivial,
    (SR.rows_budget U (m := 0) (fun _ _ _ => rfl) _).bind (m := 0) fun _ => trivial⟩
attribute [local irreducible] pleadAll rctrl in
theorem tailS_rare (W U cap np nk cm) (h : np ≤ 2 ^ 120) (A : RAdv K ((Docket × Octets) × Shadow)) :
    rplay U cap np false (Borne U) (fun E => (A E).bind (tailS W U)) (finS U) (boxESys K codec nk cm) ≤ cap.run * (1 / 2 ^ 384) := by
  have r := SR.rows_ref codec U cap np nk cm h fun E => (A E).map fun a => (a.1.1.d.val, yAt a.1.2.nat 0)
  have e : rplay U cap np false (Borne U) (fun E => ((A E).bind (tailS W U)).bind .ret) (fun _ y _ => .ret y.1) (boxESys K codec nk cm) =
      rplay U cap np false (Borne U) (fun E => ((A E).map fun a => (a.1.1.d.val, yAt a.1.2.nat 0)).bind (pleadAll U)) asSaid (boxESys K codec nk cm) := by
    unfold rplay rprog tailS asSaid
    simp only [Prog.map, via_bind, bind_bind, ret_bind, Prog.via]
  have o := SR.rplay_or (U := U) cap np (Borne U) (fun E => (A E).bind (tailS W U)) (fun _ _ t => ¬ RReady U t) (fun _ y _ => .ret y.1) (boxESys K codec nk cm)
  have y := ready_ref codec U cap np nk cm h fun E => (A E).bind (tailS W U)
  have k := SR.keys_ref codec U cap np nk cm h (fun E => (A E).bind (tailS W U)) (fun _ y t => y.1 = true ∨ ¬ RReady U t) (·.2)
  rw [e] at o
  refine Rat.le_trans k (Rat.le_trans (Skel.le_of_eq' (congrArg (rplay U cap np false _ _ · _) (funext fun _ => funext fun y => funext fun t => ?_)))
    (Rat.le_trans o (Rat.le_trans (Rat.add_le_add_left.2 r) (Rat.le_trans (Skel.le_of_eq' ((Rat.add_zero _).trans (congrArg (rplay U cap np false _ _ · _)
      (funext fun _ => funext fun _ => funext fun _ => congrArg Prog.ret (decide_eq_decide.2 .rfl))))) y))))
  split
  · next a => exact congrArg Prog.ret (by simp only [a, not_false_eq_true, or_true, decide_true])
  · next a => exact congrArg Prog.ret (by simp only [a, or_false, Bool.decide_eq_true])
variable (h : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w σ t b gs fs u)
include h
theorem rows_good (d : Num) (nm : Y) : ∀ (G : List (Fin 128)) {b₁ : BK}, Ext b b₁ → Good Ω b₁ → ∃ r b₂,
    Gives Ω (playR codec L (setup W hW) E (rowsAt d.val nm G) t b₁) ((r, t), b₂) ∧ Good Ω b₂
  | [], b₁, _, gd => ⟨[], b₁, rfl, gd⟩
  | l :: G, _, g, gd =>
    let ⟨_, _, g1, g2, g3, _⟩ := cr_row (L := L) h d nm l g gd
    let ⟨_, b₃, k1, k2⟩ := rows_good d nm G (g.trans g2) g3
    ⟨_, b₃, st_play_ask g1 (st_play_map k1 _), k2⟩
theorem tailS_gives : ∃ y b' v b'', Gives Ω (playR codec L (setup W hW) E (tailS W (setup W hW) (c, σ)) t b) ((y, t), b') ∧ Ext b b' ∧
    Gives Ω ((finS (setup W hW) E y t).via (boxP codec L.k L.r) b') (v, b'') ∧ (v = true ∨ Coll b''.1.ro ∨ (¬ Coll b.1.ro ∧ RReady (setup W hW) t ∧
      Keyed W (setup W hW) (opsOf Ω E) w gs fs (c.1.hs.take 128)) ∧ Filed (opsOf Ω E) (fun k => ansAt (opsOf Ω E) W fs (c.1.d, k)) (W c.1.d) c.1.d
        (yAt c.2.nat 0) fun k => fileAt fs (c.1.d, k) (bytesOf (yAt c.2.nat 0))) := by
  obtain ⟨v0, b', g, ext, k⟩ := rows_gives (L := L) h c.1.d (yAt c.2.nat 0)
  obtain ⟨_, b₂, g', gd⟩ := rows_good (L := L) h c.1.d (yAt c.2.nat 0) (List.finRange 128) (.refl b) h.good
  rw [show b₂ = b' from congrArg Prod.snd ((st_play_map g' _).unique g)] at gd
  obtain ⟨v, b'', k1, k2, k3⟩ := keys_gives (L := L) h ext gd (fun _ (y : Bool × List Nat) t => y.1 = true ∨ ¬ RReady (setup W hW) t) (l := (·.2))
    (y := (v0, numbers c.1.hs σ)) (hs := c.1.hs) rfl
  refine ⟨_, b', v, b'', st_play_map g _, ext, k1, k3.imp_right fun q => Classical.or_iff_not_imp_left.2 fun n => ?_⟩
  obtain ⟨a, ky⟩ := q.resolve_left n
  exact ⟨⟨fun e => n (coll_ext e (ext.trans k2)), Classical.not_not.1 fun e => a (.inr e), ky⟩,
    (k.resolve_left fun e => a (.inl e)).resolve_left fun e => n (coll_ext e k2)⟩
variable (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad)
include hR hE hp
theorem phase_core (hL : Laid code Rep) (hS : Serves R ask Rep') (hF : F.Firsts Rep') (H : F.Found) (hB : Bytewise Rep') (c : Docket × Octets) (B) :
    Always (oracleOf Ω E pad) (fun x => IsBytes x.x.1 ∧ (x.x.1 ≠ [] → F.pj x.r < min c.1.S.length 128 ∧ (x.x.1.head? = some 3 → 32 ≤ x.x.1.length)) ∧
      (F.bad W c w x = true → ¬ w.NoGood W ∧
      (¬ Coll b.1.ro ∧ RReady (setup W hW) t ∧ Keyed W (setup W hW) (opsOf Ω E) w gs fs (c.1.hs.take 128) →
        Clash Ω (asks Ω (F.ghostD Rep' c.1 w x.r.2.phaseCoord))))) ((c.1.play code R W w B).bind (F.look code ask W c w)) :=
  (F.found_core hR hL hS hF H hE hp h c B).mono fun x q => ⟨if e : x.x.1 = [] then e ▸ Hon.ib_nil else
    let ⟨_, _, _, _, _, _, _, a, v⟩ := (q.1 e).2; v ▸ hB _ _ _ _ a _ _ _, fun e => ⟨(q.1 e).1, fun z => by
      obtain ⟨o, _, _, _, _, _, _, -, v⟩ := (q.1 e).2
      rw [v] at e z ⊢
      obtain ⟨-, a1, a2, y, r, a3, a4⟩ := F.cl_split (o := o) (F.claim_nil.1 e) default []
      rw [a1] at z ⊢
      rw [List.length_append, a2 (a4.1 (by rw [a3] at z; exact Option.some.inj z))]
      omega⟩, q.2⟩
theorem disputeCoord_core (hJ : Sits J RepJ) (p : Plaint) (B) : Always (oracleOf Ω E pad) (fun x => x.1 = true → ¬ w.NoGood W ∧
    (Filed (opsOf Ω E) (fun k => ansAt (opsOf Ω E) W fs (p.d, k)) (W p.d) p.d (yAt p.file.nat 0) (fun k => fileAt fs (p.d, k) (bytesOf (yAt p.file.nat 0))) →
      Clash Ω (asks Ω (ghostJ W p w x)))) (coreJ code J W p w B) := by
  refine .bind ((C.play_ends hR hJ hE hp h B).mono fun z e => ?_)
  have N : (W p.d).N ≤ 128 := (hW _).2.2.2.1
  obtain ⟨v, hv, gv⟩ := C.rest_gives (p := p) hR hE hp h z fun l m => Nat.lt_of_lt_of_le (m := (W p.d).N) (e.elim
    (fun ⟨_, _, _, a, c⟩ => List.mem_range.1 (List.mem_filter.1 (c.told.good.subset (a.eqs.2.1 ▸ m))).1) fun a => (a.2.2 l m).1) (by omega)
  refine .of_gives gv fun lost => ?_
  rcases e with ⟨c, y, rd, a, e⟩ | ⟨ex, a, -⟩
  case inr => exact absurd (of_decide_eq_true lost) (C.dead_wins h ex a hv)
  obtain ⟨nb, hd, sl⟩ := C.case_wins h (tied Ω hE hp) rd a e hv (of_decide_eq_true lost)
  refine ⟨nb, fun k => ?_⟩
  rw [(C.reads_facts (W := W) rd).2.1] at k
  obtain ⟨x, st, f, es, ft, pr, na⟩ := sl k
  rw [show y.D.key = _ from hJ.key _ _ a.phaseCoord] at ft
  exact C.ghostJ_clash h rd hd es f ft.1 pr fun q => na (q ▸ ft.2)
end Threshold.Moulin.Out.S
