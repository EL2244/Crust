import Moulin.QTwo
import Model.S2.Pub
import Model.S2.Count
/-! The game on the code is covered by the model, up to collisions, which are rare. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist Skel.Q E2E E2E.RO Fields MM Classical Orc
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Spec.Ops → Option Spec.SP → Lang.Store → Prop} {W : Num → Com} {G : Reg XQ Y}

namespace Two
theorem lift_gives {α : Type} {E : Env} {pad : Orc.Pad} {Ω : Pt → Big} {P : Orc α} {a : α} (h : Gives (oracleOf Ω E pad) P a)
    (w : World Lang.Store) : Gives Ω ((asXof P).via (stepP code W E pad) w) (a, w) := by
  induction P with
  | ret x => cases h; rfl
  | coin d k ih => exact h.elim
  | ask p k ih =>
    have g : Gives Ω (stepP code W E pad w (.xof p)) (Threshold.Ans.y (oracleOf Ω E pad p), w) :=
      (gives_askE Ω E pad p).bind (f := fun y => .ret (Threshold.Ans.y y, w)) rfl
    rw [asXof, Prog.via]
    exact g.bind (ih _ h)

def cI : RCall ⊕ KemQ K.toKem → Nat | .inl _ => 1 | .inr _ => 0
theorem upK_bud {α : Type} (P : KP K α) (n : Nat) : Budget cI (S2.upK P) n := by
  induction P generalizing n with
  | ret x => trivial
  | ask q k ih => rw [S2.upK]; exact ⟨Nat.zero_le _, fun a => by cases a with | inl _ => exact budget_fail _ _ | inr y => exact ih y _⟩
  | coin d k ih => exact fun b _ => ih b n
theorem rd_bud {α : Type} {c : RCall} {f : Big → S2.OK K α} {n : Nat} (h : ∀ b, Budget cI (f b) n) : Budget cI (S2.rd c f) (n + 1) :=
  ⟨Nat.le_add_left .., fun a => by cases a with | inl b => exact h b | inr _ => exact budget_fail _ _⟩
theorem tags_bud {α : Type} {v : Nat → Bytes} {th : Y} {i : Place} {w : Wt} (l : List (Place × Nat)) {f : List Bytes → S2.OK K α} {n : Nat}
    (h : ∀ r, Budget cI (f r) n) : Budget cI (S2.tagsP v th i w l f) (n + l.length) := by
  induction l generalizing f with
  | nil => exact h _
  | cons x l ih => exact rd_bud (n := n + l.length) fun a => ih fun r => h _
theorem box_bud (cd : Codec) (cm : Nat) (s : BSt K) (q : BQ K) : Budget cI (S2.boxP cd cm s q) q.isCall := by
  cases q with
  | ro c => exact rd_bud (n := 0) fun _ => trivial
  | derive h c => exact rd_bud (n := 0) fun _ => upK_bud _ _
  | enc sv tk i j p =>
    refine ⟨Nat.zero_le _, fun a => ?_⟩
    dsimp only
    split
    · split
      · exact rd_bud (n := 0) fun _ => trivial
      · split
        · exact budget_fail _ _
        · exact rd_bud (n := 0) fun _ => trivial
    · exact budget_fail _ _
  | encTo sv tk i j e => exact rd_bud (n := 0) fun _ => trivial
  | pair a b i j cx lo hi => exact rd_bud (n := 1) fun _ => rd_bud (n := 0) fun _ => upK_bud _ _
  | eval h c => exact rd_bud (n := 0) fun _ => trivial
  | check h c n tag => exact rd_bud (n := 0) fun _ => trivial
  | vkey th i w l => exact (tags_bud (n := 0) l fun _ => upK_bud _ _).mono (by simp [BQ.isCall])
  | «seal» sk th i w m hs => exact ⟨Nat.le_add_left 1 (hs.length + 1), fun a => by cases a with | inl _ => trivial | inr _ => exact budget_fail _ _⟩
  | _ => exact upK_bud _ _
theorem rec_bud (t : CT) (x : RCall ⊕ KemQ K.toKem) : Budget cI (S2.recT (fun _ => True) t x) (cI x) := by
  cases x with
  | inr q => exact ⟨Nat.le_refl _, fun _ => trivial⟩
  | inl c =>
    rw [S2.recT, if_neg fun n => n trivial]
    split
    · trivial
    · exact rd_bud (n := 0) fun _ => trivial
theorem stored_bud {α : Type} {R : S2.OReg K} (st : S2.KStep K) (cd : Codec) (cm : Nat) {T : QP R (BQ K) (BA K) α} {q n : Nat}
    (hq : T.Budget (fun _ => 0) 1 q) (hn : T.Budget BQ.isCall 0 n) (τ : Table Bytes Y) :
    (stored' st cd cm T τ).Budget (fun _ => 1) 1 (q + n) := by
  have a : ∀ s x, Budget cI (S2.realE (fun _ => True) cd cm s x) (0 + x.isCall) := fun s x =>
    budget_map (Prog.Budget.via rec_bud ((box_bud cd cm s x).mono (by omega)) _) _
  have b : ∀ k x, Budget (fun _ => 1) (S2.kemIn st k x) (cI x) := fun k x => by
    cases x with
    | inl c => exact ⟨Nat.le_refl _, fun _ => trivial⟩
    | inr y => exact fun _ _ => trivial
  exact (QP.Budget.via _ b (QP.Budget.via _ a (hq.add hn) _) _).map _
/-- Two calls that collide, if there are such. -/
noncomputable def pick (r : CT) : RCall × RCall :=
  if h : ∃ o : RCall × RCall, ∃ b b', look r o.1 = some b ∧ look r o.2 = some b' ∧ o.1 ≠ o.2 ∧ b.y = b'.y then choose h
  else (.key [] .wide, .key [] .wide)
theorem pick_wins {O : RCall → Big} {r : CT} (h : Tru O r) : ind (decide (Coll r)) ≤ (under O (collF Big.y (pick r))).E ind := by
  by_cases c : Coll r
  · obtain ⟨x, x', z, z', c⟩ := c
    have e : ∃ o : RCall × RCall, ∃ b b', look r o.1 = some b ∧ look r o.2 = some b' ∧ o.1 ≠ o.2 ∧ b.y = b'.y := ⟨(x, x'), z, z', c⟩
    obtain ⟨b, b', e1, e2, n, y⟩ := choose_spec e
    have k : (choose e).1 ≠ (choose e).2 ∧ (O (choose e).1).y = (O (choose e).2).y := ⟨n, by rw [← h _ _ e1, ← h _ _ e2]; exact y⟩
    rw [pick, dif_pos e, collF, under_ask, under_ask, under_ret, decide_eq_true k]
    exact ind_le_one _
  · rw [decide_eq_false c]; exact E_nonneg _ ind_nonneg
theorem coll_leQ {R : S2.OReg K} (st : S2.KStep K) (cd : Codec) (cm : Nat) {T : QP R (BQ K) (BA K) Bool} {q n : Nat}
    (hq : T.Budget (fun _ => 0) 1 q) (hn : T.Budget BQ.isCall 0 n) (τ : Table Bytes Y) :
    (((stored' st cd cm T τ).den id).run (lazy (univ Big)) []).E (fun r => ind (decide (Coll r.1.2.ro))) ≤
      4 * ((q + n + 4 : Nat) : Rat) ^ 3 / 2 ^ 512 := by
  have b := collφ (R := R) Big.y ⟨nodup_univ, mem_univ⟩ S2.Pb.y_chance _ _ ((stored_bud st cd cm hq hn τ).map fun r => pick r.2.ro)
  rw [Rat.div_def, Rat.one_mul, ← Rat.div_def] at b
  refine Rat.le_trans ?_ b
  unfold Q.val Dist.Pr
  rw [QP.den_bind_ofProg, den_map]
  refine lazy_le_of_under big_ne _ _ [] (fun r : Bool × BSt K => ind (decide (Coll r.2.ro))) ind fun O _ => ?_
  rw [under_bind, under_map, den_under, den_under]
  exact tru_via (fun x y => pick_wins y) _ _ _ nofun
end Two

theorem game_leQ {hW : ∀ d, (W d).Fit} {E : Env} {pad : Orc.Pad} {L : Lim} (hR : Refines code room Rep) (hE : envLaw.Supp E)
    (hp : Orc.goodPads.Supp pad) (A : QAdv G) (h1 : A.Budget Cmd.isCall 0 L.n) (h2 : A.Budget Cmd.isMake 0 L.k)
    (h3 : A.Budget Cmd.isKeyRun 0 L.r) (h4 : A.Budget Cmd.isKeygen 0 L.g) :
    runP (gameP code W E pad (A.den asXof)) ind ≤
      runP (modelQ code room W (setup W hW) E pad L A) fun r => ind r.1 + ind (decide (Coll r.2.1.ro)) := by
  refine runP_le _ _ _ _ fun Ω => ?_
  have g := Two.gives_readAll (oracleOf Ω E pad) G.y0 G.pts
  rw [modelQ, under_bind, gives_under (gives_onto (gives_askE Ω E pad) g), gameP, QP.den, via_bind, bind_bind, under_bind,
    gives_under (Two.lift_gives g _)]
  exact game_under hR hE hp _ (Two.born_budget _ h1 _) (Two.born_budget _ h2 _) (Two.born_budget _ h3 _) (Two.born_budget _ h4 _) Ω
theorem two_split (U : Setup) (L : Lim) (A : QAdv G) {qH q qR qM qA : Nat} (h : S2.Within2 (advQ code room W U A) qH q qR qM qA) :
    twoVal code room W U L A (fun r => ind r.1 + ind (decide (Coll r.2))) ≤
      S2.qsucc (Borne U) codec U L.cap ⟨L.n, L.k, L.r⟩ false (advQ code room W U A) (rforged (RSigned U)) +
        4 * ((q + (qR + 2 ^ 15 * qM) + 4 : Nat) : Rat) ^ 3 / 2 ^ 512 := by
  have one : ∀ E t τ, (((Two.stored' (kstep L.k) codec L.r (Two.game U L A E code room W t) τ).den id).run (lazy (univ Big)) []).E
      (fun r => ind r.1.1 + ind (decide (Coll r.1.2.ro))) ≤
      Q.val (univ Big) [] (S2.realU codec L.k L.r (Two.game U L A E code room W t) { τ := τ }) +
        4 * ((q + (qR + 2 ^ 15 * qM) + 4 : Nat) : Rat) ^ 3 / 2 ^ 512 := fun E t τ => by
    have c := S2.hopCountQ K (reg2 G) (Borne U) U L.cap ⟨L.n, L.k, L.r⟩ false _ _ (rforged (RSigned U)) (SK.onlyH_forged _) _ _ _ _ _ h E t
    rw [E_add]
    refine Rat.le_trans (Rat.add_le_add_left.2 (Two.coll_leQ _ _ _ c.1 c.2.2.1 τ)) (Rat.add_le_add_right.2 (le_of_eq' ?_))
    refine Eq.trans ?_ (congrArg (Q.val (univ Big) []) (Two.shut_map (st := kstep L.k) _ Prod.fst _)).symm
    unfold Q.val Dist.Pr
    rw [Two.den_map, E_run_map]
    rfl
  generalize hc : 4 * ((q + (qR + 2 ^ 15 * qM) + 4 : Nat) : Rat) ^ 3 / 2 ^ 512 = c at one
  have c0 : 0 ≤ c := hc ▸ (Rat.div_def .. ▸ Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.pow_nonneg Rat.natCast_nonneg)) (by decide +kernel))
  rw [Two.twoVal_eq]
  unfold S2.qsucc S2.around
  refine Rat.le_trans (E_mono _ fun E => Rat.le_trans (E_mono _ fun u => one E u.1 u.2) (Rat.le_trans (le_of_eq' (E_add ..))
    (Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)))) ?_
  rw [E_add]
  exact Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)
end Threshold.Moulin
