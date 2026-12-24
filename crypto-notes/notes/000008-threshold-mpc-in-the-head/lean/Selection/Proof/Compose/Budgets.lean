import Selection.Spec.Composition
import Selection.Proof.Threshold.Count
import Selection.Proof.Threshold.Key
/-! The honest coordinator meets its budgets, and a shifted key is stopped. -/
namespace Selection.Protocol
open Faest Selection.Thr Selection.Thr.Key Sanity
open Faest.Prog hiding pure bind
open Faest.Thr.Shamir (sumL prodL sumL_add sumL_single)
variable {G : Protocol}

theorem coordinator_cost {c : Call G → Nat} {u a b e : Nat} (hf : ∀ q, c (.fn q) ≤ u * one q.isHash)
    (ha : ∀ s g, c (.presign s g) ≤ a) (hb : ∀ s i Q m k, c (.round1 s i Q m k) ≤ b) (he : ∀ s i m x y, c (.round2 s i m x y) ≤ e)
    (p : Plan G) (msg default pk) : Cost (S := G.Api) c (coordinator G p msg msg default pk)
      (a + ((G.members p.Q).length * b + (u * (G.S.d + G.S.c) + p.R.length * e))) := by
  have loc {α n} {x : Prog G.S.All α} (h : x.AtMost Scheme.Query.isHash n) : Cost (S := G.Api) c (locally G x) (u * n) :=
    (cost_of h u).lift fun q => (cost_ask (S := G.Api) (.fn q)).le (hf q)
  have off {α : Type} (x : Prog G.S.O α) : Cost (S := G.Api) c (locally G (G.S.others x)) 0 :=
    loc (challenge_hash.others_hash G.S x)
  refine (spend_query (S := G.Api) (q := .presign _ _) fun r => ?_).le (Nat.add_le_add_right (ha _ _) _)
  cases r with
  | none => exact Nat.zero_le _
  | some blob =>
    refine (off _).bind0 fun _ => Cost.bind (cost_mapList fun i _ => ?_) fun _ =>
      (off _).bind0 fun _ => (loc (challenge_hash ..)).bind fun _ => Cost.bind (m := 0) (cost_mapList fun i _ => ?_) fun _ => off _
    · split
      · exact Nat.zero_le _
      · exact (cost_ask (S := G.Api) (.round1 ..)).le (hb ..)
    · split
      · exact Nat.zero_le _
      · exact (cost_ask (S := G.Api) (.round2 ..)).le (he ..)

theorem coordinator_calls {G : Protocol} {p : G.S.Query → Bool} {c e : Nat} (hm : ∀ m, (G.S.others (G.mu m)).AtMost p 0)
    (hd : ∀ pk m, (G.S.others (G.digest pk m)).AtMost p 0) (hc : ∀ pub a μ, (G.S.challenge pub a μ).AtMost p c)
    (he : ∀ pub a μ R z, (G.S.others (G.S.enc pub a μ R z)).AtMost p e) (plan msg default pk) :
    (coordinator G plan msg msg default pk).AtMost (Call.isFn p) (c + e) := by
  have loc {α n} {x : Prog G.S.All α} (h : x.AtMost p n) : (locally G x).AtMost (Call.isFn p) n :=
    h.lift fun q => atMost_ask (S := G.Api) (.fn q)
  refine Count.query0 rfl fun r => ?_
  cases r with
  | none => trivial
  | some blob =>
    exact Count.bind0 (loc (hd ..)) fun _ => Count.bind0 (atMost_mapList (n := 0) fun _ _ => by split <;> first | trivial | exact fun _ => trivial) fun _ =>
      Count.bind0 (loc (hm _)) fun _ => (loc (hc ..)).bind fun _ =>
        Count.bind0 (atMost_mapList (n := 0) fun _ _ => by split <;> first | trivial | exact fun _ => trivial) fun _ => loc (he ..)

theorem onBox_count {p : Call G → Bool} {B first earlier} {A : G.Forger} {n pk sh} (h : (A pk).AtMost p n) :
    (onBox G B first earlier A pk sh).AtMost (BoxCall.leadsTo p) n := by
  refine Count.bind0 (cost_iff.1 (cost_mapList (n := 0) fun _ _ => cost_ask (S := G.BoxApi B) (.check ..))) fun _ =>
    Count.query0 rfl fun _ => h.lift fun q => ?_
  cases q with
  | presign => exact Count.query1 fun r => by cases r <;> trivial
  | _ => exact atMost_ask (S := G.BoxApi B) _

theorem honestBudgets : HonestBudgets := by
  intro G p msg default B first earlier A q
  have get {r : Call G → Bool} (u a b e n) (hf : ∀ q, one (r (.fn q)) ≤ u * one q.isHash) (ha hb he)
      (hn : a + ((G.members p.Q).length * b + (u * (G.S.d + G.S.c) + p.R.length * e)) ≤ n) (pk) : (A pk).AtMost r n :=
    cost_iff.1 (((coordinator_cost (c := fun q => one (r q)) hf ha hb he p msg default pk).map _).le hn)
  have hA : Bounded Scheme.Query.isHash A q := fun pk =>
    ⟨get 1 0 0 0 _ (fun _ => Nat.le_of_eq (Nat.one_mul _).symm) (fun _ _ => Nat.le_refl _) (fun _ _ _ _ _ => Nat.le_refl _)
        (fun _ _ _ _ _ => Nat.le_refl _) (by simp [q]) pk,
      get 0 0 0 0 _ (fun _ => Nat.zero_le _) (fun _ _ => Nat.le_refl _) (fun _ _ _ _ _ => Nat.le_refl _)
        (fun _ _ _ _ _ => Nat.le_refl _) (by simp) pk,
      get 0 1 0 0 _ (fun _ => Nat.zero_le _) (fun _ _ => Nat.le_refl _) (fun _ _ _ _ _ => Nat.le_refl _)
        (fun _ _ _ _ _ => Nat.le_refl _) (by simp [q]) pk,
      get 0 0 1 0 _ (fun _ => Nat.zero_le _) (fun _ _ => Nat.le_refl _) (fun _ _ _ _ _ => Nat.le_refl _)
        (fun _ _ _ _ _ => Nat.le_refl _) (by simp [q]) pk,
      get 0 0 0 1 _ (fun _ => Nat.zero_le _) (fun _ _ => Nat.le_refl _) (fun _ _ _ _ _ => Nat.le_refl _)
        (fun _ _ _ _ _ => Nat.le_refl _) (by simp [q]) pk⟩
  have off {α : Type} (x : Prog G.S.O α) := challenge_hash.others_hash G.S x
  refine ⟨hA, fun pk sh => ⟨?_, onBox_count (hA pk).1, onBox_count (hA pk).2.1, onBox_count (hA pk).2.2.1,
    onBox_count (hA pk).2.2.2.1, onBox_count (hA pk).2.2.2.2⟩, fun v hv =>
    ⟨off _, fun _ _ _ => off _, fun _ => off _, fun _ _ => off _, challenge_hash G.S, fun _ _ _ _ _ => off _, hv⟩⟩
  refine ((cost_iff.1 (cost_mapList (n := 1) fun _ _ => cost_ask (S := G.BoxApi B) (.check ..))).mono (by omega)).bind fun _ =>
    Count.query1 (S := G.BoxApi B) (q := .check ..) fun _ => atMost_lift_zero (fun q => ?_) _
  cases q with
  | presign => exact Count.query0 rfl fun r => by cases r <;> trivial
  | _ => exact Count.query0 rfl fun _ => trivial

theorem weight_ne_zero (hG : G.Valid) (l : List G.Party) (i) : G.weight l i ≠ 0 := by
  have := hG.isField
  have one := (GF.zero_ne_one_of_pos hG.pos).symm
  unfold weight GF.prodOver
  induction List.finRange G.n with
  | nil => exact one
  | cons j js ih =>
    refine GF.mul_ne_zero ?_ ih
    dsimp only
    split
    · next h =>
      refine GF.mul_ne_zero (hG.nonzero j) fun z => one ?_
      rw [← GF.mul_inverse fun e => h.2 (hG.distinct _ _ (GF.add_eq_zero_iff.1 e)), z, GF.mul_zero]
    · exact one

theorem Sanity.shiftIsStopped : ShiftIsStopped := fun G hG hc B hB first nd len i hi hic e he F f sid default => by
  have h := keyCheckSound G hG hc B hB F f (shifter G B first i e sid default) 1
    (fun _ _ => Count.query1 (S := G.BoxApi B) (q := .check ..) fun _ => Count.query0 rfl fun r => by cases r <;> trivial)
    fun o => .pure (o.2.1.1 == [true])
  rw [Nat.mul_one] at h
  have shifted (sh : G.Party → G.Tagged) : G.input sh first (.ofFn fun j => plus ((G.leak sh j).getD zeros)
      (if j = i then e else zeros)) ≠ G.interpolate first sh := fun eq => he (vext fun c => by
    have := congrArg (·[c]) eq
    simp only [input, interpolate_get] at this
    rw [sumL_congr (g := fun j => G.weight first j * (sh j)[c] + if j = i then G.weight first i * e[c] else 0) fun j _ => by
      by_cases a : j = i
      · subst a; simp only [hic, ite_true, get_ofFn, leak, Option.getD_some, plus_get, GF.mul_add]
      · by_cases b : j ∈ G.corrupt <;>
          simp only [a, b, ite_true, ite_false, get_ofFn, leak, Option.getD_some, plus_zeros, GF.add_zero],
      sumL_add, sumL_single nd hi fun j h => ite_eq_right h, ite_eq_left rfl, GF.add_comm] at this
    rw [zeros_get]
    exact (hG.field _ _ (cancel (this.trans (GF.zero_add _).symm))).resolve_left (weight_ne_zero hG first i))
  have zero : G.S.probWith F (G.withPrf f (G.play (G.ofBox B (shifter G B first i e sid default))) >>=
      fun o => .pure (o.2.1.1 == [true])) = 0 := by
    simp only [probWith_eq, bind_eq, pure_eq, ex_bind, ex_pure, ex_withPrf, play, ofBox, shifter, share_eq, X_bind, X_pure,
      X_call F (passes_real f), simulate_bind, simulate_query, simulate_pure, boxSimulator, nd, len, shifted, and_self, not_true,
      ite_false, (((Faest.Thr.samples_random _).vec _).vec _).simulate, (Faest.Thr.samples_random _).simulate,
      (Faest.Thr.samples_bits _).simulate, List.nil_append, List.getD_cons_zero, Bool.false_eq_true, not_false_eq_true, ite_true,
      X_samples _ _ (((Faest.Thr.samples_random _).vec _).vec _), X_samples _ _ (Faest.Thr.samples_random _),
      X_samples _ _ (Faest.Thr.samples_bits _), avg_const]
    exact (ex_const ..).trans (ind_false nofun)
  rwa [zero, Rat.zero_add] at h

theorem Sanity.degreesFit : DegreesFit := fun _ _ => ⟨fun h => by simp [Box.Fits, h], fun h => by simp [Box.Fits, h]⟩

end Selection.Protocol
