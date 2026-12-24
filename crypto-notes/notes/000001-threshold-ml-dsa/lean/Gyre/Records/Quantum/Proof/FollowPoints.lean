import Gyre.Records.Quantum.Proof.FollowTestCore
import Gyre.Records.Quantum.Proof.FollowLate
import Gyre.Records.Quantum.Proof.FollowMove
import Gyre.Records.Quantum.Proof.FollowAlgebra
import Gyre.Reshare.Proof.Other
import Gyre.Keyed.Quantum.Proof.FollowPoints
/-! # Follows: the points that a test gives in game 3, on the shadow and in the late game -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay embed_flat' trim_sub trim_trim)
open Gyre.Engine (Valid)
open scoped BigOperators
variable {p : Setup} {π : Primitives}

theorem trim_at' (c : Committee p) (r : ℕ) (d : Rows p (Poly p)) (j) : trim r (fun t => c.at (trim r d t) j) = fun t => c.at (trim r d t) j := by
  funext t; simp only [trim]; split <;> simp [Committee.at]
theorem trim_filler' (r : ℕ) (c : Committee p) (o : Fin (p.f + 1) → Ext Fq) (j : Party p) : trim r (filler c o j) = filler c o j := by
  funext t; simp only [trim, filler]; split
  · next c => rw [if_neg (by omega)]
  · rfl
theorem total_filler' (γ : Ext Fq) (c : Committee p) (σ : Fin (p.f + 1) → Ext Fq) (j : Party p) :
    total γ (filler c σ j) = ∑ e, c.point j ^ e.val • σ e := by
  rw [total, sum_eq_zero fun t ht => by
    have := mem_range.1 ht
    simp [nth, filler, show t < p.rows + 16 by omega, show ¬ p.rows ≤ t by omega], add_zero]
  funext c
  simp [Ext.read, nth, filler]
theorem trim_gaps {r c M j} {u : Party p → Rows p Fq} (h : gaps r c M j u = u) (l) : trim r (u l) = u l := by
  rw [← h]; unfold gaps; split
  · funext t; simp [trim]
  · exact trim_trim ..
theorem cut_trim (ω : Coins p) (c : Committee p) (r n t) : c.cut (trim r (dealt ω c n) t) = trim r (dealt ω c n) t := by
  funext k; simp only [trim, dealt]; split <;> simp +contextual [Committee.cut]
theorem roll_count (c : Committee p) (M : Hellos p π) : (roll c (listed M)).length = Late.count (κ := kinds p π) M :=
  (ranked_length ..).trans (by simp [listed, Late.count])
section Reads
variable {T : Table p π} {z : Seeds p.N π} {ν : ℕ → Digest} {m : Mem p π} {sid : Digest} {i l : ℕ}
theorem rd_stream_open (h : ¬ m.Dealt sid i) (inl k) : rd T z ν inl m (.stream k sid i l) = T (.inl (.stream k sid i l)) := by
  unfold rd look; simp only [if_true, h, and_false, if_false]; rfl
theorem rd_kappa_open (h : ¬ m.Dealt sid i) (inl k) : rd T z ν inl m (.kappa k sid i l) = T (.inl (.kappa k sid i l)) := by
  unfold rd look; simp only [if_true, h, and_false, if_false]; rfl
theorem rd_stream_own (h : l ≤ p.T) (hd : m.Dealt sid i) : rd T z ν True m (.stream (T.keys (sid, i) l) sid i l) =
    ((m.streams (sid, i)).2 l).elim id (inlay (m.streams (sid, i)).1) (T (.inr (.inr (.inl (.stream (T.keys (sid, i) l) sid i l))))) := by
  unfold rd look
  simp only [if_true, h, hd, and_self, drawn, side, priv, call, Prog.map_eq, Prog.bind_eq, Prog.bind, evalT]
  erw [if_pos rfl]; rfl
end Reads
variable [Inhabited π.kem.EK] {T : Table p π} {z : Seeds p.N π} {ω : Late.Draws (kinds p π)} {u : Mem p π × Log p π}
  {v : Mem p π × Late.State (kinds p π)} {enc : Use × Digest → Bytes} {mat : Rho → Vec 6 Fq → List Fq}
theorem Fine.sizes {ν inl} {m : Mem p π} {l n x b} (F : Fine T z ν inl m l n x) (hb : x.batch = some b) :
    (∀ i, (Typed.listed b.M i).isSome → i ∈ x.duty.who.com.members) ∧ x.duty.who.com.f + 1 ≤ #{i | (Typed.listed b.M i).isSome} := by
  have := (F.listed b hb).2.2.1; have := F.ok.2.1
  simp only [Typed.listed, Option.isSome_map]
  exact ⟨F.within b hb, by omega⟩
variable (R : Rel T z ω u v) (S : Sound T z (nth ω.2) True enc u.1 u.2) (hr : p.rows ≤ 2 ^ 24)
include R S hr
/-- The streams and polynomials of an honest dealer in game 3. -/
theorem dealer_rows {k : ℕ} {y b} (hy : u.1.state.procs[k]? = some y) (hb : y.batch = some b) :
    let r := y.duty.rows b.M; let c := y.duty.who.com; let it := v.1.items (b.sid, y.num y.party)
    gaps r c (listed b.M) y.party it = it ∧
    (∀ l, (b.M l).isSome → streamAt T z (nth ω.2) True u.1 y b l = (fun t => c.at (trim r (dealt ω.1 c k) t) l) - it l) ∧
    polyAt T z (nth ω.2) True u.1 y b = trim r (dealt ω.1 c k) := by
  intro r c it
  have F := S.procs k y hy
  obtain ⟨_, _, _, hy'⟩ := R.shadow hy
  have g := (R.filled k y _ hy hy' b hb _ (F.dealt b hb).2.1).1
  have s (l) (hl : (b.M l).isSome) : streamAt T z (nth ω.2) True u.1 y b l = (fun t => c.at (trim r (dealt ω.1 c k) t) l) - it l := by
    unfold streamAt
    rw [if_pos hl, (F.dealt b hb).1 l hl, rd_stream_own (F.num_le (F.within b hb l hl)) (S.dealt_own (List.mem_of_getElem? hy) hb),
      R.streams k y hy b hb]
    dsimp only
    erw [Alg.byList_num F.ok (F.within b hb) _ hl]
    refine (Alg.spread_inlay (r := r) (min_le_left ..) hr _ _).trans ((trim_sub ..).trans ?_)
    exact congrArg₂ _ (trim_at' ..) (trim_gaps g l)
  refine ⟨g, s, funext fun t => through_eq F.ok (F.sizes hb).1 (F.sizes hb).2 _ (cut_trim ..) fun l hl => ?_⟩
  have : it l = 0 := (congrFun g l).symm.trans (if_pos hl)
  rw [s l (by simpa [listed] using seeded_listed hl), this, sub_zero]
variable {n : ℕ} {x : Proc p π} {b : Batch p π} {D : Finset (Party p)} {h : Party p → Option (Head p)} {w : Party p → Option (Parcel π)}
  {t : Sigs p π} {a : Party p → Option (π.kem.CT × Key)} {l' : Log p π} (s₁ : Vec 5 Fq) (mi : Rows p Fq) (pt : Party p → Rows p Fq)
variable (hz : Apart z) (he : Function.Injective enc) (hx : u.1.state.procs[n]? = some x)
  (hx' : v.1.state.procs[n]? = some { x with s1 := s₁, mine := mi, points := pt }) (hb : x.batch = some b)
  (af : After T u.2 l' (testA x b h w)) (hc : ¬ Clash l') (hs : signedV T z enc u.1.book x.duty.who b.sid h t) (ho : formV T x b D h w)
  (ke : keysV (cut T v.2) z 0 True v.1 { x with s1 := s₁, mine := mi, points := pt } b w a = keysV T z (nth ω.2) True u.1 x b w a)
include hz he hx hx' hb af hc hs ho ke
/-- An honest dealer's header passes in game 3 at the dealer's true points, and on the shadow. -/
theorem honest_point {i k} (hi : i ∉ p.C) (hk : h i = some k) : let c := x.duty.who.com
    ∃ (m : ℕ) (y : Proc p π), u.1.state.procs[m]? = some y ∧ y.party = i ∧ y.batch = some b ∧ y.own.map (·.1) = some k ∧
      pointsV T z (nth ω.2) True u.1 x b w a i = (fun t => c.at (trim (x.duty.rows b.M) (dealt ω.1 c m) t) x.party) ∧
      ∑ e, c.point x.party ^ e.val • coefficients c (listed b.M) i k.sums e =
        total (gammasV T c b.sid h i) (pointsV T z (nth ω.2) True u.1 x b w a i) ∧
      ∑ e, c.point x.party ^ e.val • coefficients c (listed b.M) i k.sums e = total (gammasV T c b.sid h i)
        (pointsV (cut T v.2) z 0 True v.1 { x with s1 := s₁, mine := mi, points := pt } b w a i) := by
  dsimp only
  have hxm := List.mem_of_getElem? hx
  have F := S.procs n x hx
  have hc₀ : ¬ Clash u.2 := fun q => hc (q.mono af.1.subset)
  have op := ho.1.2.2.2 i
  rw [hk] at op
  have hM : (b.M x.party).isSome := by rw [(F.listed b hb).2.1]; rfl
  have pass {m y} (hy : u.1.state.procs[m]? = some y) (e₁ : y.party = i) (e₂ : y.batch = some b) (e₃ : y.own.map (·.1) = some k)
      (e₄ : SameTask y.duty x.duty) : ∑ e, x.duty.who.com.point x.party ^ e.val • coefficients x.duty.who.com (listed b.M) i k.sums e =
        total (gammasV T x.duty.who.com b.sid h i)
          fun t => x.duty.who.com.at (trim (x.duty.rows b.M) (dealt ω.1 x.duty.who.com m) t) x.party := by
    obtain ⟨-, -, q⟩ := dealer_rows R S hr hy e₂
    have F' := S.procs m y hy
    rw [gammasV, if_pos ⟨F.ok, (F.sizes hb).1 i op.2.1⟩, hk, ← e₄.who, ← e₄.rows]
    rw [(F'.dealt b e₂).2.1] at e₃
    obtain rfl := Option.some.inj e₃
    subst e₁
    simp only [headAt]
    rw [q, Alg.coefficients_values F'.ok (F'.sizes e₂).1 (F'.sizes e₂).2 (Alg.cut_header _ (fun _ => cut_trim ..) _), Reshare.header_passes',
      trim_trim]
    rfl
  by_cases e : i = x.party
  · subst e
    have hw : w x.party = none := ho.1.2.2.1
    have e₃ : x.own.map (·.1) = some k := ho.2.symm.trans hk
    have pv : pointsV T z (nth ω.2) True u.1 x b w a x.party =
        fun t => x.duty.who.com.at (trim (x.duty.rows b.M) (dealt ω.1 x.duty.who.com n) t) x.party := by
      simp only [pointsV, keysV, hw, Option.elim, if_true]
      rw [(F.dealt b hb).2.2.1, (dealer_rows R S hr hx hb).2.2]
    refine ⟨n, x, hx, rfl, hb, e₃, pv, pv ▸ pass hx rfl hb e₃ (S.job_eq hc₀ hxm hxm rfl), ?_⟩
    obtain ⟨o, h₁, rfl⟩ := Option.map_eq_some_iff.1 e₃
    have := (R.filled n x _ hx hx' b hb o h₁).2.1
    simp only [pointsV, keysV, hw, Option.elim, if_true]
    dsimp only at this
    rw [this, total_filler']
  have sg := hs i
  rw [hk] at sg
  obtain ⟨y, dy, e₃⟩ := S.head he af hc hxm hb hi op.2.2.1 (.inl ⟨i, k, hk, rfl⟩) sg
  obtain ⟨e₂, e₄, hw, hw'⟩ := S.parcel af hc hxm hb dy (e₃.trans hk.symm) e (.inr ⟨i, rfl⟩) ho.1
  obtain ⟨m, hy⟩ := List.getElem?_of_mem dy.1
  obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.1 hw'
  have kv : keysV T z (nth ω.2) True u.1 x b w a i = some (y.out x.party) := by
    unfold keysV; rw [hc']; exact S.unmask hz hc₀ hxm hb dy (hw.symm.trans hc') _
  have ky := S.key_at hc₀ hxm hb dy hM
  have dl := (S.dealt_iff hc₀ hxm hb ((F.sizes hb).1 i op.2.1)).2 ⟨y, dy⟩
  obtain rfl := dy.2.1
  obtain ⟨g, st, q⟩ := dealer_rows R S hr hy e₂
  replace st := st x.party hM
  have item : embed (x.duty.rows b.M) c.item = v.1.items (b.sid, y.num y.party) x.party := by
    have := hw.symm.trans hc'
    simp only [parcelAt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at this
    obtain ⟨_, -, _, -, rfl⟩ := this
    dsimp only
    rw [← e₄.rows]
    split
    · rename_i hl; rw [← congrFun g x.party, gaps, if_pos hl]; funext t; simp [embed]
    · rw [embed_flat' (r := y.duty.rows b.M) (min_le_left ..), q, st]
      refine Eq.trans (congrArg _ ?_) (trim_gaps g _)
      funext t; simp
  have pv : pointsV T z (nth ω.2) True u.1 x b w a y.party =
      fun t => x.duty.who.com.at (trim (x.duty.rows b.M) (dealt ω.1 x.duty.who.com m) t) x.party := by
    simp only [pointsV, kv, hc', item]
    rw [streamAt, if_pos hM] at st
    rw [← e₄.who, ← e₄.rows, ← e₄.num, st, sub_add_cancel]
  have ps := pass hy rfl e₂ e₃ e₄
  refine ⟨m, y, hy, rfl, e₂, e₃, pv, pv ▸ ps, ?_⟩
  simp only [pointsV, ke, kv, hc', item, ky]
  erw [rd_stream_own (T := cut T v.2) (F.num_le F.member) (by unfold Mem.Dealt at dl ⊢; rw [R.dealt]; exact dl)]
  by_cases sh : (b.sid, y.num y.party) ∈ u.1.opened
  · obtain ⟨h₁, h₂⟩ := R.shown (b.sid, y.num y.party) (x.num x.party) ⟨_, (S.procs m y hy).address b e₂, rfl, .inr sh⟩
    rw [e₄.num] at h₁ h₂
    erw [h₁, h₂, ps, ← pv]
    simp only [pointsV, kv, hc', item, ky]
    rw [rd_stream_own (F.num_le F.member) dl]; rfl
  · obtain ⟨_, _, _, hy'⟩ := R.shadow hy
    obtain ⟨o, h₀, rfl⟩ := Option.map_eq_some_iff.1 e₃
    obtain ⟨h₁, h₂⟩ := (R.filled m y _ hy hy' b e₂ o h₀).2.2 sh
    replace h₂ := h₂ _ F.honest.1 hM
    rw [e₄.num] at h₁ h₂ g
    erw [h₁, h₂]
    rw [Option.elim_some, ← e₄.rows, Alg.spread_inlay (r := y.duty.rows b.M) (min_le_left ..) hr, trim_sub, trim_filler', trim_gaps g, e₄.num,
      sub_add_cancel, total_filler', e₄.who]
theorem pass_iff : passV (cut T v.2) z 0 True v.1 { x with s1 := s₁, mine := mi, points := pt } b D h w a ↔ passV T z (nth ω.2) True u.1 x b D h w a := by
  unfold passV; rw [ke]
  refine forall₂_congr fun i _ => and_congr_right fun _ => forall₂_congr fun k hk => ?_
  by_cases hi : i ∈ p.C
  · have F := S.procs n x hx
    have op := ho.1.2.2.2 i
    rw [Option.mem_def.1 hk] at op
    have no := S.not_dealt (fun q => hc (q.mono af.1.subset)) (List.mem_of_getElem? hx) hb ((F.sizes hb).1 i op.2.1) hi
    have ne : i ≠ x.party := fun e => F.honest.1 (e ▸ hi)
    have : pointsV (cut T v.2) z 0 True v.1 { x with s1 := s₁, mine := mi, points := pt } b w a i = pointsV T z (nth ω.2) True u.1 x b w a i := by
      unfold pointsV; rw [ke]
      split
      · rw [rd_stream_open no, rd_stream_open (by unfold Mem.Dealt at no ⊢; rw [R.dealt]; exact no)]; rfl
      · rw [if_neg ne, if_neg ne]
    rw [this]; rfl
  · obtain ⟨_, _, -, -, -, -, -, p₁, p₂⟩ := honest_point R S hr s₁ mi pt hz he hx hx' hb af hc hs ho ke hi hk
    exact iff_of_true p₂ p₁
/-- The late game takes the same points. -/
theorem late_points (hω : Function.Injective ω.2) {yL} (hL : v.2.procs[n]? = some yL) (ps : passV T z (nth ω.2) True u.1 x b D h w a) (i) :
    vL T z mat ω.1 v.2 yL b.sid b.M (fun i => (h i).map head') (fun i => (w i).bind fun e => (keysV T z (nth ω.2) True u.1 x b w a i).map (e, ·)) i =
      if i ∈ D then some (pointsV T z (nth ω.2) True u.1 x b w a i) else none := by
  obtain ⟨y', hy', tw⟩ := R.procs n x hx
  obtain rfl := Option.some.inj (hL.symm.trans hy')
  have hc₀ : ¬ Clash u.2 := fun q => hc (q.mono af.1.subset)
  have F := S.procs n x hx
  have op := ho.1.2.2.2 i
  unfold vL
  dsimp only
  rcases hk : h i with _ | k <;> rw [hk] at op
  · exact (if_neg op.1).symm
  have sz : (kinds p π).sized (Late.count (κ := kinds p π) b.M) k.digests := op.2.2.2.1.trans (roll_count ..)
  rw [if_pos op.1, Option.map_some, Option.filter_some, if_pos (decide_eq_true ⟨by simpa [listed] using op.2.1, sz, tw.com ▸ op.2.2.1⟩)]
  simp only [Option.elim, ptsL, tw.rows, tw.party]
  rw [tw.com]
  split
  · rename_i hi
    have ne : i ≠ x.party := fun e => F.honest.1 (e ▸ hi)
    have mem := (F.sizes hb).1 i op.2.1
    have no := S.not_dealt hc₀ (List.mem_of_getElem? hx) hb mem hi
    obtain ⟨c, hw, -, hd⟩ := op.2.2.2.2.resolve_left ne
    obtain ⟨p₁, p₂⟩ := ps i op.1
    obtain ⟨key, kv⟩ := Option.isSome_iff_exists.1 (p₁.resolve_right ne)
    have hw : w i = some c := hw
    have pv : pointsV T z (nth ω.2) True u.1 x b w a i =
        spread (x.duty.rows b.M) (T (.inl (.stream key b.sid (x.num i) (x.num x.party)))) + embed (x.duty.rows b.M) c.item := by
      simp only [pointsV, kv, hw]; rw [rd_stream_open no]
    have ka : T (.inl (.kappa key b.sid (x.num i) (x.num x.party))) = c.kappa := by
      simp only [keysV, hw, Option.elim, unmaskV, Option.ite_none_right_eq_some, Option.some.injEq] at kv
      refine (rd_kappa_open (T := T) (z := z) (ν := nth ω.2) no True key).symm.trans ?_
      rw [← kv.2]; exact kv.1
    simp only [hw, kv, Option.bind_some, Option.map_some]
    rw [pv, tw.party]
    refine if_pos ⟨by rw [hw] at hd; exact hd, ka, sz, op.2.2.1, ?_⟩
    have := p₂ k hk
    rw [gammasV, if_pos ⟨F.ok, mem⟩, hk, pv] at this
    exact Eq.trans (sum_congr rfl fun e _ => congrArg _ (congrFun (Alg.coeff_eq (π := π) F.ok (F.sizes hb).1 (F.sizes hb).2 op.2.2.1) e)) this
  · rename_i hi
    obtain ⟨m, y, hy, rfl, e₂, e₃, pv, -⟩ := honest_point R S hr s₁ mi pt hz he hx hx' hb af hc hs ho ke hi hk
    obtain ⟨y₂, hy₂, tw₂⟩ := R.procs m y hy
    rw [R.member (by rwa [eq_self (3 : Stage)]) hω hc₀ hy hy₂ e₂, pv]
    obtain ⟨o, h₀, rfl⟩ := Option.map_eq_some_iff.1 e₃
    simp [Option.filter, tw₂.own, h₀]
end Gyre.Records.Typed.Lifted
