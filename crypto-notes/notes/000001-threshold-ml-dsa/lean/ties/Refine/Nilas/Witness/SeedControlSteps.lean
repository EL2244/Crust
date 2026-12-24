import Refine.Nilas.Witness.SeedControl
import Refine.Nilas.Witness.HostSteps
import Refine.Nilas.Proof.Seeded.Offer
import Refine.Nilas.Proof.Signs.Steps
/-! # The steps of the crate on the requests of the control -/
noncomputable section
namespace Refine.Nilas.Seeded
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas Classical Function
open Refine.Nilas.Code
set_option maxRecDepth 10000

theorem two_keys {s : ℕ} (hs : s = 65 ∨ s = 87) {z z' : Bytes} (hz : z.length = if s = 65 then 1952 else 2592)
    (hz' : z'.length = if s = 65 then 1952 else 2592) (ne : z ≠ z') :
    let x := bytes (slice (encodeList s ⟨2, 2, 0, [z, z']⟩)).val
    ListGood x ∧ listOf x = (⟨2, 2, 0, [z, z']⟩, s) := by
  obtain ⟨l, wf, e⟩ := Witness.listOf_encode (L := ⟨2, 2, 0, [z, z']⟩) hs ⟨le_rfl, le_rfl, (by decide : 2 ≤ 128), Nat.two_pow_pos 64, rfl⟩
    fun k hk => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> assumption
  rw [Code.bytes_slice (l.trans_le (by show 11 + 2 * _ ≤ _; split <;> decide))]
  exact ⟨⟨wf, by rw [e]; simpa using ne⟩, e⟩

variable {Y : Setting} (C : Outside Y) (g : Y.Table) (a : Rho × Mat)
/-- The model's oracles as the crate reads them. -/
abbrev seen : Y.Table := ans (C.O g a) Y.set Y.row.b
/-- The run holds a value of the given stage for the model's run `z`, in a group of the list `L`. -/
def At (p : ℕ) (id : certificate.Identity) (L : Nilas.Committee Bytes) (r : Run) (z : Nilas.Run Bytes Y.P.b) (n : ℕ) : Prop :=
  r.p = p ∧ r.id = id ∧ GroupIs (C.O g a) r.grp Y.P L Y.set ∧ match r.stage with
    | .offer y => n = 0 ∧ HoldsOffer (C.O g a) Y.set Y.P L y z
    | .opened y => n = 1 ∧ HoldsOpened (C.O g a) Y.set Y.P L y z
    | _ => False
variable {C g a}

theorem offer_known (ok : Y.Ok) (hS : Streams C) (p : ℕ) {x : Slice U8} {i : U8} {id : certificate.Identity} {L}
    (hl : Listed Y (bytes x.val) i.val (bytes id.public.val)) (hL : (listOf (bytes x.val)).1 = L) (d : Spot → Fresh)
    (seed lasting : Dig) : let D := d (false, put 64 lasting (rest seed (seen C g a (.list L)) (Nilas.le 1 i.val)))
    ∃ v r, @offer (C.X (streams (C.O g a) d)) (C.O g a).domain (seed, D) lasting p id x i = some (v, some r) ∧
      At C g a p id L r (run (seen C g a) p i.val L (Y.shareFrom D).1 (Y.shareFrom D).2 none none (fun _ => none) 0 0) 0 := by
  subst hL
  rw [put_rest64]
  intro D
  obtain ⟨wf, hset, hT, hkey⟩ := hl
  have runs := hS g a d
  obtain ⟨-, -, ⟨-, -, hg⟩, -, H⟩ := claim.2.2.2.2.2.2 (streams (C.O g a) d)
  obtain ⟨res, e1, h1⟩ := spec_imp_exists (hg _ x (arr 32#usize (C.O g a).domain) runs (fixed_arr 32#usize _))
  rcases res with grp | k
  swap; · exact absurd wf h1.2
  obtain ⟨-, hrow, hgrp⟩ := h1
  rw [hT] at hrow hgrp
  have hr := rowIs_of ok hrow
  have hgrp := hgrp Y.row.share Y.row.nonce
  rw [paramsOf_eq hr, hset] at hgrp
  obtain ⟨res, e2, h2⟩ := spec_imp_exists ((H Y.set Y.P _).1 _ grp i (arr 64#usize seed) (arr 64#usize lasting) p runs hgrp)
  rcases res with ⟨y, reply⟩ | k
  swap
  · refine absurd ?_ h2.2
    unfold Nilas.Committee.key at hkey
    split at hkey; · cases hkey
    have := (List.getElem?_eq_some_iff.1 hkey).1
    have := hgrp.1.2.2.2.2
    omega
  simp only [bytes_arr64, shareDraw_streams hr, ans_streams, aOf_streams] at h2
  have hD : Y.shareFrom D = ((Code.shareOf Y.row D).1, (Code.shareOf Y.row D).2.1) := shareFrom_eq ok _
  generalize hd : Code.shareOf Y.row _ = dd at h2
  rw [hD, show Code.shareOf Y.row D = dd from hd]
  clear hD hd
  obtain ⟨-, h2⟩ := h2
  split at h2
  swap; · exact h2.elim
  next r cm body e =>
  obtain rfl := (Prod.mk.inj (Option.some.inj e)).1
  exact ⟨some (.Ok (bytes reply.val)), ⟨p, id, grp, .offer y, fun _ => none, [], (seed, D), fun _ => none⟩,
    by simp only [offer, value_ok e1, value_ok e2, Option.bind_some, Option.map_some],
    rfl, rfl, (groupIs_streams ..).1 hgrp, rfl, (holdsOffer_streams ..).1 h2.1⟩

theorem open_known {p id L r z z' τ n S ds salt sum op} {request : Slice U8} (h : At C g a p id L r z 0) (hs : Code.Short request)
    (h1 : termsOf (bytes request.val) = some (terms τ, n)) (h2 : openOf Y.T ((bytes request.val).drop n) = some (S, ds, salt, sum))
    (ev : eval (seen C g a) (Nilas.open Y.P S ds salt sum (terms τ) z) = some (.ok op, z')) :
    ∃ v r', @«open» (C.X (C.O g a)) request τ r = some (v, r') ∧ At C g a p id L r' z' 1 := by
  obtain ⟨p1, p2, hg, p3⟩ := h
  cases e : r.stage <;> rw [e] at p3 <;> first | exact p3.elim | exact absurd p3.1 (by decide) | skip
  have big := Witness.max_ge
  obtain ⟨y, ey, hy, -⟩ := Signs.open_step (C.runs g a).1 hg ((claim.2.2.2.2.2.2 _).2.2.2.2 Y.set Y.P L).2.1 p3.2
    (by unfold Code.Short at hs; omega) h1 h2 (fixed_of_eval _ _ _ ev)
  exact ⟨_, { r with stage := .opened y.1 }, by simp only [«open», e, value_ok ey, Option.map_some]; rfl, p1, p2, hg, rfl, hy⟩

theorem finish_known {p id L r z z' request ops} {v : Nilas.Vouch} (h : At C g a p id L r z 1) (hi : id.set = Y.ids)
    (hk : L.key z.i = some (bytes id.public.val)) (hv : v.h = seen C g a (.list L))
    (h1 : openingsOf Y.T (bytes request.val) = some ops)
    (ev : eval (seen C g a) (Nilas.finish Y.P a ops z) = some (.ok (Nilas.formatted Nilas.vouchContext v.bytes), z'))
    (rnd : Coins) : ∃ r', @finish (C.X (C.O g a)) request rnd r = some (some (((C.O g a).sign Y.set (bytes id.secret.val)
      (Nilas.formatted Nilas.vouchContext v.bytes) rnd).elim (.Err .Identity) .Ok), r') := by
  obtain ⟨p1, p2, hg, p3⟩ := h
  cases e : r.stage <;> rw [e] at p3 <;> first | exact p3.elim | exact absurd p3.1 (by decide) | skip
  have H := (claim.2.2.2.2.2.2 (C.O g a)).2.2.2.2 Y.set Y.P L
  obtain ⟨res, er, post⟩ := spec_imp_exists (H.2.2.2.1 _ r.grp _ z request (C.runs g a).1 hg p3.2)
  rw [h1] at post
  dsimp only at post
  rw [C.matrix g a, show eval (ans (C.O g a) Y.set Y.P.b) _ = _ from ev] at post
  rcases res with ⟨w, st⟩ | k
  swap; · exact post.elim
  obtain ⟨-, -, q3, q4⟩ := post
  have sb : bytes st.bytes.val = v.bytes := List.append_cancel_left (List.cons.inj (List.cons.inj q4).2).2
  obtain ⟨o, -, -, ⟨⟨-, -, b3, b4, b5⟩, -⟩, -⟩ := p3.2
  obtain ⟨s, es, ps⟩ := spec_imp_exists (H.2.2.2.2.1 _ r.grp st r.id (arr 32#usize rnd) (C.runs g a).1 hg (by omega) (by omega) (by
    rw [← bytes_length, sb]; simp [Nilas.Vouch.bytes]))
  have head : fix 64 (bytes st.bytes.val) = ans (C.O g a) Y.set Y.P.b (.list L) := by
    rw [sb]
    simp only [Nilas.Vouch.bytes, List.append_assoc]
    exact (fix_head ..).trans hv
  simp only [head, ne_eq, not_true, if_false, q3, p2, hk, if_true, hi, q4,
    show Rust.fixed 32 (arr 32#usize rnd).val = rnd from fixed_arr 32#usize _] at ps
  refine ⟨{ r with stage := .signer w, vouch := bytes st.bytes.val }, ?_⟩
  simp only [finish, e, value_ok er, Option.bind_some, value_ok es, Option.map_some]
  revert ps
  cases (C.O g a).sign Y.set (bytes id.secret.val) _ rnd <;> cases s <;> intro ps <;> try exact ps.elim
  · rw [ps]; rfl
  · rw [← ps]; rfl

/-- With the sum of the turned pads as the sum of Open, the key vector is 0. -/
theorem finish_zero {f : Y.Table} (hT : Y.T = 2) {p i L s u u₁ u₂ kid} : let h := f (.list L)
    let ds := [(f (.share h 1 u₁)).1, (f (.share h 2 u₂)).1]
    let o : Nilas.Opened := ⟨[1, 2], ds, 0, Nilas.turned (f (.turn kid)) [(f (.share h 1 u₁)).2, (f (.share h 2 u₂)).2],
      ⟨0, 0, []⟩, kid, f (.turn kid)⟩
    ∃ z', eval f (Nilas.finish Y.P a [u₁, u₂] (run f p i L s u (some o) none (fun _ => none) 0 0)) =
      some (.ok (Nilas.formatted Nilas.vouchContext (Nilas.Vouch.bytes ⟨h, [1, 2], PK.of a 0, ⟨0, 0, []⟩⟩)), z') := by
  intro h ds o
  simp only [Nilas.finish, o]
  rw [if_neg (by exact fun c => c hT.symm), eval_bind, eval_mapM f _ _ (fun x => f (.share (f (.list L)) x.1 x.2)) fun _ _ => rfl,
    Option.bind_some, if_neg (by exact fun c => c rfl)]
  generalize e : (_ - _ : Vec 6 Fq) = t
  obtain rfl : t = 0 := e.symm.trans (sub_self _)
  exact ⟨_, rfl⟩
end Refine.Nilas.Seeded
