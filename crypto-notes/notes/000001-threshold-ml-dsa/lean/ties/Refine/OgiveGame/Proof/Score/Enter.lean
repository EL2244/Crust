import Refine.OgiveGame.Proof.Tables
import Refine.OgiveGame.Proof.Bytes.Sets
/-! # The start of Score -/
noncomputable section
namespace Refine.Ogive.Play.Scores
open Classical Finset Function Common
open Common.Hop
open Rust (le)
open Fips204 (part)
open _root_.Ogive (Hash Key Counts Listed below halves eval_stream eval_halves eval_halfOf)
variable {Y : Three.Setup} {W : World Y} {i : Y.Party} {φ : Fns} {a : Pool} {l : Listing} {d : Hash}
  {L : Listed (Ogive.Three.After Y.Γ)} {P : Ogive.Three.Pool Y.Γ} {b : Bytes}

/-- The numbers and the rest in the bytes of a request. -/
theorem head_of {m kit : ℕ} {rest : Bytes} (hm : m < 2 ^ 8) (hk : kit < 2 ^ 16) (e : b.drop 16 = le 1 m ++ le 2 kit ++ rest) :
    19 ≤ b.length ∧ num b 16 1 = m ∧ num b 17 2 = kit ∧ b.drop 19 = rest := by
  have len := congrArg List.length e
  simp only [List.length_drop, List.length_append, Rust.le_length] at len
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [← num_drop b 16 0, e, List.append_assoc, num_head hm]
  · rw [← num_drop b 16 1, e, List.append_assoc, num_after (Rust.le_length ..) hk]
  · rw [show b.drop 19 = (b.drop 16).drop 3 by simp, e, List.drop_left' (by simp)]
theorem head_eq (h : 19 ≤ b.length) : b.drop 16 = le 1 (num b 16 1) ++ le 2 (num b 17 2) ++ b.drop 19 := by
  rw [le_num (by omega), le_num (by omega), Fips204.part, Fips204.part, show b.drop 17 = (b.drop 16).drop 1 by simp, show b.drop 19 = ((b.drop 16).drop 1).drop 2 by simp,
    List.append_assoc, List.take_append_drop, List.take_append_drop]
theorem stage_of {coin d₂ e done st} (h : ListMore W l d L P) (ph : L.more.phase = .scored coin d₂ e done st) : StageIs W.g L.pid P l.stage e st := by
  obtain ⟨-, -, h⟩ := h
  rw [ph] at h
  obtain ⟨-, -, -, -, h1, -, h2, h3, -, -, h4, h5, h6, -⟩ := h
  exact ⟨h1, ⟨h2, by rw [h3, List.length_map]⟩, h4, h5, h6⟩
theorem places_le (h : ListMore W l d L P) : l.stage.places.length ≤ 64 := by
  cases ph : L.more.phase with
  | listed => obtain ⟨-, -, h⟩ := h; rw [ph] at h; rw [h.2.2.1]; exact Nat.zero_le _
  | scored coin d₂ e done st => obtain ⟨h1, h2⟩ := (stage_of h ph).len; omega
  | released _ _ => obtain ⟨-, -, h⟩ := h; rw [ph] at h; rw [h.2.2.2]; exact Nat.zero_le _
/-- A request that the text reads has a typed form. -/
theorem asks_of {G l'} (h : ListMore W l d L P) (hG : G.τ.row = Y.ρ) (len : 19 ≤ b.length) (live : l.last ≠ .released)
    (e : l.reopen φ G a (b.drop 19) = .ok l') :
    ∃ r : Ogive.Request Y.Γ, Asks 0 l.stage.places.length r (b.drop 16) ∧ (r matches .first .. ↔ l.last = .listed) := by
  have n1 := num_lt b 16 1
  have n2 := num_lt b 17 2
  unfold Listing.reopen at e
  split at e
  · rename_i t
    obtain ⟨x, e, -⟩ := Single.bind_ok.1 e
    obtain ⟨told, h1, h2⟩ := claim_told (Y := Y) (places_le h) e hG
    exact ⟨.later _ _ told, ⟨rfl, n1, n2, h1, h2 ▸ head_eq len⟩, by simp [t]⟩
  · rename_i t
    obtain ⟨_, e, -⟩ := Single.bind_ok.1 e
    obtain ⟨coin, hc⟩ := joined_surj (m := 3) (n := 256) (k := 32) rfl (Single.need_ok.1 e)
    exact ⟨.first _ _ coin, ⟨rfl, n1, n2, hc ▸ head_eq len⟩, by revert t live; cases l.last <;> simp⟩
theorem links_of (h : PoolIs W i a L.pid P) : a.links = [linkOf W.g L.pid P.S P.p, linkOf W.g L.pid P.S (P.p + 2)] := h.links
theorem coin_iff (hφ : Reads φ 0 W.g) (h : PoolIs W i a L.pid P) (coin : Fin 3 → Key) : a.TrueCoin φ (bits d) (joined coin) ↔
    update coin (P.p + 1) 0 = eval W.g (Ogive.Three.own P.p (halves L.pid P.S d)) := by
  have one (u : Fin 3) : xor (half φ (linkOf W.g L.pid P.S u) (bits d) a.places[u.val]!) (half φ (linkOf W.g L.pid P.S u) (bits d)
      a.places[(u.val + 1) % 3]!) = part (joined coin) (32 * u) 32 ↔ coin u = eval W.g (halves L.pid P.S d u) := by
    have at' (v : Fin 3) : half φ (linkOf W.g L.pid P.S u) (bits d) a.places[v.val]! = bits (eval W.g (_root_.Ogive.halfOf L.pid P.S d u v)) := by
      rw [h.set.2.2.1, places_get, eval_halfOf, eval_stream]
      exact hφ.1 (.stream _ _ _ (.half d (P.S v)))
    have sum (x : Fin 3 → Key) : (∑ v, if _root_.Ogive.Form.three.Holds v u then x v else 0) = x u + x (u + 1) := by
      rw [Fin.sum_univ_three]
      fin_cases u <;> simp [_root_.Ogive.Form.Holds, add_comm]
    rw [at' u, show a.places[(u.val + 1) % 3]! = a.places[(u + 1 : Fin 3).val]! from rfl, at' (u + 1), xor_bits, part_joined coin rfl,
      bits_injective.eq_iff, eval_halves, sum, eq_comm]
  have p0 : (a.p + 2 * 0) % 3 = P.p.val := by rw [h.set.2.2.2.1]; exact Nat.mod_eq_of_lt P.p.2
  have p1 : (a.p + 2 * 1) % 3 = (P.p + 2 : Fin 3).val := by rw [h.set.2.2.2.1]; rfl
  have three (p u : Fin 3) : u = p ∨ u = p + 2 ∨ u = p + 1 := by revert p u; decide
  obtain ⟨n1, n2⟩ := ne_one P.p
  rw [Pool.TrueCoin, Nat.forall_lt_succ_right, Nat.forall_lt_succ_right]
  simp only [Nat.not_lt_zero, false_imp_iff, implies_true, true_and, p0, p1, links_of h, List.getElem!_cons_zero, List.getElem!_cons_succ, one]
  refine ⟨fun k => funext fun u => ?_, fun k => ⟨?_, ?_⟩⟩
  · rw [ev_own]
    rcases three P.p u with rfl | rfl | rfl
    · rw [update_of_ne n1, if_neg n1, k.1]
    · rw [update_of_ne n2, if_neg n2, k.2]
    · rw [update_self, if_pos rfl]
  · simpa only [update_of_ne n1, ev_own, if_neg n1] using congrFun k P.p
  · simpa only [update_of_ne n2, ev_own, if_neg n2] using congrFun k (P.p + 2)
/-- Step 2 of the text against the start of Score in the model. -/
theorem reopen_same (hφ : Reads φ 0 W.g) (ha : PoolIs W i a L.pid P) (h : ListMore W l d L P) (hd : l.d1 = bits d) {r : Ogive.Request Y.Γ}
    (kind : r matches .first .. ↔ l.last = .listed) (hr : Asks 0 l.stage.places.length r (b.drop 16)) (live : l.last ≠ .released) :
    19 ≤ b.length ∧ match eval W.g (Ogive.Three.enter d L P r).run with
    | none => ∃ w, l.reopen φ (Y.group W.a W.t) a (b.drop 19) = .error w
    | some (n, kit, coin, d₂, e, done) => num b 16 1 = n ∧ num b 17 2 = kit ∧ n < 2 ^ 8 ∧ l.done = done ∧ l.stage.pb = bits L.more.pb ∧
      l.stage.called = 0 ∧ (if l.last = .listed then b.drop 19 else l.coin) = joined coin ∧
      l.reopen φ (Y.group W.a W.t) a (b.drop 19) = .ok { l with opened := bits d₂, coin := joined coin, stage := { l.stage with d := bits e } } := by
  have st := @stage_of Y W l d L P
  obtain ⟨-, -, more⟩ := id h
  rcases r with ⟨n, kit, coin⟩ | ⟨n, kit, told⟩ | _
  · obtain ⟨-, h1, h2, h3⟩ := hr
    obtain ⟨len, e1, e2, e3⟩ := head_of h1 h2 h3
    have last : l.last = .listed := kind.1 rfl
    refine ⟨len, ?_⟩
    cases ph : L.more.phase <;> rw [ph] at more
    case scored => rw [more.1] at last; cases last
    case released => exact absurd more.1 live
    have cl : (joined coin).length = 96 := flatten_ofFn_length (k := 32) _ fun _ => bits_length _
    simp only [Ogive.Three.enter, ph, eval_optionBind, ev_up, ev_test, ev_H, Option.bind_some, ← coin_iff hφ ha, eval_optionPure,
      Listing.reopen, last, reduceCtorEq, if_false, e3, need_pos cl, hd]
    by_cases c : a.TrueCoin φ (bits d) (joined coin)
    · rw [if_pos c, need_pos c, show withCoin φ (Y.group W.a W.t) (bits d) (joined coin) = _ from hφ.1 (.opened d coin)]
      exact ⟨e1, e2, h1, more.2.1, by rw [more.2.2.1, more.2.2.2]; rfl, by rw [more.2.2.1]; rfl, if_pos trivial, rfl⟩
    · rw [if_neg c, need_neg c]
      exact ⟨_, rfl⟩
  · obtain ⟨-, h1, h2, h4, h3⟩ := hr
    obtain ⟨len, e1, e2, e3⟩ := head_of h1 h2 h3
    refine ⟨len, ?_⟩
    cases ph : L.more.phase <;> rw [ph] at more
    case listed => exact absurd (kind.2 more.1) (by simp)
    case released => exact absurd more.1 live
    rename_i coin d₂ e done s
    have st := st h ph
    rw [st.len.2] at h4 e3
    obtain ⟨e', c1, c2⟩ := claim_same hφ st told h4 0 le_rfl
    obtain ⟨m1, m2, m3, m4, -, m6, -, -, -, -, -, -, -, m7⟩ := more
    rw [word_zero] at c2
    simp only [Ogive.Three.enter, ph, eval_optionBind, c1, Option.bind_some, eval_optionPure, Listing.reopen, m1, if_true, e3,
      st.len.2, ha.set.2.2.2.1, reduceCtorEq, if_false]
    refine ⟨e1, e2, h1, m4, m6, m7, m2, ?_⟩
    rw [show (Y.group W.a W.t).τ.row = Y.ρ from rfl, c2, ← m2, ← m3, ← m1]
    rfl
  · exact absurd hr.1 (by decide)
end Refine.Ogive.Play.Scores
