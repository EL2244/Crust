import Refine.PingoHelped.Proof.Honest.Base
import Refine.PingoHelped.Witness.Honest
import Refine.PingoHelped.Witness.Signs
/-! # The premises on a proof hold together if its entries fit -/
noncomputable section
namespace Refine.PingoHelped.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo Refine.Pingo.Witness
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
variable {Γ : Family}

set_option maxRecDepth 20000
open Refine.Pingo.Signer (leafOf publicOf)
def fixed₅ : pingo.latent.Fixed := ⟨.new _, .repeat _ 511#i64, 0#u64⟩
def z₅ : Attempt := ⟨fixed₅, .replicate 32 0, false, latent₀, 0⟩
theorem dir₅ (t : Fin 257) : leafOf fixed₅ (.dir t) = 511 := by
  show ((Array.repeat 257#usize 511#i64).val[t.val]!).val = 511
  rw [Array.repeat_val, rep_get (n := (257#usize).val) _ t.2]; rfl
theorem some_pick : ∃ c : Refine.Pingo.Pick, (fun i : Fin 256 => (c.c.val[i.val]!).val) =
    Common.sampleInBall (fun i => Fips204.real.H ((bytes c.c_tilde.val).take 48) i.val) := by
  let h : Bytes := (bytes (zeros 64#usize).val).take 48
  let y := Common.sampleInBall (fun i => Fips204.real.H h i.val)
  have b (i) : (y i).natAbs ≤ 1 := by
    have := St.ball_after Fips204.real h i
    rw [show y i = _ from this]; exact (St.after_weight 49 256 _).1 i
  refine ⟨⟨(0#usize, 0#usize), none, .new _, zeros _, .from (ofFn fun i : Fin 256 => if y i = 1 then 1#i64 else if y i = -1 then (-1)#i64 else 0#i64) (by rw [List.length_ofFn]; rfl)⟩, funext fun i => ?_⟩
  show ((ofFn fun i : Fin 256 => if y i = 1 then 1#i64 else if y i = -1 then (-1)#i64 else 0#i64)[i.val]!).val = y i
  rw [Ho.ofFn_get]
  have := b i
  split_ifs with h1 h2
  · rw [h1]; rfl
  · rw [h2]; rfl
  · show (0 : ℤ) = y i; omega

/-- On each row, for each crew whose signer in slot a holds kappa zero, the premises of ProofsPass hold together once the masked values fit their lengths. -/
theorem proofMet (hr : Γ.row ∈ rows) (C : Crew Γ) (core : Core) (pid tr ct : Bytes) (b : ℕ) (a : Slot Γ) (sh) (hs : 0 < C.K.size)
    (hp : C.part (C.K.seat b a) (C.K.turn b) = some (sh, 0)) : ∃ (c : Refine.Pingo.Pick) (o : ℕ),
    let O := constant core fun _ _ => none
    let p := C.K.seat b a; let K := C.at p; let nm := input pid [b, K.party p]; let r := Relation.masks p (K.masks pid b ct 0 a)
    let y (i : Fin 256) := (c.c.val[i.val]!).val
    let S : Squares.Secrets := ⟨0, fun t => leafOf z₅.fixed (.dir t), leafOf z₅.fixed .u, z₅.latent.rho.val, -1, r.sums⟩
    let v := (S.filled Γ.row (publicOf O y twist₀ o)).masked r
    ((∀ e, Relation.Fits (e.size + Γ.row.extra) (v.leaf e)) ∧ ∀ e, Relation.Fits (e.size + Γ.row.extra) (v.later e)) →
    ∃ (x : Pool) (m : List Roots) (leaves : List Dig) (request out t : Bytes) (π : Proved), x.pid = pid ∧ π.k = 0 ∧
      (K.prove O x tr b (.scored leaves [z₅] ct [some (c, -1)] [o]) request).run = some (.ok ((out, .proved π), t)) ∧
      z₅.salt.length = 32 ∧ O.twist tr b π.k (K.party p) = some π.twist ∧ O.void π.twist = false ∧
      y = Common.sampleInBall (fun i => Fips204.real.H π.hash i.val) ∧ (m[p.val]!).1[K.turn b]! = ofFn (fun t => (0 : Fin 128 → ℤ) t + r.kappa t) ∧
      (m[p.val]!).2[b]! = ofFn (K.root nm leaves) ∧
      leaves.getD π.k 0 = fix 64 (leafName nm π.k z₅.salt ((order (Sum.elim (fun e => leafOf z₅.fixed e - e.centre + r.leaf e) 0)).take 258)) ∧
      S.Honest Γ.row (publicOf O y π.twist π.sent) := by
  obtain ⟨c, hc⟩ := some_pick
  let r₀ := Relation.masks (C.K.seat b a) ((C.at (C.K.seat b a)).masks pid b ct 0 a)
  let s₀ : Coin.Score := Coin.shown (-1) ((∑ l : Fin 13, 2 ^ l.val * (r₀.sums l % 2) : ℤ) : Coin.Score)
  refine ⟨c, s₀.val, ?_⟩
  intro O p K nm r y S v fits
  have lo : s₀.val < 2 ^ 13 := ZMod.val_lt _
  have w0 : Relation.whole (0 : Fin 128 → ℤ) = 0 := funext fun m => by simp [Relation.whole]
  have kc (P) (k) : S.kc P k = 0 := by simp [Squares.Secrets.kc, S, w0, Relation.spin]
  have sh' : S.shell (publicOf O y twist₀ s₀.val) = Scores.shell (Scores.rank 0 0) := rfl
  have hon : S.Honest Γ.row (publicOf O y twist₀ s₀.val) := by
    refine ⟨by simp [kc], ⟨le_rfl, by show (0 : ℤ) < _; norm_num⟩, ⟨le_rfl, by show (0 : ℤ) < _; norm_num⟩, ?_, ?_⟩
    · rw [sh']
      exact (by decide +kernel : Squares.least (Scores.shell (Scores.rank 0 0)) ≤ ((106959287044857083980685829656805376 : ℤ) + 2 ^ 99) / 2 ^ 100 ∧
        ((106959287044857083980685829656805376 : ℤ) + 2 ^ 99) / 2 ^ 100 ≤ Scores.ends (Scores.shell (Scores.rank 0 0)))
    · exact ZMod.natCast_zmod_val s₀
  have pass : S.Passes Γ.row (publicOf O y twist₀ s₀.val) := by
    have sl : S.slack = 131903 := by
      rw [Squares.Secrets.slack, Finset.sum_congr rfl fun t _ => show S.a t ^ 2 = 511 ^ 2 from by rw [show S.a t = 511 from dir₅ t]]; simp
    have pr : S.product Γ.row (publicOf O y twist₀ s₀.val) = 0 := Finset.sum_eq_zero fun i _ => by
      exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun t _ => show (0 : ℤ) * S.a t = 0 from zero_mul _)
    refine ⟨by rw [sl]; norm_num, by rw [sl]; norm_num, ?_⟩
    rw [Squares.Secrets.gap, pr, show S.n = -1 from rfl, mul_zero, add_zero]
    exact (by decide +kernel : ∀ r ∈ rows, |2 ^ 63 * (-1 : ℤ) + (r.half : ℤ)| ≤ (r.theta : ℤ)) _ hr
  let d : Coin.Score := (Γ.row.v0 : Coin.Score) - ∑ _j : Slot Γ, s₀
  let x : Pool := ⟨pid, [], .replicate (b * K.size + 1) d.val, [], []⟩
  have win : K.Window x b 0 ((range Γ.row.active).map fun _ => s₀.val) := by
    unfold Pingo.Signer.Window Coin.total
    rw [Finset.sum_congr rfl fun (j : Slot Γ) _ => show ((((range Γ.row.active).map fun _ => s₀.val)[j.val]! : ℕ) : Coin.Score) = s₀ from by
      rw [getElem!_pos _ _ (by simp), List.getElem_map]; exact ZMod.natCast_zmod_val s₀]
    rw [show x.coins[b * K.size + 0]! = d.val from rep_get _ (by omega), ZMod.natCast_zmod_val, sub_add_cancel]
    exact (by decide +kernel : ∀ r ∈ rows, r.v0 ≤ ((r.v0 : ℕ) : Coin.Score).val ∧ ((r.v0 : ℕ) : Coin.Score).val < r.v1) _ hr
  let leaves : List Dig := [fix 64 (leafName nm 0 z₅.salt ((order (Sum.elim (fun e => leafOf z₅.fixed e - e.centre + r.leaf e) 0)).take 258))]
  let m : List Roots := .replicate Γ.row.T (.replicate (K.turn b + 1) (ofFn fun t => (0 : Fin 128 → ℤ) t + r.kappa t), .replicate (b + 1) (ofFn (K.root nm leaves)))
  have em : m[p.val]! = _ := rep_get _ p.2
  have go : EndsIn (K.prove O x tr b (.scored leaves [z₅] ct [some (c, -1)] [s₀.val])) (two 0 ++ (range Γ.row.active).flatMap fun _ => two s₀.val)
      fun u => ∃ π, u.2 = .proved π ∧ π.k = 0 ∧ π.twist = twist₀ ∧ π.sent = s₀.val ∧ π.hash = (bytes c.c_tilde.val).take 48 := by
    unfold Signer.prove
    refine (Eats.orElse hp).then0In (((Eats.num (n := 0) (by norm_num)).bind1 (Eats.bind0 (f := fun _ => pure 0) (.need hs) (.pure 0))).thenIn ?_)
    refine (Eats.many (p := score') Γ.row.active (fun _ => two s₀.val) (fun _ => s₀.val) fun _ => .score lo).doneIn ?_
    refine (Eats.orElse (Ho.slot_seat C hr b a)).then0In ((Eats.orElse (v := (c, -1)) rfl).then0In ?_)
    refine (Eats.need ⟨by rw [getElem!_pos _ _ (by simp), List.getElem_map]; rfl, win⟩).then0In ((Eats.ends (v := twist₀) rfl).then0In ?_)
    refine (Eats.orElse (v := z₅) rfl).then0In ((Eats.orElse (v := S.filled Γ.row (publicOf O y twist₀ s₀.val)) (if_pos pass)).then0In ?_)
    exact (Eats.need fits).then0In (.pure ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
  obtain ⟨⟨out, _⟩, ⟨t, e⟩, π, rfl, k0, tw, se, ha⟩ := go
  refine ⟨x, m, leaves, _, out, t, π, rfl, k0, e, List.length_replicate, by rw [tw]; rfl, rfl, by rw [ha]; exact hc,
    by rw [em]; exact rep_get _ (by omega), by rw [em]; exact rep_get _ (by omega), by rw [k0]; rfl, by rw [tw, se]; exact hon⟩

end Refine.PingoHelped.Witness
