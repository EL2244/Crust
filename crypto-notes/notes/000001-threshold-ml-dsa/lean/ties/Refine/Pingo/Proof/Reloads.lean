import Refine.Pingo.Statement.Reloads
import Refine.Pingo.Proof.Rules
import Refine.Pingo.Witness.Eats
/-! # The string of round 5 loads -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Coin (Row)
open Refine.Pingo.Witness (Eats)
open List (ofFn range)
namespace Rl

theorem hashed_length (l x n) : (hashed l x n).length = n := by simp [hashed, Mldsa.read]
theorem slice_flat {ι : Type} (f : ι → Bytes) (n : ℕ) : ∀ (l : List ι) (i : ℕ) (h : i < l.length), (∀ a ∈ l, (f a).length = n) →
    slice (l.flatMap f) n i = f l[i]
  | a :: l, 0, _, e => by simp [slice, ← e a (by simp)]
  | a :: l, i + 1, h, e => by
    have := slice_flat f n l i (by simpa using h) fun b hb => e b (by simp [hb])
    rw [slice] at this ⊢
    rw [List.flatMap_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (e a (by simp)), this]; rfl
theorem flat_length {ι : Type} (f : ι → Bytes) (n : ℕ) (l : List ι) (e : ∀ a ∈ l, (f a).length = n) : (l.flatMap f).length = n * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.length_append, e a (by simp), ih fun b hb => e b (by simp [hb]), List.length_cons]; ring

theorem fn_length (f : Common.Vec 6 Fq) : (ofFn fun c => (f c).val).length = 1536 := List.length_ofFn.trans (by norm_num)
theorem fn_lt (f : Common.Vec 6 Fq) : ∀ v ∈ ofFn fun c => (f c).val, v < Common.q := fun v hv => by
  obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hv; exact ZMod.val_lt _

/-- The fields have their lengths and ranges. -/
structure Formed (x : Record) : Prop where
  (did : x.did.length = 64) (sid : x.sid.length = 64) (lst : x.lst.length = 64) (salt : x.salt.length = 64) (rho : x.rho.length = 32)
  (steps : x.steps.length = 2816 ∧ ∀ v ∈ x.steps, v < 1024) (t : x.t.length = 1536 ∧ ∀ v ∈ x.t, v < Common.q)

theorem formed_of {a b c d e : Bytes} (f : ℕ → ℕ) (g : Common.Vec 6 Fq) (ha : a.length = 64) (hb : b.length = 64) (hc : c.length = 64)
    (hd : d.length = 64) (he : e.length = 32) : Formed ⟨a, b, c, d, e, (range 2816).map fun c => f c % 1024, ofFn fun c => (g c).val⟩ := by
  have s : ∀ n, ((range n).map fun c => f c % 1024).length = n ∧ ∀ v ∈ (range n).map fun c => f c % 1024, v < 1024 := fun n =>
    ⟨by simp, fun v hv => by obtain ⟨c, -, rfl⟩ := List.mem_map.1 hv; exact Nat.mod_lt _ (by norm_num)⟩
  have a := s 2816
  have b := And.intro (fn_length g) (fn_lt g)
  generalize ((range 2816).map fun c => f c % 1024) = u at a ⊢
  generalize (ofFn fun c => (g c).val) = w at b ⊢
  exact ⟨ha, hb, hc, hd, he, a, b⟩
theorem bits_back (n w : ℕ) (v : List ℕ) (h : v.length = n) (b : ∀ x ∈ v, x < 2 ^ w) : getBits (.replicate n w) (putBits (.replicate n w) v) = some v :=
  (getBits_iff ..).2 ⟨by simpa using h, fun i hi => by
    have hi : i < n := by simpa using hi
    rw [getElem!_pos v i (by omega), getElem!_pos (List.replicate n w) i (by simpa using hi), List.getElem_replicate]
    exact b _ (List.getElem_mem _), rfl⟩
theorem bits_length (n w : ℕ) (v : List ℕ) : (putBits (.replicate n w) v).length = (n * w + 7) / 8 := by
  rw [putBits_length, List.sum_replicate, smul_eq_mul]
theorem Formed.length {x} (h : Formed x) : x.bytes.length = 8224 := by
  simp only [Record.bytes, List.length_append, h.did, h.sid, h.lst, h.salt, h.rho, bits_length]
theorem fin {β δ} {p : P β} {f : β → P δ} {m m' v w} (h : Eats p m v) (h' : (f v m').run = some (.ok (w, []))) :
    ((p >>= f) (m ++ m')).run = some (.ok (w, [])) := by rw [run_bind, h]; exact h'
theorem seven {p p' : P (List ℕ)} {a b c d e n m : Bytes} {u w} (ha : a.length = 64) (hb : b.length = 64) (hc : c.length = 64) (hd : d.length = 64)
    (he : e.length = 32) (j : Eats p n u) (i : Eats p' m w) :
    ((take 64 >>= fun a => take 64 >>= fun b => take 64 >>= fun c => take 64 >>= fun d => take 32 >>= fun e => p >>= fun g => p' >>= fun k =>
      done >>= fun _ => pure (⟨a, b, c, d, e, g, k⟩ : Record) : P Record) (a ++ b ++ c ++ d ++ e ++ n ++ m)).run =
      some (.ok (⟨a, b, c, d, e, u, w⟩, [])) := by
  simp only [List.append_assoc]
  rw [← List.append_nil m]
  exact fin (.take ha) (fin (.take hb) (fin (.take hc) (fin (.take hd) (fin (.take he) (fin j (fin i (by rw [run_bind, run_done, if_pos rfl]; rfl)))))))
theorem Formed.read {x} (h : Formed x) : Eats (within x.bytes record') [] x := fun s => by
  have q : Common.q < 2 ^ 23 := by norm_num [Common.q]
  have i : Eats image' (putBits (.replicate 1536 23) x.t) x.t := by
    have l : (putBits (.replicate 1536 23) x.t).length = 4416 := bits_length ..
    have g := bits_back 1536 23 x.t h.t.1 fun v hv => (h.t.2 v hv).trans q
    unfold image'
    generalize putBits (.replicate 1536 23) x.t = m at l g ⊢
    generalize getBits (.replicate 1536 23) = G at g ⊢
    exact (Eats.take l).bind1 ((Eats.orElse g).bind0 ((Eats.need h.t.2).bind0 (.pure _)))
  have j : Eats (take 3520 >>= fun f => orElse .Malformed (getBits (.replicate 2816 10) f)) (putBits (.replicate 2816 10) x.steps) x.steps := by
    have l : (putBits (.replicate 2816 10) x.steps).length = 3520 := bits_length ..
    have g := bits_back 2816 10 x.steps h.steps.1 h.steps.2
    generalize putBits (.replicate 2816 10) x.steps = m at l g ⊢
    generalize getBits (.replicate 2816 10) = G at g ⊢
    exact (Eats.take l).bind1 (Eats.orElse g)
  have b : record' = take 64 >>= fun a => take 64 >>= fun b => take 64 >>= fun c => take 64 >>= fun d => take 32 >>= fun e =>
      (take 3520 >>= fun f => orElse .Malformed (getBits (.replicate 2816 10) f)) >>= fun g => image' >>= fun k =>
      done >>= fun _ => pure (⟨a, b, c, d, e, g, k⟩ : Record) := by
    unfold record'
    generalize getBits (.replicate 2816 10) = G
    generalize image' = p
    simp only [bind_assoc]
  have e : (record' x.bytes).run = some (.ok (x, [])) := by
    rw [b]; exact seven h.did h.sid h.lst h.salt h.rho j i
  rw [run_within, e]; rfl

theorem setup_eats {C desc ρ} (h : (setup C desc []).run = some (.ok (ρ, []))) : Eats (setup C desc) [] ρ ∧ ρ ∈ Coin.rows.take 10 := by
  unfold setup at h ⊢
  rw [run_bind, run_orElse] at h
  generalize e : (Coin.rows.take 10).find? _ = o at h ⊢
  rcases o with _ | r
  · cases h
  · simp only [Option.elim_some, Option.bind_eq_bind, Option.bind_some, run_bind, run_need] at h
    split_ifs at h with c
    · cases h
      exact ⟨(Eats.orElse rfl).bind0 ((Eats.need c).bind0 (.pure _)), List.mem_of_find?_eq_some e⟩
    · cases h

theorem verified_eats {C desc ρ x} {cert : Bytes} (hs : Eats (setup C desc) [] ρ) (hx : Formed x) (hd : x.did = didOf desc) (hc : cert.length = 4627 * ρ.N)
    (hv : ∀ j < ρ.N, C.verify (identityOf desc j) context (hashed "pingo/key-id" x.bytes 64 ++ two j) (slice cert 4627 j)) :
    Eats (verified C desc x.bytes cert) [] (ρ, x) :=
  hs.bind0 ((Eats.need ⟨hx.length, hc⟩).bind0 ((Eats.need hv).bind0 (hx.read.bind0 ((Eats.need hd).bind0 (.pure _)))))

theorem loaded_ok {C desc ρ x} {cert : Bytes} (hv : Eats (verified C desc x.bytes cert) [] (ρ, x)) (hx : Formed x) (k : Keyed ρ) (hN : ρ.N < 2 ^ 16)
    (hl : ∀ H ∈ k.held, (k.seed H).length = 32) : let seeds := k.held.flatMap k.seed
    (loaded C desc (hashed "pingo/key-id" x.bytes 64) k.i cert (two k.i ++ x.bytes ++ seeds ++ tagOf (hashed "pingo/key-id" x.bytes 64) k.i seeds)).run = some (.ok (⟨ρ, x,
      ⟨x.sid, x.salt, hashed "pingo/key-id" x.bytes 64, k.i, fun H => slice seeds 32 (k.held.idxOf H)⟩⟩, [])) := by
  intro seeds
  have ls : seeds.length = 32 * k.held.length := flat_length _ _ _ hl
  have lt : (tagOf (hashed "pingo/key-id" x.bytes 64) k.i seeds).length = 32 := hashed_length ..
  unfold loaded
  rw [run_bind, run_get]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [show (two k.i ++ x.bytes ++ seeds ++ tagOf (hashed "pingo/key-id" x.bytes 64) k.i seeds).length - 8258 = seeds.length by
    simp only [List.length_append, two_length, hx.length, lt]; omega, List.append_assoc, List.append_assoc,
    ← List.append_nil (two _ ++ _)]
  refine (Eats.num (k.i.2.trans hN)).bind ((Eats.take hx.length).bind ((Eats.take rfl).bind ((Eats.need rfl).bind0
    ((show Eats (underKid _ _ _) [] _ from (Eats.need rfl).bind0 hv).bind0 ((Eats.take lt).bind1 ((Eats.need rfl).bind0 ?_)))))) []
  rw [dif_pos k.i.2]
  exact (Eats.need ls).bind0 (.pure _)
end Rl

theorem reloads : Reloads := by
  intro C ρ s msg rest record stored sig cert hs h1 h2 h3 hl hc hn hv
  obtain ⟨hs, hρ⟩ := Rl.setup_eats hs
  have hN : ∀ r ∈ Coin.rows.take 10, r.N < 2 ^ 16 := by decide +kernel
  have y : Yields (s.certify C) fun r => ∃ x : Record, Rl.Formed x ∧ x.did = didOf s.desc ∧ x.sid = s.k.sid ∧ x.salt = s.k.salt ∧ r.1 = x.bytes ∧
      r.2.1 = two s.k.i ++ x.bytes ++ s.k.held.flatMap s.k.seed ++ tagOf (hashed "pingo/key-id" x.bytes 64) s.k.i (s.k.held.flatMap s.k.seed) := by
    unfold Run.certify
    exact .bind fun y => .bind fun _ => .bind fun _ => .pure ⟨_, Rl.formed_of _ _ (Rl.hashed_length ..) h1 (Rl.hashed_length ..) h2 h3,
      rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨x, hx, hd, e1, e2, rfl, rfl⟩ := y _ _ hc
  refine ⟨x, _, Rl.loaded_ok (Rl.verified_eats hs hx hd hn hv) hx s.k (hN ρ hρ) hl, rfl, rfl, e1, e2, fun H hH => ?_⟩
  have hH : H ∈ s.k.held := hH
  have := List.idxOf_lt_length_of_mem hH
  exact (Rl.slice_flat _ 32 _ _ this hl).trans (by rw [List.getElem_idxOf])

end Refine.Pingo
