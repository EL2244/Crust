import Rep3.EndToEnd.BatchOracles
/-! One run of the presigning program is one key check and the sessions of the static game. -/
namespace Faest.Rep3.E2E
open Prog hiding pure bind
open List (range)
open Parse

namespace Batching
variable (D : Scenario) (κ : KeyFn D.C) (o : Owner D.C) (b : Batch) (nonce x : Bits)

def run (coin : Nat → D.C.K) : Presigning D.C :=
  ⟨D.H, o.pk, b, fun i => element D.C (ofBits ((presignProgram D.C D.H o.pk b).inputs i)
    (if D.corrupt = some i then x else D.honestInput κ o b nonce i)), coin⟩

def supplied : Nat → D.C.K := element D.C (ofBits ((presignProgram D.C D.H o.pk b).inputs (D.corrupt.getD 0)) x)

theorem run_corrupt {i} (h : D.corrupt = some i) (coin) : (run D κ o b nonce x coin).input i = supplied D o b x := by
  rw [supplied, h]; simp only [run, ite_eq_left h]; rfl

theorem run_honest (hf : Fits D.C) {i} (hi : i ∈ b.signers) (h : D.corrupt ≠ some i) (coin) :
    (i ∈ b.first.toList → ∀ n (h : n < 3), (run D κ o b nonce x coin).input i n = (o.share i)[n]) ∧
      ∀ j, j < b.size → Holds (run D κ o b nonce x coin) j i (D.coinsOf κ o ⟨b, nonce, j⟩ i) :=
  signerInput_read (run D κ o b nonce x coin) hf hi (by simp only [run, ite_eq_right h, Scenario.honestInput, ite_eq_left hi])

theorem run_triple (hf : Fits D.C) (coin) : (trio D.C).interpolate b.first (fun p => if b.first[p] ∈ D.setup.corrupt
    then (Vector.replicate 2 (Vector.ofFn fun c : Fin 3 => supplied D o b x c))[p] else o.share b.first[p]) = (run D κ o b nonce x coin).triple := by
  refine congrArg ((trio D.C).interpolate b.first) (funext fun p : Fin 2 => ?_)
  show _ = Vector.ofFn fun c : Fin 3 => (run D κ o b nonce x coin).input b.first[p] c
  split
  next h => rw [run_corrupt _ _ _ _ _ _ (Option.mem_toList.1 h)]; simp
  next h =>
    refine Vector.ext fun n hn => ?_
    rw [Vector.getElem_ofFn]
    exact ((run_honest D κ o b nonce x hf ((batch_facts b).2.2.2.2.2 p) (h ∘ Option.mem_toList.2) coin).1 (by simp) n hn).symm

theorem run_holds (hf : Fits D.C) (coin) {j} (hj : j < b.size) (i) (hi : i ∈ b.signers) :
    Holds (run D κ o b nonce x coin) j i (coinsAt D κ o b nonce (D.sessionInput b (D.corrupt.getD 0) (supplied D o b x)) j)[i] := by
  simp only [coinsAt, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]
  by_cases h : D.corrupt = some i
  · rw [ite_eq_right (·.2 h), ← run_corrupt D κ o b nonce x h coin, h]; exact holds_sessionInput hf ..
  · rw [ite_eq_left ⟨hi, h⟩]; exact (run_honest D κ o b nonce x hf hi h coin).2 j hj

def format (v : D.C.K) (rs : List (Static.Opened (trio D.C))) : Bits :=
  let each (f : (trio D.C).Blob → Vector D.C.K 7 → Bits) : Bits := rs.flatMap fun | .ok blob aPlusP => f blob aPlusP | _ => []
  (rs.flatMap fun | .ok blob _ => toBits blob.pub.ivpre | .aborted ivpre => toBits ivpre | .refused => []) ++
    (toBits v.val ++ (each (fun blob _ => commitmentBits blob.pub) ++ (each (fun blob _ => voleHashBits blob.pub) ++
    ((if b.early then each fun _ aPlusP => bitsK aPlusP.toList else []) ++ each fun blob _ => bitsK (D.maskedShares b blob)))))

theorem runBatch_eq (n) : D.runBatch o.pk n b nonce x =
    .query (.check b.first (.replicate _ (Vector.ofFn fun c => supplied D o b x c))) fun v : Option D.C.K =>
    (mapList (β := Static.Opened (trio D.C)) (fun j => ask (S := D.Ideal) (.presign n (Session.sid ⟨b, nonce, j⟩ D.C)
      (.replicate _ (D.sessionInput b (D.corrupt.getD 0) (supplied D o b x) j)))) (range b.size)).bind fun rs =>
    .pure (format D b (v.getD 0) rs) := rfl

theorem related (hD : D.Standard) (R : Presigning D.C) (hH : R.H = D.H) (hpk : R.pk = o.pk) {given ω} {z : Nat → Draw D.C}
    (holds : ∀ j, j < R.batch.size → ∀ i ∈ R.batch.signers, Holds R j i (coinsAt D κ o R.batch nonce given j)[i])
    (coin : ∀ n, R.coin n = (ω :: ((range R.batch.size).map z).flatMap (coinList R.batch)).getD n 0)
    {t : Static.State (trio D.C)} (ht : ∀ j, t.sessions.lookup (Session.sid ⟨R.batch, nonce, j⟩ D.C) = none)
    {key} (hk : key = if R.keyCheck = 0 then some R.triple[0].val else none) :
    R.opened = format D R.batch R.keyCheck (((range R.batch.size).map fun j => (j, z j)).map (answer D κ o R.batch nonce given key)) ∧
    D.AfterBatch κ o R.batch nonce R.opened t
      (((range R.batch.size).map fun j => (j, z j)).foldl (store D κ o R.batch nonce given key) { t with checks := t.checks ++ [key] }) := by
  have ⟨lam, hf⟩ := standard hD
  have rd {j} (hj : j < R.batch.size) := read_coins lam hf R coin hj
  have pre {j} (hj : j < R.batch.size) : preOf D o R.triple[0].val (z j) = R.presig j := by
    rw [preOf, Presigning.presig, hH, hpk, (rd hj).1, (rd hj).2.1]
  have ea {f g : Nat → Bits} (h : ∀ j, j < R.batch.size → f j = g j) : (range R.batch.size).flatMap f = (range R.batch.size).flatMap g :=
    flatMap_congr fun j hj => h j (List.mem_range.1 hj)
  have ap {a b c d : Bits} (h : a = b) (k : c = d) : a ++ c = b ++ d := by rw [h, k]
  constructor
  · by_cases h : R.keyCheck = 0
    · simp only [hk, ite_eq_left h, Presigning.opened, ite_eq_right (not_not_intro h), format, List.flatMap_map, answer]
      refine ap (ea fun j hj => ?_) (ap rfl (ap (ea fun j hj => ?_) (ap (ea fun j hj => ?_)
        (ap (congrArg (if R.batch.early then · else []) (ea fun j hj => ?_)) (ea fun j hj => ?_))))) <;> rw [pre hj]
      · simp only [blobOf, (presig_shaped R j).iv]
      · simp only [blobOf]
      · simp only [blobOf]
      · rw [(rd hj).2.2.1]
      · rw [maskedShares_eq hD R (holds j hj) (rd hj).2.2.2]
    · simp only [hk, ite_eq_right h, Presigning.opened, ite_eq_left h, format, List.flatMap_map, answer]
      exact ap (ea fun j hj => by rw [(rd hj).2.1]) (ap rfl (by simp))
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := stored D κ o R.batch nonce given key (t := { t with checks := t.checks ++ [key] }) ht z R.batch.size _ rfl
  refine ⟨by rw [a1]; exact List.length_append, a2, a3, a4, fun sid h => a5 sid fun j _ => h j, fun j pub hj e => ?_⟩
  rw [← hH, ← hpk, readPub_opened R hj] at e
  split at e
  next h =>
    refine ⟨_, _, a6 _ j (hk.trans (ite_eq_left h)) hj, by rw [pre hj, Option.some.inj e], fun i hi hc => ?_⟩
    simp [coinsAt, hi, hc]
  next => cases e

end Batching
open Batching

theorem batchStep (D : Scenario) (hD : D.Standard) : D.BatchStep := by
  intro κ o b nonce x t ht f₁ f₂ _ _ hR _
  have ⟨lam, hf⟩ := standard hD
  rw [Scenario.runProgram, expect_bind, expect_bits, runBatch_eq, simulate_query, expect_bind]
  have le {a b c d : Rat} (h : a = b) (k : d = c) (l : b ≤ c) : a ≤ d := h ▸ k ▸ l
  refine le (mean_coins lam hf b fun coin => f₁ ⟨(Batching.run D κ o b nonce x coin).opened, fun _ => []⟩)
    (check_expect D κ o b (run_triple D κ o b nonce x hf fun _ => 0) t _) (avg_mono fun ω => ?_)
  simp only [simulate_bind, expect_bind, simulate_pure, expect_pure]
  generalize hk : (if _ = (0 : D.C.K) then some _ else none : Option D.C.Key) = key
  rw [sessions_expect D κ o b nonce _ (key := key) (t := { t with checks := t.checks ++ [key] }) List.nodup_range (by simp) fun j _ => ht j,
    List.length_range]
  refine mean_mono fun zs len => hR _ _ ?_
  obtain ⟨z, rfl⟩ : ∃ z, zs = (range b.size).map z := ⟨_, eq_range zs default len⟩
  rw [List.zip, List.zipWith_map_right, List.zipWith_self]
  have ⟨e, a⟩ := related D κ o nonce hD (Batching.run D κ o b nonce x ((ω :: ((range b.size).map z).flatMap (coinList b)).getD · 0)) rfl rfl
    (ω := ω) (z := z) (fun j hj => run_holds D κ o b nonce x hf _ hj) (fun _ => rfl) ht hk.symm
  rw [e] at a
  exact ⟨congrArg (Output.mk · _) e, a⟩

end Faest.Rep3.E2E
