import Sponge.LangBig
import Sponge.FiveBytes
import Sponge.OKemFips203
import Kem.Code
/-! The code of kem_sha over a table: result and leakage. -/
namespace Threshold.Lang
open Processor Small
open Kem.Ora (spot)
variable {π : Sponge.St → Sponge.St}

/-- The leakage of kem_sha over a table, for this rate and suffix and these lengths of out, a and b. -/
def shaLeaks (r d lo la lb : Nat) : Events :=
  (full keccakOracle (KCode.kem_sha.with flat).body (KCode.kem_sha.head.frame [r, d] [zeros lo, zeros la, zeros lb]) []).2 ++ [.leak []]
/-- The uses of the sponge in ML-KEM. -/
def Four (r d n : Nat) : Prop := r = 168 ∧ d = 31 ∧ n < 168 ∨ r = 136 ∧ d = 31 ∨ r = 136 ∧ d = 6 ∨ r = 72 ∧ d = 6
theorem sha_apart (r d : Nat) (y a b : Bytes) : Apart (KCode.kem_sha.head.writable · = true)
    (Small.inner KCode.kem_sha.head (wholes [y, a, b]) (heapOf [y, a, b])) (entered KCode.kem_sha.head [r, d] (heapOf [y, a, b])) :=
  have h := entry_apart KCode.kem_sha.head [y, a, b]
  ⟨h.1, h.2⟩

section
open Kp Keccak
open Sponge (feedF outF feedF_append feedF_pos)
variable {O : Oracle} {β : Stmt} {F : Vec → Vec} {r d : Nat}
theorem spot_five {M : Bytes} (h : Four r d M.length) :
    Sponge.Five.rate (spot r d M).1 (spot r d M).2 = r ∧ Sponge.Five.padded (spot r d M).1 (spot r d M).2 = pad r d M := by
  have l : ∀ t, 168 ≤ (List.replicate 168 0 ++ t :: M).length := fun t => by rw [List.length_append, List.length_replicate]; omega
  have g : ∀ t, (List.replicate 168 0 ++ t :: M).getD 168 0 = t := fun t => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate]; rfl
  have k : ∀ t, (List.replicate 168 0 ++ t :: M).drop 169 = M := fun t => by
    rw [show List.replicate 168 0 ++ t :: M = (List.replicate 168 0 ++ [t]) ++ M by rw [List.append_assoc]; rfl]
    exact List.drop_left' (by rw [List.length_append, List.length_replicate]; rfl)
  rcases h with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have e : spot 168 31 M = (.shake128, M) := rfl
    have n : ¬(Dom.shake128 = .shake128 ∧ 168 ≤ M.length) := fun z => by omega
    rw [e]; exact ⟨if_neg n, if_neg n⟩
  · have e : spot 136 31 M = (.shake256, M) := rfl
    have n : ¬(Dom.shake256 = .shake128 ∧ 168 ≤ M.length) := fun z => nomatch z.1
    rw [e]; exact ⟨if_neg n, if_neg n⟩
  · have e : spot 136 6 M = (.shake128, .replicate 168 0 ++ 0 :: M) := rfl
    have x : Sponge.Five.rate .shake128 (.replicate 168 0 ++ 0 :: M) = 136 := (if_pos ⟨rfl, l 0⟩).trans (if_pos (g 0))
    rw [e]; exact ⟨x, (if_pos ⟨rfl, l 0⟩).trans (by rw [x, k])⟩
  · have e : spot 72 6 M = (.shake128, .replicate 168 0 ++ 1 :: M) := rfl
    have x : Sponge.Five.rate .shake128 (.replicate 168 0 ++ 1 :: M) = 72 := (if_pos ⟨rfl, l 1⟩).trans (if_neg (by rw [g]; decide))
    rw [e]; exact ⟨x, (if_pos ⟨rfl, l 1⟩).trans (by rw [x, k])⟩
theorem Four.rate {n : Nat} (h : Four r d n) : (0 < r ∧ r ≤ 200) ∧ 0 < d ∧ d < 128 := by
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
theorem sha_stream {M : Bytes} (h : Four r d M.length) (n : Nat) : stream (Sponge.Five.sponge π) (spot r d M).1 (spot r d M).2 n =
    (List.range n).map (outF (onLanes π) r (close r d (feedF (onLanes π) r (zeros 25, 0) M))) := by
  obtain ⟨e1, e2⟩ := spot_five h
  have : ∀ j, Chunk.bytes (Sponge.Five.sponge π ((spot r d M).1, (spot r d M).2, j)) = (List.finRange 64).map fun i =>
      outF (onLanes π) r (close r d (feedF (onLanes π) r (zeros 25, 0) M)) (64 * j + i.val) := fun j =>
    List.map_congr_left fun i _ => by
      rw [Sponge.Five.sponge_eq, e1, e2]
      exact Sponge.sponge_pad onLanes_lanes h.rate.1.1 h.rate.1.2 h.rate.2 M _
  unfold stream
  simp only [this, Keccak.chunks_eq, ← List.map_take, List.take_range]
  congr 2; omega

theorem sha_on : (KCode.kem_sha.with β).body = withBody β KCode.kem_sha.body := by rw [Lang.on_other (by decide)]
theorem sha_body : withBody β KCode.kem_sha.body = .seq ((absorbB β).call (some 2) [.lit 0, .var 0] [3, 1])
    (.seq ((absorbB β).call (some 2) [.var 2, .var 0] [3, 2]) ((squeezeB β).call none [.var 2, .var 0, .var 1] [3, 0])) := by
  rw [← absorb_on, ← squeeze_on, ← on_call, ← on_call, ← on_call]; rfl
theorem sha_wp (hb : Computes O β F) (hr : 0 < r ∧ r ≤ 200) (y a b : Vec) (hy : y.size < 2 ^ 64) :
    wp O (withBody β KCode.kem_sha.body) [r, d, 0] [y, a, b, zeros 25] [] (fun _ as tr' => tr' = [] ∧ as.getD 0 #[] =
      ((List.range y.size).map (outF F r (close r d (feedF F r (zeros 25, 0) (a.toList ++ b.toList))))).toArray) fun _ => False := by
  have pos : ∀ {B p s m}, (B, p) = feedF F r s m → s.2 < r → p < r := fun {B p s m} e h => by
    have := feedF_pos (F := F) s m h
    rw [← e] at this
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq this) (Nat.mod_lt _ hr.1)
  rw [sha_body]
  refine wp_seq (wp_call (p := absorbB β) (rs := [⟨3, 0, 25⟩, ⟨1, 0, a.size⟩]) rfl rfl (.cons Val.lit (.cons (Val.var rfl) .nil))
    (.cons (Reg.all (A := zeros 25) rfl size_zeros Val.lit (Val.len rfl size_zeros)) (.cons (Reg.all (A := a) rfl rfl Val.lit (Val.len rfl rfl)) .nil))
    (.fix rfl rfl (.any rfl .nil)) (absorbB_does hb size_zeros hr.1 hr.2) ?_)
  intro B hB p h
  have h1 : (B, p) = feedF F r (zeros 25, 0) a.toList := h
  show wp O _ [r, d, p] [y, a, b, splice (zeros 25) 0 B] [] _ _
  rw [splice_all size_zeros hB]
  refine wp_seq (wp_call (p := absorbB β) (rs := [⟨3, 0, 25⟩, ⟨2, 0, b.size⟩]) rfl rfl (.cons (Val.var rfl) (.cons (Val.var rfl) .nil))
    (.cons (Reg.all (A := B) rfl hB Val.lit (Val.len rfl hB)) (.cons (Reg.all (A := b) rfl rfl Val.lit (Val.len rfl rfl)) .nil))
    (.fix rfl rfl (.any rfl .nil)) (absorbB_does hb hB (pos h1 hr.1) hr.2) ?_)
  intro C hC q h
  have h2 : (C, q) = feedF F r (B, p) b.toList := h
  show wp O _ [r, d, q] [y, a, b, splice B 0 C] [] _ _
  rw [splice_all hB hC]
  refine wp_call (p := squeezeB β) (rs := [⟨3, 0, 25⟩, ⟨0, 0, y.size⟩]) rfl rfl (.cons (Val.var rfl) (.cons (Val.var rfl) (.cons (Val.var rfl) .nil)))
    (.cons (Reg.all (A := C) rfl hC Val.lit (Val.len rfl hC)) (.cons (Reg.all (A := y) rfl rfl Val.lit (Val.len rfl rfl)) .nil))
    (.fix rfl rfl (.any rfl .nil)) (squeezeB_does hb hC (pos h2 (pos h1 hr.1)) hr.2 hy) ?_
  intro E hE z hz v h
  have h3 : z = ((List.range y.size).map (outF F r (close r d (C, q)))).toArray := h
  refine ⟨rfl, ?_⟩
  show splice y 0 z = _
  rw [splice_all rfl hz, h3, h2, h1, ← feedF_append]
theorem sha_full (hb : Computes O β F) (hr : 0 < r ∧ r ≤ 200) (y a b : Vec) (hy : y.size < 2 ^ 64) :
    ∃ t, (full O (withBody β KCode.kem_sha.body) (KCode.kem_sha.head.frame [r, d] [y, a, b]) []).1 = some t ∧
      t.arr 0 = ((List.range y.size).map (outF F r (close r d (feedF F r (zeros 25, 0) (a.toList ++ b.toList))))).toArray ∧
      noLeak (full O (withBody β KCode.kem_sha.body) (KCode.kem_sha.head.frame [r, d] [y, a, b]) []).2 = [] := by
  have h := sha_wp (d := d) hb hr y a b hy
  have e : St.of [r, d, 0] [y, a, b, zeros 25] = KCode.kem_sha.head.frame [r, d] [y, a, b] := rfl
  unfold wp at h
  rw [e, show ([] : Events) = noLeak [] from rfl, den_eq_full] at h
  rcases hx : full O (withBody β KCode.kem_sha.body) (KCode.kem_sha.head.frame [r, d] [y, a, b]) [] with ⟨_ | t, u⟩ <;> rw [hx] at h
  · exact h.elim
  · exact ⟨t, rfl, by rw [← h.2]; simp [St.arr], h.1⟩
theorem sha_okOn : KCode.kem_sha.body.okOn (KCode.kem_sha.head.env true) = true := by decide +kernel
theorem sha_leaks (hr : 0 < r ∧ r ≤ 200) (y a b : Vec) (hy : y.size < 2 ^ 64) :
    (full O (withBody (table π) KCode.kem_sha.body) (KCode.kem_sha.head.frame [r, d] [y, a, b]) []).2 ++ [.leak []] =
      shaLeaks r d y.size a.size b.size := by
  obtain ⟨t1, a1, -, n1⟩ := sha_full (O := O) (d := d) (table_computes (π := π)) hr y a b hy
  obtain ⟨t2, a2, -, n2⟩ := sha_full (O := O) (d := d) flat_computes hr (zeros y.size) (zeros a.size) (zeros b.size) (by rw [size_zeros]; exact hy)
  have go : ∀ (ρ : Nat → Expr), Mute ρ → ∀ (y' a' b' : Vec) u, [y', a', b'].map (·.size) = [y, a, b].map (·.size) →
      (full O (withBody (tableOf ρ) KCode.kem_sha.body) (KCode.kem_sha.head.frame [r, d] [y', a', b']) []).1 = some u →
      noLeak (full O (withBody (tableOf ρ) KCode.kem_sha.body) (KCode.kem_sha.head.frame [r, d] [y', a', b']) []).2 = [] →
      (full O (withBody (tableOf ρ) KCode.kem_sha.body) (KCode.kem_sha.head.frame [r, d] [y', a', b']) []).2 =
        ((exec' (withBody flat KCode.kem_sha.body) (KCode.kem_sha.head.frame [r, d] [y, a, b]) fun _ => .done).feedO O []).1.map unseen :=
    fun ρ hρ y' a' b' u e a n => by
      have lo : Low (KCode.kem_sha.head.env true) (KCode.kem_sha.head.frame [r, d] [y', a', b']) (KCode.kem_sha.head.frame [r, d] [y, _, b]) :=
        Low.frame _ ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun i hi => match i, hi with
          | 0, hi | 1, hi | 2, hi => absurd hi (by decide +kernel)
          | _ + 3, _ => rfl⟩ e
      obtain ⟨ev, k1, k2⟩ := Sims.on (O := O) seen_keeps hρ mute_flat _ _ _ sha_okOn lo []
      unfold full at a n ⊢
      have a' : ((exec (askO O) keepAll (withBody (tableOf ρ) KCode.kem_sha.body) (KCode.kem_sha.head.frame [r, d] [y', a', b'])).run []).1 = some u := a
      rw [a'] at k2
      obtain ⟨_, -, k2⟩ := k2
      have k1' : ((exec (askO O) keepAll (withBody (tableOf ρ) KCode.kem_sha.body) (KCode.kem_sha.head.frame [r, d] [y', _, b'])).run.run []).2 = ev :=
        k1.trans (List.nil_append _)
      rw [k1'] at n ⊢
      have := k2 (fun _ => .done) []
      rw [n, feedO_done] at this
      exact (unseen_seen n).symm.trans (congrArg (List.map unseen) (this.trans (List.append_nil _)).symm)
  have e2 := go _ mute_flat _ _ _ _ (by simp) a2 n2
  have e1 := (go _ mute_pick _ _ _ _ rfl a1 n1).trans e2.symm
  have pl : (withBody flat KCode.kem_sha.body).plain = true := on_plain (tableOf_plain _) _ (by decide +kernel)
  unfold shaLeaks
  rw [sha_on, full, full, ← exec_plain (askO O) (askO keccakOracle) keepAll _ pl]
  exact congrArg (· ++ [Ev.leak []]) e1
end
theorem sha_view (g : Head) (vs : List Nat) (ins : List Bytes) :
    Places.view (wholes ins ++ fresh ins.length g.locals) (g.frame vs (ins.map (·.toArray))) = g.frame vs (ins.map (·.toArray)) :=
  have h := start_view g ins
  st_ext rfl (congrArg (·.arrs.size) h) fun a => congrArg (·.arr a) h
theorem sha_wf : ∃ sc, (withBody (table π) KCode.kem_sha.body).wf KCode.kem_sha.head false [] [0, 1] = .ok sc := by
  have : (KCode.kem_sha.body.wf KCode.kem_sha.head false [] [0, 1]).isOk = true := by decide +kernel
  cases e : KCode.kem_sha.body.wf KCode.kem_sha.head false [] [0, 1] with
  | ok sc => exact ⟨sc, on_wf (π := π) _ (by decide +kernel) e⟩
  | error _ => rw [e] at this; cases this
theorem sha_big (O : Oracle) {r d : Nat} (y a b : Bytes) (h : Four r d (a ++ b).length) (hy : y.length < 2 ^ 64) :
    ∃ t m', Big O (fun _ => true) (KCode.kem_sha.on π).body (Small.inner KCode.kem_sha.head (wholes [y, a, b]) (heapOf [y, a, b]))
        (entered KCode.kem_sha.head [r, d] (heapOf [y, a, b])) 0 t (some (m', 0)) ∧ noLeak t = [] ∧
      t ++ [.leak []] = shaLeaks r d y.length a.length b.length ∧
      (left (heapOf [y, a, b]) m').arr 0 = (stream (Sponge.Five.sponge π) (spot r d (a ++ b)).1 (spot r d (a ++ b)).2 y.length).toArray := by
  have ap := sha_apart r d y a b
  obtain ⟨sc, wf⟩ := sha_wf (π := π)
  obtain ⟨t, f1, f2, f3⟩ := sha_full (O := O) (d := d) (table_computes (π := π)) h.rate.1 y.toArray a.toArray b.toArray (by simpa using hy)
  have f4 := sha_leaks (π := π) (O := O) (d := d) h.rate.1 y.toArray a.toArray b.toArray (by simpa using hy)
  rw [sha_stream h, Proc.on, sha_on]
  rw [show [y.toArray, a.toArray, b.toArray] = [y, a, b].map (·.toArray) from rfl] at f1 f3 f4
  generalize withBody (table π) KCode.kem_sha.body = B at wf f1 f3 f4 ⊢
  generalize KCode.kem_sha.head = g at *
  have e1 : Small.inner g (wholes [y, a, b]) (heapOf [y, a, b]) = wholes [y, a, b] ++ fresh [y, a, b].length g.locals := by simp [Small.inner, heapOf]
  have e2 : entered g [r, d] (heapOf [y, a, b]) = g.frame [r, d] ([y, a, b].map (·.toArray)) := by simp [entered, Head.frame, heapOf]
  rw [e1, e2] at ap ⊢
  have tw := Stmt.twin (O := O) _ wf ap []
  rw [sha_view] at tw
  unfold full at f1 f3 f4
  rcases e : (hexec (askO O) keepAll B _ _).run.run [] with ⟨x, u⟩
  rw [e, f1] at tw
  obtain ⟨tw1, tw2⟩ := tw
  rw [← tw1] at f3 f4
  rcases x with _ | m'
  · exact tw2.elim
  obtain ⟨rfl, kp⟩ := tw2
  have q := commits_quiet f3
  have big := big_of_hexec (dur := fun _ => true) _ _ _ 0 _ _ e (no_fault f3)
  rw [upTo_passes (passes_quiet q 0), passes_quiet q 0, if_pos rfl, q] at big
  refine ⟨u, m', big, f3, f4, ?_⟩
  have at_ : Places.at (wholes [y, a, b] ++ fresh [y, a, b].length g.locals) 0 = ⟨0, 0, y.length⟩ := by simp [Places.at, wholes]
  have sz : (m'.arr 0).size = y.length := by rw [kp.size]; simp [frame_arr]
  have n : 0 < m'.arrs.size := by rw [kp.n]; simp [Head.frame]
  rw [view_arr, at_, St.read, slice_all sz] at f2
  refine Eq.trans ?_ f2
  simp [left, heapOf, St.arr, Array.getD_eq_getD_getElem?, Array.getElem?_extract, n, Nat.succ_le_of_lt n]
  split
  · rfl
  · omega
end Threshold.Lang
