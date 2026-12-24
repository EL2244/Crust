import OnProgram.Met
import OnProgram.Views
/-! Oracles that read their input, under which calls on other secrets show the same. -/
namespace MlDsa.PPf
open Sig Sig.Polys Sig.Encode MlDsa.Orc MlDsa.Lang MlDsa.Pf Classical
open MlDsa.Signer.Spec (Short Pass pattern secret unpacked rows flat cent failZ failR hint hintOk pkOf skOf events)
open MlDsa.Signer (bent mild still front keyView muView)
open Problems (tab polysQ)
open Rounding (power2Round modpm)
variable (O : Oracle)

theorem stream_all {p : Nat → Prop} {d : Dom} (h : ∀ x j i, p (O (d, x, j) i).val) (x : Bytes) (n : Nat) : ∀ b ∈ stream O d x n, p b := fun b hb => by
  obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 (List.mem_of_mem_take hb)
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hj
  exact h ..
theorem stream_start {d : Dom} {x : Bytes} {n k : Nat} (hk : k ≤ 64 ∧ 64 ≤ n) (h : ∀ i : Fin 64, i.val < k → O (d, x, 0) i = 0) :
    (stream O d x n).take k = .replicate k 0 := by
  obtain ⟨m, e⟩ : ∃ m, (n + 63) / 64 = m + 1 := ⟨(n + 63) / 64 - 1, by omega⟩
  rw [stream, e, List.range_succ_eq_map, List.flatMap_cons, List.take_take, Nat.min_eq_left (by omega),
    List.take_append_of_le_length (by rw [length_bytes]; omega)]
  refine List.ext_getElem (by rw [List.length_take, length_bytes, List.length_replicate]; omega) fun i h1 h2 => ?_
  rw [List.length_replicate] at h2
  simp only [Chunk.bytes, List.getElem_take, List.getElem_map, List.getElem_replicate]
  rw [h _ (by simpa using h2)]; rfl

theorem bent_lt (d : Dom) (x : Bytes) (n : Nat) : ∀ b ∈ stream (bent O) d x n, b < 64 := stream_all _ (fun x j i => by
  unfold bent; split
  · decide
  · exact Nat.mod_lt _ (by decide)) x n
theorem length_coeffs (s : Bytes) (h : ∀ b ∈ s, b < 64) : (Fips.coeffs s).length = s.length / 3 := by
  match s with
  | a :: b :: c :: s =>
    have := h a (by simp); have := h b (by simp); have := h c (by simp)
    rw [OnLists.coeffs_cons (by omega) (by omega), if_pos (by omega), List.length_cons, length_coeffs s fun x hx => h x (by simp [hx])]
    simp only [List.length_cons]; omega
  | [] | [_] | [_, _] => simp [OnLists.coeffs]
theorem sib_fills (g : Nat → Bool) (s : Bytes) (h : ∀ b ∈ s, b < 64) : ∀ i c, 64 ≤ i → 256 ≤ i + s.length → 256 ≤ (sibLoop g s i c).2 := by
  induction s with
  | nil => exact fun _ _ _ k => k
  | cons b s ih =>
    intro i c a k
    have := h b List.mem_cons_self
    rw [sibLoop]
    split
    · assumption
    · rw [if_neg (by omega)]; exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) _ _ (by omega) (by rw [List.length_cons] at k; omega)
attribute [local irreducible] stream Fips.coeffs sibLoop
theorem bent_full (ρ : Bytes) : ¬ Short (rowsA (bent O) ρ) := fun ⟨_, h, k⟩ => by
  obtain ⟨n, -, rfl⟩ := List.mem_map.1 h
  rw [List.length_take, length_coeffs _ (bent_lt O _ _ _), length_stream] at k; omega
theorem bent_ball (ct : Bytes) : 256 ≤ (ballO (bent O) ct).2 :=
  sib_fills _ _ (fun b hb => bent_lt O _ _ _ b (List.mem_of_mem_drop hb)) _ _ (by omega) (by rw [List.length_drop, length_stream]; omega)
theorem mask_start (ρ : Bytes) (κ : Nat) (h : ∀ x (i : Fin 64), i.val < 3 → O (.shake256, x, 0) i = 0) :
    coef (polysQ (maskO O ρ κ) 0) 0 = 524288 := by
  rw [← rowY_eq _ ρ κ (by omega), coef_ofInts _ (by omega), rowY, ← List.take_append_drop 3 (stream ..), stream_start (k := 3) _ (by omega) (h _)]
  generalize List.drop 3 _ = z
  simp [bitUnpack, simpleBitUnpack, bytesToBits, intToBits, bitsToInt]
attribute [local irreducible] maskO matA sib toq matVec ballO polysQ failR hint hintOk rowsA
theorem z_fails (ct : Bytes) {y s s' : Nat → Int} (hs : ∀ n, -2 ≤ s n ∧ s n ≤ 2) (es : polysQ s' 0 = polysQ s 0) (hy : coef (polysQ y 0) 0 = 524288) :
    (failZ 0 (cent fun l => polysQ y l + toq (sib O ct) * polysQ s' l)).or = true := by
  have a := small_product O ct hs 0 0
  refine (or_tab ..).2 ⟨0, by omega, ?_⟩
  rw [cent, flat, Nat.zero_div, Nat.zero_mod, coef_add, hy, es]
  simp only [Rounding.norm_eq, modpm] at a
  unfold Sig.cmod
  split at a <;> split <;> omega
theorem rejects (A : Problems.Mat) (μ ρ : Bytes) (κ : Nat) {s s' t : Nat → Int} (hs : ∀ n, -2 ≤ s n ∧ s n ≤ 2) (es : polysQ s' 0 = polysQ s 0)
    (hy : coef (polysQ (maskO O ρ κ) 0) 0 = 524288) : (passO O A s' t μ ρ κ).accepts = false := by
  unfold Pass.accepts passO
  dsimp only
  rw [z_fails O _ hs es hy]; simp
theorem all_rejected {g : Nat → Pass} (h : ∀ κ, (g κ).full = true ∧ (g κ).accepts = false) (n κ : Nat) :
    events false (upToO Pass.stops g n κ) = .replicate n (.reveal [0]) ++ [.reply [] []] := by
  induction n generalizing κ with
  | zero => rfl
  | succ n ih =>
    rw [upToO, if_neg (by simp [Pass.stops, h]), List.replicate_succ, List.cons_append, ← ih (κ + 7), events, events, List.getLast?_cons]
    cases (upToO Pass.stops g n (κ + 7)).getLast? <;> simp [Pass.shows, Pass.sig, h]
attribute [local irreducible] events upToO skOf pkOf unpacked Problems.abar List.replicate Fips.keyGen flat muView passO in
theorem bent_view {O' : Oracle} {ξ pk sk : Bytes} (h : Gives O' (Fips.keyGen ξ) (some (pk, sk))) (μ rnd : Bytes) :
    Gives (bent O) (muView none sk μ rnd) (.reveal (pk.take 32) :: .replicate 1024 (.reveal [0]) ++ [.reply [] []]) := by
  obtain ⟨ρ, K, tr, s, a, b, c, d, hs, rfl, rfl⟩ := key_parts h
  obtain ⟨_, g⟩ := mu_view (bent O) false (skOf ρ K tr s (flat (Problems.abar (matA O' ρ) (polysQ s)))) μ rnd
  rw [signMuO, if_neg (bent_full O _), passesO, all_rejected (fun κ => ⟨by unfold passO; exact decide_eq_true (bent_ball ..),
    rejects _ _ _ _ κ hs (sk_s a b c hs 0 (by omega)) (mask_start _ _ κ fun _ _ hi => if_pos ⟨rfl, hi⟩)⟩), sk_rho a, List.map_cons, List.map_append, List.map_replicate] at g
  rw [pk_rho a fun x m => d x (by simp [m])]; exact g

theorem mild_128 (x : Bytes) (n : Nat) : stream (mild O) .shake128 x n = .replicate n 0 :=
  List.eq_replicate_iff.2 ⟨length_stream .., stream_all (p := (· = 0)) _ (fun _ _ _ => by unfold mild; rw [if_pos (.inl rfl)]; rfl) x n⟩
theorem mild_bytes (x : Bytes) (n : Nat) : ∀ b ∈ stream (mild O) .shake256 x n, b ∈ [0, 1, 16, 17] := stream_all _ (fun x j i => by
  unfold mild; split
  · decide
  · generalize O _ i = v; revert v; decide +kernel) x n
theorem mild_ball (ct : Bytes) : 256 ≤ (ballO (mild O) ct).2 := by
  unfold ballO
  exact sib_fills _ _ (fun b hb => (by decide : ∀ b ∈ [0, 1, 16, 17], b < 64) b (mild_bytes O _ _ b (List.mem_of_mem_drop hb))) _ _ (by omega)
    (by rw [List.length_drop, length_stream]; omega)
theorem mild_shows (ρA μ ρ : Bytes) (κ : Nat) {s s' t : Nat → Int} (hs : ∀ n, -2 ≤ s n ∧ s n ≤ 2) (es : ∀ i, i < 15 → polysQ s' i = polysQ s i) :
    let p := passO (mild O) (matA (mild O) ρA) s' t μ ρ κ
    p.ct = stream (mild O) .shake256 (μ ++ Signer.Spec.high fun _ => 0) 64 ∧ p.full = true ∧ p.okR = true ∧ p.okZ = false := by
  unfold passO
  dsimp only
  rw [show matVec (matA (mild O) ρA) (polysQ (maskO (mild O) ρ κ)) = fun _ => 0 from funext (zero_mat (mild_128 O) _ _)]
  generalize stream (mild O) .shake256 (μ ++ _) _ = ct
  refine ⟨rfl, decide_eq_true (mild_ball ..), (Bool.not_eq_true' _).mpr (Bool.eq_false_iff.2 fun h => ?_),
    (Bool.not_eq_false' _).mpr (z_fails _ ct hs (es 0 (by omega)) (mask_start _ ρ κ fun _ i hi => if_pos (.inr ⟨rfl, Nat.lt_trans hi (by decide)⟩)))⟩
  unfold failR at h
  obtain ⟨n, hn, h⟩ := (or_tab ..).1 h
  have := small_product (mild O) ct hs (7 + n / 256) (n % 256)
  rw [flat, es _ (by omega), coef_sub, coef_zero] at h
  generalize coef _ _ = x at h this
  have k : (0 - x) % 8380417 % 8380417 ≤ 120 ∨ 8380417 - 120 ≤ (0 - x) % 8380417 % 8380417 := by
    simp only [Rounding.norm_eq, modpm] at this; split at this <;> omega
  have k' : 0 ≤ (0 - x) % 8380417 % 8380417 ∧ (0 - x) % 8380417 % 8380417 < 8380417 := by omega
  simp only [Rounding.low_eq, Rounding.decompose, modpm] at h
  generalize (0 - x) % 8380417 % 8380417 = u at h k k'
  rcases k with k | k <;> split at h <;> split at h <;> dsimp only at h <;> omega
theorem all_quick {g : Nat → Pass} {c : Bytes} (h : ∀ κ, (g κ).ct = c ∧ (g κ).full = true ∧ (g κ).okR = true ∧ (g κ).okZ = false) (n κ : Nat) :
    events true (upToO Pass.stops g n κ) = (List.replicate n [.reveal c, .reveal [1], .reveal [0]]).flatten ++ [.reply [] []] := by
  induction n generalizing κ with
  | zero => rfl
  | succ n ih =>
    rw [upToO, if_neg (by simp [Pass.stops, Pass.accepts, h]), List.replicate_succ, List.flatten_cons, List.append_assoc, ← ih (κ + 7), events, events,
      List.getLast?_cons]
    cases (upToO Pass.stops g n (κ + 7)).getLast? <;> simp [Pass.shows, Pass.sig, Pass.accepts, Pass.bit, h]
attribute [local irreducible] events upToO skOf pkOf unpacked Problems.abar List.replicate Fips.keyGen flat passO Signer.Spec.sign in
theorem mild_quick (μ : Bytes) (hμ : μ.length = 64) : ∃ c, ∀ O' ξ pk sk rnd, Gives O' (Fips.keyGen ξ) (some (pk, sk)) →
    Gives (mild O) (Signer.Spec.sign true true sk μ rnd)
      (.reveal (pk.take 32) :: (List.replicate 1024 [.reveal c, .reveal [1], .reveal [0]]).flatten ++ [.reply [] []]) := by
  refine ⟨stream (mild O) .shake256 (μ ++ Signer.Spec.high fun _ => 0) 64, fun O' ξ pk sk rnd h => ?_⟩
  obtain ⟨ρ, K, tr, s, a, b, c, d, hs, rfl, rfl⟩ := key_parts h
  have g := gives_sign (mild O) true true (skOf ρ K tr s (flat (Problems.abar (matA O' ρ) (polysQ s)))) μ rnd
  rw [signO, if_pos rfl, if_pos hμ, signMuO, if_neg (zero_full (mild_128 O) _), passesO,
    all_quick (fun κ => mild_shows O _ _ _ κ hs (sk_s a b c hs)), sk_rho a] at g
  rw [pk_rho a fun x m => d x (by simp [m])]; exact g
theorem mild_halves (s : Bytes) (h : ∀ b ∈ s, b ∈ [0, 1, 16, 17]) :
    pattern s = .replicate s.length 3 ∧ (Fips.halves s).length = 2 * s.length ∧ ∀ v ∈ Fips.halves s, 0 ≤ v := by
  induction s with
  | nil => exact ⟨rfl, rfl, nofun⟩
  | cons b s ih =>
    obtain ⟨i1, i2, i3⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have e : Fips.halves (b :: s) = Fips.halves [b] ++ Fips.halves s := by simp only [Fips.halves_eq, List.flatMap_cons, List.filterMap_append]; simp
    have k : ∀ b ∈ [0, 1, 16, 17], pattern [b] = [3] ∧ (Fips.halves [b]).length = 2 ∧ ∀ v ∈ Fips.halves [b], 0 ≤ v := by decide
    obtain ⟨k1, k2, k3⟩ := k b (h b List.mem_cons_self)
    refine ⟨?_, by rw [e, List.length_append, k2, i2, List.length_cons]; omega, fun v hv => (List.mem_append.1 (e ▸ hv)).elim (k3 v) (i3 v)⟩
    rw [show pattern (b :: s) = pattern [b] ++ pattern s from rfl, k1, i1]; rfl
attribute [local irreducible] Fips.halves pattern Problems.abar simpleBitPack skOf keyView flat streamsS secret pkOf List.replicate in
theorem mild_view (ξ : Bytes) : let pk := pkOf (.replicate 32 0) fun _ => 0
    Gives (mild O) (keyView ξ) (.reveal (.replicate 32 0) :: .replicate 15 (.reveal (.replicate 512 3)) ++ [.reveal (pk.drop 32), .reply pk []]) := by
  intro pk
  have g := key_view (mild O) ξ
  unfold keygenO at g
  dsimp only at g
  rw [stream_start (k := 32) _ (by omega) fun i hi => if_pos (.inr ⟨rfl, hi⟩)] at g
  have k : ∀ a ∈ streamsS (mild O) (((stream (mild O) .shake256 (ξ ++ [8, 7]) 128).drop 32).take 64),
      pattern a = .replicate 512 3 ∧ (Fips.halves a).length = 1024 ∧ ∀ v ∈ Fips.halves a, 0 ≤ v := fun a ha => by
    unfold streamsS at ha
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 ha
    have := mild_halves _ (mild_bytes O ((((stream (mild O) .shake256 (ξ ++ [8, 7]) 128).drop 32).take 64) ++ [r, 0]) 512)
    rwa [length_stream] at this
  have l : (streamsS (mild O) (((stream (mild O) .shake256 (ξ ++ [8, 7]) 128).drop 32).take 64)).length = 15 := by unfold streamsS; simp [tab]
  generalize streamsS _ _ = ss at g k l
  have r : ∀ n, 0 ≤ secret ss n ∧ secret ss n ≤ 2 := fun n => ⟨by
    rw [secret, List.getD_eq_getElem?_getD]
    cases e : (Fips.halves (ss.getD (n / 256) []))[n % 256]? with
    | none => exact Int.le_refl 0
    | some v =>
      have m := List.mem_of_getElem? e
      rw [List.getD_eq_getElem?_getD] at m
      cases e' : ss[n / 256]? with
      | none => rw [e'] at m; simp only [Fips.halves_eq] at m; cases m
      | some a => rw [e'] at m; exact (k a (List.mem_of_getElem? e')).2.2 v m, by unfold secret; exact (halves_range ..).2⟩
  have e : pkOf (.replicate 32 0) (flat (Problems.abar (matA (mild O) (.replicate 32 0)) (polysQ (secret ss)))) = pk := by
    unfold pk pkOf
    refine Codec.pkEncode_congr _ fun i j hi hj => ?_
    have := r (256 * (7 + i) + j)
    rw [rows, rows, flat_at _ _ hj, Problems.abar, zero_mat (mild_128 O), coef_add, coef_zero]
    simp only [polysQ, Rounding.power2Round_eq, modpm]
    rw [coef_ofInts _ hj]
    split <;> split <;> omega
  rw [if_neg (by
    rintro (h | ⟨_, h, z⟩)
    · exact zero_full (mild_128 O) _ h
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h; have := (k a ha).2.1; omega), e,
    show ss.map (fun s => (Ev.reveal (pattern s) : Ev)) = .replicate 15 (.reveal (.replicate 512 3)) from
      List.eq_replicate_iff.2 ⟨by rw [List.length_map, l], fun x hx => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; rw [(k a ha).1]⟩, List.map_append, List.map_cons, List.map_replicate] at g
  exact g
theorem mild_key : let pk := pkOf (.replicate 32 0) fun _ => 0
    (.reveal (.replicate 32 0) :: .replicate 15 (.reveal (.replicate 512 3)) ++ [.reveal (pk.drop 32), .reply pk []] : Seen).getLast? ≠
      some (.reply [] []) := fun h => by
  rw [List.getLast?_append] at h
  have := pk_rho (ρ := .replicate 32 0) (t := fun _ => 0) rfl (by unfold IsBytes; decide)
  rw [(Ev.reply.inj (Option.some.inj h)).1] at this
  cases this
attribute [local irreducible] keyView pkOf List.replicate in
theorem mild_same : ∃ v : Seen, v.getLast? ≠ some (.reply [] []) ∧ ∀ O ξ, Gives (mild O) (keyView ξ) v := ⟨_, mild_key, mild_view⟩

theorem same_events (quick : Bool) {p p' : Pass} (a : p.accepts = true) (a' : p'.accepts = true) (w : weight p.h ≤ Standards.Fips204.ω) (c : p.ct = p'.ct)
    (z : ∀ i j, i < 7 → j < 256 → rows p.z i j = rows p'.z i j) (h : ∀ i j, i < 8 → j < 256 → p.h i j = p'.h i j) :
    events quick [p] = events quick [p'] ∧ (Signer.reply (events quick [p])).1 ≠ [] := by
  have r : p.rest = p'.rest := by
    unfold Pass.rest Signer.Spec.packed tab
    rw [Fips.bitPack_eq, flatMap_congr' fun i hi => bitPack_congr fun j hj => z i j (List.mem_range.1 hi) hj,
      List.map_congr_left fun n hn => by rw [h _ _ (by have := List.mem_range.1 hn; omega) (by omega)]]
  have s : p.sig ≠ [] := by rw [Pass.sig, if_pos a]; exact sigEncode_ne w
  have b := a
  have b' := a'
  simp only [Pass.accepts, Bool.and_eq_true] at b b'
  refine ⟨?_, ?_⟩
  · cases quick <;> simp only [events, Pass.shows, Pass.sig, a, a', b, b', c, r, sigEncode_congr _ z h, List.flatMap_singleton, List.getLast?_singleton, Option.elim,
      if_true, Bool.not_true, Bool.false_eq_true, if_false]
  · cases quick <;> simpa [events, Pass.shows, Pass.rest, Pass.bit, Signer.reply, a, b] using s
attribute [local irreducible] events unpacked Fips.keyGen Signer.Spec.sign cent failZ Signer.reply in
theorem still_same {O' : Oracle} {ξ ξ' pk pk' sk sk' : Bytes} (h : Gives (mild O) (Fips.keyGen ξ) (some (pk, sk)))
    (h' : Gives (mild O') (Fips.keyGen ξ') (some (pk', sk'))) (e : front sk = front sk') (quick : Bool) (μ rnd rnd' : Bytes) (hμ : μ.length = 64) :
    ∃ l, Gives still (Signer.Spec.sign quick true sk μ rnd) l ∧ Gives still (Signer.Spec.sign quick true sk' μ rnd') l ∧ (Signer.reply l).1 ≠ [] := by
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have g := gives_sign still quick true sk μ rnd
  have g' := gives_sign still quick true sk' μ rnd'
  rw [signO, if_pos rfl, if_pos hμ, signMuO, if_neg (zero_full still_128 _), passesO, upToO] at g g'
  generalize stream still .shake256 _ 64 = ρ at g
  generalize stream still .shake256 _ 64 = ρ' at g'
  obtain ⟨a, k⟩ := still_accepts (mild_128 O) h μ ρ
  obtain ⟨a', k'⟩ := still_accepts (mild_128 O') h' μ ρ'
  rw [if_pos (by rw [Pass.stops, a]; exact Bool.or_true _)] at g
  rw [if_pos (by rw [Pass.stops, a']; exact Bool.or_true _), ← e1] at g'
  rw [← e1] at a' k'
  have y : maskO still ρ 0 = maskO still ρ' 0 := by unfold maskO; simp only [still_256]
  have s : ∀ i, i < 7 → polysQ (unpacked 3 2 sk 128) i = polysQ (unpacked 3 2 sk' 128) i := fun i hi => by
    have u : ∀ x : Bytes, (x.drop (128 + 32 * 3 * i)).take (32 * 3) = (((x.drop 128).take 672).drop (32 * 3 * i)).take (32 * 3) := fun x => by
      rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]
    rw [← polysQ_unpacked, ← polysQ_unpacked, u, u, e2]
  obtain ⟨w, n⟩ := same_events quick a a' (passO_weight _ a) (by unfold passO; simp only [still_256])
    (fun i j hi hj => by
      unfold passO
      simp only [still_256, rows]
      unfold cent
      rw [flat_at _ _ hj, flat_at _ _ hj, y, s i hi]) fun i j hi hj => (k i j hi hj).trans (k' i j hi hj).symm
  rw [← w] at g'
  generalize events quick _ = l at g g' n
  refine ⟨_, g, g', ?_⟩
  unfold Signer.reply at n ⊢
  exact n
end MlDsa.PPf
