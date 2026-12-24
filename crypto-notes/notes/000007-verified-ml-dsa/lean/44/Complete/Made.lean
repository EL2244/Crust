import Complete.Defs
import Complete.Fresh
import Signer.JoinFacts
import OnProgram.FipsC
/-! Key generation on a fresh seed gives a good key. -/
namespace MlDsa.Complete
open Skel Skel.Prog Skel.Dist Classical Signer Signer.Spec Fr
open Problems (Y Mat polysQ abar matLaw keyLaw tab bytesOf)
open Orc (octets)
attribute [local irreducible] MlDsa.hash Fips.coeffs Fips.halves Fips.matrix octets Even cap packed flat abar polysQ secret matLaw keyLaw iid

/-- The matrix and the secret give a bad key. -/
noncomputable def bad (A : Mat) (s : Nat → Int) : Rat := ind (decide (¬ (Even A ∧ Small (low (flat (abar A (polysQ s)))))))
noncomputable def missed (rows : List (List Nat)) (ss : List Bytes) : Rat :=
  if Short rows ∨ Short (ss.map Fips.halves) then 1 else bad (Fips.matrix rows) (secret ss)

theorem lost_streams (hd : Dry) (rows : List (List Nat)) : (iid (octets 512) 8).E (missed rows) ≤
    (if Short rows then 1 else keyLaw.E (bad (Fips.matrix rows))) + (8 : Nat) * (1 / 2 ^ 280) := by
  have z : (0 : Rat) ≤ (8 : Nat) * (1 / 2 ^ 280) := by decide +kernel
  split
  · next c =>
    have := (iid (octets 512) 8).E_le_const (f := missed rows) zero_le_one' fun ss _ => by rw [missed, if_pos (.inl c)]
    generalize ((8 : Nat) * (1 / 2 ^ 280) : Rat) = v at *
    grind
  · next c =>
    refine Rat.le_trans (E_mono (g := fun ss => (if Short (ss.map Fips.halves) then 0 else bad (Fips.matrix rows) (secret ss)) +
      if ∃ a ∈ ss, (Fips.halves a).length < 256 then 1 else 0) _ fun ss => ?_) ?_
    · have e : Short (ss.map Fips.halves) ↔ ∃ a ∈ ss, (Fips.halves a).length < 256 := by simp [Short]
      by_cases d : Short (ss.map Fips.halves)
      · rw [missed, if_pos (.inr d), if_pos d, if_pos (e.1 d), Rat.zero_add]
      · rw [missed, if_neg (fun h => h.elim c d), if_neg d, if_neg (mt e.2 d), Rat.add_zero]
    · rw [E_add, Sd.law_secret fun s _ => bad (Fips.matrix rows) s]
      have a := any_iid (p := fun a => (Fips.halves a).length < 256) hd 8
      have b := E_mono keyLaw fun s => (iid (octets 512) 8).E_le_const (c := bad (Fips.matrix rows) s)
        (f := fun ss => if Short (ss.map Fips.halves) then 0 else bad (Fips.matrix rows) s) (ind_nonneg _) fun ss _ => by
          split
          · exact ind_nonneg _
          · exact Rat.le_refl
      exact Rat.le_trans (Rat.add_le_add_right.2 b) (Rat.add_le_add_left.2 a)
theorem lost_rows (hk : Keys) : (iid ((octets 1008).map fun s => (Fips.coeffs s).take 256) 16).E
    (fun rows => if Short rows then 1 else keyLaw.E (bad (Fips.matrix rows))) ≤ 1 / 2 ^ keyBits - 1 / 2 ^ 200 + (16 : Nat) * (1 / 2 ^ 540) := by
  refine Rat.le_trans (close_iid (by decide +kernel) close_row 16 _ fun rows => ?_) (Rat.add_le_add_right.2 ?_)
  · split
    · exact ⟨zero_le_one', Rat.le_refl⟩
    · exact ⟨E_nonneg _ fun _ => ind_nonneg _, E_le_const _ zero_le_one' fun _ _ => ind_le_one _⟩
  · rw [← Orc.matLaw_hats]
    refine Rat.le_trans (E_mono_supp fun A hA => ?_) hk
    rw [if_neg, Orc.matrix_hats hA]
    · exact Rat.le_refl
    · rintro ⟨a, m, h⟩
      obtain ⟨n, -, rfl⟩ := List.mem_map.1 m
      rw [Orc.length_hats] at h; omega

attribute [local irreducible] squares in
theorem small_of {t t' : Nat → Int} (h : ∀ n < 1024, t' n = t n) (a : Small t) : Small t' := by
  have e : ∀ o n, o + n ≤ 1024 → squares t' o n = squares t o n := fun o n l => by
    unfold squares
    exact congrArg List.sum (List.map_congr_left fun j m => by rw [h _ (by have := List.mem_range.1 m; omega)])
  refine ⟨fun n l => h n l ▸ a.1 n l, by rw [e 0 _ (by omega)]; exact a.2.1, fun i l => by rw [e _ _ (by omega)]; exact a.2.2 i l⟩
theorem read_key {ρ K tr : Bytes} (a : ρ.length = 32) (b : K.length = 32) (c : tr.length = 64) {s : Nat → Int} (hs : Problems.Short s)
    (t : Nat → Int) : (skOf ρ K tr s t).take 32 = ρ ∧ ((skOf ρ K tr s t).drop 32).take 32 = K ∧
      (∀ n < 2048, unpacked 3 2 (skOf ρ K tr s t) 128 n = s n) ∧ ∀ n < 1024, unpacked 13 4096 (skOf ρ K tr s t) 896 n = low t n := by
  unfold skOf
  refine ⟨?_, ?_, fun n l => ?_, fun n l => ?_⟩
  · rw [List.append_assoc, List.append_assoc, List.append_assoc, List.take_left' a]
  · rw [List.append_assoc, List.append_assoc, List.append_assoc, List.drop_left' a, List.take_left' b]
  · have := hs n l
    have e : n = 256 * (n / 256) + n % 256 := by omega
    rw [e] at this ⊢
    rw [List.append_assoc, PPf.unpacked_packed _ (by simp only [List.length_append]; omega) (by omega) (by omega) (by omega)]
  · have p := Rounding.power2Round_spec (t n)
    have e : n = 256 * (n / 256) + n % 256 := by omega
    have u := PPf.unpacked_packed (c := 13) (n := 4) (o := 896) (b := 4096) (v := fun n => (Rounding.power2Round (t n)).2)
      (pre := ρ ++ K ++ tr ++ packed 3 2 8 s) (i := n / 256) (j := n % 256) []
      (by simp only [List.length_append, PPf.length_packed]; omega) (by omega) (by omega) (by rw [← e]; omega)
    rwa [List.append_nil, ← e] at u
theorem length_pk {ρ : Bytes} (a : ρ.length = 32) (t : Nat → Int) : (pkOf ρ t).length = 1312 :=
  Sig.Codec.length_pkEncode ..

/-- The key is missing or not sound. -/
noncomputable def miss (r : Events × Tab) : Rat := ind (decide (¬ ((reply r.1).1 ≠ [] ∧ Sound (reply r.1).2 r.2)))
/-- Key generation after the streams are read. -/
noncomputable def last (x : Bytes) (A : List (List Nat)) (ss : List Bytes) : Orc Events :=
  let shown : Events := .reveal (x.take 32) :: ss.map fun s => .reveal (pattern s)
  if Short A ∨ Short (ss.map Fips.halves) then .ret (shown ++ [.reply [] []]) else
  let t := flat (abar (Fips.matrix A) (polysQ (secret ss)))
  (hash .shake256 (pkOf (x.take 32) t) 64).bind fun tr =>
    .ret (shown ++ [.reveal ((pkOf (x.take 32) t).drop 32), .reply (pkOf (x.take 32) t) (skOf (x.take 32) (x.drop 96) tr (secret ss) t)])
def streams (x : Bytes) : Orc (List Bytes) := (List.range 8).mapM fun r => hash .shake256 ((x.drop 32).take 64 ++ [r, 0]) 512
attribute [local irreducible] Fips.expandA pkOf skOf in
theorem keygen_eq (ξ : Bytes) : keygen ξ = (hash .shake256 (ξ ++ [4, 4]) 128).bind fun x =>
    (Fips.expandA (x.take 32)).bind fun A => (streams x).bind (last x A) := rfl

attribute [local irreducible] pkOf skOf unpacked Fips.expandA Small Problems.Short in
theorem last_le {x : Bytes} (hx : x.length = 128) (A : List (List Nat)) (ss : List Bytes) (τ : Tab)
    (hA : ∀ O, Extends O τ → Gives O (Fips.expandA (x.take 32)) A) (hK : ∀ p ∈ τ, p.1.2.1.length = 128 → p.1.2.1.take 32 ≠ x.drop 96) :
    ((last x A ss).run (lazy (FinSum.univ Y)) τ).E miss ≤ missed A ss := by
  unfold last missed
  dsimp only
  split
  · exact run_le_one _ _ fun _ => ind_le_one _
  next c =>
  rw [E_run_bind]
  refine E_le_const _ (ind_nonneg _) fun r hr => ?_
  rw [run, E_pure]
  have a : (x.take 32).length = 32 := by rw [List.length_take]; omega
  have b : (x.drop 96).length = 32 := by rw [List.length_drop]; omega
  have e : (Ev.reveal (x.take 32) :: ss.map fun s => .reveal (pattern s) : Events) = (x.take 32 :: ss.map pattern).map .reveal := by simp
  have lp := length_pk a (flat (abar (Fips.matrix A) (polysQ (secret ss))))
  obtain ⟨k1, k2, k3, k4⟩ := read_key a b (run_rets (Join.hash_rets ..) hr).1 (Sd.secret_short ss) (flat (abar (Fips.matrix A) (polysQ (secret ss))))
  unfold miss bad
  by_cases g : Even (Fips.matrix A) ∧ Small (low (flat (abar (Fips.matrix A) (polysQ (secret ss)))))
  · rw [decide_eq_false (not_not_intro ?_), ind_false]
    · exact ind_nonneg _
    rw [e, Join.reply_append]
    refine ⟨fun (z : pkOf _ _ = []) => absurd (z ▸ lp) (by decide), ?_⟩
    show Sound (skOf _ _ _ _ _) r.2
    refine ⟨A, fun h => c (.inl h), g.1, ?_, small_of k4 g.2, fun O hO => ?_, fun p m l => ?_⟩
    · have := Sd.secret_short ss
      unfold Problems.Short at this ⊢
      exact fun n l => k3 n l ▸ this n l
    · rw [k1]; exact hA O fun p y h => hO p y (run_keeps hr p y h)
    · rw [k2]
      rcases run_adds (asks_hash ..) hr p m with h | h
      · exact hK p h l
      · rw [h.2, lp] at l; cases l
  · rw [decide_eq_true g, ind_true]; exact ind_le_one _

theorem sum_le {a b c d e : Rat} (h : a ≤ b - c + d) (k : d + e ≤ c) : a + e ≤ b := by grind
theorem asks_rej (x : Bytes) : Asks (At .shake128 x) (Fips.rejNTTPoly x) := (asks_hash ..).bind fun _ => trivial
theorem streams_le (hk : Keys) (hd : Dry) {x : Bytes} (hx : x.length = 128) (τ : Tab)
    (h : ∀ p ∈ τ, (p.1.1 = .shake256 ∧ p.1.2.1.length = 34) ∨ (p.1.2.1.take 32 ≠ (x.drop 0).take 32 ∧
      p.1.2.1.take 32 ≠ (x.drop 32).take 32 ∧ p.1.2.1.take 32 ≠ (x.drop 96).take 32)) :
    (((Fips.expandA (x.take 32)).bind fun A => (streams x).bind (last x A)).run (lazy (FinSum.univ Y)) τ).E miss ≤ 1 / 2 ^ keyBits := by
  have a : (x.take 32).length = 32 := by rw [List.length_take]; omega
  have b : ((x.drop 32).take 64).length = 64 := by rw [List.length_take, List.length_drop]; omega
  have pA : Asks (fun p => p.2.1.length = 34) (Fips.expandA (x.take 32)) :=
    asks_mapM _ fun n _ => (asks_rej _).mono fun p m => by rw [m.2, List.length_append, a]; rfl
  have pS : Asks (fun p => p.2.1.length = 66) (streams x) :=
    asks_mapM _ fun n _ => (asks_hash ..).mono fun p m => by rw [m.2, List.length_append, b]; rfl
  have lA := law_mapM (uY := FinSum.univ Y) (P := fun n => At .shake128 (x.take 32 ++ [n % 4, n / 4]))
    (f := fun n => Fips.rejNTTPoly (x.take 32 ++ [n % 4, n / 4])) (D := (octets 1008).map fun s => (Fips.coeffs s).take 256)
    (fun _ => asks_rej _)
    (fun n τ h G => by rw [E_map, ← law_hash _ _ _ τ h]; exact E_run_map ..) (List.range 16)
    (List.pairwise_lt_range.imp fun l p m m' => by
      have := List.append_cancel_left (m.2.symm.trans m'.2)
      simp only [List.cons.injEq] at this; omega) τ
    (fun n _ p m c => (h p m).elim (fun z => nomatch z.1.symm.trans c.1) fun z => z.1 (by rw [c.2, List.take_left' a]; rfl))
    fun rows => (if Short rows then 1 else keyLaw.E (bad (Fips.matrix rows))) + (8 : Nat) * (1 / 2 ^ 280)
  rw [List.length_range, E_add (iid _ _), Problems.PF.E_one (Orc.iid_mass (by rw [Problems.PF.mass_map, Orc.octets_mass]) _)] at lA
  have n : (16 : Nat) * (1 / 2 ^ 540 : Rat) + (8 : Nat) * (1 / 2 ^ 280) ≤ 1 / 2 ^ 200 := by decide +kernel
  have r := lost_rows hk
  rw [E_run_bind]
  refine Rat.le_trans (Rat.le_trans (E_mono_supp fun r hr => ?_) (le_of_eq' lA)) (sum_le r n)
  have t1 := run_adds pA hr
  refine Rat.le_trans ?_ (lost_streams hd r.1)
  have lS := law_mapM (uY := FinSum.univ Y) (P := fun n => At .shake256 ((x.drop 32).take 64 ++ [n, 0]))
    (f := fun n => hash .shake256 ((x.drop 32).take 64 ++ [n, 0]) 512) (fun _ => asks_hash ..)
    (fun n τ h G => law_hash _ _ _ τ h G) (List.range 8)
    (List.pairwise_lt_range.imp fun l p m m' => by
      have := List.append_cancel_left (m.2.symm.trans m'.2)
      simp only [List.cons.injEq] at this; omega) r.2
    (fun n _ p m c => by
      have l : p.1.2.1.length = 66 := by rw [c.2, List.length_append, b]; rfl
      rcases t1 p m with z | z
      · rcases h p z with y | y
        · omega
        · exact y.2.1 (by rw [c.2, List.take_append_of_le_length (by omega), List.take_take]; rfl)
      · omega) (missed r.1)
  rw [List.length_range] at lS
  rw [E_run_bind, ← lS]
  refine E_mono_supp fun v hv => last_le hx _ _ _
    (fun O hO => run_gives (Orc.expandA_noCoin _) hr fun p y z => hO p y (run_keeps hv p y z)) fun p m l => ?_
  rcases run_adds pS hv p m with z | z
  · rcases t1 p z with z | z
    · rcases h p z with y | y
      · omega
      · exact fun c => y.2.2 (by rw [c, List.take_of_length_le (by rw [List.length_drop]; omega)])
    · omega
  · omega

attribute [local irreducible] Fips.expandA streams last miss in
theorem seed_le (hk : Keys) (hd : Dry) {ξ : Bytes} (hξ : ξ.length = 32) (τ : Tab) (h : ¬ ∃ p ∈ τ, p.1.2.1.take 32 = ξ) :
    ((keygen ξ).run (lazy (FinSum.univ Y)) τ).E miss ≤ 1 / 2 ^ keyBits + 3 * (τ.length * (1 / 2 ^ 256)) := by
  let meets (o : Nat) (x : Bytes) : Rat := if ∃ p ∈ τ, p.1.2.1.take 32 = (x.drop o).take 32 then 1 else 0
  have n : ∀ o x, 0 ≤ meets o x := fun o x => by dsimp only [meets]; split <;> simp
  have k : (0 : Rat) ≤ 1 / 2 ^ keyBits := div_nonneg' zero_le_one' (Rat.pow_nonneg (by decide))
  have l := law_hash .shake256 (ξ ++ [4, 4]) 128 τ (fun p m c => h ⟨p, m, by rw [c.2, List.take_left' hξ]⟩)
    fun x => 1 / 2 ^ keyBits + (meets 0 x + meets 32 x + meets 96 x)
  rw [E_add (octets _), E_add (octets _), E_add (octets _), Problems.PF.E_one (Orc.octets_mass _)] at l
  have a : (octets 128).E (meets 0) ≤ _ := hit _ _ (window 0 96) τ
  have b : (octets 128).E (meets 32) ≤ _ := hit _ _ (window 32 64) τ
  have c : (octets 128).E (meets 96) ≤ _ := hit _ _ (window 96 0) τ
  rw [keygen_eq, E_run_bind]
  have R := @streams_le hk hd
  generalize (τ.length * (1 / 2 ^ 256) : Rat) = v at *
  generalize (1 / 2 ^ keyBits : Rat) = w at *
  refine Rat.le_trans (Rat.le_trans (E_mono_supp fun r hr => ?_) (le_of_eq' l)) (by grind)
  have := n 0 r.1; have := n 32 r.1; have := n 96 r.1
  by_cases g : ∃ o ∈ [0, 32, 96], ∃ p ∈ τ, p.1.2.1.take 32 = (r.1.drop o).take 32
  · refine Rat.le_trans (run_le_one _ _ fun _ => by unfold miss; exact ind_le_one _) ?_
    obtain ⟨o, m, g⟩ := g
    have : meets o r.1 = 1 := if_pos g
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl <;> grind
  · refine Rat.le_trans (R (run_rets (Join.hash_rets ..) hr).1 _ fun p m => ?_) (by grind)
    rcases run_adds (asks_hash ..) hr p m with z | z
    · exact .inr ⟨fun c => g ⟨0, by simp, p, z, c⟩, fun c => g ⟨32, by simp, p, z, c⟩, fun c => g ⟨96, by simp, p, z, c⟩⟩
    · exact .inl ⟨z.1, by rw [z.2, List.length_append, hξ]; rfl⟩

attribute [local irreducible] keygen miss in
theorem seeds_le (hk : Keys) (hd : Dry) (τ : Tab) :
    (octets 32).E (fun ξ => ((keygen ξ).run (lazy (FinSum.univ Y)) τ).E miss) ≤ 1 / 2 ^ keyBits + (τ.length : Rat) / 2 ^ 240 := by
  let meets (x : Bytes) : Rat := if ∃ p ∈ τ, p.1.2.1.take 32 = (x.drop 0).take 32 then 1 else 0
  have a : (octets 32).E meets ≤ _ := hit _ _ (window 0 0) τ
  have k : (0 : Rat) ≤ 1 / 2 ^ keyBits := div_nonneg' zero_le_one' (Rat.pow_nonneg (by decide))
  have z : (0 : Rat) ≤ τ.length * (1 / 2 ^ 256) := Rat.mul_nonneg Rat.natCast_nonneg (by decide +kernel)
  have n : (τ.length : Rat) * (4 * (1 / 2 ^ 256)) ≤ τ.length / 2 ^ 240 :=
    Rat.mul_le_mul_of_nonneg_left (show 4 * (1 / 2 ^ 256 : Rat) ≤ (2 ^ 240)⁻¹ by decide +kernel) Rat.natCast_nonneg
  have R := fun ξ l => @seed_le hk hd ξ l τ
  generalize (τ.length / 2 ^ 240 : Rat) = v' at *
  generalize (1 / 2 ^ 256 : Rat) = v at *
  generalize (1 / 2 ^ keyBits : Rat) = w at *
  refine Rat.le_trans (E_mono_supp (g := fun ξ => w + 3 * (τ.length * v) + meets ξ) fun ξ hξ => ?_) ?_
  · have l := (Orc.octets_supp hξ).1
    have e : (ξ.drop 0).take 32 = ξ := List.take_of_length_le (Nat.le_of_eq l)
    by_cases g : ∃ p ∈ τ, p.1.2.1.take 32 = ξ
    · have : meets ξ = 1 := if_pos (e.symm ▸ g)
      refine Rat.le_trans (run_le_one _ _ fun _ => by unfold miss; exact ind_le_one _) (by grind)
    · have : meets ξ = 0 := if_neg (e.symm ▸ g)
      rw [this, Rat.add_zero]
      exact R _ l g
  · rw [E_add, Problems.PF.E_one (Orc.octets_mass _)]
    grind
theorem made (hk : Keys) (hd : Dry) : Made := fun τ =>
  Rat.le_trans (le_of_eq' (Orc.unifT_bytes 32 fun ξ => ((keygen ξ).run (lazy (FinSum.univ Y)) τ).E miss)) (seeds_le hk hd τ)
end MlDsa.Complete
