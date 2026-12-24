import Leaky.View
import Leaky.Replies
/-! The events are the views of the attempts, and the events of the specification are read off them. -/
namespace MlDsa.View
open Skel Classical Lang PPf Pf Pm Orc Signer Signer.Spec
open Problems (Mat polysQ tab)
open Sig.Polys (Rq toq matVec coef ofInts)
open Sig.Encode
open Rounding (highBits lowBits makeHint modpm)
variable (O : Oracle)

def nats (l : List Bool) : Bytes := l.map (·.toNat)
def tail (p : Pass) : List Bytes := [packed 18 131072 4 p.z, tab 1024 fun n => (p.h (n / 256) (n % 256)).toNat]
def raw (p : Pass) (w : Bytes) (fz fr : List Bool) : List Bytes :=
  [p.ct, w, nats fz, nats fr] ++ if p.okZ && p.okR then (if p.okH then [1] :: tail p else [[0]]) else []
theorem rest_eq (p : Pass) : p.rest = (tail p).map .reveal := rfl
theorem shows_eq (p : Pass) (w : Bytes) (fz fr : List Bool) : Leaky.shows p w fz fr = (raw p w fz fr).map .reveal := by
  unfold Leaky.shows raw
  cases p.okZ <;> cases p.okR <;> cases p.okH <;> rfl
theorem one_mem (l : List Bool) : 1 ∈ nats l ↔ l.or = true := by
  induction l with
  | nil => simp [nats]
  | cons b l ih => cases b <;> simp_all [nats]
theorem places_eq (n : Nat) {p : Nat → Nat → Bool} {f : Nat → Bool} (h : ∀ i j, i < n → j < 256 → p i j = f (256 * i + j)) :
    places n p = nats (tab (256 * n) f) := by
  unfold places nats tab
  rw [List.map_map]
  refine List.map_congr_left fun m hm => ?_
  have := List.mem_range.1 hm
  rw [h _ _ (by omega) (by omega), Nat.div_add_mod]; rfl

/-- v is the view of the attempt p. -/
def Views (p : Pass) (v : List Bytes) : Prop := ∃ w fz fr, v = raw p w fz fr ∧ p.okZ = !fz.or ∧ p.okR = !fr.or ∧
  p.full = decide (256 ≤ (ballO O p.ct).2) ∧ (p.accepts = true → weight p.h ≤ Standards.Fips204.ω)
theorem clear {p : Pass} {fz fr : List Bool} (hz : p.okZ = !fz.or) (hr : p.okR = !fr.or) :
    1 ∈ nats fz ++ nats fr ↔ ¬ (p.okZ && p.okR) = true := by
  rw [List.mem_append, one_mem, one_mem, hz, hr]; cases fz.or <;> cases fr.or <;> simp
theorem parts_cons {p : Pass} {v : List Bytes} (h : Views O p v) (l : List Bytes) : parts (v ++ l) = v :: parts l := by
  obtain ⟨w, fz, fr, rfl, hz, hr, -⟩ := h
  unfold raw
  simp only [List.cons_append, List.nil_append]
  rw [parts]
  simp only [clear hz hr]
  cases (p.okZ && p.okR) <;> cases p.okH <;> simp [tail]
theorem parts_flatten {ι : Type} {g : ι → Pass} {V : ι → List Bytes} (h : ∀ k, Views O (g k) (V k)) :
    ∀ l : List ι, parts (l.map V).flatten = l.map V
  | [] => by simp [parts]
  | k :: l => by rw [List.map_cons, List.flatten_cons, parts_cons O (h k), parts_flatten h l]
attribute [local irreducible] Fips.sampleInBall ballO tail Pass.rest in
theorem narrow_gives {p : Pass} {v : List Bytes} (h : Views O p v) (quick : Bool) :
    ∃ u, Gives O (narrow quick p.accepts v) u ∧ u.map .reveal = p.shows quick := by
  obtain ⟨w, fz, fr, rfl, hz, hr, hf, -⟩ := h
  have e0 : (raw p w fz fr)[0]! = p.ct := rfl
  have e2 : (raw p w fz fr)[2]! = nats fz := rfl
  have e3 : (raw p w fz fr)[3]! = nats fr := rfl
  have f : 256 ≤ (ballO O p.ct).2 ↔ p.full = true := by rw [hf, decide_eq_true_eq]
  have z : fz.or = !p.okZ := by rw [hz, Bool.not_not]
  have r : fr.or = !p.okR := by rw [hr, Bool.not_not]
  unfold narrow
  rw [e0, e2, e3]
  cases quick
  all_goals
    refine ⟨_, gives_bind O (gives_ball O _) (gives_pure O _), ?_⟩
    simp only [f, one_mem, z, r, Pass.shows, Pass.accepts, raw, rest_eq]
    by_cases a : p.full = true <;> by_cases b : p.okZ = true <;> by_cases c : p.okR = true <;> by_cases d : p.okH = true <;>
      simp [a, b, c, d, Pass.bit]
theorem sig_empty {p : Pass} {v : List Bytes} (h : Views O p v) : (!p.sig.isEmpty) = p.accepts := by
  obtain ⟨_, _, _, -, -, -, -, c⟩ := h
  unfold Pass.sig
  cases a : p.accepts
  · rfl
  · rw [if_pos rfl, List.isEmpty_eq_false_iff.2 (sigEncode_ne (c a))]; rfl

/-- The counters of the attempts that are made. -/
def made (g : Nat → Pass) (n κ : Nat) : List Nat := upToO (fun k => (g k).stops) id n κ
theorem upTo_made {α : Type} (f : Nat → α) (π : α → Pass) (n κ : Nat) :
    upToO (fun a => (π a).stops) f n κ = (made (fun k => π (f k)) n κ).map f := by
  unfold made
  induction n generalizing κ with
  | zero => rfl
  | succ n ih =>
    unfold upToO
    dsimp only [id]
    split
    · rfl
    · rw [ih]; rfl
theorem narrowAll_gives {g : Nat → Pass} {V : Nat → List Bytes} (h : ∀ k, Views O (g k) (V k)) (quick : Bool) (n κ : Nat) :
    ∃ u, Gives O (narrowAll quick (((made g n κ).map g).getLast?.elim [] (·.sig)) ((made g n κ).map V)) u ∧
      u.map .reveal = ((made g n κ).map g).flatMap (·.shows quick) := by
  unfold made
  induction n generalizing κ with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ n ih =>
    obtain ⟨u, a, b⟩ := narrow_gives O (h κ) quick
    unfold upToO
    dsimp only [id]
    split
    · refine ⟨u ++ [], gives_bind O ?_ (gives_bind O (gives_pure O []) (gives_pure O _)), by simp [b]⟩
      rw [← sig_empty O (h κ)] at a
      exact a
    · next c =>
      have na : (g κ).accepts = false := by revert c; unfold Pass.stops; cases (g κ).accepts <;> simp
      obtain ⟨u', a', b'⟩ := ih (κ + 4)
      rw [na] at a
      generalize upToO _ id n (κ + 4) = l at a' b' ⊢
      cases l with
      | nil =>
        refine ⟨u ++ [], gives_bind O ?_ (gives_bind O (gives_pure O []) (gives_pure O _)), by simp [b]⟩
        rw [← na, ← sig_empty O (h κ)] at a
        exact a
      | cons k l =>
        exact ⟨u ++ u', gives_bind O a (gives_bind O a' (gives_pure O _)), by rw [List.map_append, b, b']; rfl⟩
theorem attempts_gives {f : Nat → Orc (Option (Option Bytes))} {v : Nat → Orc (List Bytes)} {g : Nat → Pass} {V : Nat → List Bytes}
    (hf : ∀ κ, Gives O (f κ) (resOf (g κ))) (hv : ∀ κ, Gives O (v κ) (V κ)) (n κ : Nat) :
    Gives O (attempts f v n κ) ((made g n κ).map V) := by
  unfold made
  induction n generalizing κ with
  | zero => rfl
  | succ n ih =>
    have e := hf κ
    unfold attempts upToO
    unfold resOf at e
    refine gives_bind O (hv κ) ?_
    by_cases a : (g κ).full = true
    · by_cases b : (g κ).accepts = true
      · rw [if_pos a, if_pos b] at e
        rw [if_pos (by simp [Pass.stops, b])]
        exact gives_bind O e rfl
      · rw [if_pos a, if_neg b] at e
        rw [if_neg (by simp [Pass.stops, a, b])]
        exact gives_bind O e (Gives.bind (ih _) rfl)
    · rw [if_neg a] at e
      rw [if_pos (by simp [Pass.stops, a])]
      exact gives_bind O e rfl

section
variable {y w s₁ s₂ t₀ : List (Array Int)} {c : Array Int} {Y W S₁ S₂ T : Nat → Rq}
attribute [local irreducible] cent hint places bitPack weight flat coef in
theorem after (ct w₁ : Bytes) (full : Bool) (hy : ∀ i j, i < 4 → j < 256 → (y[i]!)[j]! = coef (Y i) j)
    (hw : ∀ i j, i < 4 → j < 256 → (w[i]!)[j]! = coef (W i) j)
    (h1 : ∀ i j, i < 4 → j < 256 → ((Fips.scale c s₁)[i]!)[j]! = coef (S₁ i) j)
    (h2 : ∀ i j, i < 4 → j < 256 → ((Fips.scale c s₂)[i]!)[j]! = coef (S₂ i) j)
    (h0 : ∀ i j, i < 4 → j < 256 → ((Fips.scale c t₀)[i]!)[j]! = coef (T i) j) :
    let z (i j : Nat) := (y[i]!)[j]! + ((Fips.scale c s₁)[i]!)[j]!
    let r (i j : Nat) := (w[i]!)[j]! - ((Fips.scale c s₂)[i]!)[j]!
    let h (i j : Nat) := makeHint 95232 (-((Fips.scale c t₀)[i]!)[j]!) (r i j + ((Fips.scale c t₀)[i]!)[j]!)
    let fz := places 4 fun i j => 131072 - 78 ≤ Rounding.norm (z i j)
    let fr := places 4 fun i j => 95232 - 78 ≤ (lowBits 95232 (r i j)).natAbs
    let rest := [(List.range 4).flatMap fun i => bitPack 18 131072 fun j => modpm (z i j) 8380417, places 4 h]
    let Z := cent fun l => Y l + S₁ l
    let R := fun i => W i - S₂ i
    ([ct, w₁, fz, fr] ++ if 1 ∈ fz ++ fr then [] else if (∃ i < 4, ∃ j < 256, 95232 ≤ Rounding.norm ((Fips.scale c t₀)[i]!)[j]!) ∨ 80 < weight h then [[0]] else [1] :: rest) =
      raw ⟨ct, full, !(failZ 0 Z).or, !(failR R).or, decide (hintOk T R), Z, hint T R⟩ w₁ (failZ 0 Z) (failR R) := by
  intro z r h fz fr rest Z R
  have ez : ∀ i j, i < 4 → j < 256 → modpm (z i j) 8380417 = rows Z i j := fun i j hi hj => by
    simp only [z, Z]
    rw [rows, cent, flat_at _ _ hj, Sig.Polys.coef_add, hy i j hi hj, h1 i j hi hj]; exact (cmod_mod _).symm
  have er : ∀ i j, i < 4 → j < 256 → r i j % 8380417 = coef (R i) j % 8380417 := fun i j hi hj => by
    simp only [r, R]
    rw [Sig.Polys.coef_sub, hw i j hi hj, h2 i j hi hj]; exact (Int.emod_emod ..).symm
  have eh : ∀ i j, i < 4 → j < 256 → h i j = hint T R i j := fun i j hi hj => by
    unfold hint; exact hint_congr (by rw [h0 i j hi hj]) (er i j hi hj)
  have a1 : fz = nats (failZ 0 Z) := places_eq 4 fun i j hi hj => by rw [Rounding.norm_eq, ez i j hi hj]; rfl
  have a2 : fr = nats (failR R) := places_eq 4 fun i j hi hj => by
    rw [Rounding.lowBits_congr 95232 (er i j hi hj), flat_at _ _ hj]
  have a3 : rest = tail ⟨ct, full, !(failZ 0 Z).or, !(failR R).or, decide (hintOk T R), Z, hint T R⟩ := by
    refine congr (congrArg List.cons (flatMap_congr' fun i hi => by
      rw [Fips.bitPack_eq]; exact bitPack_congr fun j hj => ez i j (List.mem_range.1 hi) hj))
      (congrArg (· :: []) ?_)
    unfold places tab
    refine List.map_congr_left fun m hm => ?_
    have := List.mem_range.1 hm
    rw [eh _ _ (by omega) (by omega)]
  have a4 : ((∃ i < 4, ∃ j < 256, 95232 ≤ Rounding.norm ((Fips.scale c t₀)[i]!)[j]!) ∨ 80 < weight h) ↔ ¬ hintOk T R := by
    have b : (∃ i < 4, ∃ j < 256, 95232 ≤ Rounding.norm ((Fips.scale c t₀)[i]!)[j]!) ↔ ∃ n, n < 256 * 4 ∧ 95232 ≤ (cent T n).natAbs := by
      rw [ex_rows 4]
      exact exists_congr fun i => and_congr_right fun hi => exists_congr fun j => and_congr_right fun hj => by
        rw [h0 i j hi hj, cent, flat_at _ _ hj, Rounding.norm_eq]; rfl
    have e : weight h = weight (hint T R) := by rw [weight_to, weight_to]; exact weightTo_congr 4 eh
    rw [b, e, hintOk]
    exact ⟨fun x y => x.elim (fun ⟨n, hn, x⟩ => by have := y.1 n hn; omega) fun x => by have := y.2; omega, fun x =>
      Classical.byContradiction fun y => x ⟨fun n hn => Nat.lt_of_not_le fun k => y (.inl ⟨n, hn, k⟩), Nat.le_of_not_lt fun k => y (.inr k)⟩⟩
  rw [a1, a2, a3, raw]
  generalize failZ 0 Z = x, failR R = y, tail _ = t
  simp only [List.mem_append, one_mem, Bool.and_eq_true, Bool.not_eq_true', a4, ite_not, decide_eq_true_eq]
  by_cases a : x.or = true <;> by_cases b : y.or = true <;> simp [a, b]
end

noncomputable def rawO (A : Mat) (s t₀ : Nat → Int) (μ ρ : Bytes) (κ : Nat) : List Bytes :=
  let p := passO O A s t₀ μ ρ κ
  let w := matVec A (polysQ (maskO O ρ κ))
  raw p (high w) (failZ 0 p.z) (failR fun i => w i - toq (PPf.sib O p.ct) * polysQ s (4 + i))
attribute [local irreducible] stream ballO maskO high cent failZ failR hint hintOk toq polysQ matVec PPf.sib raw in
theorem views_rawO (A s t₀ μ ρ κ) : Views O (passO O A s t₀ μ ρ κ) (rawO O A s t₀ μ ρ κ) :=
  ⟨_, _, _, rfl, rfl, rfl, rfl, passO_weight O⟩
attribute [local irreducible] maskO rowY polysQ matVec toq cent failZ failR hint hintOk PPf.sib high
  Fips.poly stream MlDsa.hash Fips.sampleInBall rowsA ballO raw places Fips.expandMask in
theorem attempt_gives (ρA : Bytes) (f₁ f₂ f₀ : Nat → Nat → Int) (s t : Nat → Int) (h₁ : ∀ i, ofInts (f₁ i) = polysQ s i)
    (h₂ : ∀ i, ofInts (f₂ i) = polysQ s (4 + i)) (h₀ : ∀ i, ofInts (f₀ i) = polysQ t i) (μ ρ : Bytes) (κ : Nat) :
    Gives O (attempt (rowsA O ρA) ((List.range 4).map fun i => Fips.ntt (Fips.poly (f₁ i)))
      ((List.range 4).map fun i => Fips.ntt (Fips.poly (f₂ i))) ((List.range 4).map fun i => Fips.ntt (Fips.poly (f₀ i))) μ ρ κ)
      (rawO O (matA O ρA) s t μ ρ κ) := by
  have hw : ∀ i j, i < 4 → j < 256 → ((Fips.times (rowsA O ρA) ((List.range 4).map fun r => Fips.poly (rowY O ρ κ r)))[i]!)[j]! =
      coef (matVec (matA O ρA) (polysQ (maskO O ρ κ)) i) j := fun i j hi hj => by
    rw [times_coef _ _ hi hj, matA_eq, matVec_congr _ fun l hl => rowY_eq O ρ κ hl]
  have e : (w1Encode fun i j => highBits 95232 ((Fips.times (rowsA O ρA) ((List.range 4).map fun r => Fips.poly (rowY O ρ κ r)))[i]!)[j]!) =
      high (matVec (matA O ρA) (polysQ (maskO O ρ κ))) := by
    unfold high; exact w1Encode_congr fun i j hi hj => congrArg (highBits 95232) (hw i j hi hj)
  unfold attempt
  simp only [Fips.bitPack_eq, Fips.centred_eq]
  refine gives_bind O (gives_expandMask O ρ κ) ?_
  rw [e]
  refine gives_bind O (hash_gives O ..) (gives_bind O (gives_ball O _) ?_)
  unfold rawO passO
  exact (after _ _ _ (fun i j hi hj => by rw [range_get _ hi, poly_get _ hj, ← rowY_eq O ρ κ hi, Sig.Polys.coef_ofInts _ hj]) hw
    (fun i j hi hj => by rw [scale_coef _ _ hi hj, h₁, sib_eq]) (fun i j hi hj => by rw [scale_coef _ _ hi hj, h₂, sib_eq])
    (fun i j hi hj => by rw [scale_coef _ _ hi hj, h₀, sib_eq])).symm

theorem reveals_eq (u : List Bytes) (σ : Bytes) : reveals ((u.map .reveal ++ [.reply σ []] : Signer.Events).map outside) = u := by
  induction u with
  | nil => rfl
  | cons x u ih => exact congrArg (x :: ·) ih
theorem answer_eq (u : List Bytes) (σ : Bytes) : answer ((u.map .reveal ++ [.reply σ []] : Signer.Events).map outside) = σ := by
  induction u with
  | nil => rfl
  | cons x u ih => exact ih

/-- One call: the reply r, the views v, the events, and those of the specification after its first reveals. -/
def Call (quick : Bool) (F : Orc (Option Bytes)) (V : Orc (List (List Bytes))) (L S : Orc Signer.Events) (first : List Bytes) : Prop :=
  ∃ r v u, Gives O F r ∧ Gives O V v ∧ Gives O L (v.flatten.map .reveal ++ [.reply (r.getD []) []]) ∧ parts v.flatten = v ∧
    Gives O (narrowAll quick (r.getD []) v) u ∧ Gives O S ((first ++ u).map .reveal ++ [.reply (r.getD []) []])
theorem call_none (quick : Bool) : Call O quick (pure none) (pure []) (pure [.reply [] []]) (pure [.reply [] []]) [] :=
  ⟨none, [], [], rfl, rfl, rfl, by simp [parts], rfl, rfl⟩
attribute [local irreducible] upTo upToO Leaky.pass passO Leaky.R.loudO Fips.signMu stream hash Fips.expandA rowsA Fips.matrix unpacked
  made rawO Fips.pass attempt attempts bitUnpack Spec.signMu in
theorem call_mu (quick : Bool) (sk μ rnd : Bytes) : Call O quick (Fips.signMu sk μ rnd) (signMu sk μ rnd) (Leaky.signMu sk μ rnd)
    (Spec.signMu quick sk μ rnd) [sk.take 32] := by
  obtain ⟨r, h1, h2, h3⟩ := gives_signMuF O sk μ rnd
  have hs := gives_signMu O quick sk μ rnd
  unfold signMuO at hs
  unfold signMu Leaky.signMu
  rw [Fips.secrets_eq]
  by_cases c : Short (rowsA O (sk.take 32))
  · rw [if_pos c] at hs
    obtain rfl := h2 c
    exact ⟨none, [], [], h1, gives_bind O (gives_expandA O _) ((if_pos c).symm ▸ rfl),
      gives_bind O (gives_expandA O _) (by rw [if_pos c]; rfl), by simp [parts], rfl, hs⟩
  rw [if_neg c] at hs
  have x := (h3 c).1
  unfold passesO at x hs
  have e₂ := fun i => (congrArg (fun o => ofInts (bitUnpack 3 2 ((sk.drop o).take (32 * 3))))
    (show 512 + 32 * 3 * i = 128 + 32 * 3 * (4 + i) by omega)).trans (polysQ_unpacked 3 2 sk 128 (4 + i))
  generalize hρ : stream O .shake256 ((sk.drop 32).take 32 ++ rnd ++ μ) 64 = ρ at x hs
  have v := views_rawO O (matA O (sk.take 32)) (unpacked 3 2 sk 128) (unpacked 13 4096 sk 896) μ ρ
  have m := upTo_made (passO O (matA O (sk.take 32)) (unpacked 3 2 sk 128) (unpacked 13 4096 sk 896) μ ρ) id 1024 0
  obtain ⟨u, a, b⟩ := narrowAll_gives O v quick 1024 0
  dsimp only [id] at m
  erw [m] at x hs
  rw [← x] at a
  refine ⟨r, _, u, h1, gives_bind O (gives_expandA O _) ((if_neg c).symm ▸ gives_bind O (hash_gives O ..) (hρ ▸ attempts_gives O
    (gives_fpass O _ _ _ _ _ _ (polysQ_unpacked 3 2 sk 128) e₂ (polysQ_unpacked 13 4096 sk 896) μ _)
    (attempt_gives O _ _ _ _ _ _ (polysQ_unpacked 3 2 sk 128) e₂ (polysQ_unpacked 13 4096 sk 896) μ _) 1024 0)),
    gives_bind O (gives_expandA O _) ?_, parts_flatten O v _, a, ?_⟩
  · rw [if_neg c, ← matA_eq]
    refine gives_bind O (hash_gives O ..) (hρ ▸ gives_bind O (gives_upTo O (Leaky.R.gives_loud O _ _ _ _ _) _ _) ?_)
    rw [hρ, upTo_made _ Prod.fst, Leaky.R.loud_fst, x]
    generalize made _ 1024 0 = l
    unfold Leaky.events
    rw [List.getLast?_map, List.getLast?_map, List.flatMap_map, List.map_flatten, List.map_map, ← List.flatMap_def]
    refine congr (congrArg HAppend.hAppend (flatMap_congr' fun k _ => ?_)) ?_
    · unfold Leaky.R.loudO rawO; exact (shows_eq ..).symm
    · cases l.getLast?
      · rfl
      · unfold Leaky.R.loudO; rfl
  · rw [events, ← x, ← b] at hs
    exact hs
attribute [local irreducible] signMu Leaky.signMu Spec.signMu Fips.signMu hash stream in
theorem call (quick ext : Bool) (M sk rnd : Bytes) :
    Call O quick (if ext = true then if M.length = 64 then Fips.signMu sk M rnd else pure none else Fips.sign sk M rnd) (sign ext M sk rnd)
      (Leaky.sign ext sk M rnd) (Spec.sign quick ext sk M rnd) (if refused ext M then [] else [sk.take 32]) := by
  unfold sign Leaky.sign Spec.sign Fips.sign refused
  cases ext
  · obtain ⟨r, v, u, a, b, c, d, e, f⟩ := call_mu O quick sk (stream O .shake256 ((sk.drop 64).take 64 ++ M) 64) rnd
    exact ⟨r, v, u, gives_bind O (hash_gives O ..) a, gives_bind O (hash_gives O ..) b, gives_bind O (hash_gives O ..) c, d, e,
      gives_bind O (hash_gives O ..) f⟩
  · by_cases c : M.length = 64
    · simpa [c] using call_mu O quick sk M rnd
    · simpa [c] using call_none O quick

attribute [local irreducible] Spec.keygen keygenO Fips.keyGen in
theorem shown : (∀ ξ, ∃ r l, Gives O (Fips.keyGen ξ) r ∧ Gives O (Spec.exec .keygen [[], [], [], ξ]) l ∧ reply l = r.getD ([], []) ∧
      Gives O (Leaky.exec .keygen [[], [], [], ξ]) (.reveal (low (r.getD ([], [])).2) :: l)) ∧
    ∀ quick ext M sk rnd, ∃ r v,
      Gives O (if ext = true then if M.length = 64 then Fips.signMu sk M rnd else pure none else Fips.sign sk M rnd) r ∧
      Gives O (sign ext M sk rnd) v ∧
      Gives O (Leaky.exec (.sign quick ext) [[], M, sk, rnd]) (v.flatten.map .reveal ++ [.reply (r.getD []) []]) := by
  refine ⟨fun ξ => ?_, fun quick ext M sk rnd => ?_⟩
  · obtain ⟨r, a, l, e⟩ := fips_keygen O ξ
    have g := gives_keygen O ξ
    generalize keygenO O ξ = k at e g
    have p : reply k = r.getD ([], []) := by
      rw [e]; clear e
      induction l with
      | nil => rfl
      | cons x l ih => exact ih
    refine ⟨r, k, a, g, p, ?_⟩
    rw [← p]
    exact g.map fun l => (.reveal ((reply l).2.drop 896) :: l : Signer.Events)
  · obtain ⟨r, v, _, a, b, c, -⟩ := call O quick ext M sk rnd
    exact ⟨r, v, a, b, c⟩
theorem read {quick ext M sk rnd l} (h : Gives O (Leaky.exec (.sign quick ext) [[], M, sk, rnd]) l) :
    ∃ r, Gives O (if ext = true then if M.length = 64 then Fips.signMu sk M rnd else pure none else Fips.sign sk M rnd) r ∧
      Gives O (sign ext M sk rnd) (parts (reveals (l.map outside))) ∧ answer (l.map outside) = r.getD [] := by
  obtain ⟨r, v, _, a, b, c, d, -⟩ := call O quick ext M sk rnd
  obtain rfl := Gives.unique h c
  exact ⟨r, a, by rwa [reveals_eq, d], answer_eq ..⟩
theorem covers {quick ext M sk rnd l} (h : Gives O (Leaky.exec (.sign quick ext) [[], M, sk, rnd]) l) :
    ∃ u, Gives O (Spec.exec (.sign quick ext) [[], M, sk, rnd]) u ∧ Gives O (cover quick ext M (sk.take 32) (l.map outside)) u := by
  obtain ⟨r, v, u, -, -, c, d, e, f⟩ := call O quick ext M sk rnd
  obtain rfl := Gives.unique h c
  refine ⟨_, f, ?_⟩
  unfold cover
  rw [reveals_eq, answer_eq, d]
  exact gives_bind O e (gives_pure O _)
end MlDsa.View
