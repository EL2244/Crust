import Cost.Proof.Range.Tools
import Cost.Proof.Nilas.Answer
import Cost.Proof.Nilas.Reserved
/-! # Hashes, the ledger, sums of pads and the string of a vouch -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open ShortLived (charge worst)
open Cost.Nilas (ex_then ex_if code_pair sized_of_code drawn fair_ball)
open Short (ev_both ev_fst ev_sf ev_ff ev_at Few)
variable {G : Setting} {F : Form} {W : ℕ} {y : Fees} {E : Library} {v w : Val} {c c' : Code} {b k m m' : ℕ}

/-! ## Calls of the hash -/
def hashN (G : Setting) (x : Bytes) : Step G Out := call (R := Need.Ans) (.hash x)
theorem ex_hashN {x : Bytes} (h : Ev lib v x (sized b) c m) (hk : b + 2 ≤ k) :
    Ex lib 0 (stepPort G W y) v (hashN G x) out256 (.comp .ask (.pair (.num 0) c)) (m + b + toll y.γ k + 6) := by
  obtain ⟨w, j, h1, ⟨rfl, h2⟩, h3⟩ := h.out
  have t := toll_mono y.γ (show (code (0, x)).size ≤ k by change 1 + (code x).size + 1 ≤ k; omega)
  have one : Ex lib 0 (stepPort G W y) (pair (num 0) (code x)) (hashN G x) out256 .ask (b + 2 + toll y.γ k) :=
    ⟨Sim.ask (J := stepPort G W y) (x := Need.hash x) ⟨rfl, trivial⟩ fun (r : Out) w hr => .ret ⟨⟨hr.1, by rw [hr.1]; exact (out_size r).le⟩, by
      change 1 + (code x).size + 1 + (0 + toll y.γ (code (0, x)).size) ≤ _; omega⟩⟩
  exact (one.after (k := 1 + j + 1) (by simp only [run, h1]; rfl)).mono (fun _ _ => id) (by omega)
theorem digest_code : Made 4600 fun c => ∀ G W y (B K : ℕ) pk (x : Bytes) u w, pkey pk u → sized B x w → B + 2 ^ 14 ≤ K →
    Ex lib 0 (stepPort G W y) (pair u w) (digest (hashN G) pk x) (fun mu z => sized 514 mu z ∧ mu.length = 64) c (5100000 + 2 * toll y.γ K + 8 * B) := by
  apply Exists.intro
  refine ⟨fun G W y B K pk x u w p p' hK => ?_, ?_⟩
  · have : Has _ pk u := ⟨p⟩; have : Has _ x w := ⟨p'⟩
    refine (ex_then (ex_hashN (k := K) (inferInstance : Ev lib _ pk.encode _ _ _) (by omega)) fun o =>
      Ex.mapBy (f := take 64) (ex_hashN (k := K) (inferInstance : Ev lib _ (take 64 o.a ++ x) _ _ _) (by omega)) fun o' =>
        (inferInstance : Ev lib _ (take 64 o'.a) (sized _) _ _).as fun _ t => ⟨t, by simp [take]⟩).mono (fun _ _ => id) ?_
    have := wd_le B
    generalize wd B = x at *; generalize toll y.γ K = y
    norm_num [wd_eq, size_log]; linarith
  · exact Sized.out.trans (by decide +kernel)
theorem challenge_code : Made 5100 fun c => ∀ G W y mu w1 u w, sized 514 mu u → w1vec w1 w →
    Ex lib 0 (stepPort G W y) (pair u w) (challengeOf (hashN G) mu w1) drawn c (5600000 + 2 * toll y.γ (2 ^ 13)) := by
  apply Exists.intro
  refine ⟨fun G W y mu w1 u w p p' => ?_, ?_⟩
  · have : Has _ mu u := ⟨p⟩; have : Has _ w1 w := ⟨p'⟩
    refine (ex_then (ex_hashN (k := 2 ^ 13) (inferInstance : Ev lib _ (mu ++ w1Encode w1) _ _ _) (by decide)) fun o =>
      Ex.mapBy (f := fun o' => (take 48 o.a, sampleInBall o')) (ex_hashN (k := 2 ^ 13) (inferInstance : Ev lib _ (take 48 o.a) _ _ _) (by decide))
        fun o' => fair_ball inferInstance (ShortLived.chargeBounds o'.a · |>.2)).mono (fun _ _ => id) ?_
    generalize toll y.γ (2 ^ 13) = y
    norm_num [wd_eq, size_log]; linarith
  · exact Sized.out.trans (by decide +kernel)

/-! ## The ledger -/
def loadBy (n : ℕ) (ch : ℕ → Option (Fin 128 → ℕ)) (i : ℕ) (j : Fin 128) : ℕ :=
  ∑ u : Fin n, (ch u.val).elim (if u.val < i then lit worst else 0) fun d => d j
theorem load_eq {G : Setting} (p : Process G) (i : ℕ) (j) : p.load i j = loadBy G.L (fun u => (p.known u).map charge) i j := by
  rw [Process.load, loadBy, ← Fin.sum_univ_eq_sum_range (fun u => (p.known u).elim (if u < i then worst else 0) (charge · j))]
  exact Finset.sum_congr rfl fun u _ => by cases p.known u <;> rfl
/-- On (the table of charged challenges, an index). -/
theorem fits_made (n B : ℕ) [Few n] (hB : B ≤ 2 ^ 20) : Made 300 fun c => ∀ E (kn : ℕ → Option (Fin 256 → ℤ)) (i : ℕ) u w,
    table (maybe charged) kn u → sized 14 i w → Ev E (pair u w) (∀ j, loadBy n (fun u => (kn u).map charge) i j ≤ B * 2 ^ 32) (sized 2) c 500000000 := by
  have s : (B * 2 ^ 32).size + 1 ≤ 54 := Nat.succ_le_succ (Nat.size_le.2 (by omega))
  have ww : wd worst = 45 := by decide +kernel
  have : Sized (.num (B * 2 ^ 32)) 54 := ⟨s⟩
  apply Exists.intro
  refine ⟨fun E kn i u w p p' => ?_, ?_⟩
  · have q : both (table (maybe fun d z => table (sized 45) d z.snd)) (sized 14) ((fun u => (kn u).map charge), i) (pair u w) := ⟨fun x => by
      have := p x
      change maybe _ ((kn x).map charge) (u.get _)
      cases e : kn x <;> rw [e] at this
      exacts [this, ⟨this.1, fun j => ww ▸ Sub.out _ _ (this.2.2 j)⟩], p'⟩
    have : ∀ v, Ev E v (B * 2 ^ 32) (sized 54) (.num (B * 2 ^ 32)) 54 := fun v => ⟨_, _, rfl, ⟨rfl, s⟩, s⟩
    have : ∀ v (d : Fin 128 → ℕ) c m [h : Ev E v d (fun d z => table (sized 45) d z.snd) c m] (j : Fin 128) c' m' [h' : Ev E v j (sized (wd 128)) c' m'],
      Ev E v (d j) (sized 45) (ap .get (.comp .snd c) c') (m + 1 + 1 + m' + 1 + 2 * wd 128 + 1) := fun v d c m h j c' m' h' =>
        ev_at (h.comp fun z t => ⟨_, 1, rfl, t, le_rfl⟩) h'
    exact Ev.le ((ev_id q).once (f := fun z => ∀ j, loadBy n z.1 z.2 j ≤ B * 2 ^ 32) fun z => by unfold loadBy; infer_instance) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

/-! ## Vouches -/
theorem no_vouch (pre m : Bytes) : (∀ (pk : PK) terms, m ≠ pre ++ pk.encode ++ terms) ↔ ¬ (m.take pre.length = pre ∧ pre.length + 1952 ≤ m.length) := by
  have l (pk : PK) : pk.encode.length = 1952 := by simp [PK.encode_form, length_pack]
  refine ⟨fun h ⟨e, n⟩ => ?_, fun h pk terms e => h ⟨by rw [e, List.append_assoc, List.take_left], by simp [e, l]⟩⟩
  obtain ⟨t1, ht⟩ := Nilas.pack_onto ((m.drop (pre.length + 32)).take 1920) (by simp; omega)
  have s : ((m.drop pre.length).take 32).length = 32 := by simp; omega
  refine h ⟨fun i => ((m.drop pre.length).take 32)[i.val], 0, t1⟩ (m.drop (pre.length + 1952)) ?_
  have o : List.ofFn (fun i : Fin 32 => ((m.drop pre.length).take 32)[i.val]) = (m.drop pre.length).take 32 :=
    List.ext_getElem (by simp only [List.length_ofFn, s]) fun i _ _ => List.getElem_ofFn ..
  simp only [PK.encode_form, o, ht]
  conv_lhs => rw [← List.take_append_drop pre.length m, e, ← List.take_append_drop 32 (m.drop pre.length), List.drop_drop,
    ← List.take_append_drop 1920 (m.drop (pre.length + 32)), List.drop_drop]
  simp only [List.append_assoc]
theorem free_made (pre : Bytes) (h : pre.length ≤ 90) : Made 1500 fun c => ∀ E B (m : Bytes) w, sized B m w →
    Ev E w (∀ (pk : PK) terms, m ≠ pre ++ pk.encode ++ terms) (sized 2) c (2 ^ 13 + 2 ^ 5 * B) := by
  have s : pre.length.size ≤ 7 := Nat.size_le.2 (by omega)
  have : Sized (.num pre.length) 8 := ⟨Nat.succ_le_succ s⟩
  have : Sized (word pre) 722 := ⟨Sized.out.trans (by omega)⟩
  apply Exists.intro
  refine ⟨fun E B m w p => ?_, ?_⟩
  · have a : Ev E w m (sized B) .id 1 := ev_id p
    have d : Ev E w pre.length (sized 8) (.num pre.length) 8 := ⟨_, _, rfl, ⟨rfl, Nat.succ_le_succ s⟩, Nat.succ_le_succ s⟩
    have f : Ev E w pre (sized (8 * 90 + 2)) _ _ := ev_word _ h
    have t : Ev E w (¬ (m.take pre.length = pre ∧ pre.length + 1952 ≤ m.length)) (sized 2) _ _ := inferInstance
    refine Ev.le (t.test (no_vouch ..).symm) ?_
    have : wd B ≤ B / 8 + 20 := by
      rw [wd_eq]; have : B.size ≤ B / 8 + 8 := Nat.size_le.2 (by have := Nat.lt_two_pow_self (n := B / 8); rw [pow_add]; omega); omega
    generalize wd B = z at *
    norm_num [wd_eq, size_log]; omega
  · exact Sized.out.trans (by decide +kernel)
/-- The key of a vector, from the world and the vector. -/
theorem keyOf_made : Made 900 fun c => ∀ E (a : Rho × Mat) (t : Vec 6 Fq) u w, world a u → vec 6 t w → Ev E (pair u w) (PK.of a t) pkey c 8700000 :=
  ⟨_, fun E a t u w p p' => by
    have r : Ev E (pair u w) a.1 bytes32 (.comp .fst (.comp .fst .fst)) 5 := ⟨_, _, rfl, ⟨by rw [show (pair u w).fst.fst.fst = u.fst.fst from rfl, p.1]; rfl,
      by rw [show (pair u w).fst.fst.fst = u.fst.fst from rfl, p.1]; exact Small.out (α := Fin 32 → Fin 256) _⟩, le_rfl⟩
    have A : Ev E (pair u w) a.2 mat (.comp .snd .fst) 3 := ⟨_, _, rfl, p.2, le_rfl⟩
    have : Has _ t w := ⟨p'⟩
    have h : Ev E (pair u w) (high t) t1vec _ _ := inferInstance
    exact ((ev_both r (ev_both A h)).as (e' := PK.of a t) (r' := pkey) fun _ => id).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem string_made (pre : Bytes) (h : pre.length ≤ 90) : Made 5500 fun c => ∀ E B (pk : PK) (terms : Bytes) u w, pkey pk u → sized B terms w →
    Ev E (pair u w) (pre ++ pk.encode ++ terms) (sized (B + 2 ^ 14)) c (5300000 + 2 * B) := by
  have : Sized (word pre) 722 := ⟨Sized.out.trans (by omega)⟩
  apply Exists.intro
  refine ⟨fun E B pk terms u w p p' => ?_, ?_⟩
  · have : Has _ pk u := ⟨p⟩; have : Has _ terms w := ⟨p'⟩
    have f : Ev E (pair u w) pre (sized (8 * 90 + 2)) _ _ := ev_word _ h
    refine Ev.mono (inferInstance : Ev E (pair u w) (pre ++ pk.encode ++ terms) (sized _) _ _) (fun _ => sized_le (by norm_num; omega)) ?_
    norm_num [wd_eq, size_log]; omega
  · exact Sized.out.trans (by decide +kernel)

/-! ## Sums of pads -/
abbrev covered (b : ℕ) : Rep (Vec 6 Fq × Pad b) := both (vec 6) (Nilas.pad b)
theorem cover_made (hb : b ≤ 16) : Made 900 fun c => ∀ E (y : Dig × Vec 6 Fq × Pad b) s t, covered b s t →
    Ev E (pair (code (some y)) t) (s + y.2) (covered b) c 3150000 := by
  have hq : wd q ≤ 25 := by decide +kernel
  apply Exists.intro
  refine ⟨fun E y s t u => ?_, ?_⟩
  · have a := evAfter (v := pair (code (some y)) t) (c' := .comp .fst (.comp .snd (.comp .snd .fst))) (k := 7) (loadSix.spec E y.2.1) rfl
    have a' := Nilas.pad_of (⟨_, 7, rfl, rfl, le_rfl⟩ : Ev E (pair (code (some y)) t) y.2.2 asCode (.comp .snd (.comp .snd (.comp .snd .fst))) 7)
    exact ((ev_both ((⟨_, 3, rfl, u.1, le_rfl⟩ : Ev E (pair (code (some y)) t) s.1 (vec 6) (.comp .fst .snd) 3).via a ((addMod q hq).spec E _ _))
      ((⟨_, 3, rfl, u.2, le_rfl⟩ : Ev E (pair (code (some y)) t) s.2 (Nilas.pad b) (.comp .snd .snd) 3).via a'
        ((addMod _ (Nilas.wd_pad' hb)).spec E _ _))).as (e' := s + y.2) (r' := covered b) fun _ => id).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem covers_made {D : ℕ} (hD : D ≤ 64) (hb : b ≤ 16) : Made 1000 fun c => ∀ E (o : Fin D → Option (Dig × Vec 6 Fq × Pad b)) w, table asCode o w →
    (∀ i, o i ≠ none) → Ev E w (∑ i, (o i).elim 0 (·.2)) (covered b) c 210000000 := by
  have s : D.size ≤ 7 := Nat.size_le.2 (by omega)
  have : Sized (.num D) 8 := ⟨Nat.succ_le_succ s⟩
  apply Exists.intro
  refine ⟨fun E o w p all => ?_, ?_⟩
  · let f (i : ℕ) : Vec 6 Fq × Pad b := if h : i < D then (o ⟨i, h⟩).elim 0 (·.2) else 0
    exact (Ev.upToBy (N := 64) (fun i t => covered b (∑ j ∈ range i, f j) t)
      (⟨_, _, rfl, ⟨rfl, hD⟩, Nat.succ_le_succ s⟩ : Ev E w D (upto 64) (.num D) 8)
      (ev_both (Nilas.zeroMod q) (Nilas.zeroMod (2 ^ b))) (fun t u => by rw [range_zero, sum_empty]; exact u) (fun i hi t u =>
        ((ev_at (ev_ff p) (ev_sf (r := sized 8) (x := (⟨i, hi⟩ : Fin D)) ⟨rfl, Nat.succ_le_succ (Nat.size_le.2 (by change i < _; omega))⟩)).via (ev_snd u)
          fun z t' h h' => (Option.ne_none_iff_exists'.1 (all ⟨i, hi⟩)).elim fun y e => by
            rw [show z = _ from h, e]; exact (cover_made hb).spec E y _ t' h').as (e := _ + (o ⟨i, hi⟩).elim 0 (·.2)) fun z h => by
            rw [sum_range_succ, show f i = (o ⟨i, hi⟩).elim 0 (·.2) from dif_pos hi]; exact h) fun t u => by
        rwa [← Fin.sum_univ_eq_sum_range f D, Finset.sum_congr rfl fun (i : Fin D) _ => show f i = (o i).elim 0 (·.2) from dif_pos i.isLt] at u).le
      (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end Cost.Range
