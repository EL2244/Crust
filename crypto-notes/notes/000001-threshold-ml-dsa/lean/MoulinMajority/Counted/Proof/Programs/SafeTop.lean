import Cost.Proof.StepPick
import MoulinMajority.Counted.Proof.Programs.BackThin
import MoulinMajority.Counted.Proof.Programs.FillDraw
import MoulinMajority.Counted.Proof.Programs.SafeCalls
import MoulinMajority.Counted.Proof.Programs.SafePrices
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Counted.Programs.Safe
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open scoped ENNReal
variable {G : Setup} (k : Kit G)

theorem noDraws {E v} : Ev E v (0 : Drawn) drawn (.num 0) 1 :=
  ⟨num 0, 1, rfl, ⟨fun i => by rw [get_zero]; exact ⟨rfl, by decide⟩, by decide⟩, le_rfl⟩
theorem late_made : Made 4000 (Does k (fun x : ℕ × List Bytes × Bool => .onlinePad x.1 x.2.1 x.2.2) true load) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j ⟨n, y, h⟩ v s t hj hv hs => ?_, ?_⟩
  · have : Has (safeAt j) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    obtain ⟨a, b, rfl, ha, hb⟩ := hv
    dsimp only [tuple, List.foldr]
    have : Has (cnt) n a := ⟨ha⟩
    have : Has (sized (2 ^ 12)) y b := ⟨hb⟩
    have : Has (sized 2) h (code h) := ⟨rfl, Small.out h⟩
    apply exLe
    · apply exMap (g := fun u => (draws u h, s)) (exPrf Ev.want Ev.want (encShort (evLe (evApp (a := 2 ^ 12) Ev.want
        (evCons Ev.wantCode evNil)))) short_le)
      exact fun u => evBoth (ev_drawn Ev.want Ev.wantCode) (same s)
    · norm_num [wd_eq, size_lit, load]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem draws_made : Made 6000 (Does k (fun x : ℕ × StreamId => .draws x.1 x.2) true load) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j ⟨n, x⟩ v s t hj hv hs => ?_, ?_⟩
  · have : Has (safeAt j) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    obtain ⟨a, rfl, ha⟩ := hv
    dsimp only [tuple, List.foldr]
    have : Has (cnt) n a := ⟨ha⟩
    have : Has (sized 52) x (code x) := ⟨rfl, Small.out x⟩
    apply exLe
    · apply Ex.elim (f := fun _ => Cost.both drawn (safeAt (j + 1))) (e := ⟨rfl⟩) (r₁ := Cost.both drawn (safeAt (j + 1)))
        (r := Cost.both named (many (sized 98) 4)) (h := Ev.want) (h' := exPure (evBoth noDraws (same s)))
        (h'' := fun y => exMap (g := fun u => (draws u x.2.1, s)) (exG Ev.want (encShort (evLe (evCons (a := 520) Ev.want
          (Ev.coded (b := 98) (k := 4) Ev.want)))) short_le) fun u => evBoth (ev_drawn Ev.want Ev.wantCode) (same s))
    · norm_num [wd_eq, size_lit, load]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem dith_made : Made (2 ^ 17) (Does k (fun x : ℕ × List Bytes × Row => .dither x.1 x.2.1 x.2.2) true loads) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j ⟨n, y, r⟩ v s t hj hv hs => ?_, ?_⟩
  · have : Has (safeAt j) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := hv
    dsimp only [tuple, List.foldr]
    have : Has (cnt) n a := ⟨ha⟩
    have : Has (sized (2 ^ 12)) y b := ⟨hb⟩
    have : Has thin r c := ⟨hc⟩
    apply exLe
    · apply exMap (Ex.each (N := 8) (s := fun _ => stream) (e := ⟨rfl⟩) (h := fun i => exG Ev.want (encShort (evLe (evApp
        (evCons (a := 520) (b := 2 ^ 12) Ev.want Ev.want) (evCons Ev.wantCode evNil)))) short_le))
      exact fun u => evBoth Ev.want (same s)
    · norm_num [wd_eq, size_lit, loads]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem wide_made : Made (2 ^ 17) (Does k (fun _ : Unit => .wideMask) true loads) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j y v s t hj hv hs => ?_, ?_⟩
  · have : Has (safeAt j) s t := ⟨hs⟩
    have := L.large
    dsimp only [secReply]
    apply exLe
    · apply exAs (fresh 64 >>= fun key => (wideOf ·, s) <$> each 4 fun j => Safe.gAt "draw" [key, text "wide", le 2 j]); · rfl
      apply exBind ((exFresh 64).mono (fun _ _ p => p.1) le_rfl)
      intro key
      apply exMap (Ex.each (N := 4) (s := fun _ => stream) (e := ⟨rfl⟩) (h := fun i => exG Ev.want (encShort (evLe
        (evCons Ev.wantCode (evCons Ev.wantCode (evCons Ev.wantCode evNil))))) short_le))
      exact fun u => evBoth Ev.want (same s)
    · norm_num [wd_eq, size_lit, loads]; omega
  · exact Sized.out.trans (by decide +kernel)
attribute [local irreducible] Stream.refused
theorem answer_spot (s : Safe G) (n : ℕ) (x : StreamId) : s.answer k false (.refused n (.inl x)) = x.input.elim (pure (([] : Bytes), s)) fun y =>
    (fun u : Stream => (u.refused (modulus x.2.1), s)) <$> Safe.gAt y.1 (s.names.getD n [] :: y.2) := by rw [Safe.answer]
theorem refusedSpot_made : Made 8000 (Does k (fun x : ℕ × StreamId => .refused x.1 (.inl x.2)) true load) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j ⟨n, x⟩ v s t hj hv hs => ?_, ?_⟩
  · have : Has (safeAt j) s t := ⟨hs⟩
    dsimp only [secReply]
    obtain ⟨a, _, rfl, ha, rfl, -⟩ := hv
    change Cost.Ex E δ _ (pair (pair _ (pair a (pair (pair (num 0) (code x)) (num 0)))) t) _ _ _ _
    have : Has (cnt) n a := ⟨ha⟩
    have : Has (sized 52) x (code x) := ⟨rfl, Small.out x⟩
    apply exLe
    · apply exAs _ (answer_spot k s n x)
      apply Ex.caseOption (r := Cost.both named (many (sized 98) 4)) (fun o : Option (String × List Bytes) => o.elim (pure (([] : Bytes), s)) fun y =>
        (fun u : Stream => (u.refused (modulus x.2.1), s)) <$> Safe.gAt y.1 (s.names.getD n [] :: y.2)) Ev.want
      · exact exPure (evBoth ⟨_, 2, (rfl : run E (.num 1) _ = _), sized_pack.2 ⟨rfl, by decide⟩, le_rfl⟩ (same s))
      · exact fun y => exMap (exG Ev.want (encShort (evLe (evCons (a := 520) Ev.want
          (Ev.coded (b := 98) (k := 4) Ev.want)))) short_le) fun u => evBoth (ev_refused Ev.want Ev.wantCode) (same s)
    · simp only [load]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem refusedPad_made : Made 6000 (Does k (fun x : ℕ × List Bytes × Bool => .refused x.1 (.inr x.2)) true load) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j ⟨n, y, h⟩ v s t hj hv hs => ?_, ?_⟩
  · have : Has (safeAt j) s t := ⟨hs⟩
    dsimp only [secReply]
    obtain ⟨a, _, rfl, ha, rfl, hb⟩ := hv
    change Cost.Ex E δ _ (pair (pair _ (pair a (pair (pair (num 1) (pair (code y) (code h))) (num 0)))) t) _ _ _ _
    have : Has (cnt) n a := ⟨ha⟩
    have : Has (sized (2 ^ 12)) y (code y) := ⟨rfl, (le_pair (le_pair hb).2).1⟩
    have : Has (sized 2) h (code h) := ⟨rfl, Small.out h⟩
    apply exLe
    · apply exMap (g := fun u => (u.refused (modulus h), s)) (exPrf Ev.want Ev.want (encShort (evLe (evApp (a := 2 ^ 12) Ev.want
        (evCons Ev.wantCode evNil)))) short_le)
      exact fun u => evBoth (ev_refused Ev.want Ev.wantCode) (same s)
    · norm_num [wd_eq, size_lit, load]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem refused_made : Made 14100 (Does k (fun x : ℕ × (StreamId ⊕ List Bytes × Bool) => .refused x.1 x.2) true fun π φ => load π φ + 100) :=
  ⟨Cost.pick (.comp .fst (.comp .fst (.comp .snd (.comp .snd .fst)))) [(refusedSpot_made k).code, (refusedPad_made k).code] 0,
    fun E β π L δ φ j ⟨n, x⟩ v s t hj hv hs => by
    obtain ⟨a, b, e, -, e', -⟩ := id hv
    cases x with
    | inl x => exact exLe (Ex.pick (k := 0) (m := 9) (by rw [e, e']; rfl) rfl
        ((refusedSpot_made k).spec E β π δ φ j (n, x) v s t hj hv hs)) (by norm_num)
    | inr y => exact exLe (Ex.pick (k := 1) (m := 9) (by rw [e, e']; rfl) rfl
        ((refusedPad_made k).spec E β π δ φ j (n, y) v s t hj hv hs)) (by norm_num), Sized.out.trans (by decide +kernel)⟩
theorem enc_made : Made 2100 (Does k .enc false fun π φ => fee π φ + 100) :=
  ⟨Cost.pick (.comp .fst (.comp .snd .fst)) [(encHost_made k).code, (encKey_made k).code] 0, fun E β π L δ φ j a v s t hj hv hs => by
    have e : v.snd = code a := hv.2.1
    cases a with
    | inl h => exact exLe (Ex.pick (k := 0) (m := 5) (congrArg (fun w : Val => Prog.ret (w.fst, 5)) e) rfl
        ((encHost_made k).spec E β π δ φ j h v s t hj hv hs)) (by norm_num)
    | inr y => exact exLe (Ex.pick (k := 1) (m := 5) (congrArg (fun w : Val => Prog.ret (w.fst, 5)) e) rfl
        ((encKey_made k).spec E β π δ φ j y v s t hj hv hs)) (by norm_num), Sized.out.trans (by decide +kernel)⟩
def safeCodes : List Code := List.replicate 10 (.num 0) ++ [(hash_made k).code, (blank_made k).code, (blank_made k).code,
  (nonce_made k).code, (seed_made k).code, (enc_made k).code, (pair_made k).code, (outside_made k).code, (run_made k).code,
  (tag_made k).code, (check_made k).code, (brief_made k).code, (late_made k).code, (draws_made k).code, (dith_made k).code,
  (wide_made k).code, (show_made k).code, (refused_made k).code]
theorem Does.picked {A : Type} {f : A → SecretCall G} {z n c} (h : Does k f z n c) (i : ℕ) (e : (safeCodes k)[i]? = some c) (hi : i < 32)
    {E β π} [Lends E G k β π] {δ φ j a v} {s : Safe G} {t} (hj : j < 2 ^ 290) (hv : secCall β (f a) v) (ht : v.fst = num i)
    (hs : safeAt j s t) : Cost.Ex E δ (asking (ringPort φ) (funPort β φ.sec φ.ora)) (pair v t) ((s.answer k false (f a)).via (marks z))
      (Cost.both (secReply (f a)) (safeAt (j + 1))) (Cost.pick (.comp .fst .fst) (safeCodes k) 0) (n π φ + 1000) :=
  exLe (Ex.pick (m := 3) (congrArg (fun w => Prog.ret (w, 3)) ht) e ⟨Sim.marks (h E β π δ φ j a v s t hj hv hs).out⟩) (by
    have := Nat.size_le.2 (show i < 2 ^ 5 from hi)
    have := Nat.mul_le_mul (show i + 1 ≤ 32 from hi) (show 3 + 3 * i.size + 6 ≤ 24 by omega); omega)
theorem safe_cert : SafeCert k (2 ^ 20) 16 safePrices := by
  refine ⟨⟨.pair .id (.num 0), funCode true (.comp .snd .fst), Cost.pick (.comp .fst .fst) (safeCodes k) 0, .fst⟩,
    ?_, fun E β π L δ _ φ N u hN => ⟨_, certTo safeAt (fun y w h => ?_) ?_ ?_ fun _ _ _ _ => passed⟩⟩
  · simp only [Reduction.size, safeCodes, List.replicate, List.cons_append, List.nil_append]
    exact (add_le_add (add_le_add (add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel)
  · have z : shelf [] (num 0) := ⟨⟨rfl, by decide⟩, fun i => get_zero _⟩
    exact exLe (exPure ⟨_, _, rfl, ⟨h, ⟨z, z, z⟩, le_rfl, le_rfl, le_rfl⟩, le_rfl⟩) (by norm_num; omega)
  · rintro x v s t ho ⟨_, ⟨⟩, hv, -⟩
    cases x <;> try cases ho
    rename_i f
    have K : Cost.Ex E 0 (low G β φ true) (pair v t) _ _ _ _ :=
      exFun (f := f) (y := f) (c := .comp .snd .fst) (a := 2 ^ 14) ⟨_, _, rfl, hv.2, le_rfl⟩ rfl (by norm_num)
    have K' : Cost.Ex E 0 (asking (ringPort φ) (funPort β φ.sec φ.ora)) (pair v t) _ _ _ _ := ⟨Sim.marks K.out⟩
    exact ⟨_, rfl, exLe K'
      (by norm_num [secPort, port, secFee, Prices4.at, Price.at, safePrices]; omega)⟩
  · rintro j hj x v s t ho ⟨_, ⟨⟩, hv, -⟩ hs
    have hj := hj.trans hN
    have F : fee π φ + 1100 ≤ (safePrices.at π φ).ora := by norm_num [fee, Prices4.at, Price.at, safePrices]; omega
    have F' : fee π φ + 1000 ≤ (safePrices.at π φ).ora := by omega
    have H' : load π φ + 100 + 1000 ≤ (safePrices.at π φ).sec := by norm_num [load, Prices4.at, Price.at, safePrices]; omega
    have H : load π φ + 1000 ≤ (safePrices.at π φ).sec := by omega
    have S : loads π φ + 1000 ≤ (safePrices.at π φ).show := by norm_num [loads, Prices4.at, Price.at, safePrices]; omega
    cases x with
    | ask f => exact absurd rfl ho
    | hash y => exact exLe ((hash_made k).spec.picked k 10 rfl (by decide) hj hv hv.1 hs) F'
    | hedge y n => exact exLe ((blank_made k).spec.1.picked k 11 rfl (by decide) (a := (y, n)) hj hv hv.1 hs) F'
    | source => exact exLe ((blank_made k).spec.2.picked k 12 rfl (by decide) (a := ()) hj hv (hv ▸ rfl) hs) F'
    | nonce => exact exLe ((nonce_made k).spec.picked k 13 rfl (by decide) (a := ()) hj hv (hv ▸ rfl) hs) F'
    | seed => exact exLe ((seed_made k).spec.picked k 14 rfl (by decide) (a := ()) hj hv (hv ▸ rfl) hs) F'
    | enc h => exact exLe ((enc_made k).spec.picked k 15 rfl (by decide) hj hv hv.1 hs) F
    | pair h ct n x y => exact exLe ((pair_made k).spec.picked k 16 rfl (by decide) (a := (h, ct, n, x, y)) hj hv
        (let ⟨_, _, _, _, e, _⟩ := hv; e ▸ rfl) hs) F'
    | outside h ct y => exact exLe ((outside_made k).spec.picked k 17 rfl (by decide) (a := (h, ct, y)) hj hv
        (let ⟨_, _, e, _⟩ := hv; e ▸ rfl) hs) F'
    | run n y => exact exLe ((run_made k).spec.picked k 18 rfl (by decide) (a := (n, y)) hj hv
        (let ⟨_, _, e, _⟩ := hv; e ▸ rfl) hs) F'
    | tag n y => exact exLe ((tag_made k).spec.picked k 19 rfl (by decide) (a := (n, y)) hj hv
        (let ⟨_, _, e, _⟩ := hv; e ▸ rfl) hs) F'
    | check n y τ => exact exLe ((check_made k).spec.picked k 20 rfl (by decide) (a := (n, y, τ)) hj hv
        (let ⟨_, _, _, e, _⟩ := hv; e ▸ rfl) hs) F'
    | commitHash n key y => exact exLe ((brief_made k).spec.picked k 21 rfl (by decide) (a := (n, key, y)) hj hv
        (let ⟨_, _, e, _⟩ := hv; e ▸ rfl) hs) F'
    | onlinePad n y h => exact exLe ((late_made k).spec.picked k 22 rfl (by decide) (a := (n, y, h)) hj hv
        (let ⟨_, _, e, _⟩ := hv; e ▸ rfl) hs) H
    | draws n x => exact exLe ((draws_made k).spec.picked k 23 rfl (by decide) (a := (n, x)) hj hv
        (let ⟨_, e, _⟩ := hv; e ▸ rfl) hs) H
    | dither n y r => exact exLe ((dith_made k).spec.picked k 24 rfl (by decide) (a := (n, y, r)) hj hv
        (let ⟨_, _, _, e, _⟩ := hv; e ▸ rfl) hs) S
    | wideMask => exact exLe ((wide_made k).spec.picked k 25 rfl (by decide) (a := ()) hj hv (hv ▸ rfl) hs) S
    | refused n x => exact exLe ((refused_made k).spec.picked k 27 rfl (by decide) (a := (n, x)) hj hv
        (let ⟨_, _, e, _⟩ := hv; e ▸ rfl) hs) H'
    | disclose n l =>
      exact exLe ((show_made k).spec.picked k 26 rfl (by decide) (a := (n, l)) hj hv (let ⟨_, _, e, _⟩ := hv; e ▸ rfl) hs) (by
        norm_num [secPort, port, secFee, Prices4.at, Price.at, safePrices]; omega)
end MoulinMajority.Counted.Programs.Safe
