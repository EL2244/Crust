import Cost.Proof.Nilas.Answer
/-! # Nilas on the machine: what a corruption shows -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Nilas
open Classical Common _root_.Nilas Val Cost.Mldsa Cost.Ladder Finset Function
open Cost.Short (pairOf)
open Data (code)
open Cost.Short (ev_up ev_sf ev_ff ev_both ev_at ev_fst)
variable {α : Type} {E : Library} {v w : Val} {c c' : Code} {b k m m' n g L U : ℕ} {P : Params}

theorem code_of_codes [Data α] : ∀ {l : List α} {k w}, many asCode k l w → w = code l
  | [], _, _, h => many_nil.1 h
  | x :: l, _, _, h => by obtain ⟨u, t, rfl, p, p'⟩ := h.split; rw [p, code_of_codes p']; rfl
theorem range_made : Made 200 fun c => ∀ E N n w, N < 2 ^ 64 → upto N n w → Ev E w (List.range n) (many (sized 65) N) c (N * 900 + 100) := by
  apply Exists.intro
  refine ⟨fun E N n w hN p => ?_, ?_⟩
  · have : Has _ n w := ⟨p⟩
    have s : N.size ≤ 64 := Nat.size_le.2 hN
    have h : Ev E w (fun i : Fin n => asIs i.val) (table (sized (wd N))) _ _ := inferInstance
    have h' : Ev E w (List.ofFn fun i : Fin n => i.val) (many (sized (wd N)) N) _ _ := inferInstance
    refine ((inferInstance : Ev E w (List.range n) _ _ _).as fun _ u => many_mono (fun _ _ => sized_le (by rw [wd_eq]; omega)) u u.1).le ?_
    generalize N.size = x at *
    nlinarith
  · exact Sized.out.trans (by decide +kernel)
variable [Ok P]
theorem size_view {r : Party P L} (h : Good r) : (code (view r)).size + 1 ≤ (P.cap + 1) * 2 ^ 26 := by
  have hb := (Ok.b (P := P)).2; have hT := Ok.T (P := P); have hc := Ok.cap (P := P); have hB := Ok.B (P := P)
  have a1 := size_nat h.p; have a2 := size_committee h.list.1; have a3 := dig_size r.h; have a4 := size_nat (x := r.i) (k := 8) (by have := h.i.2; omega)
  have a5 := size_pair h.s; have a6 : (code r.op).size ≤ 386 := Small.out (α := Seed) _; have a7 := dig_size r.cm
  have a8 : (code r.opened).size ≤ 2 ^ 17 + 3 := by
    have := fun o => opn_of (o := o) h; revert this
    cases r.opened; exacts [fun _ => by change 1 ≤ _; omega, fun u => size_tag le_rfl (size_opened (u _ rfl))]
  have a9 : (code r.key).size ≤ 38404 := by cases r.key; exacts [by change 1 ≤ _; omega, size_tag le_rfl (size_six _)]
  have b1 := size_nat (x := r.made) (k := 14) (by have := h.counts.1; omega)
  have b2 := size_nat (x := r.count) (k := 14) (by have := h.counts.2.1; omega)
  have b3 := size_nat (x := r.answered) (k := 14) (by have := h.counts.2; omega)
  have b4 := size_fn (f := r.ledger) fun j => size_nat (k := 53) (by have := h.ledger j; omega)
  have b5 := size_list (l := r.spent) (k := P.cap) (by have := h.spent; have := h.counts.1; omega) fun e he => size_nonce hb hT (h.used e he)
  have b6 := size_list (l := (List.range r.made).map r.nonces) (k := P.cap) (b := 2 ^ 18 - 5) (by simpa using h.counts.1) fun e he => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 he
    have := h.nonces k; revert this
    cases r.nonces k; exacts [fun _ => by change 1 ≤ _; omega, fun u => size_tag le_rfl (size_nonce hb hT (u _ rfl))]
  change (code r.p).size + ((code r.L).size + ((code r.h).size + ((code r.i).size + ((code r.s).size + ((code r.op).size + ((code r.cm).size +
    ((code r.opened).size + ((code r.key).size + ((code r.made).size + ((code r.count).size + ((code r.answered).size + ((code r.ledger).size +
    (code r.spent).size + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 + (code ((List.range r.made).map r.nonces)).size + 1 + 1 ≤ _
  unfold listBits at a2; omega
theorem view_made : Made 500 fun c => ∀ E (P : Params) [Ok P] L (r : Party P L) w, party r w → Ev E w (view r) asCode c (P.cap * 1500 + 300) := by
  apply Exists.intro
  refine ⟨fun E P _ L r w p => ?_, ?_⟩
  · have hc := Ok.cap (P := P)
    have s : P.cap.size ≤ 14 := Nat.size_le.2 (by omega)
    have l := ((code_made (ev_id (E := E) p)).as (r' := upto P.cap) fun _ u => ⟨u, p.2.2.counts.1⟩).comp (range_made.spec E P.cap r.made · (by omega))
    have l' := l.revMap (f := r.nonces) fun z => ev_at (code_nonces (ev_fst p)) (ev_snd z.ok)
    have l'' : Ev E w ((List.range r.made).map r.nonces) asCode _ _ :=
      (inferInstance : Ev E w ((List.range r.made).map r.nonces).reverse.reverse _ _ _).as fun _ u => code_of_codes (by simpa using u)
    refine (code_pair (⟨_, _, rfl, p.1, le_rfl⟩ : Ev E w (view r).1 asCode .fst 1) l'').le ?_
    generalize P.cap.size = x at *
    nlinarith
  · exact Sized.out.trans (by decide +kernel)
/-- The runs of a party. On (party, state). -/
theorem shown_made : Made 900 fun c => ∀ E (P : Params) [Ok P] L U (s : State P (stock L)) (p : ℕ) u w, U < 2 ^ 64 → sized 33 p u → state U s w →
    Ev E (pair u w) (((List.range s.next).filterMap fun ℓ => (s.runs ℓ).filter (·.p = p)).map view) (sized (U * ((P.cap + 1) * 2 ^ 26) + 1)) c
      (U * ((P.cap + 1) * 2 ^ 12) + 300) := by
  apply Exists.intro
  refine ⟨fun E P _ L U s p u w hU q q' => ?_, ?_⟩
  · have z : U.size ≤ 64 := Nat.size_le.2 hU
    let f (ℓ : ℕ) := ((s.runs ℓ).filter (·.p = p)).map view
    have e : ((List.range s.next).filterMap fun ℓ => (s.runs ℓ).filter (·.p = p)).map view = (List.range (min s.next U)).filterMap f := by
      rw [List.map_filterMap]
      rcases le_total s.next U with h | h
      · rw [min_eq_left h]
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
        rw [min_eq_right h, hd, List.range_add, List.filterMap_append, List.filterMap_eq_nil_iff (l := List.map _ _) |>.2 fun x hx => ?_, List.append_nil]
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
        rw [q'.2.2.2.2 _ (Nat.le_add_right ..)]; rfl
    have l := (⟨_, _, rfl, ⟨q'.2.2.2.1, min_le_right ..⟩, le_rfl⟩ : Ev E (pair u w) (min s.next U) (upto U) (.comp .snd (.comp .snd (.comp .snd .snd))) 7).comp
      (range_made.spec E U _ · hU)
    have l' := l.revKeep (f := f) (s := sized ((P.cap + 1) * 2 ^ 26 - 1)) fun z => Ev.caseOption (fun o : Option (Party P L) => (o.filter (·.p = p)).map view)
      (ev_at (⟨_, _, rfl, q'.2.2.1, le_rfl⟩ : Ev E (pair (pair u w) z.w) s.runs _ (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))) 9) (ev_snd z.ok))
      evNone fun r => by
        have a : Ev E (pair (pair (pair u w) z.w) r.w) p _ (.comp .fst (.comp .fst .fst)) 5 := ⟨_, _, rfl, q, le_rfl⟩
        exact (Ev.want (e := r.a.p = p) (r := sized 2)).branch (fun _ => test_zero)
          (fun h => ((sized_of_code ((ev_snd r.ok).comp (view_made.spec E P L r.a)) (Nat.le_sub_one_of_lt (size_view r.ok.2.2))).tag 1
            fun _ t => by simpa [Option.filter, h] using holds_some t)) fun h => evNone.as fun _ t => by simpa [Option.filter, h] using t
    have l'' : Ev E (pair u w) ((List.range (min s.next U)).filterMap f) (many (sized ((P.cap + 1) * 2 ^ 26 - 1)) U) _ _ :=
      (inferInstance : Ev E _ ((List.range (min s.next U)).filterMap f).reverse.reverse _ _ _).as fun _ u => by simpa using u
    rw [e]
    refine l''.coded.mono (fun _ => sized_le (by rw [Nat.sub_add_cancel (by omega)])) ?_
    have key (x y : ℕ) (h : y ≤ P.cap * 1500 + 1200) (hx : x ≤ 64) : 7 + (U * 900 + 100) + 1 + 1 + U * (y + x + 23) + 16 + 1 + U * (5 + x + 23) + 16 ≤
        U * ((P.cap + 1) * 2 ^ 12) + 300 := by nlinarith
    exact key _ _ (by norm_num; omega) z
  · exact Sized.out.trans (by decide +kernel)
end Cost.Nilas
