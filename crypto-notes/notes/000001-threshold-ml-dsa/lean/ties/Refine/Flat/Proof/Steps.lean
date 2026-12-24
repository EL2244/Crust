import Refine.Flat.Proof.Agrees
import Refine.Flat.Proof.Listing
/-! # Calls in turn, and loops, against steps -/
namespace Refine.Flat
open Aeneas Aeneas.Std Result ControlFlow Rust

variable {α α' ε τ σ A B ξ β : Type} {Rep Rep' : τ → σ → Prop → Prop} {m : Prop} {a : Soft σ A} {k : A → Soft σ B} {s : σ}
  {x : Result ξ} {K : ξ → Result β} {res' : β → core.result.Result α' ε} {rd' : β → τ} {R' : β → α' → B → Prop}

/-- A call that may refuse, and the rest. -/
theorem Agrees.seq {res : ξ → core.result.Result α ε} {rd : ξ → τ} {R : ξ → α → A → Prop}
    (hx : x ⦃ o => Agrees Rep m (R o) (res o) (rd o) (a s) ⦄)
    (hok : ∀ o v y s' m', res o = .Ok v → R o v y → Rep (rd o) s' m' →
      K o ⦃ o' => Agrees Rep' m' (R' o') (res' o') (rd' o') (k y s') ⦄)
    (herr : ∀ o e, res o = .Err e → K o ⦃ o' => ∃ e', res' o' = .Err e' ⦄) :
    (x >>= K) ⦃ o' => Agrees Rep' m (R' o') (res' o') (rd' o') ((a >>= k) s) ⦄ := by
  refine WP.spec_bind hx fun o h => ?_
  cases e : res o with
  | Ok v =>
    obtain ⟨y, s', m', e1, h1, h2⟩ := Agrees.ok.1 (e ▸ h)
    exact WP.spec_mono (hok o v y s' _ e h1 h2) fun _ => Agrees.after e1
  | Err err =>
    refine WP.spec_mono (herr o err e) ?_
    rintro o' ⟨e', h'⟩
    rw [h']
    exact Agrees.stop (e ▸ h)
/-- A call that cannot refuse, and the rest. -/
theorem Returns.seq {val : ξ → α} {rd : ξ → τ} {R : α → A → Prop}
    (hx : x ⦃ o => Returns Rep m R (val o) (rd o) (a s) ⦄)
    (hok : ∀ o y s' m', R (val o) y → Rep (rd o) s' m' → K o ⦃ o' => Agrees Rep' m' (R' o') (res' o') (rd' o') (k y s') ⦄) :
    (x >>= K) ⦃ o' => Agrees Rep' m (R' o') (res' o') (rd' o') ((a >>= k) s) ⦄ := by
  refine WP.spec_bind hx fun o h => ?_
  obtain ⟨y, s', m', e1, h1, h2⟩ := h
  exact WP.spec_mono (hok o y s' _ h1 h2) fun _ => Agrees.after e1
/-- A test, and the rest. The result r is what the code's test gave. -/
theorem Agrees.need {p : Prop} {k : Unit → Soft σ B} {b : Bool} {e : ε} {K : core.result.Result Unit ε → Result β} (hb : b = true ↔ p)
    (hok : p → K (.Ok ()) ⦃ o' => Agrees Rep' m (R' o') (res' o') (rd' o') (k () s) ⦄)
    (herr : K (.Err e) ⦃ o' => ∃ e', res' o' = .Err e' ⦄) :
    K (if b then .Ok () else .Err e) ⦃ o' => Agrees Rep' m (R' o') (res' o') (rd' o') ((Soft.need p >>= k) s) ⦄ := by
  rw [Soft.need_bind]
  by_cases h : p
  · rw [if_pos (hb.2 h), if_pos h]; exact hok h
  · rw [if_neg fun c => h (hb.1 c), if_neg h]
    refine WP.spec_mono herr ?_
    rintro o' ⟨e', h'⟩
    rw [h']; exact Agrees.err.2 rfl

/-- The same, where the code goes on by the result of branch. -/
theorem Agrees.test {p : Prop} {k : Unit → Soft σ B} {b : Bool} {e : ε}
    {K : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible ε) Unit → Result β} (hb : b = true ↔ p)
    (hok : p → K (.Continue ()) ⦃ o' => Agrees Rep' m (R' o') (res' o') (rd' o') (k () s) ⦄)
    (herr : K (.Break (.Err e)) ⦃ o' => ∃ e', res' o' = .Err e' ⦄) :
    (core.result.Result.Insts.CoreOpsTry.branch (if b then .Ok () else .Err e) >>= K)
      ⦃ o' => Agrees Rep' m (R' o') (res' o') (rd' o') ((Soft.need p >>= k) s) ⦄ :=
  Agrees.need (K := fun r => core.result.Result.Insts.CoreOpsTry.branch r >>= K) hb
    (fun h => by rw [branch_ok, bind_tc_ok]; exact hok h) (by rw [branch_err, bind_tc_ok]; exact herr)
/-- A call that may refuse and gives a pair of a result and the reader. -/
theorem Agrees.pair {x : Result (core.result.Result α ε × τ)} {K : core.result.Result α ε × τ → Result β} {R : α → A → Prop}
    (hx : x ⦃ r tr => Agrees Rep m R r tr (a s) ⦄)
    (hok : ∀ v tr y s' m', R v y → Rep tr s' m' → K (.Ok v, tr) ⦃ o' => Agrees Rep' m' (R' o') (res' o') (rd' o') (k y s') ⦄)
    (herr : ∀ e tr, K (.Err e, tr) ⦃ o' => ∃ e', res' o' = .Err e' ⦄) :
    (x >>= K) ⦃ o' => Agrees Rep' m (R' o') (res' o') (rd' o') ((a >>= k) s) ⦄ :=
  Agrees.seq (res := Prod.fst) (rd := Prod.snd) (R := fun _ => R) hx
    (by rintro ⟨r, tr⟩ v y s' m' (rfl : r = _); exact hok v tr y s' m') (by rintro ⟨r, tr⟩ e (rfl : r = _); exact herr e tr)
/-- A call that cannot refuse and gives a pair of a value and the reader. -/
theorem Returns.pair {x : Result (α × τ)} {K : α × τ → Result β} {R : α → A → Prop}
    (hx : x ⦃ v tr => Returns Rep m R v tr (a s) ⦄)
    (hok : ∀ v tr y s' m', R v y → Rep tr s' m' → K (v, tr) ⦃ o' => Agrees Rep' m' (R' o') (res' o') (rd' o') (k y s') ⦄) :
    (x >>= K) ⦃ o' => Agrees Rep' m (R' o') (res' o') (rd' o') ((a >>= k) s) ⦄ :=
  Returns.seq (val := Prod.fst) (rd := Prod.snd) hx fun o => hok o.1 o.2

/-- Where the range stands in the state of a loop. The builds differ in this. -/
structure Packing (S Z : Type) where
  pack : Span → S → Z
  span : Z → Span
  ok : ∀ it st, span (pack it st) = it
/-- The range comes first, or last after two to five parts. -/
abbrev Packing.first (S : Type) : Packing S (Span × S) := ⟨fun it st => (it, st), (·.1), fun _ _ => rfl⟩
@[inherit_doc Packing.first]
abbrev Packing.last2 (S₁ S₂ : Type) : Packing (S₁ × S₂) (S₁ × S₂ × Span) := ⟨fun it st => (st.1, st.2, it), (·.2.2), fun _ _ => rfl⟩
@[inherit_doc Packing.first]
abbrev Packing.last3 (S₁ S₂ S₃ : Type) : Packing (S₁ × S₂ × S₃) (S₁ × S₂ × S₃ × Span) :=
  ⟨fun it st => (st.1, st.2.1, st.2.2, it), (·.2.2.2), fun _ _ => rfl⟩
@[inherit_doc Packing.first]
abbrev Packing.last4 (S₁ S₂ S₃ S₄ : Type) : Packing (S₁ × S₂ × S₃ × S₄) (S₁ × S₂ × S₃ × S₄ × Span) :=
  ⟨fun it st => (st.1, st.2.1, st.2.2.1, st.2.2.2, it), (·.2.2.2.2), fun _ _ => rfl⟩
@[inherit_doc Packing.first]
abbrev Packing.last5 (S₁ S₂ S₃ S₄ S₅ : Type) : Packing (S₁ × S₂ × S₃ × S₄ × S₅) (S₁ × S₂ × S₃ × S₄ × S₅ × Span) :=
  ⟨fun it st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2, it), (·.2.2.2.2.2), fun _ _ => rfl⟩

/-- A loop on 0..n whose turn i stands for the step prog i, and may refuse. run i is what is left before turn i. -/
theorem packed_loop {S Z : Type} (P : Packing S Z) (body : Z → Result (ControlFlow Z β)) (n : Usize) (prog : ℕ → A → Soft σ A)
    (run : ℕ → A → Soft σ B) (I : ℕ → S → A → σ → Prop → Prop) (st : S)
    (hrun : ∀ i < n.val, ∀ y, run i y = prog i y >>= run (i + 1))
    (hs : ∀ (i : Usize) it it' st y s m, i.val < n.val → nextOf it = ok (some i, it') → I i.val st y s m →
      body (P.pack it st) ⦃ r => (∃ st' y' s' m', r = cont (P.pack it' st') ∧ prog i.val y s = some (y', s', m') ∧
        I (i.val + 1) st' y' s' (m ∨ m')) ∨ ∃ o e, r = done o ∧ res' o = .Err e ∧ prog i.val y s = none ⦄)
    (hd : ∀ it it' st y s m, nextOf it = ok (none, it') → I n.val st y s m →
      body (P.pack it st) ⦃ r => ∃ o, r = done o ∧ Agrees Rep' m (R' o) (res' o) (rd' o) (run n.val y s) ⦄)
    {y : A} (h0 : I 0 st y s m) :
    loop body (P.pack ⟨0#usize, n⟩ st) ⦃ o => Agrees Rep' m (R' o) (res' o) (rd' o) (run 0 y s) ⦄ := by
  refine loop.spec_decr_nat (fun z => n.val - (P.span z).start.val) (fun z => ∃ it st', z = P.pack it st' ∧ it.end = n ∧
    it.start.val ≤ n.val ∧ ∃ y' s' m', I it.start.val st' y' s' m' ∧ ∀ o, Agrees Rep' m' (R' o) (res' o) (rd' o)
      (run it.start.val y' s') → Agrees Rep' m (R' o) (res' o) (rd' o) (run 0 y s)) _ _ _ ?_
    ⟨_, st, rfl, rfl, by simp, y, s, m, h0, fun _ => id⟩
  rintro _ ⟨it, st', rfl, h1, h3, y', s', m', h4, h5⟩
  obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := WP.spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
  rw [h1] at e1 e2
  split at e1
  · obtain ⟨rfl, e1⟩ := e1
    rename_i hi
    refine WP.spec_mono (hs _ it it' st' y' s' m' hi e h4) ?_
    rintro r (⟨st'', y'', s'', m'', rfl, e3, h6⟩ | ⟨o, err, rfl, e3, e4⟩)
    · refine ⟨⟨it', st'', rfl, e2, by omega, y'', s'', _, e1 ▸ h6, fun o h => h5 o ?_⟩, by simp only [P.ok]; omega⟩
      rw [hrun _ hi]; exact Agrees.after e3 (e1 ▸ h)
    · exact h5 o (by rw [hrun _ hi, e3]; exact Agrees.err.2 (Soft.bind_none e4 _))
  · obtain ⟨rfl, -⟩ := e1
    have e5 : it.start.val = n.val := by omega
    rw [e5] at h4 h5
    refine WP.spec_mono (hd it it' st' y' s' m' e h4) ?_
    rintro r ⟨o, rfl, h⟩
    exact h5 o h

/-- The same with the range first. -/
theorem steps_loop {S : Type} (body : Span × S → Result (ControlFlow (Span × S) β)) (n : Usize) (prog : ℕ → A → Soft σ A)
    (run : ℕ → A → Soft σ B) (I : ℕ → S → A → σ → Prop → Prop) (hrun : ∀ i < n.val, ∀ y, run i y = prog i y >>= run (i + 1))
    (hs : ∀ (i : Usize) it it' st y s m, i.val < n.val → nextOf it = ok (some i, it') → I i.val st y s m →
      body (it, st) ⦃ r => (∃ st' y' s' m', r = cont (it', st') ∧ prog i.val y s = some (y', s', m') ∧
        I (i.val + 1) st' y' s' (m ∨ m')) ∨ ∃ o e, r = done o ∧ res' o = .Err e ∧ prog i.val y s = none ⦄)
    (hd : ∀ it it' st y s m, nextOf it = ok (none, it') → I n.val st y s m →
      body (it, st) ⦃ r => ∃ o, r = done o ∧ Agrees Rep' m (R' o) (res' o) (rd' o) (run n.val y s) ⦄)
    {st : S} {y : A} (h0 : I 0 st y s m) :
    loop body (⟨0#usize, n⟩, st) ⦃ o => Agrees Rep' m (R' o) (res' o) (rd' o) (run 0 y s) ⦄ :=
  packed_loop (Packing.first S) body n prog run I st hrun hs hd h0

section Along
variable {L : Type} (round : L → L → Soft σ (L × L))
/-- One round at coordinate j. -/
def roundAt (j : ℕ) (st : L × (ℕ → L)) : Soft σ (L × (ℕ → L)) := do
  let o ← round (st.2 j) st.1; pure (o.1, Function.update st.2 j o.2)
theorem along_cons (j : ℕ) (ks : List ℕ) (st : L × (ℕ → L)) :
    Tape.along round (j :: ks) st = roundAt round j st >>= Tape.along round ks := by
  simp only [Tape.along, roundAt, bind_assoc, pure_bind]
theorem along_drop (ks : List ℕ) {i : ℕ} (hi : i < ks.length) (st : L × (ℕ → L)) :
    Tape.along round (ks.drop i) st = roundAt round ks[i] st >>= Tape.along round (ks.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons hi, along_cons]
theorem along_map_drop (f : ℕ → ℕ) {n i : ℕ} (hi : i < n) (st : L × (ℕ → L)) :
    Tape.along round (((List.range n).map f).drop i) st =
      roundAt round (f i) st >>= Tape.along round (((List.range n).map f).drop (i + 1)) := by
  rw [along_drop round _ (by simpa using hi), List.getElem_map, List.getElem_range]
theorem along_range_drop {n i : ℕ} (hi : i < n) (st : L × (ℕ → L)) :
    Tape.along round ((List.range n).drop i) st = roundAt round i st >>= Tape.along round ((List.range n).drop (i + 1)) := by
  rw [along_drop round _ (by simpa using hi), List.getElem_range]
theorem along_append : ∀ (ks ks' : List ℕ) (st : L × (ℕ → L)),
    Tape.along round (ks ++ ks') st = Tape.along round ks st >>= Tape.along round ks'
  | [], _, _ => by simp only [List.nil_append, Tape.along, pure_bind]
  | j :: ks, ks', st => by
    rw [List.cons_append, along_cons, along_cons, bind_assoc]
    exact congrArg _ (funext (along_append ks ks'))
theorem roundAt_some {j : ℕ} {st : L × (ℕ → L)} {o : L × L} {s s' : σ} {m' : Prop} (e : round (st.2 j) st.1 s = some (o, s', m')) :
    roundAt round j st s = some ((o.1, Function.update st.2 j o.2), s', m') := by
  rw [roundAt, Soft.bind_some e, Soft.pure_apply, Option.map_some, or_false]
theorem roundAt_none {j : ℕ} {st : L × (ℕ → L)} {s : σ} (e : round (st.2 j) st.1 s = none) : roundAt round j st s = none :=
  Soft.bind_none e _
end Along

theorem steps_many_one [Zero A] (a : Soft σ A) : many a 1 = a >>= fun x => pure (Function.update (0 : ℕ → A) 0 x) := by
  simp only [many, pure_bind]

end Refine.Flat
