import Refine.StatelessKeygen.Proof.Base
import Refine.Stateless.Proof.LinkGot
/-! # Readers in sequence, and the methods of the crate's reader -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result ControlFlow Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 Gives branch_ok branch_err try_err)

abbrev Res (α : Type) := core.result.Result α Abort
theorem spec_both {α : Type} {m : Result α} {P Q : α → Prop} (h : m ⦃ P ⦄) (g : m ⦃ Q ⦄) : m ⦃ fun x => P x ∧ Q x ⦄ := by
  obtain ⟨x, e, h⟩ := spec_imp_exists h
  rw [e] at g ⊢
  exact (spec_ok _).2 ⟨h, (spec_ok _).1 g⟩
/-- A call on the reader r gave y and left r', as p does, with values in the relation rel. -/
def Took {α β : Type} (r : bytes.Reader) (p : Reads β) (rel : α → β → Prop) (y : Res α) (r' : bytes.Reader) : Prop :=
  r'.bytes = r.bytes ∧ Inside r' ∧
    ((∃ v w, y = .Ok v ∧ p (rest r) = some (w, rest r') ∧ rel v w) ∨ y = .Err .Malformed ∧ p (rest r) = none)

variable {α β γ δ : Type} {r r₁ r₂ : bytes.Reader}
theorem bind_some {p : Reads β} {k : β → Reads δ} {x y w} (e : p x = some (w, y)) : (p >>= k) x = k w y := by
  show (p x).bind (fun z => k z.1 z.2) = _
  rw [e]; rfl
theorem bind_none {p : Reads β} {k : β → Reads δ} {x} (e : p x = none) : (p >>= k) x = none := by
  show (p x).bind (fun z => k z.1 z.2) = _
  rw [e]; rfl
theorem must_yes {P : Prop} (h : P) (k : Unit → Reads δ) : (must P >>= k) = k () := by
  funext x; rw [bind_some (w := ()) (y := x)]; simp [must, h]
theorem must_no {P : Prop} (h : ¬ P) (k : Unit → Reads δ) : (must P >>= k) = refuse := by
  funext x; rw [bind_none]; · rfl
  simp [must, h]
theorem Took.parses {p : Reads β} {abs : α → β} {good : α → Prop} {y}
    (g : Took r p (fun v w => abs v = w ∧ good v) y r₁) : Parses p abs good r y r₁ := by
  obtain ⟨h1, h2, ⟨v, w, rfl, e, rfl, h⟩ | ⟨rfl, e⟩⟩ := g
  exacts [⟨h1, h2, e, h⟩, ⟨h1, h2, rfl, e⟩]
theorem Took.next {p : Reads β} {k : β → Reads δ} {rel : γ → δ → Prop} {w y} (e : p (rest r) = some (w, rest r₁))
    (h : r₁.bytes = r.bytes) (g : Took r₁ (k w) rel y r₂) : Took r (p >>= k) rel y r₂ := by
  obtain ⟨h1, h2, g⟩ := g
  refine ⟨h1.trans h, h2, ?_⟩
  rwa [bind_some e]
theorem Took.stop {p : Reads β} {k : β → Reads δ} {rel : γ → δ → Prop} (e : p (rest r) = none) (h : r₁.bytes = r.bytes)
    (i : Inside r₁) : Took r (p >>= k) rel (.Err .Malformed) r₁ := ⟨h, i, .inr ⟨rfl, bind_none e⟩⟩
theorem Took.done {rel : α → β → Prop} {v w} (h : rel v w) (i : Inside r) : Took r (pure w) rel (.Ok v) r :=
  ⟨rfl, i, .inl ⟨v, w, rfl, rfl, h⟩⟩
theorem Took.fail {rel : α → β → Prop} (i : Inside r) : Took r refuse rel (.Err .Malformed) r := ⟨rfl, i, .inr ⟨rfl, rfl⟩⟩
theorem Took.imp {p : Reads β} {rel rel' : α → β → Prop} {y} (g : Took r p rel y r₁) (h : ∀ v w, rel v w → rel' v w) :
    Took r p rel' y r₁ := ⟨g.1, g.2.1, g.2.2.imp_left fun ⟨v, w, h1, h2, h3⟩ => ⟨v, w, h1, h2, h _ _ h3⟩⟩
theorem Took.map {p : Reads β} {rel : α → β → Prop} {rel' : α → δ → Prop} {f : β → δ} {y} (g : Took r p rel y r₁)
    (h : ∀ v w, rel v w → rel' v (f w)) : Took r (p >>= fun w => pure (f w)) rel' y r₁ := by
  obtain ⟨h1, h2, ⟨v, w, rfl, e, g⟩ | ⟨rfl, e⟩⟩ := g
  exacts [⟨h1, h2, .inl ⟨v, f w, rfl, by rw [bind_some e]; rfl, h _ _ g⟩⟩, Took.stop e h1 h2]
theorem took_ok {rel : α → β → Prop} {v w} (h : rel v w) (i : Inside r) :
    (ok (.Ok v, r) : Result (Res α × bytes.Reader)) ⦃ y r' => Took r (pure w) rel y r' ⦄ := (spec_ok _).2 (Took.done h i)
theorem took_err {rel : α → β → Prop} (i : Inside r) :
    (ok (.Err .Malformed, r) : Result (Res α × bytes.Reader)) ⦃ y r' => Took r refuse rel y r' ⦄ := (spec_ok _).2 (Took.fail i)
theorem took_imp {f : Result (Res α × bytes.Reader)} {p : Reads β} {rel rel' : α → β → Prop}
    (hf : f ⦃ y r' => Took r p rel y r' ⦄) (h : ∀ v w, rel v w → rel' v w) : f ⦃ y r' => Took r p rel' y r' ⦄ :=
  spec_mono hf fun ⟨_, _⟩ g => Took.imp g h
/-- One call under the question mark, and the rest K, which passes a refusal on. -/
theorem took_try {f : Result (Res α × bytes.Reader)} {p : Reads β} {rel : α → β → Prop}
    (hf : f ⦃ y r₁ => Took r p rel y r₁ ⦄) {K : Res α × bytes.Reader → Result (Res γ × bytes.Reader)} {k : β → Reads δ}
    {rel' : γ → δ → Prop} (hk : ∀ v w r₁, rel v w → Inside r₁ → K (.Ok v, r₁) ⦃ y r₂ => Took r₁ (k w) rel' y r₂ ⦄)
    (he : ∀ r₁, K (.Err .Malformed, r₁) = ok (.Err .Malformed, r₁) := by
      intro _; simp only [uncurry_apply_pair, branch_err, bind_tc_ok, try_err]) :
    (f >>= K) ⦃ y r₂ => Took r (p >>= k) rel' y r₂ ⦄ := by
  refine spec_bind hf ?_
  rintro ⟨y, r₁⟩ ⟨h1, h2, ⟨v, w, rfl, e, h⟩ | ⟨rfl, e⟩⟩
  · exact spec_mono (hk v w r₁ h h2) fun ⟨_, _⟩ g => Took.next e h1 g
  · rw [he]; exact (spec_ok _).2 (Took.stop e h1 h2)

theorem ok_of {m : Result Usize} (c : Usize) (h : m ⦃ x => x.val = c.val ⦄) : m = ok c := by
  obtain ⟨x, e, h⟩ := spec_imp_exists h
  rw [e, UScalar.eq_of_val_eq h]
theorem reads_assoc (p : Reads α) (f : α → Reads β) (g : β → Reads γ) : p >>= f >>= g = p >>= fun x => f x >>= g :=
  LawfulMonad.bind_assoc p f g
theorem reads_pure (a : α) (f : α → Reads β) : pure a >>= f = f a := LawfulMonad.pure_bind a f
theorem reads_map (f : α → β) (p : Reads α) : f <$> p = p >>= fun a => pure (f a) := (LawfulMonad.bind_pure_comp f p).symm
theorem wide8 (x : U8) : (UScalar.cast .U32 x).val = x.val := by simp
theorem size8 (x : U8) : (UScalar.cast .Usize x).val = x.val := by simp
theorem size32 (x : U32) : (UScalar.cast .Usize x).val = x.val := by simp

/-! ## The methods of the reader -/

theorem take_eq (n : ℕ) : take n = Stateless.take n := by
  funext x; rfl
/-- What the signing tie shows of a reader on bytes and a place, for the reader that holds both. -/
theorem took_of_got {f : Result (Res α × Usize)} {p : Reads β} {rel : α → β → Prop} (i : Inside r)
    (hf : f ⦃ y a => Stateless.Got r.bytes r.at p rel y a ⦄)
    (he : ∀ a, f = ok (.Err .Malformed, a) → a.val ≤ r.bytes.val.length) :
    (do let (y, a) ← f; ok (y, ({ r with «at» := a } : bytes.Reader))) ⦃ y r' => Took r p rel y r' ⦄ := by
  obtain ⟨⟨y, a⟩, e, g⟩ := spec_imp_exists hf
  rw [e]
  simp only [bind_tc_ok, uncurry_apply_pair, spec_ok, uncurry']
  rcases g with ⟨v, w, rfl, h2, h3, -, h5⟩ | ⟨rfl, h⟩
  · exact ⟨rfl, h5, .inl ⟨v, w, rfl, h2, h3⟩⟩
  · exact ⟨rfl, he a e, .inr ⟨rfl, h⟩⟩
theorem read_stays (x : Slice U8) (a n : Usize) (ha : a.val ≤ x.val.length) :
    link.read x a n ⦃ _ a' => a'.val ≤ x.val.length ⦄ := by
  refine spec_mono (Stateless.read_spec x a n) ?_
  rintro ⟨y, a'⟩ h
  simp only [uncurry'] at h ⊢
  split_ifs at h with c
  · obtain ⟨s, -, -, e⟩ := h; omega
  · rw [h.2]; exact ha
theorem stays_of {f : Result (Res α × Usize)} {n : ℕ} (h : f ⦃ _ a => a.val ≤ n ⦄) :
    ∀ a, f = ok (.Err .Malformed, a) → a.val ≤ n := fun a e => by
  rw [e] at h; simpa [uncurry'] using h
theorem take_took (r : bytes.Reader) (n : Usize) (i : Inside r) : bytes.Reader.take r n ⦃ y r' =>
    Took r (take n.val) (fun s w => bytes s.val = w ∧ s.val.length = n.val) y r' ⦄ :=
  took_of_got i (Stateless.got_take _ _ _ i) (stays_of (read_stays _ _ _ i))
theorem byte_took (r : bytes.Reader) (i : Inside r) : bytes.Reader.byte r ⦃ y r' => Took r byte (fun v n => v.val = n) y r' ⦄ :=
  took_of_got i (Stateless.got_byte _ _ i) (stays_of (spec_mono (Stateless.read_byte_spec _ _) (by
    rintro ⟨y, a'⟩ h
    simp only [uncurry'] at h ⊢
    split_ifs at h with c
    · omega
    · rw [h.2]; exact i)))
theorem read_u32_stays (x : Slice U8) (a : Usize) (ha : a.val ≤ x.val.length) :
    link.read_u32 x a ⦃ _ a' => a'.val ≤ x.val.length ⦄ := by
  refine spec_mono (Stateless.read_u32_spec x a) ?_
  rintro ⟨y, a'⟩ h
  simp only [uncurry'] at h ⊢
  split_ifs at h with c
  · obtain ⟨s, -, -, e⟩ := h; omega
  · rw [h.2]; exact ha
theorem number_took (r : bytes.Reader) (i : Inside r) :
    bytes.Reader.number r ⦃ y r' => Took r num (fun v n => v.val = n) y r' ⦄ :=
  took_of_got i (Stateless.got_word _ _ i) (stays_of (read_u32_stays _ _ i))
theorem string_eq (cap : ℕ) : string cap = Stateless.string cap := by
  unfold string Stateless.string
  congr 1; funext n
  split_ifs with c
  · rw [must_no (by omega)]; rfl
  · rw [must_yes (by omega)]; rfl
theorem string_took (r : bytes.Reader) (cap : Usize) (i : Inside r) : bytes.Reader.string r cap ⦃ y r' =>
    Took r (string cap.val) (fun s w => bytes s.val = w ∧ s.val.length ≤ cap.val) y r' ⦄ := by
  rw [string_eq]
  refine took_of_got i (Stateless.got_string _ _ _ i) (stays_of ?_)
  unfold link.read_string
  refine spec_bind (read_u32_stays _ _ i) ?_
  rintro ⟨y, a⟩ h
  cases y <;> simp only [uncurry_apply_pair, branch_ok, branch_err, try_err, lift, bind_tc_ok]
  · split
    · exact (spec_ok _).2 h
    · exact read_stays _ _ _ h
  · exact (spec_ok _).2 h
theorem key_took (r : bytes.Reader) (i : Inside r) :
    bytes.Reader.key r ⦃ y r' => Took r (take 32) (fun k w => bytes k.val = w) y r' ⦄ := by
  refine took_of_got i (Stateless.got_key _ _ i) (stays_of ?_)
  unfold link.read_key
  step as ⟨s, back, hs, hback⟩
  refine spec_bind (spec_both (read_stays _ _ 32#usize i) (Stateless.got_take _ _ 32#usize i)) ?_
  rintro ⟨y, a⟩ ⟨h, ⟨v, w, rfl, -, ⟨-, h3⟩, -⟩ | ⟨rfl, -⟩⟩ <;>
    simp only [uncurry_apply_pair, branch_ok, branch_err, try_err, lift, bind_tc_ok]
  · step as ⟨t, ht⟩
    exact h
  · exact (spec_ok _).2 h
theorem view_took (r : bytes.Reader) (i : Inside r) :
    bytes.Reader.view r ⦃ y r' => Took r (take 64) (fun k w => bytes k.val = w) y r' ⦄ := by
  refine took_of_got i (Stateless.got_view _ _ i) (stays_of ?_)
  unfold link.read_view
  step as ⟨s, back, hs, hback⟩
  refine spec_bind (spec_both (read_stays _ _ 64#usize i) (Stateless.got_take _ _ 64#usize i)) ?_
  rintro ⟨y, a⟩ ⟨h, ⟨v, w, rfl, -, ⟨-, h3⟩, -⟩ | ⟨rfl, -⟩⟩ <;>
    simp only [uncurry_apply_pair, branch_ok, branch_err, try_err, lift, bind_tc_ok]
  · step as ⟨t, ht⟩
    exact h
  · exact (spec_ok _).2 h
theorem new_eq (x : Slice U8) : bytes.Reader.new x = ok ⟨x, 0#usize⟩ := rfl
theorem inside_new (x : Slice U8) : Inside ⟨x, 0#usize⟩ := Nat.zero_le _
theorem rest_new (x : Slice U8) : rest ⟨x, 0#usize⟩ = bytes x.val := rfl
theorem done_eq (r : bytes.Reader) (i : Inside r) : bytes.Reader.done r = ok (decide (rest r = [])) := by
  unfold bytes.Reader.done Inside rest at *
  simp only [List.drop_eq_nil_iff, bytes_length, ok.injEq, decide_eq_decide, UScalar.eq_equiv, Slice.len_val]
  simp only [Slice.length]; omega

/-! ## Loops -/

theorem range_succ_mapM (p : ℕ → Reads β) (n : ℕ) : (List.range (n + 1)).mapM p =
    (List.range n).mapM p >>= fun l => p n >>= fun w => pure (l ++ [w]) := by
  simp [List.range_succ, List.mapM_append]
theorem mapM_none (p : ℕ → Reads β) {x} {k n : ℕ} (h : k ≤ n) (e : (List.range k).mapM p x = none) :
    (List.range n).mapM p x = none := by
  induction n, h using Nat.le_induction with
  | base => exact e
  | succ n _ ih => rw [range_succ_mapM, bind_none ih]
theorem times_eq (p : Reads β) (n : ℕ) : times p n = (List.range n).mapM fun _ => p := by
  induction n with
  | zero => rfl
  | succ n ih => rw [times, ih, List.range_succ_eq_map, List.mapM_cons, List.mapM_map]; rfl
/-- A loop on 0..n that reads one value in each turn into a state, and returns at the first refusal. -/
theorem read_loop {σ τ : Type}
    (body : Span × τ → Result (ControlFlow (Span × τ) δ)) (rd : τ → bytes.Reader) (p : ℕ → Reads β)
    (J : τ → List β → Prop) (out : δ → Res σ × bytes.Reader) (rel : σ → List β → Prop) (n : Usize) (s : τ)
    (i0 : Inside (rd s)) (h0 : J s [])
    (hs : ∀ (i : Usize) it it' t l, i.val < n.val → nextOf it = ok (some i, it') → Inside (rd t) → l.length = i.val → J t l →
      body (it, t) ⦃ c => (∃ t' w, c = cont (it', t') ∧ (rd t').bytes = (rd t).bytes ∧ Inside (rd t') ∧
          p i.val (rest (rd t)) = some (w, rest (rd t')) ∧ J t' (l ++ [w])) ∨
        ∃ z, c = done z ∧ (out z).1 = .Err .Malformed ∧ (out z).2.bytes = (rd t).bytes ∧ Inside (out z).2 ∧
          p i.val (rest (rd t)) = none ⦄)
    (hd : ∀ it it' t l, nextOf it = ok (none, it') → l.length = n.val → J t l →
      body (it, t) ⦃ c => ∃ z v, c = done z ∧ out z = (.Ok v, rd t) ∧ rel v l ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ z => Took (rd s) ((List.range n.val).mapM p) rel (out z).1 (out z).2 ⦄ := by
  refine span_loop stepsSize body (fun i t => (rd t).bytes = (rd s).bytes ∧ Inside (rd t) ∧ ∃ l, l.length = i ∧ J t l ∧
    (List.range i).mapM p (rest (rd s)) = some (l, rest (rd t))) _ _ _ _ ⟨rfl, i0, [], rfl, h0, rfl⟩ ?_ ?_
  · rintro i it it' t - hi en ⟨h1, h2, l, hl, hJ, e⟩
    refine spec_mono (hs i it it' t l hi en h2 hl hJ) ?_
    rintro c (⟨t', w, rfl, g1, g2, g3, g4⟩ | ⟨z, rfl, g1, g2, g3, g4⟩)
    · refine .inl ⟨t', rfl, g1.trans h1, g2, l ++ [w], by simp [hl], g4, ?_⟩
      rw [range_succ_mapM, bind_some e, bind_some g3]; rfl
    · refine .inr ⟨z, rfl, g2.trans h1, g3, .inr ⟨g1, mapM_none p (k := i.val + 1) hi ?_⟩⟩
      rw [range_succ_mapM, bind_some e, bind_none g4]
  · rintro it it' t en ⟨h1, h2, l, hl, hJ, e⟩
    have m : max (0#usize).val n.val = n.val := by simp
    rw [m] at hl e
    refine spec_mono (hd it it' t l en hl hJ) ?_
    rintro c ⟨z, v, rfl, g1, g2⟩
    refine ⟨z, rfl, ?_⟩
    rw [g1]
    exact ⟨h1, h2, .inl ⟨v, l, rfl, e, g2⟩⟩
/-- The body of a loop that pushes what f reads. -/
def pushing (f : Usize → bytes.Reader → Result (Res α × bytes.Reader)) (it' : Span) (i : Usize) (r : bytes.Reader)
    (o : alloc.vec.Vec α) : Result (ControlFlow (Span × bytes.Reader × alloc.vec.Vec α) (Res γ × bytes.Reader)) := do
  let y ← f i r
  match y.1 with
  | .Ok v => do let o' ← alloc.vec.Vec.push o v; ok (cont (it', y.2, o'))
  | .Err e => ok (done (.Err e, y.2))
/-- A loop on 0..n that pushes what f reads, and returns fin of the vector. -/
theorem push_loop (body : Span × bytes.Reader × alloc.vec.Vec α →
      Result (ControlFlow (Span × bytes.Reader × alloc.vec.Vec α) (Res γ × bytes.Reader)))
    (f : Usize → bytes.Reader → Result (Res α × bytes.Reader)) (fin : alloc.vec.Vec α → γ) {p : ℕ → Reads β}
    {rel : α → β → Prop} (n : Usize) (r : bytes.Reader) (o : alloc.vec.Vec α) (i0 : Inside r) (ho : o.val = [])
    (hf : ∀ (i : Usize) r, i.val < n.val → Inside r → f i r ⦃ y r' => Took r (p i.val) rel y r' ⦄)
    (hs : ∀ i it it' r o, nextOf it = ok (some i, it') → body (it, r, o) = pushing f it' i r o)
    (hd : ∀ it it' r o, nextOf it = ok (none, it') → body (it, r, o) = ok (done (.Ok (fin o), r))) :
    loop body (⟨0#usize, n⟩, r, o) ⦃ y r' => Took r ((List.range n.val).mapM p)
      (fun g l => ∃ v, g = fin v ∧ v.val.length = n.val ∧ List.Forall₂ rel v.val l) y r' ⦄ := by
  refine read_loop body (·.1) p (fun t l => List.Forall₂ rel t.2.val l) id _ n (r, o) i0 (by simp [ho]) ?_ ?_
  · rintro i it it' ⟨r, o⟩ l hi en h2 hl hJ
    rw [hs _ _ _ _ _ en, pushing]
    refine spec_bind (hf i r hi h2) ?_
    rintro ⟨y, r'⟩ ⟨g1, g2, ⟨v, w, rfl, e, h⟩ | ⟨rfl, e⟩⟩
    · have := hJ.length_eq
      have := n.hBounds
      dsimp only at *
      step as ⟨o', eo⟩
      exact .inl ⟨(r', o'), w, rfl, g1, g2, e, by rw [eo]; exact List.rel_append hJ (by simpa using h)⟩
    · exact (spec_ok _).2 (.inr ⟨_, rfl, rfl, g1, g2, e⟩)
  · rintro it it' ⟨r, o⟩ l en hl hJ
    rw [hd _ _ _ _ en]
    exact (spec_ok _).2 ⟨_, _, rfl, rfl, o, rfl, hJ.length_eq.trans hl, hJ⟩
/-- After a count v: a refusal if it is over the cap, and else the loop. -/
theorem counted_took (cap : ℕ) (v : U8) {c : Prop} [Decidable c] (hc : c ↔ cap < v.val)
    (body : Span × bytes.Reader × alloc.vec.Vec α →
      Result (ControlFlow (Span × bytes.Reader × alloc.vec.Vec α) (Res γ × bytes.Reader)))
    (f : bytes.Reader → Result (Res α × bytes.Reader)) (fin : alloc.vec.Vec α → γ) {p : Reads β}
    {rel : α → β → Prop} (r : bytes.Reader) (o : alloc.vec.Vec α) (i0 : Inside r) (ho : o.val = [])
    (hf : ∀ r, Inside r → f r ⦃ y r' => Took r p rel y r' ⦄)
    (hs : ∀ i it it' r o, nextOf it = ok (some i, it') → body (it, r, o) = pushing (fun _ => f) it' i r o)
    (hd : ∀ it it' r o, nextOf it = ok (none, it') → body (it, r, o) = ok (done (.Ok (fin o), r))) :
    (if c then ok (.Err .Malformed, r) else loop body (⟨0#usize, UScalar.cast .Usize v⟩, r, o)) ⦃ y r' =>
      Took r (must (v.val ≤ cap) >>= fun _ => times p v.val)
        (fun g l => ∃ x, g = fin x ∧ x.val.length ≤ cap ∧ List.Forall₂ rel x.val l) y r' ⦄ := by
  split <;> rename_i h <;> rw [hc] at h
  · rw [must_no (by omega)]; exact took_err i0
  · rw [must_yes (by omega), times_eq, ← size8 v]
    refine took_imp (push_loop body (fun _ => f) fin _ r o i0 ho (fun _ r _ => hf r) hs hd) ?_
    rintro g l ⟨x, h1, h2, h3⟩
    exact ⟨x, h1, by rw [h2, size8]; omega, h3⟩
theorem took_map {m : Result (Res α × bytes.Reader)} {p : Reads β} {rel : α → β → Prop} {rel' : α → δ → Prop} {f : β → δ}
    (hm : m ⦃ y r' => Took r p rel y r' ⦄) (h : ∀ v w, rel v w → rel' v (f w)) :
    m ⦃ y r' => Took r (p >>= fun w => pure (f w)) rel' y r' ⦄ := spec_mono hm fun ⟨_, _⟩ g => g.map h
theorem flag_bind (k : Bool → Reads δ) : flag >>= k = byte >>= fun b => must (b < 2) >>= fun _ => k (decide (b = 1)) := by
  simp only [flag, reads_assoc, reads_pure]
/-- A byte under the question mark that is read as a flag. -/
theorem flag_try (i : Inside r) {K : Res U8 × bytes.Reader → Result (Res γ × bytes.Reader)} {k : Bool → Reads δ}
    {rel : γ → δ → Prop} (h0 : ∀ r₁, Inside r₁ → K (.Ok 0#u8, r₁) ⦃ y r₂ => Took r₁ (k false) rel y r₂ ⦄)
    (h1 : ∀ r₁, Inside r₁ → K (.Ok 1#u8, r₁) ⦃ y r₂ => Took r₁ (k true) rel y r₂ ⦄)
    (h2 : ∀ v r₁, v ≠ 0#u8 → v ≠ 1#u8 → K (.Ok v, r₁) = ok (.Err .Malformed, r₁) := by
      intro _ _ a b; simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]; split
      exacts [absurd rfl a, absurd rfl b, rfl])
    (he : ∀ r₁, K (.Err .Malformed, r₁) = ok (.Err .Malformed, r₁) := by
      intro _; simp only [uncurry_apply_pair, branch_err, bind_tc_ok, try_err]) :
    (bytes.Reader.byte r >>= K) ⦃ y r₂ => Took r (flag >>= k) rel y r₂ ⦄ := by
  rw [flag_bind]
  refine took_try (byte_took r i) (fun v n r₁ e i₁ => ?_) he
  subst e
  by_cases a : v = 0#u8
  · subst a; rw [must_yes (by decide)]; exact h0 r₁ i₁
  by_cases b : v = 1#u8
  · subst b; rw [must_yes (by decide)]; exact h1 r₁ i₁
  · rw [must_no (by scalar_tac), h2 v r₁ a b]; exact took_err i₁
theorem forall₂_abs {abs : α → β} {good : α → Prop} {v : List α} {l : List β}
    (h : List.Forall₂ (fun a b => abs a = b ∧ good a) v l) : v.map abs = l ∧ ∀ a ∈ v, good a := by
  induction h with
  | nil => simp
  | cons h _ ih => obtain ⟨rfl, h⟩ := h; obtain ⟨rfl, ih⟩ := ih; simpa using ⟨h, ih⟩

/-! ## Calls that take all bytes -/

/-- The value that a reader gives, or the refusal Malformed. -/
abbrev orRefused {α : Type} (x : Option α) : Except Abort α := x.elim (.error .Malformed) .ok
/-- The call gave what p gives on all bytes that r has left. -/
abbrev Ended (r : bytes.Reader) (p : Reads β) (rel : α → β → Prop) (y : Res α) : Prop := Gives y (orRefused (p.all (rest r))) rel
theorem ended_err {rel : α → β → Prop} : (ok (.Err .Malformed) : Result (Res α)) ⦃ y => Ended r refuse rel y ⦄ :=
  (spec_ok _).2 rfl
theorem ended_try {f : Result (Res α × bytes.Reader)} {p : Reads β} {rel : α → β → Prop}
    (hf : f ⦃ y r₁ => Took r p rel y r₁ ⦄) {K : Res α × bytes.Reader → Result (Res γ)} {k : β → Reads δ}
    {rel' : γ → δ → Prop} (hk : ∀ v w r₁, rel v w → Inside r₁ → K (.Ok v, r₁) ⦃ y => Ended r₁ (k w) rel' y ⦄)
    (he : ∀ r₁, K (.Err .Malformed, r₁) = ok (.Err .Malformed) := by
      intro _; simp only [uncurry_apply_pair, branch_err, bind_tc_ok, try_err]) :
    (f >>= K) ⦃ y => Ended r (p >>= k) rel' y ⦄ := by
  refine spec_bind hf ?_
  rintro ⟨y, r₁⟩ ⟨h1, h2, ⟨v, w, rfl, e, h⟩ | ⟨rfl, e⟩⟩
  · refine spec_mono (hk v w r₁ h h2) fun y g => ?_
    rw [Ended, Reads.all, bind_some e]; exact g
  · rw [he, spec_ok, Ended, Reads.all, bind_none e]; rfl
theorem ended_done {rel : α → β → Prop} {v w} (h : rel v w) (i : Inside r) :
    (do let b ← bytes.Reader.done r
        if b then ok (.Ok v) else ok (.Err .Malformed) : Result (Res α)) ⦃ y => Ended r (pure w) rel y ⦄ := by
  have e : (pure w : Reads β).all (rest r) = if rest r = [] then some w else none := rfl
  rw [done_eq r i, bind_tc_ok]
  split <;> rename_i c <;> rw [decide_eq_true_eq] at c <;> rw [spec_ok, Ended, e]
  · rw [if_pos c]; exact h
  · rw [if_neg c]; rfl

end Refine.StatelessKeygen
