import Common.Hops.Proof.SolveWeigh
/-! # A layer that reads its data is a built reduction -/
noncomputable section
namespace Common.Hop.Made
open Classical Quantum
variable {I Q α I' Q' α' T : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o : Q → Bool} {o' : Q' → Bool}
  {data : L.σ → T} {ans : T → (x : Q) → Prog (Q' ⊕ L.Z) (Two R' L.V) (R x)} {c : ℕ → ℕ}

theorem spends_up {G β : Type} {RG : G → Type} {a : G → Bool} {p : Prog G RG β} {w n : ℕ} {P : β → Prop}
    {P' : β → ℕ → Prop} (u : Law.Spends a p w fun y _ => P y) (l : w ≤ n) (i : ∀ y m, P y → n - w ≤ m → P' y m) :
    Law.Spends a p n P' := spends_more u l fun y m m' h e => i y m' h (by omega)
theorem yields_of_spends {G β : Type} {RG : G → Type} {a : G → Bool} {p : Prog G RG β} {w : ℕ} {P : β → Prop}
    (u : Law.Spends a p w fun y _ => P y) : Yields p P := by
  induction p generalizing w with
  | ret y => exact u
  | draw q f ih => exact fun b hb => ih b (u b hb)
  | ask y f ih => exact yields_ask.2 fun r => ih r (u.2 r)
theorem counted_wrap {fits : T → Prop} {Inv : L.σ → Prop} {w N : ℕ} (i : I') (hf : ∀ s, Inv s → fits (data s))
    (st : L.Steps o (Sum.elim o' fun _ => true) Inv w) {A : I → Prog Q R α} (hA : Sends o A N) :
    (L.wrap fits ans data i).Counted o o' A (w * (N + 2)) := by
  refine spends_up (st.first i) (by nlinarith) fun y m hy l => (own_iff (L.wrap fits ans data i)).2 ?_
  refine owns_of_calls (m := (!o ·)) (j := w) (d := w) Inv hf (fun x s hs hx => ⟨?_, ?_⟩)
    (fun a s n hs l => ⟨hf s hs, Law.calls_mono (st.last a s hs) l⟩) hy (hA y.1) (by rw [Nat.mul_add] at l; omega)
  · simp only [hx, Bool.not_false, Bool.toNat_true, Nat.mul_one]
    exact Law.calls_iff.2 ((st.host x s hx hs).imp fun _ _ _ => trivial)
  · exact yields_of_spends (st.host x s hx hs)
theorem ok_wrap (u : L.Reads o o' data ans c) (fits : T → Prop) (i : I') : (L.wrap fits ans data i).Ok o o' (c 1) :=
  fun s x hx => ⟨u.host s x hx, weigh_plain (u.weigh _ x 1 hx)⟩
theorem reads_comp {I'' Q'' α'' T' : Type} {R'' : Q'' → Type} {L' : Layer I' R' α' I'' R'' α''} {o'' : Q'' → Bool}
    {data' : L'.σ → T'} {ans' c'} (u : L.Reads o o' data ans c) (v : L'.Reads o' o'' data' ans' c') :
    (L.comp L').Reads o o'' (fun s => (data s.1, data' s.2)) (fun t x => (ans t.1 x).via (readsBoth ans' t.2))
      fun k => c (c' k) := by
  refine ⟨fun s x hx => ?_, fun t x k hx => weigh_both (fun y hy => v.weigh _ y k hy) (u.weigh _ x _ hx)⟩
  refine Runs.nest_marked (u.host s.1 x hx) (Just.serve (b := Sum.elim o' fun _ => true) ?_ (weigh_just (u.weigh _ x 0 hx)))
  rintro (y | z) hy
  · exact (congrArg right (v.host s.2 y hy)).trans (right_map ..)
  · rfl
theorem solves : Solves := fun _ _ _ _ _ _ _ _ _ L _ _ data ans _ u =>
  ⟨fun x s hx => ⟨_, u.host s x hx, fun k => u.weigh _ x k hx⟩, fun _ _ _ _ _ _ _ _ _ _ v => reads_comp u v,
    fun fits _ _ _ i hf st => ⟨⟨L.wrap fits ans data i, ok_wrap u fits i,
      fun _ => ⟨fun _ _ _ => rfl, fun hA => counted_wrap i hf st hA⟩⟩, fun A q d h hA hN => by
      have b := builds _ _ _ _ _ _ _ _ (L.wrap fits ans data i) A A.shadow _ _ 1 _ q d h (ok_wrap u fits i) hA fun _ => .refl _
      rw [Nat.one_mul] at b
      exact ⟨b.1, b.2.1, counted_wrap i hf st hN, b.2.2.2 _ (counted_wrap i hf st hN)⟩⟩⟩
end Common.Hop.Made
