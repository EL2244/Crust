import MoulinUnaided.Whole.Digest.Layer
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open _root_.Common (ofCoins Two Tab lazyT avg)
open _root_.Common (Game Nothing)
variable {G : Setup} {It Pad Share Long I Q α β : Type} {R : Q → Type} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {A : Codes G It Pad Share Long}
variable {σ : Type} {B : Stack G It Pad Share Long σ R} {b b' : Book G It} {v v' : View G It} {c r : ℕ} {j : Party G}

structure Book.Le (b b' : Book G It) : Prop where
  runs : b.runs <+: b'.runs
  rid : ∀ c ρ, b.rid c = some ρ → b'.rid c = some ρ
  met : b.met ⊆ b'.met
  listed : b.listed ⊆ b'.listed
  gates : b.gates <+: b'.gates
  names : b.names ⊆ b'.names
  sent : b.sent <:+ b'.sent
  held : b.held ⊆ b'.held
theorem Book.Le.refl (b : Book G It) : b.Le b :=
  ⟨List.prefix_rfl, fun _ _ => id, .refl _, .refl _, List.prefix_rfl, .refl _, List.suffix_rfl, .refl _⟩
theorem Book.Le.trans {b'' : Book G It} (h : b.Le b') (h' : b'.Le b'') : b.Le b'' :=
  ⟨h.runs.trans h'.runs, fun c ρ e => h'.rid c ρ (h.rid c ρ e), List.Subset.trans h.met h'.met, List.Subset.trans h.listed h'.listed,
    h.gates.trans h'.gates,    List.Subset.trans h.names h'.names, h.sent.trans h'.sent, List.Subset.trans h.held h'.held⟩
theorem prefix_get {γ : Type} {l l' : List γ} (h : l <+: l') {n : ℕ} {a : γ} (e : l[n]? = some a) : l'[n]? = some a := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]
theorem Book.Le.lost (h : b.Le b') (l : b.Lost A B) : b'.Lost A B :=
  l.imp (mt fun n => n.sublist (h.runs.sublist.map _)) <| Or.imp (fun ⟨y, h1, h2⟩ => ⟨y, h.runs.subset h1, h.listed h2⟩) <|
    Or.imp (fun ⟨a, h1, a', h2, h3⟩ => ⟨a, h.held h1, a', h.held h2, h3⟩)
      fun ⟨a, h1, a', h2, h3⟩ => ⟨a, h.names h1, a', h.names h2, h3⟩
theorem echo_le (n a x L) : b.Le (b.echo A B j n a x r L).2 :=
  ⟨List.prefix_rfl, fun _ _ => id, .refl _, .refl _, List.prefix_rfl, by simp only [Book.echo]; split <;> simp, List.suffix_cons _ _,
    List.subset_cons_self _ _⟩

variable (A B b v v') in
inductive Noting (o : Option B.Out) (N : Piece) : Turn G It B.Other → Noted G It Pad Share Long → Prop
  | idle (x) : Noting o N x (.nothing, b)
  | started (j t name) : Noting o N (.start j t name) (.started, { b with runs := b.runs ++ [⟨j, t, named B t name, N⟩] })
  | first (c r ns held y d e d') (x) : o.isSome → b.sees v c = some (y, d, e) → d.2 = [] → b.sees v' c = some (y, d', some .one) →
      ns y.seat = y.nonce → b.rid c = none → d'.2 ≠ [] → Noting o N (.reply c r ns held) (b.first A B c y ns d' x)
  | next (c r ns held y d e d' e' ρ n x) : o.isSome → b.sees v c = some (y, d, e) → d.2 ≠ [] → b.sees v' c = some (y, d', e') →
      b.rid c = some ρ → Noting o N (.reply c r ns held) (Book.next A B { b with met := if e = some .one then c :: b.met else b.met }
        c y.seat n ⟨y.seat ∈ y.task.old, d', ρ, []⟩ x)
  | gated (c z ρ) : o.isSome → b.sees v c = some z → b.rid c = some ρ →
      Noting o N (.gate c) (.gated b.gates.length, { b with gates := b.gates ++ [⟨true, z.2.1, ρ, []⟩] })
  | opened (r j x y) : o.any B.padded → b.through v r j = some y → (B.wave x).isSome →
      Noting o N (.net r j x) (b.pad A B v'.waves.getLast?)
  | turned (c x) : o.any B.padded → Noting o N (.turn c x) (b.pad A B v'.waves[c]?)
  | told (r j x y e m) : b.through v r j = some y → B.wave x = none → later y.2.1.task j (v'.items r j).length = some e →
      Noting o N (.net r j x) (b.echo A B j (.inr e) (b.holds y (v'.items r j)) m r (v'.items r j))
  | offered (r j l g last y) : b.through v r j = some y →
      Noting o N (.relay r j l g last) (.nothing, { b with held := offered y (v.items r j) l g :: b.held })
  | took (r j l g last y b₂) : b.through v r j = some y → v.items r j ≠ [] →
      b₂ = { b with held := offered y (v.items r j) l g :: b.held, last := Function.update b.last y.1 last } →
      Noting o N (.relay r j l g last) (b₂.echo A B j (.inr .stored) (b₂.holds y (l.map (·.1) ++ v.items r j)) [] r
        (l.map (·.1) ++ v.items r j))
theorem of_sees {z} (h : b.sees v c = some z) : b.runs[c]? = some z.1 ∧ v.runs[c]? = some (z.1.seat, z.2) ∧ z.2.1.1 = z.1.task := by
  obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hw, h⟩ := Option.filter_eq_some_iff.1 hw
  obtain ⟨h1, h2⟩ := of_decide_eq_true h
  exact ⟨hy, by rw [hw, ← h1], h2⟩
theorem noting (o N x) : Noting A B b v v' o N x (b.note A B v v' o N x) := by
  cases x with
  | start j t name => simp only [Book.note]; split; exacts [.started .., .idle _]
  | reply c r ns held =>
    simp only [Book.note]
    rcases o with _ | o; · exact .idle _
    rcases h : b.sees v c with _ | ⟨y, d, e⟩; · exact .idle _
    rcases h' : b.sees v' c with _ | ⟨y', d', e'⟩; · exact .idle _
    cases (of_sees h).1.symm.trans (of_sees h').1
    simp only [Option.bind_some]
    split_ifs with h1 h2
    · have : e' = some .one := by
        have := h2.1
        unfold echoed at this
        split_ifs at this
        · cases (Option.filter_eq_some_iff.1 this).1
        · exact (Option.filter_eq_some_iff.1 this).1
      subst this
      exact .first _ _ _ _ _ _ _ _ _ rfl h h1 h' h2.2.1 h2.2.2.1 h2.2.2.2
    · exact .idle _
    all_goals
      rcases hr : b.rid c with _ | ρ; · exact .idle _
      have := Noting.next (A := A) (B := B) (o := some o) (N := N) c r ns held y d e d' e' ρ (echoed B y d' e') (B.said o) rfl h h1 h' hr
      simpa only [*, if_true, if_false, Option.map_some, Option.getD_some] using this
  | gate c =>
    simp only [Book.note]
    rcases o with _ | o; · exact .idle _
    rcases h : b.sees v c with _ | z
    · exact .idle _
    rcases hr : b.rid c with _ | ρ
    · exact .idle _
    exact .gated c z ρ rfl h hr
  | net r j x =>
    simp only [Book.note]
    rcases o with _ | o; · exact .idle _
    rcases h : b.through v r j with _ | y
    · exact .idle _
    simp only [Option.bind_some]
    split_ifs with h1 h2
    · exact .opened r j x y h2 h h1
    · exact .idle _
    · rcases h3 : later y.2.1.task j (v'.items r j).length with _ | e
      · exact .idle _
      · exact .told r j x y e _ h (Option.not_isSome_iff_eq_none.1 h1) h3
  | relay r j l g last =>
    simp only [Book.note]
    rcases h : b.through v r j with _ | y; · exact .idle _
    simp only [Option.elim_some]
    split_ifs with h1
    exacts [.took r j l g last y _ h h1.2 rfl, .offered r j l g last y h]
  | turn c x => simp only [Book.note]; split_ifs with h; exacts [.turned c x h, .idle _]
  | early c l g => exact .idle _
  | other y => exact .idle _
theorem pad_cases (w) : b.pad A B w = (.nothing, b) ∨ ∃ y ∈ w, ∃ g ∈ b.gates[y.2.1]?, ∃ h : g.d.1.kind matches .batch .. ∧ tally B y.2.2 < 4,
    b.pad A B w = (.wave ⟨_, h.2⟩ (Hold.chain A B { g with after := past y.2.2 }), { b with step := y }) := by
  unfold Book.pad
  rcases w with _ | y; · exact .inl rfl
  rcases hg : b.gates[y.2.1]? with _ | g; · simp [hg]
  simp only [Option.bind_some, hg]
  split_ifs with h
  exacts [.inr ⟨y, rfl, g, hg, h, rfl⟩, .inl rfl]
theorem next_cases (n a x) : b.next A B c j n a x = (.nothing, { b with held := a :: b.held }) ∨
    ∃ e, e ≠ .one ∧ c ∈ b.met ∧ b.next A B c j n a x = b.echo A B j (.inl e) a x 0 [] := by
  unfold Book.next
  rcases h : n.filter fun n => n ≠ .one ∧ c ∈ b.met with _ | e
  · exact .inl (by rw [h]; rfl)
  · have := of_decide_eq_true (Option.filter_eq_some_iff.1 h).2
    exact .inr ⟨e, this.1, this.2, by rw [h]; rfl⟩
theorem Noting.le {o N x n} (h : Noting A B b v v' o N x n) : b.Le n.2 := by
  have pad (w) : b.Le (b.pad A B w).2 := by
    rcases pad_cases (A := A) (B := B) (b := b) w with e | ⟨_, _, _, _, _, e⟩ <;> rw [e] <;> exact { Book.Le.refl b with }
  cases h with
  | idle => exact .refl _
  | started => exact { Book.Le.refl b with runs := List.prefix_append _ _ }
  | first c r ns held y d e d' x _ _ _ _ _ h _ =>
    refine Book.Le.trans ?_ (echo_le ..)
    refine { Book.Le.refl b with rid := fun c' ρ e => ?_, listed := List.subset_append_right _ _ }
    exact (Function.update_of_ne (fun e' => by rw [e', h] at e; cases e) _ _).trans e
  | next c r ns held y d e d' e' ρ n x =>
    have : b.Le { b with met := if e = some .one then c :: b.met else b.met } :=
      { Book.Le.refl b with met := by dsimp only; split <;> simp }
    rcases next_cases (A := A) (B := B) n _ x with e | ⟨_, _, _, e⟩ <;> rw [e]
    exacts [this.trans { Book.Le.refl _ with held := List.subset_cons_self _ _ }, this.trans (echo_le ..)]
  | gated => exact { Book.Le.refl b with gates := List.prefix_append _ _ }
  | opened | turned => exact pad _
  | told => exact echo_le ..
  | offered => exact { Book.Le.refl b with held := List.subset_cons_self _ _ }
  | took _ _ _ _ _ _ _ _ _ e => subst e; refine Book.Le.trans ?_ (echo_le ..); exact { Book.Le.refl b with held := List.subset_cons_self _ _ }
end MoulinUnaided.Whole.DigestLayer
