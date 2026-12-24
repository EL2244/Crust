import ExactSeeds.Robust.Proof.StepReplyPassRows
/-! A pass of a check meets the rule of the ideal engine. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup.Taking
open Classical Finset Function Common Engine Relation
variable {X : Setup} {μ : X.G.Streams} {m : X.Mem} {st st' st₁ st₁' : X.St} {s : X.Party} {L : X.BoxLog} {T T' : X.Tb} {x : X.G.Log}
  {W : VaultLog X.G} {p : X.Pub} {pend : X.Pend} {u v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {i j : X.G.H} {n a g : ℕ}
  {k : Check} {r : Request X.Γ} {au : Bool}

theorem allows (o : Order p pend) (t : Tied μ p s L x W) (h : Cleared p u) : Allows p.st u := by
  intro r k a g key su
  obtain ⟨hu, tight⟩ := h ⟨k, a, g, su⟩
  have gu := Leads.grown hu.1
  obtain z | ⟨v, lv, stp⟩ := Leads.back hu.1
  · exact ((gu.first z).not_reveals ⟨k, a, g, su⟩).elim
  have gv := Leads.grown lv
  have av : X.After v u := .single (Pass.follows stp)
  have kv := Pass.key_back av key
  have q := before_reveal gv (Pass.follows stp) su
  have su' := (gu.step key).symm.trans su
  have sh := shape_of su' rfl
  obtain ⟨w₁, s₁, φ₁, s₂, φ₂, rest, ev, -, lt, z₁, -⟩ := id sh
  have act : u.Active a := by
    obtain ⟨l, tk⟩ := Pass.task_of key
    refine ⟨r, l, tk, lt, fun φ b => ?_⟩
    simp only [ev, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Reply.marks.injEq] at b
    exact b ▸ z₁
  have hv := o.whole_back hu lv (.single stp)
  obtain ⟨e, y, tk, -, rfl⟩ := stp
  have F : Pass.Fixed p v r k a := ⟨hv, kv, q, next_g.2 ▸ tight, Pass.active av act, lt⟩
  have vw := Pass.reveal_view kv (by simp [q]) su
  have sent := o.sent hu key
  generalize v.said X.t e = last at vw
  generalize (X.next v e y).view = U at *
  subst vw
  have len : 4 ≤ v.view.length := by simpa using sh.length
  have get {n} (b : n < v.view.length) : v.view[n]? = (v.view ++ [last])[n]? := (List.getElem?_append_left b).symm
  have take {n} (b : n ≤ v.view.length) : v.view.take n = (v.view ++ [last]).take n := (List.take_append_of_le_length b).symm
  have at₃ : stepAt (hintOf X.H X.pk) r (v.view.take 3) = .shift true := by rw [take (by omega)]; exact sh.shift
  have at₄ : stepAt (hintOf X.H X.pk) r (v.view.take 4) = .mark true := by rw [take len]; exact sh.mark
  have four (hk : k = .first ∨ k = .early) : ∀ n < 4, Row p.st r (v.view ++ [last]) a (X.topOf (r.name a) p.st.values) n := by
    have short (z) : Covers (σ := X.Γ.σ) r.short k .short z := by rcases hk with rfl | rfl <;> trivial
    intro n b
    refine Pass.row_append (by omega) ?_
    interval_cases n
    · exact Pass.row_top o t F (by rw [get (by omega), ev]; rfl) fun _ _ => by rcases hk with rfl | rfl <;> trivial
    · exact Pass.row_shift o t F false (by rw [get (by simp; omega), ev]; rfl) (by rw [take (by simp; omega), ev]; rfl) short
    · exact Pass.row_mark o t F false (by rw [get (by simp; omega), ev]; rfl) (by rw [take (by simp; omega), ev]; rfl)
        fun z b => by rcases hk with rfl | rfl <;> simp_all [Covers, OnSide]
    · exact Pass.row_shift o t F true (by rw [get (by simp; omega), ev]; rfl) at₃ short
  have fifth (b : 4 < v.view.length) (cov : ∀ z : Shares.Seat X.Γ.σ, OnSide true z.1 → Covers r.short k .two (.mark z)) :
      Row p.st r (v.view ++ [last]) a (X.topOf (r.name a) p.st.values) 4 :=
    Pass.row_append b (Pass.row_mark o t F true (φ := φ₂) ((get b).trans (by rw [ev]; rfl)) at₄ cov)
  have five (nk : k ≠ .early) : stepAt (hintOf X.H X.pk) r v.view = .commit k a g ∧ 4 < v.view.length := by
    obtain ⟨l, el, sl⟩ := step_reveal su' nk
    obtain ⟨rfl, -⟩ := List.append_inj' el rfl
    have sl := stepAt_of (List.prefix_append _ _) sl nofun
    exact ⟨sl, (shape_of sl rfl).length⟩
  refine ⟨sent, ?_⟩
  cases k with
  | first =>
    intro n b
    rcases Nat.lt_succ_iff_lt_or_eq.1 b with b | rfl
    exacts [four (.inl rfl) n b, fifth (five nofun).2 fun _ _ => trivial]
  | early =>
    have l₄ : v.view.length = 4 := by simpa using (step_early_short su').2
    rw [List.take_of_length_le l₄.le] at at₄
    refine ⟨four (.inr rfl), ?_⟩
    rw [List.take_left' l₄]
    exact ⟨_, t.mark v r a true hv kv ((gv.step kv).trans at₄) F.act⟩
  | second =>
    refine ⟨?_, fun c => fifth (five nofun).2 fun z b => by simp_all [Covers, OnSide]⟩
    obtain ⟨l, V, w, el, sl, -, hd, -⟩ := step_second su'
    have sl := stepAt_of (el ▸ List.prefix_append _ _) sl nofun
    rw [el, row_low]
    exact Pass.low_row o t F (List.append_inj' (el.trans (by simp : _ = l ++ [.low V] ++ [.tick])) rfl).1
      ((gv.step kv).trans (five nofun).1) sl hd
  | third =>
    obtain ⟨l, V, V', w, el, -, -, -, sl, -⟩ := step_third su'
    have sl := stepAt_of (el ▸ (by simp : l ++ [.low V, .tick, .pass] <+: l ++ [.low V, .tick, .pass, .band V', .tick])) sl nofun
    have el' : v.view ++ [last] = l ++ [.low V, .tick, .pass] ++ [.band V', .tick] := el.trans (by simp)
    change Row _ _ _ _ _ _
    rw [el', row_band]
    exact Pass.band_row o t F (List.append_inj' (el.trans (by simp : _ = l ++ [.low V, .tick, .pass] ++ [.band V'] ++ [.tick])) rfl).1 sl
end ExactSeeds.Robust.Proof.Setup.Taking
