import RobustTables.Witness.Names.OpensFacts

/-! # The bodies open beside true terms -/
noncomputable section
namespace RobustTables.Witness.Names
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Sound Sound.Release Bodies
open MoulinCores (Chal Valid)

/-- Beside true terms toward the seeds no dispute starts, and the test of the verifier is made on the points as they were sent. -/
theorem opensTrue : OpensTrue := by
  intro p X C C' Q ε key g t fine ht l e toss D m n
  induction n with
  | zero =>
    intro w u r u' _ set walk st hn sm tw bv h
    obtain ⟨rfl, rfl⟩ : r = .ok (.inl w) ∧ u' = u := h
    exact ⟨st, rfl⟩
  | succ n ih =>
    intro w u r u' el set walk st hn sm tw bv h
    subst el
    have ch : Chained C C' g w u.2.2.1.desk := fun j hj => st.chained j (by rw [sdiff_empty]; exact (mem_sdiff.1 hj).1)
    have a : Near C C' key g t u toss D m w := ⟨⟨set, walk, ch, by omega, sm, bv⟩, st, tw⟩
    have tot {j} (hj : j ∈ w.view.list.signers) : total g m w j =
        seedOf C' g u.2.2.1.desk w.view (.ofNat 16 w.height) j (decide (PassesAt u.2.2.2 w.view w.height)) := by simpa [ht] using a.total_eq fine hj
    have hk : u.2.2.1.desk.book.key ≠ none := by rw [set.key]; nofun
    obtain ⟨j₀, hj₀⟩ : (w.view.list.signers \ C').Nonempty := card_pos.1 ((Nat.zero_le _).trans_lt (fine.outside walk.form.card.ge).1)
    have out₀ := (mem_sdiff.1 hj₀).2
    have hon₀ : j₀ ∈ w.view.list.signers \ C := mem_sdiff.2 ⟨(mem_sdiff.1 hj₀).1, fun c => out₀ (fine.sub c)⟩
    rw [List.range'_succ, release'] at h
    replace h := bind_does.1 h; obtain ⟨b, u₁, h₁, h⟩ := h
    obtain ⟨rfl, rfl⟩ := runs_streams (y := fun j => g.stream (.body w.view (.ofNat 16 w.height) j (w.chain j)))
      (fun j a t h => runs_hash (z := .body w.view (.ofNat 16 w.height) j (w.chain j)) h) h₁
    dsimp only at h
    replace h := bind_does.1 h; obtain ⟨no, u₂, h₂, h⟩ := h
    obtain ⟨rfl, hno, gno⟩ := runs_met h₂
    replace h := bind_does.1 h; obtain ⟨yes, u₃, h₃, h⟩ := h
    obtain ⟨rfl, hyes, gyes⟩ := runs_met h₃
    replace hno : no = {j ∈ w.view.list.signers |
      g.tag w.view (.ofNat 16 w.height) j (.seed false (total g m w j)) = (m j).2.2 (.ofNat 16 w.height) false} := hno
    replace hyes : yes = {j ∈ w.view.list.signers |
      g.tag w.view (.ofNat 16 w.height) j (.seed true (total g m w j)) = (m j).2.2 (.ofNat 16 w.height) true} := hyes
    have inNo {j} (hj : j ∈ w.view.list.signers \ C) (h : j ∈ no) := a.toAt.seed fine hj (gno j) (by rw [hno] at h; exact (mem_filter.1 h).2)
    have inYes {j} (hj : j ∈ w.view.list.signers \ C) (h : j ∈ yes) := a.toAt.seed fine hj (gyes j) (by rw [hyes] at h; exact (mem_filter.1 h).2)
    replace h := path_run_ite.1 h; rcases h with ⟨c, h⟩ | ⟨cn, h⟩
    · obtain ⟨x, y, k, pk, -, -, pass, P⟩ := (inNo hon₀ (c ▸ (mem_sdiff.1 hon₀).1)).2 out₀
      have rej {j} (hj : j ∈ w.view.list.signers) : total g m w j = seedOf C' g u₃.2.2.1.desk w.view (.ofNat 16 w.height) j false := by
        rw [tot hj, decide_eq_false (by simpa using P)]
      obtain ⟨w1, -⟩ := a.toAt.next paddedStep ⟨x, y, k, pk, by simpa using pass⟩ fun j hj => rej (mem_sdiff.1 hj).1
      have hn' : w.height + 1 + n = done w.view := by omega
      have s1 : Straight C C' key g t { opened g m w with chain := fun j => ((w.chain j).1, (w.chain j).2.1, (w.chain j).2.2 ++ [total g m w j]) } u₃ := by
        refine ⟨st.zero, fun j hj => ?_, fun j hj => ?_, st.recalls, .inl ht⟩
        · refine (a.opens_succ (mem_inter.1 hj).1).trans ?_
          simp only [ht, ite_self]
          exact (congrArg _ (by rw [show (fun _ : p.Party => (0 : X.R.K)) = 0 from rfl, Pi.single_zero]; rfl)).trans (add_zero _)
        · have := a.lt
          rw [sdiff_empty] at hj
          refine (if_neg (by show ¬ done w.view = 0; omega)).mpr ?_
          show (_, _, _) = chainAt C' g _ w.view (w.height + 1) j
          rw [chainAt_succ, ← a.chainAll hj, rej hj]
      have step := fun k₁ k₂ k₃ k₄ k₅ => ih _ u₃ r u' (by exact rfl) k₁ w1 s1 k₂ k₃ k₄ k₅
      exact step set hn' sm tw bv h
    replace h := path_run_ite.1 h; rcases h with ⟨c, h⟩ | ⟨cy, h⟩
    · obtain ⟨x, y, k, pk, sh, hc, pass, P⟩ := (inYes hon₀ (c ▸ (mem_sdiff.1 hon₀).1)).2 out₀
      have acc {j} (hj : j ∈ w.view.list.signers) : total g m w j = seedOf C' g u₃.2.2.1.desk w.view (.ofNat 16 w.height) j true := by
        rw [tot hj, decide_eq_true (P.2 rfl)]
      replace h := bind_does.1 h; obtain ⟨lock, u₄, h₄, h⟩ := h
      obtain ⟨rfl, rfl⟩ := runs_streams (y := fun j => g.stream (.lock w.view (.ofNat 16 w.height) j (total g m w j)))
        (fun j a t h => runs_hash (z := .lock w.view (.ofNat 16 w.height) j (total g m w j)) h) h₄
      replace h := bind_does.1 h; obtain ⟨σ, u₅, h₅, h⟩ := h
      obtain ⟨q₅, hσ⟩ := runs_assembled hk pk.1 sh pk.2.2 h₅
      have s₅ := (set.runs keeps keepsNet fine h₅).1
      have b₅ := q₅.beside w.view.list
      have pos := position_eq pk.1
      have pts {j} (hj : j ∈ w.view.list.signers) : (m j).1.2 (.ofNat 16 w.height) -
          (g.stream (.body w.view (.ofNat 16 w.height) j (w.chain j)) : (p.Party → X.R.K) × Vec 5 Fq).2 - (g.stream (.lock w.view (.ofNat 16 w.height) j (total g m w j)) : Vec 5 Fq) =
          (u₄.2.2.1.desk.setting w.chals).response C' w.view (values key u₄.2.2.2) (Fin.ofNat 16 w.height) j + if j ∈ C then t.point w.view.list.signers j else 0 := by
        rw [(a.sends hj).2.1, acc hj]; abel
      have eσ : σ = shifted C key t g.hash u₄.2.2.2 w.view.list e x y k := by
        have d := (decodes p X ε C' (u₄.2.2.1.desk.at' none) (u₄.2.2.1.desk.at' (some (.attempt x.attempt))) (modq key.2.1) (u₄.2.2.2.nonces x.attempt).mask
          (chalAt g.hash key w.view.list x y k) fine.ok fine.card).1 _ walk.form.card
        rw [← modq_scale] at d
        have same : (u₄.2.2.1.desk.setting w.chals).response C' w.view (values key u₄.2.2.2) (Fin.ofNat 16 w.height) =
            response C' (u₄.2.2.1.desk.at' none) (u₄.2.2.1.desk.at' (some (.attempt x.attempt))) (modq key.2.1) (u₄.2.2.2.nonces x.attempt).mask
              (chalAt g.hash key w.view.list x y k) := by
          funext j
          simp only [Setting.response, Setting.attempt, Desk.setting, values, a.toAt.val, pos, hc]
        rw [hσ, decode_congr fun j hj => pts hj, decode_add, same, d]
        rfl
      replace h := bind_does.1 h; obtain ⟨τ, u₆, h₆, h⟩ := h
      obtain ⟨rfl, hτ⟩ := runs_accepted h₆
      replace h := path_run_ite.1 h; rcases h with ⟨ct, h⟩ | ⟨ct, h⟩
      · replace h := bind_works.1 h; rcases h with ⟨x, h₇, -⟩ | ⟨_, u₇, h₇, h⟩
        · obtain ⟨_, -, e⟩ := runs_orders.1 h₇; cases e
        replace h := path_run_pure.1 h; obtain ⟨rfl, rfl⟩ := h
        obtain ⟨_, h₇, -⟩ := runs_orders.1 h₇
        obtain ⟨b₇, -⟩ := (closes p X C C' Q ε key g _ fine).1 w.view w.chals (.ofNat 16 w.height) (total g m w) u₆ u' s₅ walk.form (q₅.held ▸ walk.opened)
          a.toAt.released.2 a.toAt.le (q₅.held ▸ fun j hj => acc (mem_sdiff.1 hj).1) (by rw [a.toAt.val]; exact h₇)
        have kp := (b₅.trans b₇).kept w.view.list
        exact ⟨_, rfl, x, y, k, kp.picked pk, eσ.trans (shifted_kept kp pk).symm⟩
      · replace h := path_run_lift_bind.1 h; obtain ⟨o, u₇, h₇, h⟩ := h
        obtain ⟨b₇, -⟩ := rescues p X C C' Q ε key g _ fine w.view w.chals (.ofNat 16 w.height) (total g m w)
          (fun j => (m j).1.2 (.ofNat 16 w.height) - (g.stream (.body w.view (.ofNat 16 w.height) j (w.chain j)) : (p.Party → X.R.K) × Vec 5 Fq).2 -
            (g.stream (.lock w.view (.ofNat 16 w.height) j (total g m w j)) : Vec 5 Fq)) u₆ o u₇ s₅ walk.form (q₅.held ▸ walk.laid) walk.within
          (q₅.fixed ▸ walk.fixed) (q₅.held ▸ walk.holding) (q₅.held ▸ walk.opened) a.toAt.released (bv _ a.toAt.released) a.toAt.le
          (fun j hj => ⟨q₅.held ▸ acc (mem_sdiff.1 hj).1, by rw [q₅.held, b₅.values, pts (mem_sdiff.1 hj).1, if_neg (mem_sdiff.1 hj).2, add_zero]⟩)
          (by rw [a.toAt.val]; exact h₇)
        have b := b₅.trans b₇
        rcases o with _ | ⟨x', z⟩
        · replace h := path_run_pure.1 h; obtain ⟨rfl, rfl⟩ := h
          exact ⟨_, rfl, trivial⟩
        · replace h := bind_does.1 h; obtain ⟨σ', u₈, h₈, h⟩ := h
          replace h := path_run_pure.1 h; obtain ⟨rfl, rfl⟩ := h
          obtain ⟨q₈, -⟩ := runs_assembled (by rw [b.key]; exact hk) pk.1 ((b.kept w.view.list).2.2 _ _ sh) pk.2.2 h₈
          have kp := (b.trans (q₈.beside _)).kept w.view.list
          exact ⟨_, rfl, x, y, k, kp.picked pk, fun v => ct (hτ.2 (by rw [eσ, ← shifted_kept kp pk]; exact v))⟩
    · exfalso
      by_cases P : PassesAt u₃.2.2.2 w.view w.height
      · exact cy (hyes ▸ filter_true_of_mem fun j hj => by rw [(a.sends hj).2.2, tot hj, decide_eq_true P])
      · exact cn (hno ▸ filter_true_of_mem fun j hj => by rw [(a.sends hj).2.2, tot hj, decide_eq_false P])

end RobustTables.Witness.Names
