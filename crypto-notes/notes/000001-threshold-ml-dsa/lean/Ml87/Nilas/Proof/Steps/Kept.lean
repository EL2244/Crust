import Ml87.Nilas.Proof.Steps.Cells
-- A copy of `Nilas.Proof.Steps.Kept` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Each move of `Nilas.toCore` keeps the count of written cells -/
noncomputable section
namespace Nilas.Steps
open Common ShortLived Classical Function Nilas.Plan
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {sS : ℕ → Prop} {sN : ℕ → ℕ → Prop}

/-- The invariant between moves, where only what was shown counts as shown. -/
abbrev Kept (U : ℕ) (d : Desk P I) : Prop := Cells U (fun _ => False) (fun _ _ => False) d
theorem Cells.congr {d d' : Desk P I} (h : Cells U sS sN d) (e1 : d'.g.runs = d.g.runs) (e2 : d'.g.corrupt = d.g.corrupt)
    (e3 : d.g.next ≤ d'.g.next) (e4 : d'.g.keys = d.g.keys) (e5 : d'.shareCells = d.shareCells)
    (e6 : d'.nonceCells = d.nonceCells) : Cells U sS sN d' :=
  ⟨fun ℓ r e => let ⟨a, b, c⟩ := h.runs ℓ r (e1 ▸ e); ⟨a, b.trans_le e3, e4 ▸ c⟩, by rw [e1, e2, e5]; exact h.share,
    by rw [e1, e2, e6]; exact h.nonce⟩
/-- A new run, at the next number. -/
theorem Cells.made {d d' : Desk P I} (h : Cells U sS sN d) {r : Run I.PK P.b} (hU : d.g.next < U) (hr : Sound P r)
    (hk : (d.g.keys[r.p]?).isSome) (e : d'.g = { d.g with runs := update d.g.runs d.g.next (some r), next := d.g.next + 1 })
    (e5 : d'.shareCells = d.shareCells) (e6 : d'.nonceCells = d.nonceCells) : Cells U sS sN d' := by
  have old {m q} (eq : d.g.runs m = some q) : d'.g.runs m = some q := by
    rw [e]; exact (update_of_ne (h.runs m q eq).2.1.ne ..).trans eq
  refine ⟨fun ℓ q eq => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [e] at eq ⊢
    by_cases c : ℓ = d.g.next
    · subst c; obtain rfl : r = q := by simpa using eq
      exact ⟨hU, Nat.lt_succ_self _, hr, hk⟩
    · obtain ⟨h1, h2, h3⟩ := h.runs ℓ q ((update_of_ne c ..).symm.trans eq)
      exact ⟨h1, Nat.lt_succ_of_lt h2, h3⟩
  · obtain ⟨m, q, eq, k, c⟩ := h.share x (e5 ▸ hx)
    exact ⟨m, q, old eq, k, by rw [e]; exact c⟩
  · obtain ⟨m, q, o, eq, eo, h1, h2, h3⟩ := h.nonce x (e6 ▸ hx)
    exact ⟨m, q, o, old eq, eo, h1, h2, by rw [e]; exact h3⟩
theorem generic_corrupt (a : Rho × Mat) (p : ℕ) (d : Desk P I) :
    Leaves (fun y => (d.g.keys[p]?).isSome → p ∈ y.2.g.corrupt) (generic P I a (.corrupt p) d) := by
  refine Leaves.map _ (Nilas.leaves_via ?_ _)
  simp only [host]
  split
  · exact fun _ => List.mem_cons_self ..
  · rename_i e; exact fun h => by simp [e] at h
/-- A corruption shows the runs of its party one by one, and then the party is corrupt. -/
theorem kept_corrupt {d : Desk P I} (h : Kept U d) (a : Rho × Mat) (p : ℕ) (runs : List ℕ) (nd : runs.Nodup)
    (of : ∀ m ∈ runs, p ∉ d.g.corrupt ∧ ∃ r, d.g.runs m = some r ∧ r.p = p) :
    Leaves (fun y => Kept U y.2) (runs.foldlM (showRun P I a) d >>= generic P I a (.corrupt p)) := by
  let Of : Desk P I → ℕ → Prop := fun d' m => ∃ r, d'.g.runs m = some r ∧ r.p = p
  have keep {d' d'' : Desk P I} {ℓ m : ℕ} (s : Same d' d'' ℓ) (o : Of d' m) : Of d'' m := by
    obtain ⟨r, e, q⟩ := o
    by_cases c : m = ℓ
    · subst c; obtain ⟨r', e', q', -⟩ := s.run r e; exact ⟨r', e', q'.trans q⟩
    · exact ⟨r, (s.others m c).trans e, q⟩
  let Inv : List ℕ → Desk P I → Prop := fun rest d' => rest.Nodup ∧ (∀ m ∈ rest, p ∉ d'.g.corrupt ∧ Of d' m) ∧
    ∃ (sS : ℕ → Prop) (sN : ℕ → ℕ → Prop), Cells U sS sN d' ∧ (∀ m, (sS m ∨ ∃ j, sN m j) → Of d' m ∧ m ∉ rest)
  refine Leaves.bind (leaves_foldlM _ Inv (fun ℓ rest d' hI => ?_) runs d ⟨nd, of, _, _, h, fun m c => by simp at c⟩)
    fun d' hd' => ?_
  · obtain ⟨nd', of', sS, sN, h', sh⟩ := hI
    obtain ⟨np, r, er, rp⟩ := of' ℓ (List.mem_cons_self ..)
    have fresh : ¬ (sS ℓ ∨ ∃ j, sN ℓ j) := fun c => (sh ℓ c).2 (List.mem_cons_self ..)
    refine (h'.showRun a ℓ p np (fun r' e => by rw [er] at e; exact Option.some.inj e ▸ rp) (fun c => fresh (.inl c))
      fun j c => fresh (.inr ⟨j, c⟩)).mono fun d'' ⟨sS', sN', h'', hS, hN, same⟩ =>
      ⟨(List.nodup_cons.1 nd').2, fun m hm => ?_, sS', sN', h'', fun m c => ?_⟩
    · exact ⟨same.corrupt ▸ np, keep same (of' m (List.mem_cons_of_mem _ hm)).2⟩
    · have : (sS m ∨ ∃ j, sN m j) ∨ m = ℓ := by
        rcases c with c | ⟨j, c⟩
        · exact (hS m c).imp_left .inl
        · exact (hN m j c).imp_left fun c => .inr ⟨j, c⟩
      rcases this with c | rfl
      · exact ⟨keep same (sh m c).1, fun hm => (sh m c).2 (List.mem_cons_of_mem _ hm)⟩
      · exact ⟨keep same ⟨r, er, rp⟩, (List.nodup_cons.1 nd').1⟩
  · obtain ⟨-, -, sS, sN, h', sh⟩ := hd'
    refine (leaves_and (leaves_and (h'.generic a (.corrupt p) trivial) (generic_corrupt a p d'))
      (X := _) (Y := fun y => Rises P d'.g y.2.g) (Leaves.map _ (Nilas.leaves_via (grows_host a (.corrupt p) trivial d'.g) _))).mono
      fun y ⟨⟨h'', hp⟩, gr⟩ => ?_
    have corrupt (m r) (c : sS m ∨ ∃ j, sN m j) (e : y.2.g.runs m = some r) : r.p ∈ y.2.g.corrupt := by
      obtain ⟨q, eq, qp⟩ := (sh m c).1
      obtain ⟨q', eq', st⟩ := gr.runs m q eq
      obtain rfl : q' = r := Option.some.inj (eq'.symm.trans e)
      rw [st.p, qp]
      exact hp (qp ▸ (h'.runs m q eq).2.2.2)
    exact h''.absorb (fun m r c => corrupt m r (.inl c)) fun m j r c => corrupt m r (.inr ⟨j, c⟩)
theorem kept_coreHost {d : Desk P I} (h : Kept U d) (u : ℕ) (a : Rho × Mat) (x : Move P I) :
    Leaves (fun y => Kept U y.2) (coreHost P I U u a x d) := by
  cases x with
  | point x => exact h.generic a _ trivial
  | offer p L i =>
    unfold coreHost; dsimp only; split
    · rename_i k ek
      refine leaves_ite (fun _ => leaves_seq _ fun hL => leaves_ite
        (fun _ => h.congr rfl rfl (Nat.le_succ _) rfl rfl rfl) fun hU => ?_) fun _ => h
      refine leaves_ite (fun _ => ?_) fun _ => ?_ <;>
        exact leaves_seq _ fun s => leaves_seq _ fun v => h.made (not_le.1 hU)
          ⟨Nat.zero_le _, by simp [live], fun _ _ => rfl, fun _ => rfl⟩ (by simp [ek]) rfl rfl rfl
    · exact h
  | «open» ℓ S ds salt sum τ =>
    unfold coreHost; dsimp only; split
    · rename_i r er
      refine leaves_ite (fun _ => h) fun hc => Leaves.bind (leaves_and (Nilas.leaves_via (step_open S ds salt sum τ r) _)
        (Nilas.leaves_via (open_ok S ds salt sum τ r) _)) fun y hy => ?_
      split
      · rename_i s0 o e1 e2
        have key (t) := h.showShare er (by simp [hy.2 s0 e1, hc]) hy.1 (fun _ c => c) (.inl (by simp [e2])) t
        exact leaves_ite (fun _ => leaves_seq _ fun t => Leaves.map _ (key t)) fun _ =>
          leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun t => Leaves.map _ (key t)
      · exact h.put er hy.1
    · exact h
  | commit ℓ =>
    unfold coreHost; dsimp only; split
    · rename_i r er
      refine leaves_ite (fun _ => h) fun _ => ?_
      split
      · rename_i o eo
        refine leaves_ite (fun hm => ?_) fun _ => h
        refine leaves_ite (fun _ => ?_) fun _ => ?_ <;>
          exact leaves_seq _ fun y => leaves_seq _ fun v =>
            (h.put er (step_commit hm (by simp [eo]) _)).congr rfl rfl le_rfl rfl rfl rfl
      · exact h
    · exact h
  | reveal ℓ n salt ds sum ctx M =>
    unfold coreHost; dsimp only; split
    · rename_i r er
      refine leaves_ite (fun _ => h) fun hc => Leaves.bind (leaves_and
        (Nilas.leaves_via (step_reveal a n salt ds sum ctx M r) _)
        (Nilas.leaves_via (reveal_ok a n salt ds sum ctx M r) _)) fun y hy => ?_
      split
      · rename_i s0 o s op cm β e1 e2 e3
        obtain ⟨e, β', ek, hb, ey⟩ := hy.2 s0 e1
        have agree : y.2.h = r.h ∧ y.2.i = r.i ∧ y.2.op = r.op ∧ y.2.p = r.p ∧ y.2.opened = r.opened ∧
            y.2.made = r.made ∧ y.2.spent = r.spent ∧ ∀ j ≠ n, y.2.nonces j = r.nonces j := by
          rw [ey]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j c => update_of_ne c ..⟩
        have key (t d' hd) := h.showNonce er (agree.2.2.2.2.1 ▸ e2) ek hb (by simp [hc]) agree e3 (fun _ _ c => c)
          (.inl rfl) t d' hd
        exact leaves_ite (fun _ => leaves_seq _ fun t => Leaves.map _ (key t _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)) fun _ =>
          leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun t =>
            Leaves.map _ (key t _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      · exact h.put er hy.1
    · exact h
  | answer ℓ n ops =>
    unfold coreHost
    refine Leaves.bind (h.generic a _ trivial) fun y hy => ?_
    split
    · exact leaves_ite (fun _ => hy) fun _ => leaves_seq _ fun _ => hy
    · exact hy
  | corrupt p =>
    exact kept_corrupt h a p _ (List.nodup_range.filter _) fun m hm => of_decide_eq_true (List.mem_filter.1 hm).2
  | finish ℓ ops => exact h.generic a _ trivial
  | other p ctx M => exact h.generic a _ trivial
end Nilas.Steps
