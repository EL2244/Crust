import RobustTables.Proof.After.Trail

/-! # After the message: what was sent keeps its form while the record grows -/
noncomputable section
namespace RobustTables.After
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
open MoulinTables.Wire.Ends (Names Steps)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {key : Key} {γ : Wires X} {α : Lates X} {W W' : Desk X.R} {V V' : Vault p}

theorem Grows.refl (W : Desk X.R) (V : Vault p) : Grows W V W V :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, subset_rfl, fun _ _ e => e⟩
/-- Only the marks and lists of the book change. -/
theorem Grows.leave (W : Desk X.R) (V : Vault p) (j n keep) : Grows W V { W with book := W.book.leave j n keep } V := by
  refine ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, subset_rfl, fun l y e => ?_⟩
  show (W.book.leave j n keep).mark l y ≠ none
  rw [Book.leave_mark]; simp only [Book.In]; grind
theorem Grows.shown (W : Desk X.R) (V : Vault p) (j n i k) : Grows W V { W with book := (shown C' γ W j n i k).2 } V := by
  unfold After.shown
  split
  · split_ifs
    · dsimp only [reclaimed]
      split_ifs
      exacts [.refl W V, .leave W V _ _ _]
    · exact .refl W V
  · exact .refl W V
theorem note_book (W : Desk X.R) (named B') (x : Call p) (r) : (W.note named B' x r).1.book = B' := by
  unfold Desk.note; split <;> rfl
theorem note_named (W : Desk X.R) (named B') (x : Call p) (r) {k} (h : W.named k ≠ none) : (W.note named B' x r).1.named k = W.named k := by
  obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 h
  unfold Desk.note; split
  · simp [e]
  all_goals rfl
theorem Went.grows {x : Call p} {r B'} (h : Went C W.book V x r B' V') (named) : Grows W V (W.note named B' x r).1 V' :=
  ⟨by rw [note_book]; exact h.key, fun _ e => note_named W named B' x r e, h.nonces, h.kits, h.coins, by rw [note_book]; exact h.made,
    by rw [note_book]; exact h.marks⟩
theorem Went.grows_book {x : Call p} {r B'} (h : Went C W.book V x r B' V') (S) : Grows W V { W with book := B', committed := S } V :=
  ⟨h.key, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, h.made, h.marks⟩
theorem Grows.stands (g : Grows W V W' V') {j v} (s : Stands W j v) : Stands W' j v :=
  ⟨s.signs, fun y e => g.marks j y (s.marked y e), s.total, s.short⟩

/-! ## What a message reads -/
section Reads
variable {σ σ' : Setting X.R} {o o' : Values X.R} (j : p.Party)
/-- List reads the points and the value of its coin. -/
theorem mailOf_list {l : Listing p} (coin : σ'.named (.coin l.coin) = σ.named (.coin l.coin)) (toss : o'.toss l.coin = o.toss l.coin) :
    mailOf C C' γ α σ' o' j (.list l) = mailOf C C' γ α σ o j (.list l) := by
  simp only [mailOf, padded, streamOf, term, coin, toss]
/-- A later request reads the coin, and the kits, masked points and bits of the positions that its view has masked. -/
theorem mailOf_step {v : View p} (coin : σ'.coin v = σ.coin v) (toss : o'.toss v.list.coin = o.toss v.list.coin)
    (kit : ∀ i < v.total, σ'.kit v i = σ.kit v i) (msk : ∀ i < v.total, σ'.masked C' v o' i j = σ.masked C' v o i j)
    (bit : ∀ i < v.total, o'.bit (position v i).kit = o.bit (position v i).kit) :
    mailOf C C' γ α σ' o' j (.step v) = mailOf C C' γ α σ o j (.step v) := by
  have d : done v ≤ v.total := Ends.done_le v
  have chain (s) {i : Fin 16} (hi : Released v i) : σ'.chain C' v s i j = σ.chain C' v s i j := by
    have := hi.2
    simp only [Setting.chain, coin]
    refine congrArg _ (congrArg₂ _ (if_congr Iff.rfl (List.map_congr_left fun n hn => ?_) rfl) (List.map_congr_left fun n hn => ?_))
    · have := Ends.Real.starts_lt _ _ n hn
      rw [kit n (by rw [done] at d; omega)]
    · rw [kit n (by have := List.mem_range.1 hn; omega)]
  have e (s) (P : Finset p.Party → Label.Msg X.R (.step v)) :
      (Label.gather j (.step v) fun O => term C' σ' o' 0 s j (.step v) O + P O) = Label.gather j (.step v) fun O => term C' σ o 0 s j (.step v) O + P O := by
    simp only [Label.gather]
    refine Prod.ext (funext fun l => ?_) (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun l => ?_) (funext₂ fun i l => ?_))) <;>
      dsimp only <;> split <;> try rfl
    all_goals rename_i hh; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, term]
    · rw [coin, toss]
    · rw [msk _ hh.2]
    · rw [kit _ (by omega), sum_congr rfl fun i hi => ?_]
      have := (mem_filter.1 hi).2.2
      rw [kit _ (by omega), msk _ (by omega)]
    · have := hh.1.2
      rw [kit _ (by omega), bit _ (by omega)]
  have b : bodyOf C' γ σ' j v = bodyOf C' γ σ j v := funext fun i => if_ctx_congr Iff.rfl (fun hi => by rw [chain _ hi]) fun _ => rfl
  simp only [mailOf, padded, streamOf, b]
  rw [e]
end Reads

theorem Grows.mailOf (g : Grows W V W' V') (m : Marked C W) {j v} (s : Stands W j v) (chals) {l} (hl : l ∈ trail v) :
    mailOf C C' γ α (W'.setting chals) (values key V') j l = mailOf C C' γ α (W.setting chals) (values key V) j l := by
  have item (y) (e : Names v.list y) := m j y (s.marked y e)
  have named (y) (e : Names v.list y) : W'.at' (some y) = W.at' (some y) := by simp only [Desk.at', g.named _ (item y e).2.2.1]
  have first : W'.at' none = W.at' none := by simp only [Desk.at', g.named _ (item _ (.inl rfl)).2.2.2.1]
  have toss : (values (R := X.R) key V').toss v.list.coin = (values key V).toss v.list.coin := by
    simp only [values, g.coins _ (item _ (.inl rfl)).2.1]
  rcases mem_trail.1 hl with rfl | ⟨n, -, -, rfl⟩
  · exact mailOf_list j (named _ (.inl rfl)) toss
  · have at_ {i} (hi : i < (upTo v n).total) := Ends.Real.names_at (v := v) (i := i) (hi.trans_le ((upTo_total v n).trans s.total))
    have pos (i) : position (upTo v n) i = position v i := rfl
    refine mailOf_step j (named _ (.inl rfl)) toss (fun i hi => named _ (at_ hi).2) (fun i hi => ?_) fun i hi => ?_
    · simp only [Setting.masked, Setting.attempt, Setting.kit, Desk.setting, pos, first, named _ (at_ hi).1, named _ (at_ hi).2, values,
        g.nonces _ (item _ (at_ hi).1).2.1, g.kits _ (item _ (at_ hi).2).2.1]
    · funext b
      simp only [values, pos, g.kits _ (item _ (at_ hi).2).2.1]
/-- A message reads the challenges of the positions that were masked up to its view. -/
theorem mailOf_chals (o : Values X.R) (j) {v : View p} {chals : List Chal} (h : chals.length = v.total) (more : List Chal) {l} (hl : l ∈ trail v) :
    mailOf C C' γ α (W.setting (chals ++ more)) o j l = mailOf C C' γ α (W.setting chals) o j l := by
  rcases mem_trail.1 hl with rfl | ⟨n, -, -, rfl⟩
  · exact mailOf_list j rfl rfl
  · refine mailOf_step j rfl rfl (fun _ _ => rfl) (fun i hi => ?_) fun _ _ => rfl
    have lt : i < chals.length := h ▸ hi.trans_le (upTo_total v n)
    simp only [Setting.masked, Setting.attempt, Setting.kit, Desk.setting, List.getD_append _ _ _ _ lt]
theorem Mailed.grows {D D' : X.Core} {mail} (h : Mailed C C' key γ α D V mail) (b : Booked C D) (g : Grows D.desk V D'.desk V') (e : D'.seen = D.seen) :
    Mailed C C' key γ α D' V' mail := fun j n o ho l hl => by
  rw [e] at ho
  rw [h j n o ho l hl, g.mailOf b.marks (b.seen j n o ho).2.1 o.chals hl]

end RobustTables.After
