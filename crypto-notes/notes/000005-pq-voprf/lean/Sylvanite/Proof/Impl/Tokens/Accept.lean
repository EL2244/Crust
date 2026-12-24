import Sylvanite.Proof.Impl.Tokens.MachineCalls
/-! accept.rs computes its model. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok.Cl
open Sylvanite.Tok Sylvanite.Tok.Client

@[simp] theorem deref_val' {α} (v : alloc.vec.Vec α) : v.deref.val = v.val := by
  simp [alloc.vec.Vec.deref]
@[simp, scalar_tac_simps] theorem deref_len {α} (v : alloc.vec.Vec α) : v.deref.val.length = v.val.length := by simp
@[simp] theorem len_bytesV (l : List U8) : (bytesV l).length = l.length := List.length_map _
theorem bytesV_nil {l : List U8} : bytesV l = [] ↔ l.length = 0 := by simp [bytesV]

@[step] theorem clone8 (v : V) : alloc.vec.CloneVec.clone core.clone.CloneU8 v ⦃ r => r = v ⦄ := by
  unfold alloc.vec.CloneVec.clone
  apply WP.spec_bind (Slice.clone_spec fun _ _ => rfl)
  rintro s rfl; simp
@[step] theorem to_vec8 (s : S) : alloc.slice.Slice.to_vec core.clone.CloneU8 s ⦃ r => r.val = s.val ⦄ := by
  apply WP.spec_mono (alloc.slice.Slice.to_vec_spec _ s fun _ _ => rfl)
  rintro r rfl; rfl

theorem bytesV_app (a b : List U8) : bytesV (a ++ b) = bytesV a ++ bytesV b := List.map_append
theorem extend_spec {α} (i : core.clone.Clone α) (v : alloc.vec.Vec α) (s : Slice α) (h : ∀ x ∈ s.val, i.clone x = .ok x)
    (hl : v.length + s.length ≤ Usize.max) : alloc.vec.Vec.extend_from_slice i v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  rw [dif_pos hl]
  obtain ⟨s', e, rfl⟩ := WP.spec_imp_exists (Slice.clone_spec h)
  split <;> rename_i hm <;> rw [e] at hm <;> simp_all
theorem sat_sub (a b : U64) : (core.num.U64.saturating_sub a b).val = a.val - b.val := by
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
  have := a.bv.isLt; simp only [UScalarTy.numBits] at *; omega
theorem sat_add (a b : U64) : (core.num.U64.saturating_add a b).val = min (a.val + b.val) top := by
  simp only [core.num.U64.saturating_add, UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat, top]
  simp only [UScalarTy.numBits, UScalar.max] at *; omega
@[simp, scalar_tac_simps] theorem k_skew : machine.SKEW.val = 3600 := by unfold machine.SKEW; rfl
@[simp, scalar_tac_simps] theorem k_day : machine.DAY.val = 86400 := by unfold machine.DAY; rfl

theorem clone_cred (x) : record.Held.Insts.CoreCloneClone.clone x = .ok x := by
  obtain ⟨y, e, rfl⟩ := WP.spec_imp_exists (c_clone_cred x); exact e
theorem clone_entry (x) : directory.Entry.Insts.CoreCloneClone.clone x = .ok x := by
  obtain ⟨y, e, rfl⟩ := WP.spec_imp_exists (c_clone_entry x); exact e
theorem clone_vec (x : V) : alloc.vec.CloneVec.clone core.clone.CloneU8 x = .ok x := by
  obtain ⟨y, e, rfl⟩ := WP.spec_imp_exists (clone8 x); exact e

/-- A loop that looks for the first element with the property `P`, and then returns `stop`. -/
theorem scan_spec {α} (l : Slice α) (stop : Bool) (P : α → Prop)
    (body : Bool × Usize → Result (ControlFlow (Bool × Usize) Bool))
    (h1 : ∀ i, body (stop, i) = .ok (.done stop))
    (h2 : ∀ i : Usize, l.length ≤ i.val → body (!stop, i) = .ok (.done !stop))
    (h3 : ∀ (i : Usize) (hi : i.val < l.length), body (!stop, i) ⦃ r => ∃ (b : Bool) (j : Usize), j.val = i.val + 1 ∧
      r = .cont (b, j) ∧ (b = stop ↔ P l.val[i.val]) ⦄) :
    loop body (!stop, 0#usize) ⦃ r => r = stop ↔ ∃ x ∈ l.val, P x ⦄ := by
  apply loop.spec_decr_nat (fun p : Bool × Usize => l.length - p.2.val)
    (fun p => p.2.val ≤ l.length ∧ (p.1 = stop ↔ ∃ x ∈ l.val.take p.2.val, P x))
  · rintro ⟨b, i⟩ ⟨hi, hb⟩
    dsimp only at hi hb
    by_cases e : b = stop
    · subst e; rw [h1]
      obtain ⟨x, hx, e⟩ := hb.1 rfl
      simp only [WP.spec_ok, true_iff]; exact ⟨x, List.mem_of_mem_take hx, e⟩
    · obtain rfl : b = !stop := by cases b <;> cases stop <;> simp_all
      rcases Nat.lt_or_ge i.val l.length with lt | ge
      · apply WP.spec_mono (h3 i lt)
        rintro r ⟨b, j, hj, rfl, hp⟩
        refine ⟨⟨by simp only; omega, ?_⟩, by simp only; omega⟩
        simp only [hj, List.take_succ_eq_append_getElem lt, List.mem_append, List.mem_singleton, hp]
        constructor
        · intro h; exact ⟨_, .inr rfl, h⟩
        · rintro ⟨x, hx | rfl, h⟩
          · exact absurd (hb.2 ⟨x, hx, h⟩) e
          · exact h
      · rw [h2 i ge]
        rw [List.take_of_length_le ge] at hb
        simpa only [WP.spec_ok] using hb
  · simp

theorem cell_eq {a b : accept.Cell} : cellV a = cellV b ↔
    bytesV a.info.val = bytesV b.info.val ∧ bytesV a.extensions.val = bytesV b.extensions.val := by simp [cellV]

@[step] theorem among_spec (l : Slice accept.Cell) (x) :
    accept.among l x ⦃ r => r = true ↔ cellV x ∈ l.val.map cellV ⦄ := by
  have h0 : ∀ a, accept.same_cell a x ⦃ r => r = true ↔ cellV a = cellV x ⦄ := fun a => by
    unfold accept.same_cell; rw [cell_eq]; step*
    all_goals simp_all
  apply WP.spec_mono (scan_spec l true (fun v => cellV v = cellV x) _ ?_ ?_ ?_)
  · intro r h; simp [h]
  · intro i; simp [accept.among_loop.body]
  · intro i h; simp only [accept.among_loop.body]; rw [if_neg (by simp), if_neg (by scalar_tac)]; rfl
  · intro i h; simp only [accept.among_loop.body]; rw [if_neg (by simp), if_pos (by scalar_tac)]
    step as ⟨a, ha⟩
    step with h0 as ⟨b, hb⟩
    step as ⟨j, hj⟩
    exact ⟨_, _, hj, rfl, ha ▸ hb⟩

def CellOk (k : Kind) (x : Cell) : Prop := x.info.length ≤ 65535 ∧ if k.tagged then IsExtensions x.ext else x.ext = []

theorem cell_ok_spec (k x) : accept.cell_ok k x ⦃ r => r = true ↔ CellOk (kindV k) (cellV x) ⦄ := by
  unfold accept.cell_ok
  simp only [CellOk, cellV, kindV, vV_eq, len_bytesV, bytesV_nil]
  split
  · split
    · step as ⟨b, hb⟩; simp_all
    · simp_all [UScalar.eq_equiv]
  · simp; scalar_tac

@[step] theorem all_cells_spec (k) (l : Slice accept.Cell) : accept.all_cells k l ⦃ r => r = true ↔
    (∀ x ∈ l.val.map cellV, CellOk (kindV k) x) ∧ (l.val.map cellV).Nodup ⦄ := by
  let P (i : ℕ) := (∀ x ∈ (l.val.take i).map cellV, CellOk (kindV k) x) ∧ ((l.val.take i).map cellV).Nodup
  have mono : ∀ i, P l.length → P i := fun i h => by
    simp only [P, List.take_length, Slice.length] at h
    have s := (List.take_sublist i l.val).map cellV
    exact ⟨fun x hx => h.1 x (s.subset hx), h.2.sublist s⟩
  have top : P l.length ↔ (∀ x ∈ l.val.map cellV, CellOk (kindV k) x) ∧ (l.val.map cellV).Nodup := by
    simp only [P, List.take_length, Slice.length]
  rw [← top]
  apply loop.spec_decr_nat (fun p : Bool × Usize => l.length - p.2.val) (fun p => p.2.val ≤ l.length ∧ (p.1 = true ↔ P p.2.val))
  · rintro ⟨b, i⟩ ⟨hi, hb⟩
    unfold accept.all_cells_loop.body
    dsimp only at *
    split
    · split
      · have lt : i.val < l.val.length := by scalar_tac
        have nc : accept.new_cell k l i ⦃ r => r = true ↔ CellOk (kindV k) (cellV l.val[i.val]) ∧
            cellV l.val[i.val] ∉ (l.val.take i.val).map cellV ⦄ := by
          unfold accept.new_cell
          step as ⟨a, ha⟩
          step with cell_ok_spec as ⟨b1, h1⟩
          obtain rfl : a = l.val[i.val] := by simp [ha]
          split
          · step as ⟨s, hs, hs'⟩
            step as ⟨b2, h2⟩
            rw [show s.val = l.val.take i.val by simpa [List.slice] using hs] at h2
            rw [← h2, ← h1]; cases b2 <;> simp [‹b1 = true›]
          · simp only [WP.spec_ok]; rw [← h1]; simp [*]
        step with nc as ⟨b1, h1⟩
        step as ⟨j, hj⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        have p := hb.1 ‹_›
        simp only [P, hj, List.take_succ_eq_append_getElem lt, List.map_append, List.map_singleton, List.mem_append,
          List.mem_singleton, List.nodup_append, List.nodup_singleton] at p ⊢
        rw [h1]
        exact ⟨fun h => ⟨fun x hx => hx.elim (p.1 x) (· ▸ h.1), p.2, trivial, fun a ha b hb e => h.2 (hb ▸ e ▸ ha)⟩,
          fun h => ⟨h.1 _ (.inr rfl), fun m => h.2.2.2 _ m _ rfl rfl⟩⟩
      · simp only [WP.spec_ok, true_iff]
        exact (show i.val = l.length by scalar_tac) ▸ hb.1 ‹_›
    · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      exact fun h => ‹¬ b = true› (hb.2 (mono _ h))
  · simp [P]

@[step] theorem plain_spec (u : S) : accept.plain u ⦃ r => r = true ↔ 58 ∉ bytesV u.val ⦄ := by
  apply WP.spec_mono (scan_spec u false (fun v => v = 58#u8) _ ?_ ?_ ?_)
  · intro r h
    have : (58 : Byte) ∈ bytesV u.val ↔ 58#u8 ∈ u.val := by
      simp only [bytesV, List.mem_map]
      exact ⟨fun ⟨a, h, e⟩ => (U8.bv_eq_imp_eq a 58#u8 e) ▸ h, fun h => ⟨_, h, rfl⟩⟩
    rw [this]; cases r <;> simp_all
  · intro i; simp [accept.plain_loop.body]
  · intro i h; simp only [accept.plain_loop.body]; rw [if_pos (by simp), if_neg (by scalar_tac)]; rfl
  · intro i h; simp only [accept.plain_loop.body]; rw [if_pos (by simp), if_pos (by scalar_tac)]
    step*

theorem entryOk_wf {e : directory.Entry} (h : Dir.entryOk (entryV e) = true) : (entryV e).WF := by
  unfold Dir.entryOk at h
  split at h
  · rename_i k hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨⟨k, hk, h.1.1⟩, h.1.2, h.2, by simp only [entryV]; scalar_tac⟩
  · cases h

@[step] theorem known_spec (k : kind.Kind) : accept.known k ⦃ r => r = true → kindV k ∈ kinds ⦄ := by
  unfold accept.known
  step as ⟨o, ho⟩
  cases o with
  | none => simp
  | some x =>
    have := (kind_iff _ _).1 ho.symm
    dsimp only
    split_ifs <;> simp only [WP.spec_ok, decide_eq_true_eq, Bool.false_eq_true, false_imp_iff]
    intro _
    convert this.1 using 1
    simp only [kindV] at this ⊢
    simp [*]

theorem guard {p : Prop} [Decidable p] {x : Result Bool} {Q : Prop} (h : p → x ⦃ r => r = true → Q ⦄) :
    (if p then x else .ok false) ⦃ r => r = true → Q ⦄ := by
  split
  · exact h ‹_›
  · simp

theorem config_ok_spec (c : accept.Config) : accept.config_ok c ⦃ r => r = true → ConfigOk (cfgV c) ⦄ := by
  unfold accept.config_ok
  step as ⟨b, hb⟩
  split
  · iterate 10 refine guard fun _ => ?_
    apply WP.spec_mono (all_cells_spec _ _)
    intro r hr h
    rw [hr, deref_val'] at h
    refine ⟨hb ‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, h.1⟩, h.2, ?_, ?_⟩ <;>
      simp only [cfgV, vV_eq, len_bytesV, ne_eq, bytesV_nil, List.length_map] <;> scalar_tac
  · simp

theorem true_of {x : Result Bool} {P : Bool → Prop} (h : x ⦃ r => P r ⦄) (g : ∀ r, P r → r = true) : x = .ok true := by
  obtain ⟨r, e, p⟩ := WP.spec_imp_exists h
  rw [e, g r p]

theorem config_ok_complete (c : accept.Config) (h : ConfigOk (cfgV c)) : accept.config_ok c = .ok true := by
  have a : accept.known c.kind = .ok true := by
    obtain ⟨r, e, g⟩ := WP.spec_imp_exists (c_kind c.kind.value)
    obtain ⟨k, rfl, g'⟩ := Option.map_eq_some_iff.1 (g.trans ((kind_iff _ _).2 ⟨h.kind, rfl⟩))
    replace g : kindV k = kindV c.kind := g'
    simp only [kindV, Kind.mk.injEq] at g
    obtain ⟨-, h1, h2, h3, h4, h5, h6, h7⟩ := g
    unfold accept.known
    simp only [e, bind_tc_ok, UScalar.eq_equiv, h1, h2, h3, h4, h5, h6, h7, if_true, decide_true]
  have e := true_of (all_cells_spec c.kind c.cells.deref) fun _ g => g.2 (by rw [deref_val']; exact ⟨h.cells.2, h.distinct⟩)
  obtain ⟨-, h1, h2, h3, h4, h5, h6, ⟨h7, -⟩, -, h8, h9⟩ := h
  simp only [cfgV, vV_eq, len_bytesV, ne_eq, bytesV_nil, List.length_map] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  unfold accept.config_ok
  simp only [a, bind_tc_ok, e, if_true]
  iterate 10 rw [if_pos (by scalar_tac)]

theorem serves_spec (c x o) : accept.serves c x o ⦃ r => r = serves (cfgV c) (offerV o) (cellV x) ⦄ := by
  unfold accept.serves serves
  have e : (o.extensions.len = 0#usize) ↔ bytesV o.extensions.val = [] := by rw [bytesV_nil]; scalar_tac
  simp only [e, cfgV, offerV, cellV, challengeV, kindV, vV_eq]
  clear e
  step as ⟨b, hb⟩
  simp only [deref_val'] at hb
  split_ifs
  · simp_all
  · step as ⟨r, hr⟩; rw [Bool.eq_iff_iff]; simp_all
  · simp_all
  · simp_all

theorem cell_for_spec (c o) :
    accept.cell_for c o ⦃ r => r.val = (cfgV c).cells.findIdx (serves (cfgV c) (offerV o)) ⦄ := by
  apply loop.spec_decr_nat (fun i : Usize => c.cells.length - i.val)
    (fun i => i.val ≤ c.cells.length ∧ ∀ j (h : j < c.cells.val.length), j < i.val →
      serves (cfgV c) (offerV o) (cellV c.cells.val[j]) = false)
  · rintro i ⟨hi, hb⟩
    unfold accept.cell_for_loop.body
    dsimp only
    split
    · have lt : i.val < c.cells.val.length := by scalar_tac
      step as ⟨x, hx⟩
      obtain rfl : x = c.cells.val[i.val] := by simp [hx]
      step with serves_spec as ⟨b, e⟩
      split
      · simp only [WP.spec_ok]
        refine ((List.findIdx_eq (by simpa [cfgV] using lt)).2 ⟨?_, fun j hj => ?_⟩).symm
        · exact (List.getElem_map cellV) ▸ e.symm.trans ‹_›
        · exact (List.getElem_map cellV) ▸ hb j (by omega) hj
      · step as ⟨j, hj⟩
        refine ⟨by scalar_tac, fun n hn lt' => ?_, by scalar_tac⟩
        rcases Nat.lt_or_ge n i.val with q | q
        · exact hb n hn q
        · obtain rfl : n = i.val := by omega
          simpa [← e] using ‹¬ b = true›
    · simp only [WP.spec_ok]
      rw [List.findIdx_eq_length_of_false, show (cfgV c).cells.length = c.cells.val.length from List.length_map _]
      · scalar_tac
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        exact hb j hj (by scalar_tac)
  · simp

theorem digest_spec (c : accept.Config) (x : accept.Cell) (h1 : c.issuer.length ≤ 65535) (h3 : x.info.length ≤ 65535) :
    accept.digest c x ⦃ r => bytesV r.val = digest (cfgV c) (cellV x) ⦄ := by
  unfold accept.digest message.challenge_digest message.write_challenge
  simp only [clone_vec, bind_tc_ok, bind_assoc]
  step as ⟨k, hk⟩
  have hk' : k.val = c.kind.value.val := by scalar_tac
  step with put_be_spec as ⟨o, a1, a2⟩
  step with put_vec_spec o c.issuer.deref 2#usize (by simp) (by simp at *; scalar_tac) as ⟨o1, b1, b2⟩
  step with put_vec_spec o1 (alloc.vec.Vec.new U8).deref 1#usize (by simp) (by simp at *; scalar_tac) as ⟨o2, c1, c2⟩
  step with put_vec_spec o2 x.info.deref 2#usize (by simp) (by simp at *; scalar_tac) as ⟨o3, d1, d2⟩
  apply WP.spec_mono (sha256_spec o3.deref (by simp at *; scalar_tac))
  intro r hr
  rw [hr, deref_val', d1, c1, b1, a1, hk']
  simp [digest, Challenge.enc, cfgV, cellV, kindV, vec16_eq, vecN, sV, lib, bytesV]

@[step] theorem fits_spec (c : accept.Config) (o : auth.Offer) (origin : S)
    (wf : (challengeV o.challenge).WF) :
    accept.fits c o origin ⦃ r =>
      resV (·.val) r = fits (cfgV c) (offerV o) (bytesV origin.val) ⦄ := by
  have hl : o.challenge.origin_info.deref.length < 2 ^ 16 := by simpa [challengeV] using wf.2.2.2.2.2
  have e : (o.challenge.context.len > 0#usize) ↔ (offerV o).challenge.context ≠ [] := by
    simp only [offerV, challengeV, ne_eq, bytesV_nil]; scalar_tac
  unfold accept.fits fits
  split
  · rw [if_pos (by simp only [offerV, challengeV, cfgV, kindV]; scalar_tac)]; simp [resV, errV]
  rw [if_neg (show ¬ (offerV o).challenge.kind ≠ (cfgV c).kind.value by simp only [offerV, challengeV, cfgV, kindV]; scalar_tac)]
  let C := ((offerV o).challenge.issuer ≠ (cfgV c).issuer ∨ (offerV o).challenge.context ≠ [] ∨
    L.allows (offerV o).challenge.info (bytesV origin.val) = false)
  step as ⟨b, hb⟩
  simp only [deref_val'] at hb
  change _ ↔ (offerV o).challenge.issuer = (cfgV c).issuer at hb
  by_cases ci : b = true
  swap; · rw [if_neg ci, if_pos (show C from .inl (mt hb.2 ci))]; simp [resV, errV]
  rw [if_pos ci]
  by_cases cx : o.challenge.context.len > 0#usize
  · rw [if_pos cx, if_pos (show C from .inr (.inl (e.1 cx)))]; simp [resV, errV]
  rw [if_neg cx]
  step as ⟨b1, h1⟩
  rw [deref_val', ← L_allows] at h1
  change _ ↔ L.allows (offerV o).challenge.info _ = true at h1
  by_cases cb : b1 = true
  swap; · rw [if_neg cb, if_pos (show C from .inr (.inr (by simpa using mt h1.2 cb)))]; simp [resV, errV]
  rw [if_pos cb, if_neg (show ¬ C by rintro (h | h | h); exacts [h (hb.1 ‹_›), cx (e.2 h), Bool.noConfusion ((h1.1 cb).symm.trans h)])]
  step with cell_for_spec as ⟨i, hi⟩
  rw [← hi, show (cfgV c).cells.length = c.cells.val.length from List.length_map _]
  by_cases ci : i < c.cells.len
  · rw [if_pos ci, if_pos (show i.val < c.cells.val.length by scalar_tac)]; simp [resV]
  · rw [if_neg ci, if_neg (show ¬ i.val < c.cells.val.length by scalar_tac)]; simp [resV, errV]

@[step] theorem worse_spec (a b : RErr) :
    accept.worse a b ⦃ r => errV r = if errV b = .unsupported then errV a else errV b ⦄ := by
  cases b <;> simp [accept.worse, errV]

abbrev pairV (x : Usize) : ℕ := x.val

@[step] theorem choose_spec (c : accept.Config) (os : Slice auth.Offer) (origin : S) (h : ∀ o ∈ os.val, (challengeV o.challenge).WF) :
    accept.choose c os origin ⦃ r =>
      resV pairV r = choose (cfgV c) (os.val.map offerV) (bytesV origin.val) ⦄ := by
  have hf : accept.first c os origin ⦃ r => resV pairV r =
      first (cfgV c) (bytesV origin.val) (os.val.map offerV) .unsupported ⦄ := by
    set F := first (cfgV c) (bytesV origin.val) with hF
    have hl : accept.first_loop c os origin .Unsupported none 0#usize ⦃ e f =>
        F (os.val.map offerV) .unsupported = f.elim (.error (errV e)) fun x => .ok (pairV x) ⦄ := by
      unfold accept.first_loop
      apply loop.spec_decr_nat (fun p : _ × _ × Usize => os.length - p.2.2.val)
        (fun p => F (os.val.map offerV) .unsupported = p.2.1.elim (F ((os.val.drop p.2.2.val).map offerV) (errV p.1))
          (fun x => .ok (pairV x)) ∧ (p.2.1.isSome → p.2.2.val = os.length))
      · rintro ⟨e, f, i⟩ ⟨h1, h2⟩
        dsimp only at h1 h2 ⊢
        unfold accept.first_loop.body
        dsimp only
        split
        · have hi : i.val < os.length := by scalar_tac
          obtain rfl : f = none := by cases f; rfl; have := h2 rfl; omega
          step as ⟨o, ho⟩
          have ho' : os.val[i.val] = o := by simp [ho]
          rw [List.drop_eq_getElem_cons hi, ho', List.map_cons, Option.elim, hF, first, ← hF] at h1
          step with fits_spec c o origin (h o (ho' ▸ List.getElem_mem _)) as ⟨r, hr⟩
          rw [← hr] at h1
          cases r with
          | Ok x =>
            simp only [WP.spec_ok]
            exact ⟨h1, fun _ => by scalar_tac, by scalar_tac⟩
          | Err x =>
            step*
            refine ⟨?_, by simp, by scalar_tac⟩
            rw [h1]; simp [resV, *]
        · rw [List.drop_of_length_le (by scalar_tac)] at h1
          simp only [WP.spec_ok]; rw [h1]; cases f <;> rfl
      · simp [errV]
    unfold accept.first
    step with hl as ⟨e, f, hf⟩
    rw [hF, hf]; cases f <;> simp [resV]
  have go : ¬ (∃ l ∈ (cfgV c).origins, bytesV origin.val ∉ l) → (do
      let v ← message.bare origin
      if v.len > 0#usize then accept.first c os origin else .ok (core.result.Result.Err error.TokenError.Challenge)) ⦃ r =>
      resV pairV r = choose (cfgV c) (os.val.map offerV) (bytesV origin.val) ⦄ := by
    intro n
    step as ⟨v, hv⟩
    have e : L.bare (bytesV origin.val) = [] ↔ ¬ v.len > 0#usize := by
      rw [L_bare, ← hv, vV_eq, bytesV_nil]; scalar_tac
    unfold choose
    split
    · rw [if_neg fun h => h.elim n fun h => e.1 h ‹_›]; exact hf
    · rw [if_pos (.inr (e.2 ‹_›))]; simp [resV, errV]
  unfold accept.choose
  cases e : c.origins with
  | none => simpa only [bind_tc_ok, if_true] using go (by simp [cfgV, e])
  | some l =>
    step as ⟨b, hb⟩
    split
    · exact go (by simp_all [cfgV])
    · rw [choose, if_pos (.inl (by simp_all [cfgV]))]; simp [resV, errV]

@[step] theorem request_url_spec (c : accept.Config) (h : ConfigOk (cfgV c)) (u : S) :
    accept.request_url c u ⦃ r => resV vV r = requestUrl (cfgV c) (bytesV u.val) ⦄ := by
  have hb : c.base.length ≤ 65535 := by simpa [cfgV] using h.base
  have e : (c.request_url.len > 0#usize) ↔ (cfgV c).requestUrl ≠ [] := by
    simp only [cfgV, ne_eq, vV_eq, bytesV_nil]; scalar_tac
  have e2 : (u.len > accept.MAX_TEXT) ↔ 65535 < (bytesV u.val).length := by rw [len_bytesV]; scalar_tac
  have w : ascii "/.well-known/" = [47, 46, 119, 101, 108, 108, 45, 107, 110, 111, 119, 110, 47] := by decide
  have hc : (cfgV c).base = bytesV c.base.val := rfl
  have hb' : c.base.val.length ≤ 65535 := hb
  unfold accept.request_url requestUrl
  rw [hc, w]
  dsimp only
  by_cases c1 : c.request_url.len > 0#usize
  · rw [if_pos c1, if_pos (e.1 c1)]; step; simp [resV, cfgV, *]
  rw [if_neg c1, if_neg (mt e.2 c1)]
  by_cases c2 : u.len > accept.MAX_TEXT
  · rw [if_pos c2, if_pos (e2.1 c2)]; simp [resV, errV]
  rw [if_neg c2, if_neg (mt e2.2 c2)]
  have hu : u.val.length ≤ 65535 := by scalar_tac
  clear e e2 w hc h
  simp only [lift, bind_tc_ok]
  step with c_join as ⟨v, hv⟩
  step as ⟨b, hb⟩
  simp only [deref_val', ← vV_eq v, hv] at hb
  change _ ↔ bytesV c.base.val ++ [47] <+: _ at hb
  split
  · rw [if_pos (hb.1 ‹_›)]; step; simp [resV, *]
  rw [if_neg (mt hb.2 ‹_›)]
  step as ⟨b1, hb1⟩
  change _ ↔ [47, 47] <+: _ at hb1
  split
  · rw [if_pos (hb1.1 ‹_›)]; simp [resV, errV]
  rw [if_neg (mt hb1.2 ‹_›)]
  step as ⟨b2, hb2⟩
  change _ ↔ [47] <+: _ at hb2
  split
  · rw [if_pos (hb2.1 ‹_›)]; step with c_join as ⟨v, hv⟩; simp only [resV, hv, deref_val']
  rw [if_neg (mt hb2.2 ‹_›)]
  step as ⟨b3, hb3⟩
  split
  · rw [if_pos (hb3.1 ‹_›)]
    step with c_join as ⟨v1, hv1⟩
    have := congrArg List.length hv1
    simp at this
    step with c_join as ⟨v2, hv2⟩
    simp only [resV, hv2, deref_val', ← vV_eq v1, hv1]; rfl
  · rw [if_neg (mt hb3.2 ‹_›)]; simp [resV, errV]

@[step] theorem key_url_spec (c : accept.Config) (h : ConfigOk (cfgV c)) (e : directory.Entry) (he : e.key.length ≤ 128) :
    accept.key_url c e ⦃ r => vV r = keyUrl (cfgV c) (entryV e) ⦄ := by
  have hb : c.base.length ≤ 65535 := by simpa [cfgV] using h.base
  have hk : c.key_base.length ≤ 65535 := by simpa [cfgV] using h.keyBase
  have e1 : (c.key_base.len > 0#usize) ↔ (cfgV c).keyBase ≠ [] := by
    simp only [cfgV, ne_eq, vV_eq, bytesV_nil]; scalar_tac
  have hl : (Dir.keyPath hex (entryV e)).length ≤ 300 := by
    simp only [Dir.keyPath, List.length_append, hex, List.length_flatMap]
    simp [ascii, entryV]; scalar_tac
  unfold accept.key_url keyUrl
  simp only [e1]
  split <;> simp only [bind_tc_ok]
  all_goals
    step as ⟨v, hv⟩
    have : v.length ≤ 300 := by rw [← hv] at hl; simpa using hl
    apply WP.spec_mono (c_join _ _ (by simp only [Slice.length, deref_val']; scalar_tac))
    intro r hr
    rw [hr, deref_val', deref_val', ← vV_eq v, hv]; rfl

theorem secure_spec (s h : S) : accept.secure s h ⦃ r => r = true ↔ (bytesV s.val = ascii "https" ∨
    bytesV h.val ∈ [ascii "127.0.0.1", ascii "[::1]", ascii "localhost"]) ⦄ := by
  have a : ascii "https" = bytesV [104#u8, 116#u8, 116#u8, 112#u8, 115#u8] := by decide
  have b : ascii "127.0.0.1" = bytesV [49#u8, 50#u8, 55#u8, 46#u8, 48#u8, 46#u8, 48#u8, 46#u8, 49#u8] := by decide
  have c : ascii "[::1]" = bytesV [91#u8, 58#u8, 58#u8, 49#u8, 93#u8] := by decide
  have d : ascii "localhost" = bytesV [108#u8, 111#u8, 99#u8, 97#u8, 108#u8, 104#u8, 111#u8, 115#u8, 116#u8] := by
    decide
  unfold accept.secure
  rw [a, b, c, d]
  step*
  all_goals simp_all

end Sylvanite.Impl.Tok.Cl
