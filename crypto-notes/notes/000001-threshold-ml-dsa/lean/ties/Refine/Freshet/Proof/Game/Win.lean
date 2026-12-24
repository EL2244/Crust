import Refine.Freshet.Proof.Game.Rel
import Refine.Freshet.Proof.Card
/-! # The card and the finalization at the end of a run -/
noncomputable section
namespace Refine.Freshet.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical Function MeasureTheory
open Refine.RangeKeys.Spec (cut pack zeros)
open Refine.RangeKeys (Wide)
open Refine.Nilas.Code (value sigOf Hashed)
open _root_.Freshet
open scoped ENNReal
variable [Lock] {Y : Setting}

omit [Lock] in
theorem be_inj {n a b : ℕ} (ha : a < 256 ^ n) (hb : b < 256 ^ n) (h : be n a = be n b) : a = b := by
  have := congrArg number (List.reverse_injective h)
  rwa [number_le, number_le, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
omit [Lock] in
/-- Terms that a reader gives are fixed by their bytes. -/
theorem terms_inj {s : Spec.Setting} {τ τ' : Terms} (hs : s.Ok) (h : τ.Ok s) (h' : τ'.Ok s) (e : τ.bytes = τ'.bytes) : τ = τ' := by
  have first {τ : Terms} (h : τ.Ok s) : τ.first < 256 ^ 8 := by
    have := h.2.2.1
    unfold keyCount at this
    split at this
    · cases this
    · omega
  obtain ⟨-, -, a1, a2, -⟩ := h.sizes hs
  obtain ⟨-, -, b1, b2, -⟩ := h'.sizes hs
  simp only [Terms.bytes, List.append_assoc] at e
  obtain ⟨e1, e⟩ := List.append_inj e (by simp)
  have l : τ.note.length = τ'.note.length :=
    be_inj (n := 1) (by have := h.2.1; omega) (by have := h'.2.1; omega) (congrArg List.reverse e1)
  obtain ⟨e1, e⟩ := List.append_inj e l
  obtain ⟨e2, e⟩ := List.append_inj e (by simp)
  obtain ⟨e3, e⟩ := List.append_inj e (by simp)
  obtain ⟨e4, e⟩ := List.append_inj e (by simp)
  have := be_inj (first h) (first h') e2
  have := be_inj (by omega) (by omega) e3
  have := be_inj (by omega) (by omega) e4
  cases τ; cases τ'; simp_all
/-- A list of more than f signers holds an honest one. -/
theorem honest_signer (ok : Y.Ok) {who : List ℕ} (hr : Y.s.Rising who) (hl : Y.s.f < who.length) :
    ∃ j : Party Y, j ∉ Y.C ∧ j.val + 1 ∈ who := by
  by_contra hn
  have sub : who.toFinset ⊆ Y.C.image fun j => j.val + 1 := fun p hp => by
    have hp := List.mem_toFinset.1 hp
    obtain ⟨h1, h2⟩ := hr.2 p hp
    have e : p - 1 + 1 = p := by omega
    refine Finset.mem_image.2 ⟨⟨p - 1, by omega⟩, ?_, e⟩
    by_contra c
    exact hn ⟨_, c, e.symm ▸ hp⟩
  have := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [List.toFinset_card_of_nodup (hr.1.imp ne_of_lt), ok.2.1] at this
  omega
theorem stringOf_inj {l : Members} {j : Party Y} {b b' : Bytes} (h : stringOf l j b = stringOf l j b') : b = b' := by
  unfold stringOf Nilas.formatted Members.message at h
  exact List.append_cancel_left (List.append_cancel_left h)

variable {C : Calls Y} {g : Y.Table} {a : Rho × Mat} {k : Pairs Y} {x : setting.Setting}
variable {s : State Y} {t : Notes Y} {m : Views.State Y.St}
/-- A vouch that an honest party signed under the note of the session names the table that the party holds. -/
theorem Rel.vouched (h : Rel C g a k s t m) {l : Members} (hl : t.members = some l) {j : Party Y} {c : Carded}
    (h64 : c.tab.length = 64) (hc : c.terms.Ok Y.s) (note : c.terms.note = Y.note)
    (hs : (j, stringOf l j (vouchBody l c.tab c.terms)) ∈ t.signed) :
    ∃ y ∈ s.held j, Laid a m (tableOf y.1) ∧ (tableOf y.1).tab = c.tab ∧ (tableOf y.1).terms = c.terms := by
  obtain ⟨l', e, n, hn, h'⟩ := h.signed j _ hs ⟨vouchBody l c.tab c.terms, by
    simp only [stringOf, Members.message, (h.listed l hl).1], .inr ⟨rfl, by
      rw [vouchBody, List.drop_left' (by simp [(h.listed l hl).2.1, h64]), Terms.bytes, note]
      simp only [List.append_assoc, List.prefix_append_right_inj, List.prefix_append]⟩⟩
  obtain rfl : l = l' := Option.some.inj (hl.symm.trans e)
  have held := h.held j
  rw [Option.mem_def.1 hn] at held
  split at held
  · rename_i y n' ey e'
    obtain rfl := Option.some.inj e'
    refine ⟨y, ey, held.table ▸ held.laid, ?_⟩
    rw [held.table]
    rcases h' with h' | ⟨p, M, d, u, -, -, -, h'⟩
    · have := stringOf_inj h'
      simp only [vouchBody, List.append_assoc, List.append_cancel_left_eq] at this
      obtain ⟨e1, e2⟩ := List.append_inj this (h64.trans held.laid.tab.symm)
      exact ⟨e1.symm, terms_inj h.ok.1 (held.laid.s ▸ held.laid.table.1) hc e2.symm⟩
    · have := congrArg List.head? (stringOf_inj h')
      simp [vouchBody, statement] at this
  · cases ‹some _ = none›
  · exact held.elim
/-- A finalization that the card takes passes in the model's game. -/
theorem Laid.valid {T : Table} (h : Laid a m T) {c : Carded} (e : T.terms = c.terms) {o : Output}
    (ht : c.Takes (fun pk M σ => (C.O g a).verify 0 pk (Nilas.formatted [] M) σ = true) (bytes o.M.val) (bytes o.fin.val)) :
    Common.fixed g (Views.valid a m (forgeryOf Y o)) = PMF.pure True := by
  obtain ⟨p, hp, hl, hv⟩ := ht
  rw [← e] at hp hv
  have view : Y.view (bytes o.M.val) = p := by
    rw [h.terms] at hp
    exact congrArg (fun r : Except Spec.Abort ℕ => r.toOption.getD (Y.count * Y.S.cap)) hp
  have lt : p < Y.views := by
    rw [h.terms] at hp
    cases hw : (Y.terms (keyBytes Y a fun κ => (m.keys κ).map (·.t))).viewOf (bytes o.M.val) with
    | error _ => rw [hw] at hp; cases hp
    | ok v =>
      rw [hw, ok_bind, Terms.place] at hp
      split at hp
      · cases hp
      · cases hp; simp only [Setting.terms] at *; omega
  have cap : p / Y.S.cap < Y.count := by
    obtain ⟨a1, a2, -⟩ := keyCount_ok h.ok.2.2.2.2
    rw [Setting.count, show Y.views + Y.S.cap - 1 = Y.views - 1 + Y.S.cap by omega, Nat.add_div_right _ a2]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  obtain ⟨κ, hκ, hk⟩ := h.key lt
  have pass := C.stock g a _ _ _ (hk ▸ hv)
  have msg : Core.formatted (fix 48 (bytes o.fin.val)) (bytes o.M.val) =
      Nilas.formatted [] ((bytes o.fin.val).take 48 ++ bytes o.M.val) := by
    rw [Core.formatted, Refine.Nilas.ofFn_fix_le 48 _ (by omega)]; rfl
  simp only [Views.valid, forgeryOf, view, hκ, msg, fixed_then, pass, PMF.pure_bind, fixed_now]
  exact congrArg _ (eq_true ⟨cap, trivial, trivial⟩)
theorem Rel.few (h : Rel C g a k s t m) {final : Bool} {M : Bytes} (hc : s.Few final M) : few final m M := by
  cases final <;> refine lt_of_le_of_lt (Finset.card_le_card fun i hi => ?_) hc <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  · obtain ⟨h1, d, c, e⟩ := hi
    exact ⟨h1, (h.votes i _ M).1 ⟨_, e⟩⟩
  · exact ⟨hi.1, (h.votes i _ M).2 hi.2⟩

omit [Lock] in
/-- Two sets of N - 2f honest parties meet. -/
theorem oneBlock : OneBlock := by
  intro _ Y s final M M' ok once view h h'
  by_contra ne
  have hf : Y.s.f = (Y.s.n - 1) / 3 := rfl
  have hn := ok.1.1
  have apart : Disjoint (Finset.univ.filter fun i => i ∉ Y.C ∧ (i, final, M) ∈ s.votes)
      (Finset.univ.filter fun i => i ∉ Y.C ∧ (i, final, M') ∈ s.votes) := Finset.disjoint_filter.2 fun i _ c c' =>
    once ⟨i, final, M, c.2, .inr ⟨M', Ne.symm ne, c'.2, view.symm⟩⟩
  have sub (M : Bytes) : (Finset.univ.filter fun i => i ∉ Y.C ∧ (i, final, M) ∈ s.votes) ⊆ Y.Cᶜ :=
    fun i hi => Finset.mem_compl.2 (Finset.mem_filter.1 hi).2.1
  have := Finset.card_le_card (Finset.union_subset (sub M) (sub M'))
  rw [Finset.card_union_of_disjoint apart, Finset.card_compl, Fintype.card_fin, ok.2.1] at this
  unfold State.Few at h h'
  omega

/-- The end of the reduction's run. -/
def closing (a : Rho × Mat) (o : Output) (t : Notes Y) : Below Y (Output × Notes Y) :=
  match t.members, readCard Y.s (bytes o.card.val) with
  | some m, .ok (c, e) => if t.Stopped then pure (o, t) else
    let list := (bytes o.card.val).drop e
    (fun r => (o, r.2)) <$> verifyAll a m list ((signers Y.s o.count.val list).getD []) (fun _ => vouchBody m c.tab c.terms) t
  | _, _ => pure (o, t)
theorem closing_stopped (o : Output) (h : t.Stopped) : closing a o t = pure (o, t) := by
  unfold closing
  split
  · exact if_pos h
  · rfl
/-- A win on the code ends in a noted forgery, or the model's judge takes it. -/
theorem Rel.wins (h : Rel C g a k s t m) (hw : Wide) (hx : SettingIs x Y.s) {final : Bool} {o : Output}
    (win : @wins _ Y (C.X (C.O g a)) (C.O g a) x final o s) : ∃ t', below g a k (closing a o t) m = PMF.pure ((o, t'), m) ∧
      (t'.Stopped ∨ Common.fixed g (judged final ⟨a, k, o, t', m⟩) = PMF.pure True) := by
  obtain ⟨short, l, hl, win⟩ := ((win.resolve_left (by simp [h.whole])).resolve_left h.sound).resolve_left h.once
  obtain ⟨r, er, hr⟩ := spec_imp_exists (((@cards (C.O g a) Y.s (C.X (C.O g a)) x ⟨hw, C.runs g a, hx⟩).1 o.card short).2 l o.count
    (h.listed _ (h.members ▸ Option.mem_map_of_mem _ hl)).2.2.1)
  rw [Refine.Nilas.Code.value_ok er] at win
  rcases r with c | e
  swap
  · exact win.elim
  have members : t.members = some (membersOf l) := by rw [← h.members, Option.mem_def.1 hl]; rfl
  obtain ⟨check, good⟩ := hr
  unfold checkCard at check
  cases read : readCard Y.s (bytes o.card.val) with
  | error _ => rw [read] at check; cases check
  | ok y =>
    obtain ⟨c', e⟩ := y
    rw [read, ok_bind] at check
    dsimp only at check
    split at check
    swap
    · cases check
    rename_i pass
    obtain rfl : c' = cardedOf c := Except.ok.inj check
    obtain ⟨who, hwho, many, signed⟩ := pass
    obtain ⟨f, ef, hf⟩ := below_verifyAll C g a k (membersOf l) ((bytes o.card.val).drop e) who
      (fun _ => vouchBody (membersOf l) (cardedOf c).tab (cardedOf c).terms) t m
    refine ⟨{ t with forged := f }, ?_, ?_⟩
    · simp only [closing, members, read, if_neg h.running, Option.mem_def.1 hwho, Option.getD_some]
      rw [below_map, show Common.fixed g _ = _ from ef, PMF.pure_map, members]
    cases f with
    | some f => exact .inl (.inl rfl)
    | none =>
      obtain ⟨rising, len, -⟩ := signers_some (Option.mem_def.1 hwho)
      obtain ⟨j, hj, mem⟩ := honest_signer h.ok rising (len ▸ many)
      have lt := List.idxOf_lt_length_of_mem mem
      have sg := (signed _ (len ▸ lt)).2.2
      rw [getElem!_pos who _ lt, List.getElem_idxOf] at sg
      obtain ⟨y, hy, laid, tab, e⟩ := h.vouched members (by simp [cardedOf]) good.1 win.1 (hf rfl j hj mem sg)
      have same : c.tab = y.1.tab := Std.Array.ext _ _ (bytes_injective tab.symm)
      have win := win.2.resolve_left fun d => (d j y hy).elim (· same) (· e.symm)
      refine .inr ?_
      rw [judged, fixed_then, laid.valid e win.1, PMF.pure_bind, fixed_now]
      exact congrArg _ (eq_true ⟨trivial, h.few win.2⟩)

end Refine.Freshet.Code
