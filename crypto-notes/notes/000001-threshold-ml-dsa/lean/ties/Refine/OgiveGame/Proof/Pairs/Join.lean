import Refine.OgiveGame.Proof.Pairs.Toss
/-! # The start, Deal and Keep -/
noncomputable section
namespace Refine.Ogive.Play.Pairs
open Classical Finset Function Common
open _root_.Ogive (Salt Hash H)
open _root_.Ogive.Pairs (Seats Tossed State answer vector groupOf)
open Single (bind_ok need_ok pure_ok)
variable {slots : Bool} {Y : Setup slots} {K : Calls Y} {g : Y.Tables} {a : Rho × Mat} {x : Option Pair} {fit : Y.Fit} {drawn : Drawn g}

theorem rel_start : Rel K g a fit drawn ⟨.start, [], ∅, keepers a 0 0, []⟩ ⟨false, 0, [], 0, ∅, keepers a 0 0⟩ .start :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨fun _ => rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩⟩, Nat.zero_le _, ⟨.nil, List.nodup_nil⟩, nofun, fun _ => rfl,
    fun _ => .new _, fun _ _ => .new _ ⟨rfl, rfl, rfl, rfl⟩, nofun⟩
theorem steps_deal (rest) : Steps K g a x fit drawn (.inr (.deal rest)) := fun s n σ h => by
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := h.ideal
  cases d : σ.dealt
  · let all := update (fun _ => rest) (Ogive.Pairs.hidden Y.Γ) (x.getD 0)
    let key := (x.map (update (fun _ => rest) (Ogive.Pairs.hidden Y.Γ))).filter fun s => ∀ e, Y.Γ.ρ.Checked (s e)
    have t : (x.map (Common.image a.2)).getD 0 + Common.image a.2 rest = vector a.2 all := by
      rw [← vector_update]; cases x <;> simp [image_zero]
    have old := h.early.2 (h.early.1 (by simp [d]))
    refine .pure (r := x.map (Common.image a.2)) (s' := { s with σ := { s.σ with dealt := true, key := key }, keepers := keepers a (vector a.2 all) all })
      (n' := { n with dealt := true, t := vector a.2 all, keepers := keepers a (vector a.2 all) 0 }) (c' := { σ with dealt := true, key := key }) ?_ ?_ ?_
    · simp only [host, answer, i1, d, Bool.false_eq_true, if_false]; exact PMF.pure_map ..
    · simp only [front]
      erw [serve_move (.deal rest)]
      simp only [answer, i2, d, Bool.false_eq_true, if_false, map_pure, t]; rfl
    · refine ⟨⟨rfl, rfl, rfl, i4, i5, i6⟩, ⟨nofun, fun _ => ⟨old.1, fun _ => ⟨rfl, rfl⟩⟩⟩, h.capped, h.runs, fun k hk => ?_, fun _ => rfl, fun _ => .new _,
        fun i c => holds_new (h.holds i c) (old.2 i).2, h.log⟩
      obtain ⟨y, rfl, rfl⟩ := Option.map_eq_some_iff.1 (Option.filter_eq_some_iff.1 hk).1
      exact ⟨rfl, fun _ => rfl⟩
  · refine .pure (r := none) (s' := s) (n' := n) (c' := σ) ?_ ?_ h
    · simp only [host, answer, i1, d, if_true]; exact PMF.pure_map ..
    · simp only [front]
      erw [serve_move (.deal rest)]
      simp only [answer, i2, d, if_true, map_pure]; rfl

/-! ## Keep -/
theorem forall_get {α β : Type} {R : α → β → Prop} {l l'} (h : List.Forall₂ (Option.Rel R) l l') (j : ℕ) : Option.Rel R l[j]?.join l'[j]?.join := by
  induction h generalizing j with
  | nil => exact .none
  | cons k _ ih => cases j; exacts [k, ih _]
theorem forall_set {α β : Type} {R : α → β → Prop} {l l'} (h : List.Forall₂ (Option.Rel R) l l') (j : ℕ) :
    List.Forall₂ (Option.Rel R) (l.set j none) (l'.set j none) := by
  induction h generalizing j with
  | nil => exact .nil
  | cons k r ih => cases j; exacts [.cons .none r, .cons k (ih _)]
theorem set_sub {β : Type} (l : List (Option β)) (j : ℕ) : (l.set j none).reduceOption.Sublist l.reduceOption := by
  induction l generalizing j with
  | nil => exact .slnil
  | cons y l ih =>
    cases j <;> cases y
    exacts [.refl _, .cons _ (.refl _), ih _, .cons₂ _ (ih _)]
theorem set_gone {β : Type} {l : List (Option (ℕ × β))} (nd : (l.reduceOption.map (·.1)).Nodup) {j v} (e : l[j]?.join = some v) :
    v.1 ∉ (l.set j none).reduceOption.map (·.1) := by
  induction l generalizing j with
  | nil => cases e
  | cons y l ih =>
    have mem {j} (e : l[j]?.join = some v) : v.1 ∈ l.reduceOption.map (·.1) :=
      List.mem_map_of_mem (List.reduceOption_mem_iff.2 (List.mem_of_getElem? (Option.join_eq_some_iff.1 e)))
    cases j <;> cases y
    · cases e
    · cases e; exact (List.nodup_cons.1 nd).1
    · exact ih nd e
    · exact fun k => (List.mem_cons.1 k).elim (fun k => (List.nodup_cons.1 nd).1 (k ▸ mem e)) (ih (List.nodup_cons.1 nd).2 e)
theorem runs_cleared {runs : List (Option (Tossed slots Y.Γ))} {l l'} (h : List.Forall₂ (Option.Rel (RunIs runs)) l l') {m}
    (k : m ∉ l'.reduceOption.map (·.1)) : List.Forall₂ (Option.Rel (RunIs (runs.set m none))) l l' := by
  induction h with
  | nil => exact .nil
  | cons r _ ih =>
    cases r with
    | none => exact .cons .none (ih k)
    | some r => exact .cons (.some ⟨by rw [List.getElem?_set_ne fun e => k (by rw [e]; exact .head _)]; exact r.1, r.2⟩) (ih fun c => k (.tail _ c))
/-- The pool that the text makes. -/
def made (s : Signer) (φ : Fns) (v : Tossed slots Y.Γ) (pid : Hash) : Pool :=
  (run v).pool (bits pid) (bits pid) [s.link φ (run v).places[v.p.val ^^^ 1]! (bits pid)] [s.scaled] (zeros 32) []
theorem join_typed {φ} (read : Reads φ 0 g) (s : Signer) {v : Tossed slots Y.Γ} (hS : _root_.Ogive.Seated _ v.S) (hJ : v.J ≤ 4096)
    {r : Fin 4 → Salt} (e : r v.p = v.r) : (run v).join φ s (joined r) = .ok (.kept (made s φ v (g (.inr (.inl (.pool v.S v.J r)))))) := by
  have p := read.1 (.pool v.S v.J r) hS (by omega)
  have t : (bits v.r ++ zeros 48).take 48 = bits v.r := List.take_left' (by simp)
  rw [Making.join, need, if_pos (by simp), need, if_pos (by rw [run, t, ← e]; exact part_joined r rfl v.p)]
  exact congrArg (fun y => Except.ok (Made.kept ((run v).pool y y [s.link φ _ y] _ _ _))) p
theorem join_form {φ s b y} {v : Tossed slots Y.Γ} (h : (run v).join φ s b = .ok y) : ∃ r : Fin 4 → Salt, joined r = b ∧ r v.p = v.r := by
  simp only [Making.join, bind_ok, need_ok] at h
  obtain ⟨-, len, -, e, -⟩ := h
  obtain ⟨r, rfl⟩ := joined_surj (m := 4) (n := 384) (k := 48) rfl (len.trans rfl)
  exact ⟨r, rfl, bits_injective ((part_joined r rfl v.p).symm.trans (e.trans (List.take_left' (by simp))))⟩
theorem made_is {W : World Y} {v : Tossed slots Y.Γ} (hS : _root_.Ogive.Seated _ v.S) (hJ : v.J ≤ 4096) (pid : Hash) :
    PoolIs W (v.S v.p) (made (keepers W.a W.t W.s (v.S v.p)).s (W.K.φ W.g 0) v pid) pid ⟨v.S, v.p, pid, v.J, 0, ⟨none⟩⟩ := by
  have pl := places_seats W.fit hS
  obtain ⟨l, hl, ne, grp⟩ : ∃ l : Fin 4, l.val = v.p.val ^^^ 1 ∧ v.p ≠ l ∧ v.S.group (groupOf v.p) = {v.S v.p, v.S l} := by
    rw [group_pairs]
    rcases four_cases v.p with e | e | e | e <;> rw [e]
    exacts [⟨1, rfl, by decide, rfl⟩, ⟨0, rfl, by decide, pair_comm ..⟩, ⟨3, rfl, by decide, rfl⟩, ⟨2, rfl, by decide, pair_comm ..⟩]
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨hS, rfl, pl, rfl, rfl⟩, ⟨rfl, rfl, Nat.zero_le _, hJ⟩, ?_, ?_, rfl, rfl, rfl, (bits_zero (n := 256)).symm⟩
  · have k := (W.K.reads W.g 0 W.drawn).2 (.pool (v.S.group (groupOf v.p)) pid) _ _ (fun e => ne (seated_injective hS e)) grp
    show [Signer.link _ _ (Y.τ.places (seats v.S))[v.p.val ^^^ 1]! _] = [link _ pid (v.S.group (groupOf v.p))]
    rw [pl, ← hl, places_get, link, ← k, grp, setOf_pair W.fit.small]; rfl
  · show [Rime.scaled (W.s (if v.S v.p ∈ Y.team then 0 else 1))] = [Rime.scaled (W.s (groupOf v.p))]
    obtain ⟨-, -, t0, t1, t2, t3⟩ := hS
    rcases four_cases v.p with e | e | e | e <;> rw [e]
    exacts [by rw [if_pos t0]; rfl, by rw [if_pos t1]; rfl, by rw [if_neg t2]; rfl, by rw [if_neg t3]; rfl]
theorem steps_join (j b) : Steps K g a x fit drawn (.inr (.join j b)) := fun s n σ h => by
  have left : Rel K g a fit drawn { s with runs := s.runs.set j none } { n with runs := n.runs.set j none } σ :=
    { h with early := ⟨h.early.1, fun k => ⟨by rw [(h.early.2 k).1]; rfl, (h.early.2 k).2⟩⟩
             runs := ⟨forall_set h.runs.1 j, h.runs.2.sublist ((set_sub _ j).map _)⟩ }
  have r := forall_get h.runs.1 j
  generalize es : s.runs[j]?.join = u at r
  generalize en : n.runs[j]?.join = w at r
  cases r with
  | none => exact .pure (r := ()) (by simp only [host, es]; rfl) (by simp only [front, en]; rfl) left
  | @some u w r =>
    obtain ⟨i, m⟩ := u; obtain ⟨k, v⟩ := w
    obtain ⟨at', ei, c, hS, hJ, em⟩ := r
    dsimp only at at' ei c hS hJ em
    subst ei
    obtain rfl : m = run v := em
    cases e : anyOf fun r : Fin 4 → Salt => joined r = b ∧ r v.p = v.r with
    | none =>
      refine .pure (r := ()) ?_ (by simp only [front, en, Option.bind_some, e]; rfl) left
      simp only [host, es, Option.elim_some]
      split
      · exact (join_form ‹_›).elim fun r hr => (anyOf_none.1 e r hr).elim
      · rfl
    | some r =>
      obtain ⟨rfl, er⟩ := anyOf_spec e
      obtain ⟨all, key⟩ := Option.ne_none_iff_exists'.1 fun k => by rw [(h.early.2 k).1] at es; cases es
      let pid := g (.inr (.inl (.pool v.S v.J r))); let i := v.S v.p
      let P := made (s.keepers i).s (K.φ g 0) v pid
      have e1 : host K g a x (.inr (.join j (joined r))) s =
          .pure ((), { s with runs := s.runs.set j none, keepers := update s.keepers i ((s.keepers i).keep P).1 }) := by
        simp only [host, es, Option.elim_some]
        erw [join_typed (K.reads g 0 drawn) _ hS hJ er]
      have e2 : (front a (.inr (.join j (joined r))) n).serve (handler a x) σ = H (.pool v.S v.J r) >>= fun pid =>
          let y := (n.keepers i).keep (bareP (made (s.keepers i).s (K.φ g 0) v pid))
          (if y.2.isOk then (·, { n with runs := n.runs.set j none, keepers := update n.keepers i y.1 }) <$> move (.keep k r)
            else pure ((), { n with runs := n.runs.set j none })).serve (handler a x) σ := by
        simp only [front, en, Option.bind_some, e]; rfl
      have e3 : (n.keepers i).keep (bareP P) = (bare ((s.keepers i).keep P).1, ((s.keepers i).keep P).2) := h.notes i ▸ bare_keep ..
      by_cases ok : ((s.keepers i).keep P).2.isOk
      · refine .pure e1 (n' := { n with runs := n.runs.set j none, keepers := update n.keepers i (bare ((s.keepers i).keep P).1) })
          (c' := { σ with runs := σ.runs.set k none, keepers := update σ.keepers i ((σ.keepers i).keep pid ⟨v.S, v.p, pid, v.J, 0, ⟨none⟩⟩) }) ?_ ?_
        · rw [e2]
          show fixed g (Prog.serve _ (if Except.isOk ((n.keepers i).keep (bareP P)).2 then _ else _) σ) = _
          rw [e3, if_pos ok]
          erw [serve_move (.keep k r)]
          simp only [answer, Ogive.Pairs.keep, at', Option.join_some, Option.filter_some, er, decide_true, if_true, Option.elim_some]
          rfl
        · have is : PoolIs (⟨K, g, a, n.t, σ.key.getD 0, fit, drawn⟩ : World Y) i P pid ⟨v.S, v.p, pid, v.J, 0, ⟨none⟩⟩ := by
            have := made_is (W := ⟨K, g, a, n.t, all, fit, drawn⟩) hS hJ pid
            rw [← (h.key all key).2 i] at this
            rwa [key]
          refine { left with
            ideal := by simpa only [List.length_set] using h.ideal
            early := ⟨h.early.1, fun k => nomatch key.symm.trans k⟩
            runs := ⟨runs_cleared left.runs.1 (set_gone h.runs.2 en), left.runs.2⟩
            key := fun z hz => ⟨(h.key z hz).1, fun l => ?_⟩, notes := fun l => ?_, tidy := fun l => ?_, holds := fun l cl => ?_ } <;>
            rcases eq_or_ne l i with rfl | ne <;> first | simp only [update_of_ne ne] | simp only [update_self]
          · exact (show (Keeper.keep _ P).1.s = _ by unfold Keeper.keep; split <;> rfl).trans ((h.key z hz).2 _)
          · exact (h.key z hz).2 _
          · exact h.notes _
          · exact (h.tidy _).keep _ rfl
          · exact h.tidy _
          · exact (h.holds _ cl).keep ok is
          · exact h.holds _ cl
      · rw [show ((s.keepers i).keep P).1 = s.keepers i by
          unfold Keeper.keep at ok ⊢; split; exacts [(ok (by rw [if_pos ‹_›]; rfl)).elim, rfl], update_eq_self] at e1
        refine .pure e1 ?_ left
        rw [e2]
        show fixed g (Prog.serve _ (if Except.isOk ((n.keepers i).keep (bareP P)).2 then _ else _) σ) = _
        rw [e3, if_neg ok]; rfl
end Refine.Ogive.Play.Pairs
