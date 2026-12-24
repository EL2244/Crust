import Refine.Ogive.Witness.Desk
import Refine.Ogive.Statement
import Refine.Ogive.Statement.Runs
/-! # The runs of the translated calls, from the claims -/
noncomputable section
namespace Refine.Ogive.Witness.Whole
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ogive
open Common hiding fixed Vec
open Aeneas.Std.alloc.vec (Vec)
set_option maxRecDepth 100000

/-! ## Values of the code for given bytes -/
def vecOf {T : Type} (l : List T) : Vec T := if h : l.length ≤ Usize.max then .from l h else .new T
theorem vecOf_val {T : Type} {l : List T} (h : l.length ≤ 2 ^ 30) : (vecOf l).val = l := by
  have := usize_big
  rw [vecOf, dif_pos (by omega), alloc.vec.Vec.from_val]
def toVec (b : Bytes) : Vec U8 := vecOf (unbytes b)
theorem toVec_same {b : Bytes} (h : Brief b) : Same (toVec b) b := by rw [Same, toVec, vecOf_val (by rw [unbytes_length]; exact h), bytes_unbytes]
theorem toVecs_same {l : List Bytes} (n : l.length ≤ 2 ^ 30) (h : ∀ b ∈ l, Brief b) : Sames (vecOf (l.map toVec)) l := by
  rw [Sames, vecOf_val (by simpa), owned, List.map_map]
  exact (List.map_congr_left fun b hb => toVec_same (h b hb)).trans (List.map_id _)
theorem _root_.Refine.Ogive.Same.lent {v : Vec U8} {b} (h : Same v b) : bytes v.deref.val = b := by rw [deref_val]; exact h
theorem _root_.Refine.Ogive.Sames.lent {v : Vec (Vec U8)} {b} (h : Sames v b) : owned v.deref.val = b := by rw [deref_val]; exact h
theorem same_eq {u v : Vec U8} {b} (h : Same u b) (k : Same v b) : u = v := alloc.vec.Vec.ext _ _ (bytes_injective (h.trans k.symm))
theorem _root_.Refine.Ogive.Sames.place {v : Vec (Vec U8)} {n p b} (h : Sames v (List.replicate n b)) (hp : p < n) : Same v.val[p]! b := by
  have l : v.val.length = n := by simpa [owned] using congrArg List.length h
  have := congrArg (·[p]?) h
  rw [getElem!_pos v.val p (by omega)]
  simpa [owned, List.getElem?_eq_getElem (show p < v.val.length by omega), hp, Same] using this
theorem gave_ok {α β : Type} {R : α → β → Prop} {r : Res α} {s : Step β} {y} (h : Gave R r s) (e : s = .ok y) : ∃ x, r = .Ok x ∧ R x y := by
  subst e
  cases r with
  | Ok x => exact ⟨x, rfl, h⟩
  | Err _ => exact h.elim
theorem runs_ok {α β : Type} {R : α → β → Prop} {m : Result (Res α)} {s : Step β} {y} (h : m ⦃ r => Gave R r s ⦄) (e : s = .ok y) :
    ∃ x, m = ok (.Ok x) ∧ R x y := by
  obtain ⟨r, er, hr⟩ := spec_imp_exists h
  obtain ⟨x, rfl, hx⟩ := gave_ok hr e
  exact ⟨x, er, hx⟩
theorem moves_ok {σ τ α β : Type} {S : σ → τ → Prop} {R : α → β → Prop} {m : Result (Res α × σ)} {s : τ × Step β} {K y}
    (h : m ⦃ r x => Moves S R s r x ⦄) (e : s = (K, .ok y)) : ∃ v x, m = ok (.Ok v, x) ∧ R v y ∧ S x K := by
  obtain ⟨⟨r, x⟩, er, hr, hx⟩ := spec_imp_exists h
  subst e
  obtain ⟨v, rfl, hv⟩ := gave_ok hr rfl
  exact ⟨v, x, er, hv, hx⟩
theorem moved_ok [ogive.Ext] {α β : Type} {D} {R : α → β → Prop} {m : Result (Res α × coordinator.Coordinator)} {c s c' y}
    (h : m ⦃ r x => Moved D R c s r x ⦄) (e : s = .ok (c', y)) : ∃ v x, m = ok (.Ok v, x) ∧ R v y ∧ D x c' := by
  obtain ⟨⟨r, x⟩, er, hr⟩ := spec_imp_exists h
  subst e
  cases r with
  | Ok v => exact ⟨v, x, er, hr⟩
  | Err _ => exact hr.elim
def half (n : ℕ) : U16 := ⟨BitVec.ofNat 16 n⟩
theorem half_val {n : ℕ} (h : n < 2 ^ 16) : (half n).val = n := Nat.mod_eq_of_lt h
theorem array_of (N : Usize) {b : Bytes} (h : b.length = N.val) : ∃ a : Array U8 N, bytes a.val = b :=
  ⟨arr N (fix N.val b), by rw [bytes_arr, ofFn_fix _ _ h]⟩

variable [ogive.Ext] {τ : Terms} {S p : ℕ} {RM RT RK RD RB RS}
theorem steps_of (hM : MakingClaims toy RM RT) {x s} (hs : IsSigner x s) : ∀ (vs : List (Vec U8)) {u m a}, RM u m → m.τ = s.g.τ →
    Walks s m (owned vs) a → ∃ y, Steps x u vs y ∧ IsPool s.g.τ y a
  | [], _, _, _, _, _, w => w.elim
  | [v], u, m, a, hu, t, w => by
    obtain ⟨z, e, hz⟩ := runs_ok (hM.step u m x s v.deref hu hs (fun _ => t.symm)
      fun _ _ => ⟨fun _ _ _ _ => coins_end _, fun _ => ⟨fun _ _ _ => coins_end _, fun _ _ _ => coins_end _⟩⟩) (by rw [deref_val]; exact w)
    cases z with
    | Round _ _ => exact hz.elim
    | Kept y => exact ⟨y, e, t ▸ hz⟩
  | v :: v' :: rest, u, m, a, hu, t, ⟨m', b, e, t', _, w⟩ => by
    obtain ⟨z, e, hz⟩ := runs_ok (hM.step u m x s v.deref hu hs (fun _ => t.symm)
      fun _ _ => ⟨fun _ _ _ _ => coins_end _, fun _ => ⟨fun _ _ _ => coins_end _, fun _ _ _ => coins_end _⟩⟩) (by rw [deref_val]; exact e)
    cases z with
    | Kept _ => exact hz.elim
    | Round u' r =>
      obtain ⟨y, k, hy⟩ := steps_of hM hs (v' :: rest) hz.1 (t'.trans t) w
      exact ⟨y, ⟨u', r, e, k⟩, hy⟩
theorem relays_of (hM : MakingClaims toy RM RT) : ∀ (vs : List (List Bytes)) {u y z}, RT u y → Passes y vs z →
    (∀ v ∈ vs, v.length = 3 ∧ ∀ b ∈ v, Brief b) → ∃ ws x, Relays u ws x ∧ IsSeen y.τ x z
  | [], u, y, z, hu, w, _ => by
    obtain ⟨x, e, hx⟩ := runs_ok (hM.seen u y hu) w
    exact ⟨[], x, e, hx⟩
  | v :: rest, u, y, z, hu, ⟨y', q, e, t, w⟩, s => by
    have hv := toVecs_same (l := v) (by rw [(s v (by simp)).1]; decide) (s v (by simp)).2
    obtain ⟨⟨r, u'⟩, er, hr, -⟩ := spec_imp_exists (hM.round u y (vecOf (v.map toVec)).deref hu)
    obtain ⟨o, rfl, -, hu'⟩ := gave_ok hr (y := (y', q)) (by rw [hv.lent]; exact e)
    obtain ⟨ws, x, k, hx⟩ := relays_of hM rest hu' w fun v hv => s v (by simp [hv])
    exact ⟨_ :: ws, x, ⟨o, u', er, k⟩, t ▸ hx⟩

theorem answers (hK : KeyClaims toy) (hM : MakingClaims toy RM RT) (hB : BlockClaims toy RK) (hL : ListClaims toy RK)
    (hS : StageClaims toy RK) (hC : ChainClaims toy RK) (h : Ready τ S) (hp : p < τ.width) {d dt none : Vec U8}
    (hd : Same d (described τ)) (hdt : Same dt (data τ)) (hn : Same none []) : ∃ e : Bytes, e.length = 960 ∧ ∀ (sums sds : Bytes) (q : ℕ → Vec U8),
      sums.length = 1920 → sds.length = 48 * τ.width → Same (q 0) (order τ S).bytes → Same (q 1) (joined τ) → Same (q 2) head →
      Same (q 3) (head ++ ones (64 * τ.width) ++ sums ++ tail τ) → Same (q 4) (head ++ sds) → Same (q 5) (listed τ S) →
      ∃ r : ℕ → Vec U8, Same (r 0) (tossed τ) ∧ Same (r 1) (ones 64 ++ e ++ tail τ) ∧ Same (r 2) (gated τ) ∧ Same (r 3) (ones 64) ∧
        Answers d dt none none (p + 1) q r := by
  obtain ⟨s, es, hs⟩ := recover_toy h.toTame (h.place hp).2.2
  obtain ⟨sd, hsd⟩ := array_of 32#usize (b := seed (p + 1)) (by simp [seed])
  obtain ⟨x, ex, hx⟩ := runs_ok (hK.recover sd d.deref dt.deref) (by rw [hsd, hd.lent, hdt.lent]; exact es)
  obtain ⟨m, rest, a, em, tm, w, short, ha⟩ := pool_toy h.toWhole hp hs
  obtain ⟨e, a₁, dr, le, ha₁, ec⟩ := commit_toy h hs ha [ones 16]
  refine ⟨e, le, fun sums sds q l₁ l₂ q0 q1 q2 q3 q4 q5 => ?_⟩
  have gt : s.g.τ = τ := by rw [hs.1]; rfl
  obtain ⟨fr, hfr⟩ := array_of 96#usize (b := fresh) (by decide)
  obtain ⟨⟨u, r0⟩, eu, hu, h0⟩ := runs_ok (hM.toss x s (q 0).deref fr hx) (by rw [q0.lent, hfr]; exact em)
  obtain ⟨y, ey, hy⟩ := steps_of hM hx (q 1 :: rest.map toVec) hu (tm.trans gt.symm) (a := a) (by
    have : (rest.map toVec).map (fun s => bytes s.val) = rest := by
      rw [List.map_map]; exact (List.map_congr_left fun b hb => toVec_same (short b hb)).trans (List.map_id _)
    rw [owned, List.map_cons, this, q1]; exact w)
  obtain ⟨k₀, e₀, h₀⟩ := spec_imp_exists (hB.new x s hx)
  obtain ⟨⟨⟩, k₁, e₁, -, h₁⟩ := moves_ok (hB.keep k₀ _ _ y a h₀ hy fun _ => rfl) (keep_toy hs ha)
  obtain ⟨r1, k₂, e₂, h1, h₂⟩ := moves_ok (hB.commit k₁ _ (q 2).deref h₁) (by rw [q2.lent]; exact ec)
  obtain ⟨a₂, v, ha₂, eo⟩ := open_toy h hp hs ha₁ dr [ones 16] l₁
  obtain ⟨r2, k₃, e₃, h2, h₃⟩ := moves_ok (hB.open k₂ _ (q 3).deref h₂) (by rw [q3.lent]; exact eo)
  obtain ⟨w', et⟩ := take_toy h hs ha₂ dr v [ones 16] l₂
  obtain ⟨⟨⟩, k₄, e₄, -, h₄⟩ := moves_ok (hB.take k₃ _ (q 4).deref h₃) (by rw [q4.lent]; exact et)
  obtain ⟨mu, el⟩ := listed_toy h hs ha₂ ⟨ones 16, S, 0, ones 64, w', dr⟩ ⟨rfl, rfl, rfl⟩ [ones 16]
  have lq : (q 5).deref.length ≤ cap := by
    have := congrArg List.length q5.lent
    simp [listed] at this; simp only [Slice.length, deref_val, this]; decide
  have five : ∃ r3 k₅, (list.Keeper.list k₄ (q 5).deref x.g.did x.g.gid x.i y.set none.deref none.deref = ok (.Ok r3, k₅) ∨
      list.Keeper.help k₄ (q 5).deref = ok (.Ok r3, k₅)) ∧ Same r3 (ones 64) ∧ RK k₅ ⟨s, [a₂], [], [], [⟨ones 16, ones 16,
        ones 64, mu, slots τ, [⟨ones 16, S, 0, ones 64, w', dr⟩], .listed, [], ones 64, 0, .new (ones 64), .new⟩], [ones 16]⟩ := by
    by_cases ap : has (approvers τ) (p + 1)
    · obtain ⟨r3, k₅, e₅, k⟩ := moves_ok (hL.approve k₄ _ (q 5).deref x.g.did x.g.gid x.i y.set none.deref none.deref h₄ lq) (by
        rw [q5.lent, hn.lent, hx.group.names.1, hx.group.names.2.1, hx.party.1, hy.set.2.1, ha.set, Keeper.list, h.list, ok_bind,
          need_pos ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
          ok_bind, el]; rfl)
      exact ⟨r3, k₅, .inl e₅, k⟩
    · obtain ⟨r3, k₅, e₅, k⟩ := moves_ok (hL.help k₄ _ (q 5).deref h₄ lq) (by
        rw [q5.lent, Keeper.help, h.list, ok_bind, need_pos (by rw [hs.2]; exact ap), ok_bind, el]; rfl)
      exact ⟨r3, k₅, .inr e₅, k⟩
  obtain ⟨r3, k₅, e₅, h3, h₅⟩ := five
  obtain ⟨b, z, sb, eb⟩ := tested_toy hp hs ha₂ ⟨ones 16, S, 0, ones 64, w', dr⟩ mu [ones 16]
  have six : ∃ r4 k₆, stage.Keeper.score k₅ (toVec b).deref = ok (.Ok r4, k₆) ∨ chain.Keeper.flags k₅ (toVec b).deref = ok (.Ok r4, k₆) := by
    rcases eb with eb | eb
    · obtain ⟨⟨r, k₆⟩, e₆, k, -⟩ := spec_imp_exists (hS.score k₅ _ (toVec b).deref h₅)
      obtain ⟨r4, rfl, -⟩ := gave_ok k (by rw [(toVec_same sb).lent]; exact eb)
      exact ⟨r4, k₆, .inl e₆⟩
    · obtain ⟨⟨r, k₆⟩, e₆, k, -⟩ := spec_imp_exists (hC.flags k₅ _ (toVec b).deref h₅)
      obtain ⟨r4, rfl, -⟩ := gave_ok k (by rw [(toVec_same sb).lent]; exact eb)
      exact ⟨r4, k₆, .inr e₆⟩
  obtain ⟨r4, k₆, e₆⟩ := six
  exact ⟨fun k => [r0, r1, r2, r3, r4][k]!, h0, h1, h2, h3, sd, x, fr, u, _, y, k₀, k₁, k₂, k₃, k₄, k₅, k₆, toVec b, ex,
    hx.party.1.trans hs.2, eu, ey, e₀, e₁, e₂, e₃, e₄, e₅, e₆⟩

theorem steers (hK : KeyClaims toy) (hM : MakingClaims toy RM RT) (hD : DeskClaims toy RD RB) (hS : SessionClaims toy RD RS)
    (h : Ready τ S) {d dt none : Vec U8} (hd : Same d (described τ)) (hdt : Same dt (data τ)) (hn : Same none []) (e : ℕ → Bytes)
    (he : ∀ p < τ.width, (e p).length = 960) : ∃ (sums sds : Bytes) (all : ℕ → Vec U8) (q : ℕ → Vec (Vec U8)),
      sums.length = 1920 ∧ sds.length = 48 * τ.width ∧ Same (all 0) (order τ S).bytes ∧ Sames (q 1) (List.replicate τ.width (joined τ)) ∧
      Same (all 2) head ∧ Sames (q 3) (List.replicate τ.width (head ++ ones (64 * τ.width) ++ sums ++ tail τ)) ∧
      Same (all 4) (head ++ sds) ∧ Same (all 5) (listed τ S) ∧ ∀ r : ℕ → Vec (Vec U8), Sames (r 0) (List.replicate τ.width (tossed τ)) →
        Sames (r 1) (upTo τ.width fun p => ones 64 ++ e p ++ tail τ) → Sames (r 2) (List.replicate τ.width (gated τ)) →
        Sames (r 3) (List.replicate τ.width (ones 64)) → Steers τ.form d dt none none all q r := by
  have w4 : τ.width ≤ 4 := by rcases τ.width_cases with e | e <;> omega
  have hS16 : S < 2 ^ 16 := h.serves.1.trans_le (Nat.pow_le_pow_right (by decide) h.fit.N.2.1)
  obtain ⟨box, ec, -⟩ := check_toy h.toTame
  obtain ⟨g, eg, hg⟩ := runs_ok (hK.group d.deref dt.deref) (y := grp τ) (by rw [hd.lent, hdt.lent, ec]; rfl)
  obtain ⟨y₀, y₁, vs, eb, er, t₁, ps, short⟩ := relay_toy h.toWhole
  obtain ⟨⟨u₀, a0⟩, e₀, hu₀, h0⟩ := runs_ok (hM.begin g _ (half S) (half 16) (half (order τ S).kits) hg) (by
    rw [half_val hS16, half_val (by decide), half_val (n := (order τ S).kits) (show (if τ.form = .three then 16 else 0) < 2 ^ 16 by split <;> decide)]; exact eb)
  have v0 := toVecs_same (l := List.replicate τ.width (tossed τ)) (by simp; omega) fun b hb => by
    rw [List.eq_of_mem_replicate hb, tossed]; split <;> simp [Brief]
  obtain ⟨⟨r, u₁⟩, e₁, hr, -⟩ := spec_imp_exists (hM.round u₀ y₀ (vecOf ((List.replicate τ.width (tossed τ)).map toVec)).deref hu₀)
  obtain ⟨q1, rfl, h1, hu₁⟩ := gave_ok hr (y := (y₁, _)) (by rw [v0.lent]; exact er)
  obtain ⟨ws, z, e₂, hz⟩ := relays_of hM vs hu₁ ps short
  obtain ⟨c₀, e₃, h₀⟩ := runs_ok (hD.new g _ (half S) hg) (y := ⟨grp τ, S, [], [], []⟩) (by
    rw [half_val hS16, Coordinator.new, need_pos (show (grp τ).τ.Serves S from h.serves)]; rfl)
  obtain ⟨id, c₁, e₄, hid, h₁⟩ := moved_ok (hD.keep c₀ _ _ z _ h₀ hz (fun _ => t₁)) desk_keep
  obtain ⟨⟨s₁, a2⟩, c₂, e₅, ⟨hs₁, h2⟩, h₂⟩ := moved_ok (hD.commit c₁ _ id 1#usize h₁) (by rw [hid]; exact desk_commit)
  have lr : (upTo τ.width fun p => ones 64 ++ e p ++ tail τ).length = τ.width := by simp [upTo]
  obtain ⟨sums, l₁, eo⟩ := committed_toy h lr fun p hp => ⟨e p, he p hp, by rw [getElem!_pos _ p (by rw [lr]; exact hp)]; simp [upTo]⟩
  have v1 := toVecs_same (l := upTo τ.width fun p => ones 64 ++ e p ++ tail τ) (by omega) fun b hb => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
    rw [Brief, tail]; split <;> simp [he p (List.mem_range.1 hp)]
  obtain ⟨⟨s₂, q3⟩, e₆, hs₂, h3⟩ := runs_ok (hD.committed c₂ _ s₁ _ (vecOf _).deref h₂ hs₁ fun _ => rfl) (by rw [v1.lent]; exact eo)
  obtain ⟨sds, w, l₂, ed⟩ := opened_desk h l₁
  have v2 := toVecs_same (l := List.replicate τ.width (gated τ)) (by simp; omega) fun b hb => by
    rw [List.eq_of_mem_replicate hb, gated]; split <;> simp [Brief]
  obtain ⟨a4, c₃, e₇, h4, h₃⟩ := moved_ok (hD.opened c₂ _ s₂ _ (vecOf _).deref h₂ hs₂ (fun _ => rfl) (show 0 < cap by decide))
    (by rw [v2.lent]; exact ed)
  obtain ⟨t, el, ht⟩ := list_desk h w
  have ap : approvers τ < 2 ^ 16 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) h.fit.N.2.2.2.2
    rw [approvers]; omega
  obtain ⟨pl, hpl⟩ : ∃ x : session.Plan, plan x = ⟨1, 1, 1, slots τ⟩ :=
    ⟨⟨1#usize, 1#usize, 1#usize, if τ.form = .slots then 1#usize else 0#usize⟩, by rw [slots, plan]; split <;> rfl⟩
  obtain ⟨⟨x, a5⟩, c₄, e₈, ⟨hx, h5⟩, h₄⟩ := moved_ok (hS.list c₃ _ id (half (approvers τ)) pl none.deref none.deref h₃ (by
    have := congrArg List.length hn.lent
    simp only [bytes_length] at this; rw [Slice.length, this]; decide)) (by rw [hid, half_val ap, hpl, hn.lent]; exact el)
  obtain ⟨⟨c', n⟩, en⟩ := step_desk h ht
  have v3 := toVecs_same (l := List.replicate τ.width (ones 64)) (by simp; omega) fun b hb => by
    rw [List.eq_of_mem_replicate hb]; simp [Brief]
  obtain ⟨nx, c₅, e₉, -⟩ := moved_ok (hS.step _ x t c₄ _ (vecOf _).deref hx h₄ (fun _ => rfl) (Nat.zero_le _)) (by rw [v3.lent]; exact en)
  refine ⟨sums, sds, fun k => [a0, a0, a2, a2, a4, a5][k]!, fun k => if k = 1 then q1 else q3, l₁, l₂, h0, h1, h2, h3, h4, h5,
    fun r r0 r1 r2 r3 => ?_⟩
  have same {u v : Vec (Vec U8)} {b} (hu : Sames u b) (hv : Sames v b) : u = v := by
    exact alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 (fun a b k => same_eq (b := bytes b.val) k rfl) (hu.trans hv.symm))
  refine ⟨g, _, _, _, u₀, u₁, ws, z, c₀, c₁, c₂, c₃, c₄, c₅, id, s₁, s₂, _, pl, x, nx, eg, hg.terms.form, e₀, ?_, e₂, e₃, e₄, e₅, ?_, ?_, e₈, ?_⟩
  · rw [same r0 v0]; exact e₁
  · rw [same r1 v1]; exact e₆
  · rw [same r2 v2]; exact e₇
  · rw [same r3 v3]; exact e₉

omit [ogive.Ext] in
theorem runs_at (h₁ : Recovers) (h₂ : Makes) (h₃ : Keeps) (h₄ : Coordinates) (h : Ready τ S) (ld : Brief (described τ) ∧ Brief (data τ)) :
    Runs τ.form τ.width := by
  letI := outside
  obtain ⟨-, hK⟩ := h₁ toy computes
  obtain ⟨RM, RT, hM⟩ := h₂ toy computes
  obtain ⟨RK, hB, hL, hS, hC⟩ := h₃ toy computes
  obtain ⟨RD, RB, RS, hD, hE⟩ := h₄ toy computes
  have w4 : τ.width ≤ 4 := by rcases τ.width_cases with e | e <;> omega
  have hn := toVec_same (b := []) (by simp [Brief])
  choose! e le he using fun p hp => answers (p := p) hK hM hB hL hS hC h hp (toVec_same ld.1) (toVec_same ld.2) hn
  obtain ⟨sums, sds, all, q, l₁, l₂, a0, q1, a2, q3, a4, a5, k⟩ := steers hK hM hD hE h (toVec_same ld.1) (toVec_same ld.2) hn e le
  choose! r r0 r1 r2 r3 hr using fun p hp => he p hp sums sds (fun k => if k = 1 ∨ k = 3 then (q k).val[p]! else all k) l₁ l₂ a0
    (q1.place hp) a2 (q3.place hp) a4 a5
  have val (k) : (vecOf (upTo τ.width (r · k))).val = upTo τ.width (r · k) := vecOf_val (by simp [upTo]; omega)
  have all (k) (f : ℕ → Bytes) (hf : ∀ p < τ.width, Same (r p k) (f p)) : Sames (vecOf (upTo τ.width (r · k))) (upTo τ.width f) := by
    rw [Sames, val, owned, upTo, List.map_map]; exact List.map_congr_left fun p hp => hf p (List.mem_range.1 hp)
  have flat (b : Bytes) : (upTo τ.width fun _ => b) = List.replicate τ.width b := by simp [upTo]
  refine ⟨outside, toy, computes, coins_end, _, _, _, _, _, q, fun k => vecOf (upTo τ.width (r · k)),
    k _ (flat _ ▸ all 0 _ r0) (all 1 _ r1) (flat _ ▸ all 2 _ r2) (flat _ ▸ all 3 _ r3), fun p hp => ⟨fun k _ => ?_, ?_⟩⟩
  · exact (congrArg List.length (val k)).trans ((List.length_map _).trans List.length_range)
  · have : (fun k => (vecOf (upTo τ.width (r · k))).val[p]!) = r p := funext fun k => by
      rw [val, getElem!_pos _ p (by simpa [upTo])]; simp [upTo]
    rw [this]; exact hr p hp

/-! ## The three forms -/
def slotted : Terms := ⟨.slots, row₁₃, 3, 4, 3⟩
omit [ogive.Ext]
theorem slotted_tame : Tame slotted := ⟨pairs_fit, rfl, reads pairs_fit (by decide +kernel), by
  rw [if_neg (by decide)]; exact Rime.Live.check_zero _ _ _ _ (by decide)⟩
theorem asks_of (τ : Terms) (S : ℕ) (h : (order τ S).bytes.length = (if τ.form = .three then 70 else 68) ∧
    (order τ S).bytes.take 64 = ones 64 ∧ num (order τ S).bytes 64 2 = S ∧ num (order τ S).bytes 66 2 = 16 ∧
    (if τ.form = .three then num (order τ S).bytes 68 2 else 0) = (order τ S).kits) :
    Order.read τ.form (order τ S).bytes = .ok (order τ S) := by
  obtain ⟨a, b, c, d, e⟩ := h
  rw [Order.read, need_pos a, ok_bind, pure_ok, b, c, d, e]; rfl
theorem list_of (τ : Terms) (S : ℕ) (h : (listed τ S).length = 27 ∧ num (listed τ S) 21 1 = 0 ∧ num (listed τ S) 22 1 = 1 ∧
    num (listed τ S) 26 1 = 0 ∧ num (listed τ S) 23 1 = 0 ∧ num (listed τ S) 24 2 = 0 ∧ num (listed τ S) 16 2 = S ∧
    num (listed τ S) 18 2 = approvers τ ∧ num (listed τ S) 20 1 = slots τ ∧ (listed τ S).take 16 = ones 16) :
    readList (listed τ S) = .ok ⟨S, approvers τ, [], [], ones 16, slots τ, [(ones 16, 0)]⟩ := by
  obtain ⟨a, b, c, d, e, f, g, i, j, k⟩ := h
  unfold readList
  simp [a, b, c, d, e, f, g, i, j, k, upTo, need, Fips204.part]
theorem filters (S T : ℕ) : (members S).filter (has T ·) = (members S).filter (fun i => T.testBit (i - 1)) ∧
    (members S).filter (¬ has T ·) = (members S).filter fun i => !T.testBit (i - 1) := by
  constructor <;> refine List.filter_congr fun i hi => ?_ <;> have := mem_members.1 hi <;> simp [has, this.1, this.2.1]
theorem three_ready : Ready three 7 :=
  ⟨⟨three_tame, ⟨by unfold Within; decide, by rw [size, members_eq]; decide, .inl rfl⟩, by rw [Terms.places, if_pos (by rfl), members_eq]; decide, rfl, rfl,
    asks_of _ _ (by decide), fun _ => ⟨rfl, rfl⟩⟩, by decide +kernel, list_of _ _ (by decide), by decide, by rw [size, members_eq]; decide⟩
theorem pairs_ready : Ready pairs 15 :=
  ⟨⟨pairs_tame, ⟨by unfold Within; decide, by rw [size, members_eq]; decide, .inr (by rw [size, members_eq]; decide)⟩,
    by rw [Terms.places, if_neg (by decide), (filters _ _).1, (filters _ _).2, members_eq]; decide, rfl, rfl,
    asks_of _ _ (by decide), fun e => nomatch e⟩, by decide +kernel, list_of _ _ (by decide), by decide, by rw [size, members_eq]; decide⟩
theorem slotted_ready : Ready slotted 15 :=
  ⟨⟨slotted_tame, ⟨by unfold Within; decide, by rw [size, members_eq]; decide, .inr (by rw [size, members_eq]; decide)⟩,
    by rw [Terms.places, if_neg (by decide), (filters _ _).1, (filters _ _).2, members_eq]; decide, rfl, rfl,
    asks_of _ _ (by decide), fun e => nomatch e⟩, by decide +kernel, list_of _ _ (by decide), by decide, by rw [size, members_eq]; decide⟩
theorem short_data (h : τ.Fit) (hN : τ.N ≤ 4) : Brief (described τ) ∧ Brief (data τ) := by
  have d : (described τ).length = 8 + 2592 * τ.N := by simp [described, keys, Terms.parties, List.length_flatten, Function.comp_def]; omega
  have b : τ.blocks.length ≤ 4 := by rw [h.blocks_length]; split <;> omega
  have sum (f : ℕ → ℕ) (hf : ∀ j, f j ≤ 2 ^ 14) : (τ.parties.map f).sum ≤ 2 ^ 16 := by
    refine (List.sum_le_card_nsmul _ (2 ^ 14) (by simpa using fun j _ => hf j)).trans ?_
    simp [Terms.parties]; omega
  have i := sum τ.idsLen fun j => by
    have : (τ.dealt j).length ≤ τ.blocks.length := List.length_filter_le ..
    rw [Terms.idsLen]; split <;> omega
  have c := sum τ.certLen fun j => by
    have : (τ.held j).length ≤ τ.blocks.length := List.length_filter_le ..
    rw [Terms.certLen, Terms.secretLen, Terms.boxedKeys]; split <;> omega
  exact ⟨by rw [Brief, d]; omega, by simp [Brief, data, published, d]; omega⟩
theorem runs_of (h₁ : Recovers) (h₂ : Makes) (h₃ : Keeps) (h₄ : Coordinates) : Runs .three 3 ∧ Runs .pairs 4 ∧ Runs .slots 4 :=
  ⟨runs_at h₁ h₂ h₃ h₄ three_ready (short_data three_fit (by decide)), runs_at h₁ h₂ h₃ h₄ pairs_ready (short_data pairs_fit (by decide)),
    runs_at h₁ h₂ h₃ h₄ slotted_ready (short_data pairs_fit (by decide))⟩
end Refine.Ogive.Witness.Whole
