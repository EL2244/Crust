import Refine.Glaze.Proof.Game.Links
/-! # Pool7 follows the game -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Prog Two Out Dig Pad Pair call sample each)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal cells)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting

variable {G : Game} [Kit G] {O : Outside} {Γ : Setting} {κ : Key} {ρ : Ranges} {T : Table G} {i : Party G.ρ}

theorem opened_any {p : Pool} {m t sum} (h : p.opened O m = .ok (t, sum)) : ∃ commits, p.link = .settling t commits ∧
    ∃ x : List (F3 × Bytes), x.length = p.set.length ∧ (∀ v ∈ x, v.2.length = 32) ∧ m = x.flatMap (fun v => putF3 v.1 ++ v.2) ∧
    (∀ i < p.set.length, checkCommit O.H p.id p.set[i]! x[i]!.1 x[i]!.2 = commits[i]!) ∧ (x.map (·.1)).sum = sum := by
  unfold Pool.opened at h
  split at h
  · simp only [ex_bind, ex_pure, Prod.mk.injEq] at h
    obtain ⟨all, h1, x, h2, _, h3, rfl, h4⟩ := h
    obtain ⟨a, -, rfl⟩ := Parse.lists_of h1
    obtain ⟨l, w, e⟩ := openings_eq h2
    exact ⟨_, ‹_›, x, l.trans a, w, e, fun i hi => by simpa [hi] using opens_all h3 i hi, h4⟩
  · exact (ex_throw.1 h).elim

theorem tag_still [Source] {s : St G} {id r} (hr : s.2 id = some r) :
    Still O Γ T i (fun _ => none) s (.tag id) (if r.step = 7 then some r.seed else none) := by
  refine .map (_, s.1.2.2) (.map _ (May.call ?_) rfl) rfl
  simp only [adapt, Ask.pool, hr]
  exact .pure _

variable (hT : ∀ z, Reads O z (T z)) {σ : Signer} {s : St G} {p : Pool} {id h r m t sum} (k : Keyed O Γ κ i s)
  (hp : σ.pool = some p) (g : PoolGood O Γ κ ρ p) (H : Holds O Γ κ i p s id h r)
include hT k hp g H

theorem opened_next (e : p.opened O m = .ok (t, sum)) : if sum = 0 then
    Next O Γ κ T i σ (.ready m) (.ok []) { σ with pool := some { p with link := .ready, toss := some t } } s
    else Next O Γ κ T i σ (.ready m) (.error .nobody) { σ with pool := none } s := by
  obtain ⟨commits, hl, x, n, w, rfl, op, rfl⟩ := opened_any e
  have lk := H.link
  have gl := g.link
  rw [hl] at lk gl
  obtain ⟨st, opn, rfl⟩ := lk
  obtain ⟨f, hf⟩ := exists_at (S := r.set) (fun l (v : Glaze.Game.Ext × B32) => (ext v.1, str v.2) = x[l]!) fun l hl => by
    obtain ⟨a, ha⟩ := exists_ext x[l]!.1
    obtain ⟨b, hb⟩ := exists_str (w x[l]! (by rw [getElem!_pos x l (n ▸ H.card ▸ hl)]; exact List.getElem_mem _))
    exact ⟨(a, b), Prod.ext ha hb⟩
  obtain rfl : x = across r.set fun j => (ext (f j).1, str (f j).2) := eq_across (n.trans H.card.symm) fun l j a => (hf l j a).symm
  have es : ((across r.set fun j => (ext (f j).1, str (f j).2)).map (·.1)).sum = 0 ↔ ∑ l ∈ r.set, (f l).1 = 0 := by
    rw [across_map, across_sum, ← extHom.map_eq_zero_iff, map_sum]; rfl
  let r' : Round G := { r with step := if ∑ l ∈ r.set, (f l).1 = 0 then 7 else 8 }
  letI := source O G none
  have mv : May (Ans O Γ T i) (r.next (trOf T s) s.1.2.2.pair i (.pool7 id f)) (some (.inner .done, r')) := by
    rw [Round.next]
    refine .bind _ (.forMembers _ fun l _ => may_ora _) (.of_eq (if_pos ⟨st, fun l hl => ?_⟩))
    obtain ⟨j, a⟩ := at_of_mem hl
    have := op j (H.card ▸ a.lt)
    rw [H.vals, a.get, a.get, a.get, ← H.named.1] at this
    beta_reduce
    rw [if_pos hl, ← str_inj, ← this]
    exact hT (.inr (.inr (.shareCommit id l (f l).1 (f l).2)))
  have car : Carries i id r.set (.pool7 id f) (.ready ((across r.set fun j => (ext (f j).1, str (f j).2)).flatMap fun v => putF3 v.1 ++ v.2)) :=
    ⟨rfl, by rw [List.flatMap_def, across_map]⟩
  have own : ∀ q ∈ σ.pool, str id = q.id ∧ across r.set (·.val) = q.set := fun q hq => by
    obtain rfl : p = q := by simpa [hp] using hq
    exact ⟨H.named.1, H.vals.symm⟩
  have tag : h.tag = none := by have := H.tag; rw [gl.1] at this; simpa using this
  have hr : (moved s id r').2 id = some r' := Function.update_self ..
  split
  · rename_i z
    have s7 : r'.step = 7 := if_pos (es.1 z)
    let l' : Ledger G := { s.1.2.1 with pools := Function.update s.1.2.1.pools id (some { h with tag := some r.seed }) }
    refine ⟨⟨(s.1.1, l', s.1.2.2), (moved s id r').2, s.3⟩, ?_, k.keep rfl rfl rfl, fun q hq => ⟨id, { h with tag := some r.seed }, r', ?_⟩⟩
    · unfold Follows
      rw [if_neg (by simp)]
      refine ⟨id, r.set, _, 0, .inner .done, s, car, nofun, fun q hq => .inr (own q hq), rfl, ?_, rfl, rfl, fun id' c => .inl ?_, by simp⟩
      · refine moves_of (.bind _ (may_pool H.named.2.2 mv) (.map _
          (May.call (a := Under O Γ T i 0 s.3) (x := .inr _) (inner_still (s := moved s id r') ?_)) rfl))
        rw [Glaze.Game.control]
        simp only [moved, H.named.2.1]
        refine .bind _ (May.call (tag_still hr)) (.of_eq ?_)
        simp [es.1 z, tag, l', r']
      · by_cases c' : id' = id
        · rw [c', H.named.2.1]; simp
        · simpa [l', c'] using c
    · obtain rfl := Option.mem_some_iff.1 hq
      have fr : ∀ b < p.blocks, p.state[b]! = .fresh := fun b => History.fresh_of g (by simp [hl, History.stage])
      refine ⟨⟨H.named.1, Function.update_self .., hr⟩, H.set, H.own, H.binds, fun _ => H.lines (by simp [hl]),
        ⟨s7, fun t' ht => Option.mem_some_iff.1 ht ▸ opn⟩, congrArg some opn.1.1, fun b hb => ?_⟩
      have := H.stages b hb
      show Staged O Γ _ id r' s.1.2.2 s.3 κ b p.state[b]! (h.stage b)
      rw [fr b hb] at this ⊢
      revert this
      cases h.stage b <;> exact fun x => x
  · rename_i z
    have s8 : r'.step = 8 := if_neg (es.not.1 z)
    refine ⟨moved s id r', ?_, k.keep rfl rfl rfl, nofun⟩
    unfold Follows
    rw [if_neg (by simp [hp])]
    refine ⟨id, r.set, _, 0, .inner .refused, s, car, nofun, fun q hq => .inr (own q hq), rfl, ?_, trivial, rfl, fun _ => .inl, by simp⟩
    refine moves_of (.bind _ (may_pool H.named.2.2 mv) (.map _
          (May.call (a := Under O Γ T i 0 s.3) (x := .inr _) (inner_still (s := moved s id r') ?_)) rfl))
    rw [Glaze.Game.control]
    simp only [moved, H.named.2.1]
    refine .bind _ (May.call (tag_still hr)) (.of_eq ?_)
    simp [s8]

end Refine.Glaze.Play
