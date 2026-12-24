import Refine.Glaze.Proof.Game.Prove
import Refine.Glaze.Proof.Releases
import Common.Tools.Ring
/-! # Answer follows the game -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Prog Two Out Dig Pad Pair call sample each)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal cells)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting

namespace Late
variable {G : Game} [Kit G] {O : Outside} {Γ : Setting} {κ : Key} {ρ : Ranges} {T : Table G} {i : Party G.ρ}
attribute [local instance] dry

theorem still_none {sent} {s : St G} {id r n l ct c o} (hr : s.2 id = some r) (hl : sent l = none) :
    Still O Γ T i sent s (.check id (n, l, ct, c, o)) false := by
  refine .map (false, s.1.2.2) (.map false (.call ?_) rfl) rfl
  simp only [adapt, Glaze.Game.Ask.pool, hr, hl]
  exact .pure _
theorem still_check {sent} {s : St G} {id r n l ct c o ℓ} (hr : s.2 id = some r) (hl : sent l = some ℓ)
    (hb : Board O Γ i (.verify (id, l, (r.lines l).1) ⟨n, ct, c, twist T r.seed l n, r.lam, o, ℓ⟩) true) :
    Still O Γ T i sent s (.check id (n, l, ct, c, o)) true := by
  refine .map (true, s.1.2.2) (.map true (.call ?_) rfl) rfl
  simp only [adapt, Glaze.Game.Ask.pool, hr, hl]
  exact .bind _ (.call rfl) (.map true (.call hb) rfl)
/-- The mask of a pair, from the table. -/
def maskOf (T : Table G) (key : B32) (ct : Dig) (n : ℕ) : Response := T (.inr (.inl (.mask key ct n)))
theorem still_respond {sent} {s : St G} {id S n ct c os} : Still O Γ T i sent s (.respond id S n ct c os)
    (Common.modq ((s.3.drawn (id, n)).elim 0 (·.2.1)) + timesShare (Γ := G) c (s.1.2.2.key.share S i) +
      ∑ l ∈ S.erase i, if i < l then maskOf T (s.1.2.2.pair l) ct n else -maskOf T (s.1.2.2.pair l) ct n) := by
  refine .bind _ (.bind _ (.forMembers (fun l => maskOf T (s.1.2.2.pair l) ct n) fun l _ => .call (.map _ (.call rfl) rfl)) (.pure _))
    (.of_eq ?_)
  congr 2
  exact Finset.sum_congr rfl fun l hl => by simp only [if_pos hl]
theorem moves_answer {s : St G} {f id b replies y l}
    (m : May (Still O Γ T i (received i (s.1, s.2) id b replies) s) (control s.1.1 i 0 (.inr (.answer id b)) s.1.2.1) (y, l)) :
    Moves O Γ T i f 0 (.inr (.answer id b replies)) s (.inner y) ⟨(s.1.1, l, s.1.2.2), s.2, s.3⟩ :=
  .dry (step_of (.map _ (.call (a := Under O Γ T i 0 s.3) (x := .inr _) (inner_still m)) rfl))

/-- The strings that replies reads, each after its length. -/
theorem replies_eq (place : ℕ) : ∀ (n : ℕ) {m t : Bytes} {rs : List Bytes},
    ((List.range n).mapM fun l => if l = place then pure [] else Parse.string : Parse (List Bytes)) m = some (rs, t) →
    rs.length = n ∧ m = ((List.range n).map fun l => if l = place then [] else le 4 (rs[l]!).length ++ rs[l]!).flatten ++ t
  | 0, m, t, rs, h => by obtain ⟨rfl, rfl⟩ := Parse.pure_some.1 h; simp
  | n + 1, m, t, rs, h => by
    rw [List.range_succ, List.mapM_append] at h
    simp only [List.mapM_cons, List.mapM_nil, Parse.bind_some, Parse.pure_some] at h
    obtain ⟨xs, u, h1, _, _, ⟨x, v, h2, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩ := h
    obtain ⟨len, e⟩ := replies_eq place n h1
    refine ⟨by simp [len], ?_⟩
    rw [e, List.range_succ, List.map_append, List.flatten_append, List.append_assoc]
    congr 1
    · exact congrArg _ (List.map_congr_left fun l hl => by
        rw [getElem!_pos (xs ++ [x]) l (by simp at hl ⊢; omega), List.getElem_append_left (by simpa [len] using hl),
          getElem!_pos xs l (by simpa [len] using hl)])
    · have : (xs ++ [x])[n]! = x := by simp [← len]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, this]
      split at h2
      · obtain ⟨-, rfl⟩ := Parse.pure_some.1 h2; simp [*]
      · rw [if_neg ‹_›]; exact Parse.string_eq h2
theorem across_erase {S : Finset (Party G.ρ)} (f : Party G.ρ → Bytes) :
    (across (S.erase i) f).flatten = (across S fun j => if j = i then [] else f j).flatten := by
  unfold across
  induction List.finRange G.ρ.N with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons, Finset.mem_erase] at ih ⊢
    by_cases h1 : a = i <;> by_cases h2 : a ∈ S <;> simp [h1, h2, ← ih] <;> simp [h1 ▸ h2, ← ih]
theorem range_places {α : Type} [Inhabited α] {S : Finset (Party G.ρ)} (F : ℕ → α) :
    (List.range S.card).map F = across S fun j => F (placeOf S j) := by
  rw [← across_get (S := S) (x := (List.range S.card).map F) (by simp)]
  exact across_congr fun j hj => by simp [placeOf_lt hj]
theorem nega_comm (a b : Fin 256 → ℤ) (k : Fin 256) : ∑ e, (if e ≤ k then a (k - e) else -a (k - e)) * b e =
    ∑ e, (if e ≤ k then b (k - e) else -b (k - e)) * a e := by
  rw [← Equiv.sum_comp (Equiv.subLeft k)]
  refine Finset.sum_congr rfl fun e _ => ?_
  have : (k - e ≤ k) ↔ e ≤ k := by rw [Fin.le_def, Fin.le_def, Fin.sub_def]; dsimp only; omega
  simp only [Equiv.subLeft_apply, this, sub_sub_cancel]
  split <;> ring
/-- The response of the code is that of the game. -/
theorem bare_eq {y : List R} {d share : Pair} (c : Chal) (hy : Flat y d) (hD : κ.scale = G.ρ.D)
    (hs : ∀ x, share.1 x = (κ.share[x.val / 256]!)[x.val % 256]!) (x : Fin (5 * 256)) :
    Pool.bare κ (chal c) y x = (Common.modq d.1 + timesShare (Γ := G) c share) x := by
  have e : (Mldsa.intProduct κ.share[x.val / 256]! (chal c))[x.val % 256]! = Common.scale c share.1 x := by
    rw [getElem!_pos (Mldsa.intProduct _ _) (x.val % 256) (Nat.mod_lt _ (by norm_num)), Mldsa.intProduct, Vector.getElem_ofFn, Common.scale, Common.ringMul]
    have := nega_comm (fun j => (κ.share[x.val / 256]!)[j]) c x.modNat
    refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) (this.trans (Finset.sum_congr rfl fun e _ => ?_))
    · simp only [chal, Fin.getElem_fin, Vector.getElem_ofFn]; rfl
    · rw [hs]
      have h1 : (finProdFinEquiv (x.divNat, e)).val / 256 = x.val / 256 := by simp [finProdFinEquiv]; omega
      have h2 : (finProdFinEquiv (x.divNat, e)).val % 256 = e.val := by simp [finProdFinEquiv]
      rw [h1, h2, getElem!_pos _ e.val e.isLt]; rfl
  rw [Pool.bare, e, ← hy.1, hD, timesShare, ← Common.modq_scale]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Common.modq, mul_comm]
  norm_cast

theorem retire_next {σ σ' : Signer} {s y} (hg : Good O Γ κ ρ σ) (hm : Mirrors O Γ κ i σ s) {b}
    (e : σ.step O Γ κ (.retire b) = some (y, σ')) : Next O Γ κ T i σ (.retire b) y σ' s := by
  refine ⟨s, by unfold Follows; rw [if_pos (.inl rfl)], hm.1, ?_⟩
  rcases onPool_cases e with ⟨-, -, rfl⟩ | ⟨p, p', hp, e', rfl⟩
  · exact hm.2
  obtain ⟨id, h, r, H⟩ := hm.2 p hp
  rcases keep_cases e' with ⟨-, rfl⟩ | ⟨a, -, g⟩
  · exact fun _ q => ⟨id, h, r, Option.some.inj q ▸ H⟩
  · obtain ⟨⟨u, p1⟩, g1, g2⟩ := ex_map.1 (run_except.1 g)
    obtain ⟨hb, -, rfl⟩ := retire_ok g1
    obtain ⟨-, rfl⟩ := Prod.mk.inj g2
    exact fun _ q => ⟨id, h, r, Option.some.inj q ▸ H.spent (hg p hp) hb (x := .used) nofun _ (.inl rfl) H.named.2.1
      ⟨rfl, rfl, rfl⟩ (fun _ _ => rfl) trivial⟩

theorem answer_next (hT : ∀ z, Reads O z (T z)) {σ σ' : Signer} {s y} (hg : Good O Γ κ ρ σ)
    (hm : Mirrors O Γ κ i σ s) {m} (e : σ.step O Γ κ (.answer m) = some (y, σ')) : Next O Γ κ T i σ (.answer m) y σ' s := by
  rcases onPool_cases e with ⟨rfl, -, rfl⟩ | ⟨p, p', hp, e', rfl⟩
  · exact .stay hm rfl
  clear e
  rcases answer_cases e' with ⟨⟨_, rfl⟩, rfl⟩ | ⟨ys, links, bd, k, sent, hlen, hid, hb, c3, rfl, rel⟩
  · exact .stay hm hp.symm
  generalize hbl : Rust.number ((m.drop 32).take 2) = b at hb c3 rel e'
  obtain ⟨id, h, r, H⟩ := hm.2 p hp
  have g := hg p hp
  have K := hm.1
  obtain ⟨card, mem, place⟩ := holds_place H K g
  have st := H.stages b hb
  have gb := g.state b hb
  rw [c3] at st gb
  obtain ⟨ct, kk, cc, os, hst, rfl, hct, ⟨pick, p1, ce⟩, hsent, lnk, d, hd, flat⟩ : ∃ ct kk cc os, h.stage b = .proved ct kk cc os ∧
      Staged O Γ p id r s.1.2.2 s.3 κ b (.proved ys links bd k sent) (.proved ct kk cc os) := by
    revert st; cases h.stage b <;> simp only [Staged, false_imp_iff]
    exact fun a => ⟨_, _, _, _, rfl, a⟩
  have pb := K.sizes.2.2.2.2.1
  have num : number b kk = b * Γ.perBlock + kk := by rw [pb]; rfl
  have head : m = str id ++ two b ++ m.drop 34 := by
    have := le_number ((m.drop 32).take 2)
    rw [List.length_take, List.length_drop, min_eq_left (by omega), hbl] at this
    rw [H.named.1, ← hid, two, this, List.append_assoc, show m.drop 34 = (m.drop 32).drop 2 by simp, List.take_append_drop,
      List.take_append_drop]
  have fin : ∀ replies said, Carries i id h.set (.answer id b replies) (.answer m) → Shows (.inner said) y →
      May (Still O Γ T i (received i (s.1, s.2) id b replies) s) (control s.1.1 i 0 (.inr (.answer id b)) s.1.2.1)
        (said, s.1.2.1.staged id h b .used) → Next O Γ κ T i σ (.answer m) y { σ with pool := some (p.put b .used) } s := by
    intro replies said carry shows mv
    refine ⟨⟨(s.1.1, s.1.2.1.staged id h b .used, s.1.2.2), s.2, s.3⟩, ?_, K.keep rfl rfl rfl,
      fun _ q => ⟨id, _, r, Option.some.inj q ▸ H.spent g hb (x := .used) nofun _ (.inr rfl)
      (l := s.1.2.1.staged id h b .used) (Function.update_self ..) ⟨rfl, rfl, rfl⟩ (fun _ n => Function.update_of_ne n ..) trivial⟩⟩
    unfold Follows
    rw [if_neg]
    · refine ⟨id, h.set, _, 0, _, s, carry, nofun, fun _ q => .inr (Option.some.inj (hp.symm.trans q) ▸ ⟨H.named.1, H.set.1⟩), rfl,
        moves_answer mv, shows, rfl, fun id' c => .inl (staged_pools H.named.2.1 id' c), fun m' hm' h' hh => ?_⟩
      obtain ⟨⟨⟩⟩ | ⟨-, _, ⟨⟩⟩ := hm'
      rw [show blockIn m = b from hbl]; exact staged_stage hh
    · rintro (c | ⟨-, c⟩)
      · cases c
      · have : (p.put b .used).state[b]! = .used := History.put_same p (g.each.2.2 ▸ hb)
        rw [Option.some.inj (c.trans hp), c3] at this; cases this
  have pre : (str id ++ two b).IsPrefix m := ⟨_, head.symm⟩
  rcases y with err | out
  · have none' : ∀ l, received i (s.1, s.2) id b (fun _ => none) l = none := fun l => by
      simp only [received, H.named.2.1, H.named.2.2, hst, Option.bind_eq_bind, Option.bind_some]
      split <;> rfl
    refine fin (fun _ => none) .refused ⟨pre, .inl fun _ => rfl⟩ trivial ?_
    simp only [Glaze.Game.control, H.named.2.1, hst]
    refine .bind _ (.forMembers (fun _ => false) fun l _ => .call (still_none H.named.2.2 (none' l))) ?_
    obtain ⟨j, hj⟩ : (h.set.erase i).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem mem, ← card, g.set.2.1]
      exact Nat.sub_pos_of_lt K.sizes.2.2.2.2.2
    rw [if_neg fun c => by simpa [hj] using c j]
    exact .pure _
  obtain ⟨rs, t, pick', r1, r2, r3, r4, rfl⟩ := release_ok rel
  obtain rfl : pick = pick' := Option.some.inj (p1.symm.trans r3)
  let A : Asked := ⟨p, t, b, kk, ys, links, bd, sent, pick, rs⟩
  obtain ⟨acc, sum⟩ := fold_ok A g.place.1 r4
  have lk := H.link
  rw [History.ready_of g (by simp [r2])] at lk
  obtain ⟨⟨seedE, lamE⟩, linksE⟩ := lk.2 t r2
  have rS := H.set.2.1
  let replies : Party G.ρ → Option ((Dig × Fin G.ρ.K × Score) × Glaze.Game.Four) :=
    fun j => some ((ct, kk, os j), fun x => field.symm (A.share Γ (placeOf h.set j) x))
  have back : ∀ j, four (fun x => field.symm (A.share Γ (placeOf h.set j) x)) = A.share Γ (placeOf h.set j) :=
    fun j => funext fun x => by simp [four]
  have other : ∀ j ∈ h.set.erase i, placeOf h.set j < p.set.length ∧ placeOf h.set j ≠ p.place ∧ p.set[placeOf h.set j]! = j.val ∧
      sent[placeOf h.set j]! = field (os j) := fun j hj => by
    have hj' := Finset.mem_of_mem_erase hj
    refine ⟨card ▸ placeOf_lt hj', fun c => Finset.ne_of_mem_erase hj (Fin.ext ?_), by rw [← H.set.1, across_placeOf hj'],
      by rw [hsent, rS, across_placeOf hj']⟩
    rw [← across_placeOf hj' (·.val), c, ← place, across_placeOf mem]
  have nlt : b * Γ.perBlock + kk < r.size := by
    rw [H.set.2.2.2]
    have := kk.isLt
    calc b * Γ.perBlock + kk < (b + 1) * Γ.perBlock := by rw [Nat.add_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ hb
  have got : ∀ l, received i (s.1, s.2) id b replies l = some fun x => field.symm (A.share Γ (placeOf h.set l) x) := fun l => by
    simp only [received, H.named.2.1, H.named.2.2, hst, Option.bind_eq_bind, Option.bind_some]
    rw [if_pos]; · rfl
    refine ⟨fun j _ => ⟨_, rfl, rfl⟩, funext fun x => field.injective ?_⟩
    have e1 := congrFun sum x
    have e2 := congrFun lnk x
    rw [show A.p.set.length = h.set.card from card, sum_places, ← Finset.add_sum_erase _ _ mem, place, Asked.share, if_pos rfl] at e1
    simp only [A, linksE, Pi.add_apply, Finset.sum_apply] at e1
    rw [getElem!_pos _ _ (by simpa using nlt), List.getElem_map, List.getElem_range] at e1
    simp only [num, rS, replies, Pi.add_apply, Finset.sum_apply, Option.elim_some, map_add, map_sum, RingEquiv.apply_symm_apply]
    exact (congrArg (· + _) e2.symm).trans e1
  have div : (b * Γ.perBlock + kk) / Γ.perBlock = b ∧ (b * Γ.perBlock + kk) % Γ.perBlock = kk := by
    have : kk.val < Γ.perBlock := by rw [pb]; exact kk.isLt
    exact ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt this, Nat.zero_add],
      by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt this]⟩
  refine fin replies (.response _) ⟨pre, .inr ⟨fun j => rs[placeOf h.set j]!, ?_, fun j hj => ⟨_, rfl, ?_⟩⟩⟩ ?_ (by
    simp only [Glaze.Game.control, H.named.2.1, hst]
    refine .bind _ (.forMembers (fun _ => true) fun l hl => .call (still_check H.named.2.2 (got l) fun _ => ?_)) ?_
    · obtain ⟨o1, o2, o3, o4⟩ := other l hl
      obtain ⟨x, hx, -, l1, l2, stm, p5, v⟩ := acc _ o1 o2
      have root : p.roots[placeOf h.set l]! = str (r.lines l).1 := by
        rw [(H.lines (by rw [History.ready_of g (by simp [r2])]; nofun)).1, rS, across_placeOf (Finset.mem_of_mem_erase hl)]
      have sh : A.share Γ (placeOf h.set l) = x.links := by rw [Asked.share, if_neg o2, show A.proved Γ _ = some x from hx]; rfl
      simp only [A, Asked.attempt, o3, o4, root] at l1 l2 p5
      obtain ⟨rot, hrot, rfl⟩ : ∃ rot, (O.expand t.seed l (b * Γ.perBlock + kk) >>= O.rounded) = some rot ∧ _ = stm := by
        unfold Pool.statement at p5
        obtain ⟨rot, a, b⟩ := Option.bind_eq_some_iff.1 p5
        exact ⟨rot, a, Option.some.inj b⟩
      have tw := hT (.inr (.inr (.tossOut r.seed l (b * Γ.perBlock + kk))))
      simp only [Reads, seedE] at tw
      refine ⟨p.blocks, x.values, x.salt, x.path, x.block, x.blockPath, x.proof, ?_⟩
      simp only [num, div.1, div.2, H.named.1]
      refine ⟨l1, l2, v ▸ congrArg (O.verify · x.proof) ?_⟩
      simp only [statement, div.1, (back l).trans sh, lamE, hct, H.named.1, ce, chal_list, twist, tw.2.2 rot hrot, ← tw.1]
    · rw [if_pos fun j => by simp]
      exact .bind _ (.call still_respond) (.pure _))
  · obtain ⟨len, e⟩ := replies_eq p.place _ (Parse.all_ok.1 r1)
    rw [across_erase]
    refine head.trans (congrArg _ ?_)
    rw [e, List.append_nil, card, range_places]
    refine congrArg _ (across_congr fun j hj => ?_)
    by_cases c : j = i
    · rw [if_pos c, if_pos (c ▸ place)]
    · rw [if_neg c, if_neg (other j (Finset.mem_erase.2 ⟨c, hj⟩)).2.1]
  · obtain ⟨o1, o2, -, o4⟩ := other j hj
    obtain ⟨x, hx, v, -⟩ := acc _ o1 o2
    have sh : A.share Γ (placeOf h.set j) = x.links := by rw [Asked.share, if_neg o2, show A.proved Γ _ = some x from hx]; rfl
    have hx' : (Pool.readProved Γ (depth (p.blocks + p.blocks * Γ.perBlock))).all rs[placeOf h.set j]! = .ok x := by
      have : (Parse.all _ rs[placeOf h.set j]!).toOption = some x := hx
      revert this; cases Parse.all _ rs[placeOf h.set j]! <;> simp [Except.toOption]
    rw [Parse.all_ok, Pool.readProved] at hx'
    simp only [Parse.bind_some, Parse.pure_some] at hx'
    obtain ⟨a, u, a1, es, u', a2, _, _, -, _, _, -, _, _, -, _, _, -, _, _, -, _, _, -, rfl, -⟩ := hx'
    dsimp only
    rw [back, sh, hct, ← o4]
    simp only [A, Pool.head, if_pos K.plain] at v
    rw [← v, (Parse.take_some.1 a1).2.1]
    dsimp only
    rw [show List.ofFn (Glaze.four es) = es.take 4 from ofFn_get es 4 (Parse.elements_shape a2).ge,
      List.take_of_length_le (Parse.elements_shape a2).le]
    exact ⟨u', by rw [Parse.take_eq a1, Parse.elements_eq a2, List.append_assoc]⟩
  · show _ = pack 23 _
    rw [Pool.respond, K.sizes.2.1, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
    refine congrArg _ (List.map_congr_left fun x _ => ?_)
    rw [Function.comp_apply]
    refine congrArg (fun v : Fq => v.val) ?_
    rw [num, show s.3.drawn _ = _ from hd, Pi.add_apply, ce,
      bare_eq cc flat K.key.2.1 (K.key.2.2.2 h.set (H.set.1.trans g.set.1)) x]
    congr 1
    rw [Pool.masks, ← H.set.1, across_eq, List.map_map, ← across_eq, across_sum, ← Finset.add_sum_erase _ _ mem, Finset.sum_apply]
    simp only [Function.comp, K.key.1, lt_irrefl, if_false, zero_add]
    refine Finset.sum_congr rfl fun l hl => ?_
    have mk := hT (.inr (.inl (.mask (s.1.2.2.pair l) ct (b * Γ.perBlock + kk))))
    simp only [Reads, hct, ← K.key.2.2.1] at mk
    by_cases c : i < l
    · rw [if_pos (show i.val < l.val from c), if_pos c]; exact (mk x).symm
    · rw [if_neg (show ¬ i.val < l.val from c), if_neg c, if_pos (by
        have := Finset.ne_of_mem_erase hl; rw [Fin.ne_iff_vne] at this; rw [Fin.lt_def] at c; omega)]
      exact congrArg _ (mk x).symm
end Late

end Refine.Glaze.Play
