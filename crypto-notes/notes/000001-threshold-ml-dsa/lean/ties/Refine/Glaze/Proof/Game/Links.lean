import Refine.Glaze.Proof.Game.Rounds
/-! # Pool2 to Pool6 follow the game -/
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

omit [Kit G] in
theorem thirds_flatten {S : Finset (Party G.ρ)} {all : List Bytes} (n : all.length = 3 * S.card) (f : Party G.ρ → Bytes)
    (h : ∀ l j, At S l j → all[3 * l + 0]! ++ all[3 * l + 1]! ++ all[3 * l + 2]! = f j) : all.flatten = (across S f).flatten := by
  rw [← range_across h]
  have all' : ∀ m ≤ S.card, (all.take (3 * m)).flatten =
      ((List.range m).map fun l => all[3 * l + 0]! ++ all[3 * l + 1]! ++ all[3 * l + 2]!).flatten := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.flatten_append, ← ih (by omega), Nat.mul_succ, List.take_add,
        List.drop_eq_getElem_cons (i := 3 * m) (by omega), List.drop_eq_getElem_cons (i := 3 * m + 1) (by omega),
        List.drop_eq_getElem_cons (i := 3 * m + 1 + 1) (by omega), List.take_succ_cons, List.take_succ_cons, List.take_succ_cons]
      simp [show 3 * m < all.length by omega, show 3 * m + 1 < all.length by omega, show 3 * m + 2 < all.length by omega]
  rw [← all' _ le_rfl, List.take_of_length_le n.le]

/-- The values that the code read from the stream f. -/
abbrev source (O : Outside) (G : Game) [Kit G] (f : Option Flow) : Source := ⟨fun p b => ∃ g ∈ f, Read O G g p b⟩
theorem moves_of {f run x} {s : St G} {y a b}
    (m : letI := source O G f; May (Under O Γ T i run s.3) (outer i x (s.1, s.2)) (y, a, b)) : Moves O Γ T i f run x s y ⟨a, b, s.3⟩ :=
  letI := source O G f; step_of m
theorem May.when [Source] {Q α : Type} {A : Q → Type} {a : (x : Q) → A x → Prop} {c : Prop} [Decidable c] {x y : Prog Q A α} {v}
    (hc : c) (m : May a x v) : May a (if c then x else y) v := by rwa [if_pos hc]
theorem putFours_length (x : List Four) : (putFours x).length = 24 * x.length := by
  unfold putFours
  induction x with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, putF_length]; simp; omega

variable (hT : ∀ z, Reads O z (T z)) {σ : Signer} {s : St G} {p p' : Pool} {id h r m out} (k : Keyed O Γ κ i s)
  (hp : σ.pool = some p) (g : PoolGood O Γ κ ρ p) (H : Holds O Γ κ i p s id h r)
include k hp g H

theorem echo_ok' (e : p.echo m = .ok (out, p')) : Next O Γ κ T i σ (.echo m) (.ok out) { σ with pool := some p' } s := by
  obtain ⟨hl, rfl, ⟨all, ⟨n, w, rfl⟩, e1, e2, e3, o1, o2, o3⟩, a, b, c, rfl⟩ := echo_told e
  dsimp only at n e1 e2 e3 o1 o2 o3
  rw [← H.card] at n e1 e2 e3
  have wl : ∀ l < 3 * r.set.card, (all[l]!).length = 64 := fun l hl => by
    rw [getElem!_pos all l (n ▸ hl)]; exact w _ (List.getElem_mem _)
  obtain ⟨f, hf⟩ := exists_at (S := r.set) (fun l (x : Glaze.Game.Line) => str x.1 = all[3 * l + 0]! ∧ str x.2.1 = all[3 * l + 1]! ∧
      str x.2.2 = all[3 * l + 2]!) fun l hl => by
    obtain ⟨x, hx⟩ := exists_str (wl (3 * l + 0) (by omega))
    obtain ⟨y, hy⟩ := exists_str (wl (3 * l + 1) (by omega))
    obtain ⟨z, hz⟩ := exists_str (wl (3 * l + 2) (by omega))
    exact ⟨(x, y, z), hx, hy, hz⟩
  have ea : a = across r.set fun j => str (f j).1 := e1.trans (range_across fun l j x => (hf l j x).1.symm)
  have eb : b = across r.set fun j => str (f j).2.1 := e2.trans (range_across fun l j x => (hf l j x).2.1.symm)
  have ec : c = across r.set fun j => str (f j).2.2 := e3.trans (range_across fun l j x => (hf l j x).2.2.symm)
  have own := H.own_at k g
  rw [ea, own.get, ← H.own.1, str_inj] at o1
  rw [eb, own.get, ← H.own.2.1, str_inj] at o2
  rw [ec, own.get, ← H.own.2.2.1, str_inj] at o3
  have st : r.step = 1 := by have := H.link; rwa [hl] at this
  letI := source O G none
  refine next_of (r' := { r with step := 2, lines := f }) (x := .pool2 id f) (y := .secret r.secret) k hp H rfl
    ⟨rfl, thirds_flatten n _ fun l j x => by rw [← (hf l j x).1, ← (hf l j x).2.1, ← (hf l j x).2.2]⟩
    (moves_of (may_pool H.named.2.2 ?_)) H.own.2.2.2.1.symm
    (H.next rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun b => History.fresh_of g (by simp [hl, History.stage])) ⟨ea, eb, ec⟩ rfl)
  rw [Round.next]
  rw [if_pos ⟨st, Prod.ext o1 (Prod.ext o2 o3)⟩]
  exact .bind _ (.forMembers (fun _ => ()) fun l _ => may_ask trivial) (.pure _)

omit hp k in
theorem Holds.coins (f : ∀ b < p.blocks, p.state[b]! = .fresh) : ∀ n < r.size, coin (r.coins n) = p.coins[n]! := by
  intro n hn
  rw [H.set.2.2.2] at hn
  have hb : n / Γ.perBlock < p.blocks := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have := H.stages _ hb
  rw [f _ hb] at this
  have kp : Kept O Γ p id r s.3 κ (n / Γ.perBlock) := by revert this; cases h.stage _ <;> simp [Staged]
  have := (kp (n % Γ.perBlock) (Nat.mod_lt _ g.blocks.2.2)).1
  rwa [Nat.div_add_mod'] at this

include hT
theorem toss_ok' (e : (p.tossed O Γ m).Gives (out, p')) : Next O Γ κ T i σ (.toss m) (.ok out) { σ with pool := some p' } s := by
  obtain ⟨hl, x, t, ⟨⟨n, w, rfl⟩, op⟩, ⟨hlam, hseed⟩, tl, rfl, rfl⟩ := tossed_told e
  obtain ⟨f, rfl⟩ := exists_strs (S := r.set) (n.trans H.card.symm) w
  have fr : ∀ b < p.blocks, p.state[b]! = .fresh := fun b => History.fresh_of g (by simp [hl, History.stage])
  obtain ⟨l1, l2, l3⟩ := H.lines (by simp [hl])
  have st : r.step = 2 := by have := H.link; rwa [hl] at this
  let z : Ora₂ G := .toss (trOf T s) id (onSet r.set fun l => ((r.lines l).1, (r.lines l).2.1, f l))
  have es : str (T (.inr (.inr z))) = t.seed := by
    have := hT (.inr (.inr z))
    simp only [z, Reads] at this
    rw [this, hseed, k.plain, show Γ.tr :: (none : Option Bytes).toList ++ [p.id] = [Γ.tr, p.id] from rfl, trOf_eq hT k, H.named.1, given_onSet, List.flatMap_def, List.flatMap_def, across_map, ← H.card,
      range_across (S := r.set) fun l j a => by rw [H.vals, l1, l2, a.get, a.get, a.get, a.get]]
  have el : four (T (.inr (.inr (.link (T (.inr (.inr z))))))) = t.lambda := hT (.inr (.inr (.link _))) _ (by rw [es]; exact hlam)
  letI := source O G none
  refine next_of (r' := { r with step := 3, seed := T (.inr (.inr z)), lam := T (.inr (.inr (.link (T (.inr (.inr z)))))) })
    (x := .pool3 id f) (y := .links ((List.range r.size).map fun n => (r.coins n).link (T (.inr (.inr (.link (T (.inr (.inr z))))))))) k hp H rfl
    ⟨rfl, rfl⟩ (moves_of (may_pool H.named.2.2 ?_)) ?_ (H.next rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ fr ⟨l1, l2, l3⟩ ⟨rfl, es, el⟩)
  · rw [Round.next]
    refine .bind _ (.forMembers _ fun l _ => may_ora _) ?_
    refine May.when ⟨st, fun l hl => ?_⟩ ?_
    swap
    · exact .bind _ (may_ora z) (.bind _ (may_ora _) (.pure _))
    · obtain ⟨j, a⟩ := at_of_mem hl
      have := op j (H.card ▸ a.lt)
      rw [H.vals, l2, a.get, a.get, a.get, ← H.named.1] at this
      beta_reduce
      rw [if_pos hl, ← str_inj, ← this]
      exact hT (.inr (.inr (.tossCommit id l (f l))))
  · show putFours _ = putFours _
    rw [tl, List.map_map]
    congr 1
    refine List.ext_getElem (by simp [H.set.2.2.2, g.attempts.1]) fun n h1 h2 => ?_
    have hn : n < r.size := by simpa using h2
    have := H.coins g fr n hn
    rw [getElem!_pos p.coins n (by simpa using h1)] at this
    simp only [List.getElem_map, List.getElem_range, Function.comp, ← this, ← el, coin_link]

omit hT in
theorem link_ok' (e : p.openLinks m = .ok (out, p')) : Next O Γ κ T i σ (.link m) (.ok out) { σ with pool := some p' } s := by
  obtain ⟨t, links, hl, n, rfl, rfl, rfl⟩ := openLinks_told e
  have fr : ∀ b < p.blocks, p.state[b]! = .fresh := fun b => History.fresh_of g (by simp [hl, History.stage])
  have lk := H.link
  have gl := g.link
  rw [hl] at lk gl
  have sz : links.length = r.size := by rw [n, gl.2, g.attempts.1, H.set.2.2.2]
  choose f hf using fun n : ℕ => exists_four links[n]!
  have el : links = (List.range r.size).map fun n => four (f n) :=
    List.ext_getElem (by simp [sz]) fun n h1 _ => by simp [hf, h1]
  have ml : (putFours links).length / 24 = r.size := by
    rw [← sz]
    rw [putFours_length]; omega
  letI := source O G none
  refine next_of (r' := { r with step := 4, links := f }) (x := .pool4 id f) (y := .secret r.checkSecret) k hp H rfl
    ⟨rfl, by rw [ml, ← el]⟩ (moves_of (may_pool H.named.2.2 ?_)) H.own.2.2.2.2.symm
    (H.next rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ fr (H.lines (by simp [hl])) ⟨rfl, lk.2, el⟩)
  rw [Round.next]
  rw [if_pos lk.1]
  exact .pure _

omit hT in
theorem settle_ok' (e : p.settle m = .ok (out, p')) : Next O Γ κ T i σ (.settle m) (.ok out) { σ with pool := some p' } s := by
  obtain ⟨t, share, salt, commit, commits, hl, ⟨n, w, rfl⟩, o, rfl, rfl⟩ := settle_told e
  obtain ⟨f, rfl⟩ := exists_strs (S := r.set) (n.trans H.card.symm) w
  have lk := H.link
  rw [hl] at lk
  obtain ⟨st, op, rfl, rfl, rfl⟩ := lk
  rw [(H.own_at k g).get, str_inj] at o
  letI := source O G none
  refine next_of (r' := { r with step := 6, commits := f }) (x := .pool6 id f) (y := .opening r.share r.salt) k hp H rfl
    ⟨rfl, rfl⟩ (moves_of (may_pool H.named.2.2 ?_)) rfl
    (H.next rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun b => History.fresh_of g (by simp [hl, History.stage])) (H.lines (by simp [hl]))
      ⟨rfl, op, rfl⟩)
  rw [Round.next]
  rw [if_pos ⟨st, o⟩]
  exact .pure _

omit hp g H hT k in
theorem checkPad_each {H' : Hash} {pairs : List Bytes} {me : ℕ} {pool view : Bytes} : ∀ {set : List ℕ} {a pad : F3},
    set.foldlM (fun pad other => if other = me then some pad else
      (pairPad H' pairs[other]! pool view me other).map fun x => if me < other then pad + x else pad - x) a = some pad →
    ∀ j ∈ set, j ≠ me → ∃ x, pairPad H' pairs[j]! pool view me j = some x
  | [], _, _, _ => by simp
  | j :: set, a, pad, e => by
    rw [List.foldlM_cons] at e
    obtain ⟨b, h1, h2⟩ := Option.bind_eq_some_iff.1 e
    intro l hl n
    rcases List.mem_cons.1 hl with rfl | hl
    · rw [if_neg n] at h1
      obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.1 h1
      exact ⟨x, hx⟩
    · exact checkPad_each h2 l hl n

theorem check_ok' {seed} (e : (p.check O κ m seed).Gives (out, p')) :
    Next O Γ κ T i σ (.check m seed) (.ok out) { σ with pool := some p' } s := by
  obtain ⟨t, x, rho, pad, hl, ⟨⟨n, w, rfl⟩, op⟩, ⟨hrho, hpad⟩, eo, rfl⟩ := check_told e
  obtain ⟨f, rfl⟩ := exists_strs (S := r.set) (n.trans H.card.symm) w
  have fr : ∀ b < p.blocks, p.state[b]! = .fresh := fun b => History.fresh_of g (by simp [hl, History.stage])
  obtain ⟨l1, l2, l3⟩ := H.lines (by simp [hl])
  have lk := H.link
  rw [hl] at lk
  obtain ⟨st, ⟨t1, t2⟩, t3⟩ := lk
  let z : Ora₂ G := .checkSeed id r.seed (onSet r.set fun l => ((r.lines l).2.2, f l))
  generalize hcs : digest O.H "glaze/check" _ = cs at hrho hpad
  have es : str (T (.inr (.inr z))) = cs := by
    have := hT (.inr (.inr z))
    simp only [z, Reads] at this
    rw [this, ← hcs, H.named.1, t1, given_onSet, List.flatMap_def, List.flatMap_def, across_map, ← H.card,
      range_across (S := r.set) fun l j a => by rw [H.vals, l3, a.get, a.get, a.get]]
  let zv : Ora₂ G := .view r.seed (T (.inr (.inr z))) ((List.range r.size).map r.links)
  have ev : str (T (.inr (.inr zv))) = digest O.H "glaze/check-view" [t.seed, cs, putFours t.links] := by
    have := hT (.inr (.inr zv))
    simp only [zv, Reads] at this
    rw [this, t1, es, t3, List.map_map]; rfl
  rw [← ev] at hpad
  let w (n : Fin r.size) : Fin 4 → Glaze.Game.Ext := T (.inr (.inr (.weights (T (.inr (.inr z))) n)))
  let pd (l : Party G.ρ) : Glaze.Game.Ext :=
    T (.inr (.inr (.checkPad (s.1.2.2.pair l) id (T (.inr (.inr zv))) (min i l) (max i l))))
  let share : Glaze.Game.Ext := ∑ n : Fin r.size, (r.coins n).check r.lam (r.links n) (w n) +
    signed r.set i fun l => if l ∈ r.set.erase i then pd l else 0
  have tl : t.links.length = r.size := by rw [t3]; simp
  have esh : ext share = checkShare p.coins t.lambda t.links rho + pad := by
    rw [ext_eq, map_add]
    congr 1
    · rw [map_sum, checkShare, g.attempts.1, ← H.set.2.2.2, Finset.sum_range]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← ext_eq, coin_check, H.coins g fr n n.isLt, t2]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hT (.inr (.inr (.weights _ n))) r.size n.isLt rho (by rw [es, ← tl]; exact hrho) j, t3]
      simp
    · rw [checkPad_fold _ _ _ _ _ _ _ _ hpad, zero_add, H.vals, across_map, across_sum, signed, map_sum,
        ← Finset.sum_erase (s := r.set) (a := i) (by simp [k.key.1])]
      refine Finset.sum_congr rfl fun l hl => ?_
      have ne : l.val ≠ κ.id := fun e => (Finset.mem_erase.1 hl).1 (Fin.ext (e.trans k.key.1))
      obtain ⟨y, hy⟩ := checkPad_each hpad l (by rw [H.vals]; exact mem_across.2 ⟨l, (Finset.mem_erase.1 hl).2, rfl⟩) ne
      have ey : extHom (pd l) = y := hT (.inr (.inr (.checkPad ..))) y (by
        rw [← k.key.2.2.1, H.named.1, Option.mem_def, ← hy, k.key.1]
        unfold pairPad
        rcases le_total i l with c | c <;> simp [c, Fin.le_def.1 c])
      rw [hy, if_pos hl, k.key.1] at *
      by_cases c : i < l
      · rw [if_pos c, if_pos (Fin.lt_def.1 c), ey]; rfl
      · rw [if_neg c, if_neg (fun e => c (Fin.lt_def.2 e)), if_pos (by have := Fin.lt_def.not.1 c; omega), map_neg, ey]; rfl
  obtain ⟨salt, hsalt⟩ := exists_str (n := 32) (b := read (stream O.H "glaze/check-salt" [seed, p.id, two κ.id]) 0 32)
    (by simp [Mldsa.read])
  have ec : str (T (.inr (.inr (.shareCommit id i share salt)))) = out := by
    rw [eo, ← esh, ← hsalt, ← H.named.1, k.key.1]; exact hT (.inr (.inr (.shareCommit id i share salt)))
  letI := source O G (some (stream O.H "glaze/check-salt" [seed, str id, two κ.id]))
  refine next_of (r' := { r with step := 5, share, salt, commit := T (.inr (.inr (.shareCommit id i share salt))) })
    (x := .pool5 id f) (y := .commit (T (.inr (.inr (.shareCommit id i share salt))))) k hp H rfl
    ⟨rfl, rfl⟩ (moves_of (may_pool H.named.2.2 ?_)) ec.symm
    (H.next rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ fr ⟨l1, l2, l3⟩ ⟨rfl, ⟨⟨t1, t2⟩, t3⟩, esh, hsalt, ec⟩)
  rw [Round.next]
  refine .bind _ (.forMembers _ fun l _ => may_ora _) ?_
  refine May.when ⟨st, fun l hl => ?_⟩ ?_
  swap
  · exact .bind _ (may_ora z) (.bind w (.each _ fun n => may_ora _) (.bind _ (may_ora zv)
      (.bind _ (.forMembers pd fun l _ => may_ora _) (.bind salt (.sample _ ⟨_, rfl, .bytes 0 salt (H.named.1 ▸ hsalt)⟩) (.bind _ (may_ora _) (.pure _))))))
  · obtain ⟨j, a⟩ := at_of_mem hl
    have := op j (H.card ▸ a.lt)
    rw [H.vals, l3, a.get, a.get, a.get, ← H.named.1] at this
    beta_reduce
    rw [if_pos hl, ← str_inj, ← this]
    exact hT (.inr (.inr (.checkCommit id l (f l))))

end Refine.Glaze.Play
