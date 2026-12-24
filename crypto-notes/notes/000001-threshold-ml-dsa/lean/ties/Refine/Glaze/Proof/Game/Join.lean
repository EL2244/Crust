import Refine.Glaze.Proof.Game.Links
/-! # Pool1 follows the game -/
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

theorem mapM_each {α : Type} [Inhabited α] {f : ℕ → Run α} : ∀ {n} {y : List α}, ((List.range n).mapM f).Gives y →
    y.length = n ∧ ∀ k < n, (f k).Gives y[k]!
  | 0, y, h => by rw [List.range_zero, List.mapM_nil, run_pure] at h; simp [← h]
  | n + 1, y, h => by
    rw [List.range_succ, List.mapM_append] at h
    simp only [run_bind, run_pure, List.mapM_cons, List.mapM_nil] at h
    obtain ⟨a, ha, _, ⟨b, hb, _, rfl, rfl⟩, rfl⟩ := h
    obtain ⟨l, e⟩ := mapM_each ha
    refine ⟨by simp [l], fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c | rfl
    · rw [show (a ++ [b])[k]! = a[k]! by simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (l ▸ c)]]; exact e k c
    · rw [show (a ++ [b])[k]! = b by simp [← l]]; exact hb

theorem root_length (H : Hash) (l : List Bytes) (h : 2 ≤ l.length) : (root (levels H l)).length = 64 := by
  obtain ⟨d, hd⟩ : ∃ d, depth l.length = d + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (Nat.clog_pos (by omega) h)).symm⟩
  have le : l.length ≤ 2 ^ (d + 1) := hd ▸ Nat.le_pow_clog (by omega) _
  have two := iterate_up_length H d (d + 1) (l ++ .replicate (2 ^ (d + 1) - l.length) (.replicate 64 0)) (by simp; omega) (by omega)
  simp only [root, levels, hd, List.length_map, List.length_range, Nat.add_sub_cancel]
  rw [getElem!_pos _ (d + 1) (by simp), List.getElem_map, List.getElem_range, Function.iterate_succ_apply', up, two]
  simp [node, Mldsa.read]

theorem admit_request {σ : Signer} {m id set blocks coins} (h : admit O Γ κ σ m = .ok (id, set, blocks, coins)) :
    id.length = 32 ∧ m = id ++ two set.length ++ (set.map two).flatten ++ two blocks := by
  unfold admit at h
  obtain ⟨⟨id', set', blocks'⟩, hp, h⟩ := ex_bind.1 h
  simp only [ex_bind, need_ok, orElse_ok, ex_pure, exists_const, Prod.mk.injEq] at h
  obtain ⟨-, -, -, -, -, held, -, -, -, rfl, rfl, rfl, -⟩ := h
  rw [Parse.all_ok] at hp
  simp only [Parse.bind_some, Parse.guard_some, Parse.pure_some, Prod.mk.injEq] at hp
  obtain ⟨_, _, h0, t, _, ht, _, _, ⟨rfl, rfl⟩, x, _, hx, n, _, hn, ⟨rfl, rfl, rfl⟩, rfl⟩ := hp
  have l := Parse.many_shape hx
  refine ⟨(Parse.take_le h0).1, ?_⟩
  have e : (x.map Rust.number).map two = x := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id x]
    exact List.map_congr_left fun b hb => by have := le_number b; rwa [l.2.1 b hb] at this
  rw [Parse.take_eq h0, Parse.num_eq ht, Parse.many_eq hx, Parse.num_eq hn, e, List.length_map, l.1]
  simp [two]

theorem ofFn_take (x : List ℤ) (n : ℕ) (h : n ≤ x.length) : List.ofFn (fun j : Fin n => x[j.val]!) = x.take n :=
  List.ext_getElem (by simp [h]) fun i h1 h2 => by
    have : i < x.length := by simp at h1; omega
    simp [this]
theorem entry_eq {f : Fixed} {c : Coin} {x : Glaze.Game.Coin} {a} (hx : coin x = c) (ha : List.ofFn a = κ.kappa.toList.take 128)
    (h : f.a.length = 257 ∧ (∀ v ∈ f.a, |v| < 2 ^ 31) ∧ f.j < 32 ∧ f.j' < 32) :
    before ((entryOf (G := G) a f).1, x.1, x.2.1) = κ.before f c := by
  subst hx
  simp only [before, entryOf, Key.before, coin, ZMod.val_natCast, Nat.mod_eq_of_lt h.2.2.1, Nat.mod_eq_of_lt h.2.2.2, ha]
  congr 1
  exact (ofFn_take _ _ h.1.ge).trans (List.take_of_length_le h.1.le)

theorem start_ok (hs : Shaped O Γ ρ) (hT : ∀ z, Reads O z (T z)) {σ : Signer} {s m seed id set blocks coins p} (k : Keyed O Γ κ i s)
    (ha : admit O Γ κ σ m = .ok (id, set, blocks, coins)) (hp : (Pool.make O Γ κ id set (set.idxOf κ.id) blocks coins seed).Gives p)
    (hf : ∀ x, m.take 32 = str x → s.1.2.1.pools x = none) :
    Next O Γ κ T i σ (.start m seed) (.ok (root p.tree ++ p.tossCommit ++ p.checkCommit)) ⟨none, some p, some id⟩ s := by
  obtain ⟨-, -, -, -, rise, lt, same, -, mem, -, -, -, -, -, cl, nz, -⟩ := admit_ok ha
  obtain ⟨il, rfl⟩ := admit_request ha
  obtain ⟨id, rfl⟩ := exists_str il
  obtain ⟨S, rfl⟩ := exists_set (G := G) rise fun j hj => k.sizes.2.2.2.1 ▸ lt j hj
  have hi : i ∈ S := by
    obtain ⟨j, hj, e⟩ := mem_across.1 mem
    exact (Fin.ext (e.trans k.key.1) : j = i) ▸ hj
  have tk : (str id ++ two (across S (·.val)).length ++ ((across S (·.val)).map two).flatten ++ two blocks).take 32 = str id := by
    simp [List.append_assoc]
  have new := hf id tk
  have kK := k.sizes.2.2.2.2.1
  unfold Pool.make at hp
  obtain ⟨⟨fixed, j⟩, h1, hp⟩ := run_bind.1 hp
  obtain ⟨digests, h2, hp⟩ := run_bind.1 hp
  obtain ⟨leaves, h3, hp⟩ := run_bind.1 hp
  obtain rfl := run_pure.1 hp
  have h1 := run_option.1 h1
  obtain ⟨fl, fr⟩ := draws_all (P := ρ.fixed) (hs.fix _) h1
  obtain ⟨-, fx⟩ := draws_all (P := fun x => ∃ f i j, O.fix f i = some (x, j)) (fun i x e => ⟨_, i, x.2, e⟩) h1
  obtain ⟨ka, law, -⟩ := k.lawful S same
  have cK : coins.length = blocks * G.ρ.K := by rw [cl, kK]
  obtain ⟨dl, dg⟩ := mapM_each h2
  obtain ⟨ll, lg⟩ := mapM_each h3
  dsimp only at fl fr fx dg lg ⊢
  generalize hse : ((List.range blocks).map fun b => read _ (j + 32 * b) 32) = seeds at dg lg ⊢
  generalize ((List.range coins.length).map fun b => read _ (j + 32 * blocks + Γ.salt * b) Γ.salt) = salts at lg ⊢
  generalize hf' : stream O.H "glaze/pool" _ = f at h1 ⊢
  generalize j + 32 * blocks + Γ.salt * coins.length = j'
  obtain ⟨ts, e1⟩ := exists_str (n := 32) (b := read f j' 32) (by simp [Mldsa.read])
  obtain ⟨cs, e2⟩ := exists_str (n := 32) (b := read f (j' + 32) 32) (by simp [Mldsa.read])
  have pos : 0 < blocks ∧ 0 < Γ.perBlock := ⟨Nat.pos_of_mul_pos_right (Nat.pos_of_ne_zero nz), Nat.pos_of_mul_pos_left (Nat.pos_of_ne_zero nz)⟩
  obtain ⟨rt, e3⟩ := exists_str (root_length O.H (digests ++ leaves) (by simp only [List.length_append, dl, ll, cl]; omega))
  rw [← e1, ← e2]
  choose c hc using fun n : ℕ => exists_coin coins[n]!
  let a := G.Δ.shape (G.Δ.rest s.1.2.2.key S i)
  let d (n : Fin (blocks * G.ρ.K)) := entryOf (G := G) a fixed[n.val]!
  have mem (n) (hn : n < blocks * G.ρ.K) : fixed[n]! ∈ fixed := by
    rw [getElem!_pos fixed n (by rw [fl, cK]; exact hn)]; exact List.getElem_mem _
  have hd (n : Fin (blocks * G.ρ.K)) : before ((d n).1, (c n).1, (c n).2.1) = κ.before fixed[n.val]! coins[n.val]! :=
    entry_eq (hc n) ka (hs.fixed _ (fr _ (mem n n.isLt)))
  let pads (n : Fin (blocks * G.ρ.K)) (l : Party G.ρ) : Glaze.Game.Coin :=
    if l ∈ S.erase i then T (.inr (.inr (.pads (s.1.2.2.pair l) id (min i l) (max i l) n))) else 0
  let u (n : ℕ) : Glaze.Game.Coin := if h : n < blocks * G.ρ.K then c n - signed S i (pads ⟨n, h⟩) else 0
  let r₁ : Round G := { set := S, size := blocks * G.ρ.K
                        coins := fun n => if h : n < blocks * G.ρ.K then u n + signed S i (pads ⟨n, h⟩) else 0 }
  have rc : ∀ n < blocks * G.ρ.K, r₁.coins n = c n := fun n hn => by simp [r₁, u, hn]
  let e (n : ℕ) := if h : n < blocks * G.ρ.K then some (d ⟨n, h⟩) else none
  let own : Glaze.Game.Line := (rt, T (.inr (.inr (.tossCommit id i ts))), T (.inr (.inr (.checkCommit id i cs))))
  let r₂ : Round G := { r₁ with step := 1, own, secret := ts, checkSecret := cs }
  let v : Draws.Store (Γ := G) Kit.D := { s.3 with listed := fun x => if x.1 = id then e x.2 else s.3.listed x }
  let l : Ledger G := { s.1.2.1 with pools := Function.update s.1.2.1.pools id (some { set := S, blocks }) }
  let R₂ := Function.update (Function.update s.2 id (some r₁)) id (some r₂)
  have o2 : str own.2.1 = digest O.H "glaze/toss-commit" [str id, two κ.id, str ts] := k.key.1 ▸ hT (.inr (.inr (.tossCommit id i ts)))
  have o3 : str own.2.2 = digest O.H "glaze/check-toss-commit" [str id, two κ.id, str cs] :=
    k.key.1 ▸ hT (.inr (.inr (.checkCommit id i cs)))
  have leaf : ∀ n (hn : n < blocks * G.ρ.K), ∃ values, O.leaf (context (str id) κ.id (n / Γ.perBlock)) seeds[n / Γ.perBlock]!
      (before ((d ⟨n, hn⟩).1, (c n).1, (c n).2.1)) = some (some values) ∧
      leaves[n]! = O.leafDigest (context (str id) κ.id (n / Γ.perBlock)) (n % Γ.perBlock) values salts[n]! := fun n hn => by
    obtain ⟨x, a, b⟩ := run_bind.1 (lg n (by rwa [cl, kK]))
    exact ⟨x, (hd ⟨n, hn⟩).symm ▸ run_call.1 a, (run_pure.1 b).symm⟩
  have binds : Binds O Γ (id, i, rt) (fun n => (e n).map fun x => (x.1, (r₁.coins n).1, (r₁.coins n).2.1)) blocks (seeds[·]!) := by
    refine ⟨digests, leaves, e3, dl, ll.trans cl, fun n hn => ?_⟩
    rw [kK] at hn
    obtain ⟨x, a, b⟩ := leaf n hn
    refine ⟨((d ⟨n, hn⟩).1, (c n).1, (c n).2.1), by simp [e, hn, rc n hn], ?_⟩
    dsimp only
    rw [← k.key.1]
    refine ⟨?_, x, _, a, b⟩
    rw [hd ⟨n, hn⟩]
    exact run_call.1 (dg _ (Nat.div_lt_of_lt_mul (by rwa [kK, Nat.mul_comm])))
  have hR : R₂ id = some r₂ := Function.update_self ..
  letI := source O G (some f)
  refine ⟨⟨(s.1.1, l, s.1.2.2), R₂, v⟩, ?_, k.keep rfl rfl rfl, fun q hq => ⟨id, { set := S, blocks }, r₂, ?_⟩⟩
  · unfold Follows
    rw [if_neg (by simp)]
    refine ⟨id, S, .pool1 id S blocks, 0, .line own, s, by simp [Carries, across_map], by rintro _ _ ⟨⟩; exact tk.symm, fun _ _ => .inl rfl, rfl, ?_,
      by rw [← e3, ← o2, ← o3]; rfl, rfl, fun id' c' => ?_, by simp⟩
    · rw [streamOf, hf']
      refine May.serve_map (.done, (s.1.1, l, s.1.2.2), R₂) v (.serve_call ?_) (by simp [hR, r₂])
      refine .map (((.done, l), s.1.2.2, v), R₂) ?_ rfl
      dsimp only
      rw [Glaze.Game.control, if_pos ⟨new, hi, k.listed S same⟩]
      refine May.serve_bind (true, s.1.2.2, v) R₂ ?_ (.serve_pure rfl)
      rw [Draws.operate]
      refine .serve_bind true (Function.update s.2 id (some r₁)) (.serve_call ?_) ?_
      · rw [adapt]
        exact .bind (some u) (may_ask trivial) (.bind pads (.each _ fun n => .forMembers _ fun l _ => may_ora _) (.pure _))
      · refine .serve_bind d _ (.serve_sample _ _ ⟨f, rfl, .fixed (cK ▸ h1) (law _)⟩) ?_
        rw [if_pos]
        · refine .serve_bind () R₂ (.serve_call ?_) (.serve_pure rfl)
          simp only [adapt, Ask.pool, Function.update_self]
          refine .bind rt (may_ask ⟨blocks, (seeds[·]!), ?_⟩) (.bind ts (.sample _ ⟨f, rfl, .bytes _ _ e1⟩) (.bind cs (.sample _ ⟨f, rfl, .bytes _ _ e2⟩)
            (.bind _ (may_ora _) (.bind _ (may_ora _) (.pure _)))))
          simpa only [Option.map_map, Function.comp_def] using binds
        · intro n x hx t
          beta_reduce at hx
          split at hx
          · rename_i hn
            obtain rfl := Option.mem_some_iff.1 hx
            obtain ⟨y, a, -⟩ := leaf n hn
            have := k.fits _ _ _ y (by rw [a]; rfl)
            simp only [before, List.forall_mem_ofFn_iff] at this
            exact this t
          · cases hx
    · by_cases c'' : id' = id
      · exact .inr (by rw [c'']; exact congrArg some tk)
      · exact .inl (by simpa [l, c''] using c')
  · obtain rfl := Option.mem_some_iff.1 hq
    refine ⟨⟨rfl, Function.update_self .., hR⟩, ⟨rfl, rfl, rfl, by rw [kK]⟩, ⟨e3, o2, o3, rfl, rfl⟩,
      ⟨(seeds[·]!), by simpa only [v, if_true] using binds, fun _ _ _ => rfl⟩, fun c => (c rfl).elim, rfl, rfl, fun b hb => ?_⟩
    have hb : b < blocks := hb
    show Staged O Γ _ id r₂ s.1.2.2 v κ b (List.replicate blocks Block.fresh)[b]! .fresh
    rw [getElem!_pos _ b (by simpa using hb), List.getElem_replicate]
    intro n hn
    have lt : b * Γ.perBlock + n < blocks * G.ρ.K := by rw [← kK]; nlinarith
    refine ⟨(congrArg coin (rc _ lt)).trans (hc _), fx _ (mem _ lt), a, by simp [v, e, d, lt], ?_⟩
    show before (_, (r₁.coins _).1, (r₁.coins _).2.1) = _
    rw [rc _ lt]
    exact hd ⟨_, lt⟩

end Refine.Glaze.Play
