import Refine.Pingo.Proof.Plays.Folds
import Refine.Pingo.Proof.Plays.Chunks
/-! # Roots -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open _root_.Pingo.Relation (Entry Leaf Later Shared)
open _root_.Pingo renaming Stage → MStage, Pool → MPool, Block → MBlock, Roots → MRoots, Pick → MPick, Proof → MProof
open Refine.Pingo.Signer (sizes leafOf kappaWidths entryWidths)
open Common (Prog call sample each Two)
open Common.Threshold (onOracles)
open List (ofFn)
namespace Pl
variable {Γ : Family} {W : World Γ} {α β γ : Type}

/-- Steps that read nothing, of which one stops with the outcome o. -/
theorem mapM_stop (g : α → P β) (O : Option (Except Abort (List β × Bytes)) → Prop) (S : α → Prop)
    (hS : ∀ i, S i → ∀ (f : β → P (List β)) s, O ((g i >>= f) s).run)
    (hO : ∀ (p : P (List β)) (f : List β → List β) s, O (p s).run → O ((p >>= fun t => pure (f t)) s).run) :
    ∀ l : List α, (∀ i ∈ l, S i ∨ ∃ a, Fwd (g i) a []) → (∃ i ∈ l, S i) → ∀ s, O (l.mapM g s).run
  | [], _, h, _ => by simp at h
  | i :: l, hl, h, s => by
    rw [List.mapM_cons]
    by_cases q : S i
    · exact hS i q _ s
    · obtain ⟨a, e⟩ := (hl i (by simp)).resolve_left q
      rw [show s = [] ++ s from rfl, e.next]
      exact hO _ _ s (mapM_stop g O S hS hO l (fun j hj => hl j (by simp [hj])) (by simpa [q] using h) s)
theorem draws_mem {draw : ℕ → Option (α × ℕ)} : ∀ {n i p}, Glaze.draws draw n i = some p → ∀ x ∈ p.1, ∃ i j, draw i = some (x, j)
  | 0, _, _, h => by cases h; simp
  | n + 1, i, p, h => by
    rw [Glaze.draws] at h
    obtain ⟨q, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨r, e', h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    intro x hx
    rcases List.mem_append.1 hx with c | c
    · exact draws_mem e x c
    · cases List.mem_singleton.1 c; exact ⟨_, _, e'⟩
theorem fixes_some {pid b seed x} (h : W.K.fixes W.O pid b seed = some x) :
    x.length = W.K.size ∧ ∀ z ∈ x, z.2.length = 32 ∧ ∃ f i j, W.O.fix f i = some (z.1, j) := by
  obtain ⟨p, e, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨Glaze.draws_length e, fun z hz => ?_⟩
  obtain ⟨i, j, c⟩ := draws_mem e z hz
  obtain ⟨w, c1, c2⟩ := Option.map_eq_some_iff.1 c
  cases c2
  exact ⟨List.length_ofFn, _, _, _, c1⟩

variable (W) (pid : Dig)
def kappaOf (n : Place Γ) (t : Fin 128) : ℤ := (W.part (W.L.team n)).kappa t + value (without W.K.j (W.K.kappaPieces (ofFn pid) n W.K.j t))
def kappas (n : Place Γ) : Option (Fin 128 → ℤ) := if W.L.Uses n ∧ Γ.Active n W.K.j then some (kappaOf W pid n) else none
def leafDigs (b : Serial) (x : List (latent.Fixed × Bytes)) (k : Serial) : Dig := x[k.val]?.elim 0 fun z => fix 64 (W.point
  (.leaf pid b k (W.L.S W.K.j) (fix 32 z.2) fun e => leafOf z.1 e - e.centre + value (without W.K.j (W.K.leafPieces (ofFn pid) b W.K.j e))))
def Filled (v : Vault Γ) (b : Serial) (x : List (latent.Fixed × Bytes)) (n : ℕ) : Prop := ∀ (k : Serial) z, k.val < n → x[k.val]? = some z →
  ∃ u ∈ v.att b k, u.leaf = leafOf z.1 ∧ ofFn u.salt = z.2 ∧ W.drew z.1 u.held
variable {W pid}
theorem does_leaves (A : W.Agree) {res} (b : Serial) {seed x} (h : W.K.fixes W.O (ofFn pid) b seed = some x) (v : Vault Γ) :
    ∃ v', Act' W 0 res (below W.L.size 0 fun k => act (.leaf pid b k)) v (leafDigs W pid b x) v' ∧ Apart b v v' ∧ Filled W v' b x W.L.size := by
  obtain ⟨l, hx⟩ := fixes_some h
  rw [A.layout.2.2.1] at l
  refine Does.upTo (fun k u => Apart b v u ∧ Filled W u b x k) _ _ _ _ v ⟨Apart.rfl, fun _ _ c => absurd c (by simp)⟩
    (fun k hk => by rw [leafDigs, List.getElem?_eq_none (l ▸ hk)]; rfl) fun k hk u ⟨a, f⟩ => ?_
  have lk : k.val < x.length := l ▸ hk
  obtain ⟨ls, f0, i, j, e⟩ := hx _ (List.getElem_mem lk)
  obtain ⟨t, ht, hd⟩ := A.fix _ _ _ _ e
  refine ⟨u.put b k { leaf := leafOf x[k.val].1, salt := fix 32 x[k.val].2, held := t }, does_act ?_, a.put k _, fun k' z c hz => ?_⟩
  · rw [leafDigs, List.getElem?_eq_getElem lk]
    exact (Can.forAll _ _ fun e => can_leaf A pid b W.K.j e).seq ((Can.draw ht).seq
      ((Can.draw (PMF.mem_support_uniformOfFintype (fix 32 x[k.val].2))).seq ((can_ora (.digest _)).on _)))
  · by_cases q : k' = k
    · subst q
      rw [List.getElem?_eq_getElem lk] at hz; cases hz
      exact ⟨{ leaf := leafOf x[k'.val].1, salt := fix 32 x[k'.val].2, held := t }, by simp [Vault.put], rfl, ofFn_fix _ _ ls, hd⟩
    · have : k'.val ≠ k.val := fun e => q (Fin.ext e)
      simpa [Vault.put, Function.update_of_ne q] using f k' z (by omega) hz
theorem leaves_eq (A : W.Agree) (b : Serial) {seed x} (h : W.K.fixes W.O (ofFn pid) b seed = some x) :
    W.Leaves (x.mapIdx fun k z => fix 64 (leafName (input (ofFn pid) [b, W.K.party W.K.j]) k z.2 ((order (Sum.elim
      (fun e => leafOf z.1 e - e.centre + value (without W.K.j (W.K.leafPieces (ofFn pid) b W.K.j e))) 0)).take 258))) (leafDigs W pid b x) := by
  obtain ⟨l, hx⟩ := fixes_some h
  rw [A.layout.2.2.1] at l
  refine List.ext_getElem (by simp [l]) fun k h1 h2 => ?_
  have lk : k < x.length := by simpa using h1
  have e : (Fin.ofNat (2 ^ 16) k).val = k := Nat.mod_eq_of_lt ((l ▸ lk).trans W.L.size.2)
  rw [List.getElem_mapIdx, List.getElem_map, List.getElem_range, leafDigs, e, List.getElem?_eq_getElem lk]
  refine congrArg (fix 64) ?_
  have s : ofFn (fix 32 x[k].2) = x[k].2 := ofFn_fix _ _ (hx _ (List.getElem_mem lk)).1
  rw [World.point, s, World.named, e, ← party_eq A]
theorem does_kappas (A : W.Agree) {res v} : Act' W 0 res (every fun n => if W.L.Uses n ∧ Γ.Active n W.K.j then some <$> act (.kappa pid n) else pure none)
    v (kappas W pid) v := Does.forAll _ _ _ fun n => by
  rw [kappas]
  split
  · exact (does_act (x := .kappa pid n) ((Can.forAll _ _ fun t => can_kappa A pid n W.K.j t).on _)).on _
  · exact Does.ret _ _

/-- The step of one turn, and of one block. -/
def turnStep (W : World Γ) (pid : Bytes) (n : ℕ) : P Bytes := if Γ.Active n W.K.j then do
    let part ← orElse .Refused (W.K.part n)
    let v (t : Fin 128) := part.2 t + value (without W.K.j (W.K.kappaPieces pid n W.K.j t))
    need (∀ t, Relation.Fits (Relation.kappaSize + Γ.row.extra) (v t)) .Own
    pure (putSigned (kappaWidths Γ) (ofFn v))
  else pure []
def leavesOf (W : World Γ) (pid : Bytes) (b : ℕ) (x : List (latent.Fixed × Bytes)) : List Dig :=
  x.mapIdx fun k z => fix 64 (leafName (input pid [b, W.K.party W.K.j]) k z.2 ((order (Sum.elim
    (fun e => leafOf z.1 e - e.centre + value (without W.K.j (W.K.leafPieces pid b W.K.j e))) 0)).take 258))
def blockStep (W : World Γ) (pid fresh : Bytes) (b : ℕ) : P (Bytes × Block) := if Γ.Active b W.K.j then do
    let x ← ends (W.K.fixes W.O pid b (read (W.K.draws pid b 3 fresh) 0 32))
    pure (ofFn (W.K.root (input pid [b, W.K.party W.K.j]) (leavesOf W pid b x)), .rooted (read (W.K.draws pid b 3 fresh) 0 32) (leavesOf W pid b x))
  else pure ([], .idle)
theorem turn_run (A : W.Agree) {n : ℕ} (hn : n < Γ.turns) (ha : Γ.Active n W.K.j) : turnStep W (ofFn pid) n =
    need (∀ t, Relation.Fits (Relation.kappaSize + Γ.row.extra) (kappaOf W pid (turnOf W.K.j (.ofNat _ n)) t)) .Own >>= fun _ =>
      pure (putSigned (kappaWidths Γ) (ofFn (kappaOf W pid (turnOf W.K.j (.ofNat _ n))))) := by
  have p := A.part n ha
  rw [Nat.mod_eq_of_lt hn] at p
  unfold kappaOf
  rw [turnStep, if_pos ha, p, turnOf_ofNat A n hn]; rfl
theorem turn_fwd (A : W.Agree) {n : ℕ} (hn : n < min W.L.blocks.val Γ.turns)
    (h : Γ.Active n W.K.j → ∀ t, Relation.Fits (Relation.kappaSize + Γ.row.extra) (kappaOf W pid (turnOf W.K.j (.ofNat _ n)) t)) :
    Fwd (turnStep W (ofFn pid) n) ((kappas W pid (turnOf W.K.j (.ofNat _ n))).elim [] fun v => putSigned (kappaWidths Γ) (ofFn v)) [] := by
  have e := turnOf_ofNat A n (by omega)
  by_cases q : Γ.Active n W.K.j
  · rw [turn_run A (by omega) q, kappas, if_pos ⟨⟨by omega, by omega⟩, e.symm ▸ q⟩]
    exact fun r => need_yes (h q) _ _ _
  · rw [turnStep, if_neg q, kappas, if_neg fun c => q (e ▸ c.2)]; exact Fwd.ret _

theorem plant_follows (A : W.Agree) {ok fresh v e x} (d : Coins) (g : Dig) (cut : W.Cut d)
    (h : (W.K.roots W.O fresh (.coins (ofFn pid) e) x).run = (W.K.plant W.O (ofFn pid) (W.putCoins d, ofFn g) fresh x).run) :
    ∀ r ∈ Signer.pooling (W.K.roots W.O fresh) x (.coins (ofFn pid) e), W.Gives ok (some (d, g)) r (.started pid) v .roots := by
  have lead {out z' v'} (c : Act' W 0 (some (d, g)) (Pingo.roots W.L W.K.j pid g d) v (out, z') v') :
      Act' W 0 (some (d, g)) (Pingo.pooling W.L W.K.j .roots (.started pid)) v (out, z') v' :=
    (does_act (x := .result pid) ((can_ask (.result pid W.L)).on _)).seq c
  rw [Signer.plant, A.layout.2.1] at h
  by_cases fit : ∀ n < min W.L.blocks.val Γ.turns, Γ.Active n W.K.j →
      ∀ t, Relation.Fits (Relation.kappaSize + Γ.row.extra) (kappaOf W pid (turnOf W.K.j (.ofNat _ n)) t)
  swap
  · obtain ⟨a, ha⟩ := mapM_stop (turnStep W (ofFn pid)) (fun o => ∃ a, o = some (.error a)) (fun n => n < Γ.turns ∧ Γ.Active n W.K.j ∧
        ¬ ∀ t, Relation.Fits (Relation.kappaSize + Γ.row.extra) (kappaOf W pid (turnOf W.K.j (.ofNat _ n)) t))
      (fun n c f s => ⟨.Own, by rw [turn_run A c.1 c.2.1, run_bind, need_no c.2.2]; rfl⟩)
      (fun p f s ⟨a, c⟩ => ⟨a, by rw [run_bind, c]; rfl⟩) (List.range (min W.L.blocks.val Γ.turns))
      (fun n hn => by
        have hn := List.mem_range.1 hn
        by_cases q : Γ.Active n W.K.j → ∀ t, Relation.Fits (Relation.kappaSize + Γ.row.extra) (kappaOf W pid (turnOf W.K.j (.ofNat _ n)) t)
        · exact .inr ⟨_, turn_fwd A hn q⟩
        · exact .inl ⟨by omega, Classical.not_imp.1 q⟩)
      (by
        obtain ⟨n, c⟩ := not_forall.1 fit
        obtain ⟨c1, c2⟩ := Classical.not_imp.1 c
        exact ⟨n, List.mem_range.2 c1, by omega, Classical.not_imp.1 c2⟩) x
    refine (Does.any _ v).elim fun y ⟨v', c⟩ => pool_refuses rfl (e := a) (h.trans ((run_bind _ _ _).trans (by erw [ha]; rfl)))
      (lead ((does_kappas A).seq (Does.seq c ((Does.ret _ _).to (if_neg fun s => fit fun n hn q => ?_)))))
    have e := turnOf_ofNat A n (by omega)
    exact (s.1 (turnOf W.K.j (.ofNat _ n))).2 _ (if_pos ⟨⟨by omega, by omega⟩, e.symm ▸ q⟩)
  have f1 := fwd_mapM _ _ _ (List.range (min W.L.blocks.val Γ.turns)) fun n hn => turn_fwd A (List.mem_range.1 hn) (fit n (List.mem_range.1 hn))
  rw [show (List.range (min W.L.blocks.val Γ.turns)).flatMap (fun _ => ([] : Bytes)) = [] by simp] at f1
  replace h := h.trans (f1.next _ x)
  let seed (b : ℕ) := read (W.K.draws (ofFn pid) b 3 fresh) 0 32
  by_cases all : ∀ b < W.L.blocks.val, Γ.Active b W.K.j → ∃ y, W.K.fixes W.O (ofFn pid) b (seed b) = some y
  swap
  · refine pool_none (h.trans ((run_bind _ _ _).trans ((congrArg (· >>= _) (mapM_stop (blockStep W (ofFn pid) fresh) (· = none)
      (fun b => Γ.Active b W.K.j ∧ W.K.fixes W.O (ofFn pid) b (seed b) = none)
      (fun b c f s => by rw [blockStep, if_pos c.1, run_bind, run_bind, c.2]; rfl) (fun p f s c => by rw [run_bind, c]; rfl) _
      (fun b _ => ?_) ?_ x)).trans rfl)))
    · by_cases q : Γ.Active b W.K.j
      · cases c : W.K.fixes W.O (ofFn pid) b (seed b)
        · exact .inl ⟨q, rfl⟩
        · exact .inr ⟨_, by rw [blockStep, if_pos q, c]; exact fun r => rfl⟩
      · exact .inr ⟨_, by rw [blockStep, if_neg q]; exact Fwd.ret _⟩
    · obtain ⟨b, c⟩ := not_forall.1 all
      obtain ⟨c1, c2⟩ := Classical.not_imp.1 c
      obtain ⟨c2, c3⟩ := Classical.not_imp.1 c2
      exact ⟨b, List.mem_range.2 c1, c2, Option.eq_none_iff_forall_ne_some.2 fun y e => c3 ⟨y, e⟩⟩
  let fx (b : ℕ) := (W.K.fixes W.O (ofFn pid) b (seed b)).getD []
  have hfx (b) (hb : b < W.L.blocks.val) (q : Γ.Active b W.K.j) : W.K.fixes W.O (ofFn pid) b (seed b) = some (fx b) := by
    obtain ⟨y, e⟩ := all b hb q; simp only [fx, e, Option.getD_some]
  let lv (b : ℕ) : List Dig := leavesOf W (ofFn pid) b (fx b)
  let yb (b : ℕ) : Bytes × Block := if Γ.Active b W.K.j then
    (ofFn (W.K.root (input (ofFn pid) [b, W.K.party W.K.j]) (lv b)), .rooted (seed b) (lv b)) else ([], .idle)
  have f2 := fwd_mapM (blockStep W (ofFn pid) fresh) yb (fun _ => []) (List.range W.L.blocks.val) fun b hb => by
    simp only [yb, blockStep]
    split
    · rw [hfx b (List.mem_range.1 hb) ‹_›]; exact fun r => rfl
    · exact Fwd.ret _
  rw [show (List.range W.L.blocks.val).flatMap (fun _ => ([] : Bytes)) = [] by simp] at f2
  replace h := h.trans (f2.next _ x)
  let ym (b : Serial) : Option Dig × MBlock Γ := if b < W.L.blocks then if Γ.Active b W.K.j then
    (some (treeF (World.named pid b (W.L.S W.K.j)) (placed W.L (leafDigs W pid b (fx b))) W.L.depth 1), .rooted (leafDigs W pid b (fx b)))
    else (none, .idle) else (none, .used)
  obtain ⟨v', c, hv⟩ := Does.upTo (g' := W.table 0 (some (d, g))) (h := Vault.serve W.key.1.2 W.part W.L W.K.j)
    (fun n u => ∀ b : Serial, b.val < n → Γ.Active b W.K.j → Filled W u b (fx b) W.L.size) W.L.blocks (none, .used)
    (fun b => if Γ.Active b W.K.j then do
      let x ← below W.L.size 0 fun k => act (.leaf pid b k)
      pure (some (← tree (_root_.Pingo.nodeOf pid b (W.L.S W.K.j)) (placed W.L x) W.L.depth 1), MBlock.rooted x)
      else pure (none, MBlock.idle)) ym v (fun _ c => absurd c (by simp)) (fun b hb => if_neg (not_lt.2 hb)) fun b hb u hu => by
      simp only [ym, if_pos hb]
      split
      · obtain ⟨u', c, a, f⟩ := does_leaves A (res := some (d, g)) b (hfx b hb ‹_›) u
        refine ⟨u', c.seq ((does_tree _ _ _ _ _ _).seq (Does.ret _ _)), fun b' lt q => ?_⟩
        by_cases s : b' = b
        · exact s ▸ f
        · have : b'.val ≠ b.val := fun e => s (Fin.ext e)
          unfold Filled; rw [(a b' s).1]; exact hu b' (by omega) q
      · refine ⟨u, Does.ret _ _, fun b' lt q => hu b' ?_ q⟩
        have : b'.val ≠ b.val := fun e => ‹¬ _› (e ▸ q)
        omega
  let m : MRoots Γ := ⟨kappas W pid, fun b => (ym b).1⟩
  have sh : m.Shaped W.L W.K.j := by
    refine ⟨fun n => ⟨?_, fun u hu => ?_⟩, fun b => ?_⟩
    · simp only [m, kappas]; split <;> simp [*]
    · simp only [m, kappas] at hu
      split at hu <;> cases hu
      rename_i q
      have e : turnOf W.K.j (.ofNat _ n.val) = n := Fin.ext (turnOf_ofNat A _ q.1.1)
      exact e ▸ fit n (lt_min q.1.2 q.1.1) q.2
    · simp only [m, ym]; split_ifs <;> simp [*]
  have out : (List.map (fun n => (kappas W pid (turnOf W.K.j (.ofNat _ n))).elim [] fun v => putSigned (kappaWidths Γ) (ofFn v))
      (List.range (min W.L.blocks.val Γ.turns))).flatten ++ (((List.range W.L.blocks.val).map yb).map (·.1)).flatten = W.putRoots m := by
    rw [World.putRoots, List.flatMap_def, List.flatMap_def, List.map_map]
    congr 2
    refine List.map_congr_left fun b hb => ?_
    have hb := List.mem_range.1 hb
    have e := serial_val (W := W) hb
    simp only [Function.comp, m, ym, yb, Fin.lt_def, e, if_pos hb]
    split
    · have := leaves_eq A (.ofNat _ b) (e.symm ▸ hfx b hb ‹_›)
      rw [e] at this
      rw [root_eq, depth_eq A, show leavesAt (lv b) W.L.depth = _ from leaves_placed this, party_eq A, World.named, e]; rfl
    · rfl
  refine pool_replies rfl h (said := .roots m) (lead ((does_kappas A).seq (Does.seq c ((Does.ret _ _).to (if_pos sh)))))
    ⟨fun tr => ⟨rfl, rfl, rfl, by simp, cut, fun b hb => ?_⟩, out, sh, fun n u hu => ?_⟩ out
  · dsimp only
    rw [getElem!_pos _ _ (by simpa using hb), List.getElem_map, List.getElem_map, List.getElem_range]
    simp only [yb, ym, if_pos hb]
    split
    · have f := hfx b hb ‹_›
      have l := (fixes_some f).1.trans A.layout.2.2.1
      exact ⟨‹_›, leaves_eq A b f, fx b, f, l, fun k z hz => hv b hb ‹_› k z (l ▸ (List.getElem?_eq_some_iff.1 hz).1) hz⟩
    · assumption
  · simp only [kappas] at hu
    split at hu <;> cases hu
    rfl

theorem follows_roots : FollowsAt Γ (fun y => y = .roots) := by
  rintro W ok fresh s z v _ x rfl A hs - -
  cases s <;> cases z <;> try exact hs.elim
  case coins.started pid e pid' =>
    obtain ⟨rfl, lv⟩ := hs
    have stop : Act' W 0 none (Pingo.pooling W.L W.K.j .roots (.started pid')) v (none, .ended) v :=
      (does_act (x := .result pid') ((can_ask (.result pid' W.L)).on _)).seq (Does.ret _ _)
    simp only [World.result]
    split
    · rename_i c
      have h : (W.K.roots W.O fresh (.coins (ofFn pid') e) x).run = _ := (need_yes c.1 _ _ _).trans (get_next _ _)
      rw [c.2.choose_spec.2] at h
      exact plant_follows A _ _ c.2.choose_spec.1 h
    rename_i n
    by_cases q : W.O.verdict e = true
    · have h : (W.K.roots W.O fresh (.coins (ofFn pid') e) x).run = _ := (need_yes q _ _ _).trans (get_next _ _)
      rcases w : W.O.step e x with _ | a | c | c <;> rw [w] at h
      · exact pool_none h
      · exact pool_refuses rfl h stop
      · exact pool_refuses rfl h stop
      · obtain ⟨d, g, rfl⟩ := A.coins e x c lv w
        refine absurd ⟨q, (fun b k => if b < W.L.blocks ∧ k < W.L.size then d b k else 0, g), fun b k c => if_neg c, w.trans ?_⟩ n
        refine congrArg some (congrArg Except.ok (congrArg Sum.inr (Prod.ext (Bk.flat_congr fun b hb => List.map_congr_left fun k hk => ?_) rfl)))
        dsimp only
        rw [if_pos ⟨(Bk.ofNat_val hb).2, (Bk.ofNat_val (List.mem_range.1 hk)).2⟩]
    · exact pool_refuses rfl (need_no q _ _ _) stop
  all_goals exact pool_refuses rfl rfl (Does.ret _ _)
theorem decodes_roots : DecodesAt Γ (fun y => y = .roots) := by
  rintro W ok fresh s z v _ x r s' rfl - - -
  exact ⟨.roots, rfl, id, trivial⟩
end Pl

end Refine.Pingo
