import Aggregate.Outer.Proof.PinnedReading.Top
import Aggregate.Outer.Proof.Reader.Climb
import Aggregate.Outer.Statement.Bytes
open Aggregate.Iop.Compile Aggregate.Iop.Fields Aggregate.Iop.Levels

namespace Aggregate.Reader
open Classical Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.KeyLists Aggregate.Iop.WordReading Aggregate.Circuit.Rounds

def Calls.Costs {O : Type} (w : Cell Srt → ℕ) (P : O → Prop) : Calls O → ℕ → Prop
  | .ret o, _ => P o
  | .call c n, k => w c ≤ k ∧ ∀ v, (n v).Costs w P (k - w c)

def wt (b : ℕ) : Cell Srt → ℕ
  | .round .. => 1
  | _ => b

def cc : ℕ := 1690

theorem Calls.Costs.mono {O : Type} {w : Cell Srt → ℕ} {P Q : O → Prop} :
    ∀ {p : Calls O} {k k' : ℕ}, p.Costs w P k → k ≤ k' → (∀ x, P x → Q x) → p.Costs w Q k'
  | .ret _, _, _, h, _, hq => hq _ h
  | .call _ _, _, _, h, hk, hq => ⟨h.1.trans hk, fun v => (h.2 v).mono (Nat.sub_le_sub_right hk _) hq⟩

def treeCost (t depth : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | h, n + 1 => min t (2 ^ (depth - h)) + treeCost t depth (h + 1) n

def levelCost (b : ℕ) : ℕ → List Lv → ℕ
  | _, [] => 0
  | before, [lv] => let n := before - lv.k
    2 * (lv.k - 1) + 1 + (1 + (b * treeCost lv.t (n + lv.rate) 0 (n + lv.rate + 1) + n))
  | before, lv :: lv' :: more => let n := before - lv.k
    2 * (lv.k - 1) + 1 + (1 + (1 + (b * treeCost lv.t (n + lv.rate) 0 (n + lv.rate + 1) + levelCost b n (lv' :: more))))

def classCost (b : ℕ) (ly : Layout) (kd : Kind) : ℕ :=
  b + (1 + (69 + 6 * ly.fv + ly.lf + ly.m + levelCost b kd.mu kd.levels))

theorem costs_all : ∀ x ∈ classes, x.1 ∈ [17, 19, 21, 23, 113, 115, 117, 119, 25, 27, 121, 123] →
    ∀ p ∈ pins, p.byte = x.1 → classCost 1 p.ly x.2 ≤ cc ∧ classCost 0 p.ly x.2 ≤ 241 := by decide +kernel

theorem costs_ok (b : Cls) (h1 : b.val ∈ [17, 19, 21, 23, 113, 115, 117, 119, 25, 27, 121, 123]) (kd : Kind)
    (h2 : kindOf b = some kd) : classCost 1 (pinOf b).ly kd ≤ cc ∧ classCost 0 (pinOf b).ly kd ≤ 241 := by
  have h := pin_mem h2
  refine costs_all _ (List.of_mem_zip h).2 h1 _ (List.of_mem_zip h).1 ?_
  have : ∀ pc ∈ pins.zip classes, pc.1.byte = pc.2.1 := by decide +kernel
  exact this _ h

theorem Calls.Costs.bind {O O' : Type} {w : Cell Srt → ℕ} {P : O → Prop} {Q : O' → Prop} {f : O → Calls O'} {k' : ℕ}
    (hf : ∀ x, P x → (f x).Costs w Q k') : ∀ {p : Calls O} {k : ℕ}, p.Costs w P k → (p.bind f).Costs w Q (k + k')
  | .ret _, _, h => (hf _ h).mono (Nat.le_add_left _ _) fun _ x => x
  | .call _ _, _, h => ⟨h.1.trans (Nat.le_add_right _ _), fun v => by
      rw [Nat.sub_add_comm h.1]
      exact Calls.Costs.bind hf (h.2 v)⟩

theorem Calls.Costs.last {O O' : Type} {w : Cell Srt → ℕ} {P : O → Prop} {f : O → O'} {Q : O' → Prop} {p : Calls O}
    {k : ℕ} (hq : ∀ x, Q (f x)) (h : p.Costs w P k) : (p.bind fun x => .ret (f x)).Costs w Q k :=
  Calls.Costs.bind (f := fun x => .ret (f x)) (k' := 0) (fun x _ => hq x) h

def Spends {A : Type} (b : ℕ) (a : Act A) (k : ℕ) (P : A → Prop := fun _ => True) : Prop :=
  ∀ t, (a t).Costs (wt b) (fun r => ∀ x ∈ r, P x.1) k

section
variable {A B : Type} {b k k' : ℕ} {P : A → Prop} {Q : B → Prop}

theorem Spends.mono {a : Act A} {P' : A → Prop} (h : Spends b a k P) (hk : k ≤ k') (hp : ∀ x, P x → P' x) :
    Spends b a k' P' := fun t => (h t).mono hk fun _ hr x hx => hp _ (hr x hx)

theorem Spends.bind {a : Act A} {f : A → Act B} (ha : Spends b a k P) (hf : ∀ x, P x → Spends b (f x) k' Q) :
    Spends b (a >>= f) (k + k') Q := fun t => Calls.Costs.bind (fun r hr => match r, hr with
      | none, _ => fun _ h => nomatch h
      | some x, hr => hf x.1 (hr x rfl) x.2) (ha t)

theorem Spends.bind0 {a : Act A} {f : A → Act B} (ha : Spends b a 0 P) (hf : ∀ x, P x → Spends b (f x) k Q) :
    Spends b (a >>= f) k Q := (ha.bind hf).mono (Nat.zero_add _).le fun _ x => x

theorem spends_pure {x : A} (h : P x) : Spends b (pure x) k P := fun _ _ e => by cases e; exact h
theorem spends_refuse : Spends b (refuse : Act A) k P := fun _ _ e => nomatch e
theorem spends_need (p : Prop) : Spends b (need p) k := by
  unfold need
  split
  · exact spends_pure trivial
  · exact spends_refuse
theorem spends_hint (n : ℕ) : Spends b (hint n) 0 := fun _ _ _ => trivial
theorem spends_absorb (w : List Word) : Spends b (absorb w) 0 := fun _ _ _ => trivial
theorem spends_recv {M : Type} (d : Decode M) : Spends b (recv d) 0 :=
  (spends_hint _).bind0 fun _ _ => (spends_absorb _).bind0 fun _ _ => spends_pure trivial

theorem spends_nonce (gv : ℕ) : Spends b (nonce gv) 0 := fun t => by
  unfold nonce
  dsimp only
  split
  · exact fun _ _ => trivial
  · exact spends_absorb _ _

theorem spends_draws {C : Type} (gv : ℕ) (d : Decode C) : Spends b (draws gv d) 1 :=
  (spends_nonce gv).bind0 fun _ _ t => by
    by_cases h : d.w ≤ 102
    · simp only [dif_pos h]
      refine ⟨?_, fun _ _ _ => trivial⟩
      cases t.link.next <;> exact le_rfl
    · simp only [dif_neg h]
      exact fun _ _ => trivial

theorem spends_walk : ∀ (p : Prot A) (ss : List Step) (gs : List ℕ), Spends b (walk p ss gs) gs.length
  | .done o, _, _ => by
    rw [walk]
    cases o
    · exact spends_refuse
    · exact spends_pure trivial
  | .send M k, ss, gs => by
    rcases ss with _ | ⟨d | d, ss⟩
    · rw [walk.eq_def]; exact spends_refuse
    · rw [walk]
      split
      · exact (spends_recv d).bind0 fun _ _ => spends_walk _ _ _
      · exact spends_refuse
    · rw [walk.eq_def]; exact spends_refuse
  | .chal C μ k, ss, gs => by
    rcases ss with _ | ⟨d | d, ss⟩
    · rw [walk.eq_def]; exact spends_refuse
    · rw [walk.eq_def]; exact spends_refuse
    · rcases gs with _ | ⟨gv, gs⟩
      · rw [walk.eq_def]; exact spends_refuse
      · rw [walk]
        split
        · exact ((spends_draws gv d).bind fun _ _ => spends_walk _ _ _).mono
            (by rw [List.length_cons, Nat.add_comm]) fun _ x => x
        · exact spends_refuse

theorem spends_loop {f : A → Act (ℕ × B)} {key : A → ℕ} {c : ℕ} (h : ∀ x, Spends b (f x) c fun y => y.1 = key x) :
    ∀ (l : List A) (acc : List (ℕ × B)), Spends b (List.mapM.loop f l acc) (c * l.length)
      fun ys => ys.map Prod.fst = acc.reverse.map Prod.fst ++ l.map key
  | [], _ => spends_pure (by simp)
  | a :: l, acc => ((h a).bind fun y hy => (spends_loop h l (y :: acc)).mono le_rfl fun ys e => by
      rw [e]; simp [hy]).mono (by rw [List.length_cons, Nat.mul_succ, Nat.add_comm]) fun _ x => x

theorem spends_mapM {f : A → Act (ℕ × B)} {key : A → ℕ} {c : ℕ} (h : ∀ x, Spends b (f x) c fun y => y.1 = key x)
    (l : List A) : Spends b (l.mapM f) (c * l.length) fun ys => ys.map Prod.fst = l.map key :=
  spends_loop h l []

def Quiet (a : Act A) : Prop := ∀ t, ∃ o, a t = .ret o

theorem Quiet.bind {a : Act A} {f : A → Act B} (ha : Quiet a) (hf : ∀ x, Quiet (f x)) : Quiet (a >>= f) := fun t => by
  obtain ⟨o, e⟩ := ha t
  show ∃ o, (a t).bind _ = _
  rw [e]
  cases o
  · exact ⟨none, rfl⟩
  · exact hf _ _

theorem quiet_pure (x : A) : Quiet (pure x : Act A) := fun _ => ⟨_, rfl⟩
theorem quiet_beside (a : ℕ × Dig) : Quiet (beside a) := Quiet.bind (fun _ => ⟨_, rfl⟩) fun _ => quiet_pure _

theorem quiet_paired : ∀ l, Quiet (paired l)
  | [] => quiet_pure _
  | [a] => (quiet_beside a).bind fun _ => quiet_pure _
  | a :: c :: l => by
    rw [paired]
    split
    · exact (quiet_paired l).bind fun _ => quiet_pure _
    · exact (quiet_beside a).bind fun _ => (quiet_paired (c :: l)).bind fun _ => quiet_pure _

theorem Quiet.spends {a : Act A} (ha : Quiet a) (h : ∀ t x t', Yields (fun _ => none) a t x t' → P x) :
    Spends b a 0 P := fun t => by
  obtain ⟨o, e⟩ := ha t
  rw [e]
  rintro x rfl
  refine h t x.1 x.2 ?_
  rw [Yields, e]
  rfl

end

def Rising (t depth h : ℕ) (l : List ℕ) : Prop :=
  l.Pairwise (· < ·) ∧ (∀ i ∈ l, i < 2 ^ (depth - h)) ∧ l.length ≤ t

theorem Rising.le {t depth h : ℕ} {l : List ℕ} (r : Rising t depth h l) : l.length ≤ min t (2 ^ (depth - h)) := by
  refine le_min r.2.2 ?_
  rw [← List.length_range (n := 2 ^ (depth - h))]
  exact (List.Nodup.subperm (r.1.imp Nat.ne_of_lt) fun i hi => List.mem_range.2 (r.2.1 i hi)).length_le

theorem spends_paired {b t depth h : ℕ} (hh : h < depth) {known : List (ℕ × Dig)}
    (r : Rising t depth h (known.map Prod.fst)) :
    Spends b (paired known) 0 fun out => Rising t depth (h + 1) (out.map Prod.fst) :=
  (quiet_paired known).spends fun _ out _ hy => by
    obtain ⟨-, -, -, p1, -, p3⟩ := yields_paired known r.1 hy
    refine ⟨p1, fun i hi => ?_, le_trans ?_ r.2.2⟩
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hi
      obtain ⟨y, hy, e⟩ := p3 z hz
      have := r.2.1 y.1 (List.mem_map_of_mem hy)
      rw [show depth - h = depth - (h + 1) + 1 by omega, pow_succ] at this
      omega
    · rw [show (known.map Prod.fst).length = (known.map fun y => y.1 / 2).length by simp]
      refine (List.Nodup.subperm (p1.imp Nat.ne_of_lt) fun i hi => ?_).length_le
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hi
      obtain ⟨y, hy, e⟩ := p3 z hz
      exact List.mem_map.2 ⟨y, hy, e.symm⟩

theorem spends_hashNode {b : ℕ} (tree : Compile.Tree) (h : ℕ) (x : ℕ × Dig × Dig) :
    Spends b (hashNode tree h x) b fun y => y.1 = x.1 := fun _ => ⟨le_rfl, fun _ _ e => by cases e; rfl⟩

theorem spends_hashLeaf {b : ℕ} (tree : Compile.Tree) (x : ℕ × List Word) :
    Spends b (hashLeaf tree x) b fun y => y.1 = x.1 := fun _ => ⟨le_rfl, fun _ _ e => by cases e; rfl⟩

theorem spends_heights {b t depth : ℕ} (tree : Compile.Tree) : ∀ (n h : ℕ) (known : List (ℕ × Dig)), h + n = depth →
    Rising t depth h (known.map Prod.fst) → Spends b ((List.range' (h + 1) n).foldlM
      (fun known h => paired known >>= fun out => out.mapM (hashNode tree h)) known) (b * treeCost t depth (h + 1) n)
  | 0, _, _, _, _ => spends_pure trivial
  | n + 1, h, known, e, r => by
    rw [treeCost, Nat.mul_add]
    refine Spends.bind (P := fun ks => Rising t depth (h + 1) (ks.map Prod.fst)) ?_ fun ks hk =>
      spends_heights tree n (h + 1) ks (by omega) hk
    refine (spends_paired (by omega) r).bind0 fun out ho => ?_
    refine (spends_mapM (spends_hashNode tree _) out).mono
      (Nat.mul_le_mul_left _ (by simpa using ho.le)) fun ks e => e ▸ ho

theorem spends_climb {b t depth : ℕ} (tree : Compile.Tree) {rows : List (ℕ × List Word)} (root : Dig)
    (r : Rising t depth 0 (rows.map Prod.fst)) :
    Spends b (climb tree depth rows root) (b * treeCost t depth 0 (depth + 1)) := by
  rw [treeCost, Nat.mul_add]
  refine Spends.bind (P := fun ks => Rising t depth 0 (ks.map Prod.fst)) ?_ fun ks hk =>
    (spends_heights tree depth 0 ks (Nat.zero_add _) hk).bind (k' := 0) fun _ _ => spends_need _
  exact (spends_mapM (spends_hashLeaf tree) rows).mono
    (Nat.mul_le_mul_left _ (by simpa using r.le)) fun ks e => e ▸ r

theorem rising_distinct {t depth : ℕ} (x : Fin t → Fin (2 ^ depth)) : Rising t depth 0 (distinct x) := by
  refine ⟨(Finset.sortedLT_sort _).pairwise, fun i hi => ?_, ?_⟩
  · obtain ⟨h, -, rfl⟩ := Finset.mem_image.1 ((Finset.mem_sort _).1 hi)
    exact (x h).2
  · rw [distinct, Finset.length_sort]
    exact Finset.card_image_le.trans (by simp)

theorem length_foldGrinds : ∀ c, (foldGrinds c).length = 2 * c + 1
  | 0 => rfl
  | c + 1 => by simp only [foldGrinds, List.length_cons, length_foldGrinds c]; omega

theorem length_frontGrinds (ly : Layout) (gm : ℕ) : (frontGrinds ly gm).length = 69 + 6 * ly.fv + ly.lf + ly.m := by
  simp [frontGrinds, List.range_succ]
  omega

theorem spends_rows {b t depth : ℕ} (x : Fin t → Fin (2 ^ depth)) (n : ℕ) (f : ℕ → List Word → List Word) :
    Spends b ((distinct x).mapM fun i => hint n >>= fun w => pure (i, f i w)) 0
      fun rows => Rising t depth 0 (rows.map Prod.fst) :=
  (spends_mapM (key := fun i => i) (c := 0) (fun _ => (spends_hint n).bind0 fun _ _ => spends_pure rfl) _).mono
    (Nat.zero_mul _).le fun rows e => by rw [e, List.map_id']; exact rising_distinct x

theorem spends_levels (b cols : ℕ) (om0 : (ℕ → E2) → E2) : ∀ (ls : List Lv) (i before : ℕ) (root : Dig)
    (st : St E2 5), Spends b (levels cols om0 i before ls root st) (levelCost b before ls)
  | [], _, _, _, _ => spends_refuse
  | [lv], i, before, root, st => by
    rw [levels, levelCost, ← length_foldGrinds]
    refine (spends_walk _ _ _).bind fun st _ => (spends_recv _).bind0 fun Go _ => (spends_draws _ _).bind fun d _ =>
      (spends_need _).bind0 fun _ _ => (spends_rows d.2.1 _ _).bind0 fun rows hr =>
        (spends_climb _ _ hr).bind fun _ _ => (spends_walk _ _ _).mono (by simp) fun _ x => x
  | lv :: lv' :: more, i, before, root, st => by
    rw [levels, levelCost, ← length_foldGrinds]
    refine (spends_walk _ _ _).bind fun st _ => (spends_recv _).bind0 fun ro _ => (spends_draws _ _).bind fun pt _ =>
      (spends_need _).bind0 fun _ _ => (spends_recv _).bind0 fun hv _ => (spends_draws _ _).bind fun d _ =>
      (spends_need _).bind0 fun _ _ => (spends_rows d.2.1 _ fun _ w => w).bind0 fun rows hr =>
        (spends_climb _ _ hr).bind fun _ _ => spends_levels b cols om0 _ _ _ _ _

theorem spends_afterStatement (b : ℕ) (S : Sys Fields.K E2 E4) (kd : Kind) (cols : ℕ) :
    Spends b (afterStatement S kd cols) (1 + (69 + 6 * S.ly.fv + S.ly.lf + S.ly.m + levelCost b kd.mu kd.levels)) := by
  rw [← length_frontGrinds S.ly kd.gm]
  exact (spends_recv _).bind0 fun _ _ => (spends_recv _).bind0 fun _ _ => (spends_draws _ _).bind fun _ _ =>
    (spends_need _).bind0 fun _ _ => (spends_recv _).bind0 fun _ _ => (spends_walk _ _ _).bind fun _ _ =>
      (spends_levels b cols _ _ _ _ _ _).bind (k' := 0) fun _ _ t => spends_need _ t

theorem parse_costs (F : Fixed Nw) (b k : ℕ)
    (hk : ∀ (c : Cls) (kd : Kind), c.val ∈ [17, 19, 21, 23, 113, 115, 117, 119, 25, 27, 121, 123] → kindOf c = some kd →
      classCost b (pinOf c).ly kd ≤ k) (id : Val) (o : Given (each F)) :
    (parse F id o).Costs (wt b) (fun _ => True) k := by
  have hb : b ≤ k := by
    obtain ⟨kd, e⟩ : ∃ kd, kindOf 17 = some kd := ⟨_, rfl⟩
    exact (Nat.le_add_right _ _).trans (hk 17 kd (by decide) e)
  refine ⟨hb, fun u => ?_⟩
  dsimp only
  split
  · rename_i h
    cases e : kindOf (o.bytes.headD 0) with
    | none => trivial
    | some kd =>
      have hm : ((o.bytes.headD 0 : Cls) : ℕ) ∈ [17, 19, 21, 23, 113, 115, 117, 119, 25, 27, 121, 123] := by
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h.2.2.1.1
        exact List.mem_map_of_mem (f := Prod.fst) (mem_of_lookup hv)
      have := hk _ kd hm e
      rw [Option.elim_some]
      refine Calls.Costs.last (fun _ => trivial) (Calls.Costs.mono (P := fun _ => True) ?_
        (Nat.le_sub_of_add_le ((Nat.add_comm _ _).le.trans this)) fun _ x => x)
      unfold outerCheck
      dsimp only
      split
      · exact Calls.Costs.last (fun _ => trivial) (spends_afterStatement b _ kd _ _)
      · trivial
  · trivial

theorem parse_calls (F : Fixed Nw) (id : Val) (o : Given (each F)) :
    (parse F id o).Costs (wt 1) (fun _ => True) cc := parse_costs F 1 cc (fun _ _ h1 h2 => (costs_ok _ h1 _ h2).1) id o

end Aggregate.Reader
