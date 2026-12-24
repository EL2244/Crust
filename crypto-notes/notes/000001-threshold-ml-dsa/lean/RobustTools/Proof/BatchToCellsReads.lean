import RobustTools.Proof.BatchToCellsDefs
import RobustTools.Proof.BatchToTurnsSpec
/-! What the reads of a step do to the box: the cells that they read, and the test that they add. -/
noncomputable section
namespace RobustTools.Proof.Batch.Boxed
open Finset Function Classical Common
open SeedEngine (Setting parts)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open Cells (Agree Local)
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching} {S : Set G.Dg} {a b : G.Table} {g n : G.Dg}
  {α β : Type}

/-! ## Cells -/

theorem agree_at (h : Agree (split G) S a b) (hg : g ∈ S) : a.src g = b.src g ∧ a.side g = b.side g ∧ a.blind g = b.blind g ∧
    a.join g = b.join g ∧ (∀ r, a.pad r g = b.pad r g) ∧ a.verdict g = b.verdict g ∧ ∀ r, a.cover r g = b.cover r g := by
  have := h g hg
  simp only [split, Equiv.coe_fn_mk, Prod.mk.injEq] at this
  exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, congrFun this.2.2.2.2.1, this.2.2.2.2.2.1, congrFun this.2.2.2.2.2.2⟩
/-- The map on tables works cell by cell. -/
def Cellwise (tbl : G.Table → G.Table) : Prop := ∀ S a b, Agree (split G) S a b → Agree (split G) S (tbl a) (tbl b)
theorem agree_mix {k k' : G.Table} (h : Agree (split G) S a b) (h' : Agree (split G) S k k') : Agree (split G) S (a.mix k) (b.mix k') := fun g hg => by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := agree_at h hg
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := agree_at h' hg
  simp only [split, Equiv.coe_fn_mk, Table.mix, a1, a2, a3, a4, a5, a6, a7, b1, b2, b3, b4, b5, b6, b7]
theorem cellwise_real (s : G.Real) (P : G.Program) : Cellwise fun t => (plugR s t).table P := fun S a b h => by
  refine agree_mix h ?_
  show Agree _ S (s.known.getD (fun _ => a) P) (s.known.getD (fun _ => b) P)
  cases s.known
  exacts [h, fun _ _ => rfl]
theorem cellwise_tableB (s : E.Sim) (P : G.Program) (rid : G.Dg) : Cellwise (tableB s P rid) := fun S a b h => by
  unfold tableB
  cases s.world rid
  exacts [fun _ _ => rfl, agree_mix h fun _ _ => rfl]

theorem message_local (L : G.Live) (j : G.H) (y : G.Entry) (z) (h : Agree (split G) {L.view.rid, L.view.now} a b) :
    L.message a j y z = L.message b j y z := by
  obtain ⟨a1, a2, -⟩ := agree_at h (g := L.view.rid) (by simp)
  obtain ⟨-, -, -, -, a5, -, a7⟩ := agree_at h (g := L.view.now) (by simp)
  have w : L.world a = L.world b := by simp only [Live.world, a1, a2]
  have c : covering L.req.prog a L.view j = covering L.req.prog b L.view j := funext fun x => by cases x <;> simp only [covering, a7]
  have p : L.padded a j y = L.padded b j y := funext fun x => by simp only [Live.padded, padding, w, c, a5]
  funext x
  simp only [Live.message, w, p]
theorem values_local (P : G.Program) (car : G.Cars) (h : Agree (split G) {g} a b) : Extra.values P g a car = Extra.values P g b car := by
  obtain ⟨a1, a2, -⟩ := agree_at h (g := g) rfl
  simp only [Extra.values, a1, a2]

/-! ## Reads -/

/-- The reads of the owner `n` on the cells `S` add the test `C`. -/
structure Reads (B B' : Bx G) (n : G.Dg) (S : Set G.Dg) (C : G.Table → Prop) : Prop where
  w : B'.w = B.w
  cur : B'.cur = B.cur
  own : ∀ g, B'.own g = B.own g ∨ (g ∈ S ∧ B.own g = none ∧ B'.own g = some n)
  other : ∀ m, m ≠ n → B'.log m = B.log m
  log : ∀ t, B'.log n t ↔ B.log n t ∧ C t
  foul : B'.foul → B.foul ∨ ∃ g ∈ S, ∃ m, B.own g = some m ∧ m ≠ n
variable {B B' B'' : Bx G} {C C' : G.Table → Prop}
theorem Reads.refl (B : Bx G) (n S) : Reads B B n S fun _ => True := ⟨rfl, rfl, fun _ => .inl rfl, fun _ _ => rfl, by simp, .inl⟩
theorem Reads.table (h : Reads B B' n S C) (m) : B'.table m = B.table m := by simp only [Cells.Box.table, h.w, h.cur]
theorem Reads.trans (h : Reads B B' n S C) (h' : Reads B' B'' n S C') : Reads B B'' n S fun t => C t ∧ C' t := by
  refine ⟨h'.w.trans h.w, h'.cur.trans h.cur, fun g => ?_, fun m q => (h'.other m q).trans (h.other m q), fun t => ?_, fun f => ?_⟩
  · rcases h.own g with e | e <;> rcases h'.own g with e' | e'
    · exact .inl (e'.trans e)
    · exact .inr ⟨e'.1, e ▸ e'.2.1, e'.2.2⟩
    · exact .inr ⟨e.1, e.2.1, e'.trans e.2.2⟩
    · exact .inr ⟨e.1, e.2.1, e'.2.2⟩
  · rw [h'.log, h.log, and_assoc]
  · rcases h'.foul f with f | ⟨g, hg, m, e, q⟩
    · exact h.foul f
    · rcases h.own g with e' | e'
      · exact .inr ⟨g, hg, m, e' ▸ e, q⟩
      · exact absurd (Option.some.inj (e.symm.trans e'.2.2)) q
theorem Reads.congr (h : Reads B B' n S C) (e : ∀ t, C t ↔ C' t) : Reads B B' n S C' := { h with log := fun t => by rw [h.log, e] }
theorem reads_one {k : Kd} {φ : G.Table → Ty E k} (hl : Local (split G) S φ) (B : Bx G) (n) :
    Reads B (B.read (split G) n S φ) n S fun t => φ t = φ (B.table n) := by
  refine ⟨rfl, rfl, fun g => ?_, fun m q => update_of_ne q _ _, fun t => by simp [Cells.Box.read], fun f => ?_⟩
  · simp only [Cells.Box.read, Cells.claim]
    split_ifs with c
    exacts [.inr ⟨c.1, c.2, rfl⟩, .inl rfl]
  · exact f.imp id fun f => f.resolve_left fun q => q hl

/-! ## Programs with reads -/

variable (X) in
def mixed (n : G.Dg) : (c : G.Hash ⊕ Rd E) → Tape G × Bx G → PMF (Two (Setting.Hash.Ans G) (fun r => Ty E r.k) c × Tape G × Bx G)
  | .inl z, s => (tape X (.hash z) s.1).map fun r => (r.1, r.2, s.2)
  | .inr r, s => .pure (r.φ (s.2.table n), s.1, s.2.read (split G) n r.S r.φ)
theorem deep_owned (c : Bool) (p : Mixed E α) (T : Tape G) (tb : Tb₁ E) (B : Bx G) :
    lawWith (deep X c) (owned (fun z => low (.hash z)) boxD n p) ((T, tb), B) =
      (lawWith (mixed X n) p (T, B)).map fun r => (r.1, (r.2.1, tb), r.2.2) := by
  rw [owned, lawWith_via]
  refine (lawWith_abs (h := mixed X n) (fun s => ((s.1, tb), s.2)) (fun x s => ?_) p (T, B)).symm
  rcases x with z | r
  · simp only [mixed, low, lawWith_call, deep, outer, tapeSeen, Lock.beside, PMF.map_comp]; rfl
  · simp only [mixed, boxD, lawWith_call, deep, Lock.beside, Cells.box, PMF.pure_map]
theorem below_up (c : Bool) (x : Plus G) (s : LowB E) : lawWith (belowB X M c) (upM x) s =
    (lawWith (deep X c) (plusB X M x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2) := by rw [upM, lawWith_call]; rfl
theorem below_box (c : Bool) (x : BoxAsk E) (s : LowB E) : lawWith (belowB X M c) (boxM x) s =
    (Cells.box (split G) c x s.2.2).map fun r => (r.1, s.1, s.2.1, r.2) := by
  rw [boxM, lawWith_call]
  simp only [belowB, under, middle, lawWith_map, boxD, lawWith_call, deep, Lock.beside, PMF.map_comp]; rfl
theorem below_hash (c : Bool) (z : G.Hash) (s : LowB E) : lawWith (belowB X M c) (upM (.hash z)) s =
    (tape X (.hash z) s.2.1.1).map fun r => (r.1, s.1, (r.2, s.2.1.2), s.2.2) := by
  rw [below_up]
  simp only [plusB, lawWith_map, low, lawWith_call, deep, outer, tapeSeen, Lock.beside, PMF.map_comp]; rfl
theorem below_owned (c : Bool) (p : Mixed E α) (s : LowB E) :
    lawWith (belowB X M c) (owned (fun z => upM (.hash z)) boxM n p) s =
      (lawWith (mixed X n) p (s.2.1.1, s.2.2)).map fun r => (r.1, s.1, (r.2.1, s.2.1.2), r.2.2) := by
  rw [owned, lawWith_via]
  refine (lawWith_abs (h := mixed X n) (fun u => (s.1, (u.1, s.2.1.2), u.2)) (fun x u => ?_) p (s.2.1.1, s.2.2)).symm
  rcases x with z | r
  · exact (PMF.map_comp ..).trans (below_hash c z (s.1, (u.1, s.2.1.2), u.2)).symm
  · refine Eq.trans ?_ (below_box c (.read n r.S r.k r.φ) (s.1, (u.1, s.2.1.2), u.2)).symm
    simp only [mixed, Cells.box, PMF.pure_map]
theorem mixed_hash (p : Prog G.Hash (Setting.Hash.Ans G) α) (T : Tape G) (B : Bx G) :
    lawWith (mixed (E := E) X n) (p.via hashP) (T, B) = (lawWith (tape X) (lift p) T).map fun r => (r.1, r.2, B) := by
  rw [lift, lawWith_via, lawWith_via]
  refine (lawWith_abs (fun T => (T, B)) (fun z T => ?_) p T).symm
  simp only [hashP, lawWith_call, mixed]

variable {T : Tape G} {j : G.H}
theorem mem_grow {φ : ℕ → (ℕ → G.K.Λ) → G.Table → G.K.Λ × G.K.Λ} (hl : ∀ k z, Local (split G) S (φ k z))
    (hz : ∀ k z z' t, (∀ i < k, z i = z' i) → φ k z t = φ k z' t) {d : ℕ} {r}
    (hr : r ∈ (lawWith (mixed (E := E) X n) (grow hashP g j (fun k z => readP ⟨.part, S, φ k z⟩) d) (T, B)).support) :
    Grows T.tab r.2.1.tab ∧ Grown r.2.1.tab g j (fun k => φ k r.1.2.1 (B.table n)) d r.1.1 r.1.2.1 ∧
      Reads B r.2.2 n S fun t => ∀ k < d, φ k r.1.2.1 t = φ k r.1.2.1 (B.table n) := by
  induction d generalizing r with
  | zero => obtain rfl := mem_lawWith_pure.1 hr; exact ⟨.refl _, .zero, (Reads.refl ..).congr (by simp)⟩
  | succ d ih =>
    rw [grow, mem_lawWith_seq] at hr
    obtain ⟨y, hy, hr⟩ := hr
    obtain ⟨h₁, h₂, h₃⟩ := ih hy
    rw [readP, lawWith_call_seq, mixed, PMF.pure_bind, hashP, lawWith_call_seq, mixed, PMF.bind_map, PMF.mem_support_bind_iff] at hr
    obtain ⟨a, ha, hr⟩ := hr
    dsimp only [Function.comp_apply] at ha hr
    obtain rfl := mem_lawWith_pure.1 hr
    have gr := (tape_later _ _ a ha).tab
    have same (k) (hk : k ≤ d) (t) : φ k (update y.1.2.1 d a.1.2) t = φ k y.1.2.1 t := hz _ _ _ _ fun i hi => update_of_ne (by omega) _ _
    refine ⟨h₁.trans gr, .succ ((h₂.mono gr).congr fun k hk => (same k hk.le _).symm) ?_, (h₃.trans (reads_one (k := .part) (hl d _) _ n)).congr fun t => ?_⟩
    · dsimp only
      rw [same d le_rfl, ← h₃.table n, (mem_tape_hash ha).1]
      exact update_self (β := fun z => Option (Setting.Hash.Ans G z)) ..
    · dsimp only
      rw [h₃.table n]
      refine ⟨fun h k hk => ?_, fun h => ⟨fun k hk => ?_, ?_⟩⟩
      · rw [same k (by omega), same k (by omega)]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with q | rfl
        exacts [h.1 k q, h.2]
      · rw [← same k hk.le, ← same k hk.le]; exact h k (by omega)
      · rw [← same d le_rfl, ← same d le_rfl]; exact h d (by omega)

variable {L : G.Live} {tbl : G.Table → G.Table}
/-- What a run has said on its view. -/
def Spoke (E : Extra G) (T : Tb G) (B B' : Bx G) (n : G.Dg) (L : G.Live) (tbl : G.Table → G.Table) (j : G.H) (o : Option G.Msg) (L' : G.Live) : Prop :=
  if L.view.len < L.req.prog.last then ∃ m z, o = some m ∧ L' = { L with sent := m } ∧ Coined T L.req.prog j (L.view.len + 1) L.view.now m z ∧
    Reads B B' n {L.view.rid, L.view.now} fun t => L.message (tbl t) j E.entry z = m
  else o = none ∧ L' = L ∧ B' = B
theorem mem_speaksP (hc : Cellwise tbl) {r} (hr : r ∈ (lawWith (mixed (E := E) X n) (speaksP L tbl j) (T, B)).support) :
    Grows T.tab r.2.1.tab ∧ Spoke E r.2.1.tab B r.2.2 n L tbl j r.1.1 r.1.2 := by
  have loc (z) : Local (split G) {L.view.rid, L.view.now} fun t => L.message (tbl t) j E.entry z := fun a b h => message_local L j _ z (hc _ _ _ h)
  unfold speaksP at hr
  unfold Spoke
  dsimp only at hr
  split_ifs at hr ⊢ with c d
  · rw [bind_map_left, mem_lawWith_seq] at hr
    obtain ⟨y, hy, hr⟩ := hr
    obtain ⟨h₁, h₂, h₃⟩ := mem_grow (φ := fun k z t => (L.message (tbl t) j E.entry z).part j k)
      (fun k z a b h => congrArg (Msg.part · j k) (loc z a b h)) (fun k z z' t h => Turns.message_part h) hy
    rw [readP, lawWith_call_seq, mixed, PMF.pure_bind] at hr
    obtain rfl := mem_lawWith_pure.1 hr
    refine ⟨h₁, _, y.1.2.1, rfl, rfl, ?_, (h₃.trans (reads_one (k := .msg) (loc _) _ n)).congr fun t => ?_⟩
    · rw [Coined, if_pos d, h₃.table n]; exact ⟨_, h₂⟩
    · rw [h₃.table n]
      exact ⟨fun h => h.2, fun h => ⟨fun k _ => congrArg (Msg.part · j k) h, h⟩⟩
  · rw [pure_bind, readP, lawWith_call_seq, mixed, PMF.pure_bind] at hr
    obtain rfl := mem_lawWith_pure.1 hr
    exact ⟨.refl _, _, 0, rfl, rfl, by rw [Coined, if_neg d], reads_one (k := .msg) (loc _) _ n⟩
  · obtain rfl := mem_lawWith_pure.1 hr
    exact ⟨.refl _, rfl, rfl, rfl⟩
theorem mem_hearsP (hc : Cellwise tbl) {e r} (hr : r ∈ (lawWith (mixed (E := E) X n) (hearsP X L tbl j e) (T, B)).support) :
    Grows T.tab r.2.1.tab ∧ ((r.1 = (none, L) ∧ r.2.2 = B) ∨ ∃ v o, r.1.1 = some (v, o) ∧
      Spoke E r.2.1.tab B r.2.2 n { L with view := v } tbl j o r.1.2 ∧ ∀ T₀, Grows T₀ T.tab → Leads X T₀ L.req.prog L.view.rid L.view →
        L.view.len < L.req.prog.last → Leads X r.2.1.tab L.req.prog L.view.rid v ∧ v.rid = L.view.rid) := by
  rw [hearsP, mem_lawWith_seq, advance_via, mixed_hash] at hr
  obtain ⟨_, hy, hr⟩ := hr
  obtain ⟨⟨o, T'⟩, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  rcases o with _ | v
  · obtain rfl := mem_lawWith_pure.1 hr
    exact ⟨lift_grows ho, .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    obtain ⟨h₁, h₂⟩ := mem_speaksP hc hy
    refine ⟨(lift_grows ho).trans h₁, .inr ⟨v, _, rfl, h₂, fun T₀ gr hl lt => ?_⟩⟩
    obtain ⟨k₁, k₂, -⟩ := mem_advance (hl.mono gr) lt ho
    exact ⟨k₁.mono h₁, k₂⟩

end RobustTools.Proof.Batch.Boxed
