import LargeTables.Proof.Wire.Rare.Tools
import LargeTables.Proof.Wire.Rare.Record

/-! # The cells that a message of the last board reads -/
noncomputable section
namespace LargeTables.Wire.Rare
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Chal)
open MoulinTables.Wire.Locks (reads_off reads_each keeps_drawn each_held each_leaves)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {α β : Type} {K K' : Cells R} {v : View p} {z z' : Covers R}

def Grows (K K' : Cells R) : Prop := ∀ c y, K c = some y → K' c = some y
theorem cell_run (c : Cell R) (K : Cells R) : lawWith (ro Cell.law) (cell c) K = ro Cell.law c K := lawWith_call _ _ _
/-- The table holds the covers of the view. -/
def Held (K : Cells R) (v : View p) (z : Covers R) : Prop :=
  ∀ i : Fin 16, if i.val < v.list.positions.length then K (.cover (position v i).kit) = some (z i) else z i = 0
theorem Held.keep (h : Held K v z) (g : Grows K K') : Held K' v z := fun i => by
  have := h i; split_ifs at this ⊢; exacts [g _ _ this, this]
theorem Held.unique (h : Held K v z) (h' : Held K v z') : z = z' := funext fun i => by
  have a := h i; have b := h' i; split_ifs at a b; exacts [Option.some.inj (a.symm.trans b), a.trans b.symm]
abbrev coversC (v : View p) : OnCells R (Covers R) := coversWith (fun κ => cell (.cover κ)) v
theorem Held.run (h : Held K v z) : lawWith (ro Cell.law) (coversC v) K = .pure (z, K) := each_held fun i => by
  have := h i; split_ifs at this ⊢
  · exact (cell_run _ _).trans (ro_some _ this)
  · rw [this]; rfl
theorem held_of_run {r} (hr : r ∈ (lawWith (ro Cell.law) (coversC v) K).support) : Held r.2 v r.1 := fun i =>
  each_leaves (P := fun (i : Fin 16) a (K : Cells R) => if i.val < v.list.positions.length then K (.cover (position v i).kit) = some a else a = 0)
    (fun i K r hr => by
      split_ifs at hr ⊢
      · rw [cell_run] at hr; rw [(mem_ro _ hr).1, update_self]
      · cases mem_lawWith_pure.1 hr; rfl)
    (fun i a K K' m e => by split_ifs at e ⊢; exacts [m _ _ e, e]) hr i
theorem covers_via : (coversO v).via toCells = coversC (R := R) v := by
  simp only [coversO, coversC, coversWith, via_each, via_ite, via_pure, op, via_call, toCells]

variable (C') in
/-- The points y are those of l under the wrap of an opened view. -/
def TrueAt (B : Rec R) (K : Cells R) (v : View p) (l : p.Party) (y : Numbers R) : Prop :=
  v ∈ B.opened ∧ ∃ J chals z, B.jobs (.number v) = some (J, chals) ∧ Held K v z ∧ y = J.numbersOf C' chals v (J.masked chals z) l
variable (C') in
/-- The cell may be drawn: a key is open, and a MAC is on true points. -/
def Ok (B : Rec R) (U : Set (KeyAt p)) (K : Cells R) : Cell R → Prop
  | .table (.key u v i j) => (⟨u, v, i, j⟩ : KeyAt p) ∈ U | .table (.mac v l _ y) => TrueAt C' B K v l y | _ => True
/-- No MAC, and keys in U only. -/
def Bare (U : Set (KeyAt p)) : Cell R → Prop | .table (.key u v i j) => (⟨u, v, i, j⟩ : KeyAt p) ∈ U | .table (.mac ..) => False | _ => True
variable {B B' : Rec R} {U U' : Set (KeyAt p)}
theorem Ok.mono {c} (h : Ok C' B U K c) (o : B.opened ⊆ B'.opened) (j : ∀ l y, B.jobs l = some y → B'.jobs l = some y) (u : U ⊆ U') (g : Grows K K') :
    Ok C' B' U' K' c := by
  rcases c with (_ | _ | _ | _) | _ | _ | _ <;> try trivial
  · exact u h
  · obtain ⟨a, J, chals, z, b, c, d⟩ := h
    exact ⟨o a, J, chals, z, j _ _ b, c.keep g, d⟩
theorem Bare.ok {c} (h : Bare U c) : Ok C' B U K c := by
  rcases c with (_ | _ | _ | _) | _ | _ | _ <;> first | trivial | exact h | exact h.elim

variable (C C' B U) in
/-- The code keeps the side, and draws only cells that may be drawn. -/
def Calm (q : Ops R α) : Prop := ∀ S K, ∀ r ∈ (runs C C' q S K).support, r.1.2 = S ∧ ∀ c, ¬ Ok C' B U r.2 c → r.2 c = K c
theorem Calm.bind {q : Ops R α} {f : α → Ops R β} (h : Calm C C' B U q) (h' : ∀ a, Calm C C' B U (f a)) : Calm C C' B U (q >>= f) := fun S K r hr => by
  obtain ⟨x, hx, hr⟩ := mem_runs_seq hr
  obtain ⟨a, b⟩ := h S K x hx
  obtain ⟨a', b'⟩ := h' _ _ _ r hr
  exact ⟨a'.trans a, fun c hc => (b' c hc).trans (b c fun o => hc (o.mono le_rfl (fun _ _ => id) le_rfl fun _ _ => keeps_drawn hr))⟩
theorem Still.calm {q : Ops R α} (h : Still (Bare U) q) : Calm C C' B U q := fun _ _ _ hr =>
  ⟨(h.post hr).1, fun c hc => (h.post hr).2.2 c fun b => hc b.ok⟩

theorem still_covers : Still (Bare U) (coversO (R := R) v) := still_each fun _ => by split_ifs; exacts [still_op trivial, trivial]
theorem still_keys {S : Finset p.Party} {u : Use} {i : ℕ} (h : ∀ l ∈ S \ C, (⟨u, v, i, l⟩ : KeyAt p) ∈ U) : Still (Bare U) (keysO (R := R) C S u v i) :=
  still_each fun l => by split_ifs with x; exacts [still_op (h l x), trivial]
theorem still_bodies (j : p.Party) (l : Label p) : Still (Bare U) (bodiesO (R := R) j l) := by
  cases l with
  | release v => exact Still.map _ (still_each fun _ => by split_ifs; exacts [still_op trivial, trivial])
  | _ => trivial
theorem still_macs {A : Cell R → Prop} {l : p.Party} {y : Numbers R} (h : ∀ g, A (.table (.mac v l g y))) : Still A (ops (macs C v l y)) := by
  simp only [ops, macs, via_each, via_ite, via_pure, look, via_call]
  exact still_each fun g => by split_ifs; exacts [still_op (h g), trivial]
variable {j : p.Party} {J : Job R} {chals : List Chal}
theorem still_total (l : Label p) : Still (Bare (U ∪ shownKeys C B j J chals l)) (namedTotal C B j J chals l) := by
  cases l with
  | number v =>
    unfold namedTotal; dsimp only; split_ifs with x
    exacts [still_keys fun l m => .inr ⟨x.1, x.2, l, m, rfl⟩, still_sample _]
  | release v =>
    refine (still_sample _).bind fun u => still_each fun i => ?_
    split_ifs with x y
    exacts [Still.map _ (still_keys fun l m => .inr ⟨i, x, l, m, by rw [if_pos y]⟩), Still.map _ (still_keys fun l m => .inr ⟨i, x, l, m, by rw [if_neg y]⟩), trivial]
  | _ => trivial

theorem calm_unwrap {v : View p} (x : B.Last C (.number v) v.list.signers j ∧ v.toss = some J.coin) (M : Mem R) :
    Calm C C' (B.sent C j (.number v) J chals) (U ∪ shownKeys C B j J chals (.number v)) (byCovers J chals v >>= fun y => unwrapO C C' J chals v y M) := by
  intro S K r hr
  obtain ⟨y, hy, hr⟩ := mem_runs_seq hr
  obtain ⟨y, hy', rfl⟩ := mem_runs_map hy
  obtain ⟨a, m, b⟩ := (still_covers (U := U ∪ shownKeys C B j J chals (.number v))).post hy'
  rw [covers_via] at m
  have held : Held r.2 v y.1.1 := (held_of_run m).keep fun _ _ => keeps_drawn hr
  have st : Still (Ok C' (B.sent C j (.number v) J chals) (U ∪ shownKeys C B j J chals (.number v)) r.2) (unwrapO C C' J chals v (J.masked chals y.1.1) M) := by
    unfold unwrapO
    refine still_fold _ (fun M l hl => ?_) _
    refine Still.bind (still_op ?_) fun k => Still.bind (still_macs fun g => ?_) fun _ => still_pure _
    · exact Or.inr ⟨x.1, x.2, l, mem_toList.1 hl, rfl⟩
    exact ⟨.inr ⟨rfl, x.1, x.2⟩, J, chals, y.1.1, by simp only [Rec.sent, update_self], held, rfl⟩
  obtain ⟨a', -, b'⟩ := st.post hr
  exact ⟨a'.trans a, fun c hc => (b' c hc).trans (b c fun o => hc o.ok)⟩
theorem still_unlocks {v : View p} (M : Mem R) : Still (Bare (U ∪ shownKeys C B j J chals (.release v))) ((List.finRange 16).foldlM
    (fun M (i : Fin 16) => if B.Shows C J chals j v i.val ∧ J.Passes v i then unlockO C C' J chals v i M else pure M) M) := by
  refine still_fold _ (fun M i _ => ?_) _
  split_ifs with x
  · unfold unlockO
    refine still_fold _ (fun M l hl => ?_) _
    refine Still.bind (still_op ?_) fun k => still_pure _
    exact Or.inr ⟨i, x.1, l, mem_toList.1 hl, by rw [if_pos x.2]⟩
  · trivial

theorem calm_send (l : Label p) (M : Mem R) :
    Calm C C' (B.sent C j l J chals) (U ∪ shownKeys C B j J chals l) (lockSend C C' byCovers j l J chals B M) := by
  refine (still_total l).calm.bind fun total => (still_sample _).calm.bind fun u => (still_sample _).calm.bind fun w => (still_bodies j l).calm.bind fun b => ?_
  cases l with
  | number v =>
    dsimp only; split_ifs with x
    · rw [← bind_assoc]
      exact (calm_unwrap x _).bind fun _ => Still.calm trivial
    · exact Still.calm trivial
  | release v => exact Still.calm ((still_unlocks _).bind fun _ => trivial)
  | _ => exact Still.calm trivial

end LargeTables.Wire.Rare
