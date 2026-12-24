import MoulinCores.Proof.Engine.Plan

/-! # Only tags read the masks of loose places, and fitted masks show the fixed values -/
noncomputable section
namespace MoulinCores.Run.Unread
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame Frame.Order Over
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {o : F.Order} {L : F.Layout C C'}

theorem truth_priv (h x x' e) : (o.program' L).truth h x e = (o.program' L).truth h x' e := funext fun z => by
  unfold Program.truth
  split
  · rename_i j value hz
    have h' : o.role L z = .input j value := hz
    cases z <;> simp only [Order.role] at h' <;> split_ifs at h'
    obtain ⟨rfl, rfl⟩ := Role.input.inj h'
    rfl
  all_goals rfl
theorem run_priv (h x x' named) (r : ℕ) : (o.program' L).run h x named r = (o.program' L).run h x' named r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Program.run, ih, truth_priv h x x']

/-- The place is a tag. -/
def IsTag : F.Spot → Prop | .tagLow .. | .tagTop .. => True | _ => False
theorem loose_tag {y} (h : (o.program' L).Loose y) : IsTag y ∧ o.program = .attempts := by
  obtain ⟨S, φ, w, h⟩ := h
  have h' : o.role L y = .loose S φ w := h
  cases y <;> simp only [Order.role] at h' <;> split_ifs at h' with c <;> exact ⟨trivial, c.2.1.1⟩
/-- Two streams that differ in masks of tags alone. -/
def Alike (a b : F.Sources × F.Values) : Prop := a.1 = b.1 ∧ ∀ y, ¬ IsTag y → a.2 y = b.2 y
/-- The wire reads no mask of a tag. -/
def Blind {k : Kind p.Party F.Position} (w : (F.setting C C').Wire k) : Prop := ∀ U a b x e, Alike a b → w.piece U a x e = w.piece U b x e
section Wires
variable {k k' : Kind p.Party F.Position} {s : F.Position} {Pub V : Type}
theorem Blind.add {w w' : (F.setting C C').Wire k} (a : Blind w) (b : Blind w') : Blind (w.add w') := fun U t t' x e h =>
  congrArg₂ (· + ·) (a U t t' x e h) (b U t t' x e h)
theorem Blind.map {w : (F.setting C C').Wire k} (a : Blind w) (m : F.Values → k.Map k') : Blind (w.map m) := fun U t t' x e h =>
  congrArg (m e).map (a U t t' x e h)
theorem blind_family (S) {g : F.Sources × F.Values → k.W} (hg : ∀ a b, Alike a b → g a = g b) :
    Blind (Setting.Wire.family (G := F.setting C C') s S g) := fun U t t' _ _ h => by
  show ((if S U then g t else 0 : k.W) : k.P) = (if S U then g t' else 0 : k.W)
  rw [hg t t' h]
theorem blind_total {ws : List ((F.setting C C').Wire k)} (h : ∀ w ∈ ws, Blind w) : Blind (total s ws) := by
  induction ws with
  | nil => exact fun _ _ _ _ _ _ => rfl
  | cons w ws ih => exact (h w (by simp)).add (ih fun y hy => h y (by simp [hy]))
theorem blind_sum {ι : Type} (l : List ι) (g : ι → (F.setting C C').Wire k) (h : ∀ i, Blind (g i)) : Blind (total s (l.map g)) :=
  blind_total (List.forall_mem_map.2 fun i _ => h i)
theorem blind_last (k l) : Blind (Setting.Wire.last (G := F.setting C C') k l) := fun _ _ _ _ _ _ => rfl
theorem blind_lin (l : Lin Pub V) (π) {w : V → F.Line C C' .bit} (h : ∀ v, Blind (w v)) : Blind (lin (G := F.setting C C') s l π w) :=
  blind_total fun y hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact fun _ _ _ _ _ _ => rfl
    · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hy; exact (h _).map _
theorem blind_held {x : F.Spot} (hx : ¬ IsTag x) (owner) : Blind (Frame.held (C := C) (C' := C') s x owner) :=
  Blind.add (blind_family _ fun _ _ h => Subtype.ext (congrArg (F.kind x.sort).up (h.2 x hx))) fun _ _ _ _ _ _ => rfl
theorem blind_make (a g v) : Blind (o.makeWire (C := C) (C' := C') a g v) := by rcases v with v | v <;> exact blind_held id _
theorem blind_core (a i) : Blind (o.coreWire (C := C) (C' := C') a i) := by
  unfold coreWire; split_ifs
  · exact blind_total fun y hy => by
      obtain ⟨d, -, rfl⟩ := List.mem_map.1 hy
      exact Blind.map (blind_family _ fun _ _ h => by rw [h.1]) _
  · exact fun _ _ _ _ _ _ => rfl
theorem blind_carry (a i v) : Blind (o.carryWire (C := C) (C' := C') a i v) := by
  rcases v with (n | y) | x
  · show Blind (o.keptWire a i n)
    unfold keptWire; split_ifs
    exacts [blind_lin _ _ (blind_make a _), fun _ _ _ _ _ _ => rfl]
  · exact blind_family _ fun _ _ h => by rw [h.1]
  · exact blind_held id _
/-- All wires of the form are blind. -/
def BlindForm (φ : (F.setting C C').Form k) : Prop := (∀ y ∈ φ.prods, Blind y.1 ∧ Blind y.2) ∧ ∀ w ∈ φ.lin, Blind w
theorem blind_quad (φ : Quad Pub V) (π) {w : V → F.Line C C' .bit} (h : ∀ v, Blind (w v)) : BlindForm (quad (G := F.setting C C') s φ π w) :=
  ⟨fun y hy => by obtain ⟨t, -, rfl⟩ := List.mem_map.1 hy; exact ⟨blind_lin _ _ h, blind_lin _ _ h⟩,
    fun y hy => by cases List.mem_singleton.1 hy; exact blind_lin _ _ h⟩
theorem blind_low (a v) : BlindForm (o.lowForm (C := C) (C' := C') a v) :=
  ⟨fun y hy => by
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 hy
    dsimp only
    exact ⟨blind_last _ _, blind_sum (List.finRange (6 * 256)) (fun i => (o.coreWire a i).map fun _ => intoLow (F.sumLow m i))
      fun i => (blind_core a i).map _⟩, nofun⟩
theorem blind_top (a v) : BlindForm (o.topForm (C := C) (C' := C') a v) :=
  ⟨fun y hy => by
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 hy
    exact ⟨fun _ _ _ _ _ _ => rfl, blind_total fun w hw => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hw; exact Blind.map (blind_lin _ _ (blind_carry a _)) _⟩, nofun⟩
variable {P : (F.setting C C').Program} {t t' : F.Streams} (ht : ∀ U, Alike (t U) (t' U)) (vals car las)
include ht
theorem Blind.wire {w : (F.setting C C').Wire k} (h : Blind w) (e) : P.wire w none ⟨t, vals, car, las⟩ e = P.wire w none ⟨t', vals, car, las⟩ e := by
  unfold Program.wire
  simp only [fun U x => h U (t U) (t' U) x e (ht U)]
theorem BlindForm.form {φ : (F.setting C C').Form k} (h : BlindForm φ) (e) :
    P.form φ 1 none ⟨t, vals, car, las⟩ e = P.form φ 1 none ⟨t', vals, car, las⟩ e := by
  unfold Program.form Program.linear
  refine congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun y hy => ?_)) (congrArg List.sum (List.map_congr_left fun w hw => ?_))
  · rw [(h.1 y hy).1.wire ht, (h.1 y hy).2.wire ht]
  · rw [(h.2 w hw).wire ht]
end Wires

section Truth
variable (ha : o.program = .attempts) {t t' : F.Streams} (ht : ∀ U, Alike (t U) (t' U)) (vals car las)
include ha ht
theorem truth_alike (x e) {y} (hy : ¬ IsTag y) :
    (o.program' L).truth ⟨t, vals, car, las⟩ x e y = (o.program' L).truth ⟨t', vals, car, las⟩ x e y := by
  have m : (o.program' L).masked y none ⟨t, vals, car, las⟩ = (o.program' L).masked y none ⟨t', vals, car, las⟩ := by
    have : ∀ U, (o.program' L).mask y (t U) = (o.program' L).mask y (t' U) := fun U => (ht U).2 y hy
    unfold Program.masked; simp only [this]
  unfold Program.truth
  rw [m]
  split
  · rename_i j value hz
    have h' : o.role L y = .input j value := hz
    cases y <;> simp only [Order.role] at h' <;> split_ifs at h'
    obtain ⟨rfl, rfl⟩ := Role.input.inj h'
    have this (j c) : mine ((o.program' L).own j ⟨t, vals, car, las⟩ (x j)) (·.xi c) =
        mine ((o.program' L).own j ⟨t', vals, car, las⟩ (x j)) (·.xi c) := sum_congr rfl fun U _ => by
      simp only [Program.own, Program.held]
      split_ifs
      · rfl
      · exact congrArg (fun z : F.Sources => z.xi _) (ht U).1
    simp only [this]
  · rename_i S φ hz
    have h' : o.role L y = .kept S φ := hz
    cases y <;> simp only [Order.role] at h' <;> split_ifs at h' with c <;> obtain ⟨-, rfl⟩ := Role.kept.inj h'
    · rw [(blind_quad _ _ (blind_make _ _)).form ht]
    · rw [(blind_quad _ _ (blind_carry _ _)).form ht]
    all_goals cases c.1.symm.trans ha
  · rename_i S φ how hz
    have h' : o.role L y = .opened S φ how := hz
    cases y <;> simp only [Order.role] at h' <;> split_ifs at h' with c <;> exact absurd (c.1.symm.trans ha) nofun
  · exact absurd (loose_tag ⟨_, _, _, by assumption⟩).1 hy
  · rfl
theorem run_alike (x named) (r : ℕ) : (o.program' L).run ⟨t, vals, car, las⟩ x named r = (o.program' L).run ⟨t', vals, car, las⟩ x named r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext y
    simp only [Program.run, ih]
    split_ifs with a b
    · refine truth_alike ha ht vals car las x _ fun z => ?_
      have e : (o.program' L).role y = o.role L y := rfl
      unfold Program.Formed at b
      cases y <;> first | exact z | (simp only [Order.role] at e; split_ifs at e <;> rw [e] at b <;> exact b)
    all_goals rfl
/-- At a loose place the form keeps its value, so the reply moves with the hidden piece of the mask. -/
theorem truth_loose (off : ∀ U, U ≠ C' → t U = t' U) (x e) {y} (hy : (o.program' L).Loose y) :
    (o.program' L).truth ⟨t', vals, car, las⟩ x e y = (o.program' L).truth ⟨t, vals, car, las⟩ x e y + (t C').2 y - (t' C').2 y := by
  obtain ⟨S, φ, w, hz⟩ := hy
  have h' : o.role L y = .loose S φ w := hz
  have sum {β : Type} [AddCommGroup β] (g : F.Sources × F.Values → β) : ∑ U, g (t' U) = ∑ U, g (t U) - g (t C') + g (t' C') := by
    rw [← add_sum_erase _ _ (mem_univ C'), ← add_sum_erase _ (fun U => g (t U)) (mem_univ C'),
      sum_congr rfl fun U hU => congrArg g (off U (ne_of_mem_erase hU))]
    abel
  simp only [Program.truth, Program.masked, hz]
  cases y <;> simp only [Order.role] at h' <;> split_ifs at h' <;> obtain ⟨-, rfl, -⟩ := Role.loose.inj h'
  · rename_i a v _
    rw [← (blind_low a v).form ht]
    show _ - ∑ U, (t' U).2 (.tagLow a v) = _ - ∑ U, (t U).2 (.tagLow a v) + _ - _
    rw [sum (·.2 (.tagLow a v))]; abel
  · rename_i a v _
    rw [← (blind_top a v).form ht]
    show _ - ∑ U, (t' U).2 (.tagTop a v) = _ - ∑ U, (t U).2 (.tagTop a v) + _ - _
    rw [sum (·.2 (.tagTop a v))]; abel
end Truth

variable {f : (F.setting C C').Func} {rid : F.Dg} {B : (F.setting C C').Record}
theorem streams_plus (f : (F.setting C C').Func) (rid) {P} : f.streams P rid C' = f.hid rid := if_pos rfl
theorem streams_update (hk : f.known.isSome) (a) (U) {P} :
    ({ f with hid := update f.hid rid a } : (F.setting C C').Func).streams P rid U = if U = C' then a else f.streams P rid U := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hk
  simp only [Func.streams, pick, plus_eq, hk, Option.getD_some, update_self]
  split_ifs <;> rfl
/-- **Fitted masks show the fixed values.** -/
theorem truth_loosened (hk : f.known.isSome) (hB : f.records rid = some B) (hr : B.req.prog = o.program' L) (τ x x') {y} (hy : B.req.prog.Loose y) :
    let t := ({ f with hid := update f.hid rid (loosened f rid τ) } : (F.setting C C').Func).streams B.req.prog rid
    B.req.prog.truth (B.hand t) x (B.run t x') y = τ y := by
  intro t
  have at' : t C' = loosened f rid τ := (streams_update hk _ _).trans (if_pos rfl)
  have off (U) (h : U ≠ C') : f.streams B.req.prog rid U = t U := ((streams_update hk _ _).trans (if_neg h)).symm
  have al (U) : Alike (f.streams B.req.prog rid U) (t U) := by
    by_cases h : U = C'
    · rw [h, at']; simp only [loosened, hB]
      exact ⟨rfl, fun y z => (if_neg fun l => z (loose_tag (hr ▸ l)).1).symm⟩
    · rw [off U h]; exact ⟨rfl, fun _ _ => rfl⟩
  have ha := (loose_tag (hr ▸ hy)).2
  have piece : (t C').2 y = (f.streams B.req.prog rid C').2 y + B.req.prog.truth (B.hand (f.streams B.req.prog rid)) 0 (B.run (f.streams B.req.prog rid) 0) y - τ y := by
    rw [at']; simp only [loosened, hB, if_pos hy]
  clear_value t
  generalize f.streams B.req.prog rid = t₀ at off al piece
  unfold Record.run Record.hand at piece ⊢
  rw [hr] at piece hy ⊢
  rw [truth_loose ha al _ _ _ off x _ hy, piece, ← run_alike ha al, run_priv _ (B.privs x') (B.privs 0), truth_priv _ x 0]
  abel

end MoulinCores.Run.Unread
