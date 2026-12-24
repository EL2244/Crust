import MoulinCores.Proof.Engine.Rules.Order
import SeedEngine.Proof.PlainRules

/-! # The three programs meet the rules of the engine -/
noncomputable section
namespace MoulinCores.Run
namespace Wired
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof.Plain Circuits Frame Frame.Order
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {o : F.Order} {L : F.Layout C C'}

theorem privately_congr {G : Setting} {P : G.Program} {y : G.Place} {j v v' e u}
    (h : ∀ S a ws c b, P.role y = .sum S a ws c b → ∀ e, a j v e u = a j v' e u) : P.privately j v e u y = P.privately j v' e u y := by
  unfold Program.privately
  split
  · exact h _ _ _ _ _ ‹_› _
  · rfl
theorem terms_of_sum {y S a ws c b} (h : (o.program' L).role y = .sum S a ws c b) : ∃ n, y = .terms n ∧ o.Has .attempts n := by
  have hy := uses_of_role (o := o) (L := L) (x := y) (by rw [h]; nofun)
  have := class_role (L := L) hy
  rw [h] at this
  cases b <;> cases y <;> first | exact ⟨_, rfl, hy⟩ | cases this
theorem void_of_note {y j v} (h : (o.program' L).role y = .note j v) : ∃ n l, y = .void n l := by
  have := class_role (L := L) (uses_of_role (o := o) (L := L) (x := y) (by rw [h]; nofun))
  rw [h] at this
  cases y <;> first | exact ⟨_, _, rfl⟩ | cases this

theorem rd_squared' (P : (F.setting C C').Program) (h : (F.setting C C').Hand) (e : F.Values) {n : ℕ} {w : Words p.Party F.Position n} {m : Fin (n + 1)} {s : F.Position}
    (g : F.Sources × F.Values → ZMod (2 ^ (m.val + 1))) :
    rd w m (P.form (squared (drawn (G := F.setting C C') s (w.kind m) g)) 1 none h e) = square (tot h.t g) := by
  have k : P.wire (drawn (G := F.setting C C') s (w.kind m) g) none h e ∈ w.alg.range := by
    rw [wire_draw_none]; exact sum_mem fun U _ => (w.kind m).up_mem _
  rw [form_one]
  simp only [squared, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [rd, map_add]
  exact congrArg₂ (· + ·) ((rd_mul w m k k).trans (by rw [rd_drawn, sq])) (rd_drawn P e g)
theorem unread : (o.program' L).Unread (Frame.matching (o.program' L)) := by
  refine ⟨fun h h' _ ha => ?_, fun _ _ => sealed⟩
  have n := near_of (ρ := 0) ha nofun
  refine ⟨fun x x' e e' y hy => ?_, fun e e' y S a ws c hy => ?_, fun j x e u y => privately_congr fun S a ws c b hy e => ?_,
    fun y j v x e d hy => ?_, fun _ => rfl⟩
  · replace hy := opens_fixed.1 hy
    obtain ⟨hy, k⟩ := hy
    cases y <;> try cases k
    · rename_i a i b
      have v (h x e) := (truth_opened (h := h) (x := x) (e := e) (role_square (L := L) (i := i) (b := b) hy)).trans
        (rd_squared' _ _ _ (m := ⟨16 - b.val, by omega⟩) _)
      exact (v ..).trans (((n.roots a i b).1 hy).trans (v ..).symm)
    · rename_i a i
      have v (h x e) := (truth_opened (h := h) (x := x) (e := e) (role_sign (L := L) (i := i) hy)).trans (rd_squared' _ _ _ (m := ⟨16, by omega⟩) _)
      exact (v ..).trans ((congrArg Circuits.square ((tot_iff n.known (·.1.sign a i)).2 (congrArg (· a i) n.sign :))).trans (v ..).symm)
    · rename_i a b
      have v (h x e) := (truth_opened (h := h) (x := x) (e := e) (role_root (L := L) (b := b) hy)).trans
        (rd_squared' _ _ _ (m := ⟨40 - b.val, by omega⟩) _)
      exact (v ..).trans (((n.beta a b).1 hy).trans (v ..).symm)
  · obtain ⟨k, rfl, hk⟩ := terms_of_sum hy
    rw [summed_terms e h hk, summed_terms e' h' hk, ← ha.2.2.1]
    exact funext fun i => congrArg _ (ite_congr rfl (fun _ => sum_congr rfl fun d _ =>
      congrArg _ (part_eq n.known (·.1.xi _) _ (congrFun n.xi _))) fun _ => rfl)
  · obtain ⟨k, rfl, hk⟩ := terms_of_sum hy
    cases (role_terms hk).symm.trans hy
    have d (l i b) : part h.t j (·.1.dither k l i b) = part h'.t j (·.1.dither k l i b) := part_eq n.known _ _ (congrArg (· k l i b) n.dither :)
    simp only [ownTerm_own, d]
  · obtain ⟨k, l, rfl⟩ := void_of_note hy
    cases (role_void (uses_of_role (x := .void k l) (by rw [hy]; nofun))).symm.trans hy
    rfl

theorem rest_of_natural (t a) (e : ((o.program' L).natural (layout o L) 0).rest (pick a t) = ((o.program' L).natural (layout o L) 0).rest t) :
    (Frame.matching (o.program' L)).rest (pick a t) = (Frame.matching (o.program' L)).rest t := by
  have s : (pick a t C').1 = (t C').1 := (congrArg (fun y : (F.Sources × F.Values) × F.Values => y.1.1) e :)
  have m (x) := congrArg (fun y : (F.Sources × F.Values) × F.Values => y.1.2 x) e
  have m' (x) := congrArg (fun y : (F.Sources × F.Values) × F.Values => y.2 x) e
  have k {β : Type} [AddCommGroup β] (g : F.Sources → β) : tot (pick a t) (g ·.1) = tot t (g ·.1) :=
    (tot_iff (pick_ne (C := C) (C' := C') a) _).2 (congrArg g s)
  refine rest_iff.2 ⟨by rw [s], by rw [s], by rw [s], by rw [s], by rw [s], by rw [s], by rw [s], fun a i b =>
    ⟨fun _ => congrArg Circuits.square (k (·.roots a i b)), fun _ => by rw [s]⟩, fun _ _ => by rw [s], fun a b =>
    ⟨fun _ => congrArg Circuits.square (k (·.beta a b)), fun _ => by rw [s]⟩, fun x hx => ?_⟩
  by_cases hm : (o.program' L).Masked x
  · have : (o.program' L).Masked x ∧ ¬ (o.program' L).Matched x := ⟨hm, fun z => hx ⟨z, fun c => not_masked_of_opens c hm⟩⟩
    exact (if_pos this).symm.trans ((m' x).trans (if_pos this))
  · exact (if_neg hm).symm.trans ((m x).trans (if_neg hm))

variable {X : F.Rules C C'}
theorem good (hp : p.Ok) (hF : F.Ok) (hC : C ⊆ C'.1) (hX : LaidOut X o (o.program' L)) : (o.program' L).Good (Frame.matching (o.program' L)) X.profile :=
  have s := shape hF hp hX
  have d := wiredDrops _ _ _ _ 0 s (wired hF)
  { shape := s, separates := hX.2.2.2.2.2.2.2.1, meets := meets hF, splits := splits, ordered := ordered hF, unread := unread
    cancels := coveredCancels _ _ _ _ _ s sealed splits (ordered hF) unread d.1 d.2 rest_of_natural
    apart := fun z => (z sealed).elim, gaps := gaps hF hC }

theorem carried_of_address {y : F.Index} {i : Place} {part} (h : (o.address (C := C) (C' := C') y i part).isSome) :
    ∃ z, o.carried y (p.slot i) = some z := by
  unfold address at h
  by_cases hx : o.Has .attempts y
  · rw [if_pos hx, Option.isSome_map] at h; exact Option.isSome_iff_exists.1 h
  · rw [if_neg hx] at h; cases h
theorem source_mem {s c} (hc : ((o.request L).prog.reads s c).isSome) :
    ∃ y : F.Index × p.Slot, ((o.carried y.1 y.2).map (·.1)).getD (Classical.arbitrary _) = ((o.request L).source s c).1 := by
  have e (y : F.Index) (i : Place) {z} (hz : o.carried y (p.slot i) = some z) : ((o.carried y (p.slot i)).map (·.1)).getD (Classical.arbitrary _) =
      ((o.carried y (p.slot i)).elim (Classical.arbitrary _, y) fun y => (y.1, y.2.2)).1 := by rw [hz]; rfl
  rcases s with _ | _ | _ | _ | _ | _ | _ | _
  · obtain ⟨y, i, n⟩ := c
    exact ⟨(y, p.slot i), e y i (carried_of_address hc).choose_spec⟩
  · obtain ⟨y, i⟩ := c
    exact ⟨(y, p.slot i), e y i (carried_of_address hc).choose_spec⟩
  all_goals exact c.elim
theorem card_fields_le {G : Setting} (y : G.Request) {ι : Type} [Fintype ι] (g : ι → G.Dg)
    (h : ∀ s c, (y.prog.reads s c).isSome → ∃ i, g i = (y.source s c).1) : #y.fields ≤ Fintype.card G.H + Fintype.card ι := by
  refine (card_union_le _ _).trans (add_le_add (card_image_le.trans (card_le_univ _))
    ((card_le_card (t := univ.image g) fun d hd => ?_).trans card_image_le))
  obtain ⟨s, c, hc, rfl⟩ := (mem_filter.1 hd).2
  obtain ⟨i, hi⟩ := h s c hc
  exact mem_image.2 ⟨i, mem_univ _, hi⟩
theorem card_fields : #(o.request L).fields ≤ p.N + F.most * p.slots + 2 :=
  (card_fields_le (o.request L) _ fun _ _ => source_mem).trans (by simp)
end Wired

/-- **The programs are sealed and meet the rules of the engine.** -/
theorem programsGood : ProgramsGood := fun p F C C' X hp hF hX hC => by
  refine ⟨⟨fun x y hy => ?_, Nat.le_add_left _ _, ⟨.two, Finset.mem_univ _⟩, Finset.subset_univ _⟩, fun _ => Wired.sealed⟩
  rcases x with o | x
  · simp only [Frame.Rules.profile] at hy
    split_ifs at hy with hs
    cases hy
    exact ⟨Wired.good hp hF hC (hX o hs), Wired.card_fields⟩
  · cases hy

end MoulinCores.Run
