import NistP.Edge.Sym.Rel
/-!
# Steps of the builder; later states
-/
namespace NistP.Edge.Sym
open Isa Isa.Sym NistP.Word

variable {F : Calls} {σ : Nat → W} {Γ : Ctx} {α β : Type}

theorem bind_some {τ : Type} {x : StateT τ Option α} {f : α → StateT τ Option β} {s r} (h : (x >>= f) s = some r) :
    ∃ a t, x s = some (a, t) ∧ f a t = some r := by
  change (x s).bind (fun p => f p.1 p.2) = some r at h
  obtain ⟨⟨a, t⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨a, t, h1, h2⟩

theorem pure_some {τ : Type} {a b : α} {s t : τ} (h : (pure a : StateT τ Option α) s = some (b, t)) : b = a ∧ t = s := by
  cases h; exact ⟨rfl, rfl⟩
theorem fail_some {τ : Type} {s : τ} {r} (h : (fail : StateT τ Option α) s = some r) : False := by cases h
theorem check_some {τ : Type} {c : Bool} {s t : τ} {u} (h : check c s = some (u, t)) : c = true ∧ t = s := by
  cases c <;> cases h; exact ⟨rfl, rfl⟩
theorem some?_some {τ : Type} {o : Option α} {s t : τ} {a} (h : some? o s = some (a, t)) : o = some a ∧ t = s := by
  cases o <;> cases h; exact ⟨rfl, rfl⟩
theorem peek_some {τ : Type} {f : τ → α} {s t : τ} {a} (h : peek f s = some (a, t)) : a = f s ∧ t = s := by
  cases h; exact ⟨rfl, rfl⟩
theorem need_some {c : S → Bool} {s t : S} {u} (h : need c s = some (u, t)) : c s = true ∧ t = s := check_some h
theorem lift_some {x : S → BM α} {s t : S} {a} (h : lift x s = some (a, t)) : ∃ b, x s s.b = some (a, b) ∧ t = { s with b } := by
  obtain ⟨⟨_, b⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
  cases h2; exact ⟨b, h1, rfl⟩

namespace Good
theorem pure' {a : α} {Q : α → Prop} (h : Q a) : Good F σ (pure a) Q := fun _ _ _ e => by
  obtain ⟨rfl, rfl⟩ := pure_some e; exact ⟨Bld.le_refl _, fun _ => h⟩
theorem fail' {Q : α → Prop} : Good F σ fail Q := fun _ _ _ e => (fail_some e).elim
theorem mono {x : BM α} {Q R : α → Prop} (h : Good F σ x Q) (k : ∀ a, Q a → R a) : Good F σ x R :=
  fun b a b' e => ⟨(h b a b' e).1, fun c => k a ((h b a b' e).2 c)⟩
theorem bind' {x : BM α} {f : α → BM β} {Q : α → Prop} {R : β → Prop} (h : Good F σ x Q)
    (k : ∀ a, Good F σ (f a) fun r => Q a → R r) : Good F σ (x >>= f) R := fun b r b' e => by
  obtain ⟨a, t, e1, e2⟩ := bind_some e
  have h1 := h _ _ _ e1
  have h2 := k a _ _ _ e2
  exact ⟨Bld.le_trans h1.1 h2.1, fun c => h2.2 c (h1.2 (c.mono h2.1))⟩
theorem check' {c : Bool} {f : Unit → BM β} {R : β → Prop} (k : c = true → Good F σ (f ()) R) : Good F σ (check c >>= f) R :=
  fun b r b' e => by
    obtain ⟨a, t, e1, e2⟩ := bind_some e
    obtain ⟨hc, rfl⟩ := check_some e1
    exact k hc _ _ _ e2
theorem some?' {o : Option α} {f : α → BM β} {R : β → Prop} (k : ∀ a, o = some a → Good F σ (f a) R) : Good F σ (some? o >>= f) R :=
  fun b r b' e => by
    obtain ⟨a, t, e1, e2⟩ := bind_some e
    obtain ⟨hc, rfl⟩ := some?_some e1
    exact k a hc _ _ _ e2
theorem cond' {c : Bool} {x y : BM α} {R : α → Prop} (h : c = true → Good F σ x R) (k : c = false → Good F σ y R) :
    Good F σ (bif c then x else y) R := by cases c; exact k rfl; exact h rfl
end Good

theorem op_good (o : Isa.Op) (x y z : SV) :
    Good F σ (op o x y z) fun r => den σ r = o.eval (den σ x) (den σ y) (den σ z) := fun b a b' e => by
  simp only [op, build] at e
  cases p : isPoison (mkOp [] o x y z b).1 <;> simp only [p, cond_false, cond_true, Option.some.injEq, reduceCtorEq] at e
  have l := mkOp_le [] o x y z b
  have k : ∀ h : (mkOp [] o x y z b).2.Holds F σ, _ := fun h => den_of (mkOp_sound (cx := cxOf σ) (fun _ h => absurd h List.not_mem_nil) h (den_is σ x) (den_is σ y) (den_is σ z)) p
  rw [e] at l k
  exact ⟨l, k⟩

theorem sel_good (x : SV) (l : List SV) :
    Good F σ (build (mkSel x l)) fun r => den σ r = den σ (l.getD (den σ x).toNat (.c 0)) := fun b a b' e => by
  simp only [build] at e
  cases p : isPoison (mkSel x l b).1 <;> simp only [p, cond_false, cond_true, Option.some.injEq, reduceCtorEq] at e
  have l' := mkSel_le x l b
  have k : ∀ h : (mkSel x l b).2.Holds F σ, _ := fun h => den_of (mkSel_sound (cx := cxOf σ) (f := fun i => den σ (l.getD i (.c 0))) h (den_is σ x) fun _ => den_is ..) p
  rw [e] at l' k
  exact ⟨l', k⟩

theorem same_good (x y : SV) : Good F σ (same x y) fun r => r = true → den σ x = den σ y := fun b a b' e => by
  simp only [same, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨⟨p, b1⟩, e1, ⟨q, b2⟩, e2, rfl, rfl⟩ := e
  have h1 := toAtom_sound e1
  have h2 := toAtom_sound e2
  refine ⟨Bld.le_trans h1.1 h2.1, fun c h => ?_⟩
  rw [← h1.2 F (cxOf σ) _ (c.mono h2.1) (den_is σ x), ← h2.2 F (cxOf σ) _ c (den_is σ y), show p = q from eq_of_beq h]

theorem sameAll_good : ∀ x y : List SV, Good F σ (sameAll x y) fun r => r = true → x.map (den σ) = y.map (den σ)
  | [], [] => .pure' fun _ => rfl
  | [], _ :: _ | _ :: _, [] => .pure' nofun
  | x :: l, y :: r => (same_good x y).bind' fun _ => (sameAll_good l r).bind' fun _ => .pure' fun h1 h2 h => by
    simp only [Bool.and_eq_true] at h
    simp [h1 h.2, h2 h.1]

theorem vals_den (l : List SV) : Vals σ l (l.map (den σ)) := fun i v h => by
  simp only [List.getD, List.getElem?_map, h, Option.map_some, Option.getD_some]; exact den_is σ v

theorem builds_good {f : Bld → List SV × Bld} {n : Nat} {g : List W}
    (h : ∀ b, b.le (f b).2 ∧ ((f b).2.Holds F σ → ∀ j v, j < n → (f b).1[j]? = some v → v.Is (cxOf σ) (g.getD j 0))) :
    Good F σ (builds f n) fun y => y.length = n ∧ ∀ j, j < n → den σ (y.getD j (.c 0)) = g.getD j 0 := fun b a b' e => by
  simp only [builds] at e
  cases p : ((f b).1.length.beq n && !(f b).1.any isPoison) <;> simp only [p, cond_false, cond_true, Option.some.injEq, reduceCtorEq] at e
  have := h b
  rw [e] at this p
  simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false] at p
  refine ⟨this.1, fun c => ⟨p.1, fun j hj => ?_⟩⟩
  have hj' : j < a.length := p.1 ▸ hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
  exact den_of (this.2 c j _ hj (List.getElem?_eq_getElem hj')) (by simpa using p.2 _ (List.getElem_mem hj'))

theorem app_good (id : Nat) (args : List SV) (n : Nat) : Good F σ (app id args n) fun y =>
    y.length = n ∧ ∀ j, j < n → den σ (y.getD j (.c 0)) = (F.fn id (args.map (den σ))).getD j 0 :=
  builds_good fun b => ⟨(keepCall_ok F id args n b).1, fun c => (keepCall_ok F id args n b).2 σ _ c (by simp) (vals_den args)⟩

theorem inline_good (g : Fn) (args : List SV) : Good F σ (inline g args) fun y => y.map (den σ) = g.eval F (args.map (den σ)) :=
  (builds_good (g := g.eval F (args.map (den σ))) fun b => ⟨(symFn_sound (keepCall_ok F) g [] args b).1,
    fun c j v _ => (symFn_sound (keepCall_ok F) g [] args b).2 σ _ c (vals_den args) j v⟩).mono fun y h => by
    have hl : (g.eval F (args.map (den σ))).length = g.outs.length := by simp [Fn.eval]
    refine List.ext_getElem (by simp [h.1, hl]) fun j h1 h2 => ?_
    have := h.2 j (hl ▸ h2)
    simp only [List.length_map] at h1
    simpa [List.getD, h1, h2] using this

theorem Le.refl (s : S) : Le F s s := ⟨s.b.le_refl, fun _ h => h, Nat.le_refl _, fun _ _ h => h⟩
theorem S.Known.mono {s t : S} (h : Le F s t) {r : Ref} (k : s.Known r) : t.Known r := by
  cases r; exact Nat.lt_of_lt_of_le k h.fresh; trivial
theorem Le.trans {s t u : S} (h : Le F s t) (k : Le F t u) : Le F s u :=
  ⟨Bld.le_trans h.b k.b, fun σ f => h.fine σ (k.fine σ f), Nat.le_trans h.fresh k.fresh,
   fun r a b => h.live r a (k.live r (a.mono h) b)⟩
theorem Le.withB {s : S} {b : Bld} (h : s.b.le b) : Le F s { s with b } :=
  ⟨h, fun _ f => ⟨f.1.mono h, f.2⟩, Nat.le_refl _, fun r _ k => by cases r <;> exact k⟩

theorem V.Is.move {s t : S} (hf : s.fresh ≤ t.fresh) (hl : ∀ r, s.Known r → t.Live r → s.Live r) {a : V} {x : Val}
    (k : a.Is Γ σ s x) : a.Is Γ σ t x := by
  have kn : ∀ r, s.Known r → t.Known r := fun r k => by cases r; exact Nat.lt_of_lt_of_le k hf; trivial
  cases a <;> first | exact k | exact ⟨kn _ k.1, fun l => k.2 (hl _ k.1 l)⟩
theorem V.Is.mono {s t : S} (h : Le F s t) {a : V} {x : Val} (k : a.Is Γ σ s x) : a.Is Γ σ t x := k.move h.fresh h.live

theorem Rel.withB {s : S} {v m} (h : Rel Γ σ s v m) (b : Bld) (f : SV) : Rel Γ σ { s with b, fault := f } v m :=
  ⟨⟨h.vars.1, fun x a e => ⟨(h.vars.2 x a e).1, (h.vars.2 x a e).2.move (Nat.le_refl _) fun r _ k => by cases r <;> exact k⟩⟩,
   h.size, h.frame, h.objs, h.nz⟩

theorem lift_good {x : S → BM α} {s t : S} {a} {Q : α → Prop} (e : lift x s = some (a, t)) (h : Good F σ (x s) Q) :
    ∃ b, t = { s with b } ∧ s.b.le b ∧ (b.Holds F σ → Q a) := by
  obtain ⟨b, e', rfl⟩ := lift_some e
  exact ⟨b, rfl, h _ _ _ e'⟩

theorem addFault_some {a : SV} {s t : S} {u} (e : addFault a s = some (u, t)) :
    ∃ b f, t = { s with b, fault := f } ∧ Le F s t ∧ ∀ σ, Fine F σ t → den σ a = 0 := by
  unfold addFault at e
  cases z : isNil a <;> rw [z] at e
  case true =>
    cases e
    refine ⟨s.b, s.fault, rfl, ⟨Bld.le_refl _, fun _ c => c, Nat.le_refl _, fun _ _ k => k⟩, fun σ _ => ?_⟩
    cases a <;> simp only [isNil, Nat.beq_eq, reduceCtorEq] at z
    exact BitVec.eq_of_toNat_eq z
  obtain ⟨f, s1, e1, e2⟩ := bind_some e
  cases e2
  obtain ⟨b, e3, rfl⟩ := lift_some e1
  have k := fun σ => op_good (F := F) (σ := σ) _ _ _ _ _ _ _ e3
  have z : ∀ σ, Fine F σ { s with b, fault := f } → den σ s.fault = 0 ∧ den σ a = 0 := fun σ c =>
    BitVec.or_eq_zero_iff.1 (((k σ).2 c.1).symm.trans c.2)
  exact ⟨b, f, rfl, ⟨(k fun _ => 0).1, fun σ c => ⟨c.1.mono (k σ).1, (z σ c).1⟩, Nat.le_refl _,
    fun r _ k => by cases r <;> exact k⟩, fun σ c => (z σ c).2⟩

end NistP.Edge.Sym
