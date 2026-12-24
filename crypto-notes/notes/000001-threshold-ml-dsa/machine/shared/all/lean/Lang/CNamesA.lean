import Lang.CNamesDef
import Lang.PrintOnce
/-! The trees use only the names that the head gives. -/
namespace Threshold.Lang.C

def inE (h : Head) : Expr → Bool
  | .lit _ => true
  | .var x => Nat.blt x h.vars.length
  | .len a => (h.arr a).size.isSome || Nat.blt a h.params.length
  | .get a i => Nat.blt a (h.params ++ h.locals).length && inE h i
  | .tab _ e | .low _ e | .fit _ e => inE h e
  | .bin _ _ a b => inE h a && inE h b
  | .sel c a b => inE h c && inE h a && inE h b
def inY (h : Head) (y : Slice) : Bool := Nat.blt y.a (h.params ++ h.locals).length && inE h y.off && inE h y.len
def inS (h : Head) : Stmt → Bool
  | .skip | .stop => true
  | .seq a b => inS h a && inS h b
  | .set x e | .reveal x e => Nat.blt x h.vars.length && inE h e
  | .put a i e => Nat.blt a (h.params ++ h.locals).length && inE h i && inE h e
  | .ite c a b => inE h c && inS h a && inS h b
  | .for i lo hi b => Nat.blt i h.vars.length && inE h lo && inE h hi && inS h b
  | .call _ _ _ x args arrs => x.all (Nat.blt · h.vars.length) && args.all (inE h) && arrs.all (inY h)
  | .xof _ y ys => inY h y && ys.all (inY h)
  | .reveals y z | .reply y z => inY h y && inY h z
  | .commit y z b => inY h y && inY h z && inY h ⟨y.a, .lit 0, .len y.a⟩ && inY h ⟨b, .lit 0, .len b⟩

def helpId (f : Fn) : String × Key := (f.name, .help f.ret (f.ps.map (·.2)) f.body)
def tabId (T : Table) : String × Key := (global T.name, .tab (.of T.w) T.data)
def fnId (p : Proc) : String × Key := (global p.head.name, .fn (sig p.head p.body) (tree p) (result p.head p.res))
/-- Where an identifier comes from. -/
inductive Src (h : Head) (ts : List Table) (qs : List Proc) : String × Key → Prop
  | var {x} : x < h.vars.length → Src h ts qs (name (h.var x).name, .var x)
  | last {x} : x < h.vars.length → Src h ts qs ((h.var x).name ++ "_end", .last x)
  | arr {a} : a < (h.params ++ h.locals).length → Src h ts qs (name (h.arr a).name, .arr a)
  | len {a} : a < h.params.length → (h.arr a).size = none → Src h ts qs ((h.arr a).name ++ "_len", .len a)
  | help {f} : f ∈ fns → Src h ts qs (helpId f)
  | tab {T} : T ∈ ts → Src h ts qs (tabId T)
  | fn {q} : q ∈ qs → Src h ts qs (fnId q)
def All (h : Head) (ts : List Table) (qs : List Proc) (l : Ids) : Prop := ∀ u ∈ l, Src h ts qs u

variable {h : Head} {ts : List Table} {qs : List Proc} {l m : Ids}
theorem All.nil : All h ts qs [] := nofun
theorem All.app (a : All h ts qs l) (b : All h ts qs m) : All h ts qs (l ++ m) := fun u hu => (List.mem_append.1 hu).elim (a u) (b u)
theorem All.cons {u} (a : Src h ts qs u) (b : All h ts qs m) : All h ts qs (u :: m) := fun v hv =>
  (List.mem_cons.1 hv).elim (· ▸ a) (b v)
theorem All.flat {α : Type} {f : α → Ids} {k : List α} (a : ∀ x ∈ k, All h ts qs (f x)) : All h ts qs (k.flatMap f) := fun u hu =>
  have ⟨x, hx, hu⟩ := List.mem_flatMap.1 hu; a x hx u hu
theorem app2 {f : Fn} (hf : f ∈ fns) {a b : E} (ha : All h ts qs a.ids) (hb : All h ts qs b.ids) : All h ts qs (f.app [a, b]).ids :=
  All.cons (.help hf) (ha.app (hb.app All.nil))
theorem upTo_ids (x : E) (w : W) : (x.upTo w).ids = x.ids := by unfold E.upTo; split <;> rfl
theorem cut_ids (x : E) (w : W) : (cut w x).ids = x.ids := by unfold cut; split <;> rfl
theorem ring_ids (o : B) (w : W) (a b : E) : (ring o w a b).ids = a.ids ++ b.ids := by unfold ring; split <;> rfl

theorem op_all (plain : Bool) (o : Op) (w : W) {a b : E} (ha : All h ts qs a.ids) (hb : All h ts qs b.ids) :
    All h ts qs (op plain o w a b).ids := by
  have ab := ha.app hb
  have cmp : ∀ (c : B) (f g : Fn), f ∈ fns → g ∈ fns →
      All h ts qs (if plain then E.bin c a b else (if w == .u64 then g else f).app [a, b]).ids := fun c f g hf hg => by
    split
    · exact ab
    · split
      · exact app2 hg ha hb
      · exact app2 hf ha hb
  have mul : All h ts qs (if w.bits ≤ 16 then E.cast (.of w) (.bin .mul (a.upTo .u32) b) else ring .mul w a b).ids := by
    split
    · show All h ts qs ((a.upTo .u32).ids ++ b.ids); rwa [upTo_ids]
    · rwa [ring_ids]
  have shl : All h ts qs (cut w (.bin .shl (a.upTo w) b)).ids := by
    rw [cut_ids]; show All h ts qs ((a.upTo w).ids ++ b.ids); rwa [upTo_ids]
  cases o <;> simp only [op]
  case add | wadd | sub | wsub => rwa [cut_ids, ring_ids]
  case mul | wmul => exact mul
  case shl | wshl => exact shl
  case shr =>
    show All h ts qs ((if w == .u64 then a.upTo w else a).ids ++ b.ids)
    split
    · rwa [upTo_ids]
    · exact ab
  case mulhi | rotl => exact app2 (by cases w <;> simp [fns]) ha hb
  case lt | le | eq | ne => exact cmp _ _ _ (by simp [fns]) (by simp [fns])
  all_goals exact ab

theorem toC_all : ∀ (e : Expr) (pub : Bool), inE h e = true → (∀ T ∈ e.tables, T ∈ ts) → All h ts qs (toC h pub e).ids := by
  intro e
  induction e with
  | lit n => exact fun _ _ _ => All.nil
  | var x => exact fun _ k _ => All.cons (.var (Nat.blt_eq.mp k)) All.nil
  | len a =>
    intro _ k _
    simp only [toC, lenOf]
    split
    · exact All.nil
    · rename_i e
      simp only [inE, e, Option.isSome_none, Bool.false_or] at k
      exact All.cons (.len (Nat.blt_eq.mp k) e) All.nil
  | get a i ih =>
    intro _ k t; simp only [inE, Bool.and_eq_true] at k
    exact All.cons (.arr (Nat.blt_eq.mp k.1)) (ih _ k.2 t)
  | tab T i ih => exact fun _ k t => All.cons (.tab (t T List.mem_cons_self)) (ih _ k fun U hU => t U (List.mem_cons_of_mem _ hU))
  | bin o w a b iha ihb =>
    intro pub k t; simp only [inE, Bool.and_eq_true] at k
    have ha := iha pub k.1 fun U hU => t U (List.mem_append_left _ hU)
    have hb := ihb (pub || o.isShift) k.2 fun U hU => t U (List.mem_append_right _ hU)
    simp only [toC]
    split
    · rw [cut_ids]; show All h ts qs ((toC h pub a).upTo w).ids; rwa [upTo_ids]
    · split
      · exact ha.app hb
      · split
        · exact ha.app hb
        · exact op_all _ _ _ ha hb
  | sel c a b ihc iha ihb =>
    intro pub k t; simp only [inE, Bool.and_eq_true] at k
    have hc := ihc pub k.1.1 fun U hU => t U (List.mem_append_left _ (List.mem_append_left _ hU))
    have ha := iha pub k.1.2 fun U hU => t U (List.mem_append_left _ (List.mem_append_right _ hU))
    have hb := ihb pub k.2 fun U hU => t U (List.mem_append_right _ hU)
    simp only [toC]
    split
    · exact (hc.app ha).app hb
    · exact All.cons (.help (by split <;> simp [fns])) (hc.app (ha.app (hb.app All.nil)))
  | low w e ih | fit w e ih =>
    intro pub k t
    simp only [toC]
    split <;> exact ih pub k t

theorem into_all {w : W} {e : Expr} (k : inE h e = true) (t : ∀ T ∈ e.tables, T ∈ ts) : All h ts qs (into h w e).ids := by
  simp only [into]; split <;> exact toC_all e false k t
theorem update_all {w : W} {same : Expr → Bool} {e : Expr} (k : inE h e = true) (t : ∀ T ∈ e.tables, T ∈ ts) :
    All h ts qs (update h w same e).2.ids := by
  unfold update
  split
  · split
    · simp only [inE, Bool.and_eq_true] at k
      exact into_all k.2 fun U hU => t U (List.mem_append_right _ hU)
    · exact into_all k t
  · exact into_all k t
theorem span_all {s : Bool} {y : Slice} (k : inY h y = true) (t : ∀ T ∈ y.off.tables ++ y.len.tables, T ∈ ts) :
    All h ts qs (span h s y).ids := by
  simp only [inY, Bool.and_eq_true] at k
  exact All.cons (.arr (Nat.blt_eq.mp k.1.1)) ((toC_all _ _ k.1.2 fun U hU => t U (List.mem_append_left _ hU)).app
    (toC_all _ _ k.2 fun U hU => t U (List.mem_append_right _ hU)))
theorem arg_all {p : Arr} {y : Slice} (k : inY h y = true) (t : ∀ T ∈ y.off.tables ++ y.len.tables, T ∈ ts) :
    All h ts qs (arg h y p).ids := by
  unfold arg
  split
  · simp only [inY, Bool.and_eq_true] at k
    exact All.cons (.arr (Nat.blt_eq.mp k.1.1)) ((toC_all _ _ k.1.2 fun U hU => t U (List.mem_append_left _ hU)).app All.nil)
  · exact span_all k t
theorem idsOf_eq (l : List E) : E.idsOf l = l.flatMap (·.ids) := by
  induction l with
  | nil => rfl
  | cons e es ih => rw [E.idsOf, ih]; rfl

end Threshold.Lang.C
