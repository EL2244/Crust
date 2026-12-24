import Sponge.Table
import Sponge.Keccak
import Lang.Link
/-! The leakage of the table depends neither on the permutation nor on the data. -/
namespace Threshold.Lang
open Sponge (lanesOf)
open Kp
variable {π π' : Sponge.St → Sponge.St} {O : Oracle} {f : Ev Store → Ev Bytes} {Γ Δ : Levels} {s t : St}

theorem foldr_plain (g : Nat → Stmt) (h : ∀ j, (g j).plain = true) (l : List Nat) : (l.foldr (fun j => .seq (g j)) Stmt.skip).plain = true := by
  induction l with
  | nil => rfl
  | cons j l ih => exact Bool.and_eq_true_iff.2 ⟨h j, ih⟩
theorem tableOf_plain (e : Nat → Expr) : (tableOf e).plain = true :=
  Bool.and_eq_true_iff.2 ⟨rfl, Bool.and_eq_true_iff.2 ⟨foldr_plain _ (fun _ => rfl) _, foldr_plain _ (fun _ => rfl) _⟩⟩
theorem on_plain {β : Stmt} (hβ : β.plain = true) (c : Stmt) (h : c.plain = true) : (withBody β c).plain = true := by
  induction c with
  | seq a b iha ihb => simp only [Stmt.plain, Bool.and_eq_true] at h; exact Bool.and_eq_true_iff.2 ⟨iha h.1, ihb h.2⟩
  | ite c a b iha ihb => simp only [Stmt.plain, Bool.and_eq_true] at h; exact Bool.and_eq_true_iff.2 ⟨iha h.1, ihb h.2⟩
  | «for» i lo hi b ih => exact ih h
  | call g b res x args arrs ih =>
    show Stmt.plain (if _ then _ else _) = true
    split
    · exact hβ
    · exact ih h
  | xof => cases h
  | _ => rfl

theorem hit_leak (x : Sponge.St) (s : St) : (hit x).leak s = [] := by
  unfold hit
  induction List.range 25 with
  | nil => rfl
  | cons j l ih => simp only [List.foldr_cons, Expr.leak, ih, Op.leak, List.append_nil]
theorem pick_leak (i : Nat) (l : List Sponge.St) (s : St) : (pick π i l).leak s = [] := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [pick, Expr.leak, ih, hit_leak, List.append_nil]
theorem Sims.mute (hf : Keeps f) {e e' : Expr} (h : e.leak s = []) (h' : e'.leak t = []) :
    Sims O f (Lang.value keepAll s e) (value' t e') fun _ _ => True := by
  unfold Lang.value value'
  rw [h, h']
  refine (Sims.words hf _).bind fun _ _ _ => ?_
  cases e.eval s with
  | none => exact Sims.fault
  | some v => exact Sims.pure trivial
theorem Sims.foldr {g g' : Nat → Stmt} (l : List Nat)
    (h : ∀ j ∈ l, ∀ s t, Low Γ s t → Sims O f (Lang.exec (askO O) keepAll (g j) s) (exec' (g' j) t) (Low Γ)) :
    ∀ s t, Low Γ s t → Sims O f (Lang.exec (askO O) keepAll (l.foldr (fun j => .seq (g j)) .skip) s)
      (exec' (l.foldr (fun j => .seq (g' j)) .skip) t) (Low Γ) := by
  induction l with
  | nil => exact fun _ _ k => Sims.pure k
  | cons j l ih => exact fun s t k => (h j List.mem_cons_self s t k).bind (ih fun i hi => h i (List.mem_cons_of_mem _ hi))
/-- Values without leakage. -/
def Mute (e : Nat → Expr) : Prop := ∀ j s, (e j).leak s = []
theorem mute_pick : Mute fun j => pick π j (MM.univ _) := fun _ _ => pick_leak ..
theorem mute_flat : Mute fun _ => .lit 0 := fun _ _ => rfl
variable {e e' : Nat → Expr}
theorem Sims.table (hf : Keeps f) (he : Mute e) (he' : Mute e') (ha : Γ.arr 0 = true) (hv : (List.range 25).all Γ.var = true) (h : Low Γ s t) :
    Sims O f (Lang.exec (askO O) keepAll (tableOf e) s) (exec' (tableOf e') t) (Low Γ) := by
  refine (Sims.exec hf (.for 25 (.lit 0) (.lit 0) .skip) s t rfl h).bind fun s t h => Sims.bind (Sims.foldr _ (fun j hj s t h =>
    Sims.exec hf (.set j (.get 0 (.lit j))) s t (by simp [Stmt.ok, Expr.ok, Expr.hi, List.all_eq_true.1 hv j hj]) h) s t h) ?_
  refine Sims.foldr _ fun j _ s t h => ?_
  refine (Sims.shown hf h (e := .lit j) rfl).bind ?_
  rintro i _ rfl
  refine (Sims.mute hf (he ..) (he' ..)).bind fun _ _ _ => (Sims.check _).left fun _ _ => Sims.pure ?_
  exact h.change 0 (fun _ => size_wr) (fun _ => size_wr) fun hx _ => by rw [ha] at hx; cases hx

/-- The check for constant time, where keccak_f has secret data and is not entered. -/
def Stmt.okOn : Stmt → Levels → Bool
  | .seq a b, Γ => a.okOn Γ && b.okOn Γ
  | .ite c a b, Γ => c.pub Γ && a.okOn Γ && b.okOn Γ
  | .for _ lo hi body, Γ => lo.pub Γ && hi.pub Γ && body.okOn Γ
  | .call h body res x args arrs, Γ =>
    callOk Γ (h.env true) h res x args arrs &&
      if h.name = "keccak_f" then (h.env true).arr 0 && (List.range 25).all (h.env true).var else body.okOn (h.env true)
  | c, Γ => c.ok Γ
theorem Sims.callOn (hf : Keeps f) (h : Low Γ s t) {hd : Head} {body body' : Stmt} {res : Expr} {x : Option Nat} {args : List Expr}
    {arrs : List Slice} (hc : callOk Γ Δ hd res x args arrs = true)
    (ih : ∀ s t, Low Δ s t → Sims O f (Lang.exec (askO O) keepAll body s) (exec' body' t) (Low Δ)) :
    Sims O f (Lang.exec (askO O) keepAll (.call hd body res x args arrs) s) (exec' (.call hd body' res x args arrs) t) (Low Γ) := by
  simp only [callOk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
  refine (Sims.values hf h 0 args h1).bind fun vs vs' hv => (Sims.regions hf h arrs (arrsIn_all 0 _ h2)).bind ?_
  rintro rs _ ⟨rfl, hr⟩
  refine (Sims.check _).left fun _ _ => ?_
  refine (ih _ _ (Low.frame hd hv (h.reads 0 arrs rs h2 hr) (by simp [h.read_size]))).bind fun u v hu => ?_
  have hb := hu.back 0 hd.params arrs rs h h3 hr
  cases x with
  | none => exact (Sims.value hf hu h4).bind fun _ _ _ => Sims.pure hb
  | some x =>
    simp only [resOut, Bool.and_eq_true] at h4
    exact (Sims.value hf hu h4.1).bind fun _ _ e => Sims.pure (hb.set x fun hx => e (rise h4.2 hx))
theorem Sims.on (hf : Keeps f) (he : Mute e) (he' : Mute e') (c : Stmt) : ∀ {Γ : Levels} (s t : St), c.okOn Γ = true → Low Γ s t →
    Sims O f (Lang.exec (askO O) keepAll (withBody (tableOf e) c) s) (exec' (withBody (tableOf e') c) t) (Low Γ) := by
  induction c with
  | seq a b iha ihb =>
    intro Γ s t hc h; simp only [Stmt.okOn, Bool.and_eq_true] at hc
    exact (iha s t hc.1 h).bind fun s t h => ihb s t hc.2 h
  | ite c a b iha ihb =>
    intro Γ s t hc h; simp only [Stmt.okOn, Bool.and_eq_true] at hc
    refine (Sims.shown hf h hc.1.1).bind ?_
    rintro v _ rfl
    split
    · exact ihb s t hc.2 h
    · exact iha s t hc.1.2 h
  | «for» i lo hi body ih =>
    intro Γ s t hc h; simp only [Stmt.okOn, Bool.and_eq_true] at hc
    refine (Sims.shown hf h hc.1.1).bind ?_
    rintro l _ rfl
    refine (Sims.shown hf h hc.1.2).bind ?_
    rintro u _ rfl
    exact Sims.loop (fun k s t h => ih (s.set i k) (t.set i k) hc.2 (h.set i fun _ => rfl)) _ _ h
  | call hd body res x args arrs ih =>
    intro Γ s t hc h; simp only [Stmt.okOn, Bool.and_eq_true] at hc
    refine Sims.callOn hf h hc.1 fun s t k => ?_
    have h2 := hc.2
    split <;> rename_i z <;> simp only [z, if_true, if_false, Bool.and_eq_true] at h2
    · exact Sims.table hf he he' h2.1 h2.2 k
    · exact ih s t h2 k
  | _ => exact fun s t hc h => Sims.exec hf _ s t hc h

theorem start_okOn : sponge_start.body.okOn (sponge_start.head.env true) = true := by decide +kernel
theorem absorb_okOn : sponge_absorb.body.okOn (sponge_absorb.head.env true) = true := by decide +kernel
theorem squeeze_okOn : sponge_squeeze.body.okOn (sponge_squeeze.head.env true) = true := by decide +kernel
theorem okOn_call {h : Head} {body : Stmt} {res : Expr} {x : Option Nat} {args : List Expr} {arrs : List Slice} (h1 : h.name ≠ "keccak_f")
    (h2 : callOk Γ (h.env true) h res x args arrs = true) (h3 : body.okOn (h.env true) = true) :
    (Stmt.call h body res x args arrs).okOn Γ = true := by simp only [Stmt.okOn, h2, if_neg h1, h3, Bool.and_self]
theorem absorbs_okOn (d : Dom) (k n j : Nat) (hj : j + n = k) {a : Nat → Bool} (ha : ∀ i, i < k + 2 → a i = true) :
    (absorbs d k n j).okOn ⟨level true [.pub], a⟩ = true := by
  induction n generalizing j with
  | zero =>
    refine okOn_call (by decide +kernel) ?_ squeeze_okOn
    unfold callOk
    rw [arrsOut_of (by simp [whole, ha])]
    show (true && ((!a (k + 1) || true) && ((!a k || true) && true)) && true && true) = true
    simp
  | succ n ih =>
    refine Bool.and_eq_true_iff.2 ⟨okOn_call (by decide +kernel) ?_ absorb_okOn, ih _ (by omega)⟩
    unfold callOk
    rw [arrsOut_of (by simp [whole, ha, ha j (by omega)])]
    show (true && ((!a (k + 1) || true) && ((!a j || true) && true)) && true && true) = true
    simp
theorem hasher_okOn (d : Dom) (k : Nat) : (hasher d k).body.okOn ((hasher d k).head.env true) = true := by
  have ha := hasher_arr d k
  show Stmt.okOn _ ⟨level true [.pub], ((hasher d k).head.env true).arr⟩ = true
  generalize ((hasher d k).head.env true).arr = a at ha
  refine Bool.and_eq_true_iff.2 ⟨rfl, ?_⟩
  split
  · refine Bool.and_eq_true_iff.2 ⟨okOn_call (by decide +kernel) ?_ start_okOn, absorbs_okOn _ _ _ _ (Nat.zero_add _) ha⟩
    unfold callOk
    rw [arrsOut_of (by simp [whole, ha])]
    show (true && ((!a (k + 1) || true) && true) && true && true) = true
    simp
  · exact absorbs_okOn _ _ _ _ (Nat.zero_add _) ha
theorem hasher_other (d : Dom) (k : Nat) : (hasher d k).head.name ≠ "keccak_f" := fun e => by
  have := congrArg (·.toList.take 2) e
  cases d <;> simp [hasher, domName, String.toList_append] at this
theorem hasher_on {β : Stmt} (d : Dom) (k : Nat) : ((hasher d k).with β).body = withBody β (hasher d k).body := if_neg (hasher_other d k)
end Threshold.Lang
