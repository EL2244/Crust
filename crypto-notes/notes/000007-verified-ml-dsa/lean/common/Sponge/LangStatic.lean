import Sponge.Table
import Sponge.Keccak
import Lang.Link
import Lang.WfExpr
/-! The table is well formed, and its leakage depends neither on the permutation nor on the data. -/
namespace MlDsa.Lang
open Sponge (lanesOf)
open Kp
variable {π π' : Sponge.St → Sponge.St} {O : Oracle} {f : Ev → Ev} {Γ Δ : Levels} {s t : St}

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

/-! ### Leakage -/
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
theorem mute_pick : Mute fun j => pick π j (FinSum.univ _) := fun _ _ => pick_leak ..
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
  exact Bool.and_eq_true_iff.2 ⟨rfl, absorbs_okOn _ _ _ _ (Nat.zero_add _) ha⟩
theorem hasher_other (d : Dom) (k : Nat) : (hasher d k).head.name ≠ "keccak_f" := fun e => by
  have := congrArg (·.toList.take 2) e
  cases d <;> simp [hasher, domName, String.toList_append] at this
theorem hasher_on {β : Stmt} (d : Dom) (k : Nat) : ((hasher d k).with β).body = withBody β (hasher d k).body := if_neg (hasher_other d k)

/-! ### Form -/
/-- Calls of keccak_f have a head that suits the table, and a literal result. -/
def Stmt.named : Stmt → Bool
  | .seq a b | .ite _ a b => a.named && b.named
  | .for _ _ _ b => b.named
  | .call h b res .. => if h.name = "keccak_f" then h.nargs == 0 && decide (25 < h.vars.length) && (List.range 26).all (fun j => (h.var j).w == .u64) &&
      decide (0 < h.params.length) && (h.arr 0).w == .u64 && h.writable 0 && (res matches .lit _) else b.named
  | _ => true
variable {h : Head} {sc : List Nat}
theorem bits_le (w : W) : w.bits ≤ 64 := by cases w <;> decide
theorem lane_lt (x : Sponge.St) (j : Nat) : rd (lanesOf x) j < 2 ^ 64 := by
  have h := Sponge.lanes_lanesOf x
  generalize lanesOf x = A at h ⊢
  exact h.2 j
theorem narrower_64 (e : Expr) : narrower h e .u64 = .ok () := need_ok.2 (decide_eq_true (bits_le _))
theorem hit_wf (hs : ∀ j < 25, sc.contains j = true) (x : Sponge.St) : (hit x).wf h sc = .ok () := by
  have : ∀ l : List Nat, (∀ j ∈ l, j < 25) → let e := l.foldr (fun j => Expr.bin .and .u8 (.bin .eq .u64 (.var j) (.lit (rd (lanesOf x) j)))) (.lit 1)
      e.wf h sc = .ok () ∧ e.width h = .u8 := fun l hl => by
    induction l with
    | nil => exact ⟨rfl, rfl⟩
    | cons j l ih =>
      obtain ⟨a, b⟩ := ih fun i hi => hl i (List.mem_cons_of_mem _ hi)
      refine ⟨?_, rfl⟩
      simp only [List.foldr_cons, Expr.wf, bind_ok, exists_unit, need_ok, narrower, Op.isShift, Bool.false_eq_true, if_false, a, b,
        decide_eq_true_eq, true_and]
      exact ⟨⟨hs j (hl j List.mem_cons_self), lane_lt .., bits_le _, bits_le _⟩, Nat.le_refl _, Nat.le_refl _⟩
  exact (this _ fun _ => List.mem_range.1).1
theorem pick_wf (hs : ∀ j < 25, sc.contains j = true) (i : Nat) (l : List Sponge.St) : (pick π i l).wf h sc = .ok () := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [pick, Expr.wf, bind_ok, exists_unit, need_ok, hit_wf hs, ih, decide_eq_true_eq, true_and, and_true]
    exact lane_lt ..
theorem table_wf (h1 : 25 < h.vars.length) (h2 : ∀ j < 26, (h.var j).w = .u64) (h3 : 0 < h.params.length) (h4 : (h.arr 0).w = .u64)
    (h5 : h.writable 0 = true) : ∃ sc, (table π).wf h false [] [] = .ok sc := by
  have arr : isArr h 0 = .ok () := need_ok.2 (decide_eq_true (by omega))
  have lit : ∀ j < 25, ∀ sc, (Expr.lit j).wf h sc = .ok () := fun j hj _ => need_ok.2 (decide_eq_true (by omega))
  have sets : ∀ (l : List Nat) sc, (∀ j ∈ l, j < 25) → ∃ sc', (l.foldr (fun j => .seq (.set j (.get 0 (.lit j)))) Stmt.skip).wf h false [] sc = .ok sc' ∧
      ∀ j, j ∈ l ∨ j ∈ sc → j ∈ sc' := fun l => by
    induction l with
    | nil => exact fun sc _ => ⟨sc, rfl, fun j k => k.resolve_left nofun⟩
    | cons j l ih =>
      intro sc hl
      have hj := hl j List.mem_cons_self
      obtain ⟨sc', a, b⟩ := ih (if sc.contains j then sc else j :: sc) fun i hi => hl i (List.mem_cons_of_mem _ hi)
      refine ⟨sc', ?_, fun i k => b i ?_⟩
      · simp only [List.foldr_cons, Stmt.wf, Expr.wf, bind_ok, exists_unit, assign, need_ok, pure_ok, arr, true_and]
        refine ⟨_, ⟨decide_eq_true (by omega), ?_, rfl⟩, a⟩
        simp only [Expr.width, h4, h2 j (by omega)]
        simp; omega
      · rcases k with k | k
        · rcases List.mem_cons.1 k with rfl | k
          · right; split
            · exact List.contains_iff_mem.1 ‹_›
            · exact List.mem_cons_self
          · exact .inl k
        · right; split
          · exact k
          · exact List.mem_cons_of_mem _ k
  obtain ⟨sc, a, b⟩ := sets (List.range 25) [] fun _ => List.mem_range.1
  have hs : ∀ j < 25, sc.contains j = true := fun j hj => List.contains_iff_mem.2 (b j (.inl (List.mem_range.2 hj)))
  have puts : ∀ l : List Nat, (∀ j ∈ l, j < 25) →
      (l.foldr (fun j => .seq (.put 0 (.lit j) (pick π j (FinSum.univ _)))) Stmt.skip).wf h false [] sc = .ok sc := fun l hl => by
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [List.foldr_cons, Stmt.wf]
      refine bind_ok.2 ⟨sc, ?_, ih fun i hi => hl i (List.mem_cons_of_mem _ hi)⟩
      simp only [Stmt.wf, Slice.wf, bind_ok, exists_unit, need_ok, pure_ok, arr, lit j (hl j List.mem_cons_self), pick_wf hs, h4, h5,
        narrower_64, beq_self_eq_true, Bool.or_true, and_self]
  refine ⟨sc, bind_ok.2 ⟨[], ?_, bind_ok.2 ⟨sc, a, puts _ fun _ => List.mem_range.1⟩⟩⟩
  simp only [Stmt.wf, bind_ok, exists_unit, need_ok, pure_ok, lit 0 (by omega), h2 25 (by omega), true_and]
  simp [h1]
theorem on_wf (c : Stmt) : ∀ {h top ix sc sc'}, c.named = true → c.wf h top ix sc = .ok sc' → (c.on π).wf h top ix sc = .ok sc' := by
  induction c with
  | seq a b iha ihb =>
    intro h top ix sc sc' n e
    simp only [Stmt.named, Bool.and_eq_true] at n
    obtain ⟨u, e1, e2⟩ := bind_ok.1 e
    exact bind_ok.2 ⟨u, iha n.1 e1, ihb n.2 e2⟩
  | ite c a b iha ihb =>
    intro h top ix sc sc' n e
    simp only [Stmt.named, Bool.and_eq_true] at n
    simp only [Stmt.wf, Stmt.on, withBody, bind_ok] at e ⊢
    obtain ⟨u, e0, v, e1, w, e2, e3⟩ := e
    exact ⟨u, e0, v, iha n.1 e1, w, ihb n.2 e2, e3⟩
  | «for» i lo hi b ih =>
    intro h top ix sc sc' n e
    simp only [Stmt.wf, Stmt.on, withBody, bind_ok] at e ⊢
    obtain ⟨u, e0, v, e1, w, e2, z, e3, e4⟩ := e
    exact ⟨u, e0, v, e1, w, e2, z, ih n e3, e4⟩
  | call g b res x args arrs ih =>
    intro h top ix sc sc' n e
    rw [Stmt.on, withBody, Stmt.wf.eq_def]
    rw [Stmt.wf.eq_def] at e
    dsimp only at e ⊢
    obtain ⟨u, e0, e⟩ := bind_ok.1 e
    obtain ⟨v, e1, e⟩ := bind_ok.1 e
    obtain ⟨w, e2, e⟩ := bind_ok.1 e
    rw [Stmt.named.eq_def] at n
    dsimp only at n
    split <;> rename_i k <;> simp only [k, if_true, if_false] at n
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range] at n
      obtain ⟨⟨⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, n7⟩ := n
      obtain ⟨z, hz⟩ := table_wf (π := π) n2 n3 n4 n5 n6
      refine bind_ok.2 ⟨u, e0, bind_ok.2 ⟨z, by rw [n1]; exact hz, bind_ok.2 ⟨w, ?_, e⟩⟩⟩
      cases res <;> first | exact e2 | cases n7
    · exact bind_ok.2 ⟨u, e0, bind_ok.2 ⟨v, ih n e1, bind_ok.2 ⟨w, e2, e⟩⟩⟩
  | _ => exact fun _ e => e
theorem absorb_named : (sponge_absorb.call none [] []).named = true := by decide +kernel
theorem squeeze_named : (sponge_squeeze.call none [] []).named = true := by decide +kernel
theorem hasher_named (d : Dom) (k : Nat) : (hasher d k).body.named = true := by
  have : ∀ n j, (absorbs d k n j).named = true := fun n => by
    induction n with
    | zero => exact fun _ => squeeze_named
    | succ n ih => exact fun _ => Bool.and_eq_true_iff.2 ⟨absorb_named, ih _⟩
  exact Bool.and_eq_true_iff.2 ⟨rfl, this ..⟩
end MlDsa.Lang
