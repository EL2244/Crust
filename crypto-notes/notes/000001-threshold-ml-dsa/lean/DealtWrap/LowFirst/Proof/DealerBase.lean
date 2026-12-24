import DealtWrap.LowFirst.Proof.Views
/-! # Tools for the calls of the dealer and for loading -/
noncomputable section
namespace DealtWrap.LowFirst
open Common Finset Classical Function DealtWrap.Protocol
open scoped ENNReal
set_option synthInstance.maxSize 4096
attribute [local irreducible] lockSum lock check

/-! ## The two hosts -/
variable {S : Setting} {g : Ctx S} {N k : ℕ} {j : Ideal S} {x : Call S}
theorem mean_realHost (u : Real S) (F) : mean (realHost g x u) F =
    mean (lawWith tab (answer g.H g.a₀ g.s g.points x u.1) u.2) fun r => F (r.1.1, r.1.2, r.2) := mean_map ..
theorem mean_idealHost (F) : mean (idealHost g x j) F =
    mean (lawWith (low g x.slot) (simulate g.H g.a₀ g.t g.points x j.1) j.2) fun r => F (r.1.1, r.1.2, r.2) := mean_map ..
/-- A call that both sides answer alike, with no change of state. -/
theorem both_idle {c : ℕ} {F : x.Reply × Real S → ℝ≥0∞} {F' : x.Reply × Ideal S → ℝ≥0∞} (i : Inv g N (k + c) j)
    (H : ∀ r j', Inv g N k j' → mean (j'.reals g) (fun s => F (r, s)) ≤ F' (r, j') + Ψ j') (r : x.Reply)
    (e : ∀ h, answer g.H g.a₀ g.s g.points x (j.real g h).1 = pure (r, (j.real g h).1))
    (e' : (simulate g.H g.a₀ g.t g.points x j.1 : Code Empty (fun _ => Unit) _) = pure (r, j.1)) :
    mean (j.reals g) (fun s => mean (realHost g x s) F) ≤ mean (idealHost g x j) F' + Ψ j + c * δ S N := by
  have := idle i H r
  rw [mean_reals] at this
  simpa only [mean_reals, mean_realHost, mean_idealHost, e, e', lawWith_pure, mean_pure] using this
theorem sets_real (h) (n) : (j.real g h).1.sets n = (j.1.sets n).map fun G => Ring.real g ⟨G, j.1.log.vector n, h.1 n⟩ := by
  simp only [Ideal.real, Ideal.ring, Option.map_map]; rfl
theorem real_log (h) : (j.real g h).1.log = j.1.log := rfl

/-- The value that a read gives. -/
def readLaw (z : Oracle S) (T : Table S) : PMF z.Answer := (tab z T).map Prod.fst
theorem tab_eq {z : Oracle S} {T U : Table S} (e : U z = T z) : tab z U = (readLaw z T).map fun v => (v, update U z (some v)) := by
  rcases h : T z with _ | v
  · rw [readLaw, tab_none h, tab_none (e.trans h), PMF.map_comp, PMF.map_comp]; rfl
  · rw [readLaw, tab_some h, tab_some (e.trans h), PMF.pure_map, PMF.pure_map, ← e.trans h, update_eq_self]

/-! ## The facts on an attempt read few parts of the state -/
/-- The points of the attempt `a` at which the simulator may set a value. -/
def Oracle.At (a : Slot S) : Oracle S → Prop
  | .padW b _ | .padV b _ | .dig b .. | .stream b _ | .padL b _ | .digL b .. | .mask b .. => b = a | _ => False
theorem TryInv.carry {j' : Ideal S} {a G G' x} (t : TryInv g j a G x) (hT : ∀ z : Oracle S, z.At a → j'.1.table z = j.1.table z)
    (hV : ¬ G.lowFirst → j'.1.table (.digV a x.ctV) = some x.dgV) (hr : j'.1.log.records a = j.1.log.records a)
    (hk : j'.1.log.kept a = j.1.log.kept a) (h2 : j'.2.2 a = j.2.2 a) (h3 : j.2.1.held.length ≤ j'.2.1.held.length)
    (h4 : ∀ n e, x.settled = some (.spoiled n e) → j'.2.1.held[n]? = j.2.1.held[n]?)
    (hm : G'.members = G.members) (hs : G'.star = G.star) (hv : G'.vector = G.vector) (ho : G'.outside = G.outside)
    (hf : G'.lowFirst = G.lowFirst) : TryInv g j' a G' x := by
  have all (m p) : j'.1.log.All m a p ↔ j.1.log.All m a p := by simp only [Log.All, hr]
  have e1 (k) := hT (.padW a k) rfl
  have e2 (k) := hT (.padV a k) rfl
  have e3 (k c d) := hT (.dig a k c d) rfl
  have e4 (κ) := hT (.stream a κ) rfl
  have e5 (κ) := hT (.padL a κ) rfl
  have e6 (κ c) := hT (.digL a κ c) rfl
  have e7 (κ c) := hT (.mask a κ c) rfl
  have dn (r rq c) : Done G' x (j'.1.log.records a) r rq c ↔ Done G x (j.1.log.records a) r rq c := by rw [Done, Done, hm, hr]
  have ls : lockSum G' x = lockSum G x := by funext r rq c; rw [lockSum, lockSum, hm, hv, ho]
  refine ⟨hf ▸ hV, ?_, ?_, ?_, ?_, fun n e s => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm]; simpa only [all, e3] using t.shut
  · rw [hm, h2, hf]; simpa only [all, e1, e2, e3] using t.opened
  · rw [hr, hs, h2]; exact t.waiting
  · rw [hr, hs, hm, h2, hf]; simpa only [all] using t.signed
  · rw [hr, hs, hm, h2, hf, h4 n e s]
    exact ⟨(t.spoiled n e s).1.trans_le h3, by simpa only [all] using (t.spoiled n e s).2⟩
  · rw [ls]; simp only [dn, e4, hf]; exact t.released
  · rw [hr, hs, hk, h2]; exact t.keeps
  · simp only [dn, e6, hf]; exact t.sealed
  · rw [ls]; simp only [dn, e5, e6, hf, h2]; exact t.unlocked
  · rw [hr, hs]; exact t.late
  · rw [ls, hm]; simp only [dn, e7, h2]; exact t.freed
theorem Inv.vector_none (i : Inv g N k j) {n} (new : j.1.sets n = none) : j.1.log.vector n = fun _ => none :=
  funext fun l => Option.eq_none_iff_forall_ne_some.2 fun D h => by
    obtain ⟨-, G, hG, -⟩ := i.vectors n l D h
    cases (show j.1.sets n = some G from hG).symm.trans new
theorem Inv.unrecorded (i : Inv g N k j) {a} (new : j.1.stores a = none) : j.1.log.records a = fun _ => none :=
  funext fun l => Option.eq_none_iff_forall_ne_some.2 fun y h => (i.records a l y h).1 new

/-! ## What the state of the protocol reads of an attempt -/
variable (g) in
def Spot.view (p : Spot S) : Entry S × Bits × (Text 1536 4 × Text 1536 19 × Dig × Dig) × Coins × K × Bool × K :=
  (p.real g, p.kw, (p.x.ctW, p.x.ctV, p.x.dgV, p.x.dg), p.w, p.key g, p.ring.G.lowFirst, p.kappa)
theorem bind_view {β : Type} {o o' : Option (Spot S)} (e : o'.map (Spot.view g) = o.map (Spot.view g)) (f : _ → Option β) :
    (o'.bind fun p => f (p.view g)) = o.bind fun p => f (p.view g) := by
  have := congrArg (Option.bind · f) e
  simpa only [Option.bind_map, comp_def] using this
theorem dealt_congr {j' : Ideal S} {h h' : Hid S}
    (r : ∀ n, (j'.ring h' n).map (fun p => (p.real g, p.key g)) = (j.ring h n).map fun p => (p.real g, p.key g))
    (e : ∀ a, (j'.spot h' a).map (Spot.view g) = (j.spot h a).map (Spot.view g)) : j'.dealt g h' = j.dealt g h := by
  funext z
  rcases z with ⟨a, k⟩ | ⟨a, k⟩ | _ | ⟨a, k, ct, d⟩ | ⟨a, κ⟩ | _ | ⟨n, κ⟩ | ⟨a, κ⟩ | ⟨a, κ, ct⟩ | ⟨a, κ, κ'⟩
  · exact bind_view (e a) fun v => if k = v.2.1 then some (v.2.2.1.1 - v.2.2.2.1.textW g.A) else none
  · exact bind_view (e a) fun v => if k = v.2.1 ∧ ¬ v.2.2.2.2.2.1 then some (v.2.2.1.2.1 - v.2.2.2.1.textV g.A) else none
  · rfl
  · exact bind_view (e a) fun v => if k = v.2.1 ∧ ct = v.2.2.1.1 ∧ d = v.2.2.1.2.2.1 then some v.2.2.1.2.2.2 else none
  · exact bind_view (e a) fun v => if κ = v.2.2.2.2.1 ∧ ¬ v.2.2.2.2.2.1 then some v.2.2.2.1.masks.1 else none
  · rfl
  · have := congrArg (Option.bind · fun v : Signers S × Nine => if ¬ v.1.holds ∧ κ = v.2 then some v.1.dg else none) (r n)
    simp only [Option.bind_map, comp_def] at this
    exact this
  · exact bind_view (e a) fun v => if κ = v.2.2.2.2.1 ∧ v.2.2.2.2.2.1 then some (v.2.2.1.2.1 - v.2.2.2.1.textV g.A) else none
  · exact bind_view (e a) fun v => if (κ = v.2.2.2.2.1 ∧ v.2.2.2.2.2.1) ∧ ct = v.2.2.1.2.1 then some v.2.2.1.2.2.1 else none
  · exact bind_view (e a) fun v => if (κ = v.2.2.2.2.1 ∧ v.2.2.2.2.2.1) ∧ κ' = v.2.2.2.2.2.2 then some v.2.2.2.1.masks.1 else none
theorem real_congr {j' : Ideal S} {h h' : Hid S}
    (r : ∀ n, (j'.ring h' n).map (fun p => (p.real g, p.key g)) = (j.ring h n).map fun p => (p.real g, p.key g))
    (e : ∀ a, (j'.spot h' a).map (Spot.view g) = (j.spot h a).map (Spot.view g)) :
    (j'.real g h').1 = { (j.real g h).1 with log := j'.1.log } := by
  simp only [Ideal.real]
  congr 1
  · funext n
    have := congrArg (Option.map Prod.fst) (r n)
    simpa only [Option.map_map, comp_def] using this
  · funext a
    have := congrArg (Option.map Prod.fst) (e a)
    simpa only [Option.map_map, comp_def, Spot.view] using this
/-- Two spots whose parts agree have one view. -/
theorem view_of {p p' : Spot S} (members : p'.ring.G.members = p.ring.G.members) (star : p'.ring.G.star = p.ring.G.star)
    (form : p'.ring.G.lowFirst = p.ring.G.lowFirst) (share : p'.share g = p.share g) (kw : p'.kw = p.kw)
    (shown : (p'.x.ctW, p'.x.ctV, p'.x.dgV, p'.x.dg) = (p.x.ctW, p.x.ctV, p.x.dgV, p.x.dg)) (w : p'.w = p.w) (key : p'.key g = p.key g)
    (more : p'.x.more = p.x.more) (mores : ∀ l, l ≠ p.ring.G.star → (p'.x.mores l).1 = (p.x.mores l).1) (free : p'.free = p.free) :
    p'.view g = p.view g := by
  have dg : p'.x.dg = p.x.dg := congrArg (·.2.2.2) shown
  have mo : p'.more g = p.more g := funext fun l => by
    rw [Spot.more, Spot.more, star, members, w, more, free, sum_congr rfl fun l hl => mores l (ne_of_mem_erase hl)]
    split_ifs with c
    · rfl
    · rw [mores l c]
  rw [Spot.view, Spot.view, Spot.real, Spot.real, Spot.kappa, Spot.kappa, share, mo, kw, key, w, shown, dg, form, more, members, free]
theorem view_keys {p p' : Spot S} (h : p'.view g = p.view g) : p'.kw = p.kw ∧ p'.key g = p.key g ∧ p'.kappa = p.kappa := by
  rw [Spot.view, Spot.view] at h
  simp only [Prod.mk.injEq] at h
  exact ⟨h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2⟩
theorem free_congr {p p' : Spot S} (star : p'.ring.G.star = p.ring.G.star) (opened : p'.x.opened = p.x.opened)
    (mores : p'.x.mores = p.x.mores) (R : (p'.ht.2 p.ring.G.star).2 = (p.ht.2 p.ring.G.star).2) : p'.free = p.free := funext fun l => by
  rw [Spot.free, Spot.free, star, opened, mores]
  split_ifs with c
  · rw [c.1, R]
  · rfl
end DealtWrap.LowFirst
