import Moulin.JEraseA
/-! The erased run follows a checked statement. -/
namespace Threshold.Moulin
open Skel Lang
variable {O : Oracle} {code : Entry → Lang.Proc} {Γ Δ : Levels} {s t : St}

/-- The view of the game. -/
abbrev sees (code : Entry → Lang.Proc) : Ev Store → Ev Bytes := see (codeMachine code)
abbrev askQ (q : XQ) : Orc Chunk := .ask q .ret

theorem write_empty (s : St) (r : Region) {b : Array Nat} (h : b.size = 0) : s.write r b = s := by
  have e : s.arrs.modify r.a (splice · r.off b) = s.arrs := by
    apply Array.ext_getElem?
    intro j
    rw [Array.getElem?_modify]
    split
    · cases s.arrs[j]? <;> simp [splice, h]
    · rfl
  unfold St.write St.change
  rw [e]
theorem noPatch_commit {top : Bool} {d x : Slice} {b : Nat} (h : noPatch top (.commit d x b) = true) :
    d.a = 0 ∧ x.len = .lit 0 ∧ top = true := by
  unfold noPatch at h
  split at h
  all_goals simp_all

namespace SimsM
theorem value (h : Low Γ s t) {e : Expr} (he : e.ok Γ = true) :
    SimsM O (sees code) (value keepAll s e) (valueM t e) fun v v' => (e.hi Γ = false → v = v') ∧ e.eval s = some v := by
  unfold Lang.value valueM
  rw [← h.leak e he]
  refine (tell rfl rfl).bind fun _ _ _ => ?_
  cases hv : e.eval s with
  | none => exact fault
  | some v => exact pure ⟨fun hi => by rw [← h.eval e hi, hv]; rfl, rfl⟩
theorem shown (h : Low Γ s t) {e : Expr} (he : e.pub Γ = true) :
    SimsM O (sees code) (shown keepAll s e) (shownM t e) fun v v' => v = v' ∧ e.eval s = some v := by
  simp only [Expr.pub, Bool.and_eq_true, Bool.not_eq_true'] at he
  refine (value h he.1).bind fun v v' hv => ?_
  obtain rfl := hv.1 he.2
  exact (tell rfl rfl).bind fun _ _ _ => pure ⟨rfl, hv.2⟩
theorem region (h : Low Γ s t) {x : Slice} (hx : x.ok Γ = true) : SimsM O (sees code) (region keepAll s x) (regionM t x)
    fun r r' => r = r' ∧ r.a = x.a ∧ r.len ≤ (s.arr r.a).size ∧ x.len.eval s = some r.len := by
  simp only [Slice.ok, Bool.and_eq_true] at hx
  refine (shown h hx.1).bind ?_
  rintro _ _ ⟨rfl, -⟩
  refine (shown h hx.2).bind ?_
  rintro _ _ ⟨rfl, e⟩
  exact (check _).left fun _ hc => pure ⟨rfl, rfl, by simp at hc; simp only; omega, e⟩
theorem regions (h : Low Γ s t) : ∀ xs : List Slice, xs.all (·.ok Γ) = true →
    SimsM O (sees code) (xs.mapM (Lang.region keepAll s)) (xs.mapM (regionM t)) fun rs rs' => rs = rs' ∧ rs.map (·.a) = xs.map (·.a)
  | [], _ => pure ⟨rfl, rfl⟩
  | x :: xs, hx => by
    simp only [List.all_cons, Bool.and_eq_true] at hx
    rw [List.mapM_cons, List.mapM_cons]
    refine (region h hx.1).bind fun r _ e => (regions h xs hx.2).bind fun rs _ e' => pure ?_
    exact ⟨by rw [e.1, e'.1], by simp only [List.map_cons, e.2.1, e'.2]⟩
theorem values (h : Low Γ s t) : ∀ (j : Nat) (es : List Expr), argsIn Γ Δ j es = true →
    SimsM O (sees code) (es.mapM (Lang.value keepAll s)) (es.mapM (valueM t)) (SameLow Δ.var j)
  | _, [], _ => pure (SameLow.nil _ _)
  | j, e :: es, hx => by
    simp only [argsIn, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hx
    rw [List.mapM_cons, List.mapM_cons]
    refine (value h hx.1.1).bind fun v _ e => (values h (j + 1) es hx.2).bind fun vs _ e' => pure ?_
    refine SameLow.cons (fun hj => e.1 ?_) e'
    rcases hx.1.2 with h1 | h1
    · exact h1
    · rw [hj] at h1; cases h1
theorem loop {g : Nat → St → Full St} {g' : Nat → St → EM St} (hg : ∀ k s t, Low Γ s t → SimsM O (sees code) (g k s) (g' k t) (Low Γ)) :
    ∀ (n k : Nat) {s t : St}, Low Γ s t → SimsM O (sees code) (loop g n k s) (Lang.loop g' n k t) (Low Γ)
  | 0, _, _, _, h => pure h
  | n + 1, k, s, t, h => (hg k s t h).bind fun _ _ h' => loop hg n (k + 1) h'
theorem call (h : Low Γ s t) {hd : Lang.Head} {body : Stmt} {res : Expr} {x : Option Nat} {args : List Expr}
    {arrs : List Slice} (hc : callOk Γ Δ hd res x args arrs = true)
    (ih : ∀ s t, Low Δ s t → SimsM O (sees code) (exec (askO O) keepAll body s) (execM askQ body t) (Low Δ)) :
    SimsM O (sees code) (exec (askO O) keepAll (.call hd body res x args arrs) s) (execM askQ (.call hd body res x args arrs) t) (Low Γ) := by
  simp only [callOk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
  refine (values h 0 args h1).bind fun vs vs' hv => (regions h arrs (arrsIn_all 0 _ h2)).bind ?_
  rintro rs _ ⟨rfl, hr⟩
  refine (check _).left fun _ _ => ?_
  refine (ih _ _ (Low.frame hd hv (h.reads 0 arrs rs h2 hr) (by simp [h.read_size]))).bind fun u v hu => ?_
  have hb := hu.back 0 hd.params arrs rs h h3 hr
  cases x with
  | none => exact (value hu h4).bind fun _ _ _ => pure hb
  | some x =>
    simp only [resOut, Bool.and_eq_true] at h4
    exact (value hu h4.1).bind fun _ _ e => pure (hb.set x fun hx => e.1 (rise h4.2 hx))

theorem exec (c : Stmt) : ∀ {Γ : Levels} {top : Bool} (s t : St), c.ok Γ = true → noPatch top c = true → (top = true → Γ.arr 0 = false) →
    Low Γ s t → SimsM O (sees code) (exec (askO O) keepAll c s) (execM askQ c t) (Low Γ) := by
  induction c with
  | skip => exact fun _ _ _ _ _ h => pure h
  | stop => exact fun _ _ _ _ _ _ => stop
  | seq a b iha ihb =>
    intro Γ top s t hc hn h0 h; simp only [Stmt.ok, Bool.and_eq_true] at hc
    have hn := Bool.and_eq_true_iff.1 (show (noPatch top a && noPatch top b) = true from hn)
    exact (iha s t hc.1 hn.1 h0 h).bind fun s t h => ihb s t hc.2 hn.2 h0 h
  | set x e =>
    intro Γ top s t hc _ _ h; simp only [Stmt.ok, Bool.and_eq_true] at hc
    exact (value h hc.1).bind fun _ _ e => pure (h.set x fun hx => e.1 (rise hc.2 hx))
  | put a i e =>
    intro Γ top s t hc _ _ h; simp only [Stmt.ok, Bool.and_eq_true] at hc
    refine (shown h hc.1.1).bind ?_
    rintro j _ ⟨rfl, -⟩
    refine (value h hc.1.2).bind fun _ _ e => (check _).left fun _ _ => pure ?_
    exact h.change a (fun _ => size_wr) (fun _ => size_wr) fun hx _ => by rw [e.1 (rise hc.2 hx), h.arr a hx]
  | ite c a b iha ihb =>
    intro Γ top s t hc hn h0 h; simp only [Stmt.ok, Bool.and_eq_true] at hc
    have hn := Bool.and_eq_true_iff.1 (show (noPatch top a && noPatch top b) = true from hn)
    refine (shown h hc.1.1).bind ?_
    rintro v _ ⟨rfl, -⟩
    split
    · exact ihb s t hc.2 hn.2 h0 h
    · exact iha s t hc.1.2 hn.1 h0 h
  | «for» i lo hi body ih =>
    intro Γ top s t hc hn h0 h; simp only [Stmt.ok, Bool.and_eq_true] at hc
    refine (shown h hc.1.1).bind ?_
    rintro l _ ⟨rfl, -⟩
    refine (shown h hc.1.2).bind ?_
    rintro u _ ⟨rfl, -⟩
    exact loop (fun k s t h => ih (s.set i k) (t.set i k) hc.2 hn h0 (h.set i fun _ => rfl)) _ _ h
  | call hd body res x args arrs ih =>
    intro Γ top s t hc hn _ h; simp only [Stmt.ok] at hc
    have hn : noPatch false body = true := hn
    cases hl : anyVar Γ hd.vars args || anyArr Γ hd.params arrs <;>
      (rw [hl] at hc; simp only [cond, Bool.and_eq_true] at hc; exact call h hc.1 fun s t => ih s t hc.2 hn nofun)
  | xof d dst parts =>
    intro Γ top s t hc _ _ h; simp only [Stmt.ok, Bool.and_eq_true, Bool.or_eq_true] at hc
    refine (regions h parts hc.1.2).bind ?_
    rintro rs _ ⟨rfl, hr⟩
    refine (region h hc.1.1).bind ?_
    rintro r _ ⟨rfl, ha, hl, -⟩
    rw [← h.sz, Nat.min_eq_left hl]
    refine (tell rfl rfl).bind fun _ _ _ => (xof _ _ _ _).bind fun y y' e => pure (h.write r fun hx => ?_)
    rcases hc.2 with h1 | h1
    · rw [← ha, hx] at h1; cases h1
    · rw [e (h.parts parts rs h1 hr)]
  | reveal x e =>
    intro Γ top s t hc _ _ h
    refine (value h hc).bind fun v _ _ => (word rfl).bind ?_
    rintro _ _ rfl
    exact pure (h.set x fun _ => rfl)
  | reveals dst src =>
    intro Γ top s t hc _ _ h; simp only [Stmt.ok, Bool.and_eq_true] at hc
    refine (region h hc.1).bind ?_
    rintro r _ ⟨rfl, -⟩
    refine (region h hc.2).bind fun r' _ _ => (check _).left fun _ _ => (word rfl).bind ?_
    rintro _ _ rfl
    exact pure (h.write r fun _ => rfl)
  | commit dst src b =>
    intro Γ top s t hc hn h0 h; simp only [Stmt.ok, Bool.and_eq_true] at hc
    obtain ⟨e1, e2, e3⟩ := noPatch_commit hn
    refine (region h hc.1).bind ?_
    rintro r _ ⟨rfl, ha, -⟩
    refine (region h hc.2).bind fun r' _ hr => (check _).left fun _ _ => ?_
    have z : r'.len = 0 := by have := hr.2.2.2; rw [e2] at this; exact (Option.some.inj this).symm
    have w := write_empty s r (b := s.read r') (by simp only [St.read, slice, Array.size_extract]; omega)
    dsimp only
    rw [w]
    refine (tell rfl ?_).bind fun _ _ _ => pure h
    rw [← h.arr r.a (by rw [ha, e1]; exact h0 e3)]; rfl
  | reply a b =>
    intro Γ top s t hc _ _ h; simp only [Stmt.ok, Bool.and_eq_true, Bool.not_eq_true'] at hc
    refine (region h hc.1.1).bind ?_
    rintro r _ ⟨rfl, ha, -⟩
    refine (region h hc.1.2).bind fun _ _ _ => (tell rfl ?_).bind fun _ _ _ => pure h
    rw [← h.read r (by rw [ha]; exact hc.2)]; rfl
end SimsM
end Threshold.Moulin
