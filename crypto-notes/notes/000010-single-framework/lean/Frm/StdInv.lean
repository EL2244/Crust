import Frm.StdRun
namespace Frm.Std
open Skel
variable {Pt Pb In Sl X O Out HX HY : Type}

structure Gh (Pt In Sl X O HX HY : Type) where
  k : X
  s : MSt Pt In Sl O
  appr : List (Appr Pt In)
  cs : Nat → Bool
  lw : Nat → Dist X
  op : Nat → Bool
  τ : Table HX HY

section
variable (pub : X → Pb) (mk : List Pt → Pb) (m : Gh Pt In Sl X O HX HY) (es : Nat → X)
def entry : Nat → Pb × X | 0 => (pub m.k, m.k) | g + 1 => (mk ((m.s.ws g).getD []), es g)
def cacheOf : Cache Pb X := fun g => if m.cs g then some (entry pub mk m es g) else none
def srcOf : SSt Pt X := ⟨m.k, m.s.given, fun g => (m.s.ws g).map fun W => (W, es g), m.s.handed⟩
def real : RS Pt Pb In Sl X O HX HY := (⟨cacheOf pub mk m es, m.appr, m.s.held, m.s.ph⟩, (srcOf m es, m.τ))
def idl : IS Pt In Sl X O HX HY := (m.s, (m.k, m.τ, m.appr, m.s.given))
def Avail (s : MSt Pt In Sl O) (i : Pt) : Nat → Prop | 0 => i ∈ s.given | g + 1 => (g, i) ∈ s.handed
noncomputable def Gh.cache (g : Nat) : Gh Pt In Sl X O HX HY := { m with cs := put m.cs g true }

theorem keep_eq (g : Nat) : (cacheOf pub mk m es).keep g (entry pub mk m es g) = cacheOf pub mk (m.cache g) es := by
  have e : ∀ g', entry pub mk (m.cache g) es g' = entry pub mk m es g' := fun g' => by cases g' <;> rfl
  funext g'
  unfold Cache.keep
  by_cases c : g' = g
  · subst c
    cases h : m.cs g' <;> simp [cacheOf, Gh.cache, put, h] <;> exact e _ |>.symm
  · cases h : m.cs g <;> simp [cacheOf, Gh.cache, put, h, c] <;> rfl
theorem look_yes {i : Pt} {g : Nat} (h : Avail m.s i g) (hw : ∀ g i, (g, i) ∈ m.s.handed → (m.s.ws g).isSome) :
    look1 (cacheOf pub mk m es) g (srcAns pub mk (srcOf m es) i g) =
      (some (entry pub mk m es g).1, cacheOf pub mk (m.cache g) es) := by
  have a : srcAns pub mk (srcOf m es) i g = some (entry pub mk m es g) := by
    cases g with
    | zero => exact if_pos h
    | succ g =>
      refine (if_pos h).trans ?_
      have := hw g i h
      show ((m.s.ws g).map fun W => (W, es g)).map _ = some (mk ((m.s.ws g).getD []), es g)
      cases c : m.s.ws g with
      | none => rw [c] at this; cases this
      | some W => rfl
  rw [a]
  simp only [look1, keep_eq]
  refine Prod.ext ?_ rfl
  have e : entry pub mk (m.cache g) es g = entry pub mk m es g := by cases g <;> rfl
  simp [cacheOf, Gh.cache, put, ← e]
theorem look_no {i : Pt} {g : Nat} (h : ¬ Avail m.s i g) :
    look1 (cacheOf pub mk m es) g (srcAns pub mk (srcOf m es) i g) = (none, cacheOf pub mk m es) := by
  have a : srcAns pub mk (srcOf m es) i g = none := by cases g <;> exact if_neg h
  rw [a]; rfl
theorem pubs_eq {idx : Sl → Option Nat} {a : Sl} (h : ∀ g ∈ 0 :: (idx a).toList.map (· + 1), m.cs g = true) :
    pubs (cacheOf pub mk m es) (0 :: (idx a).toList.map (· + 1)) = some (pubsOf mk idx m.s.ws (pub m.k) a) := by
  have h0 := h 0 (by simp)
  cases c : idx a with
  | none => simp [pubs, pubsOf, cacheOf, h0, c, entry]
  | some g =>
    have h1 := h (g + 1) (by simp [c])
    simp [pubs, pubsOf, cacheOf, h0, h1, c, entry]
end

structure Okay (Γ : Prg Pt Pb In Sl X O HX HY) (F : Alg X Pb In Out HX HY) (P : Pol Pt) (D : X → Dist X) (mk : List Pt → Pb)
    (idx : Sl → Option Nat) (d n : Nat) (m : Gh Pt In Sl X O HX HY) : Prop where
  supp : F.gen.Supp m.k
  held : ∀ i g, (i, g) ∈ m.s.held → m.cs g = true
  cached : ∀ g, m.cs (g + 1) = true → (m.s.ws g).isSome
  handed : ∀ g i, (g, i) ∈ m.s.handed → (m.s.ws g).isSome
  lt : ∀ g, (m.s.ws g).isSome → g < n
  unset : ∀ g, m.s.ws g = none → (m.lw g).mass = 1 ∧ m.op g = false
  law : ∀ g, (m.s.ws g).isSome → m.op g = false → m.lw g = D m.k
  bound : ∀ nm x vs, m.s.ph nm = some (x, vs) → P.Signed Γ.once m.appr x ∧ (∀ g ∈ Γ.G nm.1, m.cs g = true) ∧
    (m.s.tr nm = none → vs = [])
  unop : ∀ a g, idx a = some g → m.s.tr (a, none) = none → m.op g = false
  tr : ∀ nm l, m.s.tr nm = some l → ∃ x vs y, m.s.ph nm = some (x, vs) ∧ (∀ g, idx nm.1 = some g → m.lw g = .pure y ∧ m.op g = true) ∧
    (idx nm.1 = none → y = m.k) ∧
    ev m.τ (trace Γ nm.1 (pubsOf mk idx m.s.ws (F.pub m.k) nm.1) x (two m.k y) (d - vs.length) vs) = some l

noncomputable def pot (n : Nat) (ε : Rat) (op : Nat → Bool) : Rat := lsum (List.range n) fun g => if op g then 0 else ε
theorem pot_nonneg (n : Nat) {ε : Rat} (h : 0 ≤ ε) (op) : 0 ≤ pot n ε op :=
  lsum_nonneg fun g _ => by split; exact Rat.le_refl; exact h
theorem pot_put {n g : Nat} (ε : Rat) {op : Nat → Bool} (hg : g < n) (h : op g = false) : pot n ε op = pot n ε (put op g true) + ε := by
  unfold pot
  have e := lsum_ite_eq (List.nodup_range (n := n)) (List.mem_range.2 hg) fun _ => ε
  refine Eq.trans ?_ (congrArg (_ + ·) e)
  rw [← lsum_add]
  refine lsum_congr fun x _ => ?_
  by_cases c : x = g
  · subst c; simp [put, h]
  · have c' : ¬ g = x := fun e => c e.symm
    simp [put, c, c']

variable {Γ : Prg Pt Pb In Sl X O HX HY} {F : Alg X Pb In Out HX HY} {P : Pol Pt} {D : X → Dist X} {mk : List Pt → Pb}
  {idx : Sl → Option Nat} {d n : Nat} {m : Gh Pt In Sl X O HX HY}
theorem signed_cons {once : Bool} {l : List (Appr Pt In)} {x} (h : P.Signed once l x) (a) : P.Signed once (a :: l) x := by
  obtain ⟨W, o, g⟩ := h
  have c : ∀ {i}, Approved l i W x → Approved (a :: l) i W x := fun h => h.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
  refine ⟨W, o, ?_⟩
  cases once
  · obtain ⟨i, a1, a2, a3⟩ := g; exact ⟨i, a1, a2, c a3⟩
  · exact fun i hi e => c (g i hi e)
theorem Okay.table (h : Okay Γ F P D mk idx d n m) {τ} (e : TExt m.τ τ) : Okay Γ F P D mk idx d n { m with τ := τ } :=
  { h with tr := fun nm l t => let ⟨x, vs, y, a, b, c, z⟩ := h.tr nm l t; ⟨x, vs, y, a, b, c, ev_ext e z⟩ }
theorem Okay.approve (h : Okay Γ F P D mk idx d n m) (a) : Okay Γ F P D mk idx d n { m with appr := a :: m.appr } :=
  { h with bound := fun nm x vs e => let ⟨p, q⟩ := h.bound nm x vs e; ⟨signed_cons p a, q⟩ }
theorem cs_cache {g g' : Nat} (h : m.cs g' = true) : (m.cache g).cs g' = true := by
  show put m.cs g true g' = true
  unfold put; split; rfl; exact h
theorem Okay.cache (h : Okay Γ F P D mk idx d n m) {i g} (a : Avail m.s i g) : Okay Γ F P D mk idx d n (m.cache g) :=
  { h with
    held := fun i g e => cs_cache (h.held i g e)
    cached := fun g' e => by
      by_cases c : g' + 1 = g
      · subst c; exact h.handed _ _ a
      · exact h.cached g' ((put_ne m.cs true c).symm.trans e)
    bound := fun nm x vs e => let ⟨p, q, r⟩ := h.bound nm x vs e; ⟨p, fun g hg => cs_cache (q g hg), r⟩ }
theorem Okay.hold (h : Okay Γ F P D mk idx d n m) {i g} (a : Avail m.s i g) :
    Okay Γ F P D mk idx d n { m.cache g with s := { m.s with held := (i, g) :: m.s.held } } :=
  { h.cache a with
    held := fun j g' e => by
      rcases List.mem_cons.1 e with e | e
      · cases e; exact put_self m.cs g true
      · exact cs_cache (h.held j g' e) }
theorem Okay.give (h : Okay Γ F P D mk idx d n m) (i : Pt) :
    Okay Γ F P D mk idx d n { m with s := { m.s with given := i :: m.s.given } } := { h with }
theorem Okay.hand (h : Okay Γ F P D mk idx d n m) {g i} (a : (m.s.ws g).isSome) :
    Okay Γ F P D mk idx d n { m with s := { m.s with handed := (g, i) :: m.s.handed } } :=
  { h with handed := fun g' j e => (List.mem_cons.1 e).elim (fun e => by cases e; exact a) (h.handed g' j) }
theorem Okay.bind (h : Okay Γ F P D mk idx d n m) {nm x} (e : m.s.ph nm = none) (s : P.Signed Γ.once m.appr x)
    (c : ∀ g ∈ Γ.G nm.1, m.cs g = true) :
    Okay Γ F P D mk idx d n { m with s := { m.s with ph := put m.s.ph nm (some (x, [])) } } :=
  { h with
    bound := fun nm' x' vs t => by
      by_cases q : nm' = nm
      · subst q; cases (put_self m.s.ph nm' _).symm.trans t; exact ⟨s, c, fun _ => rfl⟩
      · exact h.bound nm' x' vs ((put_ne m.s.ph _ q).symm.trans t)
    tr := fun nm' l t => by
      obtain ⟨x', vs, y, a, r⟩ := h.tr nm' l t
      refine ⟨x', vs, y, (put_ne m.s.ph _ fun q => ?_).trans a, r⟩
      subst q; rw [e] at a; cases a }

end Frm.Std
