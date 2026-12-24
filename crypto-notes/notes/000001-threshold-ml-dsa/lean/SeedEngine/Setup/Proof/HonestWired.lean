import SeedEngine.Setup.Proof.Honest
/-! An honest run on a KEM stores if no decapsulation fails. -/
noncomputable section
namespace SeedEngine.Setup.Proof
open Finset Classical Common Common.Hop Setting
open Function hiding eval
open GyreHelped.Links (eachOf Nil Key)
open GyreHelped.Links.Kem (Ask Seeds Client seeds owner opener)
open SeedEngine.Keyed (fetch answering)
open scoped ENNReal
namespace Net

section Tools
variable {Q Q' α β σ τ ι : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → PMF (R x × σ)}

theorem Sure.still [Fintype ι] {f : ι → Prog Q R β} {v : ι → β} (hf : ∀ i s, Sure h (f i) s fun a s' => a = v i ∧ s' = s) (s : σ) :
    Sure h (GyreHelped.Links.eachOf f) s fun a s' => a = v ∧ s' = s := by
  have k {n : ℕ} (e : Fin n → ι) : Sure h (Common.each n fun i => f (e i)) s fun a s' => (a = fun i => v (e i)) ∧ s' = s := by
    induction n with
    | zero => exact .pure ⟨funext fun i => i.elim0, rfl⟩
    | succ n ih =>
      refine (hf _ s).bind fun a s₁ k => ?_
      obtain ⟨rfl, rfl⟩ := k
      refine Sure.bind (ih fun i => e i.succ) fun u s₂ k' => .pure ⟨?_, k'.2⟩
      rw [k'.1]; funext i; cases i using Fin.cases <;> rfl
  exact Sure.map ((k _).mono fun a s' e => ⟨by rw [e.1]; funext i; simp, e.2⟩)
theorem Sure.under {k : (x : Q') → τ → Prog Q R (R' x × τ)} {x : Q'} {u : τ × σ} {P : R' x → τ × σ → Prop}
    (a : Sure h (k x u.1) u.2 fun r s => P r.1 (r.2, s)) : Sure (under h k) (.ask x .ret) u P :=
  .ask fun r hr => by obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact a y hy
end Tools

variable {G : Setting} {W : G.Wiring} (z : Seeds W.κ G.H G.Slot) (hash : G.Pairing Key → G.K)

/-- The answers of the KEM on drawn keys and links. -/
def kemAns : (q : Ask W.κ G.H G.Slot) → q.Reply
  | .link x => z.links x
  | .open j c => W.κ.decaps (z.keys j).2 c
/-- `F` under the key of a link. -/
abbrev bytes (W : G.Wiring) : Fn G G.K := fun y => W.F y.1 y.2.label
/-- The honest parties, the KEM and the hash on fixed answers. -/
def ev : (c : G.Call G.K ⊕ Outer W) → G.State G.K → PMF (Two Call.Ans Outer.Ans c × G.State G.K) := fun c s =>
  fixed (V := Outer.Ans) (Sum.rec (kemAns z) hash) (underBytes c s)

variable {z hash}
theorem ev_below (c : G.Call G.K) (s) :
    Sure (ev z hash) (.ask (.inl c) .ret) s fun a s' => ∃ V, Move (bytes W) s c a s' V :=
  .ask fun r hr => fixed_move (by rwa [ev, underBytes, fixed_via (g' := bytes W) fun _ => rfl] at hr)
theorem ev_outer (c : Outer W) (s) :
    Sure (ev z hash) (.ask (.inr c) .ret) s fun a s' => a = (Sum.rec (kemAns z) hash c : Outer.Ans c) ∧ s' = s :=
  .ask fun r hr => by cases (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨rfl, rfl⟩

variable (z) (τ : G.Terms) (run : G.H → G.Id)
/-- What `j` encapsulates toward `l`. -/
def outOf (j l : G.H) : Option (W.κ.CT × Key) :=
  if c : l ∈ (G.holders τ).erase j ∧ l ∉ G.corrupt then some (z.links (run j, ⟨l, c.2⟩)) else none
/-- Its secret. -/
def secret (j l : G.H) : Key := ((outOf z τ run j l).map Prod.snd).getD 0
variable (hash) in
/-- The pair keys. -/
def keyOf (n : G.Dg) (j l : G.H) : G.K :=
  if l ∈ (G.holders τ).erase j then hash (n, s(j, l),
    if j < l then (secret z τ run j l, secret z τ run l j) else (secret z τ run l j, secret z τ run j l))
  else Classical.arbitrary _

theorem keyOf_symm (n) {j l} (hj : j ∈ G.holders τ) (hl : l ∈ G.holders τ) (ne : j ≠ l) :
    keyOf z hash τ run n j l = keyOf z hash τ run n l j := by
  rw [keyOf, keyOf, if_pos (mem_erase.2 ⟨ne.symm, hl⟩), if_pos (mem_erase.2 ⟨ne, hj⟩), Sym2.eq_swap]
  rcases ne.lt_or_gt with c | c
  · rw [if_pos c, if_neg c.not_gt]
  · rw [if_neg c.not_gt, if_pos c]

theorem keyOf_twin (n) (y) : Twin (bytes W) (τ, y) (keyOf z hash τ run n) := fun j hj l hl ne k k' w => by
  have e := keyOf_symm (hash := hash) z τ run n hj hl ne
  have v (o o' : G.K) (a a' : Sym2 G.H) (e : o = o') (e' : a = a') :
    (W.F o (Plain.label ((τ, y), a, .inl w)) : G.K) = W.F o' (Plain.label ((τ, y), a', .inl w)) := by subst e e'; rfl
  exact v _ _ s(j, l) s(l, j) e Sym2.eq_swap

variable {z τ run}
theorem wiredRelay_kept (ok : G.Ok) (hon : ∀ j ∈ G.holders τ, j ∉ G.corrupt) (inj : Set.InjOn run (G.holders τ))
    (good : ∀ x : G.Slot, W.κ.decaps (z.keys x.host).2 (z.links x).1 = (z.links x).2) (ek c₀) :
    Sure (under (ev z hash) (layer (onBytes ek))) (wiredRelay τ run c₀) (fun _ => none, blank G G.K) fun v u => AllStored τ v ∧
      ∃ y, ∀ j ∈ G.holders τ, u.2 (run j) =
        .stored (takenAt (bytes W) (naming τ y) (keyOf z hash τ run (G.hashName (naming τ y))) j) := by
  have pass {c : G.Call G.K} (u : G.Kept Key × G.State G.K) : Sure (ev z hash) ((·, u.1) <$> (onBytes ek).below c) u.2
      fun r s' => ∃ V, Move (bytes W) u.2 c r.1 s' V := Sure.map (ev_below c u.2)
  refine (start_sure (g := bytes W) Prod.snd hon inj (fun _ u => .under (pass u)) rfl).bind fun salts s₁ k₁ => ?_
  set y := fun l => (salts l).getD (Classical.arbitrary _)
  let n := G.hashName (naming τ y)
  refine (Sure.holders (view := fun j u => (u.1 (run j), u.2 (run j))) (Pre := fun j v => v.2 = .salted j τ (y j))
    (Post := fun j a v => a = some (⟨j, τ, n⟩, fun l => (outOf z τ run j l).map Prod.fst) ∧
      v = (some (⟨j, τ, n⟩, fun l => (outOf z τ run j l).map Prod.snd), .named j (naming τ y)))
    (fun j hj u e => .under (Sure.bind (ev_below _ _) fun a s' ⟨_, mv⟩ => ?name)) k₁).bind fun cts s₂ k₂ => ?_
  case name =>
    obtain ⟨rfl, rfl⟩ := move_of_name mv e
    refine (Sure.still (v := outOf z τ run j) (fun l s => ?_) _).bind fun out s' k => .pure ?_
    · unfold outOf
      by_cases a : l ∈ (G.holders τ).erase j
      · have b := hon l (mem_erase.1 a).2
        rw [if_pos a, dif_neg b, dif_pos ⟨a, b⟩]
        exact Sure.map ((ev_outer _ s).mono fun _ _ k => ⟨congrArg some k.1, k.2⟩)
      · rw [if_neg a, dif_neg fun c => a c.1]; exact .pure ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := k
      refine ⟨⟨rfl, by simp only [update_self]; rfl⟩, fun l hl ne => ?_⟩
      have : run l ≠ run j := fun c => ne (inj hl hj c)
      simp only [update_of_ne this]
  let links := keyOf z hash τ run n
  refine (Sure.holders (view := fun j u => (u.1 (run j), u.2 (run j)))
    (Pre := fun j v => v = (some (⟨j, τ, n⟩, fun l => (outOf z τ run j l).map Prod.snd), .named j (naming τ y)))
    (Post := fun j a v => a = some (padded (bytes W) (dealtAt (bytes W) (naming τ y) links j)) ∧
      v.2 = .dealt (dealtAt (bytes W) (naming τ y) links j))
    (fun j hj u e => .under ?deal) fun j hj => (k₂ j hj).2).bind fun sent s₃ k₃ => ?_
  case deal =>
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    simp only [layer, e₁]
    refine (Sure.still (v := links j) (fun l s => ?_) _).bind fun lk s' k => ?_
    · by_cases a : l ∈ (G.holders τ).erase j
      · obtain ⟨ne, hl⟩ := mem_erase.1 a
        have a' : j ∈ (G.holders τ).erase l := mem_erase.2 ⟨ne.symm, hj⟩
        have o : outOf z τ run j l = some (z.links (run j, ⟨l, hon l hl⟩)) := dif_pos ⟨a, hon l hl⟩
        have o' : outOf z τ run l j = some (z.links (run l, ⟨j, hon j hj⟩)) := dif_pos ⟨a', hon j hj⟩
        simp only [o, Option.map_some, (k₂ l hl).1, Option.bind_some, o', Option.getD_some]
        refine (ev_outer _ s).bind fun e' s' k => (ev_outer _ s').mono fun _ _ k' => ⟨k'.1.trans ?_, k'.2.trans k.2⟩
        have d : e' = (z.links (run l, ⟨j, hon j hj⟩)).2 := k.1.trans (good (run l, ⟨j, hon j hj⟩))
        simp only [links, keyOf, if_pos a, secret, o, o', Option.map_some, Option.getD_some, d]
      · have o : outOf z τ run j l = none := dif_neg fun c => a c.1
        simp only [o, Option.map_none]
        exact .pure ⟨(if_neg a).symm, rfl⟩
    · obtain ⟨rfl, rfl⟩ := k
      refine Sure.map ((ev_below _ _).mono fun a s' ⟨_, mv⟩ => ?_)
      obtain ⟨rfl, rfl⟩ := move_of_deal mv e₂
      refine ⟨⟨rfl, update_self ..⟩, fun l hl ne => ?_⟩
      have : run l ≠ run j := fun c => ne (inj hl hj c)
      simp only [update_of_ne this]
  exact (relayEnd_kept (x := naming τ y) Prod.snd ok (keyOf_twin z τ run n _) inj (fun _ _ u => .under (pass u))
    (fun _ _ u => .under (pass u)) (fun _ u => .under (pass u)) k₃).mono fun _ _ k => ⟨k.1, y, k.2⟩

end Net
open Net

theorem wiredStores : WiredStores := fun G ok W τ run c₀ hon inj => by
  have f : 0 ≤ W.κ.failure := ENNReal.toReal_nonneg
  rw [ahead, sub_le_iff_le_add, GyreHelped.Links.Kem.chance, Env.Pr, GyreHelped.Links.Kem.law_sample, ← ENNReal.toReal_one]
  refine toReal_le_add_ofReal (mean_ne_top _ fun _ => PMF.coe_le_one _ _) (by positivity) ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← mean_const (seeds W.κ (Slot.host (G := G))) 1]
  refine (mean_le_add_bad _ (B := fun z => ∃ x ∈ univ, W.κ.decaps (z.keys (Slot.host x)).2 (z.links x).1 ≠ (z.links x).2)
    (fun _ => le_rfl) fun z _ good => (apply_true fun a ha => ?_).ge).trans (add_le_add le_rfl ((mean_ind_exists_le ..).trans_eq ?_))
  · push Not at good
    rw [Env.closed, Env.law_fixed, fixed_via (g' := kemAns z) fun q => by cases q <;> rfl] at ha
    obtain ⟨hash, ha⟩ := aside_fixed _ _ _ ha
    simp only [fixed_map, fixed_serve, lawWith_serve, lawWith_map, PMF.mem_support_map_iff] at ha
    obtain ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩ := ha
    exact (wiredRelay_kept ok hon inj (fun x => good x (mem_univ _)) _ c₀ u hu).1
  · simp only [GyreHelped.Links.Kem.fails, sum_const, card_univ, nsmul_eq_mul]

end SeedEngine.Setup.Proof
