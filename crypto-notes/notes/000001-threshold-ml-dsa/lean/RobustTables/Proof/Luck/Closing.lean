import RobustTables.Proof.Luck.Plan
import RobustTables.Proof.Luck.Flat

/-! # The test of the roots

If the coordinator forms each root again on true claims, the leaf on the honest Commit and the root above it stand in the table. They were known calls when
the roots stood, or a call came late. -/
noncomputable section
namespace RobustTables.Luck
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
namespace Close

section General
variable {Q σ ε α β : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)}
theorem mem_run_bind {x : ExceptT ε (Prog Q R) α} {f : α → ExceptT ε (Prog Q R) β} {s : σ} {r : Except ε β × σ} {b : β}
    (hr : r ∈ (lawWith h (x >>= f).run s).support) (e : r.1 = .ok b) :
    ∃ a t, (.ok a, t) ∈ (lawWith h x.run s).support ∧ r ∈ (lawWith h (f a).run t).support := by
  rw [ExceptT.run_bind, mem_lawWith_seq] at hr
  obtain ⟨⟨y, t⟩, hy, hr⟩ := hr
  cases y with
  | ok a => exact ⟨a, t, hy, hr⟩
  | error y => rw [mem_lawWith_pure.1 hr] at e; cases e
theorem mem_run_pure {a b : α} {s : σ} {r : Except ε α × σ} (hr : r ∈ (lawWith h (pure a : ExceptT ε (Prog Q R) α).run s).support)
    (e : r.1 = .ok b) : b = a := by
  rw [ExceptT.run_pure, mem_lawWith_pure] at hr; rw [hr] at e; cases e; rfl
theorem mem_run_lift {x : Prog Q R α} {a : α} {s t : σ} (hr : (.ok a, t) ∈ (lawWith h (ExceptT.lift x : ExceptT ε (Prog Q R) α).run s).support) :
    (a, t) ∈ (lawWith h x s).support := by
  rw [ExceptT.run_lift, mem_lawWith_map] at hr
  obtain ⟨y, hy, e⟩ := hr
  cases e; exact hy
theorem mem_run_mapM {f : β → ExceptT ε (Prog Q R) α} {g : α → β}
    (hf : ∀ b s r a, r ∈ (lawWith h (f b).run s).support → r.1 = .ok a → g a = b) (l : List β) :
    ∀ s r x, r ∈ (lawWith h (l.mapM f).run s).support → r.1 = .ok x → x.map g = l := by
  induction l with
  | nil => intro s r x hr e; rw [List.mapM_nil] at hr; rw [mem_run_pure hr e]; rfl
  | cons b l ih =>
    intro s r x hr e
    rw [List.mapM_cons] at hr
    obtain ⟨a, t, ha, hr⟩ := mem_run_bind hr e
    obtain ⟨y, u, hy, hr⟩ := mem_run_bind hr e
    rw [mem_run_pure hr e, List.map_cons, hf b s _ a ha rfl, ih t _ y hy rfl]
theorem zip_of_forall₂ {P : α → β → Prop} {l : List α} {v : List β} (h : List.Forall₂ P l v) {a : α} (ha : a ∈ l) : ∃ e, (a, e) ∈ l.zip v ∧ P a e := by
  induction h with
  | nil => cases ha
  | cons hp _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hp⟩
    · obtain ⟨e, he, hp⟩ := ih ha; exact ⟨e, List.mem_cons_of_mem _ he, hp⟩
end General

variable {p : Profile} {X : Firm p} (C C' : Finset p.Party) (Q : ℕ) (key : Key) (Z : X.Cheats) (ν : (z : Cell X) → PMF z.Val) (g : X.Fixed)
abbrev net := onOrder C C' Q key Z (mixed ν Firmly g)
variable {C C' Q key Z ν g}
/-- Any code lets the table grow. -/
theorem grown {α : Type} {c : X.Office α} {σ : St Z} {r} (hr : r ∈ (lawWith (net C C' Q key Z ν g) c σ).support) : Grown σ.2.2 r.2.2.2 := by
  obtain ⟨N, s, T⟩ := σ
  have h := grown_mixed ((mem_onMove C C' Q key _).1 ((mem_onOrder C C' Q key _).1 hr))
  exact h
/-- A call of an oracle ahead of the message is one call on the table. -/
theorem mem_early {z : X.Early} {σ : St Z} {r} (hr : r ∈ (lawWith (net C C' Q key Z ν g) (order (.early z)) σ).support) :
    (r.1, r.2.2.2) ∈ (mixed ν Firmly g (fore z) σ.2.2).support := by
  obtain ⟨N, s, T⟩ := σ
  have h1 := (mem_onMove C C' Q key _).1 ((mem_onOrder C C' Q key _).1 hr)
  have e : ((order (.early z)).serve (network C Z) N).serve (host C C' Q key) s =
      (fun y : z.Val => ((y, N), s)) <$> call (R := Cell.Val (X := X)) (fore z) := rfl
  rw [e, mem_lawWith_map] at h1
  obtain ⟨y, hy, e⟩ := h1
  rw [lawWith_call] at hy
  simp only [Prod.mk.injEq] at e
  obtain ⟨⟨⟨e1, -⟩, -⟩, e2⟩ := e
  rw [← e1, ← e2]; exact hy

variable (C C' Q key Z ν g) in
/-- Each result of the code meets `P` in each later table. -/
def Gives {α : Type} (c : X.Office α) (P : α → Tabs X → Prop) : Prop :=
  ∀ σ, ∀ r ∈ (lawWith (net C C' Q key Z ν g) c σ).support, ∀ T, Grown r.2.2.2 T → P r.1 T
namespace Gives
variable {α β : Type}
theorem pure {a : α} {P : α → Tabs X → Prop} (h : ∀ T, P a T) : Gives C C' Q key Z ν g (Pure.pure a) P := fun σ r hr T _ => by
  rw [mem_lawWith_pure.1 hr]; exact h T
theorem bind {c : X.Office α} {f : α → X.Office β} {P : α → Tabs X → Prop} {P' : β → Tabs X → Prop} (h : Gives C C' Q key Z ν g c P)
    (h' : ∀ a, Gives C C' Q key Z ν g (f a) fun b T => P a T → P' b T) : Gives C C' Q key Z ν g (c >>= f) P' := fun σ r hr T hT => by
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  exact h' y.1 y.2 r hr T hT (h σ y hy T ((grown hr).trans hT))
theorem mono {c : X.Office α} {P P' : α → Tabs X → Prop} (h : Gives C C' Q key Z ν g c P) (i : ∀ a T, P a T → P' a T) : Gives C C' Q key Z ν g c P' :=
  fun σ r hr T hT => i _ _ (h σ r hr T hT)
theorem fixed {z : X.Early} (hz : Firmly (fore z)) : Gives C C' Q key Z ν g (order (.early z)) fun y _ => y = g.early z := fun σ r hr T _ => by
  rcases mem_mixed (mem_early hr) with ⟨-, e⟩ | ⟨n, -⟩
  · exact congrArg Prod.fst e
  · exact absurd hz n
theorem drawn {z : X.Early} (hz : ¬ Firmly (fore z)) : Gives C C' Q key Z ν g (order (.early z)) fun y T => T (fore z) = some y := fun σ r hr T hT => by
  rcases mem_mixed (mem_early hr) with ⟨n, -⟩ | ⟨-, e, -⟩
  · exact absurd n hz
  · exact hT _ _ e
theorem each {n : ℕ} {f : Fin n → X.Office α} {P : Fin n → α → Tabs X → Prop} (h : ∀ i, Gives C C' Q key Z ν g (f i) (P i)) :
    Gives C C' Q key Z ν g (each n f) fun v T => ∀ i, P i (v i) T := by
  induction n with
  | zero => exact pure fun _ i => i.elim0
  | succ n ih => exact (h 0).bind fun a => (ih fun i => h i.succ).bind fun v => pure fun T hv ha i => Fin.cases ha hv i
theorem mapM {f : β → X.Office α} {P : β → α → Tabs X → Prop} (h : ∀ b, Gives C C' Q key Z ν g (f b) (P b)) (l : List β) :
    Gives C C' Q key Z ν g (l.mapM f) fun v T => List.Forall₂ (fun b a => P b a T) l v := by
  induction l with
  | nil => rw [List.mapM_nil]; exact pure fun _ => .nil
  | cons b l ih => rw [List.mapM_cons]; exact (h b).bind fun a => ih.bind fun v => pure fun T hv ha => .cons ha hv
theorem remake (A : Mat) (a : Name) (j : p.Party) (c : X.Claimed) :
    Gives C C' Q key Z ν g (remake (fun z => order (.early z)) A a j c) fun m _ => m = g.remade A a j c := by
  refine (fixed (z := .noise a j c.η c.shares) trivial).bind fun y => Gives.bind (each (P := fun l v _ =>
    v = if l ∈ (members a).erase j then g.early (.pad a s(j, l) (c.keys l)) else 0) fun l => ?_) fun π => pure fun T hπ hy => ?_
  · split
    · exact fixed trivial
    · exact pure fun _ => rfl
  · rw [hy, funext hπ]; rfl
end Gives

/-- The table holds the root, on leaves among which those of `K` are formed again from the claims. -/
def Formed (g : X.Fixed) (A : Mat) (b : Name) (K : Finset Name) (j : p.Party) (o : (Name → Salt × Sent) × (Name → Salt × X.Claimed)) (d : Dig) (T : Tabs X) : Prop :=
  ∃ l, T (fore (.root b j l)) = some d ∧ List.Forall₂ (fun a e => a ∈ K → T (fore (.leaf a j (o.2 a).1 (g.remade A a j (o.2 a).2))) = some e) (X.leaves b j) l
theorem gives_root (A : Mat) (b : Name) (K : Finset Name) (j : p.Party) (o) : Gives C C' Q key Z ν g (rootOf A b K j o) (Formed g A b K j o) := by
  refine Gives.bind (Gives.mapM (P := fun a (e : Dig) T => a ∈ K → T (fore (.leaf a j (o.2 a).1 (g.remade A a j (o.2 a).2))) = some e) (fun a => ?_) _)
    fun l => (Gives.drawn (z := .root b j l) id).mono fun d T hd hl => ⟨l, hd, hl⟩
  split
  · exact (Gives.remake A a j _).bind fun m => (Gives.drawn (z := .leaf a j (o.2 a).1 m) id).mono fun e T he hm _ => hm ▸ he
  · rename_i hK; exact fun _ _ _ _ _ h => absurd h hK
theorem remade_congr {A : Mat} {a : Name} {j : p.Party} {c t : X.Claimed}
    (h : c.η = t.η ∧ (∀ l ∈ (members a).erase j, c.keys l = t.keys l) ∧ c.shares = t.shares ∧ c.μ = t.μ) : g.remade A a j c = g.remade A a j t := by
  unfold Fixed.remade
  rw [h.1, h.2.2.1, h.2.2.2]
  congr 2; funext l
  split
  · rw [h.2.1 l ‹_›]
  · rfl
end Close
open Close

theorem closing_of (_ : Sound.Keeps) (_ : Frames) (hf : FramesRun) (ha : Apart) : Closing := by
  intro p X C C' Q ε key Z g H ν fine b K slot roots o σ lock r hr x e
  obtain ⟨fit, by'⟩ := hf p X C C' Q ε key Z g H ν fine _ _ _ σ (((ha p X ε fine.ok).2 b K).2.2.2.2 key.1.2 roots o) lock.toFit r hr
  have same (b' : Name) : r.2.1.roots b' = σ.1.roots b' := by'.roots b' fun h => nomatch h.1
  obtain ⟨again, σ₁, h₁, hr⟩ := mem_run_bind hr e
  have grow := grown hr
  obtain ⟨_, σ₂, h₂, hr⟩ := mem_run_bind hr e
  refine ⟨mem_run_mapM (g := Stock.attempt) (fun a s r y hr e => ?_) _ _ r x hr e, fun a hK hb agree foul => ?_⟩
  · obtain ⟨_, _, -, hr⟩ := mem_run_bind hr e
    rw [mem_run_pure hr e]; rfl
  have formed := Gives.each (fun j => gives_root key.1.2 b K j (o j)) σ _ (mem_run_lift h₁) _ grow
  have met (j : p.Party) (hj : j ∈ X.crew b) : again j = roots j := by
    by_contra n
    have : (Event.all { named := {j ∈ X.crew b | again j ≠ roots j} }).Nonempty := ⟨j, mem_union_left _ (mem_filter.2 ⟨hj, n⟩)⟩
    rw [raise, if_pos this] at h₂
    cases mem_lawWith_pure.1 h₂
  have home : X.batch (.attempt a) = b := by
    obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 hb
    cases y <;> cases e
    exact ((fine.ok.items b).2 _).1 hy
  by_contra late
  refine foul fun j hj => ?_
  obtain ⟨hm, hC⟩ := mem_inter.1 hj
  have crew : j ∈ X.crew b := home ▸ (fine.ok.panels a).2.2 hm
  obtain ⟨l, root, leaves⟩ := formed j
  obtain ⟨d, hd, leaf⟩ := zip_of_forall₂ leaves (a := a) (List.mem_filter.2 ⟨hb, decide_eq_true hm⟩)
  have leaf := leaf hK
  rw [remade_congr (agree j hm)] at leaf
  replace root : r.2.2.2 (fore (.root b j l)) = some (roots j) := met j crew ▸ root
  have held := fit.stood b
  have known : (r.2.1.roots b).2 (.root b j l) ≠ none := fun n => late ⟨b, j, hC, .inl ⟨l, roots j, same b ▸ lock.sent j crew, root, n⟩⟩
  have known' := fun n => late ⟨b, j, hC, .inr ⟨l, a, d, _, _, known, hd, leaf, n⟩⟩
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 known
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 known'
  have ev := (held _ v hC hv).symm.trans root
  have ew := (held _ w hC hw).symm.trans leaf
  rw [same b] at hv hw
  rw [home]
  exact ⟨l, _, d, roots j, lock.sent j crew, hv.trans ev, leaves.length_eq.symm, hd, hw.trans ew⟩

end RobustTables.Luck
