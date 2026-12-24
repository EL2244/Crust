import Gyre.Keyed.Proof.InvHost
import Gyre.Keyed.Proof.Walk
import Common.Tools.Coupled
/-! # One table against two, until a guess: the tables -/
noncomputable section
namespace Gyre.Keyed
open Common Gyre.Circuit Gyre.Engine Classical Function
open scoped ENNReal
variable {p : Setup} {π : Primitives} {Q α β σ τ : Type} {R : Q → Type}

theorem coupled_of_map' {α' : Type} {Rel : σ → τ → Prop} {p : PMF α'} {g : α' → σ} {g' : α' → τ} (h : ∀ v, Rel (g v) (g' v)) :
    Coupled Rel 1 0 (p.map g) (p.map g') :=
  .map ((Coupled.refl p).mono (fun v v' e => e ▸ h v) le_rfl le_rfl)
theorem coupled_support {Rel : α → β → Prop} {a : PMF α} {b : PMF β} (c : Coupled Rel 1 0 a b) :
    Coupled (fun x y => Rel x y ∧ y ∈ b.support) 1 0 a b := fun F F' h1 h => by
  have := c F (fun y => if y ∈ b.support then F' y else ⊤) h1 fun x y r => by
    split
    · exact h x y ⟨r, ‹_›⟩
    · exact le_top
  rwa [mean_congr b (g' := F') fun y hy => if_pos hy] at this
/-- Two hosts give equal answers on legal calls until the second state is dead. -/
theorem path_until {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Rel : σ → τ → Prop} {Dead : τ → Prop}
    {ok : Q → Prop} {ans : (x : Q) → R x → Prop} {post : α → Prop}
    (step : ∀ x s t, ok x → Rel s t →
      Coupled (fun r r' => Dead r'.2 ∨ (r.1 = r'.1 ∧ ans x r.1 ∧ Rel r.2 r'.2)) 1 0 (h x s) (h' x t))
    (stay : ∀ x t, Dead t → ∀ r ∈ (h' x t).support, Dead r.2) {c : Prog Q R α} (hc : Path ok ans post c) {s t} (hs : Rel s t) :
    Coupled (fun r r' => Dead r'.2 ∨ (r.1 = r'.1 ∧ Rel r.2 r'.2)) 1 0 (lawWith h c s) (lawWith h' c t) := by
  induction c generalizing s t with
  | ret a => exact Coupled.pure (.inr ⟨rfl, hs⟩)
  | draw l k ih =>
    have := (Coupled.refl l).bind (Rel₂ := fun r r' => Dead r'.2 ∨ (r.1 = r'.1 ∧ Rel r.2 r'.2))
      (f := fun b => lawWith h (k b) s) (f' := fun b => lawWith h' (k b) t) fun b b' e => by subst e; exact ih b (hc b) hs
    simpa [lawWith] using this
  | ask x k ih =>
    have := (step x s t hc.1 hs).bind (Rel₂ := fun r r' => Dead r'.2 ∨ (r.1 = r'.1 ∧ Rel r.2 r'.2)) (k₂ := 1) (ε₂ := 0)
      (f := fun r => lawWith h (k r.1) r.2) (f' := fun r => lawWith h' (k r.1) r.2) fun r r' e => by
        rcases e with d | ⟨e1, e2, e3⟩
        · exact .of_forall _ fun b hb _ => .inl (lawWith_inv (Inv := Dead) stay _ d b hb)
        · have := ih r.1 (hc.2 r.1 e2) e3; rwa [e1] at this ⊢
    simpa [lawWith] using this
theorem path_any (c : Prog Q R α) : Path (fun _ => True) (fun _ _ => True) (fun _ => True) c := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨trivial, fun r _ => ih r⟩

abbrev Owned (p : Setup) (π : Primitives) := Batch p π → Party p → Prop
variable (z : Seeds p.N π) (keys : ℕ → Party p → Key) (A : Owned p π)
/-- `Mine`, for any set of dealers that have dealt. -/
def MineOn (T : Tab₂ p π) : In p π → Prop
  | .kappa k sid i l | .half k sid i l | .tagKey k sid i l | .stream k sid i l => drawn keys sid i l = some k ∧ A sid i
  | x => Private z keys T x
def GuessedOn (T : Tab₂ p π) : Prop := ∃ x, MineOn z keys A T x ∧ T (.inl x) ≠ none
/-- A tag whose key is fixed in the table. -/
def Settled (T : Tab₂ p π) : In p π → Prop | .tag _ sid i l _ => ∃ a ∈ drawn keys sid i l, T (.inr (.tagKey a sid i l)) ≠ none | _ => False
structure Alike (T₁ : Tab (In.Out (p := p) (π := π))) (T : Tab₂ p π) : Prop where
  mine : ∀ x, MineOn z keys A T x → T₁ x = cell T x
  other : ∀ x, ¬ MineOn z keys A T x → T₁ x = T (.inl x) ∧ (cell T x = none ∨ Settled keys T x)
variable {z keys A}
theorem MineOn.mono {A' : Owned p π} {T T' : Tab₂ p π} (a : ∀ sid i, A sid i → A' sid i) (g : ∀ w v, T w = some v → T' w = some v)
    {x} (h : MineOn z keys A T x) : MineOn z keys A' T' x := by
  cases x with
  | pad => obtain ⟨n, a, b, c, d, u, v, e1, e2, e3⟩ := h; exact ⟨n, a, b, c, d, u, v, g _ _ e1, g _ _ e2, e3⟩
  | tag => obtain ⟨c, hc, e⟩ := h; exact ⟨c, hc, g _ _ e⟩
  | kappa | half | tagKey | stream => exact ⟨h.1, a _ _ h.2⟩
  | _ => exact h
theorem GuessedOn.mono {A' : Owned p π} {T T' : Tab₂ p π} (a : ∀ sid i, A sid i → A' sid i)
    (g : ∀ w v, T w = some v → T' w = some v) (h : GuessedOn z keys A T) : GuessedOn z keys A' T' := by
  obtain ⟨x, h1, h2⟩ := h
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h2
  exact ⟨x, h1.mono a g, by simp [g _ _ hv]⟩
theorem Settled.mono {T T' : Tab₂ p π} (g : ∀ w v, T w = some v → T' w = some v) {x} (h : Settled keys T x) : Settled keys T' x := by
  cases x <;> try exact h
  obtain ⟨c, hc, e⟩ := h
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 e
  exact ⟨c, hc, by simp [g _ _ hv]⟩
theorem cell_grows {T T' : Tab₂ p π} (g : ∀ w v, T w = some v → T' w = some v) {x v} (h : cell T x = some v) : cell T' x = some v := by
  cases x <;> exact g _ _ h
theorem Alike.extend {A' : Owned p π} {T₁ T} (h : Alike z keys A T₁ T) (a : ∀ sid i, A sid i → A' sid i) :
    GuessedOn z keys A' T ∨ Alike z keys A' T₁ T := by
  refine (Classical.em _).imp_right fun n => ⟨fun x hx => ?_, fun x hx => h.other x fun m => hx (m.mono a fun _ _ => id)⟩
  by_cases m : MineOn z keys A T x
  · exact h.mine x m
  · obtain ⟨e1, e2⟩ := h.other x m
    have e3 : T (.inl x) = none := by by_contra hh; exact n ⟨x, hx, hh⟩
    rw [e1, e3]
    rcases e2 with e2 | e2
    · exact e2.symm
    · cases x <;> first | exact e2.elim | exact (m hx).elim
abbrev Near₂ (z : Seeds p.N π) (keys : ℕ → Party p → Key) (A : Owned p π) (r : α × Tab (In.Out (p := p) (π := π)))
    (r' : α × Tab₂ p π) : Prop := GuessedOn z keys A r'.2 ∨ (r.1 = r'.1 ∧ Alike z keys A r.2 r'.2)
/-- Two tags at one address share one place. -/
theorem slot_same {x w : In p π} (e : w.slot = x.slot) (n : w ≠ x) : ∃ k k' sid i l y, x = .tag k sid i l y ∧ w = .tag k' sid i l y := by
  cases w <;> cases x <;> simp only [In.slot, reduceCtorEq, In.tag.injEq] at e <;> first | exact (n e).elim | skip
  obtain ⟨-, rfl, rfl, rfl, rfl⟩ := e
  exact ⟨_, _, _, _, _, _, rfl, rfl⟩
theorem cell_off {T T' : Tab₂ p π} {y v} (a : Adds T y v T') {w : In p π} (h : y ≠ .inr w.slot) : cell T' w = cell T w := by
  cases w <;> exact a.off _ (Ne.symm h)
theorem settled_stays {T T' : Tab₂ p π} (g : ∀ w v, T w = some v → T' w = some v) {w} (s : Settled keys T w)
    (m : ¬ MineOn z keys A T w) : ¬ MineOn z keys A T' w := by
  cases w <;> try exact s.elim
  obtain ⟨c, hc, e⟩ := s
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 e
  rintro ⟨c', hc', e'⟩
  cases hc.symm.trans hc'
  rw [g _ _ hv] at e'
  exact m ⟨c, hc, by rw [hv, e']⟩
/-- What a new entry does to the other inputs. -/
theorem alike_step {T₁ T₁' T T'} (h : Alike z keys A T₁ T) {x} {y : In p π ⊕ In p π} {v v₁}
    (a : Adds T y v T') (a₁ : Adds T₁ x v₁ T₁') (hy : y = .inl x ∨ y = .inr x.slot ∧ MineOn z keys A T x)
    (n : ¬ GuessedOn z keys A T') (hx : MineOn z keys A T' x → T₁' x = cell T' x)
    (hx' : ¬ MineOn z keys A T' x → T₁' x = T' (.inl x) ∧ (cell T' x = none ∨ Settled keys T' x)) : Alike z keys A T₁' T' := by
  have grow := fun w u => a.old (w := w) (u := u)
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩ <;> by_cases e : w = x
  · subst e; exact hx hw
  · have inl : T' (.inl w) = T (.inl w) := a.off _ (by rcases hy with rfl | ⟨rfl, -⟩ <;> simp [e])
    rw [a₁.off w e]
    by_cases es : y = .inr w.slot
    · rcases hy with rfl | ⟨rfl, m⟩
      · cases es
      · obtain ⟨k, k', sid, i, l, c, rfl, rfl⟩ := slot_same (Sum.inr.inj es).symm e
        obtain ⟨a₁, ha₁, e₁⟩ := m.mono (fun _ _ => id) grow
        obtain ⟨a₂, ha₂, e₂⟩ := hw
        cases ha₁.symm.trans ha₂
        exact (e (by rw [Option.some.inj (e₁.symm.trans e₂)])).elim
    rw [cell_off a es]
    by_cases mw : MineOn z keys A T w
    · exact h.mine w mw
    · obtain ⟨e1, e2⟩ := h.other w mw
      have e3 : T (.inl w) = none := by rw [← inl]; by_contra hh; exact n ⟨w, hw, hh⟩
      rw [e1, e3]
      rcases e2 with e2 | e2
      · exact e2.symm
      · exact (settled_stays grow e2 mw hw).elim
  · subst e; exact hx' hw
  · have mw : ¬ MineOn z keys A T w := fun k => hw (k.mono (fun _ _ => id) grow)
    obtain ⟨e1, e2⟩ := h.other w mw
    have inl : T' (.inl w) = T (.inl w) := a.off _ (by rcases hy with rfl | ⟨rfl, -⟩ <;> simp [e])
    refine ⟨(a₁.off w e).trans (e1.trans inl.symm), ?_⟩
    by_cases es : y = .inr w.slot
    · rcases hy with rfl | ⟨rfl, m⟩
      · cases es
      · obtain ⟨k, k', sid, i, l, c, rfl, rfl⟩ := slot_same (Sum.inr.inj es).symm e
        obtain ⟨c', hc', e'⟩ := m
        exact .inr ⟨c', hc', by simp [grow _ _ e']⟩
    · rw [cell_off a es]; exact e2.imp_right (·.mono grow)
theorem read_priv {T₁ T} (h : Alike z keys A T₁ T) {x} (m : MineOn z keys A T x) :
    Coupled (Near₂ z keys A) 1 0 (lawWith (ro In.law) (call x) T₁) (lawWith (ro law₂) (own x) T) := by
  obtain ⟨f, f1, f2, f3⟩ := own_eq x
  rw [f1, lawWith_map, lawWith_call, lawWith_call]
  have hm := h.mine x m
  rw [f2] at hm
  cases h0 : T (.inr x.slot) with
  | some v =>
    rw [ro_some _ h0, ro_some _ (by rw [hm, h0]; rfl), PMF.pure_map]
    exact .pure (.inr ⟨rfl, h⟩)
  | none =>
    have h1 : T₁ x = none := by rw [hm, h0]; rfl
    rw [ro_none _ h0, ro_none _ h1, PMF.map_comp, ← f3, PMF.map_comp]
    refine coupled_of_map' fun v => ?_
    have a := Adds.update h0 v
    have a₁ := Adds.update h1 (f v)
    refine (Classical.em _).imp_right fun n => ⟨rfl, alike_step h a a₁ (.inr ⟨rfl, m⟩) n (fun _ => ?_) fun hn => ?_⟩
    · exact a₁.here.trans ((f2 _).trans (congrArg (Option.map f) a.here)).symm
    · exact (hn (m.mono (fun _ _ => id) fun _ _ => a.old)).elim
theorem read_pub {T₁ T} (h : Alike z keys A T₁ T) (x) :
    Coupled (Near₂ z keys A) 1 0 (lawWith (ro In.law) (call x) T₁) (lawWith (ro law₂) (pub x) T) := by
  rw [pub, lawWith_call, lawWith_call]
  by_cases m : MineOn z keys A T x
  · refine .of_forall _ fun b hb _ => .inl ⟨x, m.mono (fun _ _ => id) fun w v e => ?_, by simp [(mem_ro _ hb).1]⟩
    exact table_grows (pub x) (by rwa [pub, lawWith_call]) e
  cases h0 : T (.inl x) with
  | some v => rw [ro_some _ h0, ro_some _ ((h.other x m).1.trans h0)]; exact .pure (.inr ⟨rfl, h⟩)
  | none =>
    have h1 := (h.other x m).1.trans h0
    rw [ro_none _ h0, ro_none _ h1]
    refine coupled_of_map' fun v => ?_
    have a := Adds.update h0 v
    have a₁ := Adds.update h1 v
    refine (Classical.em _).imp_right fun n => ⟨rfl, alike_step h a a₁ (.inl rfl) n (fun hm => ?_) fun _ => ⟨?_, ?_⟩⟩
    · exact (n ⟨x, hm, by simp [a.here]⟩).elim
    · exact a₁.here.trans a.here.symm
    · rw [cell_off a nofun]; exact (h.other x m).2.imp_right (·.mono fun _ _ => a.old)
/-- Sequencing, where a guess stays. -/
theorem near_bind {c : One p π α} {c' : Tabs p π α} {f : α → One p π β} {f' : α → Tabs p π β} {T₁ T}
    (h : Coupled (Near₂ z keys A) 1 0 (lawWith (ro In.law) c T₁) (lawWith (ro law₂) c' T))
    (hf : ∀ a U₁ U, (a, U) ∈ (lawWith (ro law₂) c' T).support → Alike z keys A U₁ U →
      Coupled (Near₂ z keys A) 1 0 (lawWith (ro In.law) (f a) U₁) (lawWith (ro law₂) (f' a) U)) :
    Coupled (Near₂ z keys A) 1 0 (lawWith (ro In.law) (c >>= f) T₁) (lawWith (ro law₂) (c' >>= f') T) := by
  rw [lawWith_seq, lawWith_seq]
  have := (coupled_support h).bind (Rel₂ := Near₂ z keys A) (k₂ := 1) (ε₂ := 0)
    (f := fun r => lawWith (ro In.law) (f r.1) r.2) (f' := fun r => lawWith (ro law₂) (f' r.1) r.2) fun r r' e => by
      rcases e with ⟨d | ⟨e1, e2⟩, s⟩
      · exact .of_forall _ fun b hb _ => .inl (d.mono (fun _ _ => id) fun _ _ => table_grows _ hb)
      · rw [e1]; exact hf _ _ _ s e2
  simpa using this

/-- An input that honest code may read. -/
def Legit (A : Owned p π) : In p π → Prop
  | .kappa _ sid i _ | .half _ sid i _ | .tagKey _ sid i _ | .tag _ sid i _ _ | .stream _ sid i _ => i ∉ p.C → A sid i
  | .pad _ sid _ _ _ i l => i ∉ p.C → l ∉ p.C → A sid i ∧ A sid l
  | _ => True
/-- The halves that game 1 reads before a pad. -/
def before (keys : ℕ → Party p → Key) (honest : Prop) (m : Mem p π) : In p π → One p π Unit
  | .pad k sid V G v i l => if honest ∨ (m.Shown sid i l ∧ m.Shown sid l i) then halvesFirst keys (.pad k sid V G v i l) else pure ()
  | .tag _ sid i l _ => (drawn keys sid i l).elim (pure ()) fun a =>
    if honest ∨ m.Shown sid i l then call (In.tagKey a sid i l) >>= fun _ => pure () else pure ()
  | _ => pure ()
theorem drawn_honest {sid : Batch p π} {i l k} (h : drawn keys sid i l = some k) : i ∉ p.C := fun hi => by simp [drawn, hi] at h
theorem look_near (honest : Prop) (m : Mem p π) (sh : ∀ sid i l, m.Shown sid i l → A sid i) {x} (hx : honest → Legit A x) {T₁ T}
    (h : Alike z keys A T₁ T) : Coupled (Near₂ z keys A) 1 0 (lawWith (ro In.law) (before keys honest m x >>= fun _ => call x) T₁)
      (lawWith (ro law₂) (look 1 z keys honest m x) T) := by
  have keyed {x : In p π} {c : Prop} [Decidable c] (o : own x = priv x) (hc : c → MineOn z keys A T x) : Coupled (Near₂ z keys A) 1 0
      (lawWith (ro In.law) (pure () >>= fun _ => call x) T₁) (lawWith (ro law₂) (if c then priv x else pub x) T) := by
    rw [pure_bind]; split
    exacts [o ▸ read_priv h (hc ‹_›), read_pub h x]
  have own' {k sid i l} (e : honest → i ∉ p.C → A sid i)
      (c : drawn keys sid i l = some k ∧ (honest ∨ (1 : Stage) = 0 ∨ m.Shown sid i l)) : drawn keys sid i l = some k ∧ A sid i :=
    ⟨c.1, c.2.elim (fun a => e a (drawn_honest c.1)) fun a => a.elim nofun (sh _ _ _)⟩
  cases x with
  | mask => exact keyed rfl fun c => c.2
  | kappa => exact keyed rfl (own' hx)
  | half => exact keyed rfl (own' hx)
  | tagKey => exact keyed rfl (own' hx)
  | stream k sid i l =>
    have e : look 1 z keys honest m (.stream k sid i l) = if drawn keys sid i l = some k ∧ (honest ∨ (1 : Stage) = 0 ∨
        m.Shown sid i l) then priv (.stream k sid i l) else pub (.stream k sid i l) := by
      simp only [look, show ¬ (1 : Stage) = 3 from nofun, if_false]
      split <;> simp
    rw [e]; exact keyed rfl (own' hx)
  | deal | coin => exact pure_bind (m := One p π) () _ ▸ read_pub h _
  | tag k sid i l y =>
    have plain : Coupled (Near₂ z keys A) 1 0 (lawWith (ro In.law) (pure () >>= fun _ => call (In.tag k sid i l y)) T₁)
        (lawWith (ro law₂) (pub (.tag k sid i l y)) T) := by rw [pure_bind]; exact read_pub h _
    cases ha : drawn keys sid i l with
    | none => simpa only [look, before, ha, Option.elim, ite_self] using plain
    | some a =>
      simp only [look, before, ha, show ¬ (1 : Stage) = 0 from nofun, false_or, Option.elim]
      split
      · next hc =>
        have ai : A sid i := hc.elim (fun e => hx e (drawn_honest ha)) (sh _ _ _)
        simp only [bind_assoc, pure_bind]
        refine near_bind (read_priv h (x := .tagKey a sid i l) ⟨ha, ai⟩) fun u U₁ U hu h1 => ?_
        have e1 : U (.inr (.tagKey a sid i l)) = some u := by
          rw [priv, lawWith_call] at hu; have := (mem_ro _ hu).1; dsimp only at this; simp [this]
        split
        · next e => exact read_priv h1 (x := .tag k sid i l y) ⟨a, ha, e ▸ e1⟩
        · exact read_pub h1 _
      · exact plain
  | pad k sid V G v i l =>
    have plain : Coupled (Near₂ z keys A) 1 0 (lawWith (ro In.law) (pure () >>= fun _ => call (In.pad k sid V G v i l)) T₁)
        (lawWith (ro law₂) (pub (.pad k sid V G v i l)) T) := by rw [pure_bind]; exact read_pub h _
    by_cases il : i = l
    · simpa only [look, before, halvesFirst, if_pos il, ite_self] using plain
    cases ha : drawn keys sid i l with
    | none => simpa only [look, before, halvesFirst, ha, ite_self] using plain
    | some a => cases hb : drawn keys sid l i with
      | none => simpa only [look, before, halvesFirst, ha, hb, ite_self] using plain
      | some b =>
        simp only [look, before, halvesFirst, ha, hb, if_neg il, show ¬ (1 : Stage) = 0 from nofun, false_or]
        split
        · next hc =>
          have both : A sid i ∧ A sid l := hc.elim (fun e => hx e (drawn_honest ha) (drawn_honest hb))
            fun e => ⟨sh _ _ _ e.1, sh _ _ _ e.2⟩
          simp only [bind_assoc, pure_bind]
          refine near_bind (read_priv h (x := .half a sid i l) ⟨ha, both.1⟩) fun u U₁ U hu h1 =>
            near_bind (read_priv h1 (x := .half b sid l i) ⟨hb, both.2⟩) fun w W₁ W hw h2 => ?_
          have e1 : U (.inr (.half a sid i l)) = some u := by
            rw [priv, lawWith_call] at hu; have := (mem_ro _ hu).1; dsimp only at this; simp [this]
          have e2 : W (.inr (.half b sid l i)) = some w := by
            rw [priv, lawWith_call] at hw; have := (mem_ro _ hw).1; dsimp only at this; simp [this]
          split
          · exact read_priv h2 ⟨il, a, ha, b, hb, u, w, table_grows _ hw e1, e2, ‹_›⟩
          · exact read_pub h2 _
        · exact plain
end Gyre.Keyed
