import Rime.BoundSessions.Proof.Sessions.ShareEval
open Common.Hop
noncomputable section
namespace Rime.BoundSessions.Share
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Masked (Wraps)
open Rime.BoundSessions.Share.Masked (Req)
variable {ρ : Row} {W : World ρ.n} (g : Table ρ W)
def Later (K K' : Kept ρ W) : Prop := Grown g K { K' with sent := K.sent }
variable {g}
theorem Grown.later {K K' : Kept ρ W} (h : Grown g K K') : Later g K K' := by
  obtain ⟨l, rfl, t⟩ := h; exact ⟨l, rfl, t⟩
theorem Later.trans {K K' K'' : Kept ρ W} (h : Later g K K') (h' : Later g K' K'') : Later g K K'' := by
  obtain ⟨l, e, t⟩ := h; obtain ⟨l', e', t'⟩ := h'
  cases K'; cases K''; simp only [Kept.mk.injEq] at e e'
  obtain ⟨rfl, rfl, -, rfl, rfl⟩ := e; obtain ⟨rfl, rfl, -, rfl, rfl⟩ := e'
  exact ⟨l' ++ l, by simp, fun e he => (List.mem_append.1 he).elim (t' e) (t e)⟩
theorem Later.fields {K K' : Kept ρ W} (h : Later g K K') : K'.cells = K.cells ∧ K'.opened = K.opened ∧ K'.signed = K.signed ∧
    (∀ e ∈ K.log, e ∈ K'.log) ∧ ∀ e ∈ K'.log, e ∈ K.log ∨ e.2 = g.value e.1 := by
  have := Grown.fields h
  obtain ⟨l, e, t⟩ := h
  have e' : K'.log = l ++ K.log := congrArg Kept.log e
  exact ⟨this.1, this.2.2.1, this.2.2.2, fun x hx => e' ▸ List.mem_append_right _ hx,
    fun x hx => (List.mem_append.1 (e' ▸ hx)).symm.imp_right (t x)⟩
variable (g) (G : Group (Gs ρ W)) (i : Fin ρ.n) (room : Room) (n : ℕ) (l : Link ρ W) (K : Kept ρ W)
inductive Move : Link ρ W → List (Note (Gs ρ W)) → Kept ρ W → Prop
  | idle : Move l [] K
  | offer u K' : Grown g K K' → Move { l with offer := u } [.offer] K'
  | void : room.commit → Move { l with offer := none } [.commit] K
  | commit u u' a K' : room.commit → a.n = n → a.cm = g (.tok n) → Grown g (K.note (.tok n) a.cm) K' →
      Move ⟨u', some ((u, a), none)⟩ [.offer, .commit] K'
  | drop K' : Grown g K K' → Move { l with other := none } [] K'
  | reveal u a b (c : Masked.Session ρ W) msg K₁ : l.other = some ((u, a), none) → i ∈ c.S.1 → c.commits i = a.cm → b.n = a.n → b.cm = a.cm →
      Grown g K K₁ → (Low.s (.session G.gid c.mu c.S (c.commits ·) c.sum (c.hds ·)), c.ssid) ∈ K₁.log → c.mu = take 64 (g.f (muIn g.f G.pk msg)) →
      (Low.f (muIn g.f G.pk msg), head (g.f (muIn g.f G.pk msg))) ∈ K₁.log →
      Move { l with other := some ((u, b), some c) } [.bind c.S c.ssid msg]
        { K₁ with cells := update K₁.cells ((G.gid, i), b.sd) (some (b.cm, b.sw - highs G.A b.x)), opened := (i, b, c) :: K₁.opened }
  | sign u a c (sd : Fin ρ.n → Seed) K₁ K' notes : l.other = some ((u, a), some c) → Grown g K K₁ →
      (∀ j, (padsAt g G c sd K.cells j).1 = c.commits j) → (∀ j ∈ c.S.1, K.cells ((G.gid, j), sd j) = none →
        (Low.s (.commit G.gid j (sd j)), g.value (.s (.commit G.gid j (sd j)))) ∈ K₁.log) →
      Later g { K₁ with signed := (i, a, c, fun j => (padsAt g G c sd K.cells j).2) :: K₁.signed } K' →
      (notes = [] ∨ ∃ z, notes = [.answer c.ssid (given (picksAt g.f G c (∑ j, (padsAt g G c sd K.cells j).2)) z)]) →
      Move { l with other := none } notes K'
variable {g G i room n l K}
theorem mem_bind {α β : Type} {p : KS ρ W (Low.Ans (ρ := ρ) (W := W)) α} {f : α → KS ρ W (Low.Ans (ρ := ρ) (W := W)) β} {r}
    (h : r ∈ (fixed g ((p >>= f) K)).support) : ∃ y ∈ (fixed g (p K)).support, r ∈ (fixed g (f y.1 y.2)).support := by
  have : (p >>= f) K = p K >>= fun y => f y.1 y.2 := rfl
  rw [this, fixed_bind, PMF.mem_support_bind_iff] at h; exact h
theorem mem_pure {α : Type} {a : α} {r} (h : r ∈ (fixed g ((pure a : KS ρ W (Low.Ans (ρ := ρ) (W := W)) α) K)).support) : r = (a, K) :=
  (PMF.mem_support_pure_iff _ _).1 h
theorem mem_up {α : Type} {p : L ρ W α} {r} (h : r ∈ (fixed g (up p K)).support) : r.2 = K ∧ r.1 ∈ (fixed g p).support := by
  rw [up, fixed_map, PMF.mem_support_map_iff] at h
  obtain ⟨a, ha, rfl⟩ := h; exact ⟨rfl, ha⟩
theorem mem_modify {f : Kept ρ W → Kept ρ W} {r}
    (h : r ∈ (fixed g ((modify f : KS ρ W (Low.Ans (ρ := ρ) (W := W)) PUnit) K)).support) : r.2 = f K :=
  congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).1 h)
variable {μ : Masking ρ W}
theorem mem_look {x r} (h : r ∈ (fixed g (look (masked μ) x K)).support) : r = (readAt g K.cells x, looked g x K) := by
  rw [fixed_look] at h; exact (PMF.mem_support_pure_iff _ _).1 h
theorem mem_offer {r} (h : r ∈ (fixed g (offer (masked μ) K)).support) : Grown g K r.2 := by
  replace h := mem_bind h; obtain ⟨y, hy, h⟩ := h
  rw [mem_look h, (mem_up hy).1]; exact grown_looked g (.handle y.1) K
theorem mem_blank {r} (h : r ∈ (fixed g (blank call n : L ρ W _)).support) : ∀ a ∈ r, a.n = n ∧ a.cm = g (.tok n) := by
  rw [blank, fixed_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨x, -, h⟩ := h
  cases x with
  | none => obtain rfl := (PMF.mem_support_pure_iff _ _).1 h; simp
  | some x =>
    simp only [Option.elim, fixed_bind, PMF.mem_support_bind_iff] at h
    obtain ⟨d, hd, w, -, h⟩ := h
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hd
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 h
    rintro a ⟨⟩; exact ⟨rfl, rfl⟩
theorem mem_shown {a : Tok ρ} {b} (h : b ∈ (fixed g ((masked μ).shown a)).support) : b.n = a.n ∧ b.cm = a.cm ∧ b.sw = a.sw := by
  simp only [masked, redrawn, fixed_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨_, -, _, -, h⟩ := h
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 h; exact ⟨rfl, rfl, rfl⟩
theorem later_each {α : Type} {n : ℕ} {f : Fin n → KS ρ W (Low.Ans (ρ := ρ) (W := W)) α}
    (h : ∀ j K, ∀ r ∈ (fixed g (f j K)).support, Later g K r.2) : ∀ K, ∀ r ∈ (fixed g (each n f K)).support, Later g K r.2 := by
  induction n with
  | zero => intro K r hr; rw [mem_pure hr]; exact (Grown.refl g K).later
  | succ n ih =>
    intro K r hr
    replace hr := mem_bind hr; obtain ⟨y, hy, hr⟩ := hr
    replace hr := mem_bind hr; obtain ⟨z, hz, hr⟩ := hr
    rw [mem_pure hr]; exact (h 0 K y hy).trans (ih (fun j => h j.succ) _ z hz)
theorem leaves_fixed {Z α : Type} {V : Z → Type} {t : (z : Z) → V z} {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) :
    ∀ a ∈ (fixed t p).support, P a := by
  induction p with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact h
  | draw p k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (h b) a hb
  | ask z k ih => exact ih _ (h _)
theorem later_share (hμ : μ.Keeps) {E k c a X u j ch r} (h : r ∈ (fixed g (share (masked μ) i E k c a X u j ch K)).support) :
    Later g K r.2 := by
  unfold share at h
  split_ifs at h
  · replace h := mem_bind h; obtain ⟨y, hy, h⟩ := h
    rw [map_eq_pure_bind] at h
    replace h := mem_bind h; obtain ⟨z, hz, h⟩ := h
    have e := leaves_fixed (hμ _ _ _ _ _ _) z hz
    rw [mem_pure h]
    refine (show Later g K y.2 by rw [mem_look hy]; exact (grown_looked g _ K).later).trans ?_
    show Grown g _ _
    rw [e]; exact .refl g _
  · rw [mem_pure h]; exact (Grown.refl g K).later
theorem step_move (hμ : μ.Keeps) (E k) (x : Req ρ W) :
    ∀ r ∈ (fixed g (step (masked μ) G i E k room n x l K)).support, Move g G i room n l K r.1.2.1 r.1.2.2 r.2 := by
  intro r h
  have hf : ∀ y, (masked μ).f y = call (Low.f y) := fun _ => rfl
  cases x with
  | offer =>
    simp only [step] at h; split_ifs at h
    · replace h := mem_bind h; obtain ⟨y, hy, h⟩ := h; rw [mem_pure h]; exact .offer _ _ (mem_offer hy)
    · rw [mem_pure h]; exact .idle
  | commit u salt =>
    simp only [step] at h; split_ifs at h with c
    · replace h := mem_bind h; obtain ⟨y, hy, h⟩ := h
      obtain ⟨e, hy⟩ := mem_up hy
      have b := mem_blank hy
      rcases y with ⟨_ | a, K₀⟩ <;> obtain rfl : K₀ = K := e
      · rw [mem_pure h]; exact .void c.2
      · replace h := mem_bind h; obtain ⟨z, hz, h⟩ := h
        replace h := mem_bind h; obtain ⟨w, hw, h⟩ := h
        rw [mem_pure h]
        exact .commit _ _ a _ c.2 (b a rfl).1 (b a rfl).2 (mem_modify hz ▸ mem_offer hw)
    · rw [mem_pure h]; exact .idle
  | reveal u S cms sealed hds ctx M =>
    rcases e : l.other with _ | ⟨a, _ | c⟩ <;> simp only [step, e] at h
    · rw [mem_pure h]; exact .idle
    · split_ifs at h with c₁ c₂
      · replace h := mem_bind h; obtain ⟨y, hy, h⟩ := h
        rw [fixed_onF g hf (p := digest call G.pk (format ctx M)) (noDraw_digest noDraw_call _ _)] at hy
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
        replace h := mem_bind h; obtain ⟨z, hz, h⟩ := h
        obtain rfl := mem_look hz
        have gr := (grown_heard g (digest call G.pk (format ctx M)) K).trans (grown_looked g
          (.session G.gid (Hop.eval g.f (digest call G.pk (format ctx M))) S (cms ·) sealed (hds ·)) _)
        split_ifs at h
        · replace h := mem_bind h; obtain ⟨b, hb, h⟩ := h
          obtain ⟨e', hb⟩ := mem_up hb
          replace h := mem_bind h; obtain ⟨w, hw, h⟩ := h
          rw [mem_pure h, mem_modify hw, e']
          obtain ⟨u', a⟩ := a; obtain rfl : u' = u := c₁.1
          exact .reveal u' a b.1 ⟨S, _, _, cms, sealed, hds⟩ (format ctx M) _ e c₁.2.1 c₂ (mem_shown hb).1 (mem_shown hb).2.1 gr
            (List.mem_cons_self ..) (eval_digest ..)
            ((grown_looked g _ _).mem (mem_heard g (by simp [digest, muIn]) K))
        · rw [mem_pure h]; exact .drop _ gr
      · rw [mem_pure h]; exact .drop _ (.refl g K)
      · rw [mem_pure h]; exact .idle
    · rw [mem_pure h]; exact .idle
  | sign u sd =>
    rcases e : l.other with _ | ⟨a, _ | c⟩ <;> simp only [step, e] at h
    · rw [mem_pure h]; exact .idle
    · rw [mem_pure h]; exact .idle
    · split_ifs at h with c₁
      · replace h := mem_bind h; obtain ⟨y, hy, h⟩ := h
        obtain ⟨K₁, gr, lg, ev⟩ := fixed_pads g μ G c sd K
        rw [ev] at hy
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
        obtain ⟨u', a⟩ := a
        split_ifs at h with c₂
        · replace h := mem_bind h; obtain ⟨z, hz, h⟩ := h
          replace h := mem_bind h; obtain ⟨w, hw, h⟩ := h
          rw [fixed_onF g hf (noDraw_picks noDraw_call ..), mem_modify hz] at hw
          replace hw := (PMF.mem_support_pure_iff _ _).1 hw
          have e₁ : w.1 = picksAt g.f G c (∑ j, (padsAt g G c sd K.cells j).2) := by rw [hw]; exact eval_picks ..
          have l₁ : Later g { K₁ with signed := (i, a, c, fun j => (padsAt g G c sd K.cells j).2) :: K₁.signed } w.2 := by
            rw [hw]; exact (grown_heard g _ _).later
          clear hw
          split_ifs at h
          · replace h := mem_bind h; obtain ⟨X, hX, h⟩ := h
            replace h := mem_bind h; obtain ⟨co, hc, h⟩ := h
            replace h := mem_bind h; obtain ⟨v, hv, h⟩ := h
            have l₂ : Later g w.2 X.2 := by rw [mem_look hX]; exact (grown_looked g _ w.2).later
            have l₃ : Later g co.2 v.2 := later_each (fun j K r hr => by
              revert hr
              cases w.1 j with
              | none => intro hr; rw [mem_pure hr]; exact (Grown.refl g K).later
              | some x => intro hr; rw [Option.elim_some] at hr; exact later_share hμ hr) _ v hv
            rw [mem_pure h]
            exact .sign u' a c sd K₁ _ _ e gr c₂ lg (l₁.trans (l₂.trans ((mem_up hc).1 ▸ l₃))) (.inr ⟨v.1, by rw [e₁]⟩)
          · rw [mem_pure h]; exact .sign u' a c sd K₁ _ _ e gr c₂ lg l₁ (.inl rfl)
        · rw [mem_pure h]; exact .drop _ gr
      · rw [mem_pure h]; exact .idle
end Rime.BoundSessions.Share
