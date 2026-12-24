import MoulinUnaided.Proof.Whole.Channels.LateNetHash
import MoulinUnaided.Proof.Whole.Committees.LinesNetBase
open Common.Hop Shared.Gauss Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Lines
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open _root_.Common (ofCoins Two Tab lazyT avg)
open _root_.Common (Game Layer Nothing onBelow)
variable {G : Setup} {It Pad Share Long P σ₀ Q α β κ : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {B : Stack G It Pad Share Long σ₀ R} {A : P → Codes G It Pad Share Long} {nb : ℕ}
  {route : ℕ → Fin (n + 1)} {Λ : Many n R α}
  {S : ∀ x, Reach B (Λ.σ x)} {Good : ∀ x, Λ.σ x → Prop} {view : ∀ x, Λ.σ x → View G It}
  {Has : ∀ x, Λ.σ x → Party G → Digest G → Prop} {p q : P}

theorem new_run {σ : Type} {B : Stack G It Pad Share Long σ R} {C : Codes G It Pad Share Long} {b : Book G It} {v v' o N x m}
    (h : Noting C B b v v' o N x m) : ∀ y ∈ m.2.runs, y ∈ b.runs ∨ ∃ j name, x = .start j y.task name ∧ y.named = named B y.task name := by
  cases h with
  | started j t name => exact fun y hy => (List.mem_append.1 hy).imp_right fun h => ⟨j, name, by rw [List.mem_singleton.1 h]; exact ⟨rfl, rfl⟩⟩
  | next c r ns held y d e d' e' ρ n x =>
    rcases next_cases (A := C) (B := B) (c := c) (j := y.seat) n _ x with e | ⟨_, _, _, e⟩ <;> rw [e] <;> exact fun _ => .inl
  | opened | turned => rcases pad_cases (A := C) (B := B) (b := b) _ with e | ⟨_, _, _, _, _, e⟩ <;> rw [e] <;> exact fun _ => .inl
  | took _ _ _ _ _ _ _ _ _ e => subst e; exact fun _ => .inl
  | _ => exact fun _ => .inl
variable (route) in
structure Split (b : Fin (n + 1) → Book G It) : Prop where
  routed : ∀ x, ∀ y ∈ (b x).runs, ∀ ρ, y.task.kind = .make ρ → route ρ = x
  apart : ∀ x x', x ≠ x' → ∀ y ∈ (b x).runs, ∀ y' ∈ (b x').runs, y.named ≠ y'.named
theorem named_ne {b : Fin (n + 1) → Book G It} {x x' j t name} (hx : x' ≠ x) (ad : Admits B A route p b x (.start j t name))
    {σ : Type} {U : Reach B σ} (hs : (b x').Sound (A p) nb (on B U)) (h : Split route b) {y} (hy : y ∈ (b x').runs) :
    named B t name ≠ y.named := fun e => by
  obtain ⟨-, -, name', e', hn⟩ := hs.runs y hy
  have hr := h.routed x' y hy
  have held (no) (h : no ∈ number y.task) : Holds B A p (b x') name'.1 :=
    let ⟨z, hz, _, h⟩ := hn no h; ⟨z, hz, chain_on (A p) U ▸ h⟩
  rw [e'] at e
  generalize y.task = t' at *
  obtain ⟨ρ | ⟨P, k, m, K⟩ | ⟨P, k, m, ρ⟩⟩ := t <;> obtain ⟨ρ' | ⟨P', k', m', K'⟩ | ⟨P', k', m', ρ'⟩⟩ := t' <;>
    simp only [named, Named.mk.injEq, Nat.pair_eq_pair] at e <;> first | (exfalso; omega) | skip
  · exact hx ((hr ρ' rfl).symm.trans (e.2.2.1.1 ▸ ad))
  · exact ad x' hx (Option.some.inj e.2.2.2.2.1 ▸ held m' rfl)
  · exact ad x' hx (Option.some.inj e.2.2.2.2.1 ▸ held m' rfl)
theorem Split.step {b b' : Fin (n + 1) → Book G It} (h : Split route b) (hs : ∀ x, (b x).Sound (A p) nb (on B (S x))) {x c}
    (ad : Admits B A route p b x c) (rest : ∀ x' ≠ x, b' x' = b x')
    (new : ∀ y ∈ (b' x).runs, y ∈ (b x).runs ∨ ∃ j name, c = .start j y.task name ∧ y.named = named B y.task name) : Split route b' := by
  have one (x') (hx : x' ≠ x) : ∀ y ∈ (b' x).runs, ∀ y' ∈ (b' x').runs, y.named ≠ y'.named := fun y hy y' hy' => by
    rw [rest x' hx] at hy'
    rcases new y hy with hy | ⟨j, name, rfl, e⟩
    exacts [h.apart x x' hx.symm y hy y' hy', e ▸ named_ne hx ad (hs x') h hy']
  refine ⟨fun x' y hy ρ e => ?_, fun x₁ x₂ hx y hy y' hy' => ?_⟩
  · by_cases hx : x' = x
    · subst hx
      rcases new y hy with hy | ⟨j, name, rfl, -⟩
      exacts [h.routed _ y hy ρ e, by simpa only [Admits, e] using ad]
    · exact h.routed x' y (rest x' hx ▸ hy) ρ e
  · by_cases h1 : x₁ = x
    · subst h1; exact one x₂ hx.symm y hy y' hy'
    by_cases h2 : x₂ = x
    · subst h2; exact (one x₁ hx y' hy' y hy).symm
    · exact h.apart x₁ x₂ hx y (rest _ h1 ▸ hy) y' (rest _ h2 ▸ hy')

section
variable {I : Type} {Γ : Game I R α} {B : Stack G It Pad Share Long Γ.σ R} {C : Codes G It Pad Share Long}
  {Good : Γ.σ → Prop} {view : Γ.σ → View G It} {Has : Γ.σ → Party G → Digest G → Prop}
theorem kept_tab {z T} (T') (h : Kept C nb B Good view Has (z, T)) : Kept C nb B Good view Has (z, T') := ⟨h.fine, h.shaped, h.clean⟩
theorem left_tab (z T T') : left C nb B Good view Has (z, T) = left C nb B Good view Has (z, T') :=
  if_congr ⟨kept_tab T', kept_tab T⟩ rfl rfl
theorem not_lost {z} (h : Kept C nb B Good view Has z) (ha : C.Apart (z.1.1.hashed C B)) (hn : ¬ z.1.1.Nonced) : ¬ z.1.1.Lost C B := by
  obtain ⟨c1, c2⟩ := h.clean ha hn
  rintro (h | h | ⟨a, h1, a', h2, h3, h4⟩ | ⟨a, h1, a', h2, h3, h4⟩)
  exacts [hn (.inl h), hn (.inr h), h4 (c1 a h1 a' h2 h3), h4 (c2 a h1 a' h2 h3)]
theorem of_name {z} (h : Kept C nb B Good view Has z) {y} (hy : y ∈ z.1.1.names) :
    C.inputs y.2.2.rid (y.2.2.chain C B).2 ⊆ z.1.1.hashed C B ∧ ∃ u ∈ z.1.1.runs, y.2.2.rid.1 = u.named := by
  have h1 := (h.shaped.names y hy).1
  obtain ⟨c, h2, -⟩ := (h.shaped.held _ h1).run
  obtain ⟨u, hu, ns, e, -⟩ := h.fine.sound.rid c _ h2
  exact ⟨fun _ h => List.mem_flatMap.2 ⟨_, h1, List.mem_append_left _ h⟩, u, List.mem_of_getElem? hu, congrArg Prod.fst e⟩
end
variable (A nb route S Good view Has) in
structure Whole (u : (P × St G It Λ) × Tab Λ.V) : Prop where
  kept : ∀ x, Kept (Λ := Λ.at x) (A u.1.1) nb (on B (S x)) (Good x) (view x) (Has x) (u.1.2 x, u.2)
  split : Split route (u.1.2 · |>.1)
theorem hashed_on {σ : Type} (C : Codes G It Pad Share Long) (U : Reach B σ) (b : Book G It) : b.hashed C (on B U) = b.hashed C B := by
  simp only [Book.hashed, chain_on]
theorem Whole.clean {u} (h : Whole A nb route S Good view Has u) (hA : (A u.1.1).Ok)
    (ha : (A u.1.1).Apart ((List.finRange (n + 1)).flatMap fun x => (u.1.2 x).1.hashed (A u.1.1) B)) (hn : ∀ x, ¬ (u.1.2 x).1.Nonced) :
    ¬ (Cross B A u.1.1 (u.1.2 · |>.1) ∨ ∃ x, (u.1.2 x).1.Lost (A u.1.1) B) := by
  have sub (x) : (u.1.2 x).1.hashed (A u.1.1) (on B (S x)) ⊆ (List.finRange (n + 1)).flatMap fun x => (u.1.2 x).1.hashed (A u.1.1) B :=
    fun _ h => List.mem_flatMap.2 ⟨x, List.mem_finRange x, hashed_on (A u.1.1) (S x) _ ▸ h⟩
  rintro (⟨x, x', N, hx, ⟨y, hy, e⟩, y', hy', e'⟩ | ⟨x, hl⟩)
  · obtain ⟨h1, v, hv, e1⟩ := of_name (h.kept x) hy
    obtain ⟨h2, v', hv', e2⟩ := of_name (h.kept x') hy'
    rw [chain_on] at h1 h2
    have := digest_inj hA ha (List.Subset.trans h1 (sub x)) (List.Subset.trans h2 (sub x')) (e.trans e'.symm)
    exact h.split.apart x x' hx v hv v' hv' (e1.symm.trans ((congrArg (·.1.1) this).trans e2))
  · exact not_lost (h.kept x) (ha.mono (sub x)) (hn x) ((lost_on ..).2 hl)
variable (hG : G.Ok) (hA : ∀ p, (A p).Ok ∧ Splits (A p) B) (hB : ∀ x, (on B (S x)).Lawful (Λ.at x) (Good x) (view x) (Has x))
include hB in
theorem whole_start : Whole A nb route S Good view Has ((p, start Λ), fun _ => none) := by
  refine ⟨fun x => ?_, nofun, nofun⟩
  obtain ⟨h1, h2, h3⟩ := (hB x).init ((), Λ.init x, fun _ => none) (by
    rw [Pairwise.below, Bridge.lawM_ofLaw]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨(((), Λ.init x), fun _ => none), (PMF.mem_support_pure_iff _ _).2 rfl, rfl⟩)
  exact ⟨⟨h1, sound_empty, nofun, fun g L h => (h (h3 g L)).elim⟩,
    by rw [View.digs]; exact h2 ▸ shaped_empty, fun _ _ => ⟨nofun, nofun⟩⟩
include hB in
theorem law_cases (y : Call n B) (q s T) : (∀ r ∈ ((starting B A nb route Λ p).law y ((q, s), T)).support, r.2.1 = (q, s)) ∨
    ∃ x c off, Admits B A route q (s · |>.1) x c ∧ ((starting B A nb route Λ p).law y ((q, s), T)).map Prod.snd =
      ((DigestLayer.game (A q) nb (Λ.at x) (on B (S x))).law (.pass c off) (s x, T)).map fun r => ((q, Function.update s x r.2.1), r.2.2) := by
  cases y with
  | pass x c off =>
    rw [law_pass_lines hB]
    split_ifs with h
    · exact .inr ⟨x, c, off, h, by rw [law_pass (hB x), PMF.map_comp]; rfl⟩
    · exact .inl fun r hr => by cases (PMF.mem_support_pure_iff _ _).1 hr; rfl
  | book x => exact .inl fun r hr => by rw [law_book_lines hB] at hr; cases (PMF.mem_support_pure_iff _ _).1 hr; rfl
  | free y => exact .inl (law_free_lines hB y)
include hG hA hB
theorem Whole.step {u} (h : Whole A nb route S Good view Has u) (y) :
    ∀ r ∈ ((starting B A nb route Λ p).law y u).support, Whole A nb route S Good view Has r.2 := by
  obtain ⟨⟨q, s⟩, T⟩ := u
  intro r hr
  rcases law_cases (A := A) (nb := nb) (route := route) (p := p) hB y q s T with e | ⟨x, c, off, ad, e⟩
  · obtain ⟨a, z, T'⟩ := r
    cases e _ hr
    exact ⟨fun x => kept_tab (Γ := Λ.at x) T' (h.kept x), h.split⟩
  obtain ⟨r', hr', e'⟩ := (PMF.mem_support_map_iff _ _ _).1 (e ▸ (PMF.mem_support_map_iff Prod.snd _ _).2 ⟨r, hr, rfl⟩)
  rw [← e']
  refine ⟨fun x' => ?_, h.split.step (fun x => (h.kept x).fine.sound) ad (fun x' hx => by simp [hx]) ?_⟩
  · by_cases hx : x' = x
    · subst hx
      simpa only [Function.update_self] using (h.kept x').step hG (hA q).1 (splits_on _ _ (hA q).2) (hB x') _ _ r' hr'
    · simpa only [Function.update_of_ne hx] using kept_tab _ (h.kept x')
  · rw [law_pass (hB x)] at hr'
    obtain ⟨_, _, _, _, hn⟩ := noting_of_passing hr'
    simp only [Function.update_self]
    exact new_run hn
omit hG hA hB in
variable (A nb S Good view Has) in
def spare (u : (P × St G It Λ) × Tab Λ.V) : ℝ≥0∞ :=
  ∑ x, left (Λ := Λ.at x) (A u.1.1) nb (on B (S x)) (Good x) (view x) (Has x) (u.1.2 x, u.2)
theorem spare_falls (y u) : avg ((starting B A nb route Λ p).law y u) (fun r => spare A nb S Good view Has r.2) ≤
    spare A nb S Good view Has u := by
  obtain ⟨⟨q, s⟩, T⟩ := u
  rcases law_cases (A := A) (nb := nb) (route := route) (p := p) hB y q s T with e | ⟨x, c, off, -, e⟩
  · refine (avg_le_avg fun r hr => ?_).trans (avg_const _ _).le
    obtain ⟨a, z, T'⟩ := r
    cases e _ hr
    exact (sum_congr rfl fun x _ => left_tab ..).le
  rw [← Tool.Hyb.avg_map _ Prod.snd (spare A nb S Good view Has), e, Tool.Hyb.avg_map]
  refine (Tool.Hyb.avg_sum ..).trans_le (sum_le_sum fun x' _ => ?_)
  by_cases hx : x' = x
  · subst hx
    simpa only [Function.update_self] using left_falls hG (hA q).1 (splits_on _ _ (hA q).2) (hB x') _ (.pass c off) (s x', T)
  · refine (Tool.Hyb.avg_mono _ fun r => ?_).trans (avg_const _ _).le
    simp only [Function.update_of_ne hx]
    exact (left_tab ..).le
end MoulinUnaided.Whole.DigestLayer.Lines
