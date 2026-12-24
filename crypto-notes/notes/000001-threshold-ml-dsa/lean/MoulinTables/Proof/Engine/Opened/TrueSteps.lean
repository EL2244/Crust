import MoulinTables.Proof.Engine.Opened.TrueRel
import SeedEngine.Keyed.Proof.PartsBase

/-! # The calls below the code between the levels keep the relation -/
noncomputable section
namespace MoulinTables.Opened.Sides
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Common.Prog Flat
open Setup.Setting (Serves Gate Look Draw naming)
open MoulinTables.Run.Local (onto leaves_map leaves_seq leaves_via)
open Func (swap Uses Agree Kept Known)
open Sim (flat Within)
set_option linter.unusedSectionVars false
variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {P : Setup.Setting}
variable {B : Type} {RB : B → Type} (T : Serves G S.short P) (X : G.Profile) (I : Intake G) (M : G.Program → G.Matching)
  (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB) (F : P.Dg → S.short.Fn) (g : S.long.Streams) (τ : Y.Book) (γ : All Y P)
  (f : (c : Cell S P) → S.short.Ans c.label)

def lowR := under (hostR X M τ γ f) (clerk T X I M opens Z F g)
/-- The two sides agree on a call. -/
def Agrees (c : (B ⊕ P.Look) ⊕ Down S P) : Prop := ∀ l r, Rel T F g τ f l r →
  Coupled (fun a b => a.1 = b.1 ∧ Rel T F g τ f a.2 b.2) 1 0 (lowL T X I M opens Z (merge F f) g τ γ c l) (lowR T X I M opens Z F g τ γ f c r)
variable {T F g τ f Z} in
theorem Rel.setup {l : Left S Z} {r : Right S Z} (h : Rel T F g τ f l r) : l.1 = r.1.1 ∧ ∀ u, Rel (Z := Z) T F g τ f (u, l.2) ((u, r.1.2), r.2) := by
  rcases h with h | ⟨x, v, hid, k, h⟩
  · exact ⟨congrArg (·.1) h.eq, fun u => Or.inl { h with eq := by rw [h.eq] }⟩
  · exact ⟨congrArg (·.1) h.eq, fun u => Or.inr ⟨x, v, hid, k, { h with eq := by rw [h.eq] }⟩⟩
theorem agrees_setup (c) : Agrees T X I M opens Z F g τ γ f (.inl c) := fun l r h => by
  rw [lowL, lowR, under, under, lower, clerk, lawWith_map, lawWith_map, via_still (v := fun w => γ (.inr (.inl w))) fun _ => lawWith_call ..,
    via_still (v := fun w => γ (.inr (.inl w))) fun _ => lawWith_call .., h.setup.1]
  simp only [PMF.map_comp]
  exact coupled_both _ fun _ _ => ⟨rfl, h.setup.2 _⟩
/-- A call that the simulator answers. -/
theorem lowL_act (a : S.Act) (s : Z.σ × P.Func) (u) : lawWith (beside (under (hostL X M γ) (Specified.simulator X I {G.plus} (Classical.arbitrary _) M τ g))
    fun w => γ (.inr (.inl w))) (.ask (.inl a) fun b => .ret (b, s) : Prog _ (Two Streaming.Act.Ans (Draw.Ans P)) (a.Ans × _)) u =
    (lawWith (hostL X M γ) (Specified.simulator X I {G.plus} (Classical.arbitrary _) M τ g a u.1) u.2).map fun r => ((r.1.1, s), r.1.2, r.2) :=
  (PMF.bind_map ..).trans rfl
theorem agrees_hash (z) : Agrees T X I M opens Z F g τ γ f (.inr (.hash z)) := fun l r h => by
  rw [lowL, lowR, under, under, lower, clerk, lowL_act, Specified.simulator, lawWith_map, lawWith_map, onward_at, raw_at]
  simp only [PMF.pure_map]
  exact Coupled.pure ⟨rfl, h⟩
theorem pages_at (r : Reach Y.No) (κ) : fixed (rawAt τ γ) (Y.pages r κ) = .pure fun k p => τ (κ k, r.number k p) := by
  have : (Y.pages r κ).via (fun z => (pure (rawAt τ γ z) : Y.Code _)) = pure fun k p => τ (κ k, r.number k p) := by
    rw [Hashing.pages, Keyed.Proof.via_every]
    simp only [via_each, Hashing.ask, via_call, each_pure]
    exact Keyed.Proof.every_pure ..
  rw [← fixed_via (rawAt τ γ) (fun z => (pure (rawAt τ γ z) : Y.Code _)) _ fun _ => rfl, this]; rfl
theorem lengthen_at (l : S.short.Label) (a) : fixed (rawAt τ γ) (S.lengthen l a) = .pure (S.lengthened τ l a) := by
  rcases l with u | y <;> exact (fixed_map ..).trans ((congrArg _ (pages_at ..)).trans (PMF.pure_map ..))
theorem agrees_stream (i m a x) : Agrees T X I M opens Z F g τ γ f (.inr (.stream i m a x)) := fun l r h => by
  have e : (l.2.1.2.getD (Classical.arbitrary _)).at (Classical.arbitrary _) (.inr (a, x)) =
      (r.1.2.2.getD (Classical.arbitrary _)).at (Classical.arbitrary _) (.inr (a, x)) := by
    rcases h with h | ⟨y, v, hid, k, h⟩
    · rw [h.eq, h.named]
    · rw [h.eq, h.named]; exact at_other T F f y v hid _ _ nofun
  rw [lowL, lowR, under, under, lower, clerk, lowL_act, Specified.simulator, lawWith_map, Specified.given, e]
  show Coupled _ 1 0 (((PMF.pure _).map _).map _) _
  by_cases c : a ∈ hiddenKeys {G.plus}
  · rw [if_pos c, if_pos (show S.short.keyOf (.inr (a, x)) ∈ _ from c)]
    show Coupled _ 1 0 _ (((PMF.pure _).map _).map _)
    simp only [PMF.pure_map]
    exact Coupled.pure ⟨rfl, h⟩
  · rw [if_neg c, if_neg (show S.short.keyOf (.inr (a, x)) ∉ _ from c), via_still fun z => raw_at X M τ γ f z r.2, lengthen_at]
    simp only [PMF.pure_map]
    exact Coupled.pure ⟨rfl, h⟩
/-- A call for time on a stream that is read with no change of state. -/
theorem clocked_at (o : Option (Stage G)) (i u) (v : S.long.Raw u) : ∃ a : Option S.Shown, ∀ (Q σ : Type) (R : Q → Type)
    (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R (S.long.Raw u)) (s : σ), lawWith h p s = .pure (v, s) → lawWith h (clocked S o i u p) s = .pure (a, s) := by
  obtain _ | t := o
  · exact ⟨none, fun _ _ _ _ _ _ _ => rfl⟩
  · by_cases c : t.Due i u
    · exact ⟨some (S.shown t.prog u v), fun _ _ _ _ _ _ e => by rw [clocked, if_pos c, lawWith_map, e, PMF.pure_map]⟩
    · exact ⟨none, fun _ _ _ _ _ _ _ => by rw [clocked, if_neg c]; rfl⟩
theorem timed_at (x v hid) (u : G.Use) (w : G.Func) : lawWith (hostR X M τ γ f) (timed g (naming T F x v hid) u) (w, some (x, seeds T v.1 hid)) =
    .pure (given {G.plus} (Classical.arbitrary _) τ g (naming T (merge F f) x v hid) (.inl u), w, some (x, seeds T v.1 hid)) := by
  by_cases e : ∃ rid U, u = .seed rid U
  · obtain ⟨rid, U, rfl⟩ := e
    rw [timed]
    split_ifs with c
    · subst c; exact congrArg (fun y => PMF.pure (y, _)) (if_pos ((seed_hidden _).2 rfl)).symm
    · have a : hostR X M τ γ f (.inl .keys) (w, some (x, seeds T v.1 hid)) = .pure ((x, seeds T v.1 hid), w, some (x, seeds T v.1 hid)) := by
        simp only [hostR, beside, under, office, lawWith_map, core, lawWith_call, trueCode, fixed_pure, PMF.pure_map]; rfl
      have b (c : Cell S P) (κ) : hostR X M τ γ f (.inl (.seed c)) (w, κ) = .pure (f c, w, κ) := by
        simp only [hostR, beside, under, office, lawWith_map, core, lawWith_call, trueCode, fixed_pure, PMF.pure_map]
      rw [ask, lawWith_call_seq, a, PMF.pure_bind, ask, lawWith_call_seq, b, PMF.pure_bind, via_still fun z => raw_at X M τ γ f z _, lengthen_at, PMF.pure_map]
      exact congrArg (fun y => PMF.pure (y, _)) (if_neg (mt (seed_hidden U).1 c)).symm
  · have a : (timed g (naming T F x v hid) u : Code S P _) =
        pure (given {G.plus} (Classical.arbitrary _) (Classical.arbitrary _) g (naming T F x v hid) (.inl u)) := by
      cases u <;> first | rfl | exact absurd ⟨_, _, rfl⟩ e
    rw [a, given_other T F g τ f (Classical.arbitrary _) x v hid u fun rid U d => e ⟨rid, U, d⟩]; rfl
theorem agrees_clock (i n u runs) : Agrees T X I M opens Z F g τ γ f (.inr (.clock i n u runs)) := fun l r h => by
  have e₁ : simStage l.2.1.1.2 i n = simStage r.1.2.1.2 i n := by
    rcases h with h | ⟨y, v, hid, k, h⟩ <;> rw [h.eq] <;> rfl
  have e₂ : lawWith (hostR X M τ γ f) (r.1.2.2.elim (pure (Classical.arbitrary _)) (timed g · u)) r.2 =
      .pure (l.2.1.2.elim (Classical.arbitrary _) fun k => given {G.plus} (Classical.arbitrary _) τ g k (.inl u), r.2) := by
    rcases h with h | ⟨y, v, hid, k, h⟩
    · rw [h.eq, h.named]; rfl
    · obtain ⟨s, w, κ⟩ := r
      obtain rfl : κ = _ := h.keys
      rw [h.eq, h.named]; exact timed_at T X M F g τ γ f y v hid u w
  obtain ⟨a, ha⟩ := clocked_at (simStage r.1.2.1.2 i n) i u (l.2.1.2.elim (Classical.arbitrary _) fun k => given {G.plus} (Classical.arbitrary _) τ g k (.inl u))
  rw [lowL, lowR, under, under, lower, clerk, lowL_act, Specified.simulator, lawWith_map, lawWith_map, e₁, ha _ _ _ _ _ _ e₂, ha _ _ _ _ _ _ rfl]
  simp only [PMF.pure_map]
  exact Coupled.pure ⟨rfl, h⟩
theorem agrees_idle (c : G.Call) (runs) (hc : (∃ k, c = .fix k) ∨ ∃ i, c = .draw i) : Agrees T X I M opens Z F g τ γ f (.inr (.run c runs)) := fun l r h => by
  rcases hc with ⟨k, rfl⟩ | ⟨i, rfl⟩ <;>
  · rw [lowL, lowR, under, under, lower, clerk, lowL_act, Specified.simulator]
    show Coupled _ 1 0 (((PMF.pure _).map _).map _) ((PMF.pure _).map _)
    simp only [PMF.pure_map]
    exact Coupled.pure ⟨by first | rfl | trivial, h⟩
theorem agrees_plain (c : G.Call) (runs) (hc : special c = false) : Agrees T X I M opens Z F g τ γ f (.inr (.run c runs)) := fun l r h => by
  have e₁ (s) : Specified.simulator X I {G.plus} (Classical.arbitrary _) M τ g (.run c) s = (fun o => (o.1, o.2, s.2)) <$> inward X I M τ c s.1 := by
    cases c <;> first | rfl | cases hc
  have e₂ (s) : clerk T X I M opens Z F g (.inr (.run c runs)) s = (fun o => (o.1, s.1, o.2, s.2.2)) <$> inner X I M c s.2.1 := by
    cases c <;> first | rfl | cases hc
  rw [lowL, lowR, under, under, lower, e₂, lowL_act, e₁, lawWith_map, lawWith_map]
  simp only [PMF.map_comp]
  obtain ⟨⟨u, ⟨d, s⟩, n⟩, w, κ⟩ := r
  rcases h with h | ⟨x, v, hid, k, h⟩
  · obtain rfl := h.eq
    have := inner_near X I M τ γ f (k := s.known) (k₀ := s.known) (W := fun _ => False) (fun _ _ _ => nofun) c hc d s ⟨rfl, h.runs⟩
      (n := w.known) (l := w) (r := (w, κ)) ⟨rfl, .self w, rfl, .refl w, rfl⟩
    refine Coupled.map (this.mono ?_ le_rfl le_rfl)
    rintro ⟨_, _⟩ ⟨⟨b, d', s'⟩, w', κ'⟩ ⟨rfl, ⟨rfl, -, -, kept, salt⟩, cnt, kn, wi⟩
    refine ⟨rfl, .inl ⟨?_, h.named, kn.trans h.sim, kept.2.1.trans h.func, fun i => (congrFun cnt i).trans (h.count i),
      fun i => (congrFun salt i).trans (h.salt i), wi, fun p rid e => h.uses p rid (kept.2.2 p rid e)⟩⟩
    simp only [comp, ← kn, ← show w'.known = w.known from kept.2.1]; rfl
  · obtain rfl := h.eq
    have := inner_near X I M τ γ f (k := some (table g τ (naming T (merge F f) x v hid))) (k₀ := some k)
      (W := fun y => flat (table g τ (naming T (merge F f) x v hid) y.1) y.2 = flat (k y.1) y.2)
      (fun s e y w => by simpa only [Sim.table, onto, e, Option.getD] using w) c hc d s ⟨h.sim, h.runs⟩
      (l := swap _ w) (r := (w, κ)) ⟨rfl, h.agree, rfl, .refl w, rfl⟩
    refine Coupled.map (this.mono ?_ le_rfl le_rfl)
    rintro ⟨_, _⟩ ⟨⟨b, d', s'⟩, w', κ'⟩ ⟨rfl, ⟨rfl, ag, ke, -, salt⟩, cnt, kn, wi⟩
    exact ⟨rfl, .inr ⟨x, v, hid, k, rfl, h.named, ke.trans h.keys, kn, h.alike, wi, ag,
      fun i e => (congrFun salt i).trans (h.salt i ((congrFun cnt i).symm.trans e))⟩⟩
theorem agrees_draw (i z) : Agrees T X I M opens Z F g τ γ f (.inr (.draw i z)) := fun l r h => by
  rw [lowL, lowR, under, under, lower, clerk, lowL_act, Specified.simulator, inward_eq, Quiet.inner_eq]
  obtain ⟨⟨u, ⟨d, s⟩, n⟩, w, κ⟩ := r
  simp only [intake, desk, serve_map, serve_call, front, via_map, via_call, outward, Quiet.onward, ask, lawWith_map, lawWith_call, hostR_func,
    hostL, beside, PMF.map_comp, funcAt, MoulinCores.Run.Enters.both, user]
  rcases h with h | ⟨x, v, hid, k, h⟩
  · obtain rfl := h.eq
    have c : ¬ (i ∉ G.corrupt ∧ w.known.isSome) := fun c => by simpa [show w.known = none from h.func] using c.2
    simp only [if_neg c, fixed_pure, PMF.pure_map]
    exact Coupled.pure ⟨rfl, .inl h⟩
  · obtain rfl := h.eq
    by_cases c : i ∉ G.corrupt ∧ w.known.isSome
    · rw [if_pos c, if_pos ⟨c.1, h.agree.1.trans c.2⟩]
      simp only [fixed_map, PMF.map_comp]
      refine coupled_both _ fun a _ => ⟨rfl, .inr ⟨x, v, hid, k, rfl, h.named, h.keys, h.sim, h.alike, h.runs, h.agree, fun j e => ?_⟩⟩
      by_cases c : j = i
      · subst c; simp at e
      · simpa [update_of_ne c] using h.salt j (by simpa [update_of_ne c] using e)
    · rw [if_neg c, if_neg fun e => c ⟨e.1, h.agree.1.symm.trans e.2⟩]
      simp only [fixed_pure, PMF.pure_map]
      exact Coupled.pure ⟨rfl, .inr ⟨x, v, hid, k, h⟩⟩
theorem agrees_fix (y) : Agrees T X I M opens Z F g τ γ f (.inr (.fix y)) := fun l r h => by
  have left (l : Left S Z) : lowL T X I M opens Z (merge F f) g τ γ (.inr (.fix y)) l =
      let k := naming T (merge F f) y ((l.1.2.named y).getD (Classical.arbitrary _)) (γ (.inr (.inl (.inl y))))
      .pure ((), l.1, ((l.2.1.1.1, onto (some (l.2.1.1.2.known.getD (table g τ k))) l.2.1.1.2), some (l.2.1.2.getD k)),
        swap (some (l.2.2.known.getD fun p => (table g τ k p).src)) l.2.2) := by
    rw [lowL, under, lower]
    show PMF.map _ ((PMF.pure _).bind _) = _
    rw [PMF.pure_bind, lowL_act, Specified.simulator, inward_eq]
    simp only [intake, desk, serve_map, serve_call, front, Setting.simulator, acts, via_map, via_call, outward, lawWith_map, lawWith_call, hostL, beside,
      funcAt, MoulinCores.Run.Enters.both, adversary, fixed_pure, PMF.pure_map]
    rfl
  rw [left, lowR, under, clerk]
  obtain ⟨⟨u, ⟨d, s⟩, n⟩, w, κ⟩ := r
  rcases h with h | ⟨x, v, hid, k, h⟩
  · obtain rfl := h.eq
    obtain rfl : n = none := h.named
    have a : s.known = none := h.sim
    have b : w.known = none := h.func
    rw [if_neg (by simp), lawWith_call_seq]
    simp only [hostR, beside, PMF.pure_bind, lawWith_map, ask, lawWith_call, under, office, core, trueCode, fixed_pure, PMF.pure_map, a, b, Option.getD]
    refine Coupled.pure ⟨trivial, .inr ⟨y, _, _, _, rfl, rfl, rfl, rfl, fun p => alike_first T F g τ f _ _ _ _ p, fun i m e c => (h.runs i m e c).elim,
      ⟨rfl, fun p rid e => (h.uses p rid e).elim⟩, fun i _ => h.salt i⟩⟩
  · obtain rfl := h.eq
    obtain rfl : n = _ := h.named
    rw [if_pos (by rfl)]
    show Coupled _ 1 0 (PMF.pure _) ((PMF.pure _).map _)
    rw [PMF.pure_map]
    exact Coupled.pure ⟨rfl, .inr ⟨x, v, hid, k, h⟩⟩

end MoulinTables.Opened.Sides
