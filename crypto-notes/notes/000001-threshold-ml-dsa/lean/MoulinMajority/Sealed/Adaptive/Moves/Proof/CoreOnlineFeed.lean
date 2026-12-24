import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreOnlineSay
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted lastOf Loaded Heard' Plain lockAt scriptOf
  phase_stage phase_nil phase_fixed phase_echo phase_end commons_length commons_cons suffix_cons_of online_honest echoIn Passes' Kin formed_quiet shape formed_eq face_echo back_said)
variable {G : Setup} {α β : Type} {W : Gear G}
variable {w : Both W} {m : ℕ} {i j g : Party G} {o : Origin G} {v₀ v v' th : Dig} {H : Path G} {a : Phase G} {ts : List ℕ} {msg : Bytes}
  {X : List (Party G → Vals)} {e : Party G → Vals} {y : Message G}

namespace Both
theorem Inv.feed (hG : G.Ok) (h : w.Inv m) (A : w.s.seen.Apart) (b : w.Began i v₀ o th H a ts msg) (bn : w.Begun v₀ i) {s} {S F₀ : Face G}
    (hd : (w.P o.t a ts msg X).2.log.head? = some s) (fx : X <:+ w.fedX (v₀, i)) (ld : Led w.s.seen v₀ v (w.C o.t a ts msg X)) (sp : w.Spoke v i s.2)
    (rec : (.inl (.next v (shape (formOf W) (w.P o.t a ts msg X).2 s.1 e).1), v') ∈ w.s.seen) (sy : (w.P o.t a ts msg (e :: X)).1.1 = .sent y) (ne : e = only o.t.signers e ∧ (X = [] → e = 0))
    (tests : let l := if s.1.spread then (shape (formOf W) (w.P o.t a ts msg X).2 s.1 e).2 false else (shape (formOf W) (w.P o.t a ts msg X).2 s.1 e).1.list
      (s.1.lists → l i = s.2.entry i) ∧ ∀ k ∈ s.1.echo.erase i, k ∉ G.corrupt → (o.ring k, k, i, v, W.said F₀ k (l k)) ∈ w.B.made)
    (hS : ∀ s ∈ (w.P o.t a ts msg (e :: X)).2.log.head?, s.1.echo = S.echo) : ∃ z F,
    (∀ c : Books W, c.said = w.B.said → c.phases = w.B.phases → acts w.g ((c.said.lookup (v', i)).elim (bodyOf <$> (monadLift (deed
      (.next ((c.phases.lookup (v₀, i)).getD 0) (shape (formOf W) (w.P o.t a ts msg X).2 s.1 e).1 (shape (formOf W) (w.P o.t a ts msg X).2 s.1 e).2) : Deeds G _) : Work W _)) pure) c w.σ = .pure ((y, c), w.d, z, w.u, w.used)) ∧
    (w.spoken' i o.ring v₀ v' S y z F).Inv m ∧ e :: X <:+ F := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 bn
  have T := h.static.seen
  obtain ⟨x₁, th₁, H₁, a₁, ts₁, m₁, root, p₁, rt, all, ⟨a', p₄, p₅⟩, p₆⟩ := h.phases.begun v₀ i n b.1.2.1 hn
  obtain ⟨rfl, rfl, rfl, -, -, -, same⟩ := b.alike A T p₁
  obtain ⟨rfl, rfl, rfl⟩ := same rfl
  have op := b.opens
  have fn := h.static.seen.fun
  obtain ⟨lo, ro, -⟩ := b.form
  have se : OnBytes.Core.Said (w.P x₁.t a₁ ts₁ m₁ (e :: X)) := ⟨y, sy⟩
  have sx := se.tail lo
  have ld' : Led w.s.seen v₀ v' (w.C x₁.t a₁ ts₁ m₁ (e :: X)) := by rw [C, commons_cons hd]; exact ld.next _ _ rec
  obtain ⟨-, -, -, scr, s', hs', -, ech, -, lists, stop⟩ := phase_stage lo sx
  cases hd.symm.trans hs'
  have sa {n k l f} (hk : k ∉ G.corrupt) (c : (n, k, l, v, f) ∈ w.B.made) : ∃ y', w.Spoke v k y' ∧ OnBytes.Core.back W.toWire f = y'.entry l :=
    (h.tags.said _ _ _ _ _ hk c).resolve_right fun ⟨_, _, a₃, _⟩ => a₃.ne_led A op ld
  have tk : w.Took x₁.t i v X e := ⟨ne.1, ne.2, fun nx k hk => by
    have ec := ech.resolve_right fun c => stop c e se
    have li := lists nx ec
    have el (b₀ : Phase G) : (if s.1.spread then (shape (formOf W) b₀ s.1 e).2 false else (shape (formOf W) b₀ s.1 e).1.list) = e := by
      simp only [shape, li]; cases s.1.spread <;> rfl
    simp only [el] at tests
    by_cases c : k = i
    · exact ⟨_, c ▸ sp, c ▸ tests.1 li⟩
    · obtain ⟨y', s', e'⟩ := sa (mem_sdiff.1 hk).2 (tests.2 k (mem_erase.2 ⟨c, ec ▸ (mem_sdiff.1 hk).1⟩) (mem_sdiff.1 hk).2)
      exact ⟨y', s', (back_said ..).symm.trans e'⟩⟩
  have fixed {e₀} (u : e₀ :: X <:+ w.fedX (v₀, i)) : e₀ = e := by
    obtain ⟨u₁, y₁, q₁, -, -, -, q₅⟩ := p₆ X fx
    cases Led.same fn q₁ ld
    obtain ⟨r₁, r₂, r₃⟩ := q₅ e₀ u
    obtain ⟨_, y₂, -, -, q₃, -⟩ := p₆ _ u
    by_cases c : X = []
    · rw [r₂ c, ne.2 c]
    rw [r₁, ne.1]
    refine phase_fixed lo hG c ⟨y₂, q₃⟩ se fun k hk => ?_
    obtain ⟨y₃, s₃, e₃⟩ := r₃ c k hk
    obtain ⟨y₄, s₄, e₄⟩ := tk.2.2 c k hk
    cases s₃.symm.trans s₄; exact e₃.trans e₄.symm
  have fed (u : e :: X <:+ w.fedX (v₀, i)) : w.Spoke v' i y ∧ (i ∈ S.echo → (i, rooted (firstOf root x₁.x.rid) (w.P x₁.t a₁ ts₁ m₁ (e :: X)).2.transcript, y.entry) ∈ w.z.2.tags) := by
    obtain ⟨u₁, y₁, q₁, q₂, q₃, q₄, -⟩ := p₆ _ u
    cases Led.same fn q₁ ld'
    cases sy.symm.trans q₃
    obtain ⟨-, -, -, -, s₁, hs₁, -⟩ := phase_stage lo se
    exact ⟨q₂, fun c => q₄ s₁ hs₁ (hS s₁ hs₁ ▸ c)⟩
  by_cases u : e :: X <:+ w.fedX (v₀, i)
  · refine ⟨w.z, w.fedX (v₀, i), fun c e₁ _ => ?_, h.say A b hn rt ld ld' sy tk hS (List.suffix_refl _) u (fun _ => .inl) (.inr (fed u).1)
      (.refl h.static.tidy n)
      ⟨fun _ => le_rfl, fun _ => .inl⟩ rfl ⟨a', p₄, p₅⟩ (fed u).2, u⟩
    rw [e₁, (fed u).1]; exact acts_pure ..
  have full : w.fedX (v₀, i) = X := (fx.eq_of_length_le (not_lt.1 fun c => by
    obtain ⟨e₀, u₀⟩ := suffix_cons_of fx (List.suffix_refl _) c
    exact u (fixed u₀ ▸ u₀))).symm
  have new : w.B.said.lookup (v', i) = none := by
    by_contra c
    obtain ⟨y₀, s₀⟩ := Option.ne_none_iff_exists'.1 c
    rcases h.tags.true v' i y₀ b.1.2.1 s₀ with ⟨_, _, a₀, -⟩ | ⟨v₁, x₀, th₀, H₀, a₀, ts₀, m₀, X₀, b₀, -, ld₀, -, fx₀⟩
    · exact a₀.ne_led A op ld'
    obtain ⟨rfl, -, -, -, e₅⟩ := Led.unique A b₀.opens op ld₀ ld'
    have len : X₀.length = X.length + 1 := by simpa only [commons_length, List.length_cons] using congrArg List.length e₅
    have := (fx₀ (by rintro rfl; cases len)).2.length_le
    rw [full] at this; omega
  rw [full] at p₅
  obtain ⟨z, c₁, mv, mo, pl, len, r₁, l₁, tg⟩ := on_next (u := w.u) (us := w.used) (e := e) hG h.static.tidy lo ro p₄ p₅ hd se ⟨tests.1, fun k mk hk => by
    obtain ⟨yk, sk, ek⟩ := sa hk (tests.2 k mk hk)
    rcases h.tags.true v k yk hk sk with ⟨_, _, a₀, -⟩ | ⟨v₁, x₀, th₀, H₀, a₀, ts₀, m₀, X₀, b₀, -, ld₀, s₀, fx₀⟩
    · exact (a₀.ne_led A op ld).elim
    obtain ⟨rfl, -, -, -, e₅⟩ := Led.unique A b₀.opens op ld₀ ld
    obtain ⟨rfl, rfl, rfl, et, e₆, e₇, -⟩ := b.alike A T b₀
    obtain ⟨nk, hk'⟩ := Option.isSome_iff_exists.1 (all k (mem_sdiff.2 ⟨et ▸ b₀.2.2.2.1, hk⟩)).1
    obtain ⟨x₂, th₂, H₂, a₂, ts₂, m₂, root₂, b₂, rt₂, -, -, q⟩ := h.phases.begun v₁ k nk hk hk'
    obtain ⟨rfl, rfl, rfl, -, -, -, same⟩ := b₀.alike A T b₂
    obtain ⟨rfl, rfl, rfl⟩ := same rfl
    rw [e₆] at q; rw [e₆, et] at rt₂
    cases rt.symm.trans rt₂
    obtain ⟨u₁, y₁, q₁, q₂, -, q₄, -⟩ := q X₀ (by by_cases c : X₀ = []; exacts [c ▸ List.nil_suffix, (fx₀ c).2])
    cases Led.same fn q₁ ld₀
    cases sk.symm.trans q₂
    have lk := b₀.form.1
    obtain ⟨-, -, -, scr', s₁, hs₁, -⟩ := phase_stage lk ⟨_, s₀⟩
    have len : X₀.length = X.length := by simpa only [commons_length] using congrArg List.length e₅
    have ec : s₁.1.echo = s.1.echo := by rw [phase_echo lk ⟨_, s₀⟩ s₁ hs₁, phase_echo lo sx s hd, len, et]
    have sc := script_batch b.batch b₀.batch et e₇ (.inr b.2.2.2.2.2.2.1) (.inr b₀.2.2.2.2.2.2.1)
    simp only [scriptOf, b.2.2.2.2.2.1, b₀.2.2.2.2.2.1, Option.some.injEq] at sc
    refine ⟨yk.entry, ?_, ek.symm.trans (back_said ..)⟩
    have := q₄ s₁ hs₁ (ec ▸ mem_of_mem_erase mk)
    rwa [scr', sc, show commons (formOf W) (ora w.g) _ _ _ _ X₀ = _ from e₅, ← scr] at this⟩
  obtain ⟨-, -, -, -, s₁, hs₁, -⟩ := phase_stage lo se
  refine ⟨z, e :: X, fun c c₁ c₂ => ?_, h.say A b hn rt ld ld' sy tk hS (full ▸ List.suffix_cons ..) (List.suffix_refl _)
    (fun X' u => (List.suffix_cons_iff.1 u).symm.imp_left (full ▸ ·)) (.inl new) mo pl len ⟨c₁, r₁, l₁⟩
    (fun c => by have := tg s₁ hs₁ (hS s₁ hs₁ ▸ c); rwa [sy] at this), List.suffix_refl _⟩
  rw [c₁, c₂, new, hn]
  refine (acts_then (fun y => pure (bodyOf y)) (acts_lift c mv)).trans ?_
  rw [sy]; exact acts_pure ..
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
