import Refine.SeedEngine.Proof.Full.Rules.Later
import Refine.SeedEngine.Proof.Full.Rules.Turning
import Refine.SeedEngine.Proof.Full.Firm
/-! # Programs that calls build keep the rules -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (head need_refused)
variable {c d : Program} {n : ℕ}

section
variable [M : Mode]
theorem Ruled.of (x : Ruled c) (h1 : d.refused = false → c.refused = false) (h2 : d.refused = false → Core c → Rest c → Keeps' c d) :
    Ruled d := fun ok =>
  let ⟨g, r, u⟩ := x (h1 ok); let k := h2 ok g r; ⟨k.1, k.2.1, k.2.2 u⟩
theorem Ruled.named (h : Firm c n) (i π : Usize) (x : Ruled c) : Ruled (named i π c) := fun ok => by
  have y : Ruled (Build.need c (c.plan.run ∧ π.val < 2 ^ 16)) := fun k =>
    let ⟨g, r, u⟩ := x ((need_refused ..).1 k).1; ⟨g.need _, r.need _, u.need _⟩
  obtain ⟨g, r, u⟩ := y.settle (h.need _) ok
  have run : c.plan.run = true := ((need_refused ..).1 ((need_refused ..).1 ok).1).2.1
  have k := (keeps_marks (h.need _).settle g r (d := Full.named i π c) rfl g.slot (alike_all _) (wires_all _)
    (fun z hz => .inl ⟨z, hz, _, _, rfl⟩) (fun z => by cases run.symm.trans z)).1
  exact ⟨k.1, k.2.1, k.2.2 u⟩
theorem Firm.back (h : Firm c n) (hn : n < 2 ^ 31) (x : Call) (hx : Fine c x) (h1 : x ≠ .grow) (h3 : ∀ r, x ≠ .check r) :
    (x.next c).refused = false → c.refused = false := by
  by_cases o : ∃ w, x = .first (.output w)
  · obtain ⟨w, rfl⟩ := o; exact id
  by_cases o' : ∃ U lean, x = .first (.guard U lean)
  · obtain ⟨U, lean, rfl⟩ := o'; exact fun y => ((need_refused ..).1 y).1
  · exact (h.adds hn x hx h1 (fun w e => o ⟨w, e⟩) h3 fun U lean e => o' ⟨U, lean, e⟩).refused
theorem keeps_call (h : Firm c n) (g : Core c) (r : Rest c) (x : Call) (hx : Fine c x) (hc : n + x.cost c < 2 ^ 31) (h1 : x ≠ .grow)
    (h2 : ∀ i π, x ≠ .named i π) (h3 : ∀ r, x ≠ .check r) (ok : (x.next c).refused = false) : Keeps' c (x.next c) := by
  cases x
  case check r => exact absurd rfl (h3 r)
  case grow => exact absurd rfl h1
  case named i π => exact absurd rfl (h2 i π)
  case first x => exact keeps_first h g r x hx hc ok
  all_goals simp only [Call.cost, Build.Call.cost, Call.next, Fine] at hx hc ok ⊢
  case follow => exact keeps_lists h g r rfl g.slot List.prefix_rfl List.prefix_rfl (fun _ _ => .inl) fun _ _ => .inl
  case pack on => exact keeps_lists h g r rfl g.slot List.prefix_rfl List.prefix_rfl (fun _ _ => .inl) fun _ _ => .inl
  case picks k t => exact keeps_shown h g r served_residue.wire ..
  case pick l y => exact keeps_pick h g r (fun w m => (hx.1 w m).1) hx.2.1 hx.2.2 (by omega) ok
  case keepIn f U t also =>
    have := costs f.products.val.length (head c f).count.val
    obtain rfl := Mode.eq_plain hx.1
    exact keeps_keepIn h g r U t (hx.2.sendable h (hx.2.none rfl) (fun _ => h.packs _) t) also (by unfold cap; omega) (by omega) (by omega)
      (.inr (hx.2.head h).served.plain) ok
  case openParts l U t =>
    exact keeps_openParts h g r hx.1 (fun w m => (hx.2.1 w m).1) U t (by omega)
      ⟨h.form (hx.2.1 _ (mem_get (List.length_pos_iff.2 hx.1))), hx.2.2⟩ ok
  case tieParts l =>
    have y := ((need_refused ..).1 ok).2
    exact keeps_tie h g r l _ (by omega) y.1 fun w hw => ⟨(hx w hw).1, y.2 w hw⟩
  case keepDot x U t => exact (keeps_keepDot h g r hx.1.sides U t (by omega) hx.2 ok).1
  case openDot x a U t => exact keeps_openDot h g r hx.1.sides (fun w m => (hx.2.1 w m).1) U t (by omega) hx.2.2 ok
  case tag u => exact keeps_tag h g r u
  case early L ψ μ t => exact keeps_early h g r hx.1.1 hx.2.1.sides hx.2.2.1 (by omega) ok
  case late e t =>
    rw [late_at] at ok ⊢
    exact keeps_lateAt h g r hx.2 ((word_le _).trans (max_le_max le_rfl (h.early_round hx.2))) hc (h.unpacked hx.1 _) ok
end
theorem Ruled.call (b : Built c n) (x : Call) (hx : x.Ok c) (hc : n + x.cost c < 2 ^ 31) (t : Turning c) (y : Ruled c) :
    Ruled (x.next c) := by
  have h := b.firm.1
  by_cases h1 : x = .grow
  · subst h1; exact y.grow h t b.ordered
  by_cases h2 : ∃ i π, x = .named i π
  · obtain ⟨i, π, rfl⟩ := h2; exact y.named h i π
  by_cases h3 : ∃ r, x = .check r
  · obtain ⟨r, rfl⟩ := h3; exact y.check h r hc
  exact y.of (h.back b.firm.2 x (h.fine hx) h1 (not_exists.1 h3)) fun ok g r =>
    keeps_call h g r x (h.fine hx) hc h1 (fun i π e => h2 ⟨i, π, e⟩) (not_exists.1 h3) ok
/-- An empty program. -/
theorem ruled_empty {t : keys.Terms} (ht : Valid t) (p : Parties) (e : d = { Build.new t p with
    plan.run := d.plan.run, growth.fixed := d.growth.fixed, follows := d.follows, packs := d.packs, refused := d.refused })
    (hp : d.plan.run = true → p.outsiders = 0#u32 ∧ p.wide = p.preparers ∧ p.narrow = p.preparers)
    (hf : d.refused = false → (Build.new t p).refused = false ∧ (t.slots.val = 1 ∨ p.folds = false)) : Ruled d := fun ok => by
  obtain ⟨k, k8⟩ := hf ok
  simp only [Build.new, Bool.not_eq_false', decide_eq_true_eq] at k
  obtain ⟨k1, k2, k3, k4, k5, k6, -, k7⟩ := k
  have z : 0 < t.slots.val := ht.2.2.2.2.1
  replace k7 : t.slots.val = 1 ∨ p.folds = false ∧ Build.card p.preparers = t.n.val ∨ Mode.firm = true :=
    k7.elim .inl fun x => k8.imp_right fun y => .inl ⟨y, x⟩
  rw [e] at hp ⊢
  refine ⟨⟨⟨k1, k2, k3, k4, k5, k6, k7⟩, z, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, hp, ?_⟩ <;> simp [Build.new, tallies]
theorem Built.both (h : Built c n) : Ruled c ∧ Turning c := by
  induction h with
  | new t p m a f b => exact ⟨ruled_empty a p rfl nofun (⟨·, f⟩), fun _ => turning_new t p⟩
  | run t U fixed folds m a b =>
    exact ⟨ruled_empty a ⟨U, 0#u32, U, U, folds⟩ rfl (fun _ => ⟨rfl, rfl, rfl⟩) (need_refused ..).1, fun _ => { turning_new t ⟨U, 0#u32, U, U, folds⟩ with }⟩
  | call x b a e f ih => exact ⟨ih.1.call b x a (by omega) ih.2, ih.2.call b x a (by omega) ih.1⟩
  | within x b a e _ _ _ ih => exact ⟨ih.1.call b x a e ih.2, ih.2.call b x a e ih.1⟩
theorem Built.ruled (h : Built c n) : Ruled c := h.both.1
theorem Built.inv (h : Built c n) : Inv c n := ⟨h.firm.1, fun ok => ⟨(h.ruled ok).1, (h.ruled ok).2.1⟩⟩

end Refine.SeedEngine.Batch.Full
