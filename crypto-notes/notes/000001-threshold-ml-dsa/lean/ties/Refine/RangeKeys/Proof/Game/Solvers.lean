import Refine.RangeKeys.Statement.Solvers
import Refine.RangeKeys.Proof.Game.Quantum
import Refine.RangeKeys.Proof.Game.Top
import RangeKeys.Proof.FewRankQuantum
import RangeKeys.Proof.FullQuantum
/-! # The solvers run after the reduction -/
noncomputable section
namespace Refine.RangeKeys.Code
open Common Common.Hop Bridge Classical
open _root_.RangeKeys (Party Forgery Full.Move)
open Refine.Nilas.Code (up calls_up)
variable {Y : Setting}

theorem relay_steps (E : Fin Y.G.D ↪ Party Y.G) {o : Full.Move Y.G (eight Y.sam) ⊕ Empty → Bool} {w : ℕ}
    (h : ∀ x s, x.isPoint = false → Law.Calls o (up (keeping x s)) w) : (layer E).Steps Move.isPoint o (fun _ => True) w :=
  ⟨fun _ => trivial, fun x s hx _ => Law.spends_of_calls (h x s (by simpa using hx)) le_rfl fun _ _ _ => trivial, fun _ _ _ => trivial⟩
theorem times_le (n : ℕ) (b : Bool) : n * b.toNat ≤ n := by cases b <;> simp
theorem relays (E : Fin Y.G.D ↪ Party Y.G) : _root_.RangeKeys.Compose.Relays (layer E) Move.isPoint Full.Move.isHash (fun _ => ())
    passOn [] (fun _ => True) (Y.f + 3) (Y.n + 5) where
  reads := by
    refine ⟨fun s x hx => ?_, fun t x k hx => ?_⟩
    · cases x with
      | point z => cases z <;> rfl
      | _ => cases hx
    · cases x with
      | point z =>
        obtain ⟨y, c, e⟩ := passOn_point z
        rw [e]
        refine ⟨?_, le_max_left .., fun _ => trivial⟩
        cases z <;> cases e <;> rfl
      | _ => cases hx
  calls := relay_steps E fun x s hx => calls_up' (Prog.Calls.map (f := fun v : x.Reply × Hall Y Local => (v.1, v.2, s.2))
    (((by simpa [hx] using (relay_calls s.2.1 s.2.2 x s.1).1) : Prog.Calls Full.Move.isHash (relay s.2.1 s.2.2 x s.1)
      ((Y.f + 3) * x.isSent.toNat)).mono (times_le ..))).law
  sends := relay_steps E fun x s _ => calls_up (Prog.Calls.map (f := fun v : x.Reply × Hall Y Local => (v.1, v.2, s.2))
    ((relay_calls s.2.1 s.2.2 x s.1).2.mono (times_le ..))).law
  uniform := ⟨fun z => z.elim, fun z => z.elim⟩
  passing t x hx := by
    cases x with
    | point z =>
      obtain ⟨y, c, e⟩ := passOn_point z
      refine .inr ⟨.inl y, c, ?_, e⟩
      cases z <;> cases e <;> rfl
    | _ => cases hx
  covers y hy := by
    rcases y with (x | ⟨e, op⟩ | _ | _) | ⟨e, σ⟩ | _ | _ | _
    exacts [⟨.point (.h x), rfl, rfl⟩, ⟨.point (.g e op), rfl, rfl⟩, (nomatch hy), (nomatch hy), ⟨.point (.draw e σ), rfl, rfl⟩,
      (nomatch hy), (nomatch hy), (nomatch hy)]
theorem after_of {Q Z I' α' T : Type} {R : Q → Type} {V : Z → Type} [Nonempty α'] (E' : Fin Y.G.D ↪ Party Y.G) (E : Fin Y.G.f ↪ Party Y.G)
    {o' : Q → Bool} {F : _root_.RangeKeys.Adversary Y.G → I' → Prog Q R α'} {fits : T → Prop}
    {ans : T → (x : _root_.RangeKeys.Move Y.G) → Prog (Q ⊕ Z) (Two R V) x.Reply} {k n c}
    (p : _root_.RangeKeys.Solver.Prepared o' F fits ans k n c) : After E' E o' F fits ans k n c := by
  obtain ⟨σ, ν, first, host, last, data, rfl, p⟩ := p
  have r := ((relays E').comp ((_root_.RangeKeys.Full.relays (X := eight Y.sam) E).comp p)).reduction small_code
  rw [show 0 * k + (1 + 1) * n = 2 * n by omega] at r
  let L := (layer E').comp ((_root_.RangeKeys.Full.relay E (eight Y.sam)).comp ⟨σ, Z, V, ν, first, host, last⟩)
  have e : (fun A : Adversary Y => Layer.run ⟨σ, Z, V, ν, first, host, last⟩ (_root_.RangeKeys.Full.toBase E (toFull E' A))) = L.run :=
    funext fun A => by rw [_root_.RangeKeys.Full.toBase_relay E, ← run_layer, composes, composes]
  exact ⟨L.σ, L.ν, L.first, L.host, L.last, _, e ▸ r⟩
theorem solvers : Solvers := fun Y E' E hY hE W m =>
  have b := fits hY hE
  have : Nonempty Y.G.Γ.Sig := ⟨[]⟩
  ⟨fun A _ _ hA => have z := (_root_.RangeKeys.Full.toBase_asks E (asks E' A hA)).2
      ⟨(_root_.RangeKeys.Solver.cuts (E := E) _ z).1, _root_.RangeKeys.Lists.rank_cut z⟩,
    fun i => after_of E' E (_root_.RangeKeys.Solver.prepared_euf b i), after_of E' E (_root_.RangeKeys.Solver.prepared_msis b m),
    fun j => ⟨after_of E' E (_root_.RangeKeys.Lists.rank_key b W m j), after_of E' E (_root_.RangeKeys.Lists.rank_sis b W m j)⟩⟩

end Refine.RangeKeys.Code
