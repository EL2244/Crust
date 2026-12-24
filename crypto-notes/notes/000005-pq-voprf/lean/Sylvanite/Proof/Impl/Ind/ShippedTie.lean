import Sylvanite.Proof.Defs.Lemmas.Code.Ind.ShippedTie
import Sylvanite.Proof.Impl.Ind.ShippedServe
import Sylvanite.Proof.Impl.Ind.ShippedLift
import Sylvanite.Proof.Math.Ind.Compose
/-! Over `core`, the model of the library's client and the ideal world show the same. -/
open Aeneas Aeneas.Std ENNReal sylvanite_bridge
namespace Sylvanite.Ind.Shipped
open Final hiding Bytes
open Final.Model Final.Scheme Final.Cl Privacy Function Impl Impl.Tok Tok Tok.Engine Holder holder
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {S : Scheme Q R Leak} {X : S.ClientSim} {e : Bool} {H : ∀ q, R q}
  {shows : Bool} {g : Config} {sh : sylvanite_core.scheme.Shape} {short : Bytes → Comp Q R (Option Bytes)}
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

/-! ### Two handlers as a machine and a simulator -/
section
variable {W : Type} {RW : W → Type} [∀ q, Nonempty (RW q)] {σ τ : Type}

abbrev askFace (RW : W → Type) : Face := ⟨Empty, Unit, Empty, W, ∀ q, RW q⟩
def askOnly (RW : W → Type) : Leakage (askFace RW) :=
  { Mode := Unit, L := fun _ => Unit, admits := fun _ _ _ => True, total := nofun, named := fun _ => False
    anon := fun _ => False, apart := fun _ _ => False }
def askNone (RW : W → Type) : Abstract (askOnly RW) :=
  { A := Unit, blank := (), tell := nofun, get := fun _ _ => (), Upd := fun _ => Unit, Rest := fun _ => Unit
    put := fun _ _ _ => (), rest := fun _ _ => (), ext := by intros; rfl, get_put := by intros; rfl
    rest_put := by intros; rfl, apart_get := by intros; rfl, apart_put := by intros; exact ⟨rfl, fun _ => rfl⟩ }

open Classical in
noncomputable def said (q : W) (a : RW q) : ∀ q, RW q := update (fun _ => Classical.arbitrary _) q a
theorem said_self (q : W) (a : RW q) : said q a q = a := by classical unfold said; exact update_self ..

theorem Keeps.handlers {M : Model Q R} {ideal} (h : Keeps (M := M) X e ideal)
    (k : ∀ q, σ → Env (rom Q R) Leak (RW q × σ)) (k' : ∀ q, τ → Sim (rom Q R) X.Dev Leak (RW q × τ))
    {kM : ∀ q, σ → Env M Leak (RW q × σ)} {kM' : ∀ q, τ → Sim M X.Dev Leak (RW q × τ)}
    (a : ∀ q s, classical M (k q s) = kM q s) (a' : ∀ q s, classical M (k' q s) = kM' q s) (s₀ t₀)
    (Φ : (∀ q, R q) → σ × Back X → τ × Blinded S.CK X.St → Prop) (init : ∀ H, Φ H (s₀, ([], []), {}) (t₀, {}))
    (step : ∀ H q s c t d, Φ H (s, c) (t, d) → Lift (fun o o' => o.1.1 = o'.1.1 ∧ Φ H (o.1.2, o.2) (o'.1.2, o'.2)) 0
      ((flat (back X e) (k q s) c).eval H) ((flat (core X e ⊤) (k' q t) d).eval H)) (A : M.Adv W RW Bool) :
    gap (ideal (overCore (Prod.fst <$> wrap kM A s₀))) (ideal (Prod.fst <$> wrap kM' A t₀)) ≤ 0 := by
  let K : Machine (rom Q R) (Cli (List Bytes)) (Cli.Ans Leak) (askFace RW) :=
    ⟨Unit, σ, (), s₀, nofun, nofun, fun q s => (fun o => (said q o.1, o.2)) <$> k q s⟩
  let Y : Simulator (rom Q R) (Core X.Dev) (Core.Ans Leak) (askNone RW) :=
    ⟨τ, t₀, fun _ => nofun, fun q s => (fun o => (said q o.1, o.2)) <$> k' q s⟩
  have t : Tied X e K (Λ := askOnly RW) (fun _ _ _ => ()) Y (fun _ => 0) fun _ => 0 := by
    refine .exactly (fun H s t => Φ H (s.1.2, s.2) (t.1.2, t.2)) init (fun _ _ _ _ _ _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ _ _ _ _ => nofun) (fun H s h c a y d p x => ?_) fun _ _ _ _ _ _ _ _ _ => nofun
    simp only [K, Y, flat_map, eval_map]
    exact Lift.map_iff ((step H x h c y d p).mono (fun o o' z => ⟨congrArg (said x) z.1, z.2⟩) le_rfl)
  let A' : M.Adv (Obs (askOnly RW)) (Obs.Ans _) Bool := Prod.fst <$> wrap (σ := Unit)
    (fun q _ => (fun a => (a q, ())) <$> call (RG := Obs.Ans (askOnly RW)) (.ask q)) A ()
  have := h _ _ K _ _ Y _ _ t A' 0 ((Calls.zero A').mono_weight fun q => by cases q <;> rfl)
  have via : ∀ {G RG ρ υ} (f : ∀ q : Obs (askOnly RW), υ × ρ → M.Adv G RG (q.Ans × υ × ρ)) (m : ∀ q, ρ → M.Adv G RG (RW q × ρ)),
      (∀ q u s, f (.ask q) (u, s) = (fun o => (said q o.1, u, o.2)) <$> m q s) → ∀ u s,
      Prod.fst <$> wrap f A' (u, s) = Prod.fst <$> wrap m A s := fun f m w u s => by
    simp only [A', wrap_map, wrap_wrap, Functor.map_map]
    refine ((Tok.Bis.wrap (fun (x : Unit × _ × _) y => x.2 = (u, y)) ?_ A rfl).map fun _ _ e => e.1).eq
    rintro q ⟨_, _⟩ y ⟨⟩
    simp only [wrap_map, wrap_call, w, Functor.map_map, said_self]
    simpa using (Tok.Bis.refl (m q y)).map (g := id) fun _ _ e => e ▸ ⟨rfl, rfl⟩
  unfold Machine.play Simulator.play at this
  rwa [via _ kM (fun q u s => by simp only [Machine.real, K, classical_map, a, Functor.map_map]),
    via _ kM' fun q u s => by simp only [Simulator.ideal, Y, classical_map, a', Functor.map_map]] at this
end

theorem act_frame (d : Ideal g) {v k} (o : d.link v = some (some k)) (E go ok w) : let d' := d.act v k E go ok w
    (∃ k' : Link, k'.no = k.no ∧ ∀ u, d'.link u = if u = v then some (some k') else d.link u) ∧ d'.inputs = d.inputs ∧
    d'.period = d.period ∧ (∀ a, a ≠ jobOf w → d'.job a = d.job a) ∧
    ∀ u r t, u ≠ v → (d'.job (jobOf w) = .sent u r t ↔ d.job (jobOf w) = .sent u r t) := by
  have same : ∃ k' : Link, k'.no = k.no ∧ ∀ u, d.link u = if u = v then some (some k') else d.link u :=
    ⟨k, rfl, fun u => by split <;> simp [*]⟩
  have no : (if E.read && decide (k.era < d.period) then { k with era := d.period, due := 0 } else k).no = k.no := by
    split <;> rfl
  cases w <;> simp only [Ideal.act, jobOf]
  case Validate | Load => exact ⟨same, by simp⟩
  case Cancel a =>
    refine ⟨⟨k, rfl, fun u => update_apply ..⟩, trivial, trivial, fun _ z => update_of_ne z .., fun u r t z => ?_⟩
    rw [update_self]; cases d.job a.val <;> simp only [Stage.close]
    split <;> simp_all; omega
  case Blind a _ _ _ =>
    refine ⟨⟨_, no, fun u => update_apply ..⟩, trivial, trivial, fun _ z => update_of_ne z .., fun u r t z => ?_⟩
    rw [update_self]; cases d.job a.val <;> cases go <;> cases ok <;> simp [z.symm]
  case Finalize a _ _ =>
    split
    · rename_i j _
      split
      · exact ⟨same, by simp⟩
      · refine ⟨⟨_, And.symm ⟨fun u => update_apply .., no⟩⟩, rfl, rfl, fun _ z => update_of_ne z .., fun u r t z => ?_⟩
        simp only [update_self, j]
        cases E.first.saved <;> cases ok <;> simp_all <;> omega
    · exact ⟨⟨_, no, fun u => update_apply ..⟩, rfl, rfl, fun _ z => update_of_ne z .., by simp⟩

variable (H shows) in
def Alike' (s : Mid g × Back X) (t : WorldSt g × Blinded S.CK X.St) : Prop :=
  s.1.w = t.1 ∧ s.2.2 = t.2 ∧ Level H s.2 (s.1.loads, s.1.w.2.2.starts) ∧ TieSound H shows s.2 s.1

theorem any_step (hX : SimLaws X H) (he : shows → e) (ho : 0 < sh.outputs.val) (q : Wire) {s c t d}
    (p : Alike' H shows (s, c) (t, d)) :
    Lift (fun o o' => o.1.1 = o'.1.1 ∧ Alike' H shows (o.1.2, o.2) (o'.1.2, o'.2)) 0
      ((flat (back X e) (mid g shows sh short q s) c).eval H)
      ((flat (core X e ⊤) (Ideal.world shows X.one (keeper g sh short) q t) d).eval H) := by
  obtain ⟨⟨x, z, y⟩, out, key, n⟩ := s
  obtain ⟨rfl, rfl, l, p⟩ := p
  dsimp only at l
  rcases q with ⟨m, v | v | ⟨v, w, E⟩ | t | _ | a⟩ | ⟨m, a, u⟩ | (⟨pk, r⟩ | u) | m <;> simp only [mid, Ideal.world]
  · split
    · exact Lift.pure ⟨rfl, rfl, rfl, l, p.opened ‹_› rfl rfl rfl rfl rfl⟩
    · exact Lift.pure ⟨rfl, rfl, rfl, l, p⟩
  · split
    · exact Lift.pure ⟨rfl, rfl, rfl, l, p⟩
    · refine Lift.pure ⟨rfl, rfl, rfl, l, p.less rfl rfl rfl rfl (fun _ _ => rfl) (fun u k h => ?_) le_rfl
        (fun a u r t h => ?_) (fun a u k r t h j => ?_) (fun a r t h => ?_) fun _ _ _ => rfl⟩ <;> dsimp only at *
      · rw [update_apply] at h; split at h
        exacts [(nomatch h), h]
      · cases j : (x m).job a <;> simp only [j, Stage.close] at h <;> try cases h
        split at h <;> cases h
        exact ⟨rfl, update_of_ne ‹_› ..⟩
      · rw [update_apply] at h; split at h
        · cases h
        · simp [j, Stage.close, *]
      · cases j : (x m).job a <;> simp only [j, Stage.close] at h <;> try cases h
        · split at h <;> cases h
        · rfl
  · rcases o : ((x m).link v).join with _ | k <;> dsimp only
    · refine Lift.pure ⟨rfl, rfl, rfl, l, p.same rfl rfl rfl (by simp) fun j h => ?_⟩
      simp only [Option.map, Option.getD]; split
      exacts [rfl, update_of_ne h.ne ..]
    replace o : (x m).link v = some (some k) := Option.join_eq_some_iff.1 o
    have ky : ∀ j, (if (y.seat k.no).loaded then key else update key k.no n) j =
        if j = k.no then (if (y.seat k.no).loaded then key k.no else n) else key j := fun j => by
      split <;> split <;> simp [*]
    by_cases nb : Barred (x m).job v w
    · rw [if_pos nb, if_pos nb]
      have q := p.seat _ _ _ o
      exact Lift.pure ⟨rfl, rfl, rfl, l, p.called (k' := k) (x := y.seat k.no) (d := x m) o (update_eq_self ..).symm rfl
        (update_eq_self ..).symm rfl ky (fun u => by split <;> simp [*]) rfl rfl rfl (fun _ _ => rfl) (fun _ _ _ _ => .rfl)
        { q with key := fun h => by rw [if_pos h]; exact q.key h } (p.got _ _)⟩
    rw [if_neg nb, if_neg nb]
    have := serve_step (short := short) hX he ho l o (p.seat _ _ _ o) w E (p.got m (jobOf w)) nb
    have no : ((x m).see k w).no = k.no := by cases w <;> rfl
    simp only [keeper, no, wrap_map, Functor.map_map, flat_map, eval_map, Option.map, Option.getD_some]
    refine Lift.map_iff (this.mono ?_ le_rfl)
    rintro ⟨⟨r, n', y'⟩, c'⟩ ⟨_, _⟩ ⟨⟨⟩, ⟨⟩, l', gr, st, ow⟩
    obtain ⟨⟨k', a₁, a₂⟩, a₃, a₄, a₅, a₆⟩ := act_frame (x m) o E r.2.1.1 r.2.1.2 w
    exact ⟨rfl, rfl, rfl, l', (p.mono gr).called o rfl rfl rfl rfl ky a₂ a₁ a₃ a₄ a₅ a₆ (st k' (by simp [a₂])) ow⟩
  · refine Lift.pure ⟨rfl, rfl, rfl, l, ?_⟩
    dsimp only; split
    · exact p
    · exact p.less rfl rfl rfl rfl (fun _ _ => rfl) (fun _ _ => id) (by dsimp only; omega) (fun _ _ _ _ h => ⟨h, rfl⟩)
        (fun _ _ _ _ _ _ => id) (fun _ _ _ => id) fun _ _ _ => rfl
  · exact Lift.pure ⟨rfl, rfl, rfl, l, p.less rfl rfl rfl rfl (fun _ _ => rfl) nofun le_rfl nofun nofun nofun
      fun _ h => (h rfl).elim⟩
  · rcases j : (x m).job a.val with _ | _ | ⟨r, t, _⟩ | _
    rotate_left 2
    · have p' : TieSound H shows c ⟨(update x m { x m with job := update (x m).job a.val .over }, z, y), out, key, n⟩ := by
        refine p.less rfl rfl rfl rfl (fun _ _ => rfl) (fun _ _ => id) le_rfl (fun b u r t h => ⟨?_, rfl⟩)
          (fun b u k r t _ h => ?_) (fun b r t h => ?_) fun _ _ _ => rfl <;> simp only [update_apply] at * <;>
          split_ifs at * <;> simp_all
      cases shows
      · exact Lift.pure ⟨rfl, rfl, rfl, l, p'⟩
      · have := eval_values (e := e) hX ⊤ c.2 (fun x => (r, t, X.one, x)) ((x m).given a.val)
        simp only [Ideal.given] at this
        simp only [if_true, flat_map, eval_map, show Comp.eval H _ = _ from this, PMF.pure_map,
          show out m a.val = _ from (p.got _ _ _ _ j).2.2 rfl]
        exact Lift.pure ⟨by trivial, rfl, rfl, l, p'⟩
    all_goals exact Lift.pure ⟨rfl, rfl, rfl, l, p⟩
  · refine Lift.pure ⟨trivial, rfl, rfl, l, ?_⟩
    dsimp only; split
    · exact p
    · refine p.less rfl rfl rfl rfl (fun _ _ => rfl) (fun _ _ => id) le_rfl (fun _ _ _ _ h => ⟨h, rfl⟩)
        (fun _ _ _ _ _ _ => id) (fun _ _ _ => id) fun b _ h => update_of_ne ?_ ..
      rintro rfl; contradiction
  · simp only [keeper, wrap_map, wrap_call, turn, Functor.map_map, flat_map, flat_call, back_load, eval_map]
    refine Lift.of_map _ _ _ fun o m => ⟨rfl, rfl, rfl, load_level l m, ?_⟩
    obtain ⟨-, ⟨ks, w⟩, -⟩ := may_load m
    exact (p.mono ⟨_, [], ks, rfl, by simp, w⟩).same rfl rfl rfl rfl fun _ _ => rfl
  · exact Lift.pure ⟨rfl, rfl, rfl, l, p.same rfl rfl rfl rfl fun _ _ => rfl⟩
  · exact Lift.pure ⟨rfl, rfl, rfl, l, p⟩

theorem ideal_kept {M : Model Q R} (hX : ∀ H, SimLaws X H) (he : shows → e) (ho : 0 < sh.outputs.val) {ideal}
    (h : Keeps (M := M) X e ideal) (A : M.Adv Wire Wire.Ans Bool) :
    gap (ideal (overCore (midPlay g shows sh short A))) (ideal (Ideal.play shows X.one (keeper g sh short) g A)) ≤ 0 :=
  Keeps.handlers h _ _ (classical_mid g shows sh short) (classical_world g shows sh short X.one) _ _
    (fun H => Alike' H shows)
    (fun _ => ⟨rfl, rfl, ⟨rfl, rfl, rfl, by simp⟩, by simp, by simp, fun _ _ => rfl, by simp, by simp, by simp⟩)
    (fun H q _ _ _ _ => any_step (hX H) he ho q) A

end Sylvanite.Ind.Shipped
