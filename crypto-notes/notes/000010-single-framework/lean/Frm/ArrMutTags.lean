import Frm.ArrMutBase
import Frm.ArrPick
namespace Frm.Arr.Mut
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
variable {K : Type} [CommRing K]

abbrev TagQ (K : Type) := SH (Fin 2) Unit Empty ⊕ ((Fin 2 × Act Unit Unit) ⊕
  (Lss.EA (Fin 2) (Fin 2) (Lab Unit Unit) K K (Lss.DN (Fin 2) K ⊕ K) ⊕ Empty))
abbrev TagA (K : Type) := SB Unit Empty ⊕ (Unit ⊕ (Lss.EC (Fin 2) (Fin 2) (Lab Unit Unit) K K (Option (Fin 2 → K) ⊕ Unit) ⊕ Empty))
def guessT (v : K) : Prog (TagQ K) (TagA K) Unit := .ask (.inr (.inr (.inl (.inr (.inl (.inr v)))))) fun _ => .ret ()
def startT {α : Type} (k : Prog (TagQ K) (TagA K) α) : Prog (TagQ K) (TagA K) α :=
  .ask (.inl (.approve (0, (), none))) fun _ => .ask (.inr (.inl (0, .begin () ()))) fun _ => k
/-- Party 1 is corrupt. -/
def secondBad (a : Arr) (h : 1 < a.N) (hf : 1 ≤ a.f) : World a := ⟨[⟨1, h⟩], [], hf, Nat.zero_le _⟩

/-- One corrupt party at degree 0. -/
abbrev fewArr : Arr := ⟨⟨false, false, false, true, true, false⟩, .echo, .tags, 2, 2, 0, 1, 0, 2, false⟩
def fewT : Prog (TagQ K) (TagA K) Unit := startT <| .ask (.inr (.inr (.inl (.inr (.inl (.inl (.peek 1 1))))))) fun a => match a with
  | .inr (.inr (.inl (.inr (.inl (.inl (some y)))))) => guessT (y 1)
  | _ => .ret ()
theorem big01 {a : Arr} (h : a.T ≤ 2) (W : List (Fin a.N)) (hn : W.Nodup) (hl : W.length = 2) : Big a W := ⟨hn, hl ▸ h⟩
/-- **f ≤ g is needed**: the share of the corrupt party is the value. -/
theorem few_breaks (E : Env fewArr K K K) {u : List K} (hn : u.Nodup) (hu : u ≠ []) :
    Breaks fewArr (secondBad _ (by decide) (by decide)) E (prog false [1] [0, 1] leak 0) [] (vault _ (unif u) fun x _ => x)
      (fun e => absurd e (by decide)) (1 - (u.length : Rat)⁻¹) := by
  refine ⟨leak_fits (a := fewArr) rfl _, fun σ δ h => fails false [1] [0, 1] 0 0 (unif u) (L := [(0, (), none)]) 0 (T := fewT) ?_
    (leak_hidden hn _ _ _ _) (le_of_eq' (Eq.symm ?_)) h⟩
  · exact ⟨List.mem_singleton.2 rfl, fun _ => ⟨trivial, fun _ => ⟨trivial, fun a => by
      dsimp only; split; exact ⟨trivial, fun _ => trivial⟩; trivial⟩⟩⟩
  have b : Big fewArr [0, 1] := big01 (by decide) _ (by decide) rfl
  have l := lin_zero (K := K) (G := [1])
  have e : ∀ x : K, Mod.smul (1 : K) (0 : K) + 0 + Mod.smul ((1 : K) + 0) x = x := fun x => by show 1 * 0 + 0 + (1 + 0) * x = x; grind
  show ((check 0 fewT).out (scheme (prog false [1] [0, 1] leak 0) (pol fewArr _) [] (Lss.engine (sh fewArr _ E) (par fewArr _ K (Big fewArr))
    ((Lss.deal (sh fewArr _ E) (cor fewArr _) 0).on (vault _ (unif u) fun x _ => x)))).sys).E ind = 1
  simp [check, fewT, startT, guessT, Prog.out, scheme, Res.sys, Proto.on, Res.par, oracle, run, party, wrap, Prog.run, Prog.map,
    Prog.bind, vault, prog, infos, opn, advance, inR, inL, HP.prog, read1, readAll, Prg.name, put, Approved, Cache.keep, Cache.val,
    Dist.map, Lss.engine, Lss.parties, Lss.onCall, Lss.deal, Lss.tags, Lss.who, pol, par, cor, secondBad, rd, leak, b, l, call,
    Lss.Par.share, sh, Lss.shamir, Lss.Par.row, Lss.Par.ell, Lss.msum, Lss.ksum, e, E_const, mass_unif hu]

/-- Degree 1, one corrupt party, sets of two. -/
abbrev tagsArr : Arr := ⟨⟨false, false, false, true, true, false⟩, .echo, .tags, 2, 2, 1, 1, 0, 2, false⟩
def tagsT (w : K) : Prog (TagQ K) (TagA K) Unit := startT <|
  .ask (.inr (.inr (.inl (.inl (0, ⟨((), (), 1), [0, 1], [1], fun _ => 0⟩, fun j _ => if j = 0 then 0 else 1))))) fun _ =>
  .ask (.inr (.inl (0, .next () ()))) fun _ => .ask (.inr (.inr (.inl (.inr (.inr ()))))) fun a => match a with
  | .inr (.inr (.inl (.inr (.inr (x :: _))))) => guessT (w * x.2.2 0)
  | _ => .ret ()
/-- Two points at degree 1: the shares 0 and d ≠ 0 belong to one sharing, and its value is not 0. -/
theorem false_value {S : Lss.Par (Fin 2) (Fin 2) K} {pt inv : Fin 2 → K} {bad} (hS : S = Lss.shamir (fun _ => 0) (fun _ => 1) pt inv bad)
    (h0 : inv 0 * pt 0 = 1) {t : K} (h1 : t * (pt 1 - pt 0) = 1) {d : K} (hd : d ≠ 0) :
    (∃ v, S.Code 0 [0, 1] (fun j _ => if j = 0 then 0 else d) v) ∧ S.value 0 [0, 1] (fun j _ => if j = 0 then (0 : K) else d) ≠ 0 := by
  subst hS
  have r : ∀ (v : K) ρ k, (Lss.shamir (fun _ => 0) (fun _ => 1) pt inv bad).row 0 v ρ k = v + pt k * ρ 0 := fun v ρ k => by
    show 1 * v + (pt k ^ (0 + 1) * ρ 0 + 0) = _; grind
  have ex : ∃ v, (Lss.shamir (fun _ => 0) (fun _ => 1) pt inv bad).Code 0 [0, 1] (fun j _ => if j = 0 then 0 else d) v :=
    ⟨-(pt 0 * (t * d)), fun _ => t * d, fun j _ k hk => by
      obtain rfl := List.mem_singleton.1 hk
      rw [r]; match k with
      | 0 => simp only [if_true]; grind
      | 1 => show d = _; grind⟩
  refine ⟨ex, fun z => ?_⟩
  obtain ⟨ρ, h⟩ := choose_spec ex
  rw [Lss.Par.value, dif_pos ex] at z
  have a := h 0 (by simp) 0 (List.mem_singleton.2 rfl); have b := h 1 (by simp) 1 (List.mem_singleton.2 rfl)
  rw [r, z] at a b; simp only [if_true] at a; replace b : d = 0 + pt 1 * ρ 0 := b
  exact hd (by grind)
/-- **g + f + 1 ≤ T is needed for Shamir openings**: a false value is delivered, and the next opening share shows the hidden value. -/
theorem tags_breaks (h1 : (1 : K) ≠ 0) (E : Env tagsArr K K K) {u : List K} (hn : u.Nodup) (hu : u ≠ []) :
    Breaks tagsArr (secondBad _ (by decide) (by decide)) E (prog false [1] [0, 1] leak 0) [] (vault _ (unif u) fun x _ => x)
      (fun e => absurd e (by decide)) (1 - (u.length : Rat)⁻¹) := by
  obtain ⟨t, ht⟩ := E.apart 1 0 (by decide)
  refine ⟨leak_fits (a := tagsArr) rfl _, fun σ δ h => fails false [1] [0, 1] 0 0 (unif u) (L := [(0, (), none)]) 0
    (T := tagsT (t * E.pt 1)) ?_ (leak_hidden hn _ _ _ _) (le_of_eq' (Eq.symm ?_)) h⟩
  · exact ⟨List.mem_singleton.2 rfl, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun a => by
      dsimp only; split; exact ⟨trivial, fun _ => trivial⟩; trivial⟩⟩⟩⟩⟩
  have b : Big tagsArr [0, 1] := big01 (by decide) _ (by decide) rfl
  have l := lin_zero (K := K) (G := [1])
  have l' := lin_at (K := K) (G := [1]) (List.mem_singleton.2 rfl)
  show ((check 0 (tagsT _)).out (scheme (prog false [1] [0, 1] leak 0) (pol tagsArr _) [] (Lss.engine (sh tagsArr _ E)
    (par tagsArr _ K (Big tagsArr)) ((Lss.deal (sh tagsArr _ E) (cor tagsArr _) 0).on (vault _ (unif u) fun x _ => x)))).sys).E ind = 1
  obtain ⟨c1, c2⟩ := false_value (S := sh tagsArr (secondBad _ (by decide) (by decide)) E) rfl (E.unit 0) ht h1
  have e : ∀ x : K, t * E.pt 1 * (sh tagsArr (secondBad _ (by decide) (by decide)) E).share (fun _ => 0) x 0 0 = x := fun x => by
    have := E.unit 1
    rw [Lss.Par.share, if_pos (by exact List.mem_singleton.2 rfl)]
    show _ * (1 * 0 + (E.pt 0 ^ (0 + 1) * 0 + 0) + (1 + (E.pt 0 ^ (0 + 1) * (0 - E.inv 1 * 1) + 0)) * x) = x
    grind
  have r : ∀ j, (sh tagsArr (secondBad _ (by decide) (by decide)) E).rows j = [j] := fun _ => rfl
  have m : ∀ j, (sh tagsArr (secondBad _ (by decide) (by decide)) E).com j = 0 := fun _ => rfl
  generalize sh tagsArr _ E = S at *
  have z : ∀ y, S.ent 0 (⟨((), (), 1), [0, 1], [1], fun _ => 0⟩ : Req (Fin 2) (Lab Unit Unit) K K) y = fun _ => (0 : K) :=
    fun y => funext fun k => ite_self _
  have y : ∀ (q : Req (Fin 2) (Lab Unit Unit) K K) y, S.ent 0 q y 0 = q.fn fun g => y g 0 := fun q y => if_pos (by simp [r])
  simp [check, tagsT, startT, guessT, Prog.out, scheme, Res.sys, Proto.on, Res.par, oracle, run, party, wrap, Prog.run, Prog.map,
    Prog.bind, vault, prog, infos, opn, advance, inR, inL, HP.prog, read1, readAll, Prg.name, put, Approved, Cache.keep, Cache.val,
    Dist.map, Lss.engine, Lss.parties, Lss.onCall, Lss.deal, Lss.tags, Lss.who, pol, par, cor, secondBad, rd, leak, b, l, l', call,
    Lss.onList, Lss.checkEach, Lss.lookup, Lss.Vis.at, z, y, m, c1, c2, e, E_const, mass_unif hu]

end Frm.Arr.Mut
