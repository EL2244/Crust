import Frm.ArrMutBase
import Frm.ArrPick
namespace Frm.Arr.Mut
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
variable {K : Type} [CommRing K]

section layer
attribute [local irreducible] Dist.bind
variable {Pt Z : Type} (S : Lss.Par Pt Pt K) (B : BoxPar Pt K K) (lam : Nat) (val : Z → Nat → K) (d : Dist Z)
abbrev Lb := Lab Unit Unit
abbrev Low (Pt K Z : Type) := (Nat × (Pt → Mac.St Pt Pt Unit Lb K K)) × (((Mac.Keys Pt K × Cache Unit K × Mac.Fix Pt Pt K K) × (Z × Option Z)) ×
  List (Pt × Mac.Msg Pt Pt Lb K K))
abbrev MA (Pt K Z : Type) := Mac.EA Pt Pt Lb K K (Unit ⊕ Z)
abbrev MC (Pt K : Type) := Mac.EC Pt Pt Lb K K (Mac.View Pt Pt K K ⊕ Unit)
abbrev MQ (Pt K Z : Type) := SH Pt Unit Empty ⊕ ((Pt × Act Unit Unit) ⊕ (MA Pt K Z ⊕ Empty))
abbrev MB (Pt K : Type) := SB Unit Empty ⊕ (Unit ⊕ (MC Pt K ⊕ Empty))
abbrev MS (Pt K Z : Type) := (Pt → PSt Pt Unit Unit Unit K K) × (Low Pt K Z × Table Empty Empty)
noncomputable def macSys (Γ : Prg Pt Unit Unit Unit K K Empty Empty) (P : Pol Pt) (n : Nat) (Ω D) :=
  scheme Γ P [] (Mac.engine S B lam n (Mac.dealt S B.cor B.x0 Ω D (vault Pt d val)))
theorem mac_init (Γ P n Ω D) (F : MS Pt K Z → Rat) : Dist.E (α := MS Pt K Z) (macSys S B lam val d Γ P n Ω D).sys.init F =
    D.E fun v => d.E fun x => Ω.E fun ω => F (fun _ => {}, ((n, fun _ => {}), ((ω, fun _ => none, v), (x, none)), []), []) := by
  refine (E_map _ _ _).trans ((ora_init _ [] _).trans ((Mac.real_init S B lam n Ω (vault Pt d val) D _).trans (E_congr _ fun v => ?_)))
  refine (E_map _ _ _).trans ((E_bind _ _ _).trans ((E_bind _ _ _).trans ((E_map (fun z => ((z, none) : Z × Option Z)) d _).trans
    (E_congr _ fun x => (E_map _ _ _).trans (E_congr _ fun ω => (E_map _ _ _).trans (E_pure _ _))))))
abbrev DS (Pt K Z : Type) := ((Mac.Keys Pt K × Cache Unit K × Mac.Fix Pt Pt K K) × (Z × Option Z)) × List (Pt × Mac.Msg Pt Pt Lb K K)
variable (Γ : Prg Pt Unit Unit Unit K K Empty Empty) (P : Pol Pt) (n : Nat) (Ω : Dist (Mac.Keys Pt K)) (D : Dist (Mac.Fix Pt Pt K K))
noncomputable def lo : Step (DS Pt K Z) (Mac.MH Pt Pt Lb K K) (Mac.MB Pt Pt K Unit K) :=
  ((Mac.dealt S B.cor B.x0 Ω D (vault Pt d val)).par (Lss.tags B.cor _)).hon
noncomputable def mid : Step (Low Pt K Z × Table Empty Empty) (RH Pt Unit Unit K K Empty) (BB Unit K ⊕ Empty) :=
  ((Mac.engine S B lam n (Mac.dealt S B.cor B.x0 Ω D (vault Pt d val))).par (oracle [])).hon
noncomputable def top : Step (MS Pt K Z) (MQ Pt K Z) (MB Pt K) := (macSys S B lam val d Γ P n Ω D).sys.step
theorem lo_read (ω c v s T i g y F) (h : rd val s g = some y) : (lo S B val d Ω D (((ω, c, v), s), T) (.inl (.inl (i, g)))).E F =
    F (.inl (.inl (some ((), Mac.hold S B.cor (v.at (g, S.com i)) v.keys ω ((c.keep g y).val B.x0 g) i))),
      (((ω, c.keep g y, v.fix (g, S.com i)), s), T)) := by
  refine (E_map _ _ _).trans ((E_map _ _ _).trans ((Sum.E_rdS (vault Pt d val) c i g s _).trans ((E_pure _ _).trans ?_)))
  have := keep_some c g y
  simp only [h, Sum.after]
  cases k : c.keep g y g with
  | none => rw [k] at this; cases this
  | some z => rfl
theorem lo_key (ω c v s T j F) : (lo S B val d Ω D (((ω, c, v), s), T) (.inl (.inr j))).E F =
    F (.inl (.inr (ω j)), (((ω, c, v), s), T)) := (E_map _ _ _).trans (E_pure _ _)
theorem lo_send (z T i x F) : (lo S B val d Ω D (z, T) (.inr (.send i x))).E F = F (.inr true, (z, (i, x) :: T)) :=
  (E_map _ _ _).trans (E_pure _ _)
theorem lo_each (z T x l F) (h : ∀ j ∈ l, B.cor j = true) : ((inR (Lss.checkEach x l)).run (lo S B val d Ω D) (z, T)).E F = F (true, (z, T)) := by
  refine (E_inR (st := lo S B val d Ω D) (s1 := Lss.tgH B.cor) (fun T => (z, T)) (fun _ _ _ => E_map _ _ _) _ T F).trans ?_
  rw [Lss.E_checkEach]; simp only [eq_true (show ∀ j ∈ l, B.cor j = true ∨ (j, x j) ∈ T from fun j m => .inl (h j m)), decide_true]
theorem mid_call (k ms z τ q F) : (mid S B lam val d n Ω D (((k, ms), z), τ) (.inl q)).E F =
    ((Mac.onCall S B (ms (Lss.who q)) q).run (lo S B val d Ω D) z).E fun r =>
      F (.inl r.1.1, (((k, put ms (Lss.who q) r.1.2), r.2), τ)) :=
  (E_map _ _ _).trans ((E_wrap _ _ _ _ _ _).trans (E_run_map _ _ _ _ _))
theorem top_appr (ps z a F) : (top S B lam val d Γ P n Ω D (ps, z) (.inl (.approve a))).E F =
    F (.inl .unit, (put ps a.1 { ps a.1 with appr := a :: (ps a.1).appr }, z)) :=
  (E_map _ _ _).trans ((E_wrap _ _ _ _ _ _).trans (E_ret _ _ _ _))
theorem top_key (ps z i F) : (top S B lam val d Γ P n Ω D (ps, z) (.inl (.key i))).E F =
    (mid S B lam val d n Ω D z (.inl (.info i 0))).E fun r =>
      F (.inl (.key (match r.1 with | .inl (.pub o) => o | _ => none)), (ps, r.2)) :=
  (E_map _ _ _).trans ((E_wrap _ _ _ _ _ _).trans ((E_ask _ _ _ _ _).trans (E_congr _ fun x => (E_ret _ _ _ _).trans (by rcases x with ⟨(_ | _ | _) | _, _⟩ <;> rfl))))
theorem top_act (ps z i x F) (h : P.cor i = false) : (top S B lam val d Γ P n Ω D (ps, z) (.inr (.inl (i, x)))).E F =
    ((party Γ P.ok i (ps i) x).run (mid S B lam val d n Ω D) z).E fun r => F (.inr (.inl ()), (put ps i r.1, r.2)) := by
  refine (E_map _ _ _).trans ((E_map _ _ _).trans ((E_wrap _ _ _ _ _ _).trans ?_))
  simp only [run, h, Bool.false_eq_true, if_false]; exact E_run_map _ _ _ _ _
theorem top_list (ps k ms z τ) (q : Mac.Dlv Pt Pt Lb K K) (F) (h : B.cor q.1 = false) :
    (top S B lam val d Γ P n Ω D (ps, (((k + 1, ms), z), τ)) (.inr (.inr (.inl (.inl q))))).E F =
    ((Mac.onList S lam (ms q.1) q).run (lo S B val d Ω D) z).E fun r =>
      F (.inr (.inr (.inl (.inl r.1.1))), (ps, (((k, put ms q.1 r.1.2), r.2), τ))) := by
  refine (E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans ((E_wrap _ _ _ _ _ _).trans ?_))))
  simp only [Mac.parties, h, Bool.false_eq_true, if_false, Nat.succ_ne_zero]; exact E_run_map _ _ _ _ _
theorem top_look (ps y ω c v s T τ F) : (top S B lam val d Γ P n Ω D (ps, ((y, (((ω, c, v), s), T)), τ))
    (.inr (.inr (.inl (.inr (.inl (.inl ()))))))).E F =
    F (.inr (.inr (.inl (.inr (.inl (.inl (some (v.at, v.keys))))))), (ps, ((y, (((ω, c, v), s), T)), τ))) :=
  (E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans (E_pure _ _)))))
theorem top_log (ps y z T τ F) : (top S B lam val d Γ P n Ω D (ps, ((y, (z, T)), τ)) (.inr (.inr (.inl (.inr (.inr ())))))).E F =
    F (.inr (.inr (.inl (.inr (.inr T)))), (ps, ((y, (z, T)), τ))) :=
  (E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans (E_pure _ _)))))
theorem top_guess (ps y z s T τ g F) : (top S B lam val d Γ P n Ω D (ps, ((y, ((z, s), T)), τ))
    (.inr (.inr (.inl (.inr (.inl (.inr g))))))).E F =
    F (.inr (.inr (.inl (.inr (.inl (.inr ()))))), (ps, ((y, ((z, (s.1, s.2.or (some g))), T)), τ))) :=
  (E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans
    ((E_map _ _ _).trans (E_pure _ _))))))
/-- The first value is t times record 2. The second is 0 if the first was t, and record 1 otherwise. -/
noncomputable def leakAt (t : K) (_ : Unit) : List K → Option ((Nat → K) → K)
  | [] => some fun v => t * v 2
  | [y] => some fun v => if y = t then 0 else v 1
  | _ => none
/-- Record 1 holds the hidden value, the other records hold 1. -/
def withUnit (x : K) (g : Nat) : K := if g = 1 then x else 1
def firstMac (W : List Pt) (t : K) : Req Pt Lb K K := ⟨((), (), 1), W, [1, 2], fun v => t * v 2⟩
/-- The opening share e of party i, and d for the other members. -/
noncomputable def shifted (i : Pt) (e : Pt → K) (d : K) : Pt → Pt → K := fun j => if j = i then e else fun _ => d
/-- Let i begin, deliver its opening share with the shares d and MAC values 0 for the others, let it go on, and read record 1
off its second opening share. -/
noncomputable def attack (i : Pt) (W : List Pt) (t d c : K) : Prog (MQ Pt K K) (MB Pt K) Unit :=
  .ask (.inl (.approve (i, (), none))) fun _ => .ask (.inr (.inl (i, .begin () ()))) fun _ =>
  .ask (.inr (.inr (.inl (.inr (.inr ()))))) fun l => .ask (.inr (.inr (.inl (.inl (i, firstMac W t, shifted i (match l with
    | .inr (.inr (.inl (.inr (.inr (y :: _))))) => y.2.2.1
    | _ => fun _ => 0) d, fun _ _ _ => 0))))) fun _ => .ask (.inr (.inl (i, .next () ()))) fun _ =>
  .ask (.inr (.inr (.inl (.inr (.inl (.inl ())))))) fun v => .ask (.inr (.inr (.inl (.inr (.inr ()))))) fun l =>
  .ask (.inr (.inr (.inl (.inr (.inl (.inr (match v, l with
    | .inr (.inr (.inl (.inr (.inl (.inl (some v)))))), .inr (.inr (.inl (.inr (.inr (y :: _))))) =>
      c * (y.2.2.1 i - S.row 0 0 (v.1 (1, 0)).1 i)
    | _, _ => 0))))))) fun _ => .ret ()
theorem attack_only (i W t d c) : Only (Sum.elim (okH [(i, (), none)]) any) (attack S i W t d c) :=
  ⟨List.mem_singleton.2 rfl, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ =>
    ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩
theorem leakAt_lin (t : K) (m vs φ) (h : leakAt t m vs = some φ) : Lin K [1, 2] φ := by
  match vs, h with
  | [], h =>
    cases h
    exact ⟨fun a b r => by show t * (a 2 + r * b 2) = t * a 2 + r * (t * b 2); grind, fun _ _ e => by rw [e 2 (by decide)]⟩
  | [y], h =>
    cases h; by_cases e : y = t
    · simpa only [e, if_true] using lin_zero
    · simpa only [e, if_false] using lin_at (by decide)
theorem leakAt_hidden {u : List K} (hn : u.Nodup) (t : K) (W) (P : Pol Pt) (L) : Bound L (unif u) id (u.length : Rat)⁻¹
    (stI false [1, 2] W (leakAt t) 0 P 0 (unif u) withUnit) withUnit {} :=
  hidden false [1, 2] W 0 0 (unif u) (Safe := fun _ vs => vs.head?.all (· = t)) (Spent := fun _ => False) (unif_guess hn)
    (natInv_nonneg _) (fun m vs φ s h => ⟨(leakAt_lin t m vs φ h).reads, by
      match vs, h, s with
      | [], h, _ => cases h; exact ⟨t, fun x => Semiring.mul_one t, by simp⟩
      | [y], h, s => cases h; exact ⟨0, fun x => if_pos (by simpa using s), s⟩⟩)
    (fun _ _ _ _ _ => .inl rfl) _ ⟨nofun, nofun, nofun⟩
/-- Under the keys ω the list passes all tests of i, and its value is not t. -/
def Passes (i : Pt) (W : List Pt) (t d : K) (ω : Mac.Keys Pt K) : Prop := ∀ h : Nat → Mac.Hold Pt Pt K,
  let e := shifted i (S.ent i (firstMac W t) fun g => (h g).1) d
  Mac.MacOk S lam (i, firstMac W t, e, fun _ _ _ => 0) (Mac.onB (firstMac W t) h) (ω i) ∧ (∃ v, S.Code 0 W e v) ∧ S.value 0 W e ≠ t
theorem at_fix (v : Mac.Fix Pt Pt K K) (k k') : (v.fix k).at k' = v.at k' := by
  unfold Mac.Fix.fix Mac.Fix.at put; dsimp only; split
  · next h => rw [h]; rfl
  · rfl
theorem attack_wins (u : Dist K) {i : Pt} {W : List Pt} {t d c x : K} {ω v k} (hi : B.cor i = false) (hP : P.cor i = false) (m : i ∈ W)
    (ok : P.ok W) (hQ : B.Q W) (adm : ∀ φ, Lin K [1, 2] φ → B.adm [1, 2] φ) (hW : ∀ j ∈ W, j ≠ i → B.cor j = true)
    (com : S.com i = 0) (row : i ∈ S.rows i) (hc : c * S.ell 0 i = 1) (h : Passes S lam i W t d ω) :
    ((check i (attack S i W t d c)).run (top S B lam withUnit u (prog false [1, 2] W (leakAt t) 0) P n Ω D)
      (fun _ => {}, ((k + 1, fun _ => {}), ((ω, fun _ => none, v), (x, none)), []), [])).E (fun r => ind r.1) = 1 := by
  have r1 : ∀ s, rd (withUnit (K := K)) s 1 = some ((), s.1) := fun s => by simp [rd, withUnit]
  have r2 : ∀ s : K × Option K, rd withUnit s 2 = some ((), 1) := fun s => by simp [rd, withUnit]
  have a1 := adm _ (leakAt_lin t () [] _ rfl)
  have a2 := adm _ (lin_at (K := K) (G := [1, 2]) (g := 1) (by decide))
  have nx : ∀ vs, ((prog (X := K) false [1, 2] W (leakAt t) 0).next () [(), ()] () vs).prog = .ret (leakAt t () vs) := fun _ => rfl
  have kA : ∀ {Y : Type} (a b a' : Unit × Y), (((Cache.keep (fun _ => none) 1 a).keep 2 b).keep 1 a') =
      (Cache.keep (fun _ => none) 1 a).keep 2 b := fun a b a' => by simp [Cache.keep, put]
  have kB : ∀ {Y : Type} (a b a' : Unit × Y), (((Cache.keep (fun _ => none) 1 a).keep 2 b).keep 2 a') =
      (Cache.keep (fun _ => none) 1 a).keep 2 b := fun a b a' => by simp [Cache.keep, put]
  have kC : ∀ {Y : Type} (a b : Unit × Y), ((Cache.keep (fun _ => none) 1 a).keep 2 b) 1 = some a := fun a b => by
    simp [Cache.keep, put]
  have kD : ∀ {Y : Type} (a b : Unit × Y), ((Cache.keep (fun _ => none) 1 a).keep 2 b) 2 = some b := fun a b => by
    simp [Cache.keep, put]
  have k1 : ∀ {Y : Type} (c : Cache Unit Y) g a, (c.keep g a g).map (·.1) = some () := fun c g a => by
    have := keep_some c g a; cases w : c.keep g a g <;> simp_all
  simp only [check, attack, Prog.bind, E_ask, top_appr, top_act _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hP, put_self, party,
    show (prog (X := K) false [1, 2] W (leakAt t) 0).G () = [1, 2] from rfl, infos, E_run_bind, E_run_map, mid_call, Mac.onCall, Lss.who,
    read1, inL, lo_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (r1 _), lo_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (r2 _), E_ret, k1,
    Option.map_some, Option.bind_some, show ∀ p, (prog (X := K) false [1, 2] W (leakAt t) 0).W () p = some W from fun _ => rfl,
    ok, m, Approved, List.mem_singleton, true_or, and_self, if_true, show (prog (X := K) false [1, 2] W (leakAt t) 0).once = false from rfl,
    Bool.false_eq_true, if_false, advance, nx, inR, leakAt, opn, hi, hQ, a1, readAll, Option.isSome_some, kA, kB, kC, kD, call, lo_send, top_log,
    put_twice]
  generalize Mac.hold S B.cor ((v.fix (1, S.com i)).at (2, S.com i)) _ _ _ i = h2
  generalize e1 : Mac.hold S B.cor (v.at (1, S.com i)) _ _ _ i = h1
  rw [show (⟨((), (), ([] : List K).length + 1), W, [1, 2], fun v => t * v 2⟩ : Req Pt Lb K K) = firstMac W t from rfl,
    top_list _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi]
  obtain ⟨p1, p2, p3⟩ := h (((Cache.keep (fun _ => none) 1 ((), h1)).keep 2 ((), h2)).val (Mac.hold0 K))
  simp only [Mac.onList, E_run_bind, call, inL, inR, E_ask, lo_key, E_ret, put_self, com]
  rw [if_pos ⟨⟨_, by simp only [shifted, if_true]; exact List.mem_singleton.2 rfl, p1⟩, p2⟩, E_run_map,
    lo_each (h := ?hh)]
  case hh => exact fun j m => hW j (List.mem_filter.1 m).1 (by simpa using (List.mem_filter.1 m).2)
  change S.value 0 (firstMac W t).W _ ≠ t at p3
  generalize S.value (O := K) 0 (firstMac W t).W _ = y at p3 ⊢
  have lk : ∀ y : K, Lss.lookup [(firstMac W t, y)] (firstMac W t) = some y := fun y => by simp [Lss.lookup]
  have gx : c * (h1.1 i - S.row 0 0 (v.at (1, 0)).1 i) = x := by
    rw [← e1]
    simp only [Mac.hold, Lss.Par.share, row, if_true, com, Cache.val, Lss.keep_new (c := fun _ => none) ((), x) nofun, Option.map_some,
      Option.getD_some]
    generalize S.row 0 0 (v.at (1, 0)).1 i = z
    show c * (z + S.ell 0 i * x - z) = x
    grind
  have r0 : rd (withUnit (K := K)) (x, some x) 0 = some ((), 1) := by simp [rd, withUnit]
  simp only [Prog.bind, gx, lo_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r0, ind_true, if_true, put_self, E_ask, mid_call, Mac.onCall, Lss.who, E_ret, lk, show (firstMac W t).lab.2.2 = 1 from rfl,
    show (firstMac W t).W = W from rfl, Nat.one_ne_zero, if_false, List.nil_append, E_run_map, E_run_bind, nx, leakAt,
    p3, inR, hi, m, hQ, a2, and_self, readAll, read1, inL,
    lo_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (r1 _), lo_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (r2 _), k1, kA, kB, kC, kD, Option.map_some,
    Option.isSome_some, call, lo_send, top_look, top_log, top_guess, top_key, put_twice, at_fix, Lss.Par.ent, row, Cache.val,
    Option.getD_some, Option.none_or]
end layer

/-- Two parties, degree 1, one corrupt party, reusable slots, MAC openings among sets of T. -/
def macArr (vs : Bool) (lam q T : Nat) : Arr := ⟨⟨false, false, false, vs, true, false⟩, .echo, .macs lam q, 2, T, 1, 1, 0, 2, false⟩
def macWorld (vs lam q T) : World (macArr vs lam q T) := ⟨[(1 : Fin 2)], [], Nat.le_refl _, Nat.le_refl _⟩
section
variable {vs : Bool} {lam q T : Nat} (E : Env (macArr vs lam q T) K K K)
noncomputable abbrev macSh : Lss.Par (Fin 2) (Fin 2) K := sh _ (macWorld vs lam q T) E
theorem mac_row (y : K) (ρ : Nat → K) (k : Fin 2) : (macSh E).row 0 y ρ k = y + E.pt k * ρ 0 := by
  show 1 * y + (E.pt k ^ 1 * ρ 0 + 0) = _; grind
theorem mac_unit : ∃ c, c * (macSh E).ell 0 (0 : Fin 2) = 1 := by
  obtain ⟨z, hz⟩ := E.apart (1 : Fin 2) (0 : Fin 2) (show (1 : Fin 2) ≠ 0 by decide)
  have := E.unit (1 : Fin 2)
  refine ⟨z * E.pt (1 : Fin 2), ?_⟩
  show _ * (1 + (E.pt (0 : Fin 2) ^ 1 * (0 - E.inv (1 : Fin 2) * 1) + 0)) = 1
  grind
end
theorem mac_breaks {vs lam q T} (E : Env (macArr vs lam (q + 1) T) K K K) (hD : E.coins.mass = 1) {u : List K} (hn : u.Nodup)
    (hu : u ≠ []) {W : List (Fin 2)} (m : 0 ∈ W) (hW : Big (macArr vs lam (q + 1) T) W) (t d : K) {p : Mac.Keys (Fin 2) K → Bool}
    (hp : ∀ ω, p ω = true → Passes (macSh E) lam 0 W t d ω) :
    Breaks _ (macWorld vs lam (q + 1) T) E (prog false [1, 2] W (leakAt t) 0) [] (vault _ (unif u) withUnit) nofun
      ((E.keys lam).Pr p - (u.length : Rat)⁻¹) := by
  refine ⟨⟨rfl, nofun, fun _ _ m vs φ h => leakAt_lin t m vs φ h, rfl⟩, fun σ δ h => ?_⟩
  obtain ⟨c, hc⟩ := mac_unit E
  have c0 : cor _ (macWorld vs lam (q + 1) T) (0 : Fin 2) = false := @decide_eq_false _ (_) (show (0 : Fin 2) ∉ [1] by decide)
  have c1 : ∀ j : Fin 2, j ≠ 0 → cor _ (macWorld vs lam (q + 1) T) j = true := fun j k =>
    @decide_eq_true _ (_) (show j ∈ [(1 : Fin 2)] by revert j; decide)
  refine fails false [1, 2] W 0 0 (unif u) (R := macSys (macSh E) (par _ (macWorld vs lam (q + 1) T) K (Big _)) lam withUnit (unif u)
    (prog false [1, 2] W (leakAt t) 0) (pol _ (macWorld vs lam (q + 1) T)) (q + 1) (E.keys lam) E.coins) (0 : Fin 2)
    (attack_only (macSh E) 0 W t d c) (leakAt_hidden hn t W _ _) ?_ h
  refine Rat.le_trans ?_ (le_of_eq' ((E_out _ _ _).trans (mac_init _ _ _ _ _ _ _ _ _ _ _)).symm)
  have e : (E.keys lam).Pr p = E.coins.E fun _ => (unif u).E fun _ => (E.keys lam).Pr p := by
    rw [E_const, E_const, hD, mass_unif hu, Rat.one_mul, Rat.one_mul]
  rw [e]
  refine E_mono _ fun v => E_mono _ fun x => E_mono _ fun ω => ?_
  cases k : p ω with
  | false => exact E_nonneg _ fun _ => ind_nonneg _
  | true =>
    exact le_of_eq' (attack_wins (macSh E) (par _ (macWorld vs lam (q + 1) T) K (Big _)) lam (pol _ (macWorld vs lam (q + 1) T))
      (q + 1) _ _ (unif u) (i := (0 : Fin 2)) c0 c0 m hW hW (fun _ h => h) (fun j _ => c1 j) rfl (List.mem_singleton.2 rfl) hc (hp ω k)).symm

/-- Each of the first lam coordinates of the key κ kills d. -/
noncomputable def kills (lam : Nat) (d : K) (κ : Nat → K) : Bool := decide (∀ s, s < lam → κ s * d = 0)
/-- **A false opening share passes with the probability that the key kills the shift d**, and the next opening shows the value. -/
theorem mac_shift {vs lam q} (E : Env (macArr vs lam (q + 1) 2) K K K) (hD : E.coins.mass = 1) {u : List K} (hn : u.Nodup)
    (hu : u ≠ []) {d : K} (hd : d ≠ 0) :
    Breaks _ (macWorld vs lam (q + 1) 2) E (prog false [1, 2] [(0 : Fin 2), (1 : Fin 2)] (leakAt 0) 0) [] (vault _ (unif u) withUnit) nofun
      ((E.keys lam).Pr (fun ω => kills lam d (ω (0 : Fin 2) (1 : Fin 2))) - (u.length : Rat)⁻¹) :=
  mac_breaks E hD hn hu (by decide) ⟨show ([0, 1] : List (Fin 2)).Nodup by decide, Nat.le_refl _⟩ 0 d fun ω k h => by
    have e0 : shifted 0 ((macSh E).ent 0 (firstMac [0, 1] 0) fun g => (h g).1) d 0 0 = 0 := by
      rw [shifted, if_pos rfl, Lss.Par.ent, if_pos (show (0 : Fin 2) ∈ (macSh E).rows 0 from List.mem_singleton.2 rfl)]; exact Semiring.zero_mul _
    have e1 : ∀ z k, shifted (0 : Fin 2) z d 1 k = d := fun _ _ => by rw [shifted, if_neg (by decide)]
    obtain ⟨z, hz⟩ := E.apart (1 : Fin 2) (0 : Fin 2) (show (1 : Fin 2) ≠ 0 by decide)
    have ex : ∃ y, (macSh E).Code 0 [0, 1] (shifted 0 ((macSh E).ent 0 (firstMac [0, 1] 0) fun g => (h g).1) d) y :=
      ⟨-(E.pt (0 : Fin 2) * (z * d)), fun _ => z * d, fun j m k hk => by
        obtain rfl := List.mem_singleton.1 hk
        rw [mac_row]
        rcases List.mem_cons.1 m with rfl | m
        · rw [e0]; grind
        · rw [List.mem_singleton.1 m, e1]; grind⟩
    refine ⟨fun j m n k' _ s hs => ?_, ex, fun y0 => ?_⟩
    · obtain rfl : j = 1 := (show ∀ j : Fin 2, j ≠ 0 → j = 1 by decide) j n
      have := of_decide_eq_true k s hs
      show (0 : K) = 0 * _ + ω 0 1 s * shifted 0 _ d 1 k'
      rw [e1, this]; grind
    · obtain ⟨ρ, hρ⟩ := choose_spec ex
      rw [Lss.Par.value, dif_pos ex] at y0
      have a := hρ 0 (by decide) 0 (List.mem_singleton.2 rfl)
      have b := hρ 1 (by decide) 1 (List.mem_singleton.2 rfl)
      rw [mac_row, y0] at a b
      rw [e0] at a; rw [e1] at b
      have := E.unit (0 : Fin 2)
      have r : ρ 0 = 0 := by grind
      exact hd (by grind)

/-- **MACs of length 0.** -/
theorem noMac_breaks {q} (E : Env (macArr true 0 (q + 1) 2) K K K) (hD : E.coins.mass = 1) (hK : (E.keys 0).mass = 1) {u : List K}
    (hn : u.Nodup) (hu : u ≠ []) (h1 : (1 : K) ≠ 0) :
    Breaks _ (macWorld true 0 (q + 1) 2) E (prog false [1, 2] [(0 : Fin 2), (1 : Fin 2)] (leakAt 0) 0) [] (vault _ (unif u) withUnit) nofun
      (1 - (u.length : Rat)⁻¹) := by
  have := mac_shift E hD hn hu h1
  rwa [show (E.keys 0).Pr _ = 1 from (E_congr _ fun _ => by rw [kills, decide_eq_true fun _ h => nomatch h]; rfl).trans hK] at this

/-- **MAC openings among sets of g parties**: the opening shares do not determine the value, and the party goes on with a value
that does not depend on them. -/
theorem small_breaks {lam q} (E : Env (macArr true lam (q + 1) 1) K K K) (hD : E.coins.mass = 1) (hK : (E.keys lam).mass = 1)
    {u : List K} (hn : u.Nodup) (hu : u ≠ []) (h1 : (1 : K) ≠ 0) :
    Breaks _ (macWorld true lam (q + 1) 1) E (prog false [1, 2] [(0 : Fin 2)] (leakAt ((macSh E).value 0 [0] (fun _ _ => 0) + 1)) 0) []
      (vault _ (unif u) withUnit) nofun (1 - (u.length : Rat)⁻¹) := by
  have all : ∀ e : Fin 2 → Fin 2 → K, (macSh E).Code 0 [0] e = fun _ => True := fun e => funext fun y => eq_true
    ⟨fun _ => E.inv (0 : Fin 2) * (e 0 0 - y), fun j m k hk => by
      obtain rfl := List.mem_singleton.1 hk
      obtain rfl := List.mem_singleton.1 m
      have := E.unit (0 : Fin 2)
      rw [mac_row]; grind⟩
  have same : ∀ e : Fin 2 → Fin 2 → K, (macSh E).value 0 [0] e = (macSh E).value 0 [0] fun _ _ => 0 := fun e => by
    simp only [Lss.Par.value, all]
  have := mac_breaks E hD hn hu (W := [0]) (by decide) ⟨show ([0] : List (Fin 2)).Nodup by decide, Nat.le_refl _⟩
    ((macSh E).value 0 [0] (fun _ _ => 0) + 1) 0 (p := fun _ => true) fun ω _ h =>
      ⟨fun j m n => absurd (List.mem_singleton.1 m) n, ⟨0, by rw [all]; trivial⟩, by
        rw [same]; exact (show ∀ y : K, y ≠ y + 1 from fun y e => h1 (by
          rw [show (1 : K) = y + 1 - y by grind, ← e]; grind)) _⟩
  exact ⟨this.1, fun σ δ h => Rat.le_trans (le_of_eq' (congrArg (· - _) ((E_congr _ fun _ => rfl).trans hK).symm)) (this.2 σ δ h)⟩

theorem iid_mass {Y : Type} {u : List Y} (hu : u ≠ []) : ∀ n, (iid (unif u) n).mass = 1
  | 0 => mass_pure _
  | n + 1 => mass_bind_supp (mass_unif hu) fun _ _ => (Unif.map_mass _ _).trans (iid_mass hu n)
theorem key_law {Pt : Type} {all : List Pt} (ha : all.Nodup) (hm : ∀ i, i ∈ all) {uK : List K} (hu : uK ≠ []) (lam : Nat) (j i : Pt)
    (F : (Nat → K) → Rat) : (Mac.keyLaw all uK lam).E (fun ω => F (ω j i)) = (iid (unif uK) lam).E fun l => F fun t => l.getD t 0 := by
  have m := iid_mass hu
  have m1 : ∀ {Y : Type} (k : Pt → Dist Y) (x : Y) y, (∀ z, (k z).mass = 1) → ∀ z, (setAt k y (Dist.pure x) z).mass = 1 :=
    fun k x y h z => by unfold setAt; split; exact mass_pure _; exact h z
  simp only [Mac.keyLaw, E_map]
  rw [prodF_extract _ _ ha (hm j) fun _ => [], prodF_extract _ _ ha (hm i) []]
  refine E_congr _ fun l => ?_
  simp only [setAt_self]
  rw [E_const, E_const, prodF_mass _ (m1 _ _ _ fun _ => m lam), prodF_mass _ (m1 _ _ _ fun _ => prodF_mass _ (fun _ => m lam) _),
    Rat.one_mul, Rat.one_mul]
/-- The ring Z/9 with the points 1 and 2 and uniform keys. -/
noncomputable def env9 (q : Nat) : Env (macArr false 1 q 2) (Fin 9) (Fin 9) (Fin 9) where
  pt := fun i : Fin 2 => if i = 0 then 1 else 2
  inv := fun i : Fin 2 => if i = 0 then 1 else 5
  unit := show ∀ i : Fin 2, _ by decide
  apart := show ∀ i j : Fin 2, i ≠ j → ∃ u : Fin 9, u * ((if i = 0 then 1 else 2) - if j = 0 then 1 else 2) = 1 by decide
  keys := Mac.keyLaw (List.finRange 2) (List.finRange 9)
  eps lam := (9 : Rat)⁻¹ ^ lam
  coins := .pure (fun _ => none, none)
  pad := unif (List.finRange 9)
  mac := nofun
  flat _ := Sum.flat_unif _ (List.nodup_finRange 9) List.mem_finRange
/-- **MACs over Z/9.** A key is guessed with probability 1/9, and with one delivery each simulator errs by 2/9 at least. -/
theorem ring_breaks : Mac.Guess ((env9 1).keys 1) 1 (1 / 9) ∧ err _ (env9 1) 0 = 1 / 9 ∧
    Breaks _ (macWorld false 1 1 2) (env9 1) (prog false [1, 2] [(0 : Fin 2), (1 : Fin 2)] (leakAt 0) 0) []
      (vault _ (unif (List.finRange 9)) withUnit) nofun (2 / 9) := by
  refine ⟨?_, ?_, ?_⟩
  · have := Mac.guess_unif (K := Fin 9) (List.nodup_finRange 2) List.mem_finRange (List.nodup_finRange 9) 1
    rwa [show (((List.finRange 9).length : Rat)⁻¹) ^ 1 = 1 / 9 by rw [List.length_finRange]; grind] at this
  · show ((1 : Nat) : Rat) * (9 : Rat)⁻¹ ^ 1 = 1 / 9; grind
  have p : ((env9 1).keys 1).Pr (fun ω => kills 1 3 (ω (0 : Fin 2) (1 : Fin 2))) = 1 / 3 := by
    refine (key_law (List.nodup_finRange 2) List.mem_finRange (uK := List.finRange 9) (by decide) 1 0 1
      fun κ => ind (kills 1 3 κ)).trans ?_
    simp only [kills, iid, E_bind, E_map, E_pure, Nat.lt_one_iff, forall_eq, List.getD_cons_zero, E_unif]
    rw [show List.finRange 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide]
    simp only [lsum_cons, lsum_nil, List.length_cons, List.length_nil]
    simp +decide only [ind_true, ind_false, decide_true, decide_false]
    grind
  have e : (1 / 3 : Rat) - ((9 : Nat) : Rat)⁻¹ = 2 / 9 := by grind
  have := mac_shift (env9 1) (mass_pure _) (List.nodup_finRange 9) (by decide) (d := 3) (by decide)
  rwa [p, List.length_finRange, e] at this

end Frm.Arr.Mut
