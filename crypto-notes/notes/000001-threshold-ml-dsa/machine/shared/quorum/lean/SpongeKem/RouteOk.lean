import SpongeKem.RouteOkA
/-! The two games keep the rules. -/
namespace Threshold.Moulin.Ora.Rt
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AX Fields MM Spec Classical Orc
open E2E.AK hiding under
open E2E.SK (All)
noncomputable section
variable (U : Setup) (cap : Caps) (np : Nat) (E : Env)

def ownS (n : Notes) : RCmd K → Option J
  | .hash x => if h : JPt (pt x) ∧ x.take 64 ∉ n.1 then some ⟨x, h.1⟩ else none
  | _ => none
def gameS (pr : RWorld K → Prop) (fin : Env → Out → RWorld K → BP K Bool) : Game (RCmd K) (RAns K) (RWorld K) Notes where
  ctl z q := AX.up (rctrl U cap E np false z q)
  fin o z := AX.up (if pr z then fin E o z else .ret false)
  trn O := turn O fun _ => True
  last n o := (ahead n.1 o.1 o.2.1).map fun _ => o
  own := ownS
  ans := .y
  tr n := n.1
  I n z := n.2 = heads z
  ch := RCmd.isHash
  cm := RCmd.isMsg
def gameA (pr : Setup → RWorld K → Prop) (fin : EndA K Out) : Game (RCmdA K) (RAnsA K) (ZA K) (Notes × Setup) where
  ctl := rctrlA cap E np false
  fin o z := if pr z.U z.s then AX.up (fin E o z.U z.s) else .ret false
  trn := turnA
  last n o := (upA (ahead n.1.1 o.1 o.2.1)).map fun _ => o
  own n q := match q with | .c x => ownS n.1 x | _ => none
  ans y := .a (.y y)
  tr n := n.1.1
  I n z := n.1.2 = heads z.s ∧ n.2 = z.U
  ch := RCmdA.cost RCmd.isHash 0
  cm := RCmdA.cost RCmd.isMsg 1
/-- rctrlA on the commands of the static game. -/
def hdA (z : ZA K) (x : RCmd K) : AP K (RAns K × ZA K) :=
  let go := fun (U : Setup) (x : RCmd K) (l : List Party) =>
    (AX.up (rctrl U cap E np false z.s x)).map fun r => (r.1, { z with s := r.2, met := l ++ z.met })
  let no : AP K (RAns K × ZA K) := .ret (.quiet, z)
  if ∃ p, partySlot z.s x = some p ∧ Cor z.U p then no else match x with
    | .ro c => .ask (.adv c) fun a => match a with | .adv b _ => .ret (.big b, z) | _ => Prog.fail
    | .ek p => go z.U (.ek p) [p]
    | .setEk p e => if Cor (z.U.less z.gone) p then go z.U (.setEk p e) [] else no
    | .task p hd name per seed => if AX.Keyed (z.U.less z.gone) z.met p hd then go (z.U.less z.gone) (.task p hd name per seed) [] else no
    | x => go z.U x []
end
variable {U : Setup} {cap : Caps} {np : Nat} {E : Env}
theorem ownS_some {n : Notes} {q x} (h : ownS n q = some x) : q = .hash x.1 ∧ JPt (pt x.1) ∧ x.1.take 64 ∉ n.1 := by
  unfold ownS at h
  split at h
  · split at h
    · next c => cases h; exact ⟨rfl, c⟩
    · cases h
  · cases h
theorem ownS_none {n : Notes} {q} (h : ownS n q = none) (x) (e : q = .hash x) : ¬ (JPt (pt x) ∧ x.take 64 ∉ n.1) := fun c => by
  subst e; rw [ownS, dif_pos c] at h; cases h
theorem asked_hash (s : RWorld K) (x) : Asked x (AX.up (rctrl U cap E np false s (.hash x))) fun y => .ret (.y y, s) := by
  have := asked_up x fun y => (.ret (.y y, s) : RP K)
  simp only [AX.up] at this
  exact this
theorem next_ok {ok : Party → Prop} {l : List (Party × E2E.Head)} {q : RCmd K} (h : ∀ n x, q = .copy n → l[n]? = some x → ok x.1) (a) :
    nextOk ok l q a = next l q a := by
  cases q with
  | copy n =>
    have : next l (.copy n) a = l ++ l[n]?.toList := by cases a <;> rfl
    rw [this, nextOk, List.filter_eq_self.2 fun x m => decide_eq_true (h n x rfl (Option.mem_toList.1 m))]
  | _ => rfl
attribute [local irreducible] rctrl
theorem rulesS : Rules (fun z q => AX.up (rctrl U cap E np false z q)) heads (fun _ => True) fun _ => True where
  hash := asked_hash
  calm _ q a b := asks_up (calm_ctrl q a b)
  request _ n ms I M := (calm_request n ms I M).imp asks_up fun ⟨k, f, a, b, c⟩ => ⟨k, f, id, a, by rw [b]; exact (bind_self _).symm, c⟩
  heads _ q _ := all_up ((heads_ctrl q).mono fun _ e => ⟨(next_ok (fun _ _ _ _ => trivial) _).trans e.symm, trivial⟩)
theorem gameS_ok {pr} {fin : Env → Out → RWorld K → BP K Bool} (hf : ∀ o s, fin E o s = .ret false ∨ fin E o s = liftB (verifyProg E o.1 o.2.1 o.2.2)) :
    (gameS U cap np E pr fin).Ok where
  own n q x h := by
    obtain ⟨rfl, c⟩ := ownS_some h
    exact ⟨c.2, Nat.le_refl 1, fun _ => if_pos c, fun z => asked_hash z _⟩
  other n q O h :=
    have k := turn_ok O n (rulesS (U := U) (cap := cap) (np := np) (E := E)) (ownS_none h)
    ⟨k.1, fun z => ⟨(k.2 z).1, fun i => by
      rw [← bind_self (Prog.via ..)]; exact ((k.2 z).2 i trivial).map (f := id) fun _ _ a => ⟨a.1, a.2.1⟩⟩⟩
  ends n z o := ends_ok (E := E) asked_hash z o _ (by
    show AX.up _ = _ ∨ AX.up _ = _
    split
    · exact (hf o z).imp (fun e => by rw [e, AX.up]) fun e => by rw [e]
    · exact .inl (by rw [AX.up]))

theorem ctrl_eq (z : ZA K) (x : RCmd K) : rctrlA cap E np false z (.c x) = (hdA cap np E z x).map fun r => (.a r.1, r.2) := by
  unfold rctrlA hdA
  dsimp only
  split
  · rfl
  · cases x with
    | ro c => exact congrArg (Prog.ask _) (funext fun a => by cases a <;> first | rfl | exact congrArg (Prog.coin _) (funext fun e => e.elim))
    | setEk => dsimp only; split; rw [map_map']; rfl
    | task => dsimp only; split; rw [map_map']; rfl
    | _ => dsimp only; rw [map_map']
theorem upA_via {α : Type} (T : RC α) (z : ZA K) : (upA T).via (rctrlA cap E np false) z = T.via (hdA cap np E) z := by
  induction T generalizing z with
  | ret a => rw [upA]; rfl
  | ask q k ih => rw [upA, via, via, ctrl_eq, map_bind']; exact congrArg _ (funext fun r => ih _ _)
  | coin d k ih => rw [upA, via, via]; exact congrArg _ (funext fun b => ih b z)
theorem hdA_cases (z : ZA K) (x : RCmd K) : (Asks calmA (hdA cap np E z x) ∧
      All (fun r => r.2 = z ∧ nextOk (¬ Cor z.U ·) (heads z.s) x r.1 = heads z.s) (hdA cap np E z x)) ∨
    (¬ ∃ p, partySlot z.s x = some p ∧ Cor z.U p) ∧ ∃ V l, hdA cap np E z x =
      (AX.up (rctrl V cap E np false z.s x)).map fun r => (r.1, { z with s := r.2, met := l ++ z.met }) := by
  unfold hdA
  dsimp only
  split
  · next c =>
    refine .inl ⟨trivial, rfl, ?_⟩
    cases x with
    | copy n =>
      obtain ⟨p, a, b⟩ := c
      obtain ⟨P, e, rfl⟩ := Option.map_eq_some_iff.1 a
      simp [nextOk, heads, e, b]
    | _ => rfl
  · next c =>
    cases x with
    | ro c => exact .inl ⟨⟨trivial, fun a => by cases a <;> first | trivial | exact fun e => e.elim⟩,
        fun a => by cases a <;> first | exact ⟨rfl, rfl⟩ | exact fun e => e.elim⟩
    | setEk => dsimp only; split; exact .inr ⟨c, _, _, rfl⟩; exact .inl ⟨trivial, rfl, rfl⟩
    | task => dsimp only; split; exact .inr ⟨c, _, _, rfl⟩; exact .inl ⟨trivial, rfl, rfl⟩
    | _ => exact .inr ⟨c, _, _, rfl⟩
theorem asked_hashA (z : ZA K) (x) : Asked x (hdA cap np E z (.hash x)) fun y => .ret (.y y, z) := by
  unfold hdA
  rw [if_neg fun ⟨_, a, _⟩ => nomatch a]
  exact (asked_hash z.s x).bind _
attribute [local irreducible] hdA
theorem rulesA : Rules (hdA cap np E) (heads ·.s) (¬ Cor U ·) (U = ·.U) where
  hash := asked_hashA
  calm z q a b := (hdA_cases z q).elim (·.1) fun ⟨_, _, _, e⟩ => e ▸ asks_then (asks_up (calm_ctrl q a b)) fun _ => trivial
  request z n ms I M := (hdA_cases z _).elim (.inl ·.1) fun ⟨_, V, _, e⟩ => (calm_request (U := V) n ms I M).imp
    (fun a => e ▸ asks_then (asks_up a) fun _ => trivial) fun ⟨k, f, a, b, c⟩ => ⟨k, f, _, a, by rw [e, b], c⟩
  heads z q u := by
    subst u
    rcases hdA_cases (cap := cap) (np := np) (E := E) z q with a | ⟨c, V, l, e⟩
    · exact a.2.mono fun r b => by rw [b.1]; exact ⟨b.2, rfl⟩
    · rw [e]
      refine (all_up (heads_ctrl q)).bind fun r b => ⟨(next_ok (fun n x a m k => c ⟨x.1, ?_, k⟩) _).trans b.symm, rfl⟩
      subst a
      rw [heads, List.getElem?_map] at m
      obtain ⟨P, g, rfl⟩ := Option.map_eq_some_iff.1 m
      rw [partySlot, g]; rfl
theorem corrupt_ok (z : ZA K) (p : Party) : Asks calmA (rctrlA cap E np false z (.corrupt p)) ∧
    All (fun r => heads z.s = heads r.2.s ∧ (match r.1 with | .opened _ => z.U.add p | _ => z.U) = r.2.U) (rctrlA cap E np false z (.corrupt p)) := by
  unfold rctrlA
  dsimp only
  split
  · refine ⟨trivial, ?_⟩
    show _ ∧ _
    unfold ZA.free
    split <;> exact ⟨rfl, rfl⟩
  · split
    · exact ⟨⟨trivial, fun a => by cases a <;> first | trivial | exact fun e => e.elim⟩,
        fun a => by cases a <;> first | exact ⟨rfl, rfl⟩ | exact fun e => e.elim⟩
    · exact ⟨trivial, rfl, rfl⟩
attribute [local irreducible] rctrlA
theorem gameA_ok {pr} {fin : EndA K Out} (hf : ∀ o V s, fin E o V s = .ret false ∨ fin E o V s = liftB (verifyProg E o.1 o.2.1 o.2.2)) :
    (gameA cap np E pr fin).Ok where
  own n q x h := by
    cases q with
    | corrupt p => cases h
    | c q =>
      obtain ⟨rfl, c⟩ := ownS_some h
      refine ⟨c.2, Nat.le_refl 1, fun O => ?_, fun z => ?_⟩
      · show (upA (turn O _ n.1 (.hash x.1))).map _ = _
        rw [turn, if_pos c, upA]; rfl
      · show ∃ k, rctrlA cap E np false z _ = _ ∧ _
        rw [ctrl_eq]; exact (asked_hashA z _).bind _
  other n q O h := by
    cases q with
    | corrupt p =>
      refine ⟨fun _ => rfl, fun z => ⟨?_, fun i => .calm (asks_then (corrupt_ok z p).1 fun _ => trivial)
        ((corrupt_ok z p).2.bind fun r a => ⟨rfl, i.1.trans a.1, ?_⟩)⟩⟩
      · show Pre (rctrlA cap E np false z _) (((rctrlA cap E np false z _).bind _).map _)
        rw [bind_map']
        exact (bind_self (rctrlA cap E np false z _)).symm ▸ .refl _
      · rw [← a.2, ← i.2]
        all_goals
          show (match r.1 with | .opened _ => _ | _ => _) = _
          cases r.1 <;> rfl
    | c q =>
      have k := turn_ok O n.1 (rulesA (U := n.2) (cap := cap) (np := np) (E := E)) (ownS_none h)
      have e : ∀ z, (turnA O n (.c q)).via (rctrlA cap E np false) z =
          ((turn O (¬ Cor n.2 ·) n.1 q).via (hdA cap np E) z).map fun r => ((.a r.1.1, r.1.2, n.2), r.2) := fun z => by
        rw [turnA, Prog.map, via_bind, upA_via]; rfl
      refine ⟨fun O' => show turnA O' n (.c q) = turnA O n (.c q) by rw [turnA, turnA, k.1 O'], fun z => ⟨?_, fun i => ?_⟩⟩
      · show Pre (rctrlA cap E np false z _) (((turnA O n (.c q)).via (rctrlA cap E np false) z).map _)
        have := (k.2 z).1.bind fun r => .ret (RAnsA.a r.1, r.2)
        rw [map_bind'] at this
        rw [e, ctrl_eq, map_map']; exact this
      · show Fine _ _ _ _ ((turnA O n (.c q)).via (rctrlA cap E np false) z)
        rw [e]; exact ((k.2 z).2 i.1 i.2).map fun _ _ a => a
  ends n z o := by
    have e : (gameA cap np E pr fin).ends n z o = (((ahead n.1.1 o.1 o.2.1).map fun _ => o).via (hdA cap np E) z).bind
        fun r => (gameA cap np E pr fin).fin r.1 r.2 := by
      show (((upA _).map _).via (rctrlA cap E np false) z).bind _ = _
      rw [Prog.map, Prog.map, via_bind, via_bind, upA_via]; rfl
    rw [e]
    refine ends_ok (E := E) asked_hashA z o _ ?_
    show ite _ _ _ = _ ∨ ite _ _ _ = _
    split
    · exact (hf o _ _).imp (fun e => by rw [e, AX.up]) fun e => by rw [e]
    · exact .inl rfl
end Threshold.Moulin.Ora.Rt
