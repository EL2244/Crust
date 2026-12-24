import SpongeKem.RouteOk
import SpongeKem.TimeDef
/-! The game with the clock keeps the rules. -/
namespace Threshold.Moulin.Ora.Rt
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AX E2E.AC Fields MM Spec Classical Orc
open E2E.AK hiding under
open E2E.SK (All)
noncomputable section
variable (C : E2E.RO.Clock) (cap : Caps) (np : Nat) (E : Env)

/-- The parties behind the clock, on all commands and on those of the static game. -/
def ctlT (s : CS × ZA K) (q : CCmdA K) : AP K (RAnsA K × CS × ZA K) :=
  ((clkA C s.1 q).via (rctrlA cap E np false) s.2).map fun r => (r.1.1, r.1.2, r.2)
def hdT (s : CS × ZA K) (x : RCmd K) : AP K (RAns K × CS × ZA K) :=
  if Struck s.1 (.base x) then .ret (.quiet, s) else ((clk C s.1.1 (.base x)).via (hdA cap np E) s.2).map fun r => (r.1.1, (r.1.2, s.1.2), r.2)
/-- l lists the corrupted parties, the clock knows the party of each process, and parties outside l are not corrupt. -/
def Synced (l : List Party) (s : CS × ZA K) : Prop :=
  l = s.1.2 ∧ s.1.1.procs.map (·.p) = (heads s.2.s).map (·.1) ∧ ∀ y ∈ heads s.2.s, y.1 ∉ l → ¬ Cor s.2.U y.1
def gameT (fin : EndA K (Out × CS)) : Game (CCmdA K) (RAnsA K) (CS × ZA K) (Notes × List Party) where
  ctl := ctlT C cap np E
  fin o s := AX.up (fin E (o, s.1) s.2.U s.2.s)
  trn := turnT
  last n o := (belowA (upA (ahead n.1.1 o.1 o.2.1))).map fun _ => o
  own n q := match q with | .c (.base x) => ownS n.1 x | _ => none
  ans y := .a (.y y)
  tr n := n.1.1
  I n s := n.1.2 = heads s.2.s ∧ Synced n.2 s
  ch := CCmdA.cost RCmd.isHash 0
  cm := CCmdA.cost RCmd.isMsg 1
end
variable {C : E2E.RO.Clock} {cap : Caps} {np : Nat} {E : Env} {ok : Party → Prop} {l : List (Party × E2E.Head)}
theorem next_target {x : RCmd K} {n} (e : x.target = some n) (a) : next l x a = l ∧ nextOk ok l x a = l := by
  cases x <;> first | exact ⟨rfl, rfl⟩ | cases e
theorem clk_ways (c : CSt) (x : RCmd K) : (clk C c (.base x) = .ret (.quiet, c) ∧ ∃ n, x.target = some n) ∨
    ∃ (q : RCmd K) (φ : RAns K → RAns K × CSt), clk C c (.base x) = .ask q (fun a => .ret (φ a)) ∧
      (q = x ∨ (∀ y, q ≠ .hash y) ∧ (∀ n ms I M, q ≠ .request n ms I M) ∧ ∀ n, q ≠ .copy n) ∧ ∀ a l, next l x (φ a).1 = next l q a ∧
        (c.procs.map (·.p) = l.map (·.1) → (φ a).2.procs.map (·.p) = (next l q a).map (·.1)) := by
  cases e : x.target with
  | some n =>
    rw [show clk C c (.base x) = match c.procs[n]? with
      | none => .ret (.quiet, c)
      | some X => if X.born + C.life ≤ c.now then .ask (.drop n) fun _ => .ret (.quiet, c) else .ask x fun a => .ret (a, c.took n X) by
        cases x <;> cases e <;> rfl]
    have t := fun l a => (next_target (ok := fun _ => True) (l := l) e a).1
    split
    · exact .inl ⟨rfl, n, rfl⟩
    · split
      · exact .inr ⟨_, _, rfl, .inr ⟨nofun, nofun, nofun⟩, fun _ _ => ⟨t .., id⟩⟩
      · exact .inr ⟨_, _, rfl, .inl rfl, fun _ _ => ⟨rfl, fun k => by rw [t]; exact k⟩⟩
  | none =>
    refine .inr ?_
    cases x with
    | task p hd nm per sd =>
      refine ⟨.task p hd nm (c.now / C.per) sd, fun a => (a, match a with
        | .hello .. => c.drew p (p, hd.byte, decide (hd.kind = .reshare ∧ p.1 = hd.newDesc), c.now / C.per, sd) | _ => c),
        congrArg (Prog.ask _) (funext fun a => by cases a <;> rfl), .inr ⟨nofun, nofun, nofun⟩, fun a l => ?_⟩
      cases a <;> first | exact ⟨rfl, id⟩ | exact ⟨rfl, fun k => by simp only [CSt.drew, next, List.map_append, k]; rfl⟩
    | copy n =>
      refine ⟨_, _, rfl, .inl rfl, fun a l => ⟨rfl, fun k => ?_⟩⟩
      have g := congrArg (·[n]?) k
      simp only [List.getElem?_map] at g
      rw [show next l (.copy n) a = l ++ l[n]?.toList by cases a <;> rfl, List.map_append, ← k, ← Option.toList_map, ← g, CSt.image]
      cases c.procs[n]? with
      | none => exact (List.append_nil _).symm
      | some X => exact List.map_append
    | _ => first | exact ⟨_, _, rfl, .inl rfl, fun _ _ => ⟨rfl, id⟩⟩ | cases e
theorem mem_nextOk {q : RCmd K} {a y} (h : y ∈ nextOk ok l q a) : y ∈ l ∨ ∀ s, partySlot s q = some y.1 := by
  cases q with
  | copy n => exact .inl ((List.mem_append.1 h).elim id fun m => List.mem_of_getElem? (Option.mem_toList.1 (List.mem_filter.1 m).1))
  | task =>
    cases a <;> first | exact .inl h | exact (List.mem_append.1 h).imp_right fun m _ => by rw [List.mem_singleton.1 m]; rfl
  | _ => exact .inl h
theorem cor_add {U : Setup} {p q : Party} (h : Cor (U.add p) q) : Cor U q ∨ q = p := by
  simp only [Cor, Setup.add, Setup.addOn, Setup.recor, Bool.or_eq_true, decide_eq_true_iff] at h
  exact h.imp_right fun h => Prod.ext h.2.1 h.1
attribute [local irreducible] rctrl hdA rctrlA
theorem hdA_heads (z : ZA K) (q : RCmd K) : All (fun r => (nextOk (¬ Cor z.U ·) (heads z.s) q r.1 = heads r.2.s ∧ z.U = r.2.U) ∧
    ∀ y ∈ heads r.2.s, y ∈ heads z.s ∨ ¬ Cor z.U y.1) (hdA cap np E z q) := by
  rcases hdA_cases (cap := cap) (np := np) (E := E) z q with a | ⟨c, -⟩
  · exact a.2.mono fun r b => by rw [b.1]; exact ⟨⟨b.2, rfl⟩, fun _ => .inl⟩
  · exact (rulesA.heads z q rfl).mono fun r b => ⟨b, fun y m => (mem_nextOk (b.1 ▸ m)).imp_right fun e k => c ⟨_, e _, k⟩⟩
theorem asked_hashT (s : CS × ZA K) (x) : Asked x (hdT C cap np E s (.hash x)) fun y => .ret (.y y, s) := by
  rw [hdT, if_neg fun ⟨_, _, a, _⟩ => by rcases a with a | a <;> cases a]
  exact ((asked_hashA s.2 x).bind _).bind _
theorem rulesT {f : List Party} : Rules (hdT C cap np E) (heads ·.2.s) (· ∉ f) (Synced f) where
  hash := asked_hashT
  calm s x a b := by
    unfold hdT; split
    · trivial
    rcases clk_ways (C := C) s.1.1 x with ⟨e, -⟩ | ⟨q, φ, e, k, -⟩ <;> rw [e]
    · trivial
    · exact asks_then (asks_then ((rulesA (U := s.2.U)).calm _ q (k.elim (· ▸ a) (·.1)) (k.elim (· ▸ b) (·.2.1))) fun _ => trivial) fun _ => trivial
  request s n ms I M := by
    unfold hdT; split
    · exact .inl trivial
    rcases clk_ways (C := C) s.1.1 (.request n ms I M) with ⟨e, -⟩ | ⟨q, φ, e, rfl | k, -⟩ <;> rw [e]
    · exact .inl trivial
    · exact ((rulesA (U := s.2.U)).request s.2 n ms I M).imp (fun a => asks_then (asks_then a fun _ => trivial) fun _ => trivial)
        fun ⟨k, f, g, a, b, c⟩ => ⟨k, f, fun r => ((φ (g r).1).1, ((φ (g r).1).2, s.1.2), (g r).2), a, by rw [via, b, map_bind', bind_map']; rfl, c⟩
    · exact .inl (asks_then (asks_then ((rulesA (U := s.2.U)).calm _ q k.1 k.2.1) fun _ => trivial) fun _ => trivial)
  heads s x p := by
    obtain ⟨rfl, p1, p2⟩ := p
    have g := fun n : Nat => congrArg (·[n]?) p1
    simp only [List.getElem?_map] at g
    unfold hdT; split
    · next c =>
      obtain ⟨n, X, e | rfl, a, b⟩ := c
      · exact ⟨(next_target e _).2, rfl, p1, p2⟩
      · refine ⟨?_, rfl, p1, p2⟩
        obtain ⟨y, u, v⟩ := Option.map_eq_some_iff.1 (a ▸ g n).symm
        show _ ++ _ = _
        rw [u, List.filter_eq_nil_iff.2 fun w m k => ?_, List.append_nil]
        exact @of_decide_eq_true _ (propDecidable _) k (by rw [← Option.some.inj (Option.mem_toList.1 m), v]; exact b)
    next c =>
    have free : ∀ n y, x = .copy n → (heads s.2.s)[n]? = some y → y.1 ∉ s.1.2 := fun n y e u m =>
      let ⟨X, a, b⟩ := Option.map_eq_some_iff.1 (u ▸ g n); c ⟨n, X, .inr e, a, b ▸ m⟩
    rcases clk_ways (C := C) s.1.1 x with ⟨e, n, t⟩ | ⟨q, φ, e, k, w⟩ <;> rw [e]
    · exact ⟨(next_target t _).2, rfl, p1, p2⟩
    rw [via, bind_map']
    refine (hdA_heads s.2 q).bind fun r b => ?_
    have d : next (heads s.2.s) q r.1 = heads r.2.s := (next_ok (fun n y e u => p2 y (List.mem_of_getElem? u)
      (free n y (k.elim (· ▸ e) fun v => absurd e (v.2.2 n)) u)) _).symm.trans b.1.1
    exact ⟨(next_ok free _).trans ((w _ _).1.trans d), rfl, d ▸ (w _ _).2 p1, fun y m v => b.1.2 ▸ (b.2 y m).elim (p2 y · v) id⟩
theorem upC_eq {α : Type} (T : RC α) : upC T = upA T := by
  induction T with
  | ret a => rw [upC, upA]
  | ask q k ih => rw [upC, upA]; exact congrArg _ (funext fun a => by cases a <;> first | exact ih _ | rfl)
  | coin d k ih => rw [upC, upA]; exact congrArg _ (funext ih)
theorem ctlT_eq (s : CS × ZA K) (x : RCmd K) : ctlT C cap np E s (.c (.base x)) = (hdT C cap np E s x).map fun r => (.a r.1, r.2) := by
  rw [ctlT, clkA, hdT]
  split
  · rfl
  · rw [map_map', Prog.map, Prog.map, via_bind, upC_eq, upA_via, bind_bind]; rfl
theorem ctlT_tick (s : CS × ZA K) (d : Nat) :
    ctlT C cap np E s (.c (.tick d)) = .ret (.a .quiet, ({ s.1.1 with now := s.1.1.now + d }, s.1.2), s.2) := by
  rw [ctlT, clkA, if_neg (show ¬ Struck s.1 (.tick d : CCmd K) from id)]; rfl
theorem corrupt_okT (s : CS × ZA K) (p : Party) {f} (i : Synced f s) : Asks calmA (ctlT C cap np E s (.corrupt p)) ∧
    All (fun r => heads s.2.s = heads r.2.2.s ∧ Synced (match r.1 with | .opened _ => p :: f | _ => f) r.2) (ctlT C cap np E s (.corrupt p)) := by
  obtain ⟨rfl, p1, p2⟩ := i
  rw [ctlT, clkA, via, bind_map']
  refine ⟨asks_then (corrupt_ok s.2 p).1 fun _ => trivial, (corrupt_ok s.2 p).2.bind fun ⟨a, z⟩ ⟨b, c⟩ => ⟨b, ?_⟩⟩
  cases a with
  | a y => exact ⟨rfl, b ▸ p1, fun y m v => (show s.2.U = z.U from c) ▸ p2 y (b ▸ m) v⟩
  | opened o => exact ⟨rfl, b ▸ p1, fun y m v k => (cor_add ((show s.2.U.add p = z.U from c) ▸ k)).elim
      (p2 y (b ▸ m) fun u => v (.tail _ u)) fun u => v (u ▸ .head _)⟩
attribute [local irreducible] hdT ctlT
theorem below_via {α : Type} (T : RC α) (s : CS × ZA K) : (belowA (upA T)).via (ctlT C cap np E) s = T.via (hdT C cap np E) s := by
  induction T generalizing s with
  | ret a => rw [upA]; rfl
  | ask q k ih => rw [upA, belowA, via, via, ctlT_eq, map_bind']; exact congrArg _ (funext fun r => ih _ _)
  | coin d k ih => rw [upA, belowA, via, via]; exact congrArg _ (funext fun b => ih b s)
theorem gameT_ok {fin : EndA K (Out × CS)}
    (hf : ∀ o V s, fin E o V s = .ret false ∨ fin E o V s = liftB (verifyProg E o.1.1 o.1.2.1 o.1.2.2)) : (gameT C cap np E fin).Ok where
  own n q x h := by
    rcases q with (d | q) | p
    · cases h
    · obtain ⟨rfl, c⟩ := ownS_some h
      refine ⟨c.2, Nat.le_refl 1, fun O => ?_, fun s => ?_⟩
      · show (belowA (upA (turn O _ n.1 (.hash x.1)))).map _ = _
        rw [turn, if_pos c, upA]; rfl
      · show ∃ k, ctlT C cap np E s _ = _ ∧ _
        rw [ctlT_eq]; exact (asked_hashT s _).bind _
    · cases h
  other n q O h := by
    rcases q with (d | q) | p
    · refine ⟨fun _ => rfl, fun s => ?_⟩
      show Pre (ctlT C cap np E s _) (((ctlT C cap np E s _).bind _).map _) ∧ (_ → Fine _ _ _ _ ((ctlT C cap np E s _).bind _))
      rw [ctlT_tick]
      exact ⟨.refl _, fun i => .calm trivial ⟨rfl, i⟩⟩
    · have k := turn_ok O n.1 (rulesT (f := n.2) (C := C) (cap := cap) (np := np) (E := E)) (ownS_none h)
      have e : ∀ s, (turnT O n (.c (.base q))).via (ctlT C cap np E) s =
          ((turn O (· ∉ n.2) n.1 q).via (hdT C cap np E) s).map fun r => ((.a r.1.1, r.1.2, n.2), r.2) := fun s => by
        rw [turnT, Prog.map, via_bind, below_via]; rfl
      refine ⟨fun O' => show turnT O' n (.c (.base q)) = turnT O n (.c (.base q)) by rw [turnT, turnT, k.1 O'], fun s => ⟨?_, fun i => ?_⟩⟩
      · show Pre (ctlT C cap np E s _) (((turnT O n (.c (.base q))).via (ctlT C cap np E) s).map _)
        have := (k.2 s).1.bind fun r => .ret (RAnsA.a r.1, r.2)
        rw [map_bind'] at this
        rw [e, ctlT_eq, map_map']; exact this
      · show Fine _ _ _ _ ((turnT O n (.c (.base q))).via (ctlT C cap np E) s)
        rw [e]; exact ((k.2 s).2 i.1 i.2).map fun _ _ a => a
    · refine ⟨fun _ => rfl, fun s => ⟨?_, fun i => .calm (asks_then (corrupt_okT s p i.2).1 fun _ => trivial)
        ((corrupt_okT s p i.2).2.bind fun ⟨a, z⟩ b => ⟨rfl, i.1.trans b.1, ?_⟩)⟩⟩
      · show Pre (ctlT C cap np E s _) (((ctlT C cap np E s _).bind _).map _)
        rw [bind_map']
        exact (bind_self (ctlT C cap np E s _)).symm ▸ .refl _
      · cases a <;> exact b.2
  ends n s o := by
    have e : (gameT C cap np E fin).ends n s o = (((ahead n.1.1 o.1 o.2.1).map fun _ => o).via (hdT C cap np E) s).bind
        fun r => (gameT C cap np E fin).fin r.1 r.2 := by
      show (((belowA (upA _)).map _).via (ctlT C cap np E) s).bind _ = _
      rw [Prog.map, Prog.map, via_bind, via_bind, below_via]; rfl
    rw [e]
    exact ends_ok (E := E) asked_hashT s o _ ((hf (o, s.1) _ _).imp (fun e => (congrArg AX.up e).trans (by rw [AX.up])) (congrArg AX.up))
end Threshold.Moulin.Ora.Rt
