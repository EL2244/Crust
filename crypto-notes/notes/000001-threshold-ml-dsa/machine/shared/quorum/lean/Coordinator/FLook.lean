import Coordinator.FindStmt
import Coordinator.JIdle
import Coordinator.CCost
/-! The calls after the phase. -/
namespace Threshold.Moulin.Out.F
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical Lang
open Skel (Prog)
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Store → Prop} {R : Coordinator} {ask : Lang.Proc}
  {Rep' : Ops → Option (Sheet × PhaseCoord) → Store → Prop} {W : Num → Com} {O : Oracle} {o : Ops} {c : Docket × Octets} {w : World Store}
  {k : Key} {t : RWorld K} {b : BK} {u : Lim}

structure Seen where
  r : List Nat × Stage PartySlots
  (x x' : Bytes × Stage PartySlots)
  v : Bool
  m : List (Bool × Bool)
  (t a e : List Nat)
noncomputable section
variable (code ask W c w) (r : List Nat × Stage PartySlots)
def pi : Nat := r.1.getD 0 0 % 128
def pj : Nat := r.1.getD 1 0 % 128
def pk : Nat := r.1.getD 2 0 % 6
def pz : List Nat := (List.range (min c.1.S.length 128)).filter fun u => ¬ r.2.Names u ∧ ¬ r.2.Late u
/-- The test at the sender, and the accusation by the owner, for the bytes y. -/
def atSender (i j : Nat) (y : Bytes) : Orc Bool := (plaint code W c w i j j y).bind (shows code W w c.1.d)
def atOwner (i j : Nat) (y : Bytes) : Orc (Bytes × Unit × Bool) :=
  (plaint code W c w i j i y).bind fun z => hearAt code W w (c.1.d, i) (c.2.nat ++ [i, 1] ++ z)
def look : Orc Seen := (r.2.run ask [pi r, pj r, pk r] []).bind fun x => (r.2.run ask [pi r, pj r, pk r] []).bind fun x' =>
  (atSender code W c w (c.1.who (pi r)).2 (c.1.who (pj r)).2 (x.1.take (x.1.length - if x.1.head? = some 3 then 32 else 0))).bind fun v =>
  ((List.range (min c.1.S.length 128)).mapM (makes code ask W c w r.2 (pk r) (pi r))).bind fun m =>
  (r.2.good.mapM (claims ask r.2 (pz c r) · 0)).bind fun t => ([0, 3, 4, 5].mapM (claims ask r.2 (pz c r) (pi r))).bind fun a =>
  ([1, 2].mapM (claims ask r.2 r.2.good (pi r))).map fun e => ⟨r, x, x', v, m, t, a, e⟩
def Lost (y : Seen) : Prop := let s := y.r.2; let i := pi y.r; let j := pj y.r; let f := (W c.1.d).f
  y.x.1 ≠ [] ∧ Honest W (c.1.who j) ∧ y.v = false ∨ pk y.r ∉ [1, 2] ∧ Honest W (c.1.who i) ∧ y.m[j]? = some (true, false) ∨
    i ∈ s.good ∧ 2 * f ≤ y.m.count (true, false) ∨
    (∃ u ∈ s.good, 7 :: c.1.req.nat ∉ s.queue u) ∧ s.told.getD 2 0 ≠ 0 ∧ (s.told.length < 516 ∨ 2 * f < s.good.length ∧ c.1.Wide W (pz c y.r) ∧ y.t.sum = 0 ∧
      (s.told.getD 1 0 = 0 ∨ back c.1.I (s.told.headD 0) ≠ [] ∧ i ∈ pz c y.r ∧ ¬ s.Keyed i ∧ y.a.sum = 0 ∧ ∀ z ∈ y.e, z < 2 * f))
def Named : Prop := ∀ h ∈ c.1.hs, ∀ P, w.procs[h]? = some P → P.task.inp.take 64 = c.2.nat
def bad (y : Seen) : Bool := decide (y.x.2.flag = true ∨ (y.x.1, y.x.2.phaseCoord) ≠ (y.x'.1, y.r.2.phaseCoord) ∨ ¬ w.NoGood W ∧ c.1.Agreed W w ∧ Named c w ∧ Lost W c y)
/-- cl gives the claims; Tr makes the test at the sender pass, and Can u lets the owner accuse position u. -/
structure Looks (cl : Nat → Nat → Nat → Bytes) (Tr : Prop) (Can : Nat → Prop) (y : Seen) : Prop where
  eqs : y.r = r ∧ y.x = (cl (pi r) (pj r) (pk r), r.2)
  twice : y.x = y.x'
  v : Tr → y.v = true
  m : ∀ p : Nat → Bool, (∀ n, n < min c.1.S.length 128 → cl (pi r) n (pk r) ≠ [] → ¬ Can n → p n = true) →
    y.m.count (true, false) ≤ (List.range (min c.1.S.length 128)).countP p
  one : ∀ n, y.m[n]? = some (true, false) → n < min c.1.S.length 128 ∧ cl (pi r) n (pk r) ≠ [] ∧ ¬ Can n
  t : y.t.sum = 0 → ∀ i ∈ r.2.good, ∀ n ∈ pz c r, cl i n 0 = []
  a : y.a.sum = 0 → ∀ k ∈ [0, 3, 4, 5], ∀ n ∈ pz c r, cl (pi r) n k = []
  e : ∀ k ∈ [1, 2], (∀ n ∈ r.2.good, cl (pi r) n k ≠ []) → r.2.good.length ∈ y.e
end
theorem lacking_eq (r : List Nat × Stage PartySlots) : lacking code ask W c w r = (look code ask W c w r).map (bad W c w) := by
  obtain ⟨l, s⟩ := r
  unfold lacking look atSender
  simp only [Orc.bind_eq, Orc.pure_eq, Prog.map, Orc.bind_bind, Orc.ret_bind]
  exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
    congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg Prog.ret (decide_eq_decide.2 Iff.rfl)))))))))
theorem unfound_eq (B : Player PartySlots) : unfound code R ask W c w B = ((c.1.play code R W w B).bind (look code ask W c w)).map (bad W c w) := by
  rw [unfound, Prog.map, Orc.bind_bind]
  exact congrArg _ (funext lacking_eq)
theorem lc_move {τ : Type} (serve : τ → Nat → Bytes → Orc (Bytes × τ × Bool)) (n : Nat) (hon : Nat → Prop) {L : List Nat} (s : Stage τ) (m : Move)
    (h : s.good.Sublist L) : SK.All (fun r => r.2.good.Sublist L) (move R serve n hon s m) := by
  have t : ∀ (s : Stage τ) a b, s.good.Sublist L → SK.All (fun r : Stage τ => r.good.Sublist L) ((s.run R.take a b).map (·.2)) := fun s a b z =>
    (cc_run ..).bind fun _ e => show List.Sublist _ L from e ▸ z
  have f : ∀ p, (s.good.filter p).Sublist L := fun p => List.filter_sublist.trans h
  have k : ∀ T : Orc (Stage τ), SK.All (fun r => r.good.Sublist L) T →
      SK.All (fun r : (Option Y × Stage τ) × Stage τ => r.2.good.Sublist L) (T.map fun s => ((none, s), s)) := fun T a => a.bind fun _ z => z
  cases m with
  | xof x => exact fun _ => h
  | hand k' a =>
    refine k _ ?_
    dsimp only
    split
    · exact t _ _ _ h
    · exact h
  | take k' =>
    refine k _ ?_
    dsimp only
    split
    · split
      · exact SK.All.bind' _ fun _ => t _ _ _ (f _)
      · exact h
    · exact h
  | skip k' =>
    refine k _ ?_
    dsimp only
    split
    · exact t _ _ _ (f _)
    · exact h
  | drop k' => exact f _
  | next x =>
    refine k _ (SK.All.bind' _ fun _ => cc_fold (p := fun r : Stage τ => r.good.Sublist L) (fun u i z => ?_) _ _ (f _))
    exact (cc_run u ..).bind fun _ e => show List.Sublist _ L from e ▸ z
theorem lc_play (B : Player PartySlots) : SK.All (fun r => r.2.good.Sublist (List.range (min c.1.S.length 128))) (c.1.play code R W w B) :=
  (cc_run ..).bind fun _ e => SK.All.via (I := fun s : Stage PartySlots => s.good.Sublist _) (fun s m => lc_move _ _ _ s m) B _ (e ▸ List.filter_sublist)
theorem lc_always {Q A α : Type} {O : Q → A} {p : α → Prop} {T : Prog Q A α} (h : SK.All p T) : Always O p T := by
  induction T with
  | ret x => exact h
  | ask q k ih => exact ih _ (h _)
  | coin d k ih => exact fun b => ih b (h b)
theorem lc_mapM {α β : Type} {f : α → Orc β} {n m : Nat} (h : ∀ a, (f a).Budget (fun _ => 1) n) {l : List α} (hl : l.length ≤ m) :
    (l.mapM f).Budget (fun _ => 1) (n * m) := by
  have k : ∀ l : List α, (l.mapM f).Budget (fun _ => 1) (n * l.length) := fun l => by
    induction l with
    | nil => trivial
    | cons a l ih =>
      rw [List.mapM_cons]
      exact ((h a).bind fun b => Orc.budget_map ih (b :: ·)).mono (by rw [List.length_cons, Nat.mul_succ]; omega)
  exact (k l).mono (Nat.mul_le_mul_left _ hl)
theorem look_cost (hR : Refines code room Rep) (hS : Serves R ask Rep') {r : List Nat × Stage PartySlots} (g : r.2.good.length ≤ 128) :
    (look code ask W c w r).Budget (fun _ => 1) (2 ^ 33 * 127) := by
  have N : (List.range (min c.1.S.length 128)).length ≤ 128 := by rw [List.length_range]; exact Nat.min_le_right ..
  have a : ∀ (s : Stage PartySlots) x, (s.run ask x []).Budget (fun _ => 1) (2 ^ 24) := fun s x => run_budget (hS.cost _ (by simp)) ..
  have p : ∀ i j l x, (plaint code W c w i j l x).Budget (fun _ => 1) (2 ^ 31) := fun _ _ _ _ => Orc.budget_map (hearAt_budget hR.cost_le _ _) _
  have cl : ∀ s L i k, L.length ≤ 128 → (claims ask s L i k).Budget (fun _ => 1) (2 ^ 24 * 128) := fun s L i k l =>
    Orc.budget_map (lc_mapM (fun _ => a s _) l) _
  have mk : ∀ s k i j, (makes code ask W c w s k i j).Budget (fun _ => 1) (2 ^ 24 + (2 ^ 31 + (2 ^ 31 + 0))) := fun s k i j =>
    (a s _).bind fun _ => (p ..).bind fun _ => (hearAt_budget hR.cost_le _ _).bind fun _ => trivial
  have z : (pz c r).length ≤ 128 := Nat.le_trans (List.length_filter_le ..) N
  exact ((a ..).bind fun _ => (a ..).bind fun _ => ((p ..).bind fun _ => shows_budget hR.cost_le ..).bind fun _ => (lc_mapM (mk _ _ _) N).bind fun _ =>
    (lc_mapM (fun _ => cl _ _ _ _ z) g).bind fun _ => (lc_mapM (fun _ => cl _ _ _ _ z) (Nat.le_refl 4)).bind fun _ =>
      Orc.budget_map (lc_mapM (fun _ => cl _ _ _ _ g) (Nat.le_refl 2)) _).mono (by decide)
theorem core_cost (hR : Refines code room Rep) (hS : Serves R ask Rep') {B : Player PartySlots} {q n : Nat} (h1 : B.Budget Move.isXof q)
    (h2 : B.Budget Move.isCall n) : ((c.1.play code R W w B).bind (look code ask W c w)).Budget (fun _ => 1) (q + 2 ^ 33 * (n + 128)) :=
  (cc_bind (lc_play B) (docket_budget hR hS h1 h2) fun _ g => look_cost hR hS
    (Nat.le_trans g.length_le (by rw [List.length_range]; exact Nat.min_le_right ..))).mono (by omega)
/-- The good positions stay below 128. -/
theorem good_low (B : Player PartySlots) : Always O (fun r => ∀ n ∈ r.2.good, n < 128) (c.1.play code R W w B) :=
  (lc_always (lc_play B)).mono fun _ g _ m => Nat.lt_of_lt_of_le (List.mem_range.1 (g.subset m)) (Nat.min_le_right ..)
theorem lc_each {f : Nat → Orc (Bool × Bool)} {P : Nat → Prop} : ∀ l : List Nat, (∀ a ∈ l, Always O (fun z => z = (true, false) → P a) (f a)) →
    Always O (fun m => (∀ p : Nat → Bool, (∀ a ∈ l, P a → p a = true) → m.count (true, false) ≤ l.countP p) ∧
      ∀ n : Nat, m[n]? = some (true, false) → ∃ a, l[n]? = some a ∧ P a) (l.mapM f)
  | [], _ => ⟨fun _ _ => Nat.le_refl _, nofun⟩
  | a :: l, h => by
    rw [List.mapM_cons]
    refine Always.bind ((h a List.mem_cons_self).mono fun z hz => Always.bind ((lc_each l fun b m => h b (List.mem_cons_of_mem _ m)).mono
      fun m k => ⟨fun p e => ?_, fun n e => ?_⟩))
    · have := k.1 p fun b m => e b (List.mem_cons_of_mem _ m)
      rw [List.count_cons, List.countP_cons]
      by_cases v : z = (true, false)
      · rw [e a List.mem_cons_self (hz v), if_pos rfl]
        split <;> omega
      · rw [if_neg (by simpa using v)]; omega
    · cases n with
      | zero => exact ⟨a, rfl, hz (Option.some.inj e)⟩
      | succ n => exact k.2 n e
theorem lc_sum {l : List Nat} (h : l.sum = 0) : ∀ a ∈ l, a = 0 := by
  induction l with
  | nil => nofun
  | cons b l ih =>
    rw [List.sum_cons] at h
    exact List.forall_mem_cons.2 ⟨by omega, ih (by omega)⟩
theorem lc_cond {α : Type} {p : Prop} {q : α → Prop} {T : Orc α} (v : p → Always O q T) : Always O (fun y => p → q y) T :=
  if y : p then (v y).mono fun _ u _ => u else Always.triv.mono fun _ _ u => absurd u y
theorem lc_step {α β : Type} {T : Orc α} {f : α → Orc β} {a : α} {q : β → Prop} (g : Gives O T a) (h : Always O q (f a)) : Always O q (T.bind f) :=
  Always.bind (.of_gives g h)
attribute [local irreducible] Stage.run hearAt plaint shows in
theorem lc_makes {s : Stage PartySlots} {k i n : Nat} {y : Bytes} {p : Prop} (a : Gives O (s.run ask [i, n, k] []) (y, s))
    (h : p → ∃ z, Gives O (atOwner code W c w (c.1.who i).2 (c.1.who n).2 y) z ∧ z.1 ≠ []) :
    Always O (fun z => z = (true, false) → y ≠ [] ∧ ¬ p) (makes code ask W c w s k i n) := by
  have v : Always O (fun z => z = (true, false) → y ≠ [] ∧ ¬ p) ((atOwner code W c w (c.1.who i).2 (c.1.who n).2 y).bind
      fun u => .ret (decide (y ≠ []), decide (u.1 ≠ []))) :=
    Always.bind ((lc_cond (q := (·.1 ≠ [])) fun y => let ⟨_, u1, u2⟩ := h y; .of_gives u1 u2).mono fun y hy z =>
      ⟨of_decide_eq_true (Prod.mk.inj z).1, fun u => of_decide_eq_false (Prod.mk.inj z).2 (hy u)⟩)
  rw [atOwner, Orc.bind_bind] at v
  unfold makes
  exact lc_step a v
theorem lc_claims {s : Stage PartySlots} {L : List Nat} {i k : Nat} {y : Nat → Bytes} (a : ∀ n ∈ L, Gives O (s.run ask [i, n, k] []) (y n, s)) :
    Gives O (claims ask s L i k) (L.countP fun n => y n ≠ []) := by
  have v := (Orc.gives_mapM L a).map (·.countP (·.1 ≠ []))
  rw [List.countP_map] at v
  exact v
attribute [local irreducible] Stage.run atSender atOwner makes claims claim in
theorem look_always (hS : Serves R ask Rep') (hO : Tied O o) {r : List Nat × Stage PartySlots} {x} (h : Rep' o x r.2.phaseCoord) (g : ∀ n ∈ r.2.good, n < 128)
    {cl : Nat → Nat → Nat → Bytes} (e : cl = fun i j k => x.elim [] fun x => claim o x.1 x.2 (x.1.at i) (x.1.at j) k) {Tr : Prop} {Can : Nat → Prop}
    (h1 : Tr → let y := cl (pi r) (pj r) (pk r)
      Gives O (atSender code W c w (c.1.who (pi r)).2 (c.1.who (pj r)).2 (y.take (y.length - if y.head? = some 3 then 32 else 0))) true)
    (h2 : ∀ n, Can n → ∃ z, Gives O (atOwner code W c w (c.1.who (pi r)).2 (c.1.who n).2 (cl (pi r) n (pk r))) z ∧ z.1 ≠ []) :
    Always O (Looks c r cl Tr Can) (look code ask W c w r) := by
  have a : ∀ i j k, i < 128 → j < 128 → k < 6 → Gives O (r.2.run ask [i, j, k] []) (cl i j k, r.2) := fun i j k x1 x2 x3 => by
    obtain ⟨z, rfl, v⟩ := run_gives (hS.claim O o hO x _ i j k h (by omega) (by omega) (by omega))
    rw [e]; exact v
  clear e
  have cn : ∀ L i k, (∀ n ∈ L, n < 128) → i < 128 → k < 6 → Gives O (claims ask r.2 L i k) (L.countP fun n => cl i n k ≠ []) := fun L i k x1 x2 x3 =>
    lc_claims fun n m => a i n k x2 (x1 n m) x3
  have i1 : pi r < 128 := Nat.mod_lt _ (by decide)
  have j1 : pj r < 128 := Nat.mod_lt _ (by decide)
  have k1 : pk r < 6 := Nat.mod_lt _ (by decide)
  have lo : ∀ {n}, n ∈ List.range (min c.1.S.length 128) → n < 128 := fun m => Nat.lt_of_lt_of_le (List.mem_range.1 m) (Nat.min_le_right ..)
  have z1 : ∀ n ∈ pz c r, n < 128 := fun n m => lo (List.mem_filter.1 m).1
  have z0 : ∀ {L : List Nat} {i k}, (L.countP fun n => cl i n k ≠ []) = 0 → ∀ n ∈ L, cl i n k = [] := fun v n m => by
    simpa using List.countP_eq_zero.1 v n m
  have g1 := Orc.gives_mapM r.2.good fun i m => cn _ i 0 z1 (g i m) (by decide)
  have g2 := Orc.gives_mapM [0, 3, 4, 5] fun k m => cn _ _ k z1 i1 (by simp only [List.mem_cons, List.not_mem_nil, or_false] at m; omega)
  have g3 := Orc.gives_mapM [1, 2] fun k m => cn _ _ k g i1 (by simp only [List.mem_cons, List.not_mem_nil, or_false] at m; omega)
  have g4 := lc_each (List.range (min c.1.S.length 128)) fun n m => lc_makes (a _ _ _ i1 (lo m) k1) (h2 n)
  have g5 := lc_cond (q := (· = true)) fun y => Always.of_gives (h1 y) rfl
  unfold look
  refine lc_step (a _ _ _ i1 j1 k1) (lc_step (a _ _ _ i1 j1 k1) (Always.bind (g5.mono fun v hv => Always.bind (g4.mono fun m hm => ?_))))
  refine lc_step g1 (lc_step g2 (lc_step g3 ?_))
  refine ⟨⟨rfl, rfl⟩, rfl, hv, fun p y => hm.1 p fun n u v => y n (List.mem_range.1 u) v.1 v.2, fun n y => ?_, fun y i u => ?_, fun y k u => ?_, fun k u y => ?_⟩
  · obtain ⟨b, u, v⟩ := hm.2 n y
    obtain ⟨u1, u2⟩ := List.getElem?_eq_some_iff.1 u
    rw [List.getElem_range] at u2
    rw [List.length_range] at u1
    exact ⟨u1, u2 ▸ v⟩
  · exact z0 (lc_sum y _ (List.mem_map.2 ⟨i, u, rfl⟩))
  · exact z0 (lc_sum y _ (List.mem_map.2 ⟨k, u, rfl⟩))
  · exact List.mem_map.2 ⟨k, u, List.countP_eq_length.2 fun n v => decide_eq_true (y n v)⟩
end Threshold.Moulin.Out.F
