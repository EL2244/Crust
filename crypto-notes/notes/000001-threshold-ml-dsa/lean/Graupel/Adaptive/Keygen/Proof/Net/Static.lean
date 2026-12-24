import Graupel.Adaptive.Keygen.Proof.Net.Tools
/-! # Key generation on the lattice engine under adaptive corruption: the answers of the static game in one cell -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Net
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Echo Mode Tag scene nth lawD Quiet)
open Graupel.Keygen.Whole (Names Held)
open Graupel.Keygen.Program (layout rules rest held)
open Plays (Lone)
/-! ## Steps of a party in any setup -/
section
open Moulin.Engine (Setup Face Rules FirstDraws)
variable {G : Setup} {X : Face G} {γ τ : Type} (K : Moulin.Engine.After X γ) (g : (z : K.Z) → τ → PMF (K.V z × τ)) (ρ : Rules G) (s : Crs G)
  (W : Moulin.Engine.World G) (u : K.σ) (t : τ)
/-- The reply and the world after run i goes from a to its next message or its end. -/
def settled (W : Moulin.Engine.World G) (i : ℕ) (a : Moulin.Engine.Run G) :
    Next G (Option (Moulin.Engine.Kept G)) → Moulin.Engine.Seen G × Moulin.Engine.World G :=
  let put (b : Moulin.Engine.Run G) (τ : List (Tag G)) := { W with runs := W.runs.set i b, tags := τ ++ W.tags }
  fun
  | .inr (m, k) => (some (m.body, fun i => if i ∈ a.dg.1.new ∩ G.C then m.dealing (some i) else 0),
      put { a with wait := some (m.echo, k), first := if a.dg.2 = [] then m.body.ring else a.first }
        ((m.echo.filter (a.party ∈ ·.senders a.dg.1)).toList.map (⟨a.party, ·, a.dg, m.dealing, m.coin⟩)))
  | .inl (some kept) => (some ({}, 0), put { a with wait := none, kept := kept } [⟨a.party, .final, a.dg, 0, none⟩])
  | .inl none => (none, put { a with wait := none } [])
theorem law_settle (i a p) : lawWith g ((ofCoins (W.settle (Moulin.Engine.real (F := X) ρ s) i a p)).serve K.around u) t =
    (ahead p.run).map fun y => ((settled W i a y, u), t) := by
  unfold Moulin.Engine.World.settle
  simp only [Moulin.Engine.real, Bool.and_false]
  refine (around_advance K g p.run _ u t).trans (congrArg (PMF.bind _) (funext ?_))
  rintro ((_ | _) | ⟨m, k⟩)
  exacts [rfl, congrArg (fun r => PMF.pure ((r, u), t)) (if_neg id), rfl]
/-- The run that a start makes from the first draws x. -/
def opened (j : Moulin.Engine.Party G) (a : Moulin.Engine.Task G) (x : FirstDraws G) : Moulin.Engine.Run G :=
  ⟨j, (a, []), x, 0, none, 0, none, none⟩
theorem law_start {j} {a : Moulin.Engine.Task G} (ok : a.Ok) (mem : j ∈ (a.old ∪ a.new) \ G.C) (l : W.runs.length < ρ.nb)
    (none : a.to = none) (head : (Moulin.Engine.honest a.old).head? = some j) :
    lawWith g ((ofCoins (Moulin.Engine.answer ρ s (Moulin.Engine.real (F := X) ρ s) (.start j a) W)).serve K.around u) t =
      (lawD false (Moulin.Engine.drawn j)).bind fun x => (ahead ((scene ρ s a).party j x).run).map fun y =>
        ((settled { W with runs := W.runs ++ [opened j a x] } W.runs.length (opened j a x) y, u), t) := by
  simp only [Moulin.Engine.answer]
  rw [if_pos ⟨ok, mem, l, fun e => by simp [none] at e⟩]
  simp only [show ∀ i, (Moulin.Engine.real (F := X) ρ s).exact i = false from fun _ => rfl, Bool.and_false]
  rw [around_advance, ahead_quiet (Quiet.drawn j), PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun x => ?_)
  simp only [comp_apply]
  rw [if_pos head, law_settle]
  rfl
theorem law_reply {i a e k} (r held) (run : W.runs[i]? = some a) (wait : a.wait = some (e, k)) (given : a.given = 0)
    (four : e ≠ some .four) (dealt : ∀ τ ∈ W.tags, τ.dealing = 0)
    (tests : (a.dg.2 = [] → r.nonces a.party = .inl i ∧ ∀ j m, r.nonces j = .inl m → m < W.runs.length) ∧
      ∀ n ∈ e, W.Tests a.party n a.dg) :
    lawWith g ((ofCoins (Moulin.Engine.answer ρ s (Moulin.Engine.real (F := X) ρ s) (.reply i r held 0) W)).serve K.around u) t =
      let rest := if a.dg.2 = [] then none else a.rest
      (ahead (k ⟨r.body, held, 0, W.coin (e.getD .final) a.dg, 0, rest⟩).run).map fun y =>
        ((settled W i { a with dg := (a.dg.1, r :: a.dg.2), rest := rest, given := 0 } y, u), t) := by
  have zero : (if e = some .one then 0 + ∑ j ∈ a.dg.1.old \ G.C, (W.nearTag .one a.dg j).elim 0 (·.dealing a.party)
      else a.given) = 0 := by
    split_ifs
    · refine (zero_add _).trans (sum_eq_zero fun j _ => ?_)
      rcases e' : W.nearTag .one a.dg j with _ | τ
      · rfl
      · exact congrFun (dealt τ (List.mem_of_find?_eq_some e')) _
    · exact given
  simp only [Moulin.Engine.answer, run, wait]
  rw [if_pos tests, if_neg four]
  simp only [pure_bind, zero]
  exact law_settle ..
theorem law_pass {i a k out} (v) (run : W.runs[i]? = some a) (kept : a.kept = some k) (ended : k.out = some out)
    (tests : a.Leads ∧ a.kept.isSome ∧ i ∉ W.passed ∧ W.Tagged .final a.dg) :
    (ofCoins (Moulin.Engine.answer ρ s (Moulin.Engine.real (F := X) ρ s) (.pass i v) W)).serve K.around u =
      (fun r => ((r.1, if r.1.isSome then { W with passed := i :: W.passed } else W), r.2)) <$> K.enter v ⟨a.dg.1, out.told,
        fun j => out.held.map ((scene ρ s a.dg.1).share j (((W.run a.dg j).bind (·.kept)).elim 0 (·.σ))), W.holds a.dg,
        fun j => ((W.run a.dg j).bind (·.kept)).elim 0 (·.lo.2.2)⟩ u := by
  simp only [Moulin.Engine.answer, run]
  rw [if_pos tests]
  simp only [Moulin.Engine.real, Moulin.Engine.World.entry, kept, ended, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.elim_some]
  rfl
end

variable (T N : ℕ) {E : Evaluator} (F : Primitives E) (c : Count) (n : ℕ) (h : Seat N)

/-- The setup, the later game and the rules of the cell. -/
abbrev Far := setup N (rivals N h)
abbrev afterwards := (rest (alone T N F c h) N N (rivals N h) 0).after layout
abbrev Stat := ((Crs (Far N h) × Mode (rest (alone T N F c h) N N (rivals N h) 0).face) × Moulin.Engine.World (Far N h) ×
  (afterwards T N F c h).σ)
/-- The static game as code on the oracles. -/
def stat (x : Static T N F c h) (t : Stat T N F c h) : Keygen.Code (x.Reply × Stat T N F c h) :=
  (fun r : (x.Reply × Moulin.Engine.World (Far N h)) × (afterwards T N F c h).σ => (r.1.1, t.1, r.1.2, r.2)) <$>
    (ofCoins (Moulin.Engine.answer (rules N N (rivals N h) 0 n) t.1.1 t.1.2 x t.2.1)).serve (afterwards T N F c h).around t.2.2
abbrev far := under (ro dist) (stat T N F c n h)
variable {T N F c h}
/-- A state of the static game, with the table of the oracles. -/
def state (s : Crs (Far N h)) (W : Moulin.Engine.World (Far N h)) (b : Bool) (z : Lone T N F) (t : Answers) : Stat T N F c h × Answers :=
  (((s, Moulin.Engine.real (rules N N (rivals N h) 0 n) s), W, (b, z), []), t)
variable {n} (hN : N ≤ 128) (s : Crs (Far N h)) (W : Moulin.Engine.World (Far N h)) (b : Bool) (z : Lone T N F) (t : Answers)

/-! ## The one honest party -/
include hN in
theorem party_inj {i j : Seat N} (e : i.party = j.party) : i = j := by
  have := congrArg Fin.val e
  simp only [Seat.party, Fin.ofNat, Nat.mod_eq_of_lt (i.2.trans_le hN), Nat.mod_eq_of_lt (j.2.trans_le hN)] at this
  exact Fin.ext this
include hN in
theorem party_val (j : Seat N) : j.party.val = j.val := Nat.mod_eq_of_lt (j.2.trans_le hN)
include hN in
theorem only : (univ : Finset (Fin N)) \ (Far N h).C = {h} := by
  ext j
  simp only [mem_sdiff, mem_univ, true_and, mem_filter, mem_singleton, others, not_and, not_not]
  exact ⟨fun e => party_inj hN (e ((party_val hN j).trans_lt j.2)), fun e _ => congrArg Seat.party e⟩
include hN in
theorem head : (Moulin.Engine.honest (G := Far N h) univ).head? = some h := by
  rw [Moulin.Engine.honest, only hN, sort_singleton]; rfl

/-! ## Moves that read the world alone -/
theorem far_look : far T N F c n h .look (state n s W b z t) =
    .pure (W.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1)), state n s W b z t) := PMF.pure_map ..
include hN in
theorem far_coin {e : Echo} (ne : e ≠ .four) (d : Digest N) : far T N F c n h (.coin e (named N h d)) (state n s W b z t) =
    .pure (if (W.tag e (named N h d) h).isSome then some (W.coin e (named N h d), 0) else none, state n s W b z t) := by
  have p : e.pieces (named N h d).1 \ (Far N h).C = {h} := by cases e <;> first | exact only hN | exact absurd rfl ne
  simp only [under, stat, state, Moulin.Engine.answer, p, singleton_nonempty, mem_singleton, forall_eq, true_and, ne, false_imp_iff,
    and_true, if_false]
  split_ifs <;> exact PMF.pure_map ..
theorem far_base (x : Solo.Call T N F) : far T N F c n h (.base (.inl x)) (state n s W b z t) =
    (lawWith (ro dist) ((solo T N h.party F c).answer x z) t).map fun r => (some r.1.1, state n s W b r.1.2 r.2) := by
  have e : stat T N F c n h (.base (.inl x)) (state n s W b z t).1 =
      (fun r => (some r.1, (state n s W b r.2 t).1)) <$> (solo T N h.party F c).answer x z := by
    simp only [stat, state, Moulin.Engine.answer]
    rw [if_pos (by rfl)]
    exact (congrArg _ (Prog.bind_assoc ..)).trans ((Prog.bind_assoc ..).trans ((Prog.bind_assoc ..).trans rfl))
  rw [far, under, e]
  erw [lawWith_map, PMF.map_comp]; rfl
/-- Calls of the game with one party pass through the static game. -/
theorem far_onward {α : Type} (p : Solo.Caller T N F α) :
    lawWith (far T N F c n h) (p.via (onward T N F c h)) (state n s W b z t) =
      (lawWith (ro dist) (p.serve (Plays.alone T N h.party F c) z) t).map fun r => (r.1.1, state n s W b r.1.2 r.2) := by
  rw [lawWith_via, lawWith_serve, PMF.map_comp]
  refine (lawWith_abs (h := under (ro dist) (Plays.alone T N h.party F c)) (fun u => state n s W b u.1 u.2) (fun x u => ?_) p (z, t)).symm
  rcases x with x | σ
  · rw [onward]
    erw [lawWith_map, lawWith_call, far_base, PMF.map_comp, PMF.map_comp]; rfl
  · exact (PMF.map_comp ..).trans (PMF.pure_map ..)

/-! ## Steps of h -/
theorem task_ok : (task (Far N h)).Ok := ⟨nofun, fun _ _ => mem_filter.2 ⟨mem_univ _, rfl⟩, by simp, le_rfl, by omega, dvd_rfl⟩
include hN in
theorem far_start (l : W.runs.length < n) : far T N F c n h (.start h (task _)) (state n s W b z t) =
    (lawD false (Moulin.Engine.drawn (G := Far N h) h)).bind fun x =>
      (ahead ((scene (rules N N (rivals N h) 0 n) s (task _)).party h x).run).map fun y =>
        let a := opened (G := Far N h) h (task _) x
        let r := settled { W with runs := W.runs ++ [a] } W.runs.length a y; (r.1, state n s r.2 b z t) := by
  have mem : h ∈ ((task (Far N h)).old ∪ (task (Far N h)).new) \ (Far N h).C :=
    mem_sdiff.2 ⟨mem_union_left _ (mem_univ _), (mem_sdiff.1 ((only hN).ge (mem_singleton_self h))).2⟩
  refine (congrArg (PMF.map _) ((lawWith_map ..).trans (congrArg (PMF.map _) (law_start (afterwards T N F c h) (ro dist)
    (rules N N (rivals N h) 0 n) s W _ t task_ok mem l rfl (head hN))))).trans ?_
  exact (PMF.map_comp ..).trans ((PMF.map_bind ..).trans (congrArg (PMF.bind _) (funext fun x => PMF.map_comp ..)))
include hN in
theorem tagged {e : Echo} {d : Digest N} (tag : (W.tag e (named N h d) h).isSome) : W.Tagged e (named N h d) := fun j hj => by
  have : j ∈ (univ : Finset (Fin N)) \ (Far N h).C := mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hj).2⟩
  rw [only hN, mem_singleton] at this
  rw [this]; exact tag
include hN in
theorem far_reply {i a e k} (d : Digest N) (r : Heard N) (held : Cells) (run : W.runs[i]? = some a) (wait : a.wait = some (e, k))
    (party : a.party = h) (dg : a.dg = named N h d) (given : a.given = 0) (four : e ≠ some .four)
    (dealt : ∀ τ ∈ W.tags, τ.dealing = 0) (nonce : d = [] → r.nonces h = .inl i)
    (tags : ∀ e' ∈ e, (W.tag e' (named N h d) h).isSome) :
    far T N F c n h (.reply i (heard h r) held 0) (state n s W b z t) =
      let rest := if a.dg.2 = [] then none else a.rest
      (ahead (k ⟨body r.body, held, 0, W.coin (e.getD .final) (named N h d), 0, rest⟩).run).map fun y =>
        let r := settled W i { a with dg := named N h (r :: d), rest := rest, given := 0 } y
        (r.1, state n s r.2 b z t) := by
  have lt : i < W.runs.length := (List.getElem?_eq_some_iff.1 run).1
  have nil : a.dg.2 = [] → d = [] := by rw [dg]; exact List.map_eq_nil_iff.1
  refine (congrArg (PMF.map _) ((lawWith_map ..).trans (congrArg (PMF.map _) (law_reply (afterwards T N F c h) (ro dist)
    (rules N N (rivals N h) 0 n) s W _ t (heard h r) held run wait given four dealt
      ⟨fun l => ⟨?_, fun j m hj => ?_⟩, fun e' he => ?_⟩)))).trans ?_
  · rw [party]; exact (if_pos rfl).trans (nonce (nil l))
  · by_cases q : j = h
    · have : r.nonces j = .inl m := (if_pos q).symm.trans hj
      rw [q, nonce (nil l)] at this
      exact Sum.inl.inj this ▸ lt
    · cases (if_neg q).symm.trans hj
  · rw [Moulin.Engine.World.Tests, dg, if_pos (by exact mem_univ _)]
    exact tagged hN W (tags e' he)
  · refine (PMF.map_comp ..).trans ((PMF.map_comp ..).trans ?_)
    rw [dg]
    rfl
include hN in
theorem far_pass {i a k out} (d : Digest N) (run : W.runs[i]? = some a) (first : W.run (named N h d) h = some a)
    (party : a.party = h) (dg : a.dg = named N h d) (kept : a.kept = some k) (ended : k.out = some out) (new : W.passed = [])
    (tag : (W.tag .final (named N h d) h).isSome) :
    far T N F c n h (.pass i ()) (state n s W false z t) = .pure (some (), state n s { W with passed := [i] } true
      (z.1, { z.2.1 with
        held := held (Keygen.Program.unlisted (out.held.map ((scene (rules N N (rivals N h) 0 n) s (task _)).share h k.σ)))
        round := 22 }, z.2.2) t) := by
  have mem : h ∈ (univ : Finset (Fin N)) \ (Far N h).C := (only hN).ge (mem_singleton_self h)
  have e := law_pass (afterwards T N F c h) (rules N N (rivals N h) 0 n) s W ((false, z), []) () run kept ended
    ⟨by rw [Moulin.Engine.Run.Leads, dg, party]; exact head hN, by rw [kept]; rfl, by rw [new]; nofun, dg ▸ tagged hN W tag⟩
  refine (congrArg (fun p => PMF.map _ (lawWith (ro dist) (_ <$> p) t)) e).trans ?_
  have enter (e : Moulin.Engine.Outputs (Far N h)) (old : e.t.old = univ) : (afterwards T N F c h).enter () e ((false, z), []) =
      pure (some (), (true, z.1, { z.2.1 with held := held (Keygen.Program.unlisted (e.shares h)), round := 22 }, z.2.2), []) := by
    have : nth (fun i => held (Keygen.Program.unlisted ((MoulinUnaided.Engine.honestPart e).shares i))) h.party =
        held (Keygen.Program.unlisted (e.shares h)) := by
      simp only [MoulinUnaided.Engine.honestPart, nth, party_val hN, h.2, dif_pos, Fin.eta, old]
      rw [if_pos mem]
    rw [← this]
    exact (if_pos old).trans rfl
  rw [enter _ (by rw [dg]; rfl)]
  refine (PMF.pure_map ..).trans (congrArg PMF.pure ?_)
  simp only [state, new, dg, first, Option.bind_some, kept]
  rfl
end Graupel.Adaptive.Keygen.Net
