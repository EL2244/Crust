import StrayFormExample
/-! Chains for each kind of stray transaction and each outcome of stray_form_outcomes. -/
open Classical
namespace BindingLedger.Toy
open Par Tm

/-- The hypotheses of stray_form_outcomes other than P.Bind (theorem bind) and the fault or repeat. -/
structure Hyp (G : P.Game) (V : View P) (x y : P.Item) : Prop where
  clear : ∃ C C1, Clear V C C1 ∧ G.wide ⊆ C ∧ G.short ⊆ C1
  ok : G.Ok V
  mem : x ∈ V.items ∧ y ∈ V.items
  last : ∀ u ∈ V.items, u.1.t ≤ x.1.t
  differ : Differ V x.1.t

/-- The deposit u0, then the transactions Z. -/
def on (Z : List P.Item) : View P := ⟨9, u0 :: Z, 0, fun _ => A, [], []⟩
instance (f : P.Form) (q : P.Ports) : Decidable (Tie f q) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ⟨fun ⟨a, b, k, d, e, g⟩ => ⟨a, b, k, d, e, g⟩, fun ⟨a, b, k, d, e, g⟩ => ⟨a, b, k, d, e, g⟩⟩

theorem hyp {G : P.Game} {Z x y} (ok : G.Ok (on Z)) (hx : x ∈ Z) (hy : y ∈ Z) (e : ∀ u ∈ Z, u.1.Ok)
    (h : (∀ u ∈ Z, u.1.t ≤ x.1.t ∧ 0 ≤ u.1.f.sd.vbal) ∧ (((leaves (u0 :: Z)).filter (·.t < x.1.t)).map (·.cm)).Nodup ∧ (∀ u ∈ u0 :: Z, Tie u.1.f u.2) ∧
      ((on Z).ch.Pairwise (·.t ≤ ·.t) ∧ (∀ x ∈ (on Z).ch, x.t < 9) ∧ (slots (on Z).ch).Pairwise P.Passes ∧ ∀ t < 9, load (on Z).ch t ≤ 2) ∧
      ((on Z).ch.flatMap fun x => P.tins x.f.sd.rest).Nodup ∧
      ∀ a ∈ ((on Z).short ++ G.short).map hh, ∀ b ∈ ((on Z).short ++ G.short).map hh, P.bits a = P.bits b → a = b) :
    Hyp G (on Z) x y := by
  obtain ⟨h8, nd, ti, va, tr, sh⟩ := h
  have cl : (on Z).Clean := ⟨valid (fun x hx => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      exact (List.mem_cons.mp hu).elim (fun c => c ▸ m0) (e u)) va,
    ⟨tr, fun x hx n => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      rcases List.mem_cons.mp hu with rfl | c
      · decide
      · have := (h8 u c).2; omega⟩, ti, nofun, nofun⟩
  refine ⟨⟨(on Z).wide ++ G.wide, _, ⟨cl, fun _ _ _ _ e => hh_inj e, ns sh, List.subset_append_left _ _,
    List.subset_append_left _ _⟩, List.subset_append_right _ _, List.subset_append_right _ _⟩, ok,
    ⟨List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy⟩, fun u hu => ?_, ?_⟩
  · rcases List.mem_cons.mp hu with rfl | c
    exacts [Nat.zero_le _, (h8 u c).1]
  · exact fun z hz z' hz' a b e => List.inj_on_of_nodup_map nd (List.mem_filter.mpr ⟨hz, decide_eq_true a⟩)
      (List.mem_filter.mpr ⟨hz', decide_eq_true b⟩) e

theorem valid1 (G : P.Game) : ¬ G.Fls (on [u1]) u1 := fun c => toyA.2.2.2.1 ⟨u1, by simp [V, u1], c.2⟩
theorem sound1 : ((on [u1]).label u1).Sound := toyA.2.1.sound (u := u1) (by simp [V, u1])
theorem word1 : ∃ Ω, Val0 [u0] f1 q1 Ω := by_contra fun n => valid1 ⟨[], [], [], [], fun _ => none⟩ ⟨rfl, fun ⟨Ω, v⟩ =>
  n ⟨Ω, v.resolve_left fun c => c ⟨sound1, fun r => r (by decide +kernel)⟩⟩⟩
theorem ok1' : ∀ u ∈ [u1], u.1.Ok := by simpa [u1] using m1
macro "game" t:ident : tactic => `(tactic| (constructor <;> simp only [$t:ident, List.mem_singleton, List.not_mem_nil, forall_eq,
  false_imp_iff, implies_true, reduceCtorEq, forall_const]))

/-! The valid spend u1, in five games that differ in what is closed. -/
def Nshut : P.Note := ⟨o0.op, o0.a, o0.j, fun f => o0.y (f % 4), .shut⟩
def gShut : P.Game := ⟨(List.range 4).map o0.y, [Nshut], [], [], fun _ => none⟩
/-- The spent note has planted terms: the only outcome is a Hit by (r5). -/
theorem out_r5 : Hyp gShut (on [u1]) u1 u1 ∧ gShut.Fault (on [u1]) u1 ∧ ¬ gShut.Seed ∧ ¬ gShut.Fls (on [u1]) u1 ∧
    gShut.Hit (on [u1]) u1 0 1 1 Nshut := by
  refine ⟨hyp ?_ (by simp) (by simp) ok1' (by decide +kernel), ⟨rfl, .inr (.inl ⟨Nshut, by simp [gShut], 1,
    ⟨0, 1, by decide, ⟨by decide, by decide⟩, by decide +kernel⟩, by simp [Game.Excused, gShut]⟩)⟩, by simp [Game.Seed, gShut],
    valid1 _, .inl ⟨rfl, ⟨sound1, ⟨by decide, by decide⟩, by decide +kernel⟩, by decide +kernel⟩⟩
  game gShut
  · exact fun _ f => List.mem_map_of_mem (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  · nofun
  · nofun

def Nhalf : P.Note := ⟨o0.op, o0.a, o0.j, o0.y, .half (A.ak n0.u) o0.nk o0.rcm o0.v⟩
def gHalf : P.Game := ⟨[A.ak n0.u], [Nhalf], [], [], fun _ => none⟩
/-- The spent note has a planted ak: the only outcome is a Hit by (r6). -/
theorem out_r6 : Hyp gHalf (on [u1]) u1 u1 ∧ gHalf.Fault (on [u1]) u1 ∧ ¬ gHalf.Seed ∧ ¬ gHalf.Fls (on [u1]) u1 ∧
    (∀ d i, ¬ gHalf.R5 (on [u1]) u1 d i) ∧ gHalf.R6 (on [u1]) u1 0 1 1 (A.ak n0.u) o0.nk o0.rcm o0.v o0.a o0.j := by
  refine ⟨hyp ?_ (by simp) (by simp) ok1' (by decide +kernel), ⟨rfl, .inr (.inl ⟨Nhalf, by simp [gHalf], 1,
    ⟨0, 1, by decide, ⟨by decide, by decide⟩, by decide +kernel⟩, by simp [Game.Excused, gHalf]⟩)⟩, by simp [Game.Seed, gHalf],
    valid1 _, fun d i ⟨_, s, p⟩ => ?_,
    sound1, ⟨by decide, by decide⟩, by decide, by decide +kernel, List.mem_cons_self, by decide +kernel⟩
  · game gHalf
    · nofun
    · rintro _ _ _ _ ⟨⟩; exact ⟨List.mem_cons_self, rfl, rfl, by decide +kernel, by decide⟩
    · nofun
  · exact (by decide +kernel : ∀ d ≤ 1, ∀ i < 2, u1.2.y d i ∉ gHalf.pl) d s.2 i s.1 p

def πdum : P.Gp := { π0 with ins := fun _ => none, dum := fun _ _ => q1.y0 0 }
def gDum : P.Game := ⟨[q1.y0 0], [], [πdum], [], fun _ => none⟩
/-- The dummy input is that of a closed plan: the only outcome is (r5). -/
theorem out_dummy : Hyp gDum (on [u1]) u1 u1 ∧ gDum.Fault (on [u1]) u1 ∧ ¬ gDum.Seed ∧ ¬ gDum.Fls (on [u1]) u1 ∧
    ¬ gDum.Name u1 ∧ gDum.R5 (on [u1]) u1 0 0 := by
  refine ⟨hyp ?_ (by simp) (by simp) ok1' (by decide +kernel), ⟨rfl, .inl (.inr (.inr (.inr ⟨πdum, by simp [gDum], rfl, 0, by decide,
    0, by decide, 0, 0, ⟨by decide, by decide⟩, by decide +kernel⟩)))⟩, ?_, valid1 _, by simp [Game.Name, gDum],
    sound1, ⟨by decide, by decide⟩, List.mem_cons_self⟩
  · game gDum
    · rfl
    · nofun
    · exact fun _ _ _ => List.mem_cons_self
    · nofun
  · rintro (⟨π, h, -, θ, q⟩ | ⟨t, h, -⟩)
    · obtain rfl := List.mem_singleton.mp h; exact odd θ q
    · cases h

def πshut : P.Gp := { π1 with ins := fun _ => none, dum := fun _ _ => z 99, opn := none }
def gPlan : P.Game := ⟨[z 99], [], [πshut], [], fun _ => none⟩
def gTerm : P.Game := ⟨[], [], [], [(q1.out 1, f1.sd.a, 1)], fun _ => none⟩
/-- It shows the a of a closed plan, or a cm under a closed rv: the only outcome is Seed. -/
theorem out_seed : ∀ G ∈ [gPlan, gTerm], Hyp G (on [u1]) u1 u1 ∧ G.Fault (on [u1]) u1 ∧ G.Seed ∧ ¬ G.Fls (on [u1]) u1 ∧
    ¬ G.Name u1 ∧ ∀ d i, ¬ G.R5 (on [u1]) u1 d i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl)
  · refine ⟨hyp ?_ (by simp) (by simp) ok1' (by decide +kernel), ⟨rfl, .inl (.inl ⟨πshut, by simp [gPlan], rfl, .inl rfl⟩)⟩,
      .inl ⟨πshut, by simp [gPlan], rfl, 63, rfl⟩, valid1 _, by simp [Game.Name, gPlan], fun d i ⟨_, s, p⟩ =>
      (by decide +kernel : ∀ d ≤ 1, ∀ i < 2, u1.2.y d i ∉ gPlan.pl) d s.2 i s.1 p⟩
    game gPlan
    · decide +kernel
    · nofun
    · exact fun _ _ _ => List.mem_cons_self
    · nofun
  · refine ⟨hyp (by game gTerm) (by simp) (by simp) ok1' (by decide +kernel),
      ⟨rfl, .inl (.inr (.inl ⟨_, List.mem_cons_self, by decide +kernel⟩))⟩,
      .inr ⟨_, List.mem_cons_self, P.rv 64, by decide +kernel⟩, valid1 _, by simp [Game.Name, gTerm], fun _ _ ⟨_, _, p⟩ => nomatch p⟩

def gFull : P.Game := ⟨[], [N0], [], [], fun _ => none⟩
def xSig : P.Item := (u1.1, { q1 with ct := 0 })
/-- The spend of an open note under no plan of its account, with a signature that verifies: the Hit is a forgery. -/
theorem out_forge : Hyp gFull (on [u1]) u1 u1 ∧ gFull.Fault (on [u1]) u1 ∧ ¬ gFull.Seed ∧ ¬ gFull.Fls (on [u1]) u1 ∧
    P.Ver A.vk (P.tid f1.sd) (readSig o0 q1 1) ∧ gFull.plans = [] := by
  refine ⟨hyp ?_ (by simp) (by simp) ok1' (by decide +kernel), ⟨rfl, .inr (.inl ⟨N0, by simp [gFull], 1,
    ⟨0, 1, by decide, ⟨by decide, by decide⟩, by decide +kernel⟩, by simp [Game.Excused, gFull]⟩)⟩, by simp [Game.Seed, gFull],
    valid1 _, by show _ = sgn _ _; unfold sgn; decide +kernel, rfl⟩
  game gFull
  case full => rintro _ _ ⟨⟩; exact ⟨rfl, rfl, rfl, rfl, by unfold Opening.Fits; decide +kernel, rfl⟩
  all_goals nofun
/-- The same spend with an invalid signature is not False: the Hit is a charge with Ref. -/
theorem out_ref : Hyp gFull (on [xSig]) xSig xSig ∧ gFull.Fault (on [xSig]) xSig ∧ ¬ gFull.Seed ∧ ¬ gFull.Fls (on [xSig]) xSig ∧
    Ref false ((on [xSig]).label xSig) ⟨1, 0, 1, o0, gFull.θof xSig.1.f, some (A.vk, A.uw)⟩ := by
  have h : Hyp gFull (on [xSig]) xSig xSig := by
    refine hyp ?_ (by simp) (by simp) (fun u hu => List.mem_singleton.mp hu ▸ m1) (by decide +kernel)
    game gFull
    case full => rintro _ _ ⟨⟩; exact ⟨rfl, rfl, rfl, rfl, by unfold Opening.Fits; decide +kernel, rfl⟩
    all_goals nofun
  obtain ⟨_, _, k, -⟩ := h.clear
  obtain ⟨Ω, v⟩ := word1
  exact ⟨h, ⟨rfl, .inr (.inl ⟨N0, by simp [gFull], 1, ⟨0, 1, by decide, ⟨by decide, by decide⟩, by decide +kernel⟩,
    by simp [Game.Excused, gFull]⟩)⟩, by simp [Game.Seed, gFull], fun c => c.2 ⟨Ω, .inr { v with }⟩, k.cl.sound h.mem.1, by decide, by decide, by decide,
    by unfold Opening.Fits; decide +kernel, by decide +kernel, .inr (.inr (.inr ⟨_, rfl, rfl, by
      show ¬ _ = sgn _ _
      unfold sgn; decide +kernel, nofun⟩))⟩

/-! Transactions under the id of an open plan with cap 2 and last anchor lm. -/
def rq (lm : ℕ) : P.Req := { r1 with lmax := lm }
def it (lm fee : ℕ) : P.Item := (⟨8, (rq lm).form A (90 + ·) 6 fee⟩, (rq lm).ports A (90 + ·) 6 fee 0 85 86 (87 + ·))
def πo (lm : ℕ) : P.Gp := { π1 with sd := (rq lm).sd A, B := (it lm 1).2.B, opn := some ⟨63, P.rv (r1.rcm0 A), 4, 2, lm⟩ }
def gO (lm : ℕ) : P.Game := ⟨[], [N0], [πo lm], [], fun _ => none⟩
/-- One more unit of change. -/
def more : P.Op := { q1.out 0 with x := (q1.out 0).x + 1 }
def xChange : P.Item := (⟨8, { f1 with cm0 := P.com more f1.sd.a 0 }⟩, { q1 with out := fun j => if j = 0 then more else q1.out j })
/-- The same outputs under other nullifiers. -/
def xNames : P.Item := (⟨8, { f1 with nf0 := fun i => P.name (z (300 + i)), nf1 := fun i => P.name (z (310 + i)) }⟩,
  { q1 with y0 := fun i => z (300 + i), y1 := fun i => z (310 + i) })
theorem okO (Z) : ∀ lm ∈ [5, 9], (gO lm).Ok (on Z) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl) <;>
  · game gO
    case full => rintro _ _ ⟨⟩; exact ⟨rfl, rfl, rfl, rfl, by unfold Opening.Fits; decide +kernel, rfl⟩
    case a => decide +kernel
    case ins => exact fun _ _ e => (ins1 (show π1.ins _ = some _ by simpa only [πo] using e)).2
    case opn =>
      rintro _ ⟨⟩
      exact ⟨by decide +kernel, by decide +kernel, by decide, by decide, by decide, fun i n e => ⟨o0, 0, by rw [(ins1 (show π1.ins i = some n by simpa only [πo] using e)).2]; rfl⟩⟩
    all_goals nofun
/-- A fee one above the cap, an anchor one past the last, other change, and other nullifiers: each departs from the plan, and is False. -/
theorem out_departs : ∀ c ∈ [(9, it 9 3), (5, it 5 1), (9, xChange), (9, xNames)],
    Hyp (gO c.1) (on [c.2]) c.2 c.2 ∧ (gO c.1).Departs (on [c.2]) c.2 ∧ (gO c.1).Fls (on [c.2]) c.2 := by
  have key : ∀ lm x, Hyp (gO lm) (on [x]) x x → (gO lm).Departs (on [x]) x →
      Hyp (gO lm) (on [x]) x x ∧ (gO lm).Departs (on [x]) x ∧ (gO lm).Fls (on [x]) x := fun lm x h d =>
    let ⟨_, _, k, w, s⟩ := h.clear
    ⟨h, d, rfl, fun ⟨_, v⟩ => Halt.keeps ⟨k, bind, h.ok, w, s, h.differ, h.last, by simp [Game.Seed, gO, πo]⟩ h.mem.1 rfl v d⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl | rfl) <;>
    refine key _ _ (hyp (okO _ _ (by simp)) (by simp) (by simp) (fun u hu => List.mem_singleton.mp hu ▸ by okay) (by decide +kernel))
      ⟨_, List.mem_cons_self, _, rfl, by decide +kernel, ?_⟩
  · exact .inr (.inl (by decide))
  · exact .inr (.inr (.inl (by decide)))
  · exact .inr (.inr (.inr (.inl (by decide +kernel))))
  · exact .inr (.inr (.inr (.inr ⟨1, by decide, N0, rfl, .inl fun ⟨_, _, _, _, s⟩ => absurd s.n0 (by decide +kernel)⟩)))

def gNone : P.Game := ⟨[], [], [], [], fun _ => none⟩
def u7 : P.Item := (⟨7, f1⟩, q1)
/-- Equality of words, decided by a Boolean test that carries no casts. -/
private def same : Tm → Tm → Bool
  | z a, z b => a == b | c a b, c d e => same a d && same b e | _, _ => false
private theorem same_iff : ∀ a b, same a b ↔ a = b
  | z _, z _ | z _, c .. | c .., z _ => by simp [same]
  | c a b, c d e => by simp [same, same_iff a d, same_iff b e]
@[reducible] private def sameDec : DecidableEq Tm := fun a b => decidable_of_iff _ (same_iff a b)
attribute [local instance] sameDec in
/-- With the spend in block 7, a copy under other nullifiers in block 8 has no fault and repeats a cm. -/
theorem out_repeat : Hyp gNone (on [u7, xNames]) xNames u7 ∧ ¬ gNone.Fault (on [u7, xNames]) xNames ∧ ¬ gNone.Name u7 ∧
    gNone.Repeat xNames u7 ∧ ¬ gNone.Seed := by
  refine ⟨hyp (by game gNone) (by simp) (by simp) ?_ (by decide +kernel), by simp [Game.Fault, Game.Word, Game.Name, Game.Departs,
    Game.Term, gNone], by simp [Game.Name, gNone], .inl ⟨0, by decide, 0, by decide,
      fun e => absurd (congrArg (·.1.1.f.nf0 0) e) (by decide +kernel), by decide +kernel⟩, by simp [Game.Seed, gNone]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl) <;> okay

def y7 : P.Item := (⟨7, xNames.1.f⟩, xNames.2)
attribute [local instance] sameDec in
/-- In the other order the culprit is valid, and the earlier copy is False. -/
theorem out_other : Hyp gNone (on [y7, u1]) u1 y7 ∧ gNone.Repeat u1 y7 ∧ ¬ gNone.Fls (on [y7, u1]) u1 ∧ gNone.Fls (on [y7, u1]) y7 := by
  have h : Hyp gNone (on [y7, u1]) u1 y7 := by
    refine hyp (by game gNone) (by simp) (by simp) ?_ (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl) <;> okay
  have r : gNone.Repeat u1 y7 := .inl ⟨0, by decide, 0, by decide,
    fun e => absurd (congrArg (·.1.1.f.nf0 0) e) (by decide +kernel), by decide +kernel⟩
  have v : ¬ gNone.Fls (on [y7, u1]) u1 := fun c => c.2 (word1.imp fun _ => .inr)
  obtain ⟨_, _, k, w, s⟩ := h.clear
  refine ⟨h, r, v, Or.resolve_left ?_ v⟩
  simpa [Game.Seed, Game.Fault, Game.Word, Game.Name, Game.Departs, Game.Term, gNone] using
    stray_form_outcomes k bind h.ok w s h.mem.1 h.mem.2 h.last h.differ (.inr ⟨.inr (by simp [Game.Name, gNone]), r⟩)

/-- The remaining clauses, as predicates: a closed a shown as a nullifier, a nullifier shown as a, a plan mined twice,
a note shown twice, and an input that stays unspent. -/
theorem clauses :
    Game.Word ⟨[], [], [{ πshut with sd := { f1.sd with a := f1.nf1 0 } }], [], fun _ => none⟩ u1 ∧
    gHalf.Word (⟨8, { f1 with sd := { f1.sd with a := P.name (o0.y 3) } }⟩, q1) ∧
    gPlan.Repeat (xNames.1, { xNames.2 with out := fun _ => opS }) u1 ∧
    gHalf.Repeat (⟨8, { f1 with sd := f0.sd }⟩, { q1 with out := fun _ => opS }) u1 ∧
    (gO 9).Departs (on [xNames]) xNames := by
  have ne : ∀ x : P.Item, x.1.f.nf0 0 ≠ f1.nf0 0 → x ≠ u1 := fun x h e => h (by rw [e]; rfl)
  refine ⟨.inl ⟨_, List.mem_cons_self, rfl, .inr ⟨1, 0, ⟨by decide, by decide⟩, by decide +kernel⟩⟩,
    .inr (.inr (.inl ⟨o0.y 3, .inl ⟨Nhalf, List.mem_cons_self, 3, by decide, by decide +kernel⟩, by decide +kernel⟩)),
    .inr (.inl ⟨ne _ (by decide +kernel), _, List.mem_cons_self, rfl, rfl⟩),
    .inr (.inr ⟨Nhalf, List.mem_cons_self, 1, 1, fun e => absurd (congrArg (·.1.1.f.sd.vbal) e) (by decide),
      ⟨0, 1, by decide, ⟨by decide, by decide⟩, by decide +kernel⟩, ⟨0, 1, by decide, ⟨by decide, by decide⟩, by decide +kernel⟩⟩),
    _, List.mem_cons_self, _, rfl, by decide +kernel, .inr (.inr (.inr (.inr ⟨1, by decide, N0, rfl, .inr ⟨o0, 0, rfl,
      0, by decide +kernel, fun f _ h => (by decide +kernel : ∀ f < 4, o0.nf f ∉ F (on [xNames]).ch f) f h⟩⟩)))⟩

/-! A simulated release of a closed plan: its ports are no pins, and it spends the leaf of u0 under planted terms. -/
def Nsim : P.Note := ⟨o0.op, o0.a, o0.j, fun f => z (200 + f % 4), .shut⟩
def qS : P.Ports := ⟨fun i => z (if i = 1 then 201 else 210), fun i => z (if i = 1 then 202 else 210), B0, fun _ => opS, 0, fun _ => 0, 0⟩
def aS : ℕ := P.bits (hh (.na B0 opS.ow 1 none 2))
def fS : P.Form := ⟨{ f1.sd with outs := [P.com opS aS 1], a := aS }, 6, 1, P.com opS aS 0,
  fun i => P.name (qS.y0 i), fun i => P.name (qS.y1 i)⟩
def uS : P.Item := (⟨8, fS⟩, qS)
def πS : P.Gp := ⟨0, fS.sd, B0, opS.ow, 1, fun i => if i = 1 then some Nsim else none, fun _ _ => z 210, none⟩
def gS (released : Bool) : P.Game := ⟨[z 200, z 201, z 202, z 203, z 210], [Nsim], [πS], [(opS, aS, 0), (opS, aS, 1)],
  fun u => if released ∧ u.1.t = 8 then some πS else none⟩
/-- As a release it is no fault. The same transaction without the release is one. -/
theorem closed_release (g : Bool) : Hyp (gS g) (on [uS]) uS uS ∧ ¬ (gS g).Seed ∧ πS.opn = none ∧
    if g then (gS g).rel uS = some πS else (gS g).Fault (on [uS]) uS := by
  have ins : ∀ {i n}, πS.ins i = some n → i = 1 ∧ n = Nsim := fun h => by
    simp only [πS] at h; split_ifs at h with e; exact ⟨e, (Option.some.inj h).symm⟩
  refine ⟨hyp ?_ (by simp) (by simp) (fun u hu => List.mem_singleton.mp hu ▸ by okay) (by cases g <;> decide +kernel), ?_, rfl, ?_⟩
  · game gS
    · exact fun _ f => (by decide : ∀ r < 4, z (200 + r) ∈ [z 200, z 201, z 202, z 203, z 210]) _ (Nat.mod_lt _ (by decide))
    · nofun
    · nofun
    · rfl
    · exact fun _ _ e => (ins e).2
    · exact fun _ _ _ => by simp [Game.Pl, πS]
    · nofun
    · intro u hu π e
      split_ifs at e with c
      cases e
      obtain rfl : u = uS := by
        simp only [on, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        exacts [absurd c.2 (by decide), rfl]
      refine ⟨rfl, rfl, fun i _ n e => ?_, fun h => absurd (h 1 (by decide)) (by simp [πS]), fun i ⟨d, f, hf, s, e⟩ => ?_⟩
      · obtain ⟨rfl, rfl⟩ := ins e
        exact ⟨(u0, 0), mem_leaves.mpr ⟨List.mem_cons_self, by decide⟩, by decide, by decide +kernel, by decide +kernel,
          fun _ => by decide +kernel, by decide, fun g _ h => (by decide +kernel : ∀ g < 1, P.name (Nsim.y g) ∉ F (on [uS]).ch g) g h⟩
      · rw [(by decide +kernel : ∀ d ≤ 1, ∀ i < 2, ∀ f < 4, uS.1.f.nf d i = P.name (Nsim.y f) → i = 1) d s.2 i s.1 f hf e]; rfl
  · rintro (⟨π, h, -, θ, q⟩ | ⟨t, h, r, q⟩)
    · obtain rfl := List.mem_singleton.mp h; exact odd θ q
    · simp only [gS, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> exact odd r q
  · cases g
    · exact ⟨rfl, .inl (.inl ⟨πS, List.mem_cons_self, rfl, .inl rfl⟩)⟩
    · rfl
end BindingLedger.Toy
#print axioms BindingLedger.Toy.out_r5
#print axioms BindingLedger.Toy.out_r6
#print axioms BindingLedger.Toy.out_dummy
#print axioms BindingLedger.Toy.out_seed
#print axioms BindingLedger.Toy.out_forge
#print axioms BindingLedger.Toy.out_ref
#print axioms BindingLedger.Toy.out_other
#print axioms BindingLedger.Toy.out_departs
#print axioms BindingLedger.Toy.out_repeat
#print axioms BindingLedger.Toy.clauses
#print axioms BindingLedger.Toy.closed_release
