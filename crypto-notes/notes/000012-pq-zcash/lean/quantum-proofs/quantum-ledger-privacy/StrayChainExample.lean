import StrayChain
import FlatLedger.ToyInstances
/-! Non-vacuity of twoSuffice on a toy chain, with a closed plan, a shut note and a planted word. -/
open Classical
namespace FlatLedger.Toy
open Par Par.StrayFormBound Tm
def o0 : P.Opening := A.op n0
def N0 : Note P := ⟨o0.cm, o0.y, .full o0 0⟩
def N1 : Note P := ⟨z 99, fun _ => z 99, .shut⟩
def u1 : Item P := (⟨8, f1⟩, q1)
def π0 : Gp P := ⟨1, { f0.sd with a := P.name (z 99) }, z 99, fun _ => some N1, none⟩
def gameFlat : Game P := ⟨(· = z 99), [N0, N1], [π0], [z 99], fun _ => none⟩
theorem toyFlat : ∃ C C1, Halt gameFlat V C C1 u1.1.t ∧ u1 ∈ V.items ∧ (∃ w, Has V C u1 w) ∧ gameFlat.Fault V u1 := by
  obtain ⟨ws, cl, -, hw, -⟩ := toyA
  obtain ⟨w0, w1, rfl, h1⟩ : ∃ w0 w1, ws = [w0, w1] ∧ Rel (stmt V.ch f1) q1 w1 := by
    cases hw with | cons _ hw => cases hw with | cons h hw => cases hw; exact ⟨_, _, rfl, h.1⟩
  have ho : o0 ∈ V.named := by simp [V, o0]
  have m1 : u1 ∈ V.items := by simp [V, u1]
  have wd : V.wide ⊆ V.all [w0, w1] := List.subset_append_left _ _
  simp only [View.wide, List.append_subset] at wd
  have sh : V.short ⊆ V.short ++ [.nm (z 99), .tx π0.sd] := List.subset_append_left _ _
  simp only [View.short, List.append_subset] at sh
  have two : ∀ {n}, n ∈ gameFlat.notes → n = N0 ∨ n = N1 := fun h => by simpa [gameFlat] using h
  have one : ∀ {π}, π ∈ gameFlat.plans → π = π0 := fun h => List.mem_singleton.mp h
  refine ⟨V.all [w0, w1], V.short ++ [.nm (z 99), .tx π0.sd], ⟨cl, nc _, s1 (by decide +kernel), fun _ _ h => (nomatch h),
    fun u hu => fm sh.1.1 hu, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ h => nomatch h⟩, ?_, ?_⟩, m1,
    ⟨w1, h1, fun c hc => List.mem_append_right _ (List.mem_flatMap.mpr ⟨(⟨8, f1⟩, w1), by simp [V, View.ch], hc⟩),
      fm wd.1.1.1 (List.mem_map_of_mem m1)⟩,
    rfl, .inr (.inl ⟨N0, by simp [gameFlat], 1, ⟨0, 1, by decide, ⟨by decide, by decide⟩, by decide +kernel⟩,
      fun ⟨_, h, _, e, _⟩ => by rw [one h] at e; cases e⟩)⟩
  · intro n hn k f; rcases two hn with rfl | rfl; exacts [(nomatch k), rfl]
  · intro n hn _ _ _ _ _ _ k; rcases two hn with rfl | rfl <;> cases k
  · intro n hn o b k; rcases two hn with rfl | rfl <;> cases k
    exact ⟨rfl, rfl, rfl, fm wd.2 ho, fm wd.1.2 (x := 0) (by simp [V])⟩
  · intro n hn f hf; rcases two hn with rfl | rfl
    · exact fm sh.2 ho (List.mem_map_of_mem (f := fun f => Call.nm (o0.y f)) (List.mem_range.mpr hf))
    · exact List.mem_append_right _ (by simp [N1])
  · intro n hn n' hn' e; rcases two hn with rfl | rfl <;> rcases two hn' with rfl | rfl
    exacts [rfl, (nomatch e), (nomatch e), rfl]
  · intro y hy; obtain rfl := List.mem_singleton.mp hy; exact ⟨rfl, List.mem_append_right _ (by simp)⟩
  · intro π h; rw [one h]; exact ⟨rfl, List.mem_append_right _ (by simp [π0]), List.mem_append_right _ (by simp)⟩
  · intro π h π' h' _; rw [one h, one h']
  · intro π h i n e; rw [one h] at e; cases e; simp [gameFlat]
  · intro π h _; rw [one h]; rfl
  · intro π h d e; rw [one h] at e; cases e
  · have k : ∀ c β, c ∈ notes (pre V.ch u1.1.t) β → β = 0 := fun c β h => by
      obtain ⟨y, hy, rfl, -⟩ := mem_notes.mp h
      obtain ⟨a, lt⟩ := mem_pre.mp hy
      simp only [V, View.ch, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at a
      rcases a with rfl | rfl
      · rfl
      · exact absurd lt (by decide)
    exact fun c β β' h h' => (k c β h).trans (k c β' h').symm
  · simp only [V, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl) <;> decide

/-! Each clause of Fault and Repeat, met by the spend u1 or a small change of it. -/
def gw (Pl : Tm → Prop) (ns : List (Note P)) (ws : List Tm) : Game P := ⟨Pl, ns, [], ws, fun _ => none⟩
def go (cap lm : ℕ) (ow : Tm) : Game P :=
  ⟨fun _ => False, [N0], [⟨0, f1.sd, q1.B, fun i => if i = 1 then some N0 else none, some ⟨63, ow, 4, cap, lm⟩⟩], [], fun _ => none⟩
def other : Item P := (⟨8, { f1 with nf0 := fun i => 300 + i, nf1 := fun i => 310 + i }⟩, q1)
theorem clauses : (gw (fun _ => False) [] [q1.B]).Fault V u1 ∧ (gw (fun _ => False) [] [q1.y1 0]).Fault V u1 ∧
    (gw (· = f1.cm0) [] []).Fault V u1 ∧ (gw (fun _ => False) [⟨z 0, fun _ => q1.B, .shut⟩] []).Word u1 ∧
    (go 0 9 (r1.plan A).ow0).Fault V u1 ∧ (go 2 5 (r1.plan A).ow0).Fault V u1 ∧ (go 2 9 (z 0)).Fault V u1 ∧
    (go 2 9 (r1.plan A).ow0).Fault V other ∧ (gw (fun _ => False) [] []).Repeat other u1 := by
  have d : ∀ {cap lm ow u}, u.1.f.sd = f1.sd → (cap < u.1.f.fee ∨ lm < u.1.f.l ∨ u.1.f.cm0 ≠ P.com ow f1.sd.a 0 (4 - u.1.f.fee) ∨
      ¬ Takes V u 1 N0) → (go cap lm ow).Fault V u := fun e h => ⟨rfl, .inr (.inr ⟨_, List.mem_cons_self, _, rfl, by rw [e],
    .inr (h.imp_right (.imp_right (.imp_right fun t => ⟨1, (by decide : 1 < f1.sd.n), N0, rfl, .inl t⟩)))⟩)⟩
  have w (f : P.Form) (a b) : let g : P.Form := { f with nf0 := a, nf1 := b }; g.sd = f.sd ∧ g.cms[0]? = some f.cm0 ∧ f.cms[0]? = some f.cm0 := ⟨rfl, rfl, rfl⟩
  exact ⟨⟨rfl, .inl (.inl ⟨_, List.mem_cons_self, .inl (by decide +kernel)⟩)⟩,
    ⟨rfl, .inl (.inl ⟨_, List.mem_cons_self, .inr ⟨1, 0, ⟨by decide, by decide⟩, by decide +kernel⟩⟩)⟩,
    ⟨rfl, .inl (.inr (.inl ⟨_, List.mem_cons_self, rfl⟩))⟩,
    .inr (.inr ⟨_, List.mem_cons_self, 0, by decide, by decide +kernel⟩),
    d rfl (.inl (by decide)), d rfl (.inr (.inl (by decide))), d rfl (.inr (.inr (.inl (by decide +kernel)))),
    d (w f1 _ _).1 (.inr (.inr (.inr fun ⟨_, s⟩ => absurd s.n0 (by decide +kernel)))),
    .inl ⟨0, 0, f1.cm0, fun e => absurd (congrArg (·.1.1.f.nf0 0) e) (by decide +kernel), (w f1 (300 + ·) (310 + ·)).2⟩⟩

def gRel : Game P := { go 2 9 (r1.plan A).ow0 with rel := fun u => if u.1.t = 8 then (go 2 9 (r1.plan A).ow0).plans.head? else none }
/-- The same spend as a release of its open plan. -/
theorem toyRelease : ∃ C C1, Halt gRel V C C1 u1.1.t ∧ gRel.rel u1 ≠ none := by
  obtain ⟨C, C1, H, -⟩ := toyFlat
  have n0 : N0 ∈ gameFlat.notes := by simp [gameFlat]
  have ins : ∀ {i n}, (if i = 1 then some N0 else none) = some n → i = 1 ∧ n = N0 := fun h => by
    split_ifs at h with e; exact ⟨e, (Option.some.inj h).symm⟩
  have ti := H.ties u1 (by simp [V, u1])
  refine ⟨C ++ ((r1.plan A).calls ++ [.cm (r1.plan A).ow0 f1.sd.a 0 3, .cm (P.h (.ow 64 (A.pk 1))) f1.sd.a 1 5]), C1,
    ⟨H.cl, nc _, H.ns, fun _ _ h => h, H.ties, ?_, H.D, H.last⟩, by simp [gRel, go, u1]⟩
  constructor <;> simp only [gRel, go, List.mem_singleton, List.not_mem_nil, forall_eq, false_imp_iff, implies_true, reduceCtorEq]
  case shut => nofun
  case half => nofun
  case full =>
    intro o b k
    obtain ⟨a1, a2, a3, a4, a5⟩ := H.ok.full N0 n0 o b k
    exact ⟨a1, a2, a3, List.subset_append_of_subset_left _ a4, List.subset_append_of_subset_left _ a5⟩
  case nm => exact H.ok.nm N0 n0
  case a => exact ⟨by decide +kernel, ti (by simp [tieCalls, u1]), ti (by simp [tieCalls, u1])⟩
  case ins => exact fun _ _ e => (ins e).2
  case opn =>
    rintro _ ⟨⟩
    exact ⟨by decide +kernel, fun x hx => List.mem_append_right _ (List.mem_append_left _ hx),
      fun i n e => ⟨o0, 0, by rw [(ins e).2]; rfl⟩⟩
  case rel =>
    intro u hu π e
    split_ifs at e with k
    cases e
    obtain rfl : u = u1 := by
      simp only [V, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      exacts [absurd k (by decide), rfl]
    refine ⟨rfl, rfl, fun i _ n e => ?_, fun h => absurd (h 1 (by decide)) (by simp), fun i ⟨d, f, hf, s, e⟩ => ?_, fun j x e => .inl ?_⟩
    · obtain ⟨rfl, rfl⟩ := ins e
      exact ⟨0, by decide +kernel, by decide +kernel, fun _ => by decide +kernel,
        fun g _ h => (by decide +kernel : ∀ g < 1, P.name (N0.y g) ∉ F V.ch g) g h⟩
    · rw [(by decide +kernel : ∀ d ≤ 1, ∀ i < 2, ∀ f < 4, nfd u1.1.f d i = P.name (N0.y f) → i = 1) d s.2 i s.1 f hf e]; rfl
    · have c2 : u1.1.f.cms = [P.com (r1.plan A).ow0 f1.sd.a 0 3, P.com (P.h (.ow 64 (A.pk 1))) f1.sd.a 1 5] := by decide +kernel
      rw [c2] at e
      match j, e with
      | 0, rfl => exact ⟨_, _, rfl, by simp⟩
      | 1, rfl => exact ⟨_, _, rfl, by simp⟩
end FlatLedger.Toy
#print axioms FlatLedger.Toy.toyRelease
#print axioms FlatLedger.Toy.clauses
#print axioms FlatLedger.Toy.toyFlat
