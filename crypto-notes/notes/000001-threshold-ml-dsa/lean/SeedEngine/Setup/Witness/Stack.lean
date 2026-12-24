import SeedEngine.Setup.Proof.Stored
import SeedEngine.Setup.Proof.HonestWired
import SeedEngine.Setup.Witness.Small
/-! # Witness: a run for pair keys on the empty family, and a set-up on the keys that it stores -/
noncomputable section
namespace SeedEngine.Setup.Witness.Stack
open Finset Classical Common Setting Proof Proof.Net
open Function hiding eval
open Proof.Stored (Draws seen one floorU byReads Still kept_iff low_look one_low one_up mean_ideal empty tables)

variable (G : Setting)

/-- The setting of runs for pair keys: the parties and terms of `G`, no set with a member, and the labels of `G` as further labels. -/
@[reducible] def pairs : Setting :=
  { G with
    S := Unit, sets := inferInstance, sets' := inferInstance, rank := inferInstance, members := fun _ _ => ∅
    maker := fun τ _ => G.maker τ (Classical.arbitrary _), next := fun τ _ => G.next τ (Classical.arbitrary _)
    X := G.Label, other := inferInstance, Out := Label.Ans G, out := Label.fin G, out' := Label.some G
    hashKey := fun z => z.2.1 }

/-- Each setting stands on such runs. -/
def stack : Stack (pairs G) G := ⟨.refl _, fun _ => .rfl, .refl _, fun _ => .refl _⟩

/-- **The premises on two levels can be met.** Under each setting lies one with the empty family, which meets the premise on
families, and the two form a stack. -/
theorem exists_stack : ∃ P : Setting, P.Ok ∧ (∀ τ U, P.members τ U = ∅) ∧ Nonempty (Stack P G) :=
  ⟨pairs G, fun _ _ => ⟨empty_subset _, fun h => (not_nonempty_empty h).elim⟩, fun _ _ => rfl, ⟨stack G⟩⟩

/-- The environment calls the ideal step for pair keys itself: it starts runs, and it plays the adversary. -/
abbrev Direct := (G.Id × G.H × G.Terms) ⊕ (pairs G).Adv
/-- The simulator that hands these calls on. -/
@[reducible] def passes : (pairs G).Simulator (Direct G) fun _ => Unit :=
  ⟨Unit, .pure (), fun | .inl _, _ => pure ((), ()) | .inr a, _ => .ask a fun _ => .ret ((), ())⟩

variable {G} (τ : G.Terms) (run : G.H → G.Id) (n : G.Dg)

/-- One message for each holder to the lower level. -/
def tell (f : G.H → Direct G) : Double (pairs G) G (Direct G) (fun _ => Unit) (G.H → Option Unit) :=
  atHolders τ fun j => some <$> .ask (.inl (.inl (f j))) .ret

/-- All holders start a run for pair keys, join the name `n` and store. Then an honest coordinator runs a set-up, in which each holder
reads the keys of its stored run. -/
def both : Double (pairs G) G (Direct G) (fun _ => Unit) (G.H → Option G.Result) := do
  let _ ← tell τ fun j => .inl (run j, j, τ)
  let _ ← tell τ fun j => .inr (.join (run j) n)
  let _ ← tell τ fun j => .inr (.store (run j) 0 (Classical.arbitrary _))
  (relay τ run fun j _ => run j).via fun c => .ask (.inr c) .ret

variable {τ run n} (u : Draws (pairs G))

/-- The state of both levels. -/
abbrev St (G : Setting) := (G.Id → Option G.Head) × G.State (Option (G.Id × G.H)) × Unit × (pairs G).Func
/-- Below the code between the levels. -/
abbrev base := one (stack G) Sum.getLeft? (passes G) u
/-- Both levels on a fixed table. -/
abbrev host := under (base u) (floorU (stack G))

/-- The call of the ideal step that a message makes. -/
def direct : Direct G → (pairs G).Both
  | .inl x => .inl (.start x.1 x.2.1 x.2.2)
  | .inr a => .inr a

/-- The state of the ideal step after a message. -/
def after (c : Direct G) (F : (pairs G).Func) : (pairs G).Func := 
  (Hop.eval (fun z => @Classical.arbitrary _ (Stored.Draw.some z)) (step (direct c) F)).2

theorem front_eq (c : Direct G) (F : (pairs G).Func) :
    (front Sum.getLeft? (passes G) (.inl c) ()).serve step F = pure (((), ()), after c F) := by
  rcases c with c | _ | _ <;> rfl

theorem message {P G : Setting} (T : Stack P G) {B : Type} {RB : B → Type} (opens) (S : P.Simulator B RB) (u c t s st) :
    under (one T opens S u) (floorU T) (.inl (.inl c)) (t, s, st) =
      (Stored.low opens S u (.inl c) st).map fun r => (r.1, t, s, r.2) := by
  simp only [under, floorU, floor, lawWith_map, Stored.lawWith_one, one_low, PMF.map_comp]; rfl

theorem low_eq (c : Direct G) (F : (pairs G).Func) :
    Stored.low Sum.getLeft? (passes G) u (.inl c) ((), F) = .pure ((), (), after c F) :=
  (congrArg (fun p => (fixed u p).map _) (front_eq c F)).trans (PMF.pure_map _ _)

theorem told (c : Direct G) (x : St G) {P : Option Unit → St G → Prop} (k : P (some ()) (x.1, x.2.1, (), after c x.2.2.2)) :
    Sure (host u) (some <$> .ask (.inl (.inl c)) .ret) x P := fun r hr => by
  obtain ⟨t, s, ⟨⟩, F⟩ := x
  have e := message (stack G) Sum.getLeft? (passes G) u c t s ((), F)
  rw [low_eq, PMF.pure_map] at e
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  cases (PMF.mem_support_pure_iff _ _).1 (((Stored.lawWith_one ..).trans e) ▸ hy)
  exact k

theorem read_eq {P G : Setting} (T : Stack P G) (u) {F : P.Func} {m h k t l} (z : G.Plain) (e : F.kept m = some (h, k, t))
    (a : T.same l ∈ (P.holders h.terms).erase h.party) (b : T.same l ∉ P.corrupt) :
    byReads T u F (some (m, l), z) = T.answer z.label (u (.inr (h.name, s(h.party, T.same l), T.label z.label))) := by
  simp only [byReads, Option.elim, seen, e, Option.bind_some, if_pos a, if_neg b, Option.map_some, Option.getD_some]

theorem above (c : G.Call (Option (G.Id × G.H))) (s st) : Sure (base u) (.ask (.inr c) .ret) (s, st) fun a y =>
    y.2 = st ∧ ∃ W, Move (byReads (stack G) u st.2) s c a y.1 W := Sure.ask fun r hr => by
  rw [show base u (.inr c) (s, st) = _ from one_up _ _ _ u c s st, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  exact ⟨rfl, fixed_move hy⟩

theorem deal_eq {t : G.Id → Option G.Head} {m h} (e : t m = some h) (runs s st) :
    let kept (l : G.H) := if l ∈ (G.holders h.terms).erase h.party then seen u st.2 (.result (runs l)) else none
    lawWith (base u) (floorU (stack G) (.inr (.inl (.deal m runs))) t) (s, st) = lawWith (base u)
      (if ∀ l ∈ (G.holders h.terms).erase h.party, ∃ a ∈ kept l, a.party = h.party ∧ l ∈ G.holders a.terms then
        (·, t) <$> .ask (.inr (.inl (.deal m fun l => (kept l).elim (Classical.arbitrary _) fun _ => some (runs l, l)))) .ret
      else pure (none, t)) (s, st) := by
  intro kept
  simp only [floorU, floor, e]
  rw [(Still.eachOf (v := kept) fun l => ?_).seq]
  · refine (apply_ite (lawWith (base u) · (s, st)) ..).trans ((if_congr .rfl ?_ rfl).trans (apply_ite (lawWith (base u) · (s, st)) ..).symm)
    exact (Still.eachOf fun l => by cases kept l <;> exact Still.pure _).seq _
  · simp only [kept]
    split_ifs
    exacts [Still.ask ((one_low _ _ _ u _ s st).trans (by rw [low_look, PMF.pure_map]; rfl)) id, Still.pure _]

theorem keeps (c : G.Call G.Id) (x : St G) : ∀ r ∈ (host u (.inr c) x).support, r.2.2.2 = x.2.2 := by
  have k : Sure (host u) (.ask (.inr c) .ret) x fun _ y => y.2.2 = x.2.2 := by
    refine Sure.under ?_
    rcases c with (⟨m, i, τ⟩ | ⟨m, salts⟩ | ⟨m, runs⟩ | ⟨m, got⟩ | ⟨m, macs⟩) | c
    case inl.deal =>
      cases e : x.1 m with
      | none => simp only [floorU, floor, e]; exact .pure rfl
      | some h =>
        unfold Sure
        rw [show x.2 = (x.2.1, x.2.2) from rfl, deal_eq u e]
        split_ifs
        · exact Sure.map (P := fun _ (y : _ × Unit × (pairs G).Func) => y.2 = x.2.2) ((above u _ _ _).mono fun _ _ k => k.1)
        · exact Sure.pure (P := fun _ (y : _ × Unit × (pairs G).Func) => y.2 = x.2.2) rfl
    all_goals exact Sure.map ((above u _ _ _).mono fun _ _ k => k.1)
  exact fun r hr => k r ((lawWith_call (host u) _ x).symm ▸ hr)

/-- The set-up stores, once all holders have stored their pair keys under one name. -/
theorem upper_sure (ok : G.Ok) (hon : ∀ j ∈ G.holders τ, j ∉ G.corrupt) (inj : Set.InjOn run (G.holders τ)) {F : (pairs G).Func} {k t₀ t}
    (hF : ∀ j ∈ G.holders τ, F.kept (run j) = some (⟨j, τ, n⟩, k, t₀)) :
    Sure (host u) ((relay τ run fun j _ => run j).via fun c => .ask (.inr c) .ret) (t, blank G _, (), F) fun v _ => AllStored τ v := by
  let g := byReads (stack G) u F
  let h₁ (c : G.Call G.Id) (x : St G) := host u (.inr c) (x.1, x.2.1, (), F)
  unfold Sure
  rw [lawWith_via, lawWith_congr (h' := h₁) (Inv := fun x => x.2.2 = ((), F))
    (fun c x e => by rw [Stored.lawWith_one]; exact congrArg _ (Prod.ext rfl (Prod.ext rfl e)))
    (fun c x e r hr => (keeps u c x r (Stored.lawWith_one (host u) _ x ▸ hr)).trans e) _ rfl]
  change Sure h₁ _ _ fun v _ => AllStored τ v
  have lift {c : G.Call G.Id} {x : St G} {P} (a : Sure (base u) (floorU (stack G) (.inr c) x.1) (x.2.1, (), F) fun r s => P r.1 (r.2, s)) :
      Sure h₁ (.ask c .ret) x P := .ask fun r hr => by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact a y hy
  have pass (c : G.Call (Option (G.Id × G.H))) (x : St G) : Sure (base u) ((·, x.1) <$> .ask (.inr c) .ret) (x.2.1, (), F)
      fun r s => ∃ W, Move g x.2.1 c r.1 s.1 W := Sure.map ((above u _ _ _).mono fun _ _ k => k.2)
  refine (start_sure (h := h₁) (g := g) (fun x : St G => x.2.1) hon inj (s := (t, blank G _, (), F))
    (fun j x => lift (c := .inl (.start (run j) j τ)) (x := x) (pass (.inl (.start (run j) j τ)) x)) rfl).bind fun salts s₁ k₁ => ?_
  set y := fun l => (salts l).getD (Classical.arbitrary _)
  refine (Sure.holders (view := fun j (x : St G) => (x.1 (run j), x.2.1 (run j))) (Pre := fun j v => v.2 = .salted j τ (y j))
    (Post := fun j _ v => v = (some ⟨j, τ, G.hashName (naming τ y)⟩, .named j (naming τ y)))
    (fun j hj x e => lift (Sure.map ((above u _ _ _).mono fun a s' ⟨_, _, mv⟩ => ?name))) k₁).bind fun _ s₂ k₂ => ?_
  case name =>
    obtain ⟨rfl, b⟩ := move_of_name mv e
    refine ⟨by simp only [b, update_self, Option.some_or], fun l hl ne => ?_⟩
    have : run l ≠ run j := fun c => ne (inj hl hj c)
    simp only [b, update_of_ne this]
  let links (j l : G.H) : Option (G.Id × G.H) := if l ∈ (G.holders τ).erase j then some (run j, l) else Classical.arbitrary _
  refine (Sure.holders (view := fun j (x : St G) => (x.1 (run j), x.2.1 (run j)))
    (Pre := fun j v => v = (some ⟨j, τ, G.hashName (naming τ y)⟩, .named j (naming τ y)))
    (Post := fun j a v => a = some (padded g (dealtAt g (naming τ y) links j)) ∧ v.2 = .dealt (dealtAt g (naming τ y) links j))
    (fun j hj x e => lift ?deal) k₂).bind fun sent s₃ k₃ => ?_
  case deal =>
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    unfold Sure
    rw [deal_eq u e₁, if_pos fun l hl => by simp only [if_pos hl, seen, hF j hj]; exact ⟨_, rfl, rfl, (mem_erase.1 hl).2⟩]
    rintro r hr
    obtain ⟨⟨a, s'⟩, hx, rfl⟩ := mem_lawWith_map.1 hr
    obtain ⟨-, _, mv⟩ := above u _ _ _ _ hx
    dsimp only at mv ⊢
    have : (fun l => (if l ∈ (G.holders τ).erase j then seen u F (.result (run j)) else none).elim (Classical.arbitrary _)
        fun _ => some (run j, l)) = links j := by
      funext l; simp only [links, seen, hF j hj]; split_ifs <;> rfl
    obtain ⟨rfl, b⟩ := move_of_deal (this ▸ mv) e₂
    refine ⟨⟨rfl, by rw [b, update_self]⟩, fun l hl ne => ?_⟩
    have : run l ≠ run j := fun c => ne (inj hl hj c)
    simp only [b, update_of_ne this]
  refine relayEnd_sure (x := naming τ y) (h := h₁) (g := g) (fun x : St G => x.2.1) ok (fun j hj l hl ne _ _ w => ?_) inj
    (fun m v x => lift (c := .inl (.echo m v)) (x := x) (pass (.inl (.echo m v)) x))
    (fun m v x => lift (c := .inl (.finish m v)) (x := x) (pass (.inl (.finish m v)) x))
    (fun m x => lift (c := .inr (.result m)) (x := x) (pass (.inr (.result m)) x)) k₃
  have val (j l) (hj : j ∈ G.holders τ) (hl : l ∈ G.holders τ) (ne : j ≠ l) (c) : Proof.get g ⟨j, naming τ y, links j, c⟩ l w =
      u (.inr (n, s(j, l), Plain.label (naming τ y, s(j, l), .inl w))) := by
    have a : l ∈ (G.holders τ).erase j := mem_erase.2 ⟨ne.symm, hl⟩
    have b : links j l = some (run j, l) := if_pos a
    exact (congrArg (fun x => @id G.K (g (x, naming τ y, s(j, l), .inl w))) b).trans (read_eq (stack G) u _ (hF j hj) a (hon l hl))
  have v (a a' : Sym2 G.H) (e : a = a') : (u (.inr (n, a, Plain.label (naming τ y, a, .inl w))) : G.K) =
    u (.inr (n, a', Plain.label (naming τ y, a', .inl w))) := by subst e; rfl
  exact (val j l hj hl ne _).trans ((v s(j, l) s(l, j) Sym2.eq_swap).trans (val l j hl hj ne.symm _).symm)

/-- No set-up has begun, nobody has stored, and each run that is open is that of its party. -/
def Only (τ : G.Terms) (run : G.H → G.Id) (x : St G) : Prop := x.2.1 = blank G _ ∧ (∀ m, ¬ x.2.2.2.stored m) ∧
  ∀ m i τ', x.2.2.2.opened m = some (i, τ') → τ' = τ ∧ m = run i
/-- No set-up has begun, and all holders have joined the name. -/
def All (τ : G.Terms) (run : G.H → G.Id) (n : G.Dg) (x : St G) : Prop :=
  x.2.1 = blank G _ ∧ (∀ m, x.2.2.2.stored m → (x.2.2.2.named n).isSome) ∧
    ∀ l ∈ G.holders τ, x.2.2.2.opened (run l) = some (l, τ) ∧ x.2.2.2.name (run l) = some n

section Lower
variable (hon : ∀ j ∈ G.holders τ, j ∉ G.corrupt) (inj : Set.InjOn run (G.holders τ)) {x : St G}
include inj
theorem apart {j l} (hj : j ∈ G.holders τ) (hl : l ∈ G.holders τ) (c : l ≠ j) : run l ≠ run j := fun d => c (inj hl hj d)

include hon in
theorem opens_sure (h : ∀ j ∈ G.holders τ, x.2.2.2.opened (run j) = none ∧ Only τ run x ∧ ∀ m, x.2.2.2.name m = none) :
    Sure (host u) (tell τ fun j => .inl (run j, j, τ)) x fun _ x =>
      ∀ j ∈ G.holders τ, x.2.2.2.opened (run j) = some (j, τ) ∧ Only τ run x ∧ ∀ m, x.2.2.2.name m = none := by
  refine Sure.holders (view := fun j (x : St G) => (x.2.2.2.opened (run j), Only τ run x ∧ ∀ m, x.2.2.2.name m = none))
    (Pre := fun _ v => v.1 = none ∧ v.2) (Post := fun j _ v => v.1 = some (j, τ) ∧ v.2)
    (fun j hj x e => told u (.inl (run j, j, τ)) x ?_) h
  rw [show after (.inl (run j, j, τ)) x.2.2.2 = { x.2.2.2 with opened := update x.2.2.2.opened (run j) (some (j, τ)) } from
    if_pos ⟨e.1, hon j hj, hj⟩]
  refine (fun a => ⟨⟨by simp, a⟩, fun l hl c => Prod.ext (by simp [apart inj hj hl c]) (propext (iff_of_true a e.2))⟩)
    ⟨⟨e.2.1.1, e.2.1.2.1, fun m i τ' d => ?_⟩, e.2.2⟩
  by_cases c : m = run j
  · subst c
    obtain ⟨rfl, rfl⟩ : j = i ∧ τ = τ' := by simpa using d
    exact ⟨rfl, rfl⟩
  · exact e.2.1.2.2 m i τ' (by simpa [c] using d)

theorem joins_sure (h : ∀ j ∈ G.holders τ, x.2.2.2.name (run j) = none ∧ Only τ run x ∧
      ∀ l ∈ G.holders τ, x.2.2.2.opened (run l) = some (l, τ)) :
    Sure (host u) (tell τ fun j => .inr (.join (run j) n)) x fun _ x => ∀ j ∈ G.holders τ,
      x.2.2.2.name (run j) = some n ∧ Only τ run x ∧ ∀ l ∈ G.holders τ, x.2.2.2.opened (run l) = some (l, τ) := by
  refine Sure.holders
    (view := fun j (x : St G) => (x.2.2.2.name (run j), Only τ run x ∧ ∀ l ∈ G.holders τ, x.2.2.2.opened (run l) = some (l, τ)))
    (Pre := fun _ v => v.1 = none ∧ v.2) (Post := fun j _ v => v.1 = some n ∧ v.2)
    (fun j hj x e => told u (.inr (.join (run j) n)) x ?_) h
  rw [show after (.inr (.join (run j) n)) x.2.2.2 = { x.2.2.2 with name := update x.2.2.2.name (run j) (some n) } from
    if_pos ⟨e.1, j, τ, e.2.2 j hj, fun m i τ' a b => ?_⟩]
  · exact ⟨⟨by simp, e.2⟩, fun l hl c => Prod.ext (by simp [apart inj hj hl c]) rfl⟩
  · obtain ⟨c, d⟩ := e.2.1.2.2 m i τ' b
    exact ⟨c, fun q => by rw [d, q, show x.2.2.2.name (run j) = none from e.1] at a; cases a⟩

theorem keeps_sure (h : ∀ j ∈ G.holders τ, All τ run n x) :
    Sure (host u) (tell τ fun j => .inr (.store (run j) 0 (Classical.arbitrary _))) x fun _ x =>
      ∀ j ∈ G.holders τ, x.2.2.2.stored (run j) ∧ All τ run n x := by
  refine Sure.holders (view := fun j (x : St G) => (x.2.2.2.stored (run j), All τ run n x)) (Pre := fun _ v => v.2)
    (Post := fun j _ v => v.1 ∧ v.2) (fun j hj x e => told u (.inr (.store (run j) 0 (Classical.arbitrary _))) x ?_) h
  have : after (.inr (.store (run j) 0 (Classical.arbitrary _))) x.2.2.2 = { x.2.2.2 with
      stored := update x.2.2.2.stored (run j) True
      named := update x.2.2.2.named n (some ((x.2.2.2.named n).getD (0, Classical.arbitrary _))) } := by
    simp only [after, direct, step, Hop.eval_pure, (e.2.2 j hj).1, (e.2.2 j hj).2]
    exact if_pos fun l hl _ => ⟨run l, e.2.2 l hl⟩
  rw [this]
  exact (fun a => ⟨⟨by simp, a⟩, fun l hl c => Prod.ext (by simp [apart inj hj hl c]) (propext (iff_of_true a e))⟩)
    ⟨e.1, fun _ _ => by simp, e.2.2⟩
end Lower

theorem both_sure (ok : G.Ok) (hon : ∀ j ∈ G.holders τ, j ∉ G.corrupt) (inj : Set.InjOn run (G.holders τ)) :
    Sure (host u) (both τ run n) (fun _ => none, blank G _, (), empty _) fun v _ => AllStored τ v := by
  rcases (G.holders τ).eq_empty_or_nonempty with e | ⟨j₀, h₀⟩
  · exact fun _ _ => ⟨n, 0, fun j hj => by simp [e] at hj⟩
  refine (opens_sure u hon inj fun _ _ => ⟨rfl, ⟨rfl, fun _ => id, fun _ _ _ e => by cases e⟩, fun _ => rfl⟩).bind fun _ s₁ k₁ => ?_
  refine (joins_sure u inj fun j hj => ⟨(k₁ j hj).2.2 _, (k₁ j hj).2.1, fun l hl => (k₁ l hl).1⟩).bind fun _ s₂ k₂ => ?_
  refine (keeps_sure u inj fun j hj => ⟨(k₂ j hj).2.1.1, fun m a => ((k₂ j hj).2.1.2.1 m a).elim,
    fun l hl => ⟨(k₂ j hj).2.2 l hl, (k₂ l hl).1⟩⟩).bind fun _ s₃ k₃ => ?_
  obtain ⟨t, s, _, F⟩ := s₃
  obtain ⟨a, rfl, b, c⟩ := k₃ j₀ h₀
  obtain ⟨⟨k, t₀⟩, d⟩ := Option.isSome_iff_exists.1 (b _ a)
  exact upper_sure u ok hon inj fun j hj => kept_iff.2 ⟨(c j hj).1, (c j hj).2, d, (k₃ j hj).1⟩

/-- **Honest runs on two levels store.** Let all holders be honest. They store pair keys in the ideal step, under any name, and
then all store a set-up that reads these keys. -/
theorem stores (ok : G.Ok) (τ : G.Terms) (run : G.H → G.Id) (n : G.Dg) (hon : ∀ j ∈ G.holders τ, j ∉ G.corrupt)
    (inj : Set.InjOn run (G.holders τ)) :
    (idealWith Sum.getLeft? (passes G)).Pr (upper (stack G) (AllStored τ <$> both τ run n)) = 1 := by
  rw [Env.Pr, ← mean_ind_true, mean_ideal, mean_pure, ← ENNReal.toReal_one]
  refine congrArg _ ((mean_congr _ fun u _ => ?_).trans (mean_const _ 1))
  rw [upper, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve, mean_lawWith_map]
  exact (mean_congr _ fun r hr => ind_pos (both_sure u ok hon inj r hr)).trans (mean_const _ 1)

/-- **The same on a small setting.** Three honest holders share one key. They store pair keys in the ideal step, and then all store
this key. -/
theorem stores_small : (idealWith Sum.getLeft? (passes (small ∅ (ZMod 16)))).Pr (upper (stack _)
    (AllStored (G := small ∅ (ZMod 16)) () <$> both (G := small ∅ (ZMod 16)) () Fin.castSucc 0)) = 1 :=
  stores small_ok () _ _ (fun _ _ => notMem_empty _) (Fin.castSucc_injective 3).injOn

/-- Runs for pair keys with one more family of labels, such as those of keys for a signing layer. -/
@[reducible] def wider (G : Setting) : Setting :=
  { pairs G with
    X := G.Label ⊕ G.Dg, other := inferInstance, Out := Two (Label.Ans G) fun _ => G.K
    out := fun | .inl z => Label.fin G z | .inr _ => G.key'
    out' := fun | .inl z => Label.some G z | .inr _ => ⟨(0 : G.K)⟩ }

/-- **A stack can leave labels open:** the lower setting meets the premise, and its further labels are no labels of set-ups. -/
theorem open_labels (G : Setting) : (wider G).Ok ∧ ∃ T : Stack (wider G) G, ∀ d : G.Dg, Sum.inr d ∉ Set.range T.label :=
  ⟨fun _ _ => ⟨empty_subset _, fun h => (not_nonempty_empty h).elim⟩,
    ⟨.refl _, fun _ => .rfl, .inl, fun _ => .refl _⟩, fun _ ⟨_, h⟩ => nomatch h⟩

end SeedEngine.Setup.Witness.Stack
