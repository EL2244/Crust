import Seed.Statement.SessionSeeded
import Seed.Proof.SessionSignedTree
/-! # The game with signatures behind the simulator that expands seeds -/
noncomputable section
namespace Seed.Tree
open Classical Common Finset
variable {Q Q' α β γ : Type} {R : Q → Type} {R' : Q' → Type} {rep : List Q' → (y : Q') → R' y}
/-- After the calls t, the program q gives b and leaves the calls t'. -/
def Yields (rep : List Q' → (y : Q') → R' y) (q : Prog Q' R' β) (t : List Q') (b : β) (t' : List Q') : Prop :=
  ∀ (γ : Type) (f : β → Prog Q' R' γ) g, val rep g (q.bind f) t = val rep g (f b) t'
theorem Yields.pure (b : β) (t : List Q') : Yields rep (pure b) t b t := fun _ _ _ => rfl
theorem Yields.call (x : Q') (t : List Q') : Yields rep (call x) t (rep t x) (x :: t) := fun _ _ _ => rfl
theorem Yields.bind {q : Prog Q' R' β} {f : β → Prog Q' R' γ} {t t' t'' b c} (h : Yields rep q t b t')
    (h' : Yields rep (f b) t' c t'') : Yields rep (q >>= f) t c t'' := fun δ k g => by
  have : (q >>= f).bind k = q.bind fun a => (f a).bind k := bind_assoc q f k
  rw [this, h, h']
theorem val_via (hd : (x : Q) → Prog Q' R' (R x)) (rep' : List Q → (x : Q) → R x) (Rel : List Q → List Q' → Prop)
    (h : ∀ xs t x, Rel xs t → ∃ t', Rel (x :: xs) t' ∧ Yields rep (hd x) t (rep' xs x) t') (g g')
    (hg : ∀ a xs t, Rel xs t → g a t = g' a xs) (p : Prog Q R α) (xs t) (h0 : Rel xs t) :
    val rep g (p.via hd) t = val rep' g' p xs := by
  induction p generalizing xs t with
  | ret a => exact hg a xs t h0
  | draw q k ih => simp only [Prog.via, val, ih _ xs t h0]
  | ask x k ih =>
    obtain ⟨t', h1, h2⟩ := h xs t x h0
    rw [Prog.via, h2, val]
    exact ih _ _ _ h1
end Seed.Tree

set_option linter.unusedSectionVars false
namespace Seed.Session.Real
open Classical Finset Common Seed.Session.Frame
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col Sd Cn EK DK Ct VK : Type} {k : ℕ} {Y α : Type}
  [Fintype VK] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k} {Dg : Type}
  {Ss SK O Rn Sg Gs Lg : Type} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K]
  [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd]
  [Nonempty Sd] [Fintype Cn] [Nonempty Cn] [Fintype Ss] [Nonempty Ss] [Fintype Gs] [Nonempty Gs] [Fintype Lg]
  [Nonempty Lg] (sig : Option (Pr ⊕ P) → Sig Ss VK SK (Msg w Dg O) Rn Sg) (real : Bool) (kem : Kem Sd Cn EK DK Ct K)

variable (y : SDraws w Dg Y Ss)
abbrev fr : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k := withSecrets w y.1.1 (onSeeds kem)
/-- The answer on the state σ. -/
def ansOn (σ : State (fr kem y) Dg) (l : List (P × O)) (x : SCall w Dg O Rn Sg) : x.Reply Y Ss :=
  sReply sig (keysOf sig y.2) (fr kem y) real y.1.2 σ y.2 l
    ((asked sig (keysOf sig y.2) (fr kem y) y.1.2 σ x).map fun r => signWith sig y.2 r.1 r.2) x
abbrev ansAt (σ : State (fr kem y) Dg) (x : SCall w Dg O Rn Sg) : x.Reply Y Ss := ansOn sig real kem y σ [] x
/-- On the state σ, the program q gives b and leaves the state and the outside messages signed. -/
def Still {β : Type} (σ : State (fr kem y) Dg) (q : SProg w Dg Y Ss O Rn Sg β) (b : β) : Prop :=
  ∀ t, sState sig kem y t = σ → ∃ t', (sState sig kem y t' = σ ∧ said t' = said t) ∧
    Tree.Yields (sAnswer sig real kem y) q t b t'
variable {sig real kem y} {σ : State (fr kem y) Dg} {β γ : Type}
theorem Still.pure (b : β) : Still sig real kem y σ (pure b) b := fun t h => ⟨t, ⟨h, rfl⟩, .pure b t⟩
theorem Still.ask (x : SCall w Dg O Rn Sg) (hx : sStep sig (keysOf sig y.2) (fr kem y) y.1.2 σ x = σ)
    (hk : x matches .kem _ | .signSeed _ := by rfl) :
    Still sig real kem y σ (askS x) (ansAt sig real kem y σ x) := fun t h => by
  subst h
  cases x with
  | kem u => exact ⟨.kem u :: t, ⟨hx, rfl⟩, .call _ t⟩
  | signSeed a => exact ⟨.signSeed a :: t, ⟨hx, rfl⟩, Tree.Yields.call (rep := sAnswer sig real kem y) (.signSeed a) t⟩
  | _ => cases hk
theorem Still.bind {q : SProg w Dg Y Ss O Rn Sg β} {f : β → SProg w Dg Y Ss O Rn Sg γ} {b c}
    (h : Still sig real kem y σ q b) (h' : Still sig real kem y σ (f b) c) : Still sig real kem y σ (q >>= f) c :=
  fun t e => let ⟨t1, e1, a⟩ := h t e; let ⟨t2, e2, a'⟩ := h' t1 e1.1; ⟨t2, ⟨e2.1, e2.2.trans e1.2⟩, a.bind a'⟩
theorem Still.map {q : SProg w Dg Y Ss O Rn Sg β} {b} (f : β → γ) (h : Still sig real kem y σ q b) :
    Still sig real kem y σ (f <$> q) (f b) := h.bind (.pure _)
/-- The holder has been read, by the sets of exposed processes and corrupt parties. -/
def HolderIn (X : Finset Pr) (C : Finset P) : Pr ⊕ P → Prop | .inl π => π ∈ X | .inr a => a ∈ C
def shownBy (X : Finset Pr) (C : Finset P) (a : Option (Pr ⊕ P)) (v : β) (f : Pr ⊕ P → β) : β :=
  (a.map fun a => if HolderIn X C a then f a else v).getD v
theorem read_iff (a : Pr ⊕ P) : Read (fr kem y) σ.book a ↔ HolderIn σ.book.exposed σ.book.corrupt a := by
  cases a <;> rfl
theorem Still.ifRead {a : Option (Pr ⊕ P)} {v : β} {q : Pr ⊕ P → Ss → SProg w Dg Y Ss O Rn Sg (Option β)}
    {f : Pr ⊕ P → β} (h : ∀ b ∈ a, Read (fr kem y) σ.book b → Still sig real kem y σ (q b (y.2 b)) (some (f b))) :
    Still sig real kem y σ (ifRead a v q) (shownBy σ.book.exposed σ.book.corrupt a v f) := by
  cases a with
  | none => exact .pure _
  | some b =>
    refine (Still.ask (.signSeed b) rfl).bind ?_
    by_cases hb : Read (fr kem y) σ.book b
    · rw [show ansAt sig real kem y σ (.signSeed b) = some (y.2 b) from if_pos hb,
        show shownBy σ.book.exposed σ.book.corrupt (some b) v f = f b from if_pos ((read_iff b).1 hb)]
      exact (h b rfl hb).map (·.getD v)
    · rw [show ansAt sig real kem y σ (.signSeed b) = none from if_neg hb,
        show shownBy σ.book.exposed σ.book.corrupt (some b) v f = v from if_neg (mt (read_iff b).2 hb)]
      exact .pure _
theorem owner_exposed {r : w.τ.Run} {i : F} {π : Pr} {X : Finset Pr} (h : ownerAt r i = some π) (hπ : π ∈ X) :
    i ∈ (fr kem y).exposedIn X r := by
  obtain ⟨hi, h⟩ := Option.ite_none_right_eq_some.1 h
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
  refine mem_filter.2 ⟨hi, x, hx, fun ⟨ρ, a, _, _, e⟩ => a ?_⟩
  rw [e] at h
  cases h
  exact hπ

variable (sig real kem)
/-- The exposed processes and the corrupt parties after a path. -/
def exAfter (y : SDraws w Dg Y Ss) (xs : List (XCall w Dg O Rn Sg Gs Lg)) : Finset Pr :=
  (sState sig kem y (xs.filterMap XCall.signed?)).book.exposed
def coAfter (y : SDraws w Dg Y Ss) (xs : List (XCall w Dg O Rn Sg Gs Lg)) : Finset P :=
  (sState sig kem y (xs.filterMap XCall.signed?)).book.corrupt
/-- The answers of the game behind the simulator. -/
def simRep (z : XDraws w Dg Y Ss Gs Lg) (xs : List (XCall w Dg O Rn Sg Gs Lg)) :
    (x : XCall w Dg O Rn Sg Gs Lg) → x.Reply Y Ss :=
  let X := exAfter sig kem z.1 xs; let C := coAfter sig kem z.1 xs
  fun | .signed x => sAnswer sig real kem z.1 (xs.filterMap XCall.signed?) x
      | .pre s i u => shownBy X C ((anyOf fun π => w.attempt π = s ∧ w.point π = i ∧ z.2.1 π = u).map .inl)
          (z.2.2.2.pre s i u) fun a => (z.1.1.1.1 a, z.1.2 a)
      | .lasting u => shownBy X C ((anyOf fun a => z.2.2.1 a = u).map .inr) (z.2.2.2.lasting u) fun a =>
          (z.1.1.1.1 a, (a.getRight?.map z.1.1.1.2.1).getD (z.2.2.2.lasting u).2)
      | .coins r i u j t => shownBy X C (((ownerAt r i).filter (z.2.1 · = u)).map .inl) ((z.2.2.2.post r i u).1 j t)
          fun _ => z.1.1.1.2.2 r i j t
      | .part r i u => shownBy X C (((ownerAt r i).filter (z.2.1 · = u)).map .inl) (z.2.2.2.post r i u).2
          fun _ => (z.1.1.2.part r i, z.1.1.2.blind r i)
      | .processSeed π => shownBy X C (some (.inl π)) none fun _ => some (z.2.1 π)
      | .longTerm a => shownBy X C (some (.inr a)) none fun _ => some (z.2.2.1 a)

theorem host_yields (z : XDraws w Dg Y Ss Gs Lg) (xs : List (XCall w Dg O Rn Sg Gs Lg)) (t) (x)
    (h : sState sig kem z.1 t = sState sig kem z.1 (xs.filterMap XCall.signed?))
    (hs : said t = said (xs.filterMap XCall.signed?)) :
    ∃ t', (sState sig kem z.1 t' = sState sig kem z.1 ((x :: xs).filterMap XCall.signed?) ∧
        said t' = said ((x :: xs).filterMap XCall.signed?)) ∧
      Tree.Yields (sAnswer sig real kem z.1) (seededHost z.2.1 z.2.2.1 z.2.2.2 x) t
        (simRep sig real kem z xs x) t' := by
  rw [show said ((x :: xs).filterMap XCall.signed?) = said ((x.signed?).toList ++ t) by
    cases x <;> simp only [List.filterMap_cons, XCall.signed?, Option.toList, List.nil_append, hs]
    simp only [said, List.cons_append, List.nil_append, List.filterMap_cons] at hs ⊢
    rw [hs]]
  have seed : ∀ {σ : State (fr kem z.1) Dg} (a), Read (fr kem z.1) σ.book a →
      Still sig real kem z.1 σ (askS (.kem (.keySeed a))) (some (some (z.1.1.1.1 a))) := fun {σ} a ha => by
    have := Still.ask (sig := sig) (real := real) (σ := σ) (.kem (.keySeed a)) rfl
    rwa [show ansAt sig real kem z.1 σ (.kem (.keySeed a)) = some (some (z.1.1.1.1 a)) from
      (if_neg id).trans (congrArg some (if_pos ha))] at this
  have own : ∀ {r i u} (b : Pr ⊕ P), b ∈ ((ownerAt (w := w) r i).filter (z.2.1 · = u)).map Sum.inl →
      ∀ {σ : State (fr kem z.1) Dg}, Read (fr kem z.1) σ.book b → i ∈ (fr kem z.1).exposedIn σ.book.exposed r :=
    fun b hb σ ha => by
      obtain ⟨π, e, rfl⟩ := Option.map_eq_some_iff.1 hb
      exact owner_exposed (Option.filter_eq_some_iff.1 e).1 ha
  cases x with
  | signed x =>
    refine ⟨x :: t, ⟨?_, rfl⟩, ?_⟩
    · exact congrArg (sStep sig _ _ _ · x) h
    · have := Tree.Yields.call (rep := sAnswer sig real kem z.1) x t
      rwa [show sAnswer sig real kem z.1 t x = sAnswer sig real kem z.1 (xs.filterMap XCall.signed?) x from
        congrArg₂ (ansOn sig real kem z.1 · · x) h hs] at this
  | pre s i u => exact Still.ifRead (fun b _ hb => (seed b hb).map _) t h
  | lasting u =>
    refine Still.ifRead (fun b e hb => (seed b hb).bind ?_) t h
    obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 e
    refine Still.bind (b := some (some (z.1.1.1.2.1 a))) ?_ (.pure _)
    have := Still.ask (sig := sig) (real := real) (σ := sState sig kem z.1 (xs.filterMap XCall.signed?))
      (.kem (.lasting a)) rfl
    rwa [show ansAt sig real kem z.1 (sState sig kem z.1 (xs.filterMap XCall.signed?)) (.kem (.lasting a)) =
      some (some (z.1.1.1.2.1 a)) from
      (if_neg id).trans (congrArg some (if_pos hb))] at this
  | coins r i u j b =>
    refine Still.ifRead (fun a e ha => ?_) t h
    have := (Still.ask (sig := sig) (real := real) (σ := sState sig kem z.1 (xs.filterMap XCall.signed?))
      (.kem (.kemCoins r i j b)) rfl).map Option.join
    rwa [show ansAt sig real kem z.1 (sState sig kem z.1 (xs.filterMap XCall.signed?)) (.kem (.kemCoins r i j b)) =
      some (some (z.1.1.1.2.2 r i j b)) from
      (if_neg id).trans (congrArg some (if_pos (own a e ha)))] at this
  | part r i u =>
    refine Still.ifRead (fun a e ha => ?_) t h
    have := (Still.ask (sig := sig) (real := real) (σ := sState sig kem z.1 (xs.filterMap XCall.signed?))
      (.kem (.game (.coins r i))) (if_neg id)).map Option.join
    rwa [show ansAt sig real kem z.1 (sState sig kem z.1 (xs.filterMap XCall.signed?)) (.kem (.game (.coins r i))) =
      some (some (z.1.1.2.part r i, z.1.1.2.blind r i)) from
      (if_neg id).trans (congrArg some (if_pos (own a e ha)))] at this
  | processSeed π =>
    exact Still.ifRead (real := real) (β := Option Gs) (a := some (.inl π)) (v := none)
      (q := fun _ _ => pure (some (some (z.2.1 π)))) (f := fun _ => some (z.2.1 π)) (fun _ _ _ => .pure _) t h
  | longTerm a =>
    exact Still.ifRead (real := real) (β := Option Lg) (a := some (.inr a)) (v := none)
      (q := fun _ _ => pure (some (some (z.2.2.1 a)))) (f := fun _ => some (z.2.2.1 a)) (fun _ _ _ => .pure _) t h

theorem signed_eq (𝒜 : XAdversary w Dg Y Ss O Rn Sg Gs Lg α) (E) : sPlay sig real kem (toSigned 𝒜) E =
    (Tree.prob (simRep sig real kem) 𝒜 fun a z xs =>
      E a _ (z.1.1.2.to _) (sState sig kem z.1 (xs.filterMap XCall.signed?))).toReal := by
  refine (Tree.chance_list (sAnswer sig real kem) (toSigned 𝒜)
    fun a y xs => E a _ (y.1.2.to _) (sState sig kem y xs)).trans ?_
  rw [Tree.prob_toReal, Tree.prob_toReal,
    Tree.mean_inst (T := XDraws w Dg Y Ss Gs Lg) _ (instFintypeProd _ _), Tree.mean_prod]
  refine Tree.mean_congr fun y => ?_
  refine (Tree.toReal_unif _ fun _ => ne_top_of_le_ne_top ENNReal.one_ne_top (Tree.val_le_one ..)).trans
    (Tree.mean_congr fun e => congrArg _ ?_)
  exact Tree.val_via _ _ (fun xs t => sState sig kem y t = sState sig kem y (xs.filterMap XCall.signed?) ∧
      said t = said (xs.filterMap XCall.signed?))
    (fun xs t x h => host_yields sig real kem (y, e) xs t x h.1 h.2) _ _ (fun a xs t h => by simp only [h.1]) 𝒜 [] []
    ⟨rfl, rfl⟩
end Seed.Session.Real
