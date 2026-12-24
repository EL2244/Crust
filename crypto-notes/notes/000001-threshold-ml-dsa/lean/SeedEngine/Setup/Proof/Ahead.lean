import SeedEngine.Setup.Proof.Goals
import GyreHelped.Links.Proof.Kem
/-! Each slot encapsulates once, so its draw may come at the start. -/
noncomputable section
namespace SeedEngine.Setup.Proof
open Finset Classical Common Common.Hop Setting
open Function hiding eval
open GyreHelped.Links (eachOf Nil Key)
open GyreHelped.Links.Kem (Ask Seeds Client seeds owner opener)
open SeedEngine.Keyed (fetch answering)
open scoped ENNReal
namespace Net

section Once
variable {Q X α β σ : Type} {R : Q → Type} (lk : Q → Option X)

/-- On each path the program asks for no link twice and for none in `S`, and its result meets `P` with the links asked so far. -/
def Once : Prog Q R α → Set X → (α → Set X → Prop) → Prop
  | .ret a, S, P => P a S
  | .draw _ k, S, P => ∀ b, Once (k b) S P
  | .ask c k, S, P => (∀ x, lk c = some x → x ∉ S) ∧ ∀ r, Once (k r) (S ∪ {x | lk c = some x}) P

variable {lk}
theorem Once.mono {p : Prog Q R α} {S P P'} (h : Once lk p S P) (i : ∀ a S, P a S → P' a S) : Once lk p S P' := by
  induction p generalizing S with
  | ret a => exact i _ _ h
  | draw l k ih => exact fun b => ih b (h b)
  | ask c k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Once.bind {p : Prog Q R α} {f : α → Prog Q R β} {S P P'} (h : Once lk p S P) (h' : ∀ a S, P a S → Once lk (f a) S P') :
    Once lk (p >>= f) S P' := by
  induction p generalizing S with
  | ret a => exact h' _ _ h
  | draw l k ih => exact fun b => ih b (h b)
  | ask c k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Once.map {p : Prog Q R α} {f : α → β} {S P} (h : Once lk p S fun a => P (f a)) : Once lk (f <$> p) S P :=
  h.bind fun _ _ k => k
theorem Once.serve {Q' : Type} {R' : Q' → Type} {h : (x : Q') → σ → Prog Q R (R' x × σ)} {Inv : σ → Set X → Prop}
    (hh : ∀ x s S, Inv s S → Once lk (h x s) S fun r => Inv r.2) (p : Prog Q' R' α) {s S} (i : Inv s S) :
    Once lk (p.serve h s) S fun r => Inv r.2 := by
  induction p generalizing s S with
  | ret a => exact i
  | draw l k ih => exact fun b => ih b i
  | ask c k ih => exact (hh c s S i).bind fun r _ j => ih r.1 j
/-- A program that asks for no link. -/
theorem Once.free {p : Prog Q R α} (h : p.Calls (fun c => (lk c).isSome) 0) (S) : Once lk p S fun _ S' => S' = S := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact fun b => ih b (h b)
  | ask c k ih =>
    have e : lk c = none := by simpa using h.1
    refine ⟨by simp [e], fun r => ?_⟩
    simpa [e] using ih r (by simpa using h.2 r)
theorem Once.each {n : ℕ} {f : Fin n → Prog Q R α} {W : Fin n → Set X}
    (h : ∀ i S, Disjoint S (W i) → Once lk (f i) S fun _ S' => S' ⊆ S ∪ W i) (d : Pairwise (Disjoint on W)) {S}
    (s : ∀ i, Disjoint S (W i)) : Once lk (each n f) S fun _ S' => S' ⊆ S ∪ ⋃ i, W i := by
  induction n generalizing S with
  | zero => exact Set.subset_union_left
  | succ n ih =>
    refine (h 0 S (s 0)).bind fun a S₁ k => Once.bind (ih (W := fun i => W (Fin.succ i)) (fun i => h (Fin.succ i))
      (fun i j e => d fun c => e (Fin.succ_injective _ c)) fun i => ?_) fun v S₂ k' => k'.trans ?_
    · exact (Set.disjoint_union_left.2 ⟨s _, d (Fin.succ_ne_zero i).symm⟩).mono_left k
    · exact Set.union_subset (k.trans (Set.union_subset_union_right _ (Set.subset_iUnion W 0)))
        ((Set.iUnion_subset fun i => Set.subset_iUnion W (Fin.succ i)).trans Set.subset_union_right)
theorem Once.eachOf {ι : Type} [Fintype ι] {f : ι → Prog Q R α} {W : ι → Set X}
    (h : ∀ i S, Disjoint S (W i) → Once lk (f i) S fun _ S' => S' ⊆ S ∪ W i) (d : Pairwise (Disjoint on W)) {S}
    (s : ∀ i, Disjoint S (W i)) : Once lk (eachOf f) S fun _ S' => S' ⊆ S ∪ ⋃ i, W i :=
  Once.map ((Once.each (W := fun k => W ((Fintype.equivFin ι).symm k)) (fun _ => h _)
    (fun _ _ e => d fun c => e ((Fintype.equivFin ι).symm.injective c)) fun _ => s _).mono fun _ _ k =>
      k.trans (Set.union_subset_union_right _ (Set.iUnion_subset fun _ => Set.subset_iUnion W _)))
/-- A private random function asks for no link. -/
theorem Once.keeps {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α} {S}
    (h : Once (Sum.elim lk fun _ => none) p S fun _ _ => True) (T) : Once lk (p.serve (keeps ν) T) S fun _ _ => True := by
  induction p generalizing S T with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b) T
  | ask c k ih =>
    rcases c with x | z
    · exact ⟨h.1, fun r => ih r (h.2 r) T⟩
    · have h2 (r) : Once (Sum.elim lk fun _ => none) (k r) S fun _ _ => True := by simpa using h.2 r
      cases e : T z with
      | some v => simp only [Prog.serve, Common.keeps, e]; exact ih v (h2 v) T
      | none => simp only [Prog.serve, Common.keeps, e]; exact fun v => ih v (h2 v) _
end Once

section Service
variable {κ : Channels.Capsule Key} {K X : Type} [Fintype K] [Fintype X] (host : X → K) (keys : K → κ.EK × κ.DK)

/-- The link that a call asks for. -/
def linkOf : Ask κ K X → Option X
  | .link x => some x
  | _ => none
/-- The KEM with fresh coins. -/
def live : (q : Ask κ K X) → Prog Empty Nil q.Reply
  | .link x => sample (κ.encaps (keys (host x)).1)
  | .open j c => pure (κ.decaps (keys j).2 c)
/-- The KEM with links drawn before. -/
def drawn (links : X → κ.CT × Key) : (q : Ask κ K X) → Prog Empty Nil q.Reply
  | .link x => pure (links x)
  | .open j c => pure (κ.decaps (keys j).2 c)

omit [Fintype K] [Fintype X] in
theorem drawn_update {α : Type} {p : Prog (Ask κ K X) Ask.Reply α} {S} (h : Once linkOf p S fun _ _ => True) {x} (hx : x ∈ S)
    (links a) : p.via (drawn keys (update links x a)) = p.via (drawn keys links) := by
  induction p generalizing S with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b) hx)
  | ask c k ih =>
    have e : drawn keys (update links x a) c = drawn keys links c := by
      cases c with
      | link y => simp only [drawn]; rw [update_of_ne fun c : y = x => h.1 y rfl (c ▸ hx)]
      | «open» => rfl
    simp only [Prog.via, e]
    exact congrArg _ (funext fun r => ih r (h.2 r) (.inl hx))

omit [Fintype K] in
theorem live_eq {p : Prog (Ask κ K X) Ask.Reply Prop} {S} (h : Once linkOf p S fun _ _ => True) :
    Env.closed.law (p.via (live host keys)) True =
      mean (eachOf fun x => κ.encaps (keys (host x)).1) fun links => Env.closed.law (p.via (drawn keys links)) True := by
  induction p generalizing S with
  | ret a => exact (mean_const ..).symm
  | draw l k ih =>
    simp only [Prog.via, Prog.draw_eq, GyreHelped.Links.Kem.law_sample]
    rw [mean_comm]; exact mean_congr _ fun b _ => ih b (h b)
  | ask c k ih =>
    cases c with
    | «open» j c => exact ih _ (h.2 _)
    | link x =>
      rw [GyreHelped.Links.mean_eachOf_update _ x]
      refine (GyreHelped.Links.Kem.law_sample _ _).trans (mean_congr _ fun a _ => (ih a (h.2 a)).trans (mean_congr _ fun links _ => ?_))
      rw [← drawn_update keys (h.2 a) (x := x) (.inr rfl) links a]
      simp only [Prog.via, drawn, update_self]; rfl
end Service

variable {G : Setting} {L : Type}

theorem via_pure_eval {Z Q α : Type} {V : Z → Type} {R : Q → Type} (g : (z : Z) → V z) {p : Prog Z V α} (h : NoDraw p) :
    p.via (fun z => (pure (g z) : Prog Q R _)) = pure (eval g p) := by
  induction p with
  | ret a => rfl
  | draw => exact h.elim
  | ask z k ih => exact ih _ (h _)

/-- Under a fixed function an answer of the honest parties is the draw of a salt or a move. -/
theorem honest_fixed {Q : Type} {R : Q → Type} (g : Fn G L) (s : G.State L) (c : G.Call L) :
    (∃ m i τ, ∃ e : c = .inl (.start m i τ), Acts s c ∧ (honest c s).via (fun z => (pure (g z) : Prog Q R _)) =
      (fun a => (e ▸ some a, update s m (.salted i τ a))) <$> sample (unif G.Dg)) ∨
    ∃ a s' W, Move g s c a s' W ∧ (honest c s).via (fun z => (pure (g z) : Prog Q R _)) = pure (a, s') := by
  rcases honest_move s c with ⟨m, i, τ, rfl, a, b, d⟩ | ⟨n, k⟩
  · exact .inl ⟨m, i, τ, rfl, ⟨a, b, d⟩, by rw [honest_start a b d, via_map, via_sample]⟩
  · exact .inr ⟨_, _, _, k g, via_pure_eval g n⟩

theorem move_input {g : Fn G L} {s c a s' W} (h : Move g s c a s' W) (m) (k : (s m).input.isSome) : (s' m).input.isSome := by
  cases h with
  | idle | result | read => exact k
  | start n _ _ _ e | name n _ _ _ e | deal n _ _ _ _ e | echo n _ _ _ e | finish n _ _ e =>
    by_cases c : m = n
    · subst c
      rw [update_self]
      first
        | rfl
        | (rw [e] at k; exact k)
        | (split_ifs <;> rfl)
    · rwa [update_of_ne c]

variable (W : G.Wiring)

/-- The link that an outer call asks for. -/
abbrev outerLink : Outer W → Option G.Slot := Sum.elim linkOf fun _ => none
/-- Links have been asked only for runs that have formed their names. -/
def Asked (s : G.State G.K) (S : Set G.Slot) : Prop := ∀ x ∈ S, (s x.1).input.isSome

variable {W}
theorem below_once (c : G.Call G.K) {s S} (i : Asked s S) :
    Once (outerLink W) (underBytes (W := W) (.inl c) s) S fun r S' => S' = S ∧ Asked r.2 S := by
  rcases honest_fixed (Q := Outer W) (R := Outer.Ans) (fun y => W.F y.1 y.2.label) s c with ⟨m, j, τ, rfl, a, e⟩ | ⟨a, s', _, mv, e⟩
  · rw [underBytes, e]
    refine fun b => ⟨rfl, fun x hx => ?_⟩
    have := i x hx
    dsimp only
    rwa [update_of_ne fun c => by rw [c, a.1] at this; cases this]
  · rw [underBytes, e]; exact ⟨rfl, fun x hx => move_input mv _ (i x hx)⟩

/-- Code that makes outer calls only passes them on. -/
theorem once_outer {α : Type} {p : Prog (G.Call G.K ⊕ Outer W) (Two Call.Ans Outer.Ans) α} {S P} (s : G.State G.K)
    (h : Once (Sum.elim (fun _ => none) (outerLink W)) p S P) (n : p.Calls Sum.isLeft 0) :
    Once (outerLink W) (p.serve underBytes s) S fun r S' => r.2 = s ∧ P r.1 S' := by
  induction p generalizing S with
  | ret a => exact ⟨rfl, h⟩
  | draw l k ih => exact fun b => ih b (h b) (n b)
  | ask c k ih =>
    rcases c with c | c
    · simpa using n.1
    · exact ⟨h.1, fun r => ih r (h.2 r) (by simpa using n.2 r)⟩

theorem calls_eachOf {Q ι α : Type} {R : Q → Type} [Fintype ι] {o : Q → Bool} {f : ι → Prog Q R α} (h : ∀ i, (f i).Calls o 0) :
    (eachOf f).Calls o 0 := (Prog.Calls.each (a := 0) fun _ => h _).map

theorem layer_once (ek : G.H → W.κ.EK) (c t) {s S} (i : Asked s S) :
    Once (outerLink W) ((layer (onBytes ek) c t).serve underBytes s) S fun r S' => Asked r.2 S' := by
  have pass {c : G.Call G.K} {β : Type} (f : c.Ans → β) {s S} (i : Asked s S) : Once (outerLink W)
      ((f <$> (onBytes ek).below c).serve underBytes s) S fun r S' => Asked r.2 S' := by
    rw [serve_map]
    exact Once.map ((below_once c i).bind fun r _ k => k.1 ▸ k.2)
  rcases c with (_ | z | ⟨m, j, τ⟩ | ⟨m, salts⟩ | ⟨m, cts⟩ | ⟨m, got⟩ | ⟨m, macs⟩) | c
  · exact i
  · exact ⟨by simp, fun _ => show Asked s _ by simpa using i⟩
  · exact pass _ i
  · rcases honest_fixed (Q := Outer W) (R := Outer.Ans) (fun y => W.F y.1 y.2.label) s (.inl (.name m salts)) with
      ⟨_, _, _, e, -⟩ | ⟨a, s', _, mv, e⟩
    · cases e
    simp only [layer, onBytes, Prog.ask_seq, Prog.ret_seq, Prog.serve, underBytes, e]
    have i' : Asked s' S := fun x hx => move_input mv _ (i x hx)
    cases mv with
    | idle => exact i
    | name _ _ j τ e' =>
      show Once _ (Prog.serve underBytes (eachOf _ >>= _) _) _ _
      rw [serve_seq]
      refine (once_outer _ (Once.eachOf (W := fun l => {x | x.1 = m ∧ x.2.1 = l}) (fun l S d => ?_) (fun l l' ne => ?_) fun l => ?_)
        (calls_eachOf fun l => ?_)).bind fun r S' k x hx => ?_
      · split_ifs with a b
        · exact fun _ => Set.subset_union_left
        · refine ⟨fun x e hx => ?_, fun _ => Set.union_subset_union_right _ fun x e => ?_⟩
          · cases e; exact Set.disjoint_left.1 d hx ⟨rfl, rfl⟩
          · cases e; exact ⟨rfl, rfl⟩
        · exact Set.subset_union_left
      · exact Set.disjoint_left.2 fun x a b => ne (a.2.symm.trans b.2)
      · refine Set.disjoint_left.2 fun x a b => ?_
        have := i x a
        rw [b.1, e'] at this; cases this
      · split_ifs
        · exact fun _ => trivial
        · exact ⟨le_rfl, fun _ => trivial⟩
        · trivial
      · dsimp only
        rw [k.1]
        rcases k.2 hx with a | a
        · exact i' x a
        · obtain ⟨l, a, -⟩ := Set.mem_iUnion.1 a
          rw [a]; dsimp only; rw [update_self]; rfl
  · simp only [layer]
    split
    · exact i
    · rw [serve_seq]
      refine (once_outer _ (Once.free (calls_eachOf fun l => ?_) S) (calls_eachOf fun l => ?_)).bind fun r S' k => ?_
      · split
        · trivial
        · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
      · split
        · trivial
        · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
      · exact pass _ (k.1 ▸ k.2 ▸ i)
  · exact pass _ i
  · exact pass _ i
  · exact pass _ i

theorem client_once (A : Network W Prop) (ek) : Once linkOf (client A ek) ∅ fun _ _ => True := by
  refine Once.map (Once.keeps _ (Once.map ?_) _)
  rw [serve_serve_pair]
  refine Once.map ((Once.serve (Inv := fun u S => Asked u.2 S) (fun c u S i => ?_) A fun _ h => h.elim).mono fun _ _ _ => trivial)
  exact Once.map (layer_once ek c u.1 i)

end Net
open Net

variable {G : Setting} {W : G.Wiring}
theorem ahead : Ahead W := fun A => by
  rw [wired, GyreHelped.Links.Kem.chance, Env.Pr, Env.Pr, GyreHelped.Links.Kem.law_sample, GyreHelped.Links.Kem.law_sample,
    GyreHelped.Links.Kem.mean_seeds]
  refine congrArg _ (mean_congr _ fun keys _ => ?_)
  have d (links u) : GyreHelped.Links.Kem.real (⟨keys, links, u⟩ : Seeds W.κ G.H G.Slot) = drawn keys links := by
    funext q; cases q <;> rfl
  simp only [Bool.false_eq_true, if_false, d, mean_const]
  rw [← live_eq Slot.host keys (client_once A _)]
  refine congrArg (fun h => Env.closed.law (Prog.via h _) True) (funext fun q => ?_)
  cases q <;> rfl

end SeedEngine.Setup.Proof
