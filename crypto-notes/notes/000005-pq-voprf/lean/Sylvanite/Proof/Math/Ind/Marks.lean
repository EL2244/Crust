import Sylvanite.Proof.Math.Ind.MarksDefs
import Sylvanite.Proof.Math.Ind.HolderStops
/-!
Tools for the claims of Proof/Math/Ind/MarksDefs.lean: invariants of the diaries and of the ideal world that bound the
kinds of clients, so that the games of `marked` are never won, and `Lasts.capacity`, which derives the numbers from
them.
-/
open ENNReal
namespace Sylvanite.Ind
open Final Final.Model Function Tok Holder
variable {Q : Type} {R : Q → Type} {M : Model Q R} {G G' τ α P X : Type} {RG : G → Type} {RG' : G' → Type}
  {F : Face} {Λ : Leakage F} {W : Visits Λ} (D : Diary W)

/-- A diary after a step. -/
def Diary.after (i : F.In) (o : F.Out) (g : D.Pages) : D.Pages :=
  (D.ends o).toList.map (fun e => .inr (D.op i, e)) ++ (D.chose i).toList.map .inl ++ g

/-- The diaries after a query and its answer. -/
def Diary.next : ∀ q : Obs Λ, q.Ans → (ℕ → D.Pages) → ℕ → D.Pages
  | .step n _ i, o, g => o.elim g fun o => update g n (D.after i o (g n))
  | .tell n u, _, g => update g n (.inl (D.told u) :: g n)
  | _, _, g => g

theorem Diary.kept_eq (q : Obs Λ) (g) :
    D.kept (M := M) q g = (fun o => (o, D.next q o g)) <$> call (RG := Obs.Ans Λ) q := by cases q <;> rfl

/-- Clients with diaries `g` and leakages `l` fall into at most `k` kinds. -/
def Few (ms : X → List Λ.Mode) (part : D.Pages → P) (calm : X → D.Pages → Prop) (k : ℕ) (g : ℕ → D.Pages)
    (l : ∀ m, ℕ → Λ.L m) : Prop :=
  ∀ x p, ∃ T : Finset (List (Σ m, Λ.L m)), T.card ≤ k ∧
    ∀ n, part (g n) = p → calm x (g n) → ((ms x).map fun m => ⟨m, l m n⟩) ∈ T

section
variable {D} {m : X → List Λ.Mode} {part : D.Pages → P} {calm calm' : X → D.Pages → Prop} {k k' : ℕ} {g : ℕ → D.Pages}

/-- Equal diaries have equal parts. -/
theorem Few.id {l} (h : Few D m part calm k g l) : Few D m id calm k g l :=
  fun x p => have ⟨T, t, u⟩ := h x (part p); ⟨T, t, fun n a b => u n (congrArg part a) b⟩

end

section
variable {h : ∀ q : Obs Λ, τ → M.Adv G RG (q.Ans × τ)} {l : τ → ∀ m, ℕ → Λ.L m}
  (leak : ∀ n m t, h (.leak n m) t = pure (l t m n, t))
include leak

theorem wrap_read (t n) (ms : List Λ.Mode) :
    wrap h (ms.mapM fun m => (fun l => (⟨m, l⟩ : Σ m, Λ.L m)) <$> call (RG := Obs.Ans Λ) (.leak n m)) t =
      pure (ms.map fun m => ⟨m, l t m n⟩, t) := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp only [List.mapM_cons, wrap_bind, wrap_map, wrap_call, leak, map_pure, pure_bind, ih]; rfl

theorem wrap_reads (t) (ms : List Λ.Mode) (ns : List ℕ) :
    wrap h (ns.mapM fun n => ms.mapM fun m =>
      (fun l => (⟨m, l⟩ : Σ m, Λ.L m)) <$> call (RG := Obs.Ans Λ) (.leak n m)) t =
      pure (ns.map fun n => ms.map fun m => ⟨m, l t m n⟩, t) := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp only [List.mapM_cons, wrap_bind, wrap_read leak, pure_bind, ih]; rfl

/-- An invariant of the diaries and the state, kept on all paths, that leaves few kinds: the game is never won.
`h` is `Simulator.ideal`, `Machine.real` or any other handler. -/
theorem never_marked (I : (ℕ → D.Pages) → τ → Prop)
    (step : ∀ q g t, I g t → All (fun o => I (D.next q o.1 g) o.2) (h q t)) {m : X → List Λ.Mode}
    {part : D.Pages → P} {calm k} (few : ∀ g t, I g t → Few D m part calm k g (l t)) {t} (init : I (fun _ => []) t) (A) :
    Prod.fst <$> wrap h (marked D m part calm k A) t = (fun _ => false) <$> wrap h (marked D m part calm k A) t := by
  classical
  simp only [marked, wrap_bind, map_bind, wrap_wrap, bind_map_left]
  refine ((Bis.wrap (fun x y : (ℕ → D.Pages) × τ => x = y ∧ I x.1 x.2) ?_ A ⟨rfl, init⟩).bind ?_).eq
  · rintro q ⟨g, t⟩ _ ⟨rfl, i⟩
    simp only [Diary.kept_eq, wrap_map, wrap_call, Functor.map_map]
    refine Bis.map (step q g t i) ?_
    rintro o _ ⟨rfl, p⟩
    exact ⟨rfl, rfl, p⟩
  · rintro ⟨⟨x, ns⟩, g, t⟩ ⟨_, _⟩ ⟨rfl, rfl, i⟩
    simp only [wrap_reads leak, pure_bind]
    refine .pure (decide_eq_false fun ⟨⟨p, b⟩, c⟩ => ?_)
    obtain ⟨T, u, y⟩ := few g t i x p
    refine c.not_ge ((Finset.card_le_card fun z a => ?_).trans u)
    obtain ⟨n, j, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 a)
    exact y n (b n j).1 (b n j).2
end

variable {B : Abstract Λ} (Y : Simulator M G RG B)

/-- The invariant of the ideal world, step by step. -/
structure Lasts (I : (ℕ → D.Pages) → (ℕ → B.A) → Y.σ → Prop) : Prop where
  init : I (fun _ => []) (fun _ => B.blank) Y.init
  step : ∀ n m i g a s, I g a s → Λ.admits m i (B.get m (a n)) → All (fun o =>
    I (update g n (D.after i o.1.1 (g n))) (update a n (B.put m o.2.1 (a n))) o.2.2) (Y.step m i (B.get m (a n)) s)
  tell : ∀ n u g a s, I g a s → I (update g n (.inl (D.told u) :: g n)) (update a n (B.tell u (a n))) s
  ask : ∀ x g a s, I g a s → All (fun o => I g a o.2) (Y.ask x s)

variable {D Y}

theorem Lasts.never {I} (h : Lasts D Y I) {m : X → List Λ.Mode} {part : D.Pages → P} {calm k}
    (few : ∀ g a s, I g a s → Few D m part calm k g fun m n => B.get m (a n)) (A) :
    Y.play (marked D m part calm k A) = (fun _ => false) <$> Y.play (marked D m part calm k A) := by
  rw [Simulator.play, Functor.map_map]
  refine never_marked D (l := fun t m n => B.get m (t.1 n)) (fun _ _ _ => rfl) (fun g t => I g t.1 t.2) ?_
    (fun g t => few g t.1 t.2) h.init A
  rintro (⟨n, m, i⟩ | ⟨n, u⟩ | x | ⟨n, m⟩) g ⟨a, s⟩ i' <;> simp only [Simulator.ideal]
  · split_ifs with c
    · exact (h.step n m i g a s i' c).map' fun _ p => p
    · exact .pure i'
  · exact .pure (h.tell n u g a s i')
  · exact (h.ask x g a s i').map' fun _ p => p
  · exact .pure i'

/-- An invariant of each client by itself. -/
theorem Lasts.each (J : D.Pages → B.A → Prop) (init : J [] B.blank)
    (step : ∀ m i g a s, J g a → Λ.admits m i (B.get m a) →
      All (fun o => J (D.after i o.1.1 g) (B.put m o.2.1 a)) (Y.step m i (B.get m a) s))
    (tell : ∀ u g a, J g a → J (.inl (D.told u) :: g) (B.tell u a)) : Lasts D Y fun g a _ => ∀ n, J (g n) (a n) := by
  have up : ∀ {g : ℕ → D.Pages} {a : ℕ → B.A}, (∀ n, J (g n) (a n)) → ∀ n {x y}, J x y →
      ∀ k, J (update g n x k) (update a n y k) := fun h n _ _ p k => by
    by_cases e : k = n <;> simp [e, p, h]
  refine ⟨fun _ => init, fun n m i g a s h c => ?_, fun n u g a s h => up h n (tell u _ _ (h n)), fun x g a s h => ?_⟩
  · simpa using (step m i _ _ s (h n) c).map' (f := id) fun o p => up h n p
  · simpa using All.map (f := id) (Y.ask x s) fun _ => h

/-- The numbers follow from `Closed`, the observational bound and an invariant of the ideal world. -/
theorem Lasts.capacity {I} (h : Lasts D Y I) {ι : Type} {K : Machine M G' RG' F} {leak} {setup : List D.U → P}
    {ahead calm a b c} {real : M.Adv G' RG' Bool → ℝ≥0∞} {ideal : M.Adv G RG Bool → ℝ≥0∞} {ok} {ε : ι → ℝ≥0∞}
    (closed : D.Closed Y calm) (obs : ∀ A x, ok A x → gap (real (K.play leak A)) (ideal (Y.play A)) ≤ ε x)
    (zero : ∀ C : M.Adv G RG Bool, ideal ((fun _ => false) <$> C) = 0)
    (ha : ∀ g x s, I g x s → Few D ([W.visit ·]) (fun g => setup (g.filterMap Sum.getLeft?)) ahead a g fun m n => B.get m (x n))
    (hb : ∀ g x s, I g x s → Few D (fun _ : Unit => [W.linked]) (fun g => setup (g.filterMap Sum.getLeft?)) (fun _ => calm) b g
      fun m n => B.get m (x n))
    (hw : ∀ g x s, I g x s → Few D (List.map W.visit) (fun g => setup (g.filterMap Sum.getLeft?))
      (fun vs g => ∀ v ∈ vs, ahead v g) b g fun m n => B.get m (x n))
    (hc : ∀ g x s, I g x s → Few D (fun _ : Unit => [W.linked]) id (fun _ => calm) c g fun m n => B.get m (x n)) :
    Capacity D K leak Y setup ahead calm a b c real ideal ok ε := by
  have one : ∀ {X P} {m : X → List Λ.Mode} {part : D.Pages → P} {calm k},
      (∀ g x s, I g x s → Few D m part calm k g fun m n => B.get m (x n)) → ∀ A x, ok (marked D m part calm k A) x →
      real (K.play leak (marked D m part calm k A)) ≤ ε x := fun f A x o => by
    have := obs _ x o
    rw [h.never f, zero] at this
    simpa [gap] using this
  exact ⟨closed, obs, one ha, one hb, one hw, one hc⟩

end Sylvanite.Ind
