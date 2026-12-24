import Ml87.Glaze.Moulin.Proof.Engine.BaseEach
import Ml87.Glaze.Moulin.Proof.Engine.BaseSampler
import Moulin.Proof.Stock.Base
-- A copy of `Moulin.Proof.Engine.RunLaw`, cut to what is used here, with no constant changed.
open Common Common.Coin Shared.Circuit Shared.Circuit.Stock Moulin.Base
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α β γ : Type} (H : Bytes → Out) (U : Upper F)

def lawU (p : Mid F β) (u : U.σ) : PMF (β × U.σ) := distM H (p.serve (around U) u)
theorem lawU_pure (b : β) (u : U.σ) : lawU H U (pure b) u = .pure (b, u) := rfl
theorem lawU_coin (n : ℕ) (k : Fin (n + 1) → Mid F β) (u : U.σ) :
    lawU H U (.coin n k) u = (PMF.uniformOfFintype (Fin (n + 1))).bind fun i => lawU H U (k i) u := rfl
theorem lawU_bind (p : Mid F β) (f : β → Mid F γ) (u : U.σ) :
    lawU H U (p >>= f) u = (lawU H U p u).bind fun r => lawU H U (f r.1) r.2 := by
  rw [lawU, serve_bind, lawM_bind]; rfl
theorem lawU_map (f : β → γ) (p : Mid F β) (u : U.σ) :
    lawU H U (f <$> p) u = (lawU H U p u).map fun r => (f r.1, r.2) := by
  rw [lawU, serve_map, lawM_map]; rfl
theorem lawU_base (x : F.Q) (u : U.σ) : lawU H U (Coin.call (Top.base x)) u = distM H (U.answer x u) := by
  show distM H ((U.answer x u) >>= fun r => Coin.Prog.ret (r.1, r.2)) = _
  rw [lawM_bind]; exact PMF.bind_pure _
theorem lawU_enter (v : F.W) (e : Outputs G) (u : U.σ) : lawU H U (Coin.call (Top.enter v e)) u = distM H (U.enter v e u) := by
  show distM H ((U.enter v e u) >>= fun r => Coin.Prog.ret (r.1, r.2)) = _
  rw [lawM_bind]; exact PMF.bind_pure _
theorem lawU_draw (exact : Bool) (l : Dist) (u : U.σ) :
    lawU H U (Coin.call (Top.draw exact l)) u = (l.pmf exact).map (·, u) := by
  show distM H (((·, u) <$> if exact then Coin.call (Ask.gauss l.aim.1 l.aim.2) else l.built) >>= fun r => Coin.Prog.ret (r.1, r.2)) = _
  rw [lawM_bind, lawM_map]
  refine (PMF.bind_pure _).trans ?_
  cases exact
  · show (distM H l.built).map _ = _; rw [lawM_eq, lawOf_built]
  · show (distM H (Coin.call (Ask.gauss _ _))).map _ = _; rw [lawM_gauss]; rfl
theorem lawU_inTop (p : Coin.Prog F.Q F.R β) (u : U.σ) : lawU H U (inTop F p) u = distM H (p.serve U.answer u) := by
  rw [inTop, lawU_map]
  suffices h : ∀ (q : Coin.Prog F.Q F.R β) (u : U.σ), lawU H U (q.serve (fun x _ => (·, ()) <$> Coin.call (Top.base x)) ()) u =
      (distM H (q.serve U.answer u)).map fun r => ((r.1, ()), r.2) by
    rw [h, PMF.map_comp]; exact PMF.map_id _
  intro q
  induction q with
  | ret b => intro u; exact (PMF.pure_map (fun r : β × U.σ => ((r.1, ()), r.2)) (b, u)).symm
  | coin n k ih => intro u; rw [serve_coin, lawU_coin, serve_coin, distM, PMF.map_bind]; exact congrArg _ (funext fun i => ih i u)
  | ask x k ih =>
    intro u
    rw [serve_ask, lawU_bind, lawU_map, lawU_base, serve_ask, lawM_bind, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem Frame.leaf_serve {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → Coin.Prog Q' R' (R x × σ)}
    {p : Coin.Prog Q R β} {s : σ} {r : β × σ} (hr : Leaf (p.serve h s) r) : Leaf p r.1 := by
  induction p generalizing s with
  | ret b => cases hr; exact .ret _
  | coin n k ih => obtain ⟨i, hi⟩ := Base.leaf_coin.1 hr; exact .coin i (ih i hi)
  | ask x k ih => obtain ⟨a, -, ha⟩ := leaf_bind.1 hr; exact .ask a.1 (ih a.1 ha)
theorem leaf_of_lawU {p : Mid F β} {u : U.σ} {r : β × U.σ} (h : r ∈ (lawU H U p u).support) : Leaf p r.1 :=
  Frame.leaf_serve (leaf_of_lawOf _ (by rw [lawU, lawM_eq] at h; exact h))

def Frame.Keeps (p : Mid F β) (q : PartyProg G β) : Prop := ∀ u, lawU H U p u = (lawD true q).map (·, u)
section
variable {H U}
theorem Frame.Keeps.pure (b : β) : Keeps H U (Pure.pure b) (Pure.pure b : PartyProg G β) := fun u => by
  rw [lawU_pure, lawD_pure, PMF.pure_map]
theorem Frame.Keeps.bind {p : Mid F β} {q : PartyProg G β} {f : β → Mid F γ} {f' : β → PartyProg G γ} (hp : Keeps H U p q)
    (hf : ∀ a, Keeps H U (f a) (f' a)) : Keeps H U (p >>= f) (q >>= f') := fun u => by
  rw [lawU_bind, hp, lawD_bind, PMF.bind_map, PMF.map_bind]; exact congrArg _ (funext fun a => hf a u)
theorem Frame.Keeps.map {p : Mid F β} {q : PartyProg G β} (hp : Keeps H U p q) (f : β → γ) : Keeps H U (f <$> p) (f <$> q) :=
  hp.bind fun _ => .pure _
theorem Frame.Keeps.each {n : ℕ} {f : Fin n → Mid F β} {f' : Fin n → PartyProg G β} (h : ∀ i, Keeps H U (f i) (f' i)) :
    Keeps H U (Common.each n f) (Common.each n f') := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact (h 0).bind fun a => (ih fun i => h i.succ).bind fun v => .pure _
theorem Frame.Keeps.family {ι : Type} [Fintype ι] {p : ι → Mid F β} {p' : ι → PartyProg G β} (h : ∀ i, Keeps H U (p i) (p' i)) :
    Keeps H U (Engine.family p) (Engine.family p') := (Keeps.each fun _ => h _).map _
theorem Frame.Keeps.elt (d : ℕ) {p : Mid F ℤ} {p' : PartyProg G ℤ} (h : Keeps H U p p') : Keeps H U (Engine.elt d p) (Engine.elt d p') :=
  (Keeps.each fun _ => h).map _
theorem Frame.Keeps.draw (l : Dist) : Keeps H U (Coin.call (Top.draw true l)) (Engine.draw (G := G) l) := fun u => by
  rw [lawU_draw, lawD_draw]
end
def plantLaw (G : Setup) : PMF (Trapdoor G) := lawD (G := G) true (family fun _ : Party G => family fun _ : Fin 32 => do
  pure ((← family fun _ : Fin 6 => hard 16), (← family fun _ : Fin 6 => hard 16)))
attribute [local irreducible] elt family in
theorem lawU_plant (u : U.σ) : lawU H U trapdoor u = (plantLaw G).map (·, u) := by
  have g : Frame.Keeps H U (family fun _ : Fin 6 => elt 16 (Coin.call (Top.draw true (.around 3.2 0))))
      (family fun _ : Fin 6 => hard (G := G) 16) := .family fun _ => .elt 16 (.draw _)
  unfold trapdoor plantLaw
  exact Frame.Keeps.family (fun _ => .family fun _ => g.bind fun _ => g.bind fun _ => .pure _) u
theorem lawM_string : distM H (crs (G := G)) = lawH 0 crs := by
  rw [lawM_eq, lawH_eq]; exact lawOf_string_congr _ _

theorem Frame.leaf_each {Q : Type} {R : Q → Type} {n : ℕ} {f : Fin n → Coin.Prog Q R β} {v : Fin n → β} (h : Leaf (each n f) v) :
    ∀ i, Leaf (f i) (v i) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    obtain ⟨a, ha, w, hw, he⟩ : ∃ a, Leaf (f 0) a ∧ ∃ w, Leaf (each n fun i => f i.succ) w ∧ v = Fin.cons a w := by
      simpa only [each, leaf_bind, Shared.Circuit.pure_def, leaf_pure] using h
    subst he; intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using ha
    · simpa using ih hw i
theorem Frame.leaf_family {Q ι : Type} {R : Q → Type} [Fintype ι] {p : ι → Coin.Prog Q R β} {v : ι → β} (h : Leaf (family p) v) :
    ∀ i, Leaf (p i) (v i) := by
  obtain ⟨w, hw, rfl⟩ := leaf_map.1 h
  intro i; simpa using leaf_each hw (Fintype.equivFin ι i)
theorem Frame.In_of_leaf_elt {Q : Type} {R : Q → Type} {d : ℕ} (hd : d ∣ 16384) {p : Coin.Prog Q R ℤ} {x : O} (h : Leaf (elt d p) x) :
    In d x := by
  obtain ⟨v, -, rfl⟩ := leaf_map.1 h; exact In_poly hd _
theorem rings_string {s : Crs G} (h : s ∈ (lawH 0 (crs (G := G))).support) : s.Rings := by
  have h := leaf_of_lawH h
  simp only [crs, leaf_bind, Shared.Circuit.pure_def, leaf_pure] at h
  obtain ⟨_, -, _, -, _, -, _, -, _, -, Ae, hAe, W, hW, rfl⟩ := h
  exact ⟨fun i e => Frame.In_of_leaf_elt (by norm_num) (Frame.leaf_family (Frame.leaf_family hAe i) e),
    fun j g e => Frame.In_of_leaf_elt (by norm_num) (Frame.leaf_family (Frame.leaf_family (Frame.leaf_family hW j) g) e)⟩
theorem rings_planted {s : Crs G} {π : Trapdoor G} (hs : s.Rings) (h : π ∈ (plantLaw G).support) : (s.withTrapdoor π).Rings := by
  have hπ : ∀ c g, (∀ e, In 16 ((π c g).1 e)) ∧ ∀ e, In 16 ((π c g).2 e) := by
    have h := leaf_of_lawOf _ (by rw [plantLaw, lawD_eq] at h; exact h)
    intro c g
    have h := Frame.leaf_family (Frame.leaf_family h c) g
    simp only [leaf_bind, Shared.Circuit.pure_def, leaf_pure] at h
    obtain ⟨a, ha, b, hb, he⟩ := h
    rw [he]
    exact ⟨fun e => Frame.In_of_leaf_elt (by norm_num) (Frame.leaf_family ha e), fun e => Frame.In_of_leaf_elt (by norm_num) (Frame.leaf_family hb e)⟩
  refine ⟨hs.1, fun j g i => ?_⟩
  simp only [Crs.withTrapdoor]
  split_ifs
  · exact In.onCo (by norm_num) (by simp) ((In_sum (by norm_num) _ _ fun e _ =>
      In.mul (by norm_num) ((hπ j g).1 e) (hs.1 e i)).add (by norm_num) ((hπ j g).2 i))
  · exact hs.2 j g i

abbrev Att (F : Face G) := Coin.Prog (Move F) Move.Reply
abbrev Payoff (U : Upper F) (α : Type) := α → World G → U.σ → ℝ≥0∞
def World.empty : World G := ⟨[], [], [], []⟩
variable (ρ : Rules G) (s : Crs G) (μ : Mode F)
def lawMove (x : Move F) (w : World G) (u : U.σ) : PMF ((x.Reply × World G) × U.σ) := lawU H U (answer ρ s μ x w) u
def earns (φ : Payoff U α) (A : Att F α) (w : World G) (u : U.σ) : ℝ≥0∞ :=
  mean (lawU H U (A.serve (answer ρ s μ) w) u) fun r => φ r.1.1 r.1.2 r.2
variable (φ : Payoff U α)
theorem earns_ret (f : α) (w : World G) (u : U.σ) : earns H U ρ s μ φ (.ret f) w u = φ f w u :=
  mean_pure _ _
theorem earns_coin (n : ℕ) (k : Fin (n + 1) → Att F α) (w : World G) (u : U.σ) : earns H U ρ s μ φ (.coin n k) w u =
    mean (PMF.uniformOfFintype (Fin (n + 1))) fun i => earns H U ρ s μ φ (k i) w u := by
  show mean (lawU H U (.coin n fun i => (k i).serve _ w) u) _ = _
  rw [lawU_coin, mean_bind]; rfl
theorem earns_ask (x : Move F) (K : x.Reply → Att F α) (w : World G) (u : U.σ) : earns H U ρ s μ φ (.ask x K) w u =
    mean (lawMove H U ρ s μ x w u) fun r => earns H U ρ s μ φ (K r.1.1) r.1.2 r.2 := by
  show mean (lawU H U (answer ρ s μ x w >>= fun r => (K r.1).serve _ r.2) u) _ = _
  rw [lawU_bind, mean_bind]; rfl
theorem earns_add (φ' : Payoff U α) (A : Att F α) (w : World G) (u : U.σ) :
    earns H U ρ s μ (fun f w u => φ f w u + φ' f w u) A w u = earns H U ρ s μ φ A w u + earns H U ρ s μ φ' A w u :=
  mean_add _ _ _
theorem earns_le_one (h : ∀ f w u, φ f w u ≤ 1) (A : Att F α) (w : World G) (u : U.σ) : earns H U ρ s μ φ A w u ≤ 1 :=
  mean_le_one _ fun _ => h _ _ _

variable (𝒜 : Adv F α) (event : α → U.σ → Prop)
def onPlant (μ : Crs G → Trapdoor G → Mode F) (φ : Payoff U α) (s : Crs G) : ℝ≥0∞ :=
  mean (distM H U.init) fun r => mean (plantLaw G) fun π =>
    earns H U ρ (s.withTrapdoor π) (μ (s.withTrapdoor π) π) φ (𝒜 r.1 (s.withTrapdoor π)) .empty r.2
theorem Frame.lawM_pure_true (P : Prop) {d d' : Decidable P} : distM H (pure (@decide P d)) true = @ite _ P d' 1 0 := by
  by_cases h : P <;> simp [h, distM]
theorem Frame.lawM_true {β : Type} (p : M β) (f : β → M Bool) : distM H (p >>= f) true = mean (distM H p) fun a => distM H (f a) true := by
  rw [lawM_bind, PMF.bind_apply]; rfl
theorem Frame.mean_play (μ : Crs G → Trapdoor G → Mode F) (g : (α × World G) × U.σ → ℝ≥0∞) :
    mean (distM H (U.play fun k => do let π ← trapdoor; runs ρ (s.withTrapdoor π) (μ (s.withTrapdoor π) π) 𝒜 k)) g =
      mean (distM H U.init) fun r => mean (plantLaw G) fun π =>
        mean (lawU H U ((𝒜 r.1 (s.withTrapdoor π)).serve (answer ρ (s.withTrapdoor π) (μ (s.withTrapdoor π) π)) .empty) r.2) g := by
  rw [Upper.play, lawM_bind, mean_bind]
  refine congrArg _ (funext fun r => ?_)
  show mean (lawU H U (trapdoor >>= _) r.2) g = _
  rw [lawU_bind, lawU_plant, PMF.bind_map, mean_bind]; rfl
theorem solve_eq (i : ℕ) (back : Bool) (own : Code G) : distM H (solve ρ 𝒜 U event i back s own) true =
    onPlant H U ρ 𝒜 (fun s π => hybrid ρ s π i own back) (fun f w u => if event f u ∧ i ∈ w.passed then 1 else 0) s := by
  rw [solve, Frame.lawM_true]
  have := Frame.mean_play H U ρ s 𝒜 (fun s π => hybrid ρ s π i own back)
    (fun r => if event r.1.1 r.2 ∧ i ∈ r.1.2.passed then 1 else 0)
  refine (Eq.trans ?_ this).trans rfl
  congr 1; funext r; obtain ⟨⟨f, v⟩, w⟩ := r; exact Frame.lawM_pure_true H _
theorem won_eq (i : ℕ) (back : Bool) (own : Code G) : won H ρ 𝒜 U event i back own = (mean (lawH 0 crs)
    (onPlant H U ρ 𝒜 (fun s π => hybrid ρ s π i own back) fun f w u => if event f u ∧ i ∈ w.passed then 1 else 0)).toReal := by
  rw [won, PrM, Frame.lawM_true, lawM_string]
  exact congrArg _ (congrArg _ (funext fun s => solve_eq H U ρ s 𝒜 event i back own))
theorem planted_eq (μ : Crs G → Trapdoor G → Mode F) : planted H ρ 𝒜 U event μ =
    (mean (lawH 0 crs) (onPlant H U ρ 𝒜 μ fun f _ u => if event f u then 1 else 0)).toReal := by
  rw [planted, PrM, Frame.lawM_true, lawM_string]
  refine congrArg _ (congrArg _ (funext fun s => ?_))
  rw [Frame.lawM_true]
  refine (Eq.trans ?_ (Frame.mean_play H U ρ s 𝒜 μ fun r => if event r.1.1 r.2 then 1 else 0)).trans rfl
  congr 1; funext r; obtain ⟨⟨f, v⟩, w⟩ := r; exact Frame.lawM_pure_true H _
end Moulin.Engine
