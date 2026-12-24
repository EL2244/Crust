import Block.Joined.Proof.Toss.Law
/-! # The signs in the piece of toss 1 may be written anew, and which calls the simulator makes -/
open Common
noncomputable section
namespace MoulinBlock.Engine.Toss
open Classical Finset
open Moulin.Base (mean_flat_equiv mean_flat_prod)
variable {G : Setup} {F : Face G} {α β γ τ τ' : Type}

def recoin (f : Signs → Signs) (m : Sent G) : Sent G := { m with coin := m.coin.map fun g => ((g.1.1, f g.1.2), g.2) }
def redo (ν : PMF γ) (f : γ → Signs → Signs) : Halt G α → PMF (Halt G α)
  | .inr (m, k) => ν.map fun x => .inr (recoin (f x) m, k)
  | y => .pure y
theorem redo_map (ν : PMF γ) (f : γ → Signs → Signs) (m : Sent G) (k : Got G → PartyProg G α) (g : Halt G α → β) :
    (redo ν f (.inr (m, k))).map g = ν.bind fun x => .pure (g (.inr (recoin (f x) m, k))) :=
  PMF.map_comp ..
theorem unif_recoin (i : Fintype Signs) : ((PMF.uniformOfFintype (Coins G)).bind fun v =>
    (@PMF.uniformOfFintype Signs i _).map fun z => ((v.1.1, z), v.2)) = PMF.uniformOfFintype (Coins G) := ext_mean fun g => by
  let E : Coins G × Signs ≃ Coins G × Signs :=
    ⟨fun x => (((x.1.1.1, x.2), x.1.2), x.1.1.2), fun x => (((x.1.1.1, x.2), x.1.2), x.1.1.2), fun _ => rfl, fun _ => rfl⟩
  have h1 := mean_flat_equiv E fun x => g x.1
  simp only [mean_flat_prod, mean_const] at h1
  rw [mean_bind]
  simp only [mean_map]
  exact h1
theorem unif_rewrite {i : Fintype Signs} {ν : PMF γ} {f : γ → Signs → Signs}
    (h : ((@PMF.uniformOfFintype Signs i _).bind fun y => ν.map (f · y)) = @PMF.uniformOfFintype Signs i _) :
    ((PMF.uniformOfFintype (Coins G)).bind fun v => ν.map fun x => ((v.1.1, f x v.1.2), v.2)) = PMF.uniformOfFintype (Coins G) := by
  conv_lhs => rw [← unif_recoin i, PMF.bind_bind]
  conv_rhs => rw [← unif_recoin i]
  refine congrArg _ (funext fun v => ?_)
  conv_rhs => rw [← h, PMF.map_bind]
  rw [PMF.bind_map]
  exact congrArg _ (funext fun z => (PMF.map_comp (f · z) ν fun y => ((v.1.1, y), v.2)).symm)
theorem halts_toss (e : Bool) (m : Sent G) (k : Got G → PartyProg G α) :
    halts e (Coin.unif (Coins G) >>= fun v => .ask (.send { m with coin := some v }) k) =
      (PMF.uniformOfFintype (Coins G)).map fun v => .inr ({ m with coin := some v }, k) := by
  rw [halts_quiet e (Quiet.unif _), lawD_unif]; rfl
theorem Second.redo {i : Fintype Signs} {ν : PMF γ} {f : γ → Signs → Signs}
    (h : ((@PMF.uniformOfFintype Signs i _).bind fun y => ν.map (f · y)) = @PMF.uniformOfFintype Signs i _) (e : Bool)
    {p : PartyProg G (Option (Kept G))} (hp : Second p) : (halts e p).bind (redo ν f) = halts e p := by
  induction hp with
  | stop => exact PMF.pure_bind _ _
  | coin _ ih => exact (PMF.bind_bind ..).trans (congrArg _ (funext ih))
  | draw _ ih => exact (PMF.bind_bind ..).trans (congrArg _ (funext ih))
  | @toss m k _ _ =>
    rw [halts_toss, PMF.bind_map]
    conv_rhs => rw [← unif_rewrite h, PMF.map_bind]
    refine congrArg _ (funext fun v => ?_)
    rw [PMF.map_comp]; rfl
theorem Second.support (e : Bool) {p : PartyProg G (Option (Kept G))} (hp : Second p) {y} (hy : y ∈ (halts e p).support) :
    y = .inl none ∨ ∃ (m : Sent G) (v : Coins G) (k : _), y = .inr ({ m with coin := some v }, k) ∧ m.echo = some .one ∧
      ∀ got : Got G, Hiding.Ends (fun κ => κ.signs = got.coin.1.2) (k got) := by
  induction hp with
  | stop => exact .inl ((PMF.mem_support_pure_iff _ _).1 hy)
  | coin _ ih => obtain ⟨i, -, hi⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy; exact ih i hi
  | draw _ ih => obtain ⟨i, -, hi⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy; exact ih i hi
  | @toss m k he hk =>
    rw [halts_toss] at hy
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    exact .inr ⟨m, v, k, rfl, he, hk⟩

/-- Each call of the later game meets `ok`. -/
def Asks (ok : F.Q → Prop) : Mid F β → Prop
  | .ret _ => True
  | .coin _ k => ∀ i, Asks ok (k i)
  | .ask x k => (∀ y, x = .base y → ok y) ∧ ∀ r, Asks ok (k r)
variable {ok : F.Q → Prop}
theorem Asks.bind {p : Mid F β} {f : β → Mid F γ} (hp : Asks ok p) (hf : ∀ b, Asks ok (f b)) : Asks ok (p >>= f) := by
  induction p with
  | ret b => exact hf b
  | coin n k ih => exact fun i => ih i (hp i)
  | ask x k ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem Asks.map {p : Mid F β} (f : β → γ) (hp : Asks ok p) : Asks ok (f <$> p) := hp.bind fun _ => trivial
theorem asks_advance (e : Bool) (p : PartyProg G α) : Asks ok (advance (F := F) e p) := by
  induction p with
  | ret a => trivial
  | coin n k ih => exact ih
  | ask x k ih =>
    cases x with
    | draw l => exact ⟨nofun, ih⟩
    | send m => trivial
theorem law_abs {h : (x : F.Q) → τ → PMF (F.R x × τ)} {h' : (x : F.Q) → τ' → PMF (F.R x × τ')} (abs : τ → τ') {J : τ → Prop}
    (hok : ∀ x t, ok x → J t → (h x t).map (fun r => (r.1, abs r.2)) = h' x (abs t) ∧ ∀ r ∈ (h x t).support, J r.2)
    {p : Mid F β} (hp : Asks ok p) {t : τ} (ht : J t) :
    (law h p t).map (fun r => (r.1, abs r.2)) = law h' p (abs t) ∧ ∀ r ∈ (law h p t).support, J r.2 := by
  have one (y : Top F) (hy : ∀ x, y = .base x → ok x) (t) (ht : J t) :
      (top h y t).map (fun r => (r.1, abs r.2)) = top h' y (abs t) ∧ ∀ r ∈ (top h y t).support, J r.2 := by
    cases y with
    | base x => exact hok x t (hy x rfl) ht
    | draw e l => exact ⟨PMF.map_comp .., fun r hr => by obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact ht⟩
    | enter v e => exact ⟨PMF.pure_map .., fun r hr => (PMF.mem_support_pure_iff _ _).1 hr ▸ ht⟩
  induction p generalizing t with
  | ret b => exact ⟨PMF.pure_map .., fun r hr => (PMF.mem_support_pure_iff _ _).1 hr ▸ ht⟩
  | coin n k ih =>
    refine ⟨(PMF.map_bind ..).trans (congrArg _ (funext fun i => (ih i (hp i) ht).1)), fun r hr => ?_⟩
    obtain ⟨i, -, hi⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact (ih i (hp i) ht).2 r hi
  | ask y k ih =>
    obtain ⟨e, keep⟩ := one y hp.1 t ht
    refine ⟨?_, fun r hr => ?_⟩
    · refine (PMF.map_bind ..).trans (Eq.trans ?_ (congrArg (PMF.bind · fun r => law h' (k r.1) r.2) e))
      rw [PMF.bind_map]
      exact bind_congr_support _ fun r hr => (ih r.1 (hp.2 _) (keep r hr)).1
    · obtain ⟨z, hz, hi⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      exact (ih z.1 (hp.2 _) (keep z hz)).2 r hi
theorem asks_each {n : ℕ} {p : Fin n → Mid F β} (hp : ∀ i, Asks ok (p i)) : Asks ok (each n p) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (hp 0).bind fun _ => (ih fun i => hp i.succ).bind fun _ => trivial
theorem asks_family {ι : Type} [Fintype ι] {p : ι → Mid F β} (hp : ∀ i, Asks ok (p i)) : Asks ok (family p) :=
  (asks_each fun _ => hp _).map _
theorem asks_elt (d : ℕ) {p : Mid F ℤ} (hp : Asks ok p) : Asks ok (elt d p) := (asks_each fun _ => hp).map _
attribute [local irreducible] family elt in
theorem asks_crs : Asks ok (crs : Mid F (Crs G)) := by
  have u (d N : ℕ) : Asks ok (elt d (below N) : Mid F O) := asks_elt d fun _ => trivial
  exact (asks_family fun _ => u _ _).bind fun _ => (asks_family fun _ => u _ _).bind fun _ => (u _ _).bind fun _ =>
    (u _ _).bind fun _ => (u _ _).bind fun _ => (asks_family fun _ => asks_family fun _ => u _ _).bind fun _ =>
    (asks_family fun _ => asks_family fun _ => asks_family fun _ => u _ _).bind fun _ => trivial
attribute [local irreducible] family elt in
theorem asks_trapdoor : Asks ok (trapdoor : Mid F (Trapdoor G)) := by
  have g : Asks ok (family fun _ : Fin 6 => elt 16 (Coin.call (Top.draw true (.around 3.2 0))) : Mid F _) :=
    asks_family fun _ => asks_elt _ ⟨nofun, fun _ => trivial⟩
  exact asks_family fun _ => asks_family fun _ => g.bind fun _ => g.bind fun _ => trivial
variable {ρ : Rules G} {s : Crs G} {μ : Mode F}
theorem asks_answer {x : Move F} {w : World G} (hb : ∀ y, x = .base y → F.outer y → ok y)
    (h4 : ∀ r v, Asks ok (inTop F (F.box none (.toss r v))))
    (hp : ∀ c v a, x = .pass c v → w.runs[c]? = some a → a.Leads → Asks ok (μ.pass w c a v)) : Asks ok (answer ρ s μ x w) := by
  have settle (w : World G) c a p : Asks ok (w.settle μ c a p) := by rw [settle_eq]; exact (asks_advance _ _).map _
  have four (w : World G) d : Asks ok (w.four μ d) := by
    unfold World.four
    split
    exacts [trivial, (h4 _ _).map _]
  cases x with
  | base y =>
    simp only [answer]
    split_ifs with ho
    exacts [⟨fun _ e => Top.base.inj e ▸ hb y rfl ho, fun _ => trivial⟩, trivial]
  | look => trivial
  | audit c => trivial
  | start j t =>
    by_cases hs : w.Starts ρ j t
    · rw [answer_start ρ s μ hs]
      exact (asks_advance _ _).bind fun | .inl _ => settle _ _ _ _ | .inr _ => trivial
    · rw [answer_start_not ρ s μ hs]; trivial
  | reply c m held off =>
    by_cases hi : ∀ a ∈ w.runs[c]?, a.wait = none
    · rw [answer_reply_idle ρ s μ m held off hi]; trivial
    push Not at hi
    obtain ⟨a, ha, hw⟩ := hi
    obtain ⟨⟨e, k⟩, hw⟩ := Option.ne_none_iff_exists'.1 hw
    rw [answer_reply ρ s μ m held off ha hw]
    split_ifs
    · refine Asks.bind ?_ fun _ => settle _ _ _ _
      unfold World.fourFor
      split_ifs
      exacts [four _ _, trivial]
    · trivial
  | coin e d =>
    simp only [answer]
    split_ifs
    exacts [(four _ _).map _, trivial, trivial]
  | pass c v =>
    cases ha : w.runs[c]? with
    | none => simp only [answer, ha]; trivial
    | some a =>
      simp only [answer, ha]
      split_ifs with h1
      exacts [(hp c v a rfl ha h1.1).map _, trivial]
end MoulinBlock.Engine.Toss
