import Common.Channels.Proof.Layer
import Common.Channels.Proof.IdealEmit
/-! # The parts, read from the simulator's state -/
noncomputable section
namespace Common.Channels
open Classical Finset Function Common.Threshold Suite
open scoped ENNReal
variable {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ} (bad : τ.Id → Prop)

/-- What the parts hold beyond the simulator's state: the fixed values, and the stage of each commitment. -/
structure Extra (Γ : Suite ρ) where
  (xV : Γ.View → τ.Id → Option ρ.V) (xD : Γ.View → τ.Id → Option ρ.D)
  (o : ρ.Cx → τ.Id → Option (Γ.Com × Option Γ.W × Option Γ.Rnd))
def partsOf (s : Sim Γ) (w : Extra Γ) : Ix Γ → Part Γ
  | .padV v => .idealV (honest bad v.1.2) (w.xV v, s.shown v)
  | .padD v => .idealD (honest bad v.1.2) (w.xD v, s.opened v)
  | .com c j => .com false (fun r => s.net.G (c, j, r), w.o c j)
  | .tag x => .tag (s.tags x)
def NoKey : Γ.Prim → Prop | .key .. => False | _ => True
theorem law_lookup {Q X Y σ : Type} {R : Q → Type} [d : DecidableEq X] [Fintype Y] [Nonempty Y] (h : (x : Q) → σ → PMF (R x × σ))
    (T : X → Option Y) (x : X) (s : σ) : lawWith h (lookup T x) s =
      ((T x).elim (unif Y) .pure).map fun y => ((y, update T x (some y)), s) := by
  obtain rfl : d = fun _ _ => propDecidable _ := Subsingleton.elim _ _
  rw [lookup]
  cases e : T x with
  | some y => simp only [Option.elim, PMF.pure_map, ← e, update_eq_self]; rfl
  | none => rw [lawWith_map, lawWith_sample, PMF.map_comp]; rfl
theorem cp_maps {α β γ : Type} {Rel : β → γ → Prop} (p : PMF α) {f : α → β} {g : α → γ} {q : PMF β} {q' : PMF γ}
    (e : q = p.map f) (e' : q' = p.map g) (h : ∀ a, Rel (f a) (g a)) : Cp Rel q q' :=
  e ▸ e' ▸ Coupled.map ((Coupled.refl p).mono (fun a _ c => c ▸ h a) le_rfl le_rfl)
theorem law_op (i : Ix Γ) (x : Op Γ) (u : Ix Γ → Part Γ) :
    lawWith (par part') (op i x) u = (part' x (u i)).map fun r => (r.1, update u i r.2) := lawWith_call ..
theorem seen_G (s : Sim Γ) (w : Extra Γ) (c j r y) :
    partsOf bad { s with net.G := update s.net.G (c, j, r) y } w =
      update (partsOf bad s w) (.com c j) (.com false (update (fun r => s.net.G (c, j, r)) r y, w.o c j)) := by
  funext x
  by_cases e : x = .com c j
  · subst e
    simp only [partsOf, update_self]
    congr 2
    funext r'
    by_cases e : r' = r
    · subst e; simp
    · rw [update_of_ne e, update_of_ne (by simpa using e)]
  · rw [update_of_ne e]
    cases x <;> simp only [partsOf]
    congr 2
    funext r'
    exact update_of_ne (fun h => e (by cases h; rfl)) ..
theorem seen_tag (s : Sim Γ) (w : Extra Γ) (x y) :
    partsOf bad { s with tags := update s.tags x y } w = update (partsOf bad s w) (.tag x) (.tag y) := by
  funext z
  by_cases e : z = .tag x
  · subst e; simp [partsOf]
  · rw [update_of_ne e]
    cases z <;> simp only [partsOf]
    rw [update_of_ne fun h => e (by rw [h])]
/-- The simulator's state after a run of code differs in the tables alone. -/
def Sim.Tables (s s' : Sim Γ) : Prop := ∃ G T, s' = { s with net.G := G, tags := T }
theorem run_seen {β : Type} {p : Γ.Code β} (hp : Only NoKey p) {i : τ.Id} (hi : ¬ bad i) (s : Sim Γ) (w : Extra Γ) (b : Board ρ) :
    Cp (fun r r' => r.1 = r'.1.1 ∧ r.2 = partsOf bad r'.1.2 w ∧ s.Tables r'.1.2 ∧ r'.2 = b)
      (lawWith (par part') (p.via (prims bad s.net.named i)) (partsOf bad s w)) (lawWith (lookH bad) (s.run bad i p) b) := by
  rw [lawWith_via, Sim.run, lawWith_map, lawWith_serve]
  have := Cp.run (h := fun x t => lawWith (par part') (prims bad s.net.named i x) t)
    (h' := under (lookH bad) (serve Γ.random bad i))
    (I := fun u t => u = partsOf bad { s with net := t.1.1, tags := t.1.2 } w ∧ t.1.1.named = s.net.named ∧ t.2 = b)
    (fun x u t hx ⟨e, k, e'⟩ => ?_) hp (s := partsOf bad s w) (t := ((s.net, s.tags), b)) ⟨rfl, rfl, rfl⟩
  · rw [PMF.map_comp, ← PMF.map_id (lawWith _ p _)]
    refine Coupled.map (this.imp fun r r' h => ⟨h.1, h.2.1, ⟨r'.2.1.1.G, r'.2.1.2, ?_⟩, h.2.2.2⟩)
    simp only [comp_apply, ← h.2.2.1]
  obtain ⟨⟨net, T⟩, b'⟩ := t
  subst e
  cases x with
  | stream j x =>
    by_cases c : bad j
    · have k' : net.named = s.net.named := k
      simp only [prims, under, serve, if_neg hi, if_pos c, k']
      rw [show ∀ y u, lawWith (par part') (pure y : Parts Γ Γ.Stream) u = .pure (y, u) from fun _ _ => rfl]
      erw [lawWith, PMF.pure_map]
      exact Coupled.pure ⟨rfl, rfl, k, e'⟩
    · refine cp_maps ((T (Γ.handle i j x, x)).elim (unif _) .pure)
        (f := fun y => (y, update (partsOf bad { s with net := net, tags := T } w) (.tag (Γ.handle i j x, x)) (.tag (some y))))
        (g := fun y => (y, (net, update T (Γ.handle i j x, x) (some y)), b')) ?_ ?_
        fun y => ⟨rfl, (seen_tag bad { s with net := net, tags := T } w _ _).symm, k, e'⟩
      · rw [prims, if_neg c]
        exact (law_op ..).trans (PMF.map_comp ..)
      · simp only [under, serve, if_neg hi, if_neg c, Suite.random, lawWith_map, PMF.map_comp]
        exact (congrArg _ (law_lookup ..)).trans ((PMF.map_comp ..).trans rfl)
  | G c j r =>
    refine cp_maps ((net.G (c, j, r)).elim (unif _) .pure)
      (f := fun y => (y, update (partsOf bad { s with net := net, tags := T } w) (.com c j)
        (.com false (update (fun r => net.G (c, j, r)) r (some y), w.o c j))))
      (g := fun y => (y, ({ net with G := update net.G (c, j, r) (some y) }, T), b')) ?_ ?_
      fun y => ⟨rfl, (seen_G bad { s with net := net, tags := T } w _ _ _ _).symm, k, e'⟩
    · rw [prims, lawWith_map]
      exact (congrArg _ ((law_op ..).trans ((PMF.map_comp ..).trans (PMF.map_comp ..)))).trans (PMF.map_comp ..)
    · simp only [under, serve, lawWith_map, PMF.map_comp]
      exact (congrArg _ (law_lookup ..)).trans ((PMF.map_comp ..).trans rfl)
  | key => exact hx.elim
theorem only_mapM {Q β γ : Type} {R : Q → Type} {G : Q → Prop} {f : β → Prog Q R γ} (hf : ∀ b, Only G (f b)) :
    ∀ l : List β, Only G (l.mapM f)
  | [] => trivial
  | b :: l => by rw [List.mapM_cons]; exact (hf b).bind fun _ => (only_mapM hf l).bind fun _ => trivial
theorem noKey_streams {β : Type} (l : List τ.Id) (f : τ.Id → Γ.Stream → β) (x : τ.Id → Γ.Input) :
    Only NoKey (l.mapM fun j => f j <$> stream j (x j)) := only_mapM (f := fun j => f j <$> stream j (x j)) (fun _ => ⟨trivial, fun _ => trivial⟩) l
theorem noKey_hear (i : τ.Id) (l : Γ.Local) (e : Γ.Proof) : Only NoKey (hear i l e) := by
  cases e with
  | none => trivial
  | commitments a L tags =>
    rw [hear]
    split
    · split_ifs
      exacts [trivial, ((noKey_streams ..).map _).bind fun _ => trivial]
    · trivial
  | passed a tags past =>
    rw [hear]
    split_ifs
    exacts [trivial, ((noKey_streams ..).map _).map _]
  | openings a r tags =>
    rw [hear]
    split
    · split_ifs
      exacts [trivial, ((noKey_streams ..).map _).bind fun _ =>
        (only_mapM (f := fun j => opened a j _ (r j)) (fun _ => ⟨trivial, fun _ => trivial⟩) _).bind fun _ => trivial]
    · trivial
end Common.Channels
