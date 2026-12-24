import SeedEngine.Setup.Proof.Hybrid
import SeedEngine.Setup.Proof.Asked
import SeedEngine.Setup.Proof.MarksTools
/-! A key from the KEM serves one name and one pair. -/
noncomputable section
namespace SeedEngine.Setup.Proof.Single
open Finset Classical Common Common.Hop Setting
open Function hiding eval
open GyreHelped.Links (eachOf Nil Key)
open GyreHelped.Links.Kem (Seeds seeds)
open SeedEngine.Keyed (fetch)
variable {G : Setting} {L α β : Type}

/-! ## The solver asks under one name of a key -/
theorem oneKey_map {p : Prog (Empty ⊕ G.Label) (Two Nil (Label.Ans G)) α} (f : α → β) {a} (h : OneKey p a) : OneKey (f <$> p) a := by
  induction p generalizing a with
  | ret => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask c k ih =>
    rcases c with c | z
    exacts [c.elim, ⟨h.1, fun r => ih r (h.2 r)⟩]
theorem oneKey_fetch {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (z T) (f : V z × Tab V → α)
    {k : α → Prog (Empty ⊕ G.Label) (Two Nil (Label.Ans G)) β} {a} (h : ∀ r, OneKey (k (f r)) a) :
    OneKey ((f <$> fetch ν z T).bind k) a := by
  unfold fetch; split
  exacts [h _, fun _ => h _]

theorem oneKey_serve {N : Type} (F : G.K → G.Known) (n : ℕ) (name : N → G.Dg × Sym2 G.H) {D : Prog (N × G.Label) (fun y => Label.Ans G y.2) α}
    (hD : Asks (fun y => name y.1 = (y.2.1, y.2.2.1)) D) (s) {a} (i : ∀ p ∈ a, ∃ h, Many.At s.1 n h ∧ p = name h) :
    OneKey (D.serve (around F n) s) a := by
  induction D generalizing s a with
  | ret => trivial
  | draw l k ih => exact fun b => ih b (hD b) s i
  | ask y k ih =>
    have e : (if y.1 ∈ s.1 then s.1 else s.1 ++ [y.1]) = Many.seen s.1 y.1 := by unfold Many.seen; congr
    have i' : ∀ p ∈ a, ∃ h, Many.At (Many.seen s.1 y.1) n h ∧ p = name h := fun p hp => (i p hp).imp fun _ k => ⟨k.1.seen n, k.2⟩
    simp only [Prog.serve, around, e]
    split_ifs with c c'
    · exact oneKey_fetch _ _ _ _ fun r => ih _ (hD.2 _) _ i'
    · have now : Many.At (Many.seen s.1 y.1) n y.1 := ⟨Many.mem_seen.2 (.inr rfl), c'⟩
      refine ⟨fun p hp => ?_, fun r => ih r (hD.2 r) _ fun p hp => ⟨y.1, now, ?_⟩⟩
      · obtain ⟨h, a, rfl⟩ := i' p hp
        rw [a.eq n now]; exact hD.1
      · cases hp; exact hD.1.symm
    · exact oneKey_fetch _ _ _ _ fun r => ih _ (hD.2 _) _ i'

/-! ## All paths -/
section Paths
variable {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type}
/-- Each call meets `P`, and each result meets `E`. -/
def Path (P : Q → Prop) : Prog Q R α → (α → Prop) → Prop
  | .ret a, E => E a
  | .draw _ k, E => ∀ b, Path P (k b) E
  | .ask x k, E => P x ∧ ∀ r, Path P (k r) E
variable {P : Q → Prop}
theorem Path.mono {p : Prog Q R α} {E E'} (h : Path P p E) (i : ∀ a, E a → E' a) : Path P p E' := by
  induction p with
  | ret a => exact i a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Path.bind {p : Prog Q R α} {f : α → Prog Q R β} {E E'} (h : Path P p E) (h' : ∀ a, E a → Path P (f a) E') :
    Path P (p >>= f) E' := by
  induction p with
  | ret a => exact h' a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Path.map {p : Prog Q R α} {f : α → β} {E} (h : Path P p fun a => E (f a)) : Path P (f <$> p) E := h.bind fun _ k => k
theorem Path.asks {p : Prog Q R α} {E} (h : Path P p E) : Asks P p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Path.each {n : ℕ} {f : Fin n → Prog Q R α} {E : Fin n → α → Prop} (h : ∀ i, Path P (f i) (E i)) :
    Path P (each n f) fun v => ∀ i, E i (v i) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    exact (h 0).bind fun a ha => Path.bind (ih fun i => h i.succ) fun v hv i => by
      cases i using Fin.cases
      exacts [ha, hv _]
theorem Path.eachOf {ι : Type} [Fintype ι] {f : ι → Prog Q R α} {E : ι → α → Prop} (h : ∀ i, Path P (f i) (E i)) :
    Path P (eachOf f) fun v => ∀ i, E i (v i) :=
  Path.map ((Path.each (E := fun k => E ((Fintype.equivFin ι).symm k)) fun _ => h _).mono fun v hv i => by
    simpa using hv (Fintype.equivFin ι i))
theorem Path.ite {c : Prop} [Decidable c] {p : Prog Q R α} {a : α} (h : c → Path P p fun _ => True) :
    Path P (if c then p else pure a) fun _ => True := by
  split_ifs with k; exacts [h k, trivial]
theorem Path.serve {h : (x : Q') → σ → Prog Q R (R' x × σ)} {Inv : σ → Prop} (hh : ∀ x s, Inv s → Path P (h x s) fun r => Inv r.2)
    (p : Prog Q' R' α) {s} (i : Inv s) : Path P (p.serve h s) fun r => Inv r.2 := by
  induction p generalizing s with
  | ret a => exact i
  | draw l k ih => exact fun b => ih b i
  | ask c k ih => exact (hh c s i).bind fun r j => ih r.1 j
end Paths

/-! ## The honest parties -/
variable (nm : L → G.Dg)

/-- The links of a run toward its peers carry its name. -/
def Named (s : G.State L) : Prop := ∀ m r, liveOf (s m) = some r → ∀ l ∈ r.peers, nm (r.links l) = G.hashName r.named
/-- The link of a call carries the name of its input. -/
def Carries (y : L × G.Plain) : Prop := nm y.1 = G.hashName y.2.1

variable {nm}
theorem Named.put {s : G.State L} (h : Named nm s) (m) {ρ : G.Run L}
    (k : ∀ r, liveOf ρ = some r → ∀ l ∈ r.peers, nm (r.links l) = G.hashName r.named) : Named nm (update s m ρ) := fun n r e => by
  by_cases c : n = m
  · subst c; rw [update_self] at e; exact k r e
  · rw [update_of_ne c] at e; exact h n r e

theorem path_ask {r : G.Live L} {l} (w) (k : nm (r.links l) = G.hashName r.named) : Path (Carries nm) (r.ask l w) fun _ => True :=
  ⟨k, fun _ => trivial⟩

theorem honest_path (ok : G.Ok) (c : G.Call L) {s : G.State L} (h : Named nm s)
    (hd : ∀ m links i x, c = .inl (.deal m links) → s m = .named i x → ∀ l ∈ (G.holders x.1).erase i, nm (links l) = G.hashName x) :
    Path (Carries nm) (honest c s) fun r => Named nm r.2 ∧
      ∀ m i x, s m = .named i x → (∀ k, c ≠ .inl (.deal m k)) → r.2 m = .named i x := by
  by_cases a : Acts s c
  swap
  · rw [honest_idle a]; exact ⟨h, fun _ _ _ e _ => e⟩
  have other {m ρ} (n : ∀ i x, s m ≠ .named i x) (m' i x) (e : s m' = .named i x) : update s m ρ m' = .named i x := by
    rwa [update_of_ne fun k : m' = m => n i x (k ▸ e)]
  rcases c with (⟨m, i, τ⟩ | ⟨m, salts⟩ | ⟨m, links⟩ | ⟨m, got⟩ | ⟨m, macs⟩) | (m | ⟨m, l, y⟩)
  · rw [honest_start a.1 a.2.1 a.2.2]
    exact fun _ => ⟨h.put m nofun, fun m' i x e _ => other (by simp [a.1]) m' i x e⟩
  · obtain ⟨i, τ, e⟩ := a
    simp only [honest, steps, e, if_true]
    exact ⟨h.put m nofun, fun m' i x d _ => other (by simp [e]) m' i x d⟩
  · obtain ⟨i, x, e⟩ := a
    have k := hd m links i x rfl e
    simp only [honest, steps, e]
    refine Path.bind (.eachOf fun U => .ite fun d => path_ask _ (k _ ?_)) fun _ _ => Path.bind
      (.eachOf fun v => .eachOf fun U => .ite fun d => .map (path_ask _ (k _ ?_))) fun _ _ =>
        ⟨h.put m fun r d => by cases d; exact k, fun m' j x' d n => ?_⟩
    · exact mem_erase.2 ⟨(partner_peer ok d).1, (ok _ U).1 (partner_peer ok d).2⟩
    · exact mem_erase.2 ⟨fun c => d.2.2.1 (c.trans d.1), (ok _ U).1 d.2.1⟩
    · dsimp only; rwa [update_of_ne fun c : m' = m => n links (c ▸ rfl)]
  · obtain ⟨u, e⟩ := a
    have k := h m u (by rw [e]; rfl)
    simp only [honest, steps, e]
    refine Path.bind (.eachOf fun U => .ite fun d => .map (path_ask _ (k _ ?_))) fun _ _ => Path.bind
      (.eachOf fun l => .ite fun d => path_ask _ (k _ d)) fun _ _ =>
        ⟨h.put m fun r d => by cases d; exact k, fun m' j x d _ => other (by simp [e]) m' j x d⟩
    exact mem_erase.2 ⟨d.2.1.symm, (ok _ U).1 ((ok _ U).2 ⟨_, d.1⟩).1⟩
  · obtain ⟨u, e⟩ := a
    have k := h m u (by rw [e]; rfl)
    simp only [honest, steps, e]
    exact Path.bind (.eachOf fun l => .ite fun d => path_ask _ (k _ d)) fun _ _ =>
      ⟨h.put m fun r d => by split_ifs at d <;> cases d <;> exact k, fun m' j x d _ => other (by simp [e]) m' j x d⟩
  · obtain ⟨u, e⟩ := a
    simp only [honest, looks, e]; exact ⟨h, fun _ _ _ e _ => e⟩
  · obtain ⟨u, e, hl⟩ := a
    simp only [honest, looks, e, if_pos hl]
    exact ⟨h m u (by rw [e]; rfl) l hl, fun _ => ⟨h, fun _ _ _ e _ => e⟩⟩

theorem name_path (m salts) {s : G.State L} (h : Named nm s) : Path (Carries nm) (honest (.inl (.name m salts)) s) fun r =>
    Named nm r.2 ∧ (∀ m i x, s m = .named i x → r.2 m = .named i x) ∧
      ∀ a ∈ r.1, ∃ x, r.2 m = .named a.party x ∧ a.name = G.hashName x ∧ a.terms = x.1 := by
  by_cases a : Acts s (.inl (.name m salts))
  swap
  · rw [honest_idle a]; exact ⟨h, fun _ _ _ e => e, nofun⟩
  obtain ⟨i, τ, e⟩ := a
  simp only [honest, steps, e, if_true]
  refine ⟨h.put m nofun, fun m' j x d => ?_, fun a d => by cases d; exact ⟨_, by dsimp only; rw [update_self], rfl, rfl⟩⟩
  dsimp only; rwa [update_of_ne fun c : m' = m => by rw [c, e] at d; cases d]

/-! ## The layer -/
variable {W : G.Wiring}

/-- The name in an origin. -/
abbrev nameOf (l : G.Link G.Origin) : G.Dg := l.1.1
/-- A run that keeps secrets has its name, and a secret for each peer. -/
def Inv (t : G.Kept G.Mark) (s : G.State (G.Link G.Origin)) : Prop := Named nameOf s ∧ ∀ m h mine, t m = some (h, mine) →
  ∃ x, s m = .named h.party x ∧ h.name = G.hashName x ∧ ∀ l ∈ (G.holders x.1).erase h.party, (mine l).isSome

/-- A program below the layer, over its table and the honest parties. -/
abbrev ground (p : Prog (G.Call (G.Link G.Origin) ⊕ G.Pairing G.Mark) (Two Call.Ans fun _ => G.K) α) (T) (s) :=
  (p.serve (keeps fun _ => unif G.K) T).serve honest s

theorem ground_bind {p : Prog (G.Call (G.Link G.Origin) ⊕ G.Pairing G.Mark) (Two Call.Ans fun _ => G.K) α} {f : α → Prog _ _ β} {T s E E'}
    (h : Path (Carries nameOf) (ground p T s) E) (h' : ∀ r, E r → Path (Carries nameOf) (ground (f r.1.1) r.1.2 r.2) E') :
    Path (Carries nameOf) (ground (p >>= f) T s) E' := by
  simp only [ground, serve_seq]; exact h.bind h'
theorem ground_below (c : G.Call (G.Link G.Origin)) (T) {s E} (h : Path (Carries nameOf) (honest c s) E) :
    Path (Carries nameOf) (ground (.ask (.inl c) .ret) T s) fun r => E (r.1.1, r.2) := h.bind fun _ k => k
/-- Code that makes no call of the steps leaves the state as it is. -/
theorem ground_still {p : Prog (G.Call (G.Link G.Origin) ⊕ G.Pairing G.Mark) (Two Call.Ans fun _ => G.K) α} {E}
    (h : Path (fun c => c.isRight) p E) (T s) : Path (Carries nameOf) (ground p T s) fun r => E r.1.1 ∧ r.2 = s := by
  induction p generalizing T with
  | ret a => exact ⟨h, rfl⟩
  | draw l k ih => exact fun b => ih b (h b) T
  | ask c k ih =>
    rcases c with c | y
    · exact absurd h.1 (by simp)
    · cases e : T y with
      | some v => simp only [ground, Prog.serve, keeps, e]; exact ih v (h.2 v) T
      | none => simp only [ground, Prog.serve, keeps, e]; exact fun v => ih v (h.2 v) _

theorem layer_path (ok : G.Ok) (z : Seeds W.κ G.H G.Slot) (c t T) {s} (i : Inv t s) :
    Path (Carries nameOf) (ground (layer (onMarks z) c t) T s) fun r => Inv r.1.1.2 r.2 := by
  have pass (c : G.Call (G.Link G.Origin)) (n : ∀ m k, c ≠ .inl (.deal m k)) :
      Path (Carries nameOf) (ground ((·, t) <$> (onMarks z).below c) T s) fun r => Inv r.1.1.2 r.2 :=
    ground_bind (ground_below c T (honest_path ok c i.1 fun m k _ _ e => absurd e (n m k))) fun r k =>
      ⟨k.1, fun m h mine e => (i.2 m h mine e).imp fun x d => ⟨k.2 m _ x d.1 (n m), d.2⟩⟩
  rcases c with (_ | y | ⟨m, j, τ⟩ | ⟨m, salts⟩ | ⟨m, cts⟩ | ⟨m, got⟩ | ⟨m, macs⟩) | c
  · exact i
  · exact ground_bind ((ground_still (p := .ask (.inr _) .ret) (E := fun _ => True) ⟨rfl, fun _ => trivial⟩ T s)) fun r k => k.2 ▸ i
  · exact pass _ nofun
  · refine ground_bind (ground_below _ T (name_path m salts i.1)) ?_
    rintro ⟨⟨_ | h, T'⟩, s'⟩ ⟨a, b, d⟩
    · exact ⟨a, fun m h mine e => (i.2 m h mine e).imp fun x d => ⟨b m _ x d.1, d.2⟩⟩
    · obtain ⟨x, d1, d2, d3⟩ := d h rfl
      refine ground_bind (ground_still (Path.eachOf (E := fun l (o : Option (W.κ.CT × G.Mark)) =>
        l ∈ (G.holders h.terms).erase h.party → o.isSome) fun l => ?_) T' s') fun r k => ⟨k.2 ▸ a, fun n h' mine e => ?_⟩
      · split_ifs with p q
        exacts [fun _ _ => rfl, fun _ => rfl, fun k => absurd k p]
      · dsimp only at e ⊢
        rw [k.2]
        by_cases c : n = m
        · subst c
          rw [update_self] at e; cases e
          exact ⟨x, d1, d2, fun l hl => by simpa using k.1 l (d3 ▸ hl)⟩
        · rw [update_of_ne c] at e
          exact (i.2 n h' mine e).imp fun x d => ⟨b n _ x d.1, d.2⟩
  · simp only [layer]
    split
    · exact i
    · rename_i h mine e
      obtain ⟨x, d1, d2, d3⟩ := i.2 m h mine e
      refine ground_bind (ground_still (Path.eachOf (E := fun l (a : G.Link G.Origin) => (mine l).isSome → nameOf a = h.name)
        fun l => ?_) T s) fun r k => ?_
      · cases mine l with
        | none => exact nofun
        | some a =>
          simp only [onMarks, pure_bind]
          split_ifs <;> first | exact fun _ => rfl | exact ⟨rfl, fun _ _ => rfl⟩
      · rw [k.2]
        refine ground_bind (ground_below _ _ (honest_path ok _ i.1 fun m' links j x' c d l hl => ?_)) fun u k' =>
          ⟨k'.1, fun n h' mine' e' => ?_⟩
        · cases c; cases d1.symm.trans d; exact (k.1 l (d3 l hl)).trans d2
        · have c : n ≠ m := fun c => by subst c; simp at e'
          dsimp only at e'
          rw [update_of_ne c] at e'
          exact (i.2 n h' mine' e').imp fun x d => ⟨k'.2 n _ x d.1 fun _ q => c (by cases q; rfl), d.2⟩
  · exact pass _ nofun
  · exact pass _ nofun
  · exact pass _ nofun

theorem serve_path (ok : G.Ok) (z : Seeds W.κ G.H G.Slot) (A : Network W α) (t T) {s} (i : Inv t s) :
    Path (Carries nameOf) (ground (A.serve (layer (onMarks z)) t) T s) fun _ => True := by
  induction A generalizing t T s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b t T i
  | ask c k ih => exact ground_bind (layer_path ok z c t T i) fun r j => ih _ _ _ j

theorem inner_asks (ok : G.Ok) (A : Network W α) : Asks (Carries nameOf) (play (inner A)) := fun z => by
  have := serve_path ok z A (fun _ => none) (fun _ => none) (s := blank G _) ⟨fun _ _ h => (nomatch h), fun _ _ _ h => nomatch h⟩
  show Asks _ (Prog.serve honest (aside _ _) _)
  rw [aside, serve_map, serve_map, serve_map]
  exact .map _ (.map _ this.asks)

end Single
open Common Setting

theorem oneName : OneName := fun G ok W A n out => by
  refine Single.oneKey_map _ (Single.oneKey_serve W.F n (fun h : G.Origin × Sym2 G.H => (h.1.1, h.2)) (Asks.map _ ?_) _ nofun)
  refine Asks.via (fun y k => ?_) (Single.inner_asks ok A)
  unfold hashed reach
  split_ifs
  exacts [⟨Prod.ext k rfl, fun _ => trivial⟩, trivial]

end SeedEngine.Setup.Proof
