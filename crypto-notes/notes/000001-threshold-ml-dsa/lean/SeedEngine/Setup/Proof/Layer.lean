import SeedEngine.Setup.Proof.Ahead
/-! The ideal world for a KEM is the ideal world for ideal pair keys, seen through the layer. -/
noncomputable section
namespace SeedEngine.Setup.Proof
open Finset Classical Common Common.Hop Setting
open Function hiding eval
open GyreHelped.Links (eachOf Nil Key)
open GyreHelped.Links.Kem (Ask Seeds Client seeds owner opener)
open SeedEngine.Keyed (fetch answering)
open scoped ENNReal
namespace Net

variable {G : Setting}

theorem idealWith_law {B α : Type} {RB : B → Type} (opens : B → Option (G.Id × G.H × G.Terms)) (S : G.Simulator B RB)
    (A : Prog (B ⊕ G.Look) (Two RB Look.Ans) α) :
    (idealWith opens S).law A = S.first.bind fun s => G.func.law (Prod.fst <$> A.serve (front opens S) s) := by
  simp only [Env.law_serve]
  simp only [Env.law, idealWith, Env.served, PMF.bind_bind]

/-- Two hosts that differ only at calls that the program does not make. -/
theorem serve_congr {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {h h' : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (e : ∀ x s, o x = false → h x s = h' x s) {p : Prog Q R α} (n : p.Calls o 0) (s : σ) : p.serve h s = p.serve h' s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (n b) s)
  | ask x k ih =>
    have ox : o x = false := by simpa using n.1
    simp only [Prog.serve, e x s ox]
    exact congrArg _ (funext fun r => ih r.1 (by simpa using n.2 r.1) r.2)

/-- The state below the layer. -/
abbrev Below (G : Setting) := (G.simulator G.Origin).σ × (G.Pairing G.Mark → Option G.K)

/-- The ideal world for ideal pair keys, beside the random function on marks. -/
def beside : (c : G.Call (G.Link G.Origin) ⊕ G.Pairing G.Mark) → Below G →
    Prog G.Both Both.Ans (Two Call.Ans (fun _ => G.K) c × Below G)
  | .inl c, s => (fun r => (r.1, r.2, s.2)) <$> front Step.opens (G.simulator G.Origin) c s.1
  | .inr y, s => (fun r => (r.1, s.1, r.2)) <$> fetch (fun _ => unif G.K) y s.2

/-- Starts and looks. -/
def seen : G.Call (G.Link G.Origin) ⊕ G.Pairing G.Mark → Bool
  | .inl (.inl (.start ..)) | .inl (.inr _) => true
  | _ => false

theorem via_fetch {Z Q Q' : Type} {V : Z → Type} {R : Q → Type} {R' : Q' → Type} (ν : (z : Z) → PMF (V z)) (z T)
    (g : (x : Q) → Prog Q' R' (R x)) : (fetch ν z T).via g = fetch ν z T := by
  unfold fetch; split <;> rfl
theorem serve_keeps {Z Q Q' σ : Type} {V : Z → Type} {R : Q → Type} {R' : Q' → Type} (ν : (z : Z) → PMF (V z)) (z T)
    (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (s) : (keeps ν (.inr z) T).serve g s = (·, s) <$> fetch ν z T := by
  unfold keeps fetch; dsimp only; split <;> rename_i e <;> simp only [e] <;> rfl

theorem marks_beside (c s) (h : seen c = false) :
    (underMarks c s).via (fun a => (.ask (.inr a) .ret : Prog G.Both Both.Ans Unit)) = beside c s := by
  rcases c with ((_ | _ | _ | _ | _) | _) | y
  all_goals first
    | (cases h; done)
    | (simp only [underMarks, beside, via_map, via_fetch]; done)
    | (simp only [underMarks, beside, via_map]; rfl)

variable {W : G.Wiring}

theorem layer_unseen (z : Seeds W.κ G.H G.Slot) (w : Wire W) (t) (h : w.opens = none) : (layer (onMarks z) (.inl w) t).Calls seen 0 := by
  have one {c : G.Call (G.Link G.Origin) ⊕ G.Pairing G.Mark} (h : seen c = false) :
      (Prog.ask c .ret : Prog _ (Two Call.Ans fun _ => G.K) _).Calls seen 0 := ⟨by simp [h], fun _ => trivial⟩
  rcases w with _ | y | ⟨m, j, τ⟩ | ⟨m, salts⟩ | ⟨m, cts⟩ | ⟨m, got⟩ | ⟨m, macs⟩
  · trivial
  · exact (one rfl).map
  · cases h
  · refine Prog.Calls.bind (a := 0) (b := 0) (one rfl) fun a => ?_
    cases a with
    | none => trivial
    | some h =>
      refine Prog.Calls.bind (a := 0) (b := 0) (calls_eachOf fun l => ?_) fun _ => trivial
      split_ifs
      exacts [fun _ => trivial, trivial, trivial]
  · simp only [layer]
    split
    · trivial
    · refine Prog.Calls.bind (a := 0) (b := 0) (calls_eachOf fun l => ?_) fun _ => (one rfl).map
      split
      · trivial
      · simp only [onMarks, pure_bind]
        split_ifs <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
  · exact (one rfl).map
  · exact (one rfl).map

theorem front_wired (c) (z : Seeds W.κ G.H G.Slot) (t) (s : Below G) : front Wire.opens (wiredSimulator W) c (z, t, s) =
    (fun r => (r.1.1, z, r.1.2, r.2)) <$> (layer (onMarks z) c t).serve beside s := by
  rcases c with w | c
  · cases h : w.opens with
    | none =>
      simp only [front, h, wiredSimulator, via_map, via_serve]
      rw [serve_congr marks_beside (layer_unseen z w t h)]
    | some y =>
      cases w <;> cases h
      simp only [front, Wire.opens, wiredSimulator, layer, onMarks, Prog.serve, underMarks, beside, Step.opens,
        Prog.bind_eq, Prog.map_eq, Prog.bind_assoc, Prog.bind]
      exact congrArg _ (funext fun _ => via_bind _ _ _)
  · rfl

theorem serve_fst_abs {Q Q' α σ τ : Type} {R : Q → Type} {R' : Q' → Type} (abs : σ → τ) {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {h' : (x : Q) → τ → Prog Q' R' (R x × τ)} (e : ∀ x s, (fun r => (r.1, abs r.2)) <$> h x s = h' x (abs s)) (p : Prog Q R α) (s : σ) :
    Prod.fst <$> p.serve h s = Prod.fst <$> p.serve h' (abs s) := by rw [← serve_abs abs e, Functor.map_map]

theorem aside_front {α : Type} (p : Prog (G.Call (G.Link G.Origin) ⊕ G.Pairing G.Mark) (Two Call.Ans fun _ => G.K) α) (u T) :
    (fun r => r.1.1) <$> (p.serve (keeps fun _ => unif G.K) T).serve (front Step.opens (G.simulator G.Origin)) u =
      Prod.fst <$> p.serve beside (u, T) := by
  rw [serve_serve_pair, Functor.map_map]
  refine serve_fst_abs Prod.swap (h' := beside) (fun x s => ?_) p (T, u)
  rcases x with c | y
  · simp only [keeps, serve_map, serve_call, Functor.map_map, beside]; rfl
  · simp only [Functor.map_map, beside]
    exact (congrArg _ (serve_keeps _ y s.1 _ s.2)).trans (Functor.map_map ..)

theorem through_at {α : Type} (A : Network W α) (z : Seeds W.κ G.H G.Slot) (u : (G.simulator G.Origin).σ) :
    Prod.fst <$> A.serve (front Wire.opens (wiredSimulator W)) (z, fun _ => none, u, fun _ => none) =
      Prod.fst <$> (aside (fun _ => unif G.K) (Prod.fst <$> A.serve (layer (onMarks z)) fun _ => none)).serve
        (front Step.opens (G.simulator G.Origin)) u := by
  rw [aside, serve_map, Functor.map_map, aside_front, serve_map, serve_serve_pair, Functor.map_map, Functor.map_map]
  refine (serve_fst_abs (fun u : G.Kept G.Mark × Below G => (z, u)) (h' := front Wire.opens (wiredSimulator W))
    (fun x s => ?_) A (_, _)).symm
  rw [Functor.map_map]; exact (front_wired x z s.1 s.2).symm

end Net
open Net

variable {G : Setting} {W : G.Wiring}
theorem through : Through W := fun α A => by
  have e : (wiredSimulator W).first = (seeds W.κ Slot.host).map
      fun z => (z, fun _ => none, (fun _ => .unused, fun _ => none), fun _ => none) :=
    congrArg (PMF.bind _) (funext fun z => PMF.pure_map _ _)
  rw [wiredIdeal, idealWith_law, Setting.inner, Env.law_sample_seq, e]
  refine (PMF.bind_map ..).trans (congrArg _ (funext fun z => ?_))
  rw [ideal, idealWith_law]
  have k {σ β : Type} {μ : PMF σ} {u : σ} (h : μ = .pure u) (f : σ → PMF β) : μ.bind f = f u := by rw [h, PMF.pure_bind]
  rw [k (μ := (G.simulator G.Origin).first) rfl]
  exact congrArg G.func.law (through_at A z _)

end SeedEngine.Setup.Proof
