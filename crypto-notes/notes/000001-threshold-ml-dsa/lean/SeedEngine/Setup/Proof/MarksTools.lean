import SeedEngine.Setup.Proof.Goals
/-! The layer for pair keys over marks, with any way to reach the hash, the links and the steps. -/
noncomputable section
namespace SeedEngine.Setup.Proof.Marking
open Finset Classical Common Common.Hop Setting
open Function hiding eval
open GyreHelped.Links (eachOf Nil Key)
open GyreHelped.Links.Kem (Ask Seeds Client seeds owner opener)
open SeedEngine.Keyed (fetch answering)
open scoped ENNReal

/-! ## General tools -/
section Tools
variable {Q Q' Z σ τ α β ι : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

theorem via_eachOf [Fintype ι] (k : (x : Q) → Prog Q' R' (R x)) (f : ι → Prog Q R α) :
    (eachOf f).via k = eachOf fun i => (f i).via k := by simp only [eachOf, via_map, via_each]
theorem eachOf_pure [Fintype ι] (v : ι → α) : eachOf (fun i => (pure (v i) : Prog Q R α)) = pure v := by
  simp only [eachOf, each_pure, map_pure, Equiv.symm_apply_apply]
theorem eachOf_map [Fintype ι] (f : ι → Prog Q R α) (g : α → β) :
    eachOf (fun i => g <$> f i) = (fun v i => g (v i)) <$> eachOf f := by
  simp only [eachOf, each_map _ fun _ => g, Functor.map_map]
theorem via_ask (k : (x : Q) → Prog Q' R' (R x)) (x : Q) : (Prog.ask x .ret).via k = k x := via_call k x

theorem leaves_bind {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {k : α → Prog Q R β} (hp : Leaves P p)
    (hk : ∀ a, P a → Leaves P' (k a)) : Leaves P' (p >>= k) := by
  show Leaves P' (p.bind k)
  induction p with
  | ret a => exact hk a hp
  | draw l f ih => exact fun b => ih b (hp b)
  | ask x f ih => exact fun b => ih b (hp b)
theorem leaves_each {n : ℕ} {P : Fin n → α → Prop} {f : Fin n → Prog Q R α} (h : ∀ i, Leaves (P i) (f i)) :
    Leaves (fun v => ∀ i, P i (v i)) (each n f) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    exact leaves_bind (h 0) fun a ha => leaves_bind (ih fun i => h i.succ) fun v hv i => by
      cases i using Fin.cases
      exacts [ha, hv _]
theorem leaves_eachOf [Fintype ι] {P : ι → α → Prop} {f : ι → Prog Q R α} (h : ∀ i, Leaves (P i) (f i)) :
    Leaves (fun v => ∀ i, P i (v i)) (eachOf f) :=
  leaves_bind (leaves_each (P := fun k => P ((Fintype.equivFin ι).symm k)) fun _ => h _) fun v hv i => by
    simpa using hv (Fintype.equivFin ι i)

/-- A program with no call, under any host. -/
theorem lawWith_closed (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Empty Nil α) (s : σ) :
    lawWith h (p.via fun e => e.elim) s = (fixed (fun _ => ()) p).map (·, s) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, s) a).symm
  | draw l k ih => simp only [Prog.via, lawWith, fixed, ih, PMF.map_bind]
  | ask x => exact x.elim
/-- Calls that a function answers, under any host. -/
theorem lawWith_answered (h : (x : Q) → σ → PMF (R x × σ)) (g : (z : Z) → V z) (p : Prog Z V α) (s : σ) :
    lawWith h (p.via fun z => pure (g z)) s = (fixed g p).map (·, s) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, s) a).symm
  | draw l k ih => simp only [Prog.via, lawWith, fixed, ih, PMF.map_bind]
  | ask x k ih => exact ih _
theorem fixed_leaves {P : α → Prop} (g : (z : Z) → V z) {p : Prog Z V α} (h : Leaves P p) : ∀ a ∈ (fixed g p).support, P a := by
  intro a ha
  rw [fixed_eq_lawWith, PMF.mem_support_map_iff] at ha
  obtain ⟨r, hr, rfl⟩ := ha
  exact lawWith_leaves h _ r hr
theorem fixed_seq (g : (z : Z) → V z) (p : Prog Z V α) (k : α → Prog Z V β) :
    fixed g (p >>= k) = (fixed g p).bind fun a => fixed g (k a) := by
  show fixed g (p.bind k) = _
  induction p with
  | ret a => simp only [Prog.bind, fixed, PMF.pure_bind]
  | draw μ k ih => simp only [Prog.bind, fixed, ih, PMF.bind_bind]
  | ask c k ih => exact ih _
theorem fixed_map (g : (z : Z) → V z) (f : α → β) (p : Prog Z V α) : fixed g (f <$> p) = (fixed g p).map f := fixed_seq g p _
theorem fixed_serve (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (s : σ) :
    fixed g (p.serve h s) = lawWith (fun x s => fixed g (h x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw μ k ih => simp only [Prog.serve, fixed, lawWith, ih]
  | ask c k ih => exact (fixed_seq g (h c s) _).trans (by simp only [lawWith, ih])
theorem fixed_via (g : (z : Z) → V z) {k : (x : Q) → Prog Z V (R x)} (hk : ∀ x, NoDraw (k x)) (p : Prog Q R α) :
    fixed g (p.via k) = fixed (fun x => eval g (k x)) p := by
  induction p with
  | ret a => rfl
  | draw μ f ih => simp only [Prog.via, fixed, ih]
  | ask c f ih => exact (fixed_seq g (k c) _).trans (by rw [fixed_eval g (hk c), PMF.pure_bind, ih]; rfl)

/-- Two hosts that give equal answers from related states. -/
theorem run_rel {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Inv : σ → τ → Prop}
    (step : ∀ x s t, Inv s t → Coupled (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (h x s) (h' x t))
    (p : Prog Q R α) {s : σ} {t : τ} (hs : Inv s t) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact .pure ⟨rfl, hs⟩
  | draw l k ih =>
    simpa [lawWith] using (Coupled.refl l).bind (Rel₂ := fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2)
      (f := fun b => lawWith h (k b) s) (f' := fun b => lawWith h' (k b) t) fun b b' e => e ▸ ih b hs
  | ask x k ih =>
    simpa [lawWith] using (step x s t hs).bind (Rel₂ := fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2)
      (f := fun r => lawWith h (k r.1) r.2) (f' := fun r => lawWith h' (k r.1) r.2) fun r r' e => e.1 ▸ ih r.1 e.2
end Tools

variable {G : Setting} {W : G.Wiring} {Q Q' E E' L α : Type} {R : Q → Type} {R' : Q' → Type}

/-- On fixed answers each step is a move. -/
theorem fixed_move (g : Fn G L) {s : G.State L} {c : G.Call L} {r} (hr : r ∈ (fixed g (honest c s)).support) :
    ∃ U, Move g s c r.1 r.2 U := by
  rcases honest_move s c with ⟨m, i, τ, rfl, a, b, d⟩ | ⟨n, k⟩
  · rw [honest_start a b d, fixed_map, PMF.mem_support_map_iff] at hr
    obtain ⟨x, -, rfl⟩ := hr
    exact ⟨_, .start m i τ x a b d⟩
  · rw [fixed_eval g n, PMF.mem_support_pure_iff] at hr
    exact ⟨_, hr ▸ k g⟩

/-! ## Boxes -/

/-- The box with its calls answered by `k`. -/
def boxVia (b : Box W Q R E L) (k : (x : Q) → Prog Q' R' (R x)) : Box W Q' R' E L :=
  ⟨b.ek, fun x => (b.enc x).via k, fun j c => (b.dec j c).via k, b.known, fun y => (b.hash y).via k, fun y => (b.link y).via k,
    fun c => (b.below c).via k⟩

theorem layer_via [Nonempty L] (b : Box W Q R E L) (k : (x : Q) → Prog Q' R' (R x)) (c t) :
    (layer b c t).via k = layer (boxVia b k) c t := by
  rcases c with (_ | _ | _ | ⟨m, salts⟩ | ⟨m, cts⟩ | _ | _) | c
  case inl.name =>
    simp only [layer, boxVia, via_bind]
    congr 1; funext a
    cases a with
    | none => rfl
    | some h =>
      simp only [via_bind, via_pure, via_eachOf]
      congr 2; funext l
      split_ifs <;> simp
  case inl.deal =>
    simp only [layer, boxVia]
    split
    · rfl
    · simp only [via_bind, via_map, via_eachOf]
      congr 2; funext l
      split <;> simp
  all_goals simp [layer, boxVia]

/-- An input of the hash with its secrets read through `φ`. -/
def onPair (φ : E → E') (y : G.Pairing E) : G.Pairing E' := (y.1, y.2.1, φ y.2.2.1, φ y.2.2.2)
/-- The kept secrets read through `φ`. -/
def onKept (φ : E → E') (t : G.Kept E) : G.Kept E' := fun m => (t m).map fun u => (u.1, fun l => (u.2 l).map φ)

theorem layer_map [Nonempty L] (φ : E → E') (b : Box W Q R E L) (b' : Box W Q R E' L) (h1 : b'.ek = b.ek)
    (h2 : ∀ x, b'.enc x = Prod.map id φ <$> b.enc x) (h3 : ∀ j c, b'.dec j c = φ <$> b.dec j c)
    (h4 : ∀ k, b'.known k = φ (b.known k)) (h5 : ∀ y, b'.hash (onPair φ y) = b.hash y) (h6 : ∀ y, b'.link (onPair φ y) = b.link y)
    (h7 : b'.below = b.below) (c t) :
    (fun r => (r.1, onKept φ r.2)) <$> layer b c t = layer b' c (onKept φ t) := by
  rcases c with (_ | z | _ | ⟨m, salts⟩ | ⟨m, cts⟩ | _ | _) | c
  case inl.hash => simp only [layer, ← h5, onPair, h4, Functor.map_map]
  case inl.name =>
    simp only [layer, h7, _root_.map_bind]
    congr 1; funext a
    cases a with
    | none => rfl
    | some h =>
      have : (fun l => if l ∈ (G.holders h.terms).erase h.party then some <$> (if c : l ∈ G.corrupt then
          Prod.map id b'.known <$> sample (W.κ.encaps (W.ek h.terms l)) else b'.enc (m, ⟨l, c⟩)) else pure none) =
          fun l => Option.map (Prod.map id φ) <$> if l ∈ (G.holders h.terms).erase h.party then some <$> (if c : l ∈ G.corrupt then
          Prod.map id b.known <$> sample (W.κ.encaps (W.ek h.terms l)) else b.enc (m, ⟨l, c⟩)) else pure none := by
        funext l
        split_ifs
        · simp only [Functor.map_map]; congr 1; funext x; simp [Prod.map, h4]
        · simp only [Functor.map_map, h2]; rfl
        · rfl
      simp only [this, eachOf_map, bind_map_left, _root_.map_bind, map_pure]
      congr 1; funext out
      congr 2
      · congr 2; funext l; cases out l <;> rfl
      · funext n
        by_cases e : n = m
        · subst e; simp only [onKept, update_self, Option.map_some]; congr 2; funext l; cases out l <;> rfl
        · simp only [onKept, update_of_ne e]
  case inl.deal =>
    simp only [layer, onKept]
    cases e : t m with
    | none => rfl
    | some u =>
      simp only [Option.map_some, _root_.map_bind, Functor.map_map, h7]
      congr 1
      · congr 1; funext l
        cases u.2 l with
        | none => rfl
        | some a =>
          simp only [Option.map_some, h3, bind_map_left, ← h6, onPair]
          congr 1; funext x; split_ifs <;> rfl
      · funext links; congr 1; funext x; congr 1; funext n
        by_cases e : n = m
        · subst e; simp [onKept]
        · simp only [onKept, update_of_ne e]
  all_goals simp [layer, h1, h7]

/-! ## The box on marks -/
variable (z : Seeds W.κ G.H G.Slot)

/-- The mark that a ciphertext gives. -/
def mark (j : G.H) (c : W.κ.CT) : G.Mark :=
  (owner Slot.host (fun x => (z.links x).1) j c).elim (.inr (W.κ.decaps (z.keys j).2 c)) .inl

/-- The box on marks, with any hash, links and steps. -/
def markBox (hash : G.Pairing G.Mark → Prog Q R G.K) (link : G.Pairing G.Mark → Prog Q R L)
    (below : (c : G.Call L) → Prog Q R c.Ans) : Box W Q R G.Mark L where
  ek j := (z.keys j).1
  enc x := pure ((z.links x).1, .inl ((owner Slot.host (fun x => (z.links x).1) x.host (z.links x).1).getD x))
  dec j c := pure (mark z j c)
  known := .inr
  hash := hash
  link := link
  below := below

theorem markBox_via (hash : G.Pairing G.Mark → Prog Q R G.K) (link : G.Pairing G.Mark → Prog Q R L) (below)
    (k : (x : Q) → Prog Q' R' (R x)) : boxVia (markBox z hash link below) k =
    markBox z (fun y => (hash y).via k) (fun y => (link y).via k) fun c => (below c).via k := rfl

/-- The ciphertexts and secrets of a run. -/
def sends (m : G.Id) (h : G.Head) : Prog Q R (G.H → Option (W.κ.CT × G.Mark)) :=
  eachOf fun l => if l ∈ (G.holders h.terms).erase h.party then
    some <$> if c : l ∈ G.corrupt then Prod.map id .inr <$> sample (W.κ.encaps (W.ek h.terms l))
      else pure ((z.links (m, ⟨l, c⟩)).1, .inl ((owner Slot.host (fun x => (z.links x).1) l (z.links (m, ⟨l, c⟩)).1).getD (m, ⟨l, c⟩)))
    else pure none
/-- Their distribution. -/
def sendsLaw (m : G.Id) (h : G.Head) : PMF (G.H → Option (W.κ.CT × G.Mark)) := fixed (V := Nil) (fun _ => ()) (sends z m h)

theorem lawWith_sends {σ : Type} (k : (x : Q) → σ → PMF (R x × σ)) (m h) (s : σ) :
    lawWith k (sends z m h) s = (sendsLaw z m h).map (·, s) := by
  rw [sendsLaw, ← lawWith_closed k]
  congr 1
  simp only [sends, via_eachOf]
  congr 1; funext l
  split_ifs <;> simp

/-- Each peer has a secret, which is a slot if the peer is honest. -/
def Marked (h : G.Head) (mine : G.H → Option G.Mark) : Prop :=
  ∀ l ∈ (G.holders h.terms).erase h.party, ∃ e, mine l = some e ∧ (l ∉ G.corrupt → e.isLeft)

theorem sends_marked (m h) : ∀ out ∈ (sendsLaw z m h).support, Marked h fun l => (out l).map Prod.snd := fun out ho => by
  have := fixed_leaves _ (leaves_eachOf (P := fun l (o : Option (W.κ.CT × G.Mark)) => l ∈ (G.holders h.terms).erase h.party →
    ∃ e, o.map Prod.snd = some e ∧ (l ∉ G.corrupt → e.isLeft)) fun l => ?_) out ho
  · exact this
  · split_ifs with a b
    · exact fun _ _ => ⟨_, rfl, fun k => absurd b k⟩
    · exact fun _ => ⟨_, rfl, fun _ => rfl⟩
    · exact fun k => absurd k a

/-- The input of the hash for the peer `l`. -/
def entry (h : G.Head) (cts : G.H → W.κ.CT) (l : G.H) (e : G.Mark) : G.Pairing G.Mark :=
  (h.name, s(h.party, l), if h.party < l then (e, mark z h.party (cts l)) else (mark z h.party (cts l), e))

variable [Nonempty L] (hash : G.Pairing G.Mark → Prog Q R G.K) (link : G.Pairing G.Mark → Prog Q R L)
  (below : (c : G.Call L) → Prog Q R c.Ans)

theorem layer_name (m salts t) : layer (markBox z hash link below) (.inl (.name m salts)) t =
    below (.inl (.name m salts)) >>= fun
      | none => pure (none, t)
      | some h => (fun out => (some (h, fun l => (out l).map Prod.fst), update t m (some (h, fun l => (out l).map Prod.snd)))) <$>
          sends z m h := by
  simp only [layer]
  congr 1; funext a
  cases a <;> rfl
theorem layer_deal {m cts t h mine} (e : t m = some (h, mine)) : layer (markBox z hash link below) (.inl (.deal m cts)) t =
    eachOf (fun l => (mine l).elim (pure (Classical.arbitrary L)) fun e => link (entry z h cts l e)) >>= fun links =>
      (·, update t m none) <$> below (.inl (.deal m links)) := by
  simp only [layer, e]
  congr 2; funext l
  cases mine l <;> rfl
theorem layer_deal_none {m cts t} (e : t m = none) : layer (markBox z hash link below) (.inl (.deal m cts)) t = pure (none, t) := by
  simp only [layer, e]

end SeedEngine.Setup.Proof.Marking
