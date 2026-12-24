import Nunatak.Whole.Proof.Ideal
import Nunatak.Whole.Proof.Front
/-! # Key generation with a planted public key

The reduction lacks the secret key of run 0 and the honest pair's records there. Its state, filled with
that key and the table of those records, is the state of the ideal game, and the forger's calls see no difference. -/
noncomputable section
namespace Nunatak.Whole
open Classical Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Keygen
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : FieldQ} {κ : Kem} {F : Field₂} {M : EtaMac} {L : ℕ} {Y : Type} [Fintype Y] [Nonempty Y] (c : Party)
  (prf : PairKey → Name → Y × KRec G) (expandA : Rho → Mat) (a : Rho × Mat) (t : Vec 6 Fq) (s : Pair)

/-- The functionality's state with the key `s` and the table `τ` in run 0. -/
def fill {Y : Type} (τ : Sid → Option Y) (f : ℕ → IRun Y) : ℕ → IRun Y :=
  update f 0 { f 0 with key := (f 0).key.map fun _ => (a, s), table := τ }
theorem fill_ne {Y : Type} (τ : Sid → Option Y) (f : ℕ → IRun Y) {k : ℕ} (h : k ≠ 0) : fill a s τ f k = f k :=
  update_of_ne h _ _
theorem fill_self {Y : Type} (τ : Sid → Option Y) (f : ℕ → IRun Y) :
    fill a s τ f 0 = { f 0 with key := (f 0).key.map fun _ => (a, s), table := τ } := update_self ..
theorem fill_update {Y : Type} (τ : Sid → Option Y) (f : ℕ → IRun Y) {k : ℕ} (h : k ≠ 0) (x : IRun Y) :
    fill a s τ (update f k x) = update (fill a s τ f) k x := by
  rw [fill, fill, update_of_ne h.symm, update_comm h]
theorem fill_update_self {Y : Type} (τ : Sid → Option Y) (f : ℕ → IRun Y) (x : IRun Y) :
    fill a s τ (update f 0 x) = update (fill a s τ f) 0 { x with key := x.key.map fun _ => (a, s), table := τ } := by
  simp only [fill, update_self, update_idem]
theorem planted_fill {Y Q : Type} {R : Q → Type} [Fintype Y] [Nonempty Y] (τ : Sid → Option Y) (y : IAsk) (f : ℕ → IRun Y) :
    (fun r => (r.1, fill a s τ r.2)) <$> planted (R := R) expandA (a, t) 0 y f =
      planted expandA (a, t) s y (fill a s τ f) := by
  cases y with
  | key k =>
    by_cases e : k = 0
    · subst e
      simp only [planted, if_true, map_pure, fill_update_self, fill_self, Option.map_some]
    · simp only [planted, if_neg e, ideal, fill_ne a s τ f e]
      split
      · rfl
      · simp only [map_bind, map_pure, fill_update a s τ f e]
  | name k p q =>
    by_cases e : k = 0
    · subst e
      simp only [planted, ideal, map_pure, fill_self, Option.isSome_map]
      split
      · rw [fill_update_self]
      · rfl
    · simp only [planted, ideal, map_pure, fill_ne a s τ f e]
      split
      · rw [fill_update a s τ f e]
      · rfl
  | keep k i =>
    by_cases e : k = 0
    · subst e
      simp only [planted, ideal, map_pure, fill_self]
      split
      · rw [fill_update_self]
      · rfl
    · simp only [planted, ideal, map_pure, fill_ne a s τ f e]
      split
      · rw [fill_update a s τ f e]
      · rfl
/-- A call that reads no share and no record of run 0. -/
def Clear : KeyCall G κ Y → Prop
  | .inr (.share k _) => k ≠ 0
  | .inr (.batch k ..) => k ≠ 0
  | _ => True
theorem host_fill (τ) (x : KeyCall G κ Y) (hx : Clear x) (u : KeyState G κ Y) :
    (fun r => (r.1, r.2.1, fill a s τ r.2.2)) <$> plantedHost c prf expandA (a, t) 0 x u =
      plantedHost c prf expandA (a, t) s x (u.1, fill a s τ u.2) := by
  rcases x with x | roles | ⟨k, i, bad, honest⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩
  · rfl
  · simp only [plantedHost, idealHost, map_bind, map_pure]
  · simp only [plantedHost]
    rcases u.1[k]? with _ | sr
    · rfl
    · simp only [map_bind, map_pure]
      rw [← serve_abs (fill a s τ) ?_ (simDeliver prf c expandA k i bad honest sr) u.2, bind_map_left]
      rintro (y | y) f
      · rfl
      · exact planted_fill expandA a t s τ y f
  · simp only [plantedHost, idealHost, map_pure, fill_ne a s τ u.2 hx]
  · simp only [plantedHost, idealHost, fill_ne a s τ u.2 hx]
    split
    · rfl
    split
    · rfl
    split
    swap; · rfl
    split
    · rfl
    simp only [map_bind, map_pure, fill_update a s τ u.2 hx]
  · rfl
/-- Key generation as the reduction plays it, with `d` as the secret key of run 0. -/
def playedWith (pk : Nunatak.Key) (d : Pair) (x : KeyCall G κ Y) (u : KeyState G κ Y × KeyTable G κ) :
    Prog Empty (fun _ => Unit) (KeyReply G κ Y x × KeyState G κ Y × KeyTable G κ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$>
    (plantedHost c prf expandA pk d x u.1).serve (fun y T => keeps Keygen.Call.law (.inr y) T) u.2
/-- The state of the ideal game from that of the reduction. -/
def filled (τ : Sid → Option Y) (u : KeyState G κ Y × KeyTable G κ) : KeyState G κ Y × KeyTable G κ :=
  ((u.1.1, fill a s τ u.1.2), u.2)
theorem played_fill (τ) (x : KeyCall G κ Y) (hx : Clear x) (u) :
    (fun r => (r.1, filled a s τ r.2)) <$> playedWith c prf expandA (a, t) 0 x u =
      playedWith c prf expandA (a, t) s x (filled a s τ u) := by
  simp only [playedWith, filled, ← host_fill c prf expandA a t s τ x hx, serve_map, Functor.map_map]
/-- The reads of shares and records. -/
def isRead : KeyCall G κ Y → Bool | .inr (.share ..) | .inr (.batch ..) => true | _ => false
omit [Fintype Y] [Nonempty Y] in
theorem clear_of {x : KeyCall G κ Y} (h : isRead x = false) : Clear x := by
  rcases x with x | _ | _ | _ | _ | _ <;> first | trivial | cases h
theorem blind_fill {α : Type} (τ) {p : KeyProg G κ Y α} (hp : p.Calls isRead 0) (u) :
    p.serve (playedWith c prf expandA (a, t) s) (filled a s τ u) =
      (fun r => (r.1, filled a s τ r.2)) <$> p.serve (playedWith c prf expandA (a, t) 0) u :=
  (serve_abs_clear (filled a s τ) (Inv := fun _ => True) (fun x u hx _ => played_fill c prf expandA a t s τ x (clear_of hx) u)
    (fun _ _ _ _ => leaves_all (fun _ => trivial) _) hp trivial).symm
/-- A program over a front, as the reduction plays it. -/
theorem played_serve {X : Runs L} {S Q : Type} {R : Q → Type} (front : (x : X.O) → S → KeyProg G κ Y (X.RO x × S)) (pk x u) :
    played (R := R) c prf expandA front pk x u =
      shut ((fun r => (r.1.1, r.1.2, r.2)) <$> (front x u.1).serve (playedWith c prf expandA pk 0) u.2) := by
  rw [played, serve_serve_pair, Functor.map_map, shut_map, shut, via_serve]
  congr 2
  funext y v
  rw [playedWith, via_map, via_serve]
  congr 2
  funext y T
  simp only [keeps]
  split <;> rfl

/-! ## The honest pair's records -/
/-- Both honest parties of run 0 may keep their shares. -/
def Held {Y : Type} (f : ℕ → IRun Y) : Prop := (f 0).named.isSome ∧ ∀ i ≠ c, (f 0).kept i
theorem held_planted {Y Q : Type} {R : Q → Type} [Fintype Y] [Nonempty Y] (pk d) (y : IAsk) (f : ℕ → IRun Y) (h : Held c f) :
    Leaves (fun r => Held c r.2) (planted (R := R) expandA pk d y f) := by
  by_cases e : runOf y = 0
  swap
  · have : planted (R := R) expandA pk d y f = ideal expandA y f := by
      cases y
      · exact if_neg e
      all_goals rfl
    rw [this]
    exact leaves_mono (ideal_apart expandA y f) fun r hr => by rw [Held, hr 0 (Ne.symm e)]; exact h
  cases y with
  | key k => cases e; simp only [planted, runOf, if_true]; simpa [Leaves, Held, pure, runOf] using h
  | name k p q =>
    cases e
    show Held c (if _ then _ else _)
    split
    · simpa [Held, runOf] using h.2
    · exact h
  | keep k i =>
    cases e
    show Held c (if _ then _ else _)
    split
    · refine ⟨by simpa [runOf] using h.1, fun i' hi => ?_⟩
      simp only [runOf, update_self, update_apply]
      split
      · rfl
      · exact h.2 i' hi
    · exact h
theorem held_host (pk d) (x : KeyCall G κ Y) (u : KeyState G κ Y) (h : Held c u.2) :
    Leaves (fun r => Held c r.2.2) (plantedHost c prf expandA pk d x u) := by
  rcases x with x | roles | ⟨k, i, bad, honest⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩
  · exact fun _ => h
  · exact leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => h
  · simp only [plantedHost]
    rcases u.1[k]? with _ | sr
    · exact h
    · refine leaves_bind (leaves_serve (Inv := Held c) ?_ _ h) fun _ hr => hr
      rintro (y | y) f hf
      · exact fun _ => hf
      · exact held_planted c expandA pk d y f hf
  · exact h
  · simp only [plantedHost, idealHost]
    split
    · exact h
    split
    · exact h
    split
    swap; · exact h
    split
    · exact h
    intro v
    show Held c (update _ _ _)
    by_cases e : 0 = k
    · subst e; simpa [Held] using h
    · simpa [Held, update_of_ne e] using h
  · exact h
theorem held_played (pk d) (x : KeyCall G κ Y) (u) (h : Held c u.1.2) :
    Leaves (fun r => Held c r.2.1.2) (playedWith c prf expandA pk d x u) :=
  leaves_map _ (leaves_served (held_host c prf expandA pk d x u.1 h) _ _)
/-- A read of the honest pair's record in the filled state reads the table. -/
theorem batch_fill (τ) (u : KeyState G κ Y × KeyTable G κ) (h : Held c u.1.2) (i : Party) (hi : i ≠ c) (sd : Sid) :
    playedWith c prf expandA (a, t) s (.inr (.batch 0 i c sd)) (filled a s τ u) =
      (fun r => (some r.1, filled a s r.2 u)) <$>
        keeps (Z := Empty) (V := fun _ => Unit) (fun _ : Sid => unif Y) (.inr sd) τ := by
  obtain ⟨⟨n₁, n₂⟩, hn⟩ := Option.isSome_iff_exists.1 h.1
  have hk := h.2 i hi
  simp only [playedWith, plantedHost, idealHost, filled, fill_self, hn, hi, hi.symm, hk, not_true, or_self, if_false, if_true, keeps]
  rcases τ sd with _ | v
  · refine congrArg (Prog.draw _) (funext fun v => ?_)
    show Prog.ret _ = Prog.ret _
    simp only [fill, update_idem, hn]
    have e : ∀ (i₁ i₂ : DecidableEq Sid), @update _ _ i₁ τ sd (some v) = @update _ _ i₂ τ sd (some v) :=
      fun i₁ i₂ => by rw [Subsingleton.elim i₁ i₂]
    rw [e]
  · rfl
variable (raw : Y → Raw L) (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
variable (G κ) in
/-- Key generation's own calls as a family of runs, whose records give bytes by `raw`. -/
abbrev inner : Runs L := ⟨KeyCall G κ Y, KeyReply G κ Y, fun k i => askKey (.share k i),
  fun k i p s => Option.map raw <$> askKey (.batch k i p s), fun k i => Option.map Prod.snd <$> askKey (.link k i),
  fun _ => none, fun _ x => call x⟩
/-- Calls for bytes as calls for records. -/
def throughRaw {O : Type} {RO : O → Type} : (x : O ⊕ Sid) → Prog (O ⊕ Sid) (Two RO fun _ => Y) (Two RO (fun _ => Raw L) x)
  | .inl y => call (R := Two RO fun _ => Y) (.inl y)
  | .inr s => raw <$> call (R := Two RO fun _ => Y) (.inr s)
/-- Both honest parties' bytes at a name, in the filled state, are those of one record of the table. -/
theorem both_fill {β : Type} (τ) (u : KeyState G κ Y × KeyTable G κ) (h : Held c u.1.2) (sd : Sid)
    (g : Option (Raw L) → Option (Raw L) → KeyProg G κ Y β) :
    ((inner G κ raw).bytes 0 (c + 1) c sd >>= fun v => (inner G κ raw).bytes 0 (c + 2) c sd >>= g v).serve
        (playedWith c prf expandA (a, t) s) (filled a s τ u) =
      keeps (Z := Empty) (V := fun _ => Unit) (fun _ : Sid => unif Y) (.inr sd) τ >>= fun r =>
        (g (some (raw r.1)) (some (raw r.1))).serve (playedWith c prf expandA (a, t) s) (filled a s r.2 u) := by
  have h1 : c + 1 ≠ c := by simp
  have h2 : c + 2 ≠ c := (by decide : ∀ c : Party, c + 2 ≠ c) c
  simp only [askKey, serve_seq, serve_map, serve_call, batch_fill c prf expandA a t s _ u h _ h1,
    batch_fill c prf expandA a t s _ u h _ h2, bind_map_left]
  rcases e : τ sd with _ | v
  · simp only [keeps, e, bind_map_left, update_self, pure_bind, Option.map_some]
  · simp only [keeps, e, pure_bind, Option.map_some]
/-- **The second stage reads the honest pair's bytes from one random function.** -/
theorem pair_fill {α : Type} {Z : Prog (KeyCall G κ Y ⊕ Read) (Two (KeyReply G κ Y) (Read.Reply F M L)) α}
    (hZ : Z.Calls (Sum.elim isRead fun _ => false) 0) (u : KeyState G κ Y × KeyTable G κ) (h : Held c u.1.2) (τ) (f : Prop) :
    Prod.fst <$> (Z.serve (pairRead (X := inner G κ raw) c e e' 0) f).serve (playedWith c prf expandA (a, t) s) (filled a s τ u) =
      Prod.fst <$> (((Prod.fst <$> Z.serve (beside (playedWith c prf expandA (a, t) 0)) u).serve (readOne e e') f).via
        (throughRaw raw)).serve (keeps fun _ => unif Y) τ := by
  rw [serve_map, via_map, via_serve, serve_map, serve_serve_pair, serve_serve_pair, serve_serve_pair]
  rw [← serve_abs_clear (fun v : (KeyState G κ Y × KeyTable G κ) × Prop × (Sid → Option Y) =>
    (v.2.1, filled a s v.2.2 v.1)) (Inv := fun v => Held c v.1.1.2) ?_ ?_ hZ (s := (u, f, τ)) h]
  · simp only [Functor.map_map]
    rfl
  · rintro (y | sd | ⟨sd, i, n⟩) ⟨u, f, τ⟩ hx h
    · simp only [pairRead, serve_map, serve_call, beside, via_eq_shut, shut_serve, shut_self,
        ← played_fill c prf expandA a t s τ y (clear_of hx) u, Functor.map_map]
    all_goals
      dsimp only [pairRead]
      rw [both_fill c prf expandA a t s raw τ u h]
      simp only [beside, serve_map, serve_call, readOne, via_map, via_call, throughRaw, Functor.map_map, serve_pure, map_bind,
        map_pure, bind_pure_comp, readSeed]
      simp
  · rintro (y | sd) ⟨u, f, τ⟩ hx h
    · simp only [beside, via_eq_shut, shut_serve, shut_self, Functor.map_map]
      exact leaves_map _ (held_played c prf expandA _ _ y u h)
    · simp only [beside, serve_map, Functor.map_map]
      exact leaves_map _ (leaves_all (fun _ => h) _)
omit [Fintype Y] [Nonempty Y] in
/-- A random function of records gives a random function of bytes, if `raw` keeps the uniform law. -/
theorem aside_raw [Fintype Y] [Nonempty Y] (hr : (unif Y).map raw = unif (Raw L)) {O : Type} {RO : O → Type}
    (P : Prog (O ⊕ Sid) (Two RO fun _ => Raw L) Prop) :
    (aside (fun _ => unif Y) (P.via (throughRaw raw))).Below (aside (fun _ => unif (Raw L)) P) := fun ω g w => by
  refine le_of_eq ?_
  show Wire.val g _ w ind = Wire.val g _ w ind
  rw [aside, aside, Wire.val_aside, Wire.val_aside, Wire.val, Wire.val, lawWith_via]
  have := lawWith_abs (h := fun x t => lawWith (Wire.both g fun _ : Sid => unif Y) (throughRaw raw x) t)
    (fun t : (Sid → Option Y) × ω => (fun s => (t.1 s).map raw, t.2)) (h' := Wire.both g fun _ : Sid => unif (Raw L)) ?_ P
    (fun _ => none, w)
  · exact ((congrArg (mean · fun r => ind r.1) this).symm.trans (mean_map _ _ _)).symm
  · rintro (y | sd) ⟨T, w⟩
    · simp only [throughRaw, lawWith_call, Wire.both_inl, PMF.map_comp]; rfl
    · simp only [throughRaw, lawWith_map, lawWith_call, PMF.map_comp]
      erw [Wire.both_inr, Wire.both_inr]
      rcases h : T sd with _ | v
      · rw [ro_none _ h, ro_none _ (by rw [h]; rfl), ← hr]
        simp only [PMF.map_comp]
        congr 1; funext v
        simp only [comp_apply]
        congr 2; funext s'
        by_cases e : s' = sd
        · subst e; simp
        · simp [update_apply, e]
      · rw [ro_some _ h, ro_some (T := fun s => (T s).map raw) (z := sd) (v := raw v) _ (congrArg (Option.map raw) h), PMF.pure_map, PMF.pure_map, PMF.pure_map]; rfl
/-- A record that the table lacks may be drawn before the run. -/
theorem aside_early {O : Type} {RO : O → Type} (sd : Sid) (P : Prog (O ⊕ Sid) (Two RO fun _ => Y) Prop) :
    (keeps (V := RO) (fun _ : Sid => unif Y) (.inr sd) (fun _ => none) >>= fun r =>
      Prod.fst <$> P.serve (keeps fun _ => unif Y) r.2).Below (aside (fun _ => unif Y) P) := fun ω g w => by
  refine le_of_eq ?_
  show Wire.val g _ w ind = Wire.val g _ w ind
  rw [aside, Wire.val_aside, Wire.val_early sd P _ w rfl]
  simp only [keeps, bind_map_left, Wire.val_draw, Wire.val_aside]
end Nunatak.Whole
