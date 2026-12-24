import Nunatak.Engine.Proof.Toward.Stage
import Common.Tools.Prog
/-! # The engine's operations under a change of calls

Answering each call of the engine's operations by a program commutes with running the engine. So a plug-in may be written as a
call to a box below the engine, and the box may then be studied apart. -/
noncomputable section
namespace Nunatak.Engine
open Classical Function Common Nunatak.Protocol

section Via
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} {W : World} {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {σ : Type}
  (k : (x : Q) → Prog Q' R' (R x))

/-- The hook with each call answered by `k`. -/
def Hook.via (h : Hook F M W Q R σ) : Hook F M W Q' R' σ where
  ora y s := (h.ora y s).via k
  hiddenKeys := h.hiddenKeys
  src p o sd s := (h.src p o sd s).via k
  sign x s := (h.sign x s).via k
  settle seed rq sd z s := (h.settle seed rq sd z s).via k
/-- The operations with each call answered by `k`. -/
def Ops.via (o : Ops F M W Q R σ) : Ops F M W Q' R' σ where
  ora y u := (o.ora y u).via k
  sid rq u := (o.sid rq u).via k
  seeds rq sd u := (o.seeds rq sd u).via k
  deal rq t₁ t₂ u := (o.deal rq t₁ t₂ u).via k
  part i r rq sd x mac u := (o.part i r rq sd x mac u).via k
  take i r b u := (o.take i r b u).via k
  sign x u := (o.sign x u).via k
/-- The plug-ins with each call answered by `k`. -/
def Plug.via (X : Plug F M Q R σ) : Plug F M Q' R' σ where
  ora y := (X.ora y).via k
  settle rq sd z s := (X.settle rq sd z s).via k
  view rq sd i key := (X.view rq sd i key).via k
  dealerProof := X.dealerProof
  pair rq sd me w pts := (X.pair rq sd me w pts).via k
  half rq sd me g mine theirs o := (X.half rq sd me g mine theirs o).via k
  level rq sd me x := (X.level rq sd me x).via k

theorem via_foldlM {α β : Type} (f : β → α → Prog Q R β) (l : List α) (b : β) :
    (l.foldlM f b).via k = l.foldlM (fun b a => (f b a).via k) b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => simp only [List.foldlM_cons, via_bind, ih]

theorem engineWith_via (c : Corruption) (o : Ops F M W Q R σ) (x : (W.Q ⊕ Call F M) ⊕ RAsk F M) (u : RState F M × σ) :
    (engineWith c o x u).via k = engineWith c (o.via k) x u := by
  obtain ⟨z, s⟩ := u
  rcases x with y | x
  · rfl
  cases x with
  | sign x => cases x <;> first | rfl | exact via_map _ _ _
  | start plan => simp only [engineWith, via_ite, via_bind, via_sample, via_pure]
  | join plan n₁ => simp only [engineWith, via_ite, via_bind, via_sample, via_pure]; rfl
  | adopt i n₂ =>
    simp only [engineWith]
    rcases z.runs[i]? with _ | r
    · rfl
    · simp only [via_ite, via_bind, via_pure]; rfl
  | deal rq t₁ t₂ => simp only [engineWith, via_ite, via_pure]; rfl
  | part i x mac =>
    simp only [engineWith]
    rcases z.runs[i]? with _ | r
    · rfl
    dsimp only
    rcases r.request with _ | rq <;> rcases r.sid with _ | sd <;> first | rfl | exact via_ite _ _ _ _
  | body i b =>
    simp only [engineWith]
    rcases z.runs[i]? with _ | r
    · rfl
    dsimp only
    rcases r.request with _ | rq <;> first | rfl | exact via_ite _ _ _ _
  | relay i =>
    simp only [engineWith]
    rcases z.runs[i]? with _ | r
    · rfl
    dsimp only
    rcases r.request with _ | rq <;> rcases r.sid with _ | sd <;> try rfl
    dsimp only
    rw [via_ite]
    congr 1
    rcases z.runs.find? _ with _ | r'
    · rfl
    dsimp only
    rcases r'.st.mine[r.st.theirs.length]? with _ | b
    · rfl
    exact via_ite _ _ _ _
  | spoil i =>
    simp only [engineWith]
    rcases z.runs[i]? with _ | r
    · rfl
    exact via_ite _ _ _ _
  | view i => rfl
  | onlineKey i =>
    simp only [engineWith]
    rcases z.runs[i]? with _ | r
    · rfl
    dsimp only
    rcases r.request with _ | rq <;> rcases r.sid with _ | sd <;> first | rfl | exact via_bind _ _ _

/-! ## Over a hook -/
theorem Hook.run_via (h : Hook F M W Q R σ) {α : Type} (p : Ask F M α) (s : σ) : (h.run p s).via k = (h.via k).run p s :=
  via_serve _ _ _ _
theorem Hook.fetch_via (h : Hook F M W Q R σ) (p : Party) (rq : Request) (sd : Sid) (s : σ) :
    (h.fetch p rq sd s).via k = (h.via k).fetch p rq sd s := by
  unfold Hook.fetch
  simp only [via_bind, via_foldlM, via_pure]
  rfl
theorem Hook.seedsZ_via (h : Hook F M W Q R σ) (c : Corruption) (rq : Request) (sd : Sid) (z : RState F M) (s : σ) :
    (h.seedsZ c rq sd z s).via k = (h.via k).seedsZ c rq sd z s := by
  unfold Hook.seedsZ Hook.seeds
  simp only [via_bind, Hook.fetch_via, via_pure]
  rfl
theorem Play.partAfter_via (π : Play F M) (h : Hook F M W Q R σ) (A : Mat) (c : Corruption) (seed : Piece → Sid → Seed F M)
    (i : ℕ) (r : Run F M) (rq : Request) (sd : Sid) (x : Part F M) (mac : B32) (z : RState F M) (s : σ) :
    (π.partAfter h A c seed i r rq sd x mac z s).via k = π.partAfter (h.via k) A c seed i r rq sd x mac z s := by
  unfold Play.partAfter
  dsimp only
  rw [via_bind, Hook.run_via]
  refine bind_congr fun y => ?_
  generalize (if mac = y.1 then _ else none : Option (Part F M)) = o
  rcases o with _ | P
  · rfl
  simp only [via_bind, via_ite, via_pure, Hook.run_via]
theorem Play.takeAfter_via (π : Play F M) (h : Hook F M W Q R σ) (A : Mat) (c : Corruption)
    (seed seedS : Piece → Sid → Seed F M) (i : ℕ) (r : Run F M) (rq : Request) (sd : Sid) (P : Part F M) (b : Body F)
    (z : RState F M) (s : σ) :
    (π.takeAfter h A c seed seedS i r rq sd P b z s).via k = π.takeAfter (h.via k) A c seed seedS i r rq sd P b z s := by
  unfold Play.takeAfter
  dsimp only
  rw [via_bind, Hook.run_via]
  refine bind_congr fun y => ?_
  obtain ⟨⟨out, st⟩, s⟩ := y
  rcases out with _ | o
  · rfl
  simp only [via_bind, via_ite, via_pure]
  rfl
theorem Ops.play_via (π : Play F M) (h : Hook F M W Q R σ) (A : Mat) (c : Corruption) (pc : Party → ModPair) :
    (Ops.play π h A c pc).via k = Ops.play π (h.via k) A c pc := by
  unfold Ops.via Ops.play Ops.ofHook
  congr 1
  · funext y u; exact via_bind _ _ _
  · funext rq sd u; exact Hook.seedsZ_via k h c rq sd u.1 u.2
  · funext rq t₁ t₂ u
    simp only [via_bind, via_ite, via_pure, Hook.run_via, Hook.seedsZ_via]
    rfl
  · funext i r rq sd x mac u
    simp only [via_bind, Hook.seedsZ_via, Play.partAfter_via]
  · funext i r b u
    dsimp only
    rcases r.request with _ | rq <;> rcases r.sid with _ | sd <;> rcases r.st.part with _ | P <;> try rfl
    simp only [via_bind, via_ite, via_pure, Hook.seedsZ_via, Play.takeAfter_via]
theorem Ops.honest_via (h : Hook F M W Q R σ) (A : Mat) (c : Corruption) (pc : Party → ModPair) :
    (Ops.honest h A c pc).via k = Ops.honest (h.via k) A c pc := Ops.play_via k _ h A c pc

/-! ## Over plug-ins -/
variable (X : Plug F M Q R σ) (A : Mat)
theorem Plug.run_via {α : Type} (p : Ask F M α) : (X.run p).via k = (X.via k).run p := via_via _ _ _
theorem Plug.dealFirst_via (c : Corruption) (pc : Party → ModPair) (rq : Request) (sd : Sid)
    (seed : Piece → Sid → Seed F M) : (X.dealFirst A c pc rq sd seed).via k = (X.via k).dealFirst A c pc rq sd seed := by
  unfold Plug.dealFirst Plug.dealOne Plug.dealTwo Plug.dealNone
  simp only [via_ite, via_bind, via_sample, via_pure, Plug.run_via]
  rfl
theorem Plug.nextBody_via (I : Inputs F M) (S : Stored F M) (cs : Coins F) (st : RunState F M) :
    (X.nextBody I S cs st).via k = (X.via k).nextBody I S cs st := by
  unfold Plug.nextBody Plug.nextHalves Plug.nextLevel Plug.withEnd
  simp only [via_ite, via_bind, via_map, via_pure, Plug.run_via, via_foldlM]
  rfl
theorem Plug.take_via (I : Inputs F M) (S : Stored F M) (cs : Coins F) (st : RunState F M) (b : Body F) :
    (X.take I S cs st b).via k = (X.via k).take I S cs st b := by
  unfold Plug.take
  simp only [via_ite, via_bind, via_pure, Plug.run_via, Plug.nextBody_via]
variable (base : Ops F M W Q R σ) (c : Corruption) (pc : Party → ModPair)
theorem stageDeal_via (rq : Request) (t₁ t₂ : B32) (z : RState F M) (s : σ) (G : Store F M) :
    (stageDeal X A base c pc rq t₁ t₂ z s G).via k = stageDeal (X.via k) A (base.via k) c pc rq t₁ t₂ z s G := by
  unfold stageDeal
  rw [via_bind]
  refine bind_congr fun y => ?_
  obtain ⟨sd, s⟩ := y
  dsimp only
  rw [via_bind]
  refine bind_congr fun y => ?_
  obtain ⟨seed, z, s⟩ := y
  dsimp only
  rw [via_ite]
  congr 1
  rcases G sd with _ | S
  · simp only [via_bind, via_pure, Plug.dealFirst_via]
  · rfl
theorem stagePart_via (i : ℕ) (r : Run F M) (rq : Request) (sd : Sid) (x : Part F M) (mac : B32) (z : RState F M) (s : σ)
    (G : Store F M) :
    (stagePart X A base c i r rq sd x mac z s G).via k = stagePart (X.via k) A (base.via k) c i r rq sd x mac z s G := by
  unfold stagePart
  rw [via_bind]
  refine bind_congr fun y => ?_
  obtain ⟨seed, z, s⟩ := y
  dsimp only
  rw [via_bind]
  refine bind_congr fun mac' => ?_
  rcases G sd with _ | S
  · rfl
  · simp only [via_bind, via_ite, via_pure, Plug.nextBody_via]
theorem stageClose_via (i : ℕ) (r : Run F M) (b : Body F) (rq : Request) (sd : Sid) (seed : Piece → Sid → Seed F M)
    (S : Stored F M) (out : Option (Option (Body F) × Bool)) (st : RunState F M) (z : RState F M) (s : σ) :
    (stageClose X A c i r b rq sd seed S out st z s).via k = stageClose (X.via k) A c i r b rq sd seed S out st z s := by
  unfold stageClose
  rcases out with _ | o
  · rfl
  simp only [via_bind, via_ite, via_pure]
  rfl
theorem stageTake_via (i : ℕ) (r : Run F M) (b : Body F) (z : RState F M) (s : σ) (G : Store F M) :
    (stageTake X A base c i r b z s G).via k = stageTake (X.via k) A (base.via k) c i r b z s G := by
  unfold stageTake
  rcases r.request with _ | rq <;> rcases r.sid with _ | sd <;> rcases r.st.part with _ | P <;> try rfl
  dsimp only
  rw [via_ite]
  congr 1
  rw [via_bind]
  refine bind_congr fun y => ?_
  obtain ⟨seed, z, s⟩ := y
  dsimp only
  rcases G sd with _ | S
  · rfl
  · simp only [via_bind, Plug.take_via, stageClose_via]
theorem Ops.stage_via : (Ops.stage X A base c pc).via k = Ops.stage (X.via k) A (base.via k) c pc := by
  unfold Ops.via Ops.stage
  congr 1
  · funext y u; exact via_map _ _ _
  · funext rq u; exact via_map _ _ _
  · funext rq sd u; exact via_map _ _ _
  · funext rq t₁ t₂ u; exact stageDeal_via k X A base c pc rq t₁ t₂ _ _ _
  · funext i r rq sd x mac u
    simp only [via_map, via_ite, stagePart_via]
    rfl
  · funext i r b u
    simp only [via_map, via_ite, stageTake_via]
    rfl
  · funext x u; exact via_map _ _ _
/-- The engine toward a corrupt signer, with each call answered by `k`. -/
theorem engineWith_stage_via (x : (W.Q ⊕ Call F M) ⊕ RAsk F M) (u : RState F M × σ × Store F M) :
    (engineWith c (Ops.stage X A base c pc) x u).via k = engineWith c (Ops.stage (X.via k) A (base.via k) c pc) x u := by
  rw [engineWith_via, Ops.stage_via]
end Via
end Nunatak.Engine
