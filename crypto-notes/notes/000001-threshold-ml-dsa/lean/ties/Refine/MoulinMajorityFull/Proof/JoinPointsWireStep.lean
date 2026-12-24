import Refine.MoulinMajorityFull.Proof.JoinPointsWire
import Refine.MoulinMajorityFull.Proof.JoinTakeSplit
open Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {α β : Type} {Q : Type} {R : Q → Type} {σ : Type}

section Quiet
variable {ans : (q : Q) → σ → Feed → (R q × σ × Feed) × List Point}
def Quiet (ch : Pick) (ans : (q : Q) → σ → Feed → (R q × σ × Feed) × List Point) (p : Prog Q R α) (s : σ) (f : Feed)
    (pts : List Point) : Prop :=
  ∃ v, runCT ch ans p s f = ((v, s, f), pts)

theorem Quiet.pure {ch : Pick} {s : σ} {f : Feed} (a : α) : Quiet ch ans (Pure.pure a) s f [] := ⟨a, rfl⟩
theorem Quiet.bind {ch : Pick} {s : σ} {f : Feed} {p : Prog Q R α} {g : α → Prog Q R β}
    {pts pts' : List Point} (hp : Quiet ch ans p s f pts) (hg : ∀ v, Quiet ch ans (g v) s f pts') :
    Quiet ch ans (p >>= g) s f (pts ++ pts') := by
  obtain ⟨v, hv⟩ := hp
  obtain ⟨w, hw⟩ := hg v
  refine ⟨w, ?_⟩
  rw [runCT_bind, hv]
  dsimp only
  rw [hw]
theorem Quiet.map {ch : Pick} {s : σ} {f : Feed} {p : Prog Q R α} {pts : List Point}
    (hp : Quiet ch ans p s f pts) (g : α → β) : Quiet ch ans (g <$> p) s f pts := by
  rw [map_eq_pure_bind]
  simpa using hp.bind (g := fun a => Pure.pure (g a)) fun v => Quiet.pure (ans := ans) (g v)
theorem Quiet.seq {ch : Pick} {s : σ} {f : Feed} {p : Prog Q R (α → β)} {p' : Prog Q R α}
    {pts pts' : List Point} (hp : Quiet ch ans p s f pts) (hp' : Quiet ch ans p' s f pts') :
    Quiet ch ans (p <*> p') s f (pts ++ pts') := by
  rw [seq_eq_bind_map]
  exact hp.bind fun v => hp'.map v
theorem Quiet.mapM {γ : Type} {ch : Pick} {s : σ} {f : Feed} (xs : List γ) {g : γ → Prog Q R α}
    {pts : γ → List Point} (hg : ∀ x ∈ xs, Quiet ch ans (g x) s f (pts x)) :
    Quiet ch ans (xs.mapM g) s f (xs.flatMap pts) := by
  induction xs with
  | nil => exact Quiet.pure []
  | cons x xs ih =>
    rw [List.mapM_cons]
    have h1 := hg x (by simp)
    have h2 := ih fun y hy => hg y (by simp [hy])
    have := h1.bind (g := fun a => do let ys ← xs.mapM g; Pure.pure (a :: ys))
      fun a => h2.bind (g := fun ys => Pure.pure (a :: ys)) fun ys => Quiet.pure (ans := ans) (a :: ys)
    simpa [List.flatMap_cons] using this
end Quiet

section Vault
variable (k : Kit G) (X : Tables) (ch : Pick)
theorem vault_safely (x : SecretCall G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    runCT ch (vaultAnsT k X ch) (safely x) b f = (((safeAtT k X ch x b.2 f).1.1, (b.1, (safeAtT k X ch x b.2 f).1.2.1),
      (safeAtT k X ch x b.2 f).1.2.2), (safeAtT k X ch x b.2 f).2) := by
  show (_, _ ++ []) = _
  rw [List.append_nil]
  rfl
theorem safe_late_keep (n : ℕ) (y : List Bytes) (h : Bool) (s : Safe G × KemState G) (f : Feed) :
    (safeAtT k X ch (.onlinePad n y h) s f).1.2 = (s, f) := rfl
theorem safe_draws_keep (n : ℕ) (x : StreamId) (s : Safe G × KemState G) (f : Feed) :
    (safeAtT k X ch (.draws n x) s f).1.2 = (s, f) := by
  simp only [safeAtT, Safe.answer]
  rcases x.input with _ | y <;> rfl

theorem quiet_safely (x : SecretCall G) (b : GameState G × Safe G × KemState G) (f : Feed) (hk : (safeAtT k X ch x b.2 f).1.2 = (b.2, f)) :
    Quiet ch (vaultAnsT k X ch) (safely x) b f (safeAtT k X ch x b.2 f).2 := by
  refine ⟨(safeAtT k X ch x b.2 f).1.1, ?_⟩
  rw [vault_safely, hk]

def vaultArcOne (l : Link G) (o i j : Party G) (u : Use) (h : Bool) : Low G MoulinMajority.Drawn :=
  if u = .online then safely (.onlinePad (l.keys o) [l.sid, l.task.part i, l.task.part j] h)
  else if o ∈ l.task.partners l.party then safely (.draws (l.runs o) (l.streamId i j u h)) else pure 0

theorem quiet_arcOne (l : Link G) (o i j : Party G) (u : Use) (h : Bool) (b : GameState G × Safe G × KemState G) (f : Feed) :
    Quiet ch (vaultAnsT k X ch) (vaultArcOne l o i j u h) b f
      (arcPt l.task l.party (fun o => b.2.1.names.getD (l.runs o) []) (fun o => b.2.1.pairs.getD (l.keys o) []) l.sid o i j u h) := by
  unfold vaultArcOne arcPt
  split_ifs with hu hp
  · have := quiet_safely k X ch (.onlinePad (l.keys o) [l.sid, l.task.part i, l.task.part j] h) b f (safe_late_keep k X ch _ _ _ _ _)
    rw [safe_late_pts] at this
    simpa using this
  · have := quiet_safely k X ch (.draws (l.runs o) (l.streamId i j u h)) b f (safe_draws_keep k X ch _ _ _ _)
    rw [safe_draws_pts] at this
    exact this
  · exact Quiet.pure 0

theorem quiet_arc (l : Link G) (o i j : Party G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    Quiet ch (vaultAnsT k X ch) (l.streamsFor o i j) b f
      (arcPts l.task l.party (fun o => b.2.1.names.getD (l.runs o) []) (fun o => b.2.1.pairs.getD (l.keys o) []) l.sid o i j) := by
  have e : l.streamsFor o i j = (do
      let v ← uses.mapM fun u => (fun x y n => ((x n : Fp), (y n : Fq))) <$> vaultArcOne l o i j u false <*> vaultArcOne l o i j u true
      Pure.pure fun u => v.getD (uses.idxOf u) 0) := rfl
  rw [e]
  have hm := Quiet.mapM (ch := ch) (ans := vaultAnsT k X ch) (s := b) (f := f) uses
    (g := fun u => (fun x y n => ((x n : Fp), (y n : Fq))) <$> vaultArcOne l o i j u false <*> vaultArcOne l o i j u true)
    (fun u _ => ((quiet_arcOne k X ch l o i j u false b f).map _).seq (quiet_arcOne k X ch l o i j u true b f))
  simpa [arcPts] using hm.bind fun v => Quiet.pure (ans := vaultAnsT k X ch) (fun u => v.getD (uses.idxOf u) 0)
end Vault
section Step
variable (k : Kit G) (X : Tables) (ch : Pick)
theorem runPT_each_g_full (n : ℕ) (w : Fin n → String) (parts : Fin n → List Bytes) (r : KemState G) (f : Feed) :
    runPT ch (safeAnsT k X ch) (each n fun j => (Safe.gAt (w j) (parts j) : Sf G MoulinMajority.Stream)) r f =
      ((fun j => X.fn (.g (label (w j)) (encode (parts j))), r, f),
        List.ofFn fun j => (.inr (.g (label (w j)) (encode (parts j))) : Point)) := by
  induction n generalizing r f with
  | zero =>
    simp only [each]
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    funext j; exact j.elim0
  | succ n ih =>
    simp only [each]
    rw [runPT_bind, runPT_gAt]
    dsimp only
    rw [runPT_bind, ih (fun j => w j.succ) (fun j => parts j.succ)]
    refine Prod.ext (Prod.ext ?_ rfl) ?_
    · funext j
      refine Fin.cases ?_ (fun i => ?_) j <;> rfl
    · simp [List.ofFn_succ]
      rfl

theorem safe_dither_keep (n : ℕ) (y : List Bytes) (row : Row) (s : Safe G × KemState G) (f : Feed) :
    (safeAtT k X ch (.dither n y row) s f).1.2 = (s, f) := by
  simp only [safeAtT, Safe.answer]
  rw [map_eq_pure_bind, runPT_bind, runPT_each_g_full]
  rfl

theorem ditherPts_eq (seeds : List Bytes) (dither : ℕ → List Bytes) : ditherPts seeds dither =
    seeds.zipIdx.flatMap fun (y, c) => List.ofFn fun j : Fin 8 =>
      (.inr (.g (label "dither") (encode (y :: dither c ++ [le 2 j]))) : Point) := rfl

theorem quiet_named (l : Link G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    Quiet ch (vaultAnsT k X ch) ((((l.task.partyList ++ l.task.receiverList).erase l.party).filter fun j => l.n = 1 ∧ (¬ false ∨ j ∈ G.corrupt ∨ j ∈ l.apart)).mapM
        fun j => (fun x y => (j, x, y)) <$> l.streamsFor j l.party j <*> l.streamsFor j j l.party) b f
      (if l.n = 1 then namedPts l.task l.party (fun o => b.2.1.names.getD (l.runs o) []) (fun o => b.2.1.pairs.getD (l.keys o) []) l.sid
        else []) := by
  have hm := Quiet.mapM (ch := ch) (ans := vaultAnsT k X ch) (s := b) (f := f)
    (((l.task.partyList ++ l.task.receiverList).erase l.party).filter fun j => l.n = 1 ∧ (¬ false ∨ j ∈ G.corrupt ∨ j ∈ l.apart))
    (g := fun j => (fun x y => (j, x, y)) <$> l.streamsFor j l.party j <*> l.streamsFor j j l.party)
    (fun j _ => ((quiet_arc k X ch l j l.party j b f).map _).seq (quiet_arc k X ch l j j l.party b f))
  split_ifs at * with hn
  · simpa [hn, namedPts] using hm
  · simpa [hn] using hm

theorem quiet_diths (l : Link G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    Quiet ch (vaultAnsT k X ch) (if l.n = 2 ∧ ¬ false then l.seeds.zipIdx.mapM fun (x, c) => safely (.dither x (l.dither c) l.task.roundingRow)
        else Pure.pure []) b f
      (if l.n = 2 then ditherPts (l.seeds.map (b.2.1.names.getD · [])) l.dither else []) := by
  by_cases hn : l.n = 2
  · rw [if_pos ⟨hn, by simp⟩, if_pos hn]
    have hm := Quiet.mapM (ch := ch) (ans := vaultAnsT k X ch) (s := b) (f := f) l.seeds.zipIdx
      (g := fun (x, c) => safely (.dither x (l.dither c) l.task.roundingRow))
      (fun xc _ => by
        have := quiet_safely k X ch (.dither xc.1 (l.dither xc.2) l.task.roundingRow) b f (safe_dither_keep k X ch _ _ _ _ _)
        rw [safe_dither_pts] at this
        exact this)
    rw [ditherPts_eq]
    convert hm using 1
    simp [List.zipIdx_map, List.flatMap_map]
  · rw [if_neg (fun h => hn h.1), if_neg hn]
    exact Quiet.pure []
end Step
section StepIn
variable (k : Kit G) (X : Tables) (ch : Pick)
theorem stepIn_eq {γ : Type} (l : Link G) (κ : List (Party G × PairStreams × PairStreams) → List Pair → Vals → Low G γ) :
    stepIn l κ = ((((l.task.partyList ++ l.task.receiverList).erase l.party).filter fun j => l.n = 1 ∧ (¬ false ∨ j ∈ G.corrupt ∨ j ∈ l.apart)).mapM
        fun j => (fun x y => (j, x, y)) <$> l.streamsFor j l.party j <*> l.streamsFor j j l.party) >>= fun named =>
      (if l.n = 2 ∧ ¬ false then l.seeds.zipIdx.mapM fun (x, c) => safely (.dither x (l.dither c) l.task.roundingRow) else Pure.pure []) >>=
        fun d => (if l.n = 23 ∧ l.task matches .keygen _ ∧ ¬ false then safely .wideMask else Pure.pure 0) >>= fun v => κ named d v := by
  unfold stepIn
  dsimp only
  congr 1
  funext named
  by_cases h2 : l.n = 2 ∧ ¬ false = true
  · simp only [if_pos h2]
    congr 1
    funext d
    cases ht : l.task <;> (simp; try (split_ifs <;> simp))
  · simp only [if_neg h2, pure_bind]
    cases ht : l.task <;> (simp; try (split_ifs <;> simp))

theorem stepIn_pts {γ : Type} (l : Link G) (κ : List (Party G × PairStreams × PairStreams) → List Pair → Vals → Low G γ)
    (b : GameState G × Safe G × KemState G) (f : Feed) : ∃ rest, (runCT ch (vaultAnsT k X ch) (stepIn l κ) b f).2 =
      (if l.n = 1 then namedPts l.task l.party (fun o => b.2.1.names.getD (l.runs o) []) (fun o => b.2.1.pairs.getD (l.keys o) []) l.sid
        else []) ++ (if l.n = 2 then ditherPts (l.seeds.map (b.2.1.names.getD · [])) l.dither else []) ++
      (if l.n = 23 ∧ l.task matches .keygen _ then (safeAtT k X ch .wideMask b.2 f).2 else []) ++ rest := by
  obtain ⟨v1, h1⟩ := quiet_named k X ch l b f
  obtain ⟨v2, h2⟩ := quiet_diths k X ch l b f
  rw [stepIn_eq, runCT_bind, h1]
  dsimp only
  rw [runCT_bind, h2]
  dsimp only
  rw [runCT_bind]
  by_cases hw : l.n = 23 ∧ (l.task matches .keygen _) = true
  · rw [if_pos (show l.n = 23 ∧ (l.task matches .keygen _) = true ∧ ¬ false = true from ⟨hw.1, hw.2, by simp⟩), vault_safely,
      if_pos hw]
    exact ⟨_, by simp only [List.append_assoc]; rfl⟩
  · rw [if_neg (show ¬ (l.n = 23 ∧ (l.task matches .keygen _) = true ∧ ¬ false = true) from fun h => hw ⟨h.1, h.2.1⟩),
      if_neg hw]
    exact ⟨_, by simp only [List.append_assoc, List.nil_append]; rfl⟩
end StepIn
theorem namedPts_congr (t : MoulinMajority.Task G) (seat : Party G) (runs runs' keys keys' : Party G → Bytes) (rid : Bytes)
    (hr : ∀ o ∈ t.partners seat, runs o = runs' o) (hk : ∀ o ∈ (t.partyList ++ t.receiverList).erase seat, keys o = keys' o) :
    namedPts t seat runs keys rid = namedPts t seat runs' keys' rid := by
  unfold namedPts
  refine List.flatMap_congr fun j hj => ?_
  have harc : ∀ i i', arcPts t seat runs keys rid j i i' = arcPts t seat runs' keys' rid j i i' := by
    intro i i'
    unfold arcPts
    refine List.flatMap_congr fun u _ => ?_
    have h1 : ∀ h, arcPt t seat runs keys rid j i i' u h = arcPt t seat runs' keys' rid j i i' u h := by
      intro h
      unfold arcPt
      split_ifs with hu hp
      · rw [hk j hj]
      · rw [hr j hp]
      · rfl
    rw [h1, h1]
  rw [harc, harc]
end Refine.MoulinMajorityFull
