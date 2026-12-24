import Nunatak.Engine.Proof.Slips.KeyEngine
import Nunatak.Engine.Proof.Bound.RunKeep
/-! # The keys of a run, counted by requests

An honest party reads the seeds of a request at the request's own name first in a join, an adoption or the dealer's answer,
right after it names the request. Every later ask that reads seeds reads those of a run's request at the run's name. So the
places whose keys the host lists or notes are those of the requests that these three asks named, three places with five keys
for each, and the other noted keys are those of the forger's calls (`run_small`). -/
noncomputable section
namespace Nunatak.Engine.Slips
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Bound
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-! ## Programs with no marked call -/
section Quiet
variable {Q σ α β : Type} {R : Q → Type} {o : Q → Bool}
/-- The program makes no call marked by `o`, and each result has `P`. -/
def Quiet (o : Q → Bool) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Quiet o P (k b)
  | .ask x k => o x = false ∧ ∀ v, Quiet o P (k v)
namespace Quiet
theorem pure {P : α → Prop} {a : α} (h : P a) : Quiet (R := R) o P (Pure.pure a) := h
theorem bind {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : Quiet o P p)
    (hf : ∀ a, P a → Quiet o P' (f a)) : Quiet o P' (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem of {P : α → Prop} {p : Prog Q R α} (h : p.Calls o 0) (h' : Leaves P p) : Quiet o P p := by
  induction p with
  | ret a => exact h'
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih =>
    have e : o x = false := by have := h.1; cases e : o x <;> simp_all
    exact ⟨e, fun v => ih v (by simpa [e] using h.2 v) (h' v)⟩
theorem calls {P : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : p.Calls o 0) (hf : ∀ a, Quiet o P (f a)) :
    Quiet o P (p >>= f) := (of h (leaves_true p)).bind fun a _ => hf a
theorem map {P : β → Prop} {p : Prog Q R α} {f : α → β} (h : p.Calls o 0) (hf : ∀ a, P (f a)) : Quiet o P (f <$> p) :=
  calls h fun a => pure (hf a)
theorem ite {P : α → Prop} {c : Prop} {d : Decidable c} {p p' : Prog Q R α} (h : c → Quiet o P p) (h' : Quiet o P p') :
    Quiet o P (@_root_.ite _ c d p p') := by
  by_cases e : c
  · rw [if_pos e]; exact h e
  · rwa [if_neg e]
/-- A run of a quiet program keeps what each call with no mark keeps. -/
theorem run {P : α → Prop} {h : (x : Q) → σ → PMF (R x × σ)} {Inv : σ → Prop}
    (step : ∀ x s, o x = false → Inv s → ∀ r ∈ (h x s).support, Inv r.2) {p : Prog Q R α} (hp : Quiet o P p) {s : σ}
    (hs : Inv s) : ∀ r ∈ (lawWith h p s).support, P r.1 ∧ Inv r.2 := by
  induction p generalizing s with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact ⟨hp, hs⟩
  | draw l k ih =>
    intro r hr
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b (hp b) hs r hb
  | ask x k ih =>
    intro r hr
    obtain ⟨u, hu, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih u.1 (hp.2 u.1) (step x s hp.1 hs u hu) r hb
end Quiet
end Quiet

/-! ## The requests of the runs -/
/-- The run's request and name, once it has both, are in `L`. -/
def NamedIn (L : List (Request × Sid)) (r : Run F M) : Prop := ∀ rq sd, r.request = some rq → r.sid = some sd → (rq, sd) ∈ L
/-- Each run's request and name, once it has both, are in `L`. -/
def RunsIn (L : List (Request × Sid)) (z : RState F M) : Prop := ∀ r ∈ z.runs, NamedIn L r
namespace RunsIn
variable {L L' : List (Request × Sid)} {z z' : RState F M} (h : RunsIn L z)
include h
theorem mono (e : ∀ x ∈ L, x ∈ L') : RunsIn L' z := fun r hr rq sd e₁ e₂ => e _ (h r hr rq sd e₁ e₂)
theorem of_runs (e : z'.runs = z.runs) : RunsIn L z' := fun r hr => h r (e ▸ hr)
theorem get {i : ℕ} {r : Run F M} (e : z.runs[i]? = some r) : NamedIn L r := h r (List.mem_of_getElem? e)
theorem slip (k : SlipKind) (b : Prop) : RunsIn L (z.slip k b) := h.of_runs (slip_runs z k b)
theorem named (rq : Request) (sd : Sid) : RunsIn L (z.named rq sd) := h.of_runs (runs_named' z rq sd)
theorem keyCheck (hid : List B32) : RunsIn L (z.keyCheck hid) := h.slip _ _
theorem known (c : Corruption) (rq : Request) (sd : Sid) (seed : Piece → Sid → Seed F M) : RunsIn L (z.known c rq sd seed) := h
theorem drop (p : Party) (plan : Plan) : RunsIn L (z.drop p plan) := h
theorem keep (r : Run F M) (I : Inputs F M) : RunsIn L (z.keep r I) := h
theorem join (rq : Request) (sd : Sid) (idx : List ℕ) : RunsIn L (z.join rq sd idx) := h
theorem reads (plan : Plan) : RunsIn L (z.reads plan) := h
theorem setRun (i : ℕ) {r : Run F M} (hr : NamedIn L r) : RunsIn L (z.setRun i r) := fun r' e =>
  (List.mem_or_eq_of_mem_set e).elim (h r') fun e => e ▸ hr
theorem add {r : Run F M} (hr : NamedIn L r) : RunsIn L { z with runs := z.runs ++ [r] } := fun r' e =>
  (List.mem_append.1 e).elim (h r') fun e => List.mem_singleton.1 e ▸ hr
theorem failRun (i : ℕ) {r : Run F M} (hr : NamedIn L r) : RunsIn L (z.failRun i r) := by
  unfold RState.failRun; split_ifs
  exacts [h.setRun i hr, h.setRun i hr]
end RunsIn

/-! ## The calls of one step -/
section Calls
variable {W : World} {Q σ : Type} {R : Q → Type} {h : Hook F M W Q R σ} {o : Q → Bool} {L : List (Request × Sid)}
/-- The hook makes no marked call, but at a read of a seed at the name of a request that is not in `L` with that name. -/
structure Marks (h : Hook F M W Q R σ) (o : Q → Bool) (L : List (Request × Sid)) : Prop where
  ora : ∀ y s, (h.ora y s).Calls o 0
  own : ∀ p rq sd s, (rq, sd) ∈ L → (h.src p (some rq) sd s).Calls o 0
  old : ∀ p sd s, (h.src p none sd s).Calls o 0
  sign : ∀ x s, (h.sign x s).Calls o 0
  settle : ∀ seed rq sd z s, (h.settle seed rq sd z s).Calls o 0
namespace Marks
variable (m : Marks h o L)
include m
theorem run {α : Type} (p : Ask F M α) (s : σ) : (h.run p s).Calls o 0 :=
  Prog.Calls.serve (k := 0) (fun y s => (m.ora (.inr y) s).mono (Nat.zero_le _)) (Prog.Calls.none p 0) s
theorem fetch (p : Party) {rq : Request} {sd : Sid} (e : (rq, sd) ∈ L) (s : σ) : (h.fetch p rq sd s).Calls o 0 := by
  have fold : ∀ (xs : List (Sid × Fin cap)) (acc : List (Sid × Seed F M) × σ),
      (xs.foldlM (fun (acc : List (Sid × Seed F M) × σ) (x : Sid × Fin cap) => do
        let (v, s) ← h.src p none x.1 acc.2
        pure (acc.1 ++ [(x.1, v)], s)) acc).Calls o 0 := by
    intro xs
    induction xs with
    | nil => intro acc; exact Prog.Calls.pure _ _
    | cons x xs ih =>
      intro acc
      rw [List.foldlM_cons]
      exact ((m.old _ _ _).bind fun _ => Prog.Calls.pure _ 0).bind ih
  exact (m.own _ _ _ _ e).bind fun _ => (fold _ _).bind fun _ => Prog.Calls.pure _ 0
/-- The seeds of a request in `L`: no marked call, and the runs stay. -/
theorem seedsZ (c : Corruption) {rq : Request} {sd : Sid} (e : (rq, sd) ∈ L) {z : RState F M} (hz : RunsIn L z) (s : σ) :
    Quiet o (fun r => RunsIn L r.2.1) (h.seedsZ c rq sd z s) :=
  Quiet.calls ((m.fetch _ e _).bind fun _ => (m.fetch _ e _).bind fun _ => (m.fetch _ e _).bind fun _ => Prog.Calls.pure _ 0)
    fun _ => Quiet.pure ((hz.known _ _ _ _).keyCheck _)
theorem takeBody {z : RState F M} (hz : RunsIn L z) (A : Mat) (c : Corruption) (piece : Party → ModPair) (i : ℕ)
    {r : Run F M} (hr : NamedIn L r) (b : Body F) (s : σ) :
    Quiet o (fun x => RunsIn L x.2.1) (z.takeBody h A c piece i r b s) := by
  unfold RState.takeBody
  split
  swap
  · exact Quiet.pure hz
  rename_i rq sd P e₁ e₂ _
  refine Quiet.ite (fun _ => ?_) (Quiet.pure hz)
  refine (m.seedsZ c (hr rq sd e₁ e₂) hz s).bind ?_
  rintro ⟨seed, z₁, s₁⟩ h₁
  refine Quiet.calls (m.run _ _) ?_
  rintro ⟨⟨out, st⟩, s₂⟩
  have k := fun b₁ b₂ b₃ d => (((h₁.slip .coin b₁).slip .dealerRel b₂).slip .signerRel b₃).setRun i
    (r := { r with st := st, done := d }) hr
  cases out with
  | none =>
    refine Quiet.pure ?_
    dsimp only
    split_ifs
    exacts [k _ _ _ _, (k _ _ _ _).drop _ _]
  | some out =>
    refine Quiet.ite (fun _ => Quiet.ite (fun _ => ?_) (Quiet.pure ((k _ _ _ _).keep _ _))) (Quiet.pure (k _ _ _ _))
    exact Quiet.calls (m.settle ..) fun _ => Quiet.pure (((k _ _ _ _).keep _ _).join _ _ _)
theorem part {z : RState F M} (hz : RunsIn L z) (A : Mat) (c : Corruption) (piece : Party → ModPair) (i : ℕ) (x : Part F M)
    (mac : B32) (s : σ) : Quiet o (fun x => RunsIn L x.2.1) (engine h A c piece (.inr (.part i x mac)) (z, s)) := by
  simp only [engine]
  split
  swap
  · exact Quiet.pure hz
  rename_i r hi
  have hr := hz.get hi
  split
  swap
  · exact Quiet.pure hz
  rename_i rq sd e₁ e₂
  refine Quiet.ite (fun _ => ?_) (Quiet.pure hz)
  refine (m.seedsZ c (hr rq sd e₁ e₂) hz s).bind ?_
  rintro ⟨seed, z₁, s₁⟩ h₁
  refine Quiet.calls (m.run _ _) ?_
  rintro ⟨mac', s₂⟩
  have k := fun b st gs => (h₁.slip .part b).setRun i (r := { r with st := st, gs := gs }) hr
  refine Quiet.ite (fun _ => ?_) (Quiet.pure (k _ _ _))
  refine Quiet.calls (m.run _ _) ?_
  rintro ⟨gs, s₃⟩
  refine Quiet.ite (fun _ => ?_) (Quiet.pure (k _ _ _))
  refine Quiet.calls (m.run _ _) ?_
  rintro ⟨⟨out, st⟩, s₄⟩
  exact Quiet.pure (k _ _ _)
/-- **An ask that names no request** makes no marked call, and the runs stay in `L`. -/
theorem ask {z : RState F M} (hz : RunsIn L z) (A : Mat) (c : Corruption) (piece : Party → ModPair) (x : RAsk F M)
    (hx : FAsk.isRequest (W := W) (.inr x) = false) (s : σ) :
    Quiet o (fun x => RunsIn L x.2.1) (engine h A c piece (.inr x) (z, s)) := by
  cases x with
  | join => cases hx
  | adopt => cases hx
  | deal => cases hx
  | start plan =>
    simp only [engine]
    exact Quiet.ite (fun _ n => Quiet.pure (RunsIn.add ((hz.slip _ _).reads _) fun _ _ _ e => by cases e)) (Quiet.pure hz)
  | part i x mac => exact m.part hz A c piece i x mac s
  | body i b =>
    simp only [engine]
    split
    · rename_i r hi
      split
      · exact Quiet.ite (fun _ => m.takeBody hz A c piece i (hz.get hi) b s) (Quiet.pure hz)
      · exact Quiet.pure hz
    · exact Quiet.pure hz
  | relay i =>
    simp only [engine]
    split
    · rename_i r hi
      repeat' first
        | exact Quiet.pure hz
        | exact Quiet.pure (hz.failRun i (hz.get hi))
        | exact m.takeBody hz A c piece i (hz.get hi) _ s
        | split
    · exact Quiet.pure hz
  | sign x =>
    cases x
    case batch => exact Quiet.pure hz
    case nonce => exact Quiet.pure hz
    case prepare => exact Quiet.pure hz
    all_goals exact Quiet.map (m.sign _ _) fun _ => hz
  | spoil i =>
    simp only [engine]
    split
    · rename_i r hi
      exact Quiet.ite (fun _ => Quiet.pure (hz.failRun i (hz.get hi))) (Quiet.pure hz)
    · exact Quiet.pure hz
  | view i => exact Quiet.pure hz
  | onlineKey i =>
    simp only [engine]
    split
    · rename_i r hi
      split
      · rename_i rq sd e₁ e₂
        exact (m.seedsZ c (hz.get hi rq sd e₁ e₂) hz s).bind fun _ h₁ => Quiet.pure h₁
      · exact Quiet.pure hz
    · exact Quiet.pure hz
end Marks
end Calls

/-! ## The places of the requests -/
/-- The places and groups that the requests of `L` read at their names: one for each piece. -/
def places (L : List (Request × Sid)) : List (Place × Bool) :=
  L.flatMap fun x => ([0, 1, 2] : List Piece).map fun K => ((x.1.plan.roles (lacking K), x.2), decide (K = 2))
theorem mem_places {L : List (Request × Sid)} {rq : Request} {sd : Sid} (e : (rq, sd) ∈ L) (p : Party) :
    ((p, sd), grpOf p rq) ∈ places L := by
  refine List.mem_flatMap.2 ⟨_, e, List.mem_map.2 ⟨pieceLackedBy rq.plan.roles p, ?_, ?_⟩⟩
  · generalize pieceLackedBy rq.plan.roles p = K
    fin_cases K <;> simp
  · simp [pieceLackedBy, grpOf]
theorem places_mono {L L' : List (Request × Sid)} (e : ∀ x ∈ L, x ∈ L') : ∀ g ∈ places L, g ∈ places L' := fun _ hg => by
  obtain ⟨x, hx, hg⟩ := List.mem_flatMap.1 hg
  exact List.mem_flatMap.2 ⟨x, e x hx, hg⟩
/-- A request has five keys: two of each seed that the dealer holds, and one of the seed of the two signers. -/
theorem length_slots_places (L : List (Request × Sid)) : (slots (places L)).length = 5 * L.length := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [places, slots, List.flatMap_cons, List.flatMap_append, List.length_append, List.length_cons] at ih ⊢
    rw [ih]
    simp [grpSlots]
    ring

/-- The state of a run with private tables: the engine's state, the state of signing with the name read last, and the host's. -/
abbrev ApartSt (F : Field₂) (M : EtaMac) := (RState F M × Protocol.State M × Sid) × PSt F M
/-- The start of a run with private tables. -/
def apartStart : ApartSt F M := ((RState.init F M, ⟨[], [], [], []⟩, 0), PSt.init)
variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (Fpr : PairKey → Sid → Seed F M)
  (a : Rho × Mat) (sk : Pair) (piece : Party → ModPair) (keys : Party → PairKey)
/-- The engine over the hook with labels, with the calls under hidden keys answered from private tables. -/
def apartHost : (x : FAsk F M (Wp H E)) → ApartSt F M →
    PMF (Two (Two (Wp H E).R (Call.Reply F M)) (RAsk.Reply F M) x × ApartSt F M) :=
  under (apart (hiddenKey c) (knownSeed Fpr keys)) (labelledEngine H E c a sk piece)

theorem calls_closed {α : Type} (o : KCall F M → Bool) (p : (Wp H E).Prog α) :
    (p.via (Q' := KCall F M) (R' := KReply F M) fun e : (Wp H E).Q => Empty.elim e).Calls o 0 :=
  Prog.Calls.via (k := 0) (fun e => Empty.elim e) (Prog.Calls.none p 0)
theorem marks_outside (L : List (Request × Sid)) :
    Marks (labelled (F := F) (M := M) H E c a sk piece false) (KCall.outside (places L)) L where
  ora y s := by
    rcases y with e | y
    · exact Empty.elim e
    · cases y <;> exact (Prog.Calls.call_zero rfl 0).map
  own p rq sd _ e := (Prog.Calls.call_zero (by simpa [KCall.outside] using mem_places e p) 0).map
  old _ _ _ := (Prog.Calls.call_zero rfl 0).map
  sign _ _ := (calls_closed H E _ _).map
  settle _ _ _ _ _ := Prog.Calls.pure _ _

/-- At most `n` named requests hold the runs' requests and cover the host's lists, with at most `m` keys of calls. -/
def Counted (n m : ℕ) (z : RState F M) (t : PSt F M) : Prop :=
  ∃ (L : List (Request × Sid)) (ks : List B32), L.length ≤ n ∧ ks.length ≤ m ∧ RunsIn L z ∧
    Covers (hiddenKey c) (knownSeed Fpr keys) (places L) ks t
variable {H E c Fpr a sk piece keys}
/-- A program that names a request and then reads the seeds of the requests named so far alone. -/
theorem counted_named {A : Type} {L : List (Request × Sid)} {ks : List B32} {t : PSt F M}
    (ht : Covers (hiddenKey c) (knownSeed Fpr keys) (places L) ks t) (rq : Request) (s : Protocol.State M × Sid)
    {f : Sid × Protocol.State M × Sid → Prog (KCall F M) (KReply F M) (A × RState F M × Protocol.State M × Sid)}
    (hf : ∀ sd s, Quiet (KCall.outside (places ((rq, sd) :: L))) (fun x => RunsIn ((rq, sd) :: L) x.2.1) (f (sd, s))) :
    ∀ r ∈ (lawWith (apart (hiddenKey c) (knownSeed Fpr keys))
      ((labelled H E c a sk piece false).ora (.inr (.sid rq)) s >>= f) t).support,
      Counted c Fpr keys (L.length + 1) ks.length r.1.2.1 r.2 := by
  intro r hr
  obtain ⟨u, hu, hr⟩ := mem_lawWith_seq.1 hr
  have h₁ := ((Quiet.of ((marks_outside H E c a sk piece L).ora (.inr (.sid rq)) s) (leaves_true _)).run Covers.step ht u hu).2
  have h₂ := (hf u.1.1 u.1.2).run Covers.step
    (h₁.mono (places_mono fun x e => List.mem_cons_of_mem _ e) fun _ e => e) r hr
  exact ⟨_, ks, le_rfl, le_rfl, h₂⟩
/-- **Each step** names at most one request, at a join, an adoption or the dealer's answer, and notes at most one key of a
call, at a call of the digest or the MAC. -/
theorem counted_step {n m : ℕ} (x : FAsk F M (Wp H E)) (u : ApartSt F M) (hu : Counted c Fpr keys n m u.1.1 u.2) :
    ∀ r ∈ (apartHost H E c Fpr a sk piece keys x u).support,
      Counted c Fpr keys (n + x.isRequest.toNat) (m + x.isKey.toNat) r.2.1.1 r.2.2 := by
  obtain ⟨⟨z, s⟩, t⟩ := u
  obtain ⟨L, ks, hL, hk, hz, ht⟩ := hu
  intro r₀ hr₀
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr₀
  clear hr₀
  dsimp only at hr hz ht ⊢
  have up : ∀ {n' m' n'' m'' z t}, Counted c Fpr keys n' m' z t → n' ≤ n'' → m' ≤ m'' → Counted c Fpr keys n'' m'' z t :=
    fun ⟨L, ks, h₁, h₂, h⟩ e₁ e₂ => ⟨L, ks, h₁.trans e₁, h₂.trans e₂, h⟩
  have mk := marks_outside (F := F) (M := M) H E c a sk piece
  have now : Counted c Fpr keys n m z t := ⟨L, ks, hL, hk, hz, ht⟩
  have more : ∀ x, RunsIn (x :: L) z := fun _ => hz.mono fun _ e => List.mem_cons_of_mem _ e
  rcases x with (e | y) | x
  · exact Empty.elim e
  · have e : route true s.2 y = call (R := KReply F M) (.pub y) := by cases y <;> rfl
    simp only [labelledEngine, engine] at hr
    obtain ⟨⟨⟨v, s'⟩, t'⟩, hv, hr⟩ := mem_lawWith_seq.1 hr
    obtain rfl := mem_lawWith_pure.1 hr
    have hv : ((v, s'), t') ∈ (lawWith (apart (hiddenKey c) (knownSeed Fpr keys)) ((·, s) <$> route true s.2 y) t).support := hv
    rw [e] at hv
    obtain ⟨w, hw, e⟩ := mem_lawWith_map.1 hv
    rw [lawWith_call] at hw
    obtain rfl : w.2 = t' := congrArg Prod.snd e
    refine ⟨L, ks ++ keyOf y, hL.trans (Nat.le_add_right _ _), ?_, RunsIn.keyCheck ?_ _, ht.pub y w hw⟩
    · rw [List.length_append]
      exact Nat.add_le_add hk (by cases y <;> simp [keyOf, FAsk.isKey])
    · cases y
      case sid rq => exact hz.named _ _
      all_goals exact hz
  by_cases hx : FAsk.isRequest (W := Wp H E) (.inr x) = false
  · have := ((mk L).ask hz a.2 c piece x hx s).run Covers.step ht r hr
    exact up ⟨L, ks, hL, hk, this⟩ (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have fin : ∀ {z t}, Counted c Fpr keys (L.length + 1) ks.length z t →
      Counted c Fpr keys (n + (FAsk.isRequest (W := Wp H E) (.inr x)).toNat) (m + (FAsk.isKey (W := Wp H E) (.inr x)).toNat) z t :=
    fun h => up h (by rw [Bool.not_eq_false] at hx; rw [hx]; exact Nat.add_le_add_right hL 1) (hk.trans (Nat.le_add_right _ _))
  have stay : ∀ {A : Type} {v : A} {r : (A × RState F M × Protocol.State M × Sid) × PSt F M},
      r ∈ (lawWith (apart (hiddenKey c) (knownSeed Fpr keys)) (pure (v, z, s)) t).support →
      Counted c Fpr keys (L.length + 1) ks.length r.1.2.1 r.2 := fun hr => by
    rw [mem_lawWith_pure.1 hr]; exact ⟨L, ks, Nat.le_succ _, le_rfl, hz, ht⟩
  refine fin ?_
  cases x with
  | join plan n₁ =>
    simp only [labelledEngine, engine] at hr
    split_ifs at hr
    swap
    · exact stay hr
    obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    refine counted_named (a := a) (sk := sk) (piece := piece) ht _ s (fun sd s => ?_) r hr
    refine ((mk _).seedsZ c List.mem_cons_self (((more _).slip _ _).named _ _) s).bind ?_
    rintro ⟨seed, z₁, s₁⟩ h₁
    exact Quiet.pure (h₁.add fun _ _ e₁ e₂ => by cases e₁; cases e₂; exact List.mem_cons_self)
  | adopt i n₂ =>
    simp only [labelledEngine, engine] at hr
    split at hr
    swap
    · exact stay hr
    rename_i ρ hi
    split_ifs at hr with hg
    swap
    · exact stay hr
    refine counted_named (a := a) (sk := sk) (piece := piece) ht _ s (fun sd s => ?_) r hr
    refine ((mk _).seedsZ c List.mem_cons_self ((more _).named _ _) s).bind ?_
    rintro ⟨seed, z₁, s₁⟩ h₁
    refine Quiet.pure (h₁.setRun i fun _ _ e₁ e₂ => ?_)
    simp only [Run.request, hg.1, Option.map_some, if_true] at e₁
    cases e₁; cases e₂; exact List.mem_cons_self
  | deal rq t₁ t₂ =>
    simp only [labelledEngine, engine] at hr
    split_ifs at hr
    swap
    · exact stay hr
    refine counted_named (a := a) (sk := sk) (piece := piece) ht _ s (fun sd s => ?_) r hr
    refine ((mk _).seedsZ c List.mem_cons_self ((more _).named _ _) s).bind ?_
    rintro ⟨seed, z₁, s₁⟩ h₁
    exact Quiet.ite (fun _ => Quiet.calls ((mk _).run _ _) fun _ => Quiet.pure h₁) (Quiet.pure h₁)
  | _ => exact absurd rfl hx
variable (H E c Fpr a sk piece keys)
/-- **The keys of a run.** With at most `n` joins, adoptions and dealer's answers and `m` calls of the digest and the MAC, a run
with private tables ends with at most `5 n` listed keys of hidden seeds, and at most `5 n + m` with the distinct noted keys. -/
theorem run_small {α : Type} (p : Prog (FAsk F M (Wp H E)) (Two (Two (Wp H E).R (Call.Reply F M)) (RAsk.Reply F M)) α)
    {n m : ℕ} (hn : p.Calls FAsk.isRequest n) (hm : p.Calls FAsk.isKey m) :
    ∀ r ∈ (lawWith (apart (hiddenKey c) (knownSeed Fpr keys))
      (p.serve (labelledEngine H E c a sk piece) apartStart.1) PSt.init).support, r.2.Small (5 * n) m := by
  have run : ∀ {n m n₀ m₀ : ℕ} (u : ApartSt F M), p.Calls FAsk.isRequest n → p.Calls FAsk.isKey m →
      Counted c Fpr keys n₀ m₀ u.1.1 u.2 → ∀ r ∈ (lawWith (apartHost H E c Fpr a sk piece keys) p u).support,
        Counted c Fpr keys (n₀ + n) (m₀ + m) r.2.1.1 r.2.2 := by
    clear hn hm
    induction p with
    | ret v =>
      rintro n m n₀ m₀ u - - ⟨L, ks, h₁, h₂, h⟩ r hr
      rw [mem_lawWith_pure.1 hr]
      exact ⟨L, ks, h₁.trans (Nat.le_add_right _ _), h₂.trans (Nat.le_add_right _ _), h⟩
    | draw l k ih =>
      intro n m n₀ m₀ u hn hm hu r hr
      obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      exact ih b u (hn b) (hm b) hu r hb
    | ask x k ih =>
      intro n m n₀ m₀ u hn hm hu r hr
      obtain ⟨v, hv, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      have := ih v.1 v.2 (hn.2 v.1) (hm.2 v.1) (counted_step x u hu v hv) r hb
      rwa [add_assoc, add_assoc, Nat.add_sub_cancel' hn.1, Nat.add_sub_cancel' hm.1] at this
  intro r₀ hr₀
  rw [lawWith_serve] at hr₀
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr₀
  obtain ⟨L, ks, h₁, h₂, -, h⟩ := run (n₀ := 0) (m₀ := 0) apartStart hn hm
    ⟨[], [], le_rfl, le_rfl, fun _ e => (by cases e), covers_init _ _⟩ r hr
  obtain ⟨nd, e₁, e₂⟩ := h.small
  show r.2.2.Small _ _
  rw [length_slots_places] at e₁ e₂
  exact ⟨nd, by omega, by omega⟩
end Nunatak.Engine.Slips
